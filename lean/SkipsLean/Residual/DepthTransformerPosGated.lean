import SkipsLean.Residual.DepthAttentionPosDim
import SkipsLean.Residual.DepthTransformerGated
import SkipsLean.Dimension.UpperBoundTransformerPosGated
import SkipsLean.Symmetry.RotaryCommutant

/-!
# Residual networks of attention blocks with a position kernel and gated blocks, any depth

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 2, for the gated MLP blocks (SwiGLU, GeGLU) among "the MLP blocks
allowed there": "both statements hold with `s` counting `d_h² + c_R` for every head". Its proof
(Section 6 of the note) is that of Lemma A.27 of the skips paper with Step 2 of the note for the
heads of all blocks; the gated units are treated as there, on the inputs with equal tokens.

Here, without normalization, for `Arch.attentionPosGated sees σ id H dh hid K b`
(`Network/TransformerPos.lean`): `L` blocks, block `ℓ` with the heads `H ℓ` of width `dh ℓ` and
the gated hidden units `hid ℓ`, a matrix `R ℓ` for every block, and a token `t` that sees itself
and two other tokens `s₁`, `s₂` with `K ℓ t s₁ = R ℓ` and `K ℓ t s₂ = R ℓ * R ℓ`. Stated for
every gate that satisfies the conclusion of Lemma B.3 (`GatedUnitsRescale`) for the hidden units
of all blocks together. The conditions on `θ` are those of the two kinds of block:
`SmallWritesGenericAttentionPos θ.sumFst.ofPos R` and `SmallWritesGenericGated θ.sumSnd`.
The twins without a kernel: `Residual/DepthTransformerGated.lean`.
-/

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)] {σ σ' : ℝ → ℝ}
variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)

/-! ### Helpers: lines and linear algebra -/

/-- Helper (as `hasDerivAt_line_dtg` of `Residual/DepthTransformerGated.lean`): the line
`τ ↦ a + τ v` has the velocity `v`. -/
private theorem hasDerivAt_line_dgp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a v : E) : HasDerivAt (fun τ : ℝ => a + τ • v) v 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
  rw [one_smul] at h
  exact h

/-- Helper (as `hasDerivAt_affine_dtg`): `τ ↦ a + τ c` has the derivative `c` at `0`, in `ℝ`. -/
private theorem hasDerivAt_affine_dgp (a c : ℝ) : HasDerivAt (fun τ : ℝ => a + τ * c) c 0 := by
  have h := ((hasDerivAt_id' (x := (0 : ℝ))).mul_const c).const_add a
  rw [one_mul] at h
  exact h

/-- Helper (as `cancel_left_of_rank_dtg`): a matrix whose rank is its number of columns cancels
on the left, via a left inverse. -/
private theorem cancel_left_of_rank_dgp {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (hM : M.rank = Fintype.card n) {X Y : Matrix n k ℝ}
    (h : M * X = M * Y) : X = Y := by
  obtain ⟨B, hB⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hM)
  have := congrArg (B * ·) h
  simpa only [← Matrix.mul_assoc, hB, Matrix.one_mul] using this

/-- Helper (as `cancel_right_of_rank_dtg`): a matrix whose rank is its number of rows cancels on
the right, via a right inverse. -/
private theorem cancel_right_of_rank_dgp {m n k : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (M : Matrix m n ℝ) (hM : M.rank = Fintype.card m) {X Y : Matrix k m ℝ}
    (h : X * M = Y * M) : X = Y := by
  obtain ⟨R', hR'⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hM)
  have := congrArg (· * R') h
  simpa only [Matrix.mul_assoc, hR', Matrix.mul_one] using this

omit [Fintype T] in
/-- Helper (as `mul_row_eq_dtg`): if the rows of `x` are all equal, so are the rows of `x Q`. -/
private theorem mul_row_eq_dgp {m n : Type*} [Fintype m] {x : Matrix T m ℝ} {t : T}
    (hx : ∀ s, x s = x t) (Q : Matrix m n ℝ) (s : T) : (x * Q) s = (x * Q) t := by
  funext c
  rw [Matrix.mul_apply, Matrix.mul_apply, hx s]

/-! ### Helpers: the gated blocks (copies of private helpers of
`Residual/DepthTransformerGated.lean`) -/

omit [Fintype d] [DecidableEq d] in
/-- Helper (as `fderiv_f_gated_apply_dtg`): the derivative of the map of a gated block at `M`
along `N`: entry `(t, i)` is `σ'(M_{t, g i}) N_{t, g i} M_{t, v i} + σ(M_{t, g i}) N_{t, v i}`. -/
private theorem fderiv_f_gated_apply_dgp (hσ : ∀ z, HasDerivAt σ (σ' z) z) (ℓ : Fin L)
    (M N : Matrix T (hid ℓ ⊕ hid ℓ) ℝ) (t : T) (i : hid ℓ) :
    fderiv ℝ ((Arch.gated (T := T) (d := d) σ id hid).f ℓ) M N t i
      = σ' (M t (Sum.inl i)) * N t (Sum.inl i) * M t (Sum.inr i)
        + σ (M t (Sum.inl i)) * N t (Sum.inr i) := by
  have hd := differentiable_f_gated (T := T) (d := d) (χ := id) (hid := hid)
    (fun z => (hσ z).differentiableAt) ℓ
  -- the chain rule along the line `τ ↦ M + τ N`
  have h1 := (hd M).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line_dgp M N)
    (by rw [zero_smul, add_zero])
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 t) i
  -- the same derivative computed on the entry `(t, i)`
  have h3 : HasDerivAt (fun τ : ℝ => σ (M t (Sum.inl i) + τ * N t (Sum.inl i))
      * (M t (Sum.inr i) + τ * N t (Sum.inr i)))
      (σ' (M t (Sum.inl i)) * N t (Sum.inl i) * M t (Sum.inr i)
        + σ (M t (Sum.inl i)) * N t (Sum.inr i)) 0 := by
    have hu := hasDerivAt_affine_dgp (M t (Sum.inl i)) (N t (Sum.inl i))
    have hw := hasDerivAt_affine_dgp (M t (Sum.inr i)) (N t (Sum.inr i))
    have h := ((hσ _).comp (0 : ℝ) hu).mul hw
    convert h using 1
    · rfl
    · simp only [Function.comp_apply, zero_mul, add_zero]
  exact h2.unique h3

omit [DecidableEq d] [Fintype dOut] in
/-- Helper (as `smallWritesLimit_gated_apply_dtg`): the entries of `(J_0 η)(x)` for gated
blocks: `(x ψ_M)_{t o} + ∑_ℓ ∑_i [σ(z) w (ψ_A)_{i o} + σ'(z) (x ψ_C)_{t, g i} w A_{i o}
+ σ(z) (x ψ_C)_{t, v i} A_{i o}]`, with `z = (x C)_{t, g i}`, `w = (x C)_{t, v i}`. -/
private theorem smallWritesLimit_gated_apply_dgp (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (θ η : Params (Arch.gated (T := T) (d := d) σ id hid) dIn dOut) (x : Matrix T dIn ℝ)
    (t : T) (o : dOut) :
    smallWritesLimit (Arch.gated σ id hid) θ η x t o
      = (x * (η.E * θ.D + θ.E * η.D)) t o + ∑ ℓ, ∑ i : hid ℓ,
        (σ ((x * (θ.E * θ.read ℓ)) t (Sum.inl i)) * (x * (θ.E * θ.read ℓ)) t (Sum.inr i)
            * (η.write ℓ * θ.D) i o
          + σ' ((x * (θ.E * θ.read ℓ)) t (Sum.inl i)) * (x * (θ.E * η.read ℓ)) t (Sum.inl i)
            * (x * (θ.E * θ.read ℓ)) t (Sum.inr i) * (θ.write ℓ * θ.D) i o
          + σ ((x * (θ.E * θ.read ℓ)) t (Sum.inl i)) * (x * (θ.E * η.read ℓ)) t (Sum.inr i)
            * (θ.write ℓ * θ.D) i o) := by
  unfold smallWritesLimit
  rw [Matrix.add_apply, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc _ (η.write ℓ), Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_f_gated_apply_dgp hσ, Matrix.mul_assoc x θ.E (θ.read ℓ),
    Matrix.mul_assoc x θ.E (η.read ℓ)]
  have hf : (Arch.gated (T := T) (d := d) σ id hid).f ℓ (x * (θ.E * θ.read ℓ)) t i
      = σ ((x * (θ.E * θ.read ℓ)) t (Sum.inl i)) * (x * (θ.E * θ.read ℓ)) t (Sum.inr i) := rfl
  rw [hf]
  ring

/-! ### Helpers: the attention blocks with a position kernel at an input whose tokens are all
equal -/

/-- Helper (as `attnWeights_sum_dtg`): row `t` of the weights sums to `1` when token `t` sees
some token (the denominator is positive). -/
private theorem attnWeights_sum_dgp (Z : Matrix T T ℝ) (t : T) (ht : ∃ s, sees t s) :
    ∑ s, attnWeights sees Z t s = 1 := by
  obtain ⟨s, hs⟩ := ht
  have hS : 0 < ∑ s', if sees t s' then Real.exp (Z t s') else 0 := by
    refine Finset.sum_pos' (fun s' _ => ?_) ⟨s, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    · simp only [hs, ite_true]
      exact Real.exp_pos _
  have h1 : ∀ s, attnWeights sees Z t s = (if sees t s then Real.exp (Z t s) else 0)
      / ∑ s', if sees t s' then Real.exp (Z t s') else 0 := by
    intro s
    simp only [attnWeights, Matrix.of_apply]
    split_ifs
    · rfl
    · rw [zero_div]
  simp only [h1, ← Finset.sum_div]
  exact div_self hS.ne'

omit [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `f_attention_entry_const_dtg`, with a position kernel and a position bias): if
the value coordinate `k` of head `i` is the same number `v` at every token, entry `(t, (i, k))`
of the output of the block is `v` when token `t` sees some token, whatever the scores are. -/
private theorem f_attentionPos_entry_const_dgp (ℓ : Fin L)
    (M : Matrix T (H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))) ℝ) (i : H ℓ) (k : dh ℓ) (v : ℝ)
    (hv : ∀ s, M s (i, Sum.inr (Sum.inr k)) = v) (t s : T) (hts : sees t s) :
    (Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ M t (i, k) = v := by
  show ∑ s', attnWeights sees _ t s' * M s' (i, Sum.inr (Sum.inr k)) = v
  simp only [hv, ← Finset.sum_mul, attnWeights_sum_dgp _ t ⟨s, hts⟩, one_mul]

omit [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `fderiv_f_attention_const_dtg`): at a hidden state whose rows are all equal,
along a direction whose rows are all equal, the derivative of an attention block with a position
kernel gives a token that sees itself the value part of the direction (along the line the rows
stay equal, so every head returns their common value). -/
private theorem fderiv_f_attentionPos_const_dgp (ℓ : Fin L)
    (M N : Matrix T (H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))) ℝ) (t : T) (ht : sees t t)
    (hM : ∀ s, M s = M t) (hN : ∀ s, N s = N t) (i : H ℓ) (k : dh ℓ) :
    fderiv ℝ ((Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ) M N t (i, k)
      = N t (i, Sum.inr (Sum.inr k)) := by
  -- the chain rule along the line `τ ↦ M + τ N`
  have hf0 := differentiable_f_attentionPos (T := T) (d := d) sees id H dh K b ℓ
  have hf1 : DifferentiableAt ℝ ((Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ)
      M := hf0 M
  have h1 := hf1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line_dgp M N)
    (by rw [zero_smul, add_zero])
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 t) (i, k)
  -- on the line, entry `(t, (i, k))` is `M_{t, v} + τ N_{t, v}`
  have h3 : HasDerivAt (fun τ : ℝ =>
      (Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ (M + τ • N) t (i, k))
      (N t (i, Sum.inr (Sum.inr k))) 0 := by
    have he : (fun τ : ℝ =>
        (Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ (M + τ • N) t (i, k))
        = fun τ => M t (i, Sum.inr (Sum.inr k)) + τ * N t (i, Sum.inr (Sum.inr k)) := by
      funext τ
      refine f_attentionPos_entry_const_dgp K b ℓ _ i k _ (fun s => ?_) t t ht
      show M s (i, Sum.inr (Sum.inr k)) + τ * N s (i, Sum.inr (Sum.inr k)) = _
      rw [hM s, hN s]
    rw [he]
    exact hasDerivAt_affine_dgp _ _
  exact h2.unique h3

/-- Helper (as `valueRead_dtg`): the value columns `W_V` of the read of block `ℓ` of a network
of attention blocks with a position kernel, one column for each head and each coordinate of its
value. -/
private def valueRead_dgp
    (θ : Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut) (ℓ : Fin L) :
    Matrix d (H ℓ × dh ℓ) ℝ :=
  Matrix.of fun k p => θ.read ℓ k (p.1, Sum.inr (Sum.inr p.2))

omit [DecidableEq d] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `smallWritesLimit_attention_const_dtg`; "head `i` then gives every token the
output `x C_i`, whatever its scores are", with a position kernel and a position bias): at an
input whose rows are all equal, row `t` of `(J_0 η)(x)`, for a token `t` that sees itself, is
row `t` of `x (ψ_M + ∑_ℓ (E η_V W_O + E W_V η_O) D)`. -/
private theorem smallWritesLimit_attentionPos_const_dgp (t : T) (ht : sees t t)
    (θ η : Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut)
    (x : Matrix T dIn ℝ) (hx : ∀ s, x s = x t) :
    smallWritesLimit (Arch.attentionPos sees id H dh K b) θ η x t
      = (x * (η.E * θ.D + θ.E * η.D + ∑ ℓ, (θ.E * valueRead_dgp K b η ℓ * θ.write ℓ
          + θ.E * valueRead_dgp K b θ ℓ * η.write ℓ) * θ.D)) t := by
  funext o
  unfold smallWritesLimit
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_add x (η.E * θ.D + θ.E * η.D),
    Matrix.add_apply, Matrix.mul_sum, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  -- the rows of `x E W_read` and of `x E η_read` are all equal
  have hM := mul_row_eq_dgp (mul_row_eq_dgp hx θ.E) (θ.read ℓ)
  have hN := mul_row_eq_dgp (mul_row_eq_dgp hx θ.E) (η.read ℓ)
  -- row `t` of block `ℓ` before `D`: every head gives token `t` its value
  have hF : (fderiv ℝ ((Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ)
        (x * θ.E * θ.read ℓ) (x * θ.E * η.read ℓ) * θ.write ℓ
      + (Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ (x * θ.E * θ.read ℓ)
        * η.write ℓ) t
      = (x * θ.E * valueRead_dgp K b η ℓ * θ.write ℓ
        + x * θ.E * valueRead_dgp K b θ ℓ * η.write ℓ) t := by
    funext j
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
      Matrix.mul_apply, Matrix.mul_apply]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      obtain ⟨i, k⟩ := p
      rw [fderiv_f_attentionPos_const_dgp K b ℓ _ _ t ht hM hN i k]
      rfl
    · refine Finset.sum_congr rfl fun p _ => ?_
      obtain ⟨i, k⟩ := p
      rw [f_attentionPos_entry_const_dgp K b ℓ _ i k _ (fun s => congrFun (hM s) _) t t ht]
      rfl
  have hA : x * ((θ.E * valueRead_dgp K b η ℓ * θ.write ℓ
      + θ.E * valueRead_dgp K b θ ℓ * η.write ℓ) * θ.D)
      = (x * θ.E * valueRead_dgp K b η ℓ * θ.write ℓ
        + x * θ.E * valueRead_dgp K b θ ℓ * η.write ℓ) * θ.D := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [hA, Matrix.mul_apply, Matrix.mul_apply, hF]

/-! ### Helpers: `J_0` of a network with two kinds of block (copies of private helpers of
`Residual/DepthTransformerGated.lean`) -/

omit [Fintype d] [DecidableEq d] in
/-- Helper (as `fderiv_f_sum_inl_dtg`): the derivative of the map of a block of `A.sum B`, at the
entries of the first part: the derivative of the map of block `ℓ` of `A` on the first part. -/
private theorem fderiv_f_sum_inl_dgp {A B : Arch T d L} (hA : ∀ ℓ, Differentiable ℝ (A.f ℓ))
    (hB : ∀ ℓ, Differentiable ℝ (B.f ℓ)) (ℓ : Fin L) (M N : Matrix T (A.r ℓ ⊕ B.r ℓ) ℝ)
    (t : T) (a : A.w ℓ) :
    fderiv ℝ ((A.sum B).f ℓ) M N t (Sum.inl a)
      = fderiv ℝ (A.f ℓ) (M.submatrix id Sum.inl) (N.submatrix id Sum.inl) t a := by
  -- the chain rule along the line `τ ↦ M + τ N`, and along its first part
  have h1 := ((differentiable_f_sum (hA ℓ) (hB ℓ)) M).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (hasDerivAt_line_dgp M N) (by rw [zero_smul, add_zero])
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 t) (Sum.inl a)
  have h3 := ((hA ℓ) (M.submatrix id Sum.inl)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_line_dgp (M.submatrix id Sum.inl) (N.submatrix id Sum.inl))
    (by rw [zero_smul, add_zero])
  have h4 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h3 t) a
  exact h2.unique h4

omit [Fintype d] [DecidableEq d] in
/-- Helper (as `fderiv_f_sum_inr_dtg`): the derivative of the map of a block of `A.sum B`, at the
entries of the second part: the derivative of the map of block `ℓ` of `B` on the second part. -/
private theorem fderiv_f_sum_inr_dgp {A B : Arch T d L} (hA : ∀ ℓ, Differentiable ℝ (A.f ℓ))
    (hB : ∀ ℓ, Differentiable ℝ (B.f ℓ)) (ℓ : Fin L) (M N : Matrix T (A.r ℓ ⊕ B.r ℓ) ℝ)
    (t : T) (c : B.w ℓ) :
    fderiv ℝ ((A.sum B).f ℓ) M N t (Sum.inr c)
      = fderiv ℝ (B.f ℓ) (M.submatrix id Sum.inr) (N.submatrix id Sum.inr) t c := by
  have h1 := ((differentiable_f_sum (hA ℓ) (hB ℓ)) M).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (hasDerivAt_line_dgp M N) (by rw [zero_smul, add_zero])
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 t) (Sum.inr c)
  have h3 := ((hB ℓ) (M.submatrix id Sum.inr)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_line_dgp (M.submatrix id Sum.inr) (N.submatrix id Sum.inr))
    (by rw [zero_smul, add_zero])
  have h4 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h3 t) c
  exact h2.unique h4

omit [DecidableEq d] in
/-- Helper (as `fderiv_sum_mul_dtg`): the derivative of block `ℓ` of `A.sum B` at `h R` along
`h N`, followed by the write `W`, is the sum of those of the two parts. -/
private theorem fderiv_sum_mul_dgp {A B : Arch T d L} (hA : ∀ ℓ, Differentiable ℝ (A.f ℓ))
    (hB : ∀ ℓ, Differentiable ℝ (B.f ℓ)) (ℓ : Fin L) (h : Matrix T d ℝ)
    (Rd N : Matrix d (A.r ℓ ⊕ B.r ℓ) ℝ) (W : Matrix (A.w ℓ ⊕ B.w ℓ) d ℝ) :
    fderiv ℝ ((A.sum B).f ℓ) (h * Rd) (h * N) * W
      = fderiv ℝ (A.f ℓ) (h * Rd.submatrix id Sum.inl) (h * N.submatrix id Sum.inl)
          * W.submatrix Sum.inl id
        + fderiv ℝ (B.f ℓ) (h * Rd.submatrix id Sum.inr) (h * N.submatrix id Sum.inr)
          * W.submatrix Sum.inr id := by
  -- entry `(t, a)`: the sum over the rows of `W` splits into the rows of `W_A` and of `W_B`
  ext t a
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply, Matrix.submatrix_apply,
    id, fderiv_f_sum_inl_dgp hA hB, fderiv_f_sum_inr_dgp hA hB]
  rfl

omit [DecidableEq d] [Fintype dOut] in
/-- Helper (as `smallWritesLimit_sum_dtg`): for a network of `A.sum B`, `J_0` is the sum of the
`J_0` of its two parts, less one copy of the term `x (η_E D + E η_D)` that both contain. -/
private theorem smallWritesLimit_sum_dgp {A B : Arch T d L}
    (hA : ∀ ℓ, Differentiable ℝ (A.f ℓ)) (hB : ∀ ℓ, Differentiable ℝ (B.f ℓ))
    (θ η : Params (A.sum B) dIn dOut) (x : Matrix T dIn ℝ) :
    smallWritesLimit (A.sum B) θ η x + x * (η.E * θ.D + θ.E * η.D)
      = smallWritesLimit A θ.sumFst η.sumFst x + smallWritesLimit B θ.sumSnd η.sumSnd x := by
  -- block `ℓ`: its derivative and its output split into those of the two parts
  have hblock : ∀ ℓ, (fderiv ℝ ((A.sum B).f ℓ) (x * θ.E * θ.read ℓ) (x * θ.E * η.read ℓ)
        * θ.write ℓ + (A.sum B).f ℓ (x * θ.E * θ.read ℓ) * η.write ℓ) * θ.D
      = (fderiv ℝ (A.f ℓ) (x * θ.E * (θ.read ℓ).submatrix id Sum.inl)
            (x * θ.E * (η.read ℓ).submatrix id Sum.inl) * (θ.write ℓ).submatrix Sum.inl id
          + A.f ℓ (x * θ.E * (θ.read ℓ).submatrix id Sum.inl)
            * (η.write ℓ).submatrix Sum.inl id) * θ.D
        + (fderiv ℝ (B.f ℓ) (x * θ.E * (θ.read ℓ).submatrix id Sum.inr)
            (x * θ.E * (η.read ℓ).submatrix id Sum.inr) * (θ.write ℓ).submatrix Sum.inr id
          + B.f ℓ (x * θ.E * (θ.read ℓ).submatrix id Sum.inr)
            * (η.write ℓ).submatrix Sum.inr id) * θ.D := by
    intro ℓ
    rw [fderiv_sum_mul_dgp hA hB, f_sum_mul, ← Matrix.add_mul]
    congr 1
    abel
  unfold smallWritesLimit
  rw [Finset.sum_congr rfl fun ℓ _ => hblock ℓ, Finset.sum_add_distrib]
  simp only [Params.sumFst, Params.sumSnd]
  abel

/-- **The flat directions of the limit `J_0`, attention blocks with a position kernel and gated
blocks:** let token `t` see itself and two other tokens `s₁`, `s₂` with `K ℓ t s₁ = R ℓ` and `K ℓ
t s₂ = R ℓ * R ℓ` in every block, `R ℓ` invertible. Under the conditions of the two kinds of
block, a direction `η` with `J_0 η = 0` at every input has `η_E = E X` and `η_D = −X D`; in every
block the reads and the writes of its heads are those of the directions of the changes of basis
inside the heads, with query and key matrices `Γ` that commute with `R ℓ`, and the reads and the
writes of its gated units are those of a rescaling of the values of the units. -/
theorem smallWritesLimit_eq_zero_attentionPosGated [DecidableEq T]
    (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (hU : GatedUnitsRescale σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut)
    (hθa : SmallWritesGenericAttentionPos θ.sumFst.ofPos R)
    (hθm : SmallWritesGenericGated θ.sumSnd)
    (η : Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut)
    (hη : ∀ x, smallWritesLimit (Arch.attentionPosGated sees σ id H dh hid K b) θ η x
      = 0) :
    ∃ (X : Matrix d d ℝ) (Γ Γ' : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) (α : ∀ ℓ, hid ℓ → ℝ),
      (∀ ℓ i, Γ ℓ i * R ℓ = R ℓ * Γ ℓ i) ∧ η.E = θ.E * X ∧ η.D = -(X * θ.D)
        ∧ (∀ ℓ, η.sumFst.ofPos.read ℓ
            = (headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').read ℓ)
        ∧ (∀ ℓ, η.sumFst.ofPos.write ℓ
            = (headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').write ℓ)
        ∧ (∀ ℓ (i : hid ℓ) a, η.sumSnd.read ℓ a (Sum.inl i) = 0)
        ∧ (∀ ℓ (i : hid ℓ) a,
          η.sumSnd.read ℓ a (Sum.inr i) = -(α ℓ i) * θ.sumSnd.read ℓ a (Sum.inr i))
        ∧ (∀ ℓ (i : hid ℓ) a, η.sumSnd.write ℓ i a = α ℓ i * θ.sumSnd.write ℓ i a) := by
  classical
  have hdA : ∀ ℓ, Differentiable ℝ
      ((Arch.attentionPos (T := T) (d := d) sees id H dh K b).f ℓ) :=
    fun ℓ => differentiable_f_attentionPos (T := T) (d := d) sees id H dh K b ℓ
  have hdB : ∀ ℓ, Differentiable ℝ ((Arch.gated (T := T) (d := d) σ id hid).f ℓ) :=
    fun ℓ => differentiable_f_gated (fun z => (hσ z).differentiableAt) ℓ
  -- `J_0` of the network is that of its heads plus that of its hidden units, less `x ψ_M`
  have hsplit : ∀ x,
      smallWritesLimit (Arch.attentionPos sees id H dh K b) θ.sumFst η.sumFst x
        + smallWritesLimit (Arch.gated σ id hid) θ.sumSnd η.sumSnd x
      = x * (η.E * θ.D + θ.E * η.D) := by
    intro x
    have h := smallWritesLimit_sum_dgp hdA hdB θ η x
    rw [hη x, zero_add] at h
    exact h.symm
  -- Step 1 (equal tokens): at the input whose rows all equal `v`, row `t` is
  -- `v (ψ_M + ∑_p ψ_{C_p})` plus the terms of the hidden units (every head gives every token its
  -- value, whatever its scores with the kernel and the bias are), so Lemma B.3 for the hidden
  -- units of all blocks together, with `M + ∑ C` in the place of `M`: the gate columns of
  -- `E η_read` vanish and every unit only rescales its value
  obtain ⟨-, -, hc, -, α, hα⟩ := hU
    (fun p => (θ.sumSnd.E * θ.sumSnd.read p.1)ᵀ (Sum.inl p.2)) 0
    (fun p => (θ.sumSnd.E * θ.sumSnd.read p.1)ᵀ (Sum.inr p.2)) 0
    (fun p => (θ.sumSnd.write p.1 * θ.sumSnd.D) p.2)
    (η.E * θ.D + θ.E * η.D + ∑ ℓ, (θ.E * valueRead_dgp K b η.sumFst ℓ * θ.sumFst.write ℓ
      + θ.E * valueRead_dgp K b θ.sumFst ℓ * η.sumFst.write ℓ) * θ.D) 0
    (fun p => (θ.sumSnd.E * η.sumSnd.read p.1)ᵀ (Sum.inl p.2)) 0
    (fun p => (θ.sumSnd.E * η.sumSnd.read p.1)ᵀ (Sum.inr p.2)) 0
    (fun p => (η.sumSnd.write p.1 * θ.sumSnd.D) p.2)
    (fun p => hθm.row_ne_zero p.1 p.2) (fun p => hθm.gate_ne_zero p.1 p.2)
    (fun p q hpq => hθm.gate_not_collinear p q hpq) (fun p => hθm.value_ne_zero p.1 p.2) (by
      intro v
      funext o
      have h := congrFun (congrFun (hsplit (Matrix.of fun _ => v)) t) o
      rw [Matrix.add_apply,
        smallWritesLimit_attentionPos_const_dgp K b t htt _ _ _ (fun _ => rfl),
        smallWritesLimit_gated_apply_dgp hσ] at h
      have key : ∀ a b c : ℝ, a + (b + c) = b → a + c = 0 := fun a b c h => by linarith
      have h' := key _ _ _ h
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        add_zero]
      rw [Fintype.sum_sigma]
      exact h')
  -- Step 2: the terms of the hidden units vanish at every input (gate direction `0`, value
  -- direction `−α` times the value, write direction `α` times the write)
  have hgat : ∀ x : Matrix T dIn ℝ,
      smallWritesLimit (Arch.gated σ id hid) θ.sumSnd η.sumSnd x
        = x * (η.E * θ.D + θ.E * η.D) := by
    intro x
    ext t' o
    rw [smallWritesLimit_gated_apply_dgp hσ]
    refine add_eq_left.2 (Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun i _ => ?_)
    have g0 : (x * (θ.sumSnd.E * η.sumSnd.read ℓ)) t' (Sum.inl i) = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [show (θ.sumSnd.E * η.sumSnd.read ℓ) k (Sum.inl i) = 0 from
        congrFun (congrFun hc ⟨ℓ, i⟩) k, mul_zero]
    have v0 : (x * (θ.sumSnd.E * η.sumSnd.read ℓ)) t' (Sum.inr i)
        = -(α ⟨ℓ, i⟩) * (x * (θ.sumSnd.E * θ.sumSnd.read ℓ)) t' (Sum.inr i) := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show (θ.sumSnd.E * η.sumSnd.read ℓ) k (Sum.inr i)
        = -(α ⟨ℓ, i⟩) * (θ.sumSnd.E * θ.sumSnd.read ℓ) k (Sum.inr i) from
        congrFun (hα ⟨ℓ, i⟩).1 k]
      ring
    have w0 : (η.sumSnd.write ℓ * θ.sumSnd.D) i o
        = α ⟨ℓ, i⟩ * (θ.sumSnd.write ℓ * θ.sumSnd.D) i o := congrFun (hα ⟨ℓ, i⟩).2.2 o
    rw [g0, v0, w0]
    ring
  -- so the heads alone have `J_0 η = 0` at every input
  have hattn : ∀ x,
      smallWritesLimit (Arch.attentionPos sees id H dh K b) θ.sumFst η.sumFst x = 0 := by
    intro x
    have h := hsplit x
    rw [hgat x] at h
    exact add_eq_right.1 h
  -- and Step 2 of the note for the heads of all blocks at once (at `θ.sumFst.ofPos`, whose
  -- `toPos` is `θ.sumFst`): the changes of basis inside the heads, `Γ` commuting with `R`
  have hattn' : ∀ x, smallWritesLimit (Arch.attentionPos sees id H dh K b)
      ((Params.ofPos (K := K) (b := b) θ.sumFst).toPos K b)
      ((Params.ofPos (K := K) (b := b) η.sumFst).toPos K b) x = 0 := by
    intro x
    rw [Params.toPos_ofPos, Params.toPos_ofPos]
    exact hattn x
  obtain ⟨X, Γ, Γ', hΓR, hE, hD, hr, hw⟩ := smallWritesLimit_eq_zero_attentionPos K b t s₁ s₂
    h1 h2 htt ht1 ht2 R hR hK1 hK2 (Params.ofPos (K := K) (b := b) θ.sumFst) hθa
    (Params.ofPos (K := K) (b := b) η.sumFst) hattn'
  -- the reads of the hidden units: `E η_read = E R'` with `R'` the rescaled value columns, and
  -- `E` cancels
  have hread : ∀ ℓ, η.sumSnd.read ℓ = Matrix.of fun k j =>
      Sum.elim (fun _ => 0) (fun i => -(α ⟨ℓ, i⟩) * θ.sumSnd.read ℓ k (Sum.inr i)) j := by
    intro ℓ
    apply cancel_left_of_rank_dgp θ.sumSnd.E hθm.rank_E
    ext a j
    rcases j with i | i
    · have h1 : (θ.sumSnd.E * η.sumSnd.read ℓ) a (Sum.inl i) = 0 :=
        congrFun (congrFun hc ⟨ℓ, i⟩) a
      rw [h1, Matrix.mul_apply]
      exact (Finset.sum_eq_zero fun k _ => mul_zero (θ.sumSnd.E a k)).symm
    · have h1 : (θ.sumSnd.E * η.sumSnd.read ℓ) a (Sum.inr i)
          = -(α ⟨ℓ, i⟩) * (θ.sumSnd.E * θ.sumSnd.read ℓ) a (Sum.inr i) :=
        congrFun (hα ⟨ℓ, i⟩).1 a
      rw [h1, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      show _ = θ.sumSnd.E a k * (-(α ⟨ℓ, i⟩) * θ.sumSnd.read ℓ k (Sum.inr i))
      ring
  -- the writes of the hidden units: `η_write D = W' D` with `W'` the rescaled rows, and `D`
  -- cancels
  have hwrite : ∀ ℓ,
      η.sumSnd.write ℓ = Matrix.of fun i k => α ⟨ℓ, i⟩ * θ.sumSnd.write ℓ i k := by
    intro ℓ
    apply cancel_right_of_rank_dgp θ.sumSnd.D hθm.rank_D
    ext i o
    have h1 : (η.sumSnd.write ℓ * θ.sumSnd.D) i o
        = α ⟨ℓ, i⟩ * (θ.sumSnd.write ℓ * θ.sumSnd.D) i o :=
      congrFun (hα ⟨ℓ, i⟩).2.2 o
    rw [h1, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    show _ = α ⟨ℓ, i⟩ * θ.sumSnd.write ℓ i k * θ.sumSnd.D k o
    ring
  refine ⟨X, Γ, Γ', fun ℓ i => α ⟨ℓ, i⟩, hΓR, ?_, ?_, hr, hw, fun ℓ i a => ?_,
    fun ℓ i a => ?_, fun ℓ i a => ?_⟩
  · -- `E` and `D` of `θ.sumFst.ofPos` are those of `θ`
    rw [Params.ofPos_E, Params.ofPos_E] at hE
    exact hE
  · rw [Params.ofPos_D, Params.ofPos_D] at hD
    exact hD
  · rw [hread ℓ]
    rfl
  · rw [hread ℓ]
    rfl
  · rw [hwrite ℓ]
    rfl

/-! ### Helpers: the space of the flat directions of `J_0` -/

omit [Fintype T] [DecidableEq d] [Fintype dIn] in
/-- Helper (as `flatEDLin_dtg`): the directions `X ↦ (E X, 0, 0, −X D)` of one change of basis
at all hidden states, as a linear map. -/
private def flatEDLin_dgp {A : Arch T d L} (θ : Params A dIn dOut) :
    Matrix d d ℝ →ₗ[ℝ] Params A dIn dOut where
  toFun X := ⟨θ.E * X, 0, 0, -(X * θ.D)⟩
  map_add' X Y := by
    apply Params.ext'
    · exact Matrix.mul_add _ _ _
    · intro ℓ
      exact (add_zero 0).symm
    · intro ℓ
      exact (add_zero 0).symm
    · show -((X + Y) * θ.D) = -(X * θ.D) + -(Y * θ.D)
      rw [Matrix.add_mul, neg_add]
  map_smul' c X := by
    apply Params.ext'
    · exact Matrix.mul_smul _ _ _
    · intro ℓ
      exact (smul_zero c).symm
    · intro ℓ
      exact (smul_zero c).symm
    · show -((c • X) * θ.D) = c • -(X * θ.D)
      rw [Matrix.smul_mul, smul_neg]

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `headDirQKLin_dtg`): `Γ ↦ headDirQK θ Γ` is linear. -/
private noncomputable def headDirQKLin_dgp
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) :
    (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut where
  toFun := headDirQK θ
  map_add' Γ Δ := by
    apply Params.ext'
    · simp [headDirQK]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp only [headDirQK, Params.add_read, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
      · simp only [headDirQK, Params.add_read, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib, neg_add]
      · simp [headDirQK]
    · intro ℓ
      simp [headDirQK]
    · simp [headDirQK]
  map_smul' c Γ := by
    apply Params.ext'
    · simp [headDirQK]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp only [headDirQK, Params.smul_read, Matrix.smul_apply, Matrix.of_apply,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp only [headDirQK, Params.smul_read, Matrix.smul_apply, Matrix.of_apply,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
      · simp [headDirQK]
    · intro ℓ
      simp [headDirQK]
    · simp [headDirQK]

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `headDirVOLin_dtg`): `Γ' ↦ headDirVO θ Γ'` is linear. -/
private noncomputable def headDirVOLin_dgp
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) :
    (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut where
  toFun := headDirVO θ
  map_add' Γ Δ := by
    apply Params.ext'
    · simp [headDirVO]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp [headDirVO]
      · simp [headDirVO]
      · simp only [headDirVO, Params.add_read, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
    · intro ℓ
      ext p b'
      simp only [headDirVO, Params.add_write, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
        add_mul, Finset.sum_add_distrib, neg_add]
    · simp [headDirVO]
  map_smul' c Γ := by
    apply Params.ext'
    · simp [headDirVO]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp [headDirVO]
      · simp [headDirVO]
      · simp only [headDirVO, Params.smul_read, Matrix.smul_apply, Matrix.of_apply,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    · intro ℓ
      ext p b'
      simp only [headDirVO, Params.smul_write, Matrix.smul_apply, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
    · simp [headDirVO]

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `rescaleDirLin_dtg`): `α ↦ rescaleDir θ α` is linear. -/
private noncomputable def rescaleDirLin_dgp
    (θ : Params (Arch.gated (T := T) (d := d) σ id hid) dIn dOut) :
    (∀ ℓ, hid ℓ → ℝ) →ₗ[ℝ] Params (Arch.gated (T := T) (d := d) σ id hid) dIn dOut where
  toFun := rescaleDir θ
  map_add' α β := by
    apply Params.ext'
    · simp [rescaleDir]
    · intro ℓ
      ext k j
      cases j with
      | inl i => simp [rescaleDir]
      | inr i =>
        simp only [rescaleDir, Pi.add_apply, Params.add_read, Matrix.add_apply, Matrix.of_apply,
          Sum.elim_inr]
        ring
    · intro ℓ
      ext i k
      simp [rescaleDir, add_mul]
    · simp [rescaleDir]
  map_smul' c α := by
    apply Params.ext'
    · simp [rescaleDir]
    · intro ℓ
      ext k j
      cases j <;> simp [rescaleDir, mul_assoc]
    · intro ℓ
      ext i k
      simp [rescaleDir, mul_assoc]
    · simp [rescaleDir]

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `sumInlLin_dtg`): `η ↦ sumInl η`, a direction of `A` as a direction of
`A.sum B`, is linear. -/
private def sumInlLin_dgp {A B : Arch T d L} :
    Params A dIn dOut →ₗ[ℝ] Params (A.sum B) dIn dOut where
  toFun := Params.sumInl
  map_add' η ζ := by
    refine Params.ext' rfl (fun ℓ => Matrix.ext fun a p => ?_)
      (fun ℓ => Matrix.ext fun p a => ?_) rfl
    · rcases p with j | j
      · rfl
      · exact (add_zero (0 : ℝ)).symm
    · rcases p with i | i
      · rfl
      · exact (add_zero (0 : ℝ)).symm
  map_smul' c η := by
    refine Params.ext' rfl (fun ℓ => Matrix.ext fun a p => ?_)
      (fun ℓ => Matrix.ext fun p a => ?_) rfl
    · rcases p with j | j
      · rfl
      · exact (smul_zero c).symm
    · rcases p with i | i
      · rfl
      · exact (smul_zero c).symm

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `sumInrLin_dtg`): `η ↦ sumInr η`, a direction of `B` as a direction of
`A.sum B`, is linear. -/
private def sumInrLin_dgp {A B : Arch T d L} :
    Params B dIn dOut →ₗ[ℝ] Params (A.sum B) dIn dOut where
  toFun := Params.sumInr
  map_add' η ζ := by
    refine Params.ext' rfl (fun ℓ => Matrix.ext fun a p => ?_)
      (fun ℓ => Matrix.ext fun p a => ?_) rfl
    · rcases p with j | j
      · exact (add_zero (0 : ℝ)).symm
      · rfl
    · rcases p with i | i
      · exact (add_zero (0 : ℝ)).symm
      · rfl
  map_smul' c η := by
    refine Params.ext' rfl (fun ℓ => Matrix.ext fun a p => ?_)
      (fun ℓ => Matrix.ext fun p a => ?_) rfl
    · rcases p with j | j
      · exact (smul_zero c).symm
      · rfl
    · rcases p with i | i
      · exact (smul_zero c).symm
      · rfl

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `commIncl_dpp` of `Residual/DepthAttentionPos.lean`): the inclusion of the
families of matrices `Γ ℓ i` of the commutants `C(R ℓ)` into all families of `d_h × d_h`
matrices. -/
private def commIncl_dgp (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    (∀ ℓ, H ℓ → commutant (R ℓ)) →ₗ[ℝ] (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) where
  toFun Γ ℓ i := (Γ ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `finrank_heads_dpp`): the head directions `(Γ, Γ')`, with `Γ ℓ i ∈ C(R ℓ)`, form
a space of dimension `∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
private theorem finrank_heads_dgp (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    Module.finrank ℝ ((∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ))
      = ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
  -- `∑_ℓ H_ℓ c_ℓ` for the first factor and `∑_ℓ H_ℓ d_{h,ℓ}²` for the second
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self, mul_one,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, sq, mul_add, Finset.sum_add_distrib]

/-- Helper (as `finrank_hidFun_dtg`): the families `α` of numbers, one for each hidden unit of
each block, form a space of dimension `∑_ℓ d_hidden,ℓ`. -/
private theorem finrank_hidFun_dgp :
    Module.finrank ℝ (∀ ℓ, hid ℓ → ℝ) = ∑ ℓ, Fintype.card (hid ℓ) := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card]

/-- **Small writes, attention blocks with a position kernel and gated blocks, under the conditions
of the proof:** if moreover every matrix that commutes with `R ℓ` commutes with `K ℓ t' s'`
whenever `t'` sees `s'`, then for all small `τ ≠ 0` the residual network has `fd(θ_τ) = P − d² −
∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) − ∑_ℓ d_hidden,ℓ`. -/
theorem eventually_funDim_smallWrites_attentionPosGated [DecidableEq T]
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ)
    (θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut)
    (hθa : SmallWritesGenericAttentionPos θ.sumFst.ofPos R)
    (hθm : SmallWritesGenericGated θ.sumSnd) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℝ),
      funDim (Arch.attentionPosGated sees σ id H dh hid K b) 1 (θ.smallWrites τ)
          + (Fintype.card d ^ 2
            + (∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
        = Module.finrank ℝ
            (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
              dIn dOut) := by
  classical
  -- the flat directions of `J_0` lie in the range `V` of the linear map
  -- `(X, (Γ, Γ'), α) ↦ (E X, 0, 0, −X D) + sumInl (headDirQK θ_A Γ + headDirVO θ_A Γ')
  -- + sumInr (rescaleDir θ_B α)`, `Γ ℓ i ∈ C(R ℓ)`, the head part read with the kernel
  -- (the first theorem)
  let Φ := (flatEDLin_dgp θ).coprod
    ((sumInlLin_dgp.comp ((Params.posEquiv K b).toLinearMap ∘ₗ
        (((headDirQKLin_dgp θ.sumFst.ofPos) ∘ₗ commIncl_dgp R).coprod
          (headDirVOLin_dgp θ.sumFst.ofPos)))).coprod
      (sumInrLin_dgp.comp (rescaleDirLin_dgp θ.sumSnd)))
  have hV : ∀ η, (∀ x, smallWritesLimit (Arch.attentionPosGated sees σ id H dh hid K b) θ η x
      = 0) → η ∈ LinearMap.range Φ := by
    intro η hη
    obtain ⟨X, Γ, Γ', α, hΓR, hE, hD, hr, hw, hg, hv, hwr⟩ :=
      smallWritesLimit_eq_zero_attentionPosGated K b hσ hU t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1
        hK2 θ hθa hθm η hη
    -- the reads and the writes of the heads, read on the first part of `η`
    simp only [Params.ofPos_read, Params.ofPos_write] at hr hw
    refine ⟨(X, ((fun ℓ i => ⟨Γ ℓ i, hΓR ℓ i⟩, Γ'), α)), ?_⟩
    apply Params.ext'
    · show θ.E * X + ((0 + 0 : Matrix dIn d ℝ) + 0) = η.E
      rw [add_zero, add_zero, add_zero, hE]
    · intro ℓ
      ext a p
      rcases p with j | i | i
      · -- a column of a head
        show (0 : ℝ) + (((headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').toPos
          K b).read ℓ a j + 0) = η.read ℓ a (Sum.inl j)
        rw [Params.toPos_read, zero_add, add_zero]
        exact (congrFun (congrFun (hr ℓ) a) j).symm
      · -- the gate column of a hidden unit
        show (0 : ℝ) + (0 + 0) = η.read ℓ a (Sum.inr (Sum.inl i))
        rw [add_zero, add_zero]
        exact (hg ℓ i a).symm
      · -- the value column of a hidden unit
        show (0 : ℝ) + (0 + -(α ℓ i) * θ.sumSnd.read ℓ a (Sum.inr i))
          = η.read ℓ a (Sum.inr (Sum.inr i))
        rw [zero_add, zero_add]
        exact (hv ℓ i a).symm
    · intro ℓ
      ext p b'
      rcases p with j | i
      · show (0 : ℝ) + (((headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').toPos
          K b).write ℓ j b' + 0) = η.write ℓ (Sum.inl j) b'
        rw [Params.toPos_write, zero_add, add_zero]
        exact (congrFun (congrFun (hw ℓ) j) b').symm
      · show (0 : ℝ) + (0 + α ℓ i * θ.sumSnd.write ℓ i b') = η.write ℓ (Sum.inr i) b'
        rw [zero_add, zero_add]
        exact (hwr ℓ i b').symm
    · show -(X * θ.D) + ((0 + 0 : Matrix d dOut ℝ) + 0) = η.D
      rw [add_zero, add_zero, add_zero, hD]
  -- `dim V ≤ d² + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) + ∑_ℓ d_hidden,ℓ`, the dimension of the domain
  have hdim : Module.finrank ℝ (LinearMap.range Φ)
      ≤ Fintype.card d ^ 2 + (∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
        + ∑ ℓ, Fintype.card (hid ℓ)) := by
    have h := LinearMap.finrank_range_le Φ
    rwa [Module.finrank_prod, Module.finrank_prod, Module.finrank_matrix, Module.finrank_self,
      mul_one, ← sq, finrank_heads_dgp, finrank_hidFun_dgp] at h
  -- `≥`: "The rank" of the proof of Lemma A.27, with analytic blocks
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_sum
      (analyticOnNhd_f_attentionPos (T := T) (d := d) sees id H dh K b ℓ)
      (analyticOnNhd_f_gated hσa ℓ)
  -- `≤`: the upper bound for residual networks, as `θ ↦ θ_τ` changes neither `E` nor the
  -- reads; no value column of a read vanishes since no value column of `E W_read^ℓ` does
  have hval : ∀ ℓ i, (fun k => θ.sumSnd.read ℓ k (Sum.inr i)) ≠ 0 := by
    intro ℓ i h0
    apply hθm.value_ne_zero ℓ i
    funext a
    show ∑ k, θ.sumSnd.E a k * θ.sumSnd.read ℓ k (Sum.inr i) = 0
    exact Finset.sum_eq_zero fun k _ => by
      rw [show θ.sumSnd.read ℓ k (Sum.inr i) = 0 from congrFun h0 k, mul_zero]
  -- the rank conditions on the heads, read on `θ.sumFst` (that is `θ.sumFst.ofPos`)
  have hE' : θ.sumFst.E.rank = Fintype.card d := by
    have h := hθa.rank_E
    rw [Params.ofPos_E] at h
    exact h
  have hQ' : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
        = Fintype.card (dh ℓ) := fun ℓ i => by
    have h := hθa.rank_Q ℓ i
    rw [Params.ofPos_read] at h
    exact h
  have hV' : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ) := fun ℓ i => by
    have h := hθa.rank_V ℓ i
    rw [Params.ofPos_read] at h
    exact h
  filter_upwards [eventually_funDim_smallWrites_ge
    (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) θ rfl hf _ hV] with τ hτ
  have hle := funDim_add_le_residual_attentionPosGated K b R hcomm (θ.smallWrites τ) hE' hQ'
    hV' hval
  omega

/-! ### Helpers: generic parameters -/

omit [Fintype T] in
/-- Helper (as `rank_eq_of_isUnit_det_submatrix_dtg`): a matrix with `d` columns has rank `d`
if some `d` of its rows form an invertible matrix. -/
private theorem rank_eq_of_isUnit_det_submatrix_dgp {m : Type*} (M : Matrix m d ℝ) (ρ : d ↪ m)
    (h : IsUnit (M.submatrix ρ id).det) : M.rank = Fintype.card d :=
  le_antisymm (Matrix.rank_le_card_width M)
    ((Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 h)).symm.le.trans
      (Matrix.rank_submatrix_le M ρ id))

/-- Helper (as `ae_smallWritesGenericGated_dtg`, which does not use a token): the conditions of
Lemma A.27 for gated blocks hold at generic parameters. -/
private theorem ae_smallWritesGenericGated_dgp
    (μ : Measure (Params (Arch.gated (T := T) (d := d) σ id hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∀ᵐ θ ∂μ, SmallWritesGenericGated θ := by
  classical
  -- two distinct coordinates of `h`, two distinct input coordinates, one output coordinate
  obtain ⟨k₁, k₂, hk⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card d by omega)
  obtain ⟨a₁, a₂, ha⟩ :=
    Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card dIn by omega)
  obtain ⟨o₀⟩ : Nonempty dOut := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨ρE⟩ := Function.Embedding.nonempty_of_card_le hdIn
  obtain ⟨cD⟩ := Function.Embedding.nonempty_of_card_le hdOut
  -- the parameters with all entries `1`
  let θ₁ : Params (Arch.gated (T := T) (d := d) σ id hid) dIn dOut :=
    ⟨Matrix.of fun _ _ => 1, fun _ => Matrix.of fun _ _ => 1, fun _ => Matrix.of fun _ _ => 1,
      Matrix.of fun _ _ => 1⟩
  -- the ranks of `E` and `D`: invertible `d × d` minors
  have h2 := ae_isUnit_det_submatrix μ
  -- the rows of `W_write^ℓ D` are nonzero: their entries at `o₀` are
  have h3 : ∀ᵐ θ ∂μ, ∀ ℓ (i : hid ℓ), (θ.write ℓ * θ.D) i o₀ ≠ 0 := by
    refine ae_all_iff.2 fun ℓ => ae_all_iff.2 fun i => ?_
    exact ae_ne_zero_of_analytic μ
      (analyticOnNhd_write_mul_D (A := Arch.gated (T := T) (d := d) σ id hid) (dIn := dIn) ℓ i
        o₀)
      ⟨θ₁, sum_one_mul_one_ne_zero hd⟩
  -- the gate and value columns of `E W_read^ℓ` are nonzero: their entries at `a₁` are
  have h4 : ∀ᵐ θ ∂μ, ∀ ℓ (j : hid ℓ ⊕ hid ℓ), (θ.E * θ.read ℓ) a₁ j ≠ 0 := by
    refine ae_all_iff.2 fun ℓ => ae_all_iff.2 fun j => ?_
    exact ae_ne_zero_of_analytic μ
      (analyticOnNhd_E_mul_read (A := Arch.gated (T := T) (d := d) σ id hid) (dOut := dOut) ℓ
        a₁ j)
      ⟨θ₁, sum_one_mul_one_ne_zero hd⟩
  -- two gate columns, of the same block or of two blocks, are not collinear: a `2 × 2` minor
  -- does not vanish
  have hC : ∀ ℓ (a : dIn) (j : hid ℓ ⊕ hid ℓ), AnalyticOnNhd ℝ
      (fun θ : Params (Arch.gated (T := T) (d := d) σ id hid) dIn dOut =>
        (θ.E * θ.read ℓ) a j) Set.univ := fun ℓ a j =>
    analyticOnNhd_E_mul_read (A := Arch.gated (T := T) (d := d) σ id hid) (dOut := dOut) ℓ a j
  have h5 : ∀ᵐ θ ∂μ, ∀ p q : (Σ ℓ, hid ℓ), p ≠ q →
      (θ.E * θ.read p.1) a₁ (Sum.inl p.2) * (θ.E * θ.read q.1) a₂ (Sum.inl q.2)
        - (θ.E * θ.read q.1) a₁ (Sum.inl q.2) * (θ.E * θ.read p.1) a₂ (Sum.inl p.2) ≠ 0 := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
    by_cases hpq : p = q
    · exact Filter.Eventually.of_forall fun _ h _ => absurd hpq h
    · -- the gate column of unit `p` of the read is column `p` of `W₀`, all other columns `0`
      obtain ⟨E₀, W₀, hEW⟩ := exists_minor_ne_zero (q := Σ ℓ, hid ℓ) ha hk hpq
      let θ₀ : Params (Arch.gated (T := T) (d := d) σ id hid) dIn dOut :=
        ⟨E₀, fun ℓ => Matrix.of fun k j => Sum.elim (fun i => W₀ k ⟨ℓ, i⟩) (fun _ => 0) j, 0,
          0⟩
      have hg := ((hC p.1 a₁ (Sum.inl p.2)).mul (hC q.1 a₂ (Sum.inl q.2))).sub
        ((hC q.1 a₁ (Sum.inl q.2)).mul (hC p.1 a₂ (Sum.inl p.2)))
      exact (ae_ne_zero_of_analytic μ hg ⟨θ₀, hEW⟩).mono fun _ h _ => h
  filter_upwards [h2, h3, h4, h5] with θ h2 h3 h4 h5
  refine ⟨rank_eq_of_isUnit_det_submatrix_dgp θ.E ρE (h2.2.2.1 ρE),
    rank_eq_card_of_isUnit_det θ.D cD (h2.2.1 cD), fun ℓ i hi => h3 ℓ i (congrFun hi o₀),
    fun ℓ i hi => h4 ℓ (Sum.inl i) (congrFun hi a₁), ?_,
    fun ℓ i hi => h4 ℓ (Sum.inr i) (congrFun hi a₁)⟩
  -- if `c_p = r c_q`, the minor of the gate columns `p`, `q` vanishes
  intro p q hpq r hr
  have e1 : (θ.E * θ.read p.1) a₁ (Sum.inl p.2) = r * (θ.E * θ.read q.1) a₁ (Sum.inl q.2) :=
    congrFun hr a₁
  have e2 : (θ.E * θ.read p.1) a₂ (Sum.inl p.2) = r * (θ.E * θ.read q.1) a₂ (Sum.inl q.2) :=
    congrFun hr a₂
  apply h5 p q hpq
  rw [e1, e2]
  ring

/-- **The conditions of the proof hold at generic parameters,** for `d_in, d_out ≥ d ≥ 2`,
heads of width `1 ≤ d_h ≤ d`, invertible matrices `R ℓ` and blocks of any widths. -/
theorem ae_smallWritesGeneric_attentionPosGated
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det) :
    ∀ᵐ θ ∂μ, SmallWritesGenericAttentionPos θ.sumFst.ofPos R
      ∧ SmallWritesGenericGated θ.sumSnd := by
  -- the conditions on the heads hold for the first part of generic parameters (moved to the
  -- parameters of `Arch.attention` by the continuous linear equivalence `ofPos`, which maps an
  -- additive Haar measure to one), those on the hidden units for the second part
  -- (`Generic/Sum.lean`)
  let e : Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut
      ≃L[ℝ] Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut :=
    (Params.posEquiv K b).symm.toContinuousLinearEquiv
  have hA : ∀ᵐ θ' ∂(Measure.addHaar :
      Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut)),
      SmallWritesGenericAttentionPos (Params.ofPos (K := K) (b := b) θ') R :=
    ae_of_ae_map e.continuous.measurable.aemeasurable
      (ae_smallWritesGenericAttentionPos (Measure.addHaar.map e) hd hdIn hdOut hdh hdh0 R hR)
  exact (ae_sumFst μ hA).and
    (ae_sumSnd μ (ae_smallWritesGenericGated_dgp Measure.addHaar hd hdIn hdOut))

/-- **Theorem 2 of the note, attention blocks with a position kernel and gated blocks, without
normalization:** at almost every parameter the residual network has the functional dimension `P −
d² − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) − ∑_ℓ d_hidden,ℓ`. -/
theorem ae_funDim_attentionPosGated_residual [DecidableEq T]
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ
        + (Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ
          (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
            dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- one parameter `θ₀` with the conditions of the proof, and one small `τ ≠ 0`:
  -- `fd(θ₀_τ) = P − d² − s`
  obtain ⟨θ₀, hθa, hθm⟩ :=
    (ae_smallWritesGeneric_attentionPosGated K b μ hd hdIn hdOut hdh hdh0 R hR).exists
  obtain ⟨τ, hτ⟩ := (eventually_funDim_smallWrites_attentionPosGated K b hσ hσa hU t s₁ s₂ h1
    h2 htt ht1 ht2 R hR hK1 hK2 hcomm θ₀ hθa hθm).exists
  -- at almost every `θ`, `fd(θ) ≥ fd(θ₀_τ)` (analytic blocks) and `fd(θ) ≤ P − d² − s`
  filter_upwards [ae_funDim_ge (Arch.attentionPosGated sees σ id H dh hid K b) 1
      (fun ℓ => analyticOnNhd_f_sum
        (analyticOnNhd_f_attentionPos (T := T) (d := d) sees id H dh K b ℓ)
        (analyticOnNhd_f_gated hσa ℓ)) analyticOnNhd_id μ (θ₀.smallWrites τ),
    ae_funDim_add_le_residual_attentionPosGated K b R hcomm μ hdIn hdh] with θ hge hle
  omega

/-- **Theorem 2 of the note, the gain, without normalization:** if moreover every block has total
width `H d_h + d_hidden ≥ d`, at almost every parameter the skips raise the functional dimension
by at least `L d²`. -/
theorem ae_funDim_attentionPosGated_residual_ge_add [DecidableEq T]
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' dIn dOut (Σ ℓ, hid ℓ))
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (hW : ∀ ℓ,
      Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ) + Fintype.card (hid ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ id H dh hid K b) 0 θ
        + L * Fintype.card d ^ 2
      ≤ funDim (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- `fd₁ = P − d² − s` and `fd₀ ≤ P − (L + 1) d² − s`
  filter_upwards [ae_funDim_attentionPosGated_residual K b hσ hσa hU μ hd hdIn hdOut hdh hdh0
      t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm,
    ae_funDim_add_le_skipless_attentionPosGated K b R hcomm μ hdIn hdh hW] with θ he hle
  rw [add_one_mul] at hle
  omega

/-- **Theorem 2 of the note for attention blocks with a position kernel and SwiGLU blocks, without
normalization:** at almost every parameter the residual network has the functional dimension `P −
d² − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) − ∑_ℓ d_hidden,ℓ`. -/
theorem ae_funDim_attentionPos_swiglu_residual [DecidableEq T]
    (μ : Measure (Params
      (Arch.attentionPosGated (T := T) (d := d) sees silu id H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees silu id H dh hid K b) 1 θ
        + (Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ
          (Params (Arch.attentionPosGated (T := T) (d := d) sees silu id H dh hid K b)
            dIn dOut) := by
  exact ae_funDim_attentionPosGated_residual K b hasDerivAt_silu analyticOnNhd_silu
    (silu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hdh hdh0 t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1
    hK2 hcomm

/-- **Theorem 2 of the note for attention blocks with a position kernel and GeGLU blocks, without
normalization:** at almost every parameter the residual network has the functional dimension `P −
d² − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) − ∑_ℓ d_hidden,ℓ`. -/
theorem ae_funDim_attentionPos_geglu_residual [DecidableEq T]
    (μ : Measure (Params
      (Arch.attentionPosGated (T := T) (d := d) sees gelu id H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees gelu id H dh hid K b) 1 θ
        + (Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ
          (Params (Arch.attentionPosGated (T := T) (d := d) sees gelu id H dh hid K b)
            dIn dOut) := by
  exact ae_funDim_attentionPosGated_residual K b hasDerivAt_gelu analyticOnNhd_gelu
    (gelu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hdh hdh0 t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1
    hK2 hcomm

end Skips

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### Rotary embeddings with the standard angles, and SwiGLU blocks -/

variable {n L : ℕ} {d dIn dOut : Type*} [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : Fin (n + 3) → Fin (n + 3) → Prop} [DecidableRel sees]
variable {H hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (hid ℓ)]

/-- **Theorem 2 of the note for a transformer with rotary embeddings and SwiGLU blocks, without
normalization:** `L` blocks in any order, the attention blocks with heads of width `d_h = 2 m_ℓ ≥
2` and rotary embeddings with the angles `10000^{−2j/d_h}`, the MLP blocks SwiGLU, on the tokens
at the positions `0, 1, 2, …`, where token `2` sees the tokens `0`, `1` and itself. At almost
every parameter `fd + (d² + ∑_ℓ H_ℓ (d_{h,ℓ} + d_{h,ℓ}²) + ∑_ℓ d_hidden,ℓ) = P`. -/
theorem ae_funDim_attentionRotaryStandard_swiglu_residual (m : Fin L → ℕ)
    (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPosGated (T := Fin (n + 3)) (d := d) sees silu
      id H (fun ℓ => Fin (m ℓ) × Fin 2) hid
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d)
    (hm : ∀ ℓ, 0 < m ℓ) (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees silu id H
          (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ
        + (Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params (Arch.attentionPosGated (T := Fin (n + 3)) (d := d) sees silu
      id H (fun ℓ => Fin (m ℓ) × Fin 2) hid
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut) := by
  -- the rotary matrices are orthogonal, hence invertible
  have hR : ∀ ℓ, rotaryPow (standardAngle (m ℓ)) 1 * (rotaryPow (standardAngle (m ℓ)) 1)ᵀ = 1 :=
    fun ℓ => rotaryPow_one_mul_transpose (standardAngle (m ℓ))
  have hdet : ∀ ℓ, IsUnit (rotaryPow (standardAngle (m ℓ)) 1).det := fun ℓ =>
    Matrix.isUnit_det_of_right_inverse (hR ℓ)
  -- the commutant of `rotaryPow (standardAngle (m ℓ)) 1` has dimension `2 m ℓ`, and
  -- `d_{h,ℓ} = |Fin (m ℓ) × Fin 2| = 2 m ℓ`
  have hc : ∀ ℓ, Module.finrank ℝ (commutant (rotaryPow (standardAngle (m ℓ)) 1)) = 2 * m ℓ :=
    fun ℓ => by
      rw [finrank_commutant_rotaryPow (standardAngle (m ℓ)) (sin_standardAngle_ne_zero (m ℓ))
        (cos_standardAngle_ne (m ℓ)), Fintype.card_fin]
  have hcard : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) = 2 * m ℓ := fun ℓ => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hdh' : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) ≤ Fintype.card d := fun ℓ =>
    (hcard ℓ).symm ▸ hdh ℓ
  have hdh0 : ∀ ℓ, 0 < Fintype.card (Fin (m ℓ) × Fin 2) := fun ℓ => by
    rw [hcard ℓ]; have := hm ℓ; omega
  -- the tokens `2, 1, 0` sit at the positions `2, 1, 0`, so `1` and `0` differ from `2`
  have hp1 : (2 : Fin (n + 3)).val = (1 : Fin (n + 3)).val + 1 := by simp
  have hp2 : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val + 2 := by simp
  have h1 : (1 : Fin (n + 3)) ≠ 2 := fun h => by
    have := congrArg Fin.val h
    omega
  have h2 : (0 : Fin (n + 3)) ≠ 2 := fun h => by
    have := congrArg Fin.val h
    omega
  -- the kernel of block `ℓ` at `(2, 1)` is `R ℓ`, at `(2, 0)` it is `R ℓ * R ℓ`
  have hK1 : ∀ ℓ, rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val 2 1
      = rotaryPow (standardAngle (m ℓ)) 1 := fun ℓ =>
    (rotKernel_eq_pow _ (hR ℓ) Fin.val 2 1 1 hp1).trans (pow_one _)
  have hK2 : ∀ ℓ, rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val 2 0
      = rotaryPow (standardAngle (m ℓ)) 1 * rotaryPow (standardAngle (m ℓ)) 1 := fun ℓ =>
    (rotKernel_eq_pow _ (hR ℓ) Fin.val 2 0 2 hp2).trans (pow_two _)
  -- a matrix commuting with `R ℓ` commutes with every kernel of block `ℓ`
  have hcomm : ∀ ℓ (Γ : Matrix (Fin (m ℓ) × Fin 2) (Fin (m ℓ) × Fin 2) ℝ),
      Γ * rotaryPow (standardAngle (m ℓ)) 1 = rotaryPow (standardAngle (m ℓ)) 1 * Γ →
      ∀ t' s', sees t' s' → Γ * rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val t' s'
        = rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val t' s' * Γ :=
    fun ℓ Γ hΓ t' s' _ => commute_rotKernel _ (hR ℓ) Γ hΓ Fin.val t' s'
  have h := ae_funDim_attentionPosGated_residual (dh := fun ℓ => Fin (m ℓ) × Fin 2)
    (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b hasDerivAt_silu
    analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hdh' hdh0 2 1 0 h1 h2 h22
    h21 h20 (fun ℓ => rotaryPow (standardAngle (m ℓ)) 1) hdet hK1 hK2 hcomm
  filter_upwards [h] with θ hθ
  simp only [hc, hcard] at hθ
  exact hθ

/-- **The gain for a transformer with rotary embeddings and SwiGLU blocks, without
normalization:** if moreover every block has total width `H d_h + d_hidden ≥ d`, at almost every
parameter the skips raise the functional dimension by at least `L d²`. -/
theorem ae_funDim_attentionRotaryStandard_swiglu_residual_ge_add (m : Fin L → ℕ)
    (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPosGated (T := Fin (n + 3)) (d := d) sees silu
      id H (fun ℓ => Fin (m ℓ) × Fin 2) hid
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d)
    (hm : ∀ ℓ, 0 < m ℓ)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * (2 * m ℓ) + Fintype.card (hid ℓ))
    (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees silu id H
          (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 0 θ
        + L * Fintype.card d ^ 2
      ≤ funDim (Arch.attentionPosGated sees silu id H
          (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ := by
  -- the rotary matrices are orthogonal, hence invertible
  have hR : ∀ ℓ, rotaryPow (standardAngle (m ℓ)) 1 * (rotaryPow (standardAngle (m ℓ)) 1)ᵀ = 1 :=
    fun ℓ => rotaryPow_one_mul_transpose (standardAngle (m ℓ))
  have hdet : ∀ ℓ, IsUnit (rotaryPow (standardAngle (m ℓ)) 1).det := fun ℓ =>
    Matrix.isUnit_det_of_right_inverse (hR ℓ)
  -- `d_{h,ℓ} = |Fin (m ℓ) × Fin 2| = 2 m ℓ`
  have hcard : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) = 2 * m ℓ := fun ℓ => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hdh' : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) ≤ Fintype.card d := fun ℓ =>
    (hcard ℓ).symm ▸ hdh ℓ
  have hdh0 : ∀ ℓ, 0 < Fintype.card (Fin (m ℓ) × Fin 2) := fun ℓ => by
    rw [hcard ℓ]; have := hm ℓ; omega
  have hW' : ∀ ℓ, Fintype.card d
      ≤ Fintype.card (H ℓ) * Fintype.card (Fin (m ℓ) × Fin 2) + Fintype.card (hid ℓ) :=
    fun ℓ => (hcard ℓ).symm ▸ hW ℓ
  -- the tokens `2, 1, 0` sit at the positions `2, 1, 0`, so `1` and `0` differ from `2`
  have hp1 : (2 : Fin (n + 3)).val = (1 : Fin (n + 3)).val + 1 := by simp
  have hp2 : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val + 2 := by simp
  have h1 : (1 : Fin (n + 3)) ≠ 2 := fun h => by
    have := congrArg Fin.val h
    omega
  have h2 : (0 : Fin (n + 3)) ≠ 2 := fun h => by
    have := congrArg Fin.val h
    omega
  -- the kernel of block `ℓ` at `(2, 1)` is `R ℓ`, at `(2, 0)` it is `R ℓ * R ℓ`
  have hK1 : ∀ ℓ, rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val 2 1
      = rotaryPow (standardAngle (m ℓ)) 1 := fun ℓ =>
    (rotKernel_eq_pow _ (hR ℓ) Fin.val 2 1 1 hp1).trans (pow_one _)
  have hK2 : ∀ ℓ, rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val 2 0
      = rotaryPow (standardAngle (m ℓ)) 1 * rotaryPow (standardAngle (m ℓ)) 1 := fun ℓ =>
    (rotKernel_eq_pow _ (hR ℓ) Fin.val 2 0 2 hp2).trans (pow_two _)
  -- a matrix commuting with `R ℓ` commutes with every kernel of block `ℓ`
  have hcomm : ∀ ℓ (Γ : Matrix (Fin (m ℓ) × Fin 2) (Fin (m ℓ) × Fin 2) ℝ),
      Γ * rotaryPow (standardAngle (m ℓ)) 1 = rotaryPow (standardAngle (m ℓ)) 1 * Γ →
      ∀ t' s', sees t' s' → Γ * rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val t' s'
        = rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val t' s' * Γ :=
    fun ℓ Γ hΓ t' s' _ => commute_rotKernel _ (hR ℓ) Γ hΓ Fin.val t' s'
  exact ae_funDim_attentionPosGated_residual_ge_add (dh := fun ℓ => Fin (m ℓ) × Fin 2)
    (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b hasDerivAt_silu
    analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hdh' hdh0 hW' 2 1 0 h1 h2
    h22 h21 h20 (fun ℓ => rotaryPow (standardAngle (m ℓ)) 1) hdet hK1 hK2 hcomm

end Skips
