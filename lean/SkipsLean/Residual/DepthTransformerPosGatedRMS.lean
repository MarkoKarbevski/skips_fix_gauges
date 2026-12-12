import SkipsLean.Residual.DepthAttentionPosRMSDim
import SkipsLean.Residual.DepthTransformerGatedRMS
import SkipsLean.Dimension.UpperBoundTransformerPosGated
import SkipsLean.Symmetry.RotaryCommutant

/-!
# Residual networks of attention blocks with a position kernel and gated blocks, pre-RMSNorm

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 2, for the gated MLP blocks (SwiGLU, GeGLU) among "the MLP blocks
allowed there": "both statements hold with `s` counting `d_h² + c_R` for every head". Its proof
(Section 6 of the note) is that of Lemma A.27 of the skips paper with Step 2 of the note for the
heads of all blocks; the gated units are treated as there, on the inputs with equal tokens.

Here, under pre-RMSNorm with `ε > 0`, for `Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b`
(`Network/TransformerPos.lean`): `L` blocks, block `ℓ` with the heads `H ℓ` of width `dh ℓ` and
the gated hidden units `hid ℓ`, a matrix `R ℓ` for every block, and a token `t` that sees itself
and two other tokens `s₁`, `s₂` with `K ℓ t s₁ = R ℓ` and `K ℓ t s₂ = R ℓ * R ℓ`. Stated for
every gate that satisfies the conclusion of Lemma B.3 (`GatedUnitsRescale`) for the hidden units
of all blocks together. The conditions on `θ` are those of the two kinds of block:
`SmallWritesGenericAttentionPosRMS θ.sumFst.ofPos R` and `SmallWritesGenericGatedRMS θ.sumSnd`.
The twins without a kernel: `Residual/DepthTransformerGatedRMS.lean`.
-/

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)] {σ σ' : ℝ → ℝ} {ε : ℝ}
variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)

/-! ### Helpers: curves of matrices -/

/-- Helper (as `hasDerivAt_line_dtgr` of `Residual/DepthTransformerGatedRMS.lean`): a line
`τ ↦ M + τ N` of matrices has the derivative `N`. -/
private theorem hasDerivAt_line_gpr {m n : Type*} [Fintype m] [Fintype n] (M N : Matrix m n ℝ) :
    HasDerivAt (fun τ : ℝ => M + τ • N) N 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add M
  rw [one_smul] at h
  exact h

/-- Helper (as `hasDerivAt_mul_dtgr`): the product rule for two matrix curves, entry by entry. -/
private theorem hasDerivAt_mul_gpr {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ} {A' : Matrix m n ℝ} {B' : Matrix n p ℝ}
    (hA : HasDerivAt A A' 0) (hB : HasDerivAt B B' 0) :
    HasDerivAt (fun τ => A τ * B τ) (A' * B 0 + A 0 * B') 0 := by
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun c => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA a) b).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB b) c)
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact h

/-- Helper (as `hasDerivAt_affine_dtgr`): `τ ↦ a + τ b` has the derivative `b` at `0`. -/
private theorem hasDerivAt_affine_gpr (a b : ℝ) : HasDerivAt (fun τ : ℝ => a + τ * b) b 0 := by
  have h := ((hasDerivAt_id' (x := (0 : ℝ))).mul_const b).const_add a
  rw [one_mul] at h
  exact h

/-! ### Helpers: the derivative of the wide block, for any blocks and for a sum of two kinds -/

/-- Helper (as `blockSum_dtgr`): the derivative of the wide block `n ↦ ∑_ℓ f_ℓ(n W_read^ℓ)
W_write^ℓ` along the reads and the writes of `η`, at the input `n`. -/
private noncomputable def blockSum_gpr (A : Arch T d L) (θ η : Params A dIn dOut)
    (n : Matrix T d ℝ) : Matrix T d ℝ :=
  ∑ ℓ, (fderiv ℝ (A.f ℓ) (n * θ.read ℓ) (n * η.read ℓ) * θ.write ℓ
    + A.f ℓ (n * θ.read ℓ) * η.write ℓ)

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- Helper: the limit `J_0` written with `blockSum_gpr` (by definition). -/
private theorem smallWritesLimitNorm_eq_gpr {A : Arch T d L} (θ η : Params A dIn dOut)
    (x : Matrix T dIn ℝ) :
    smallWritesLimitNorm A θ η x
      = fderiv ℝ A.χ (x * θ.E) (x * η.E + blockSum_gpr A θ η (A.χ (x * θ.E))) * θ.D
        + A.χ (x * θ.E) * η.D := rfl

omit [DecidableEq d] in
/-- Helper (as `hasDerivAt_block_dtgr`): the term of block `ℓ` along a line of reads and
writes, `τ ↦ f_ℓ(n (R + τ R')) (W + τ W')`, has at `τ = 0` the derivative
`D f_ℓ(n R)(n R') W + f_ℓ(n R) W'` (chain rule). -/
private theorem hasDerivAt_block_gpr {A : Arch T d L} (ℓ : Fin L)
    (hd : Differentiable ℝ (A.f ℓ)) (n : Matrix T d ℝ) (R R' : Matrix d (A.r ℓ) ℝ)
    (W W' : Matrix (A.w ℓ) d ℝ) :
    HasDerivAt (fun τ : ℝ => A.f ℓ (n * (R + τ • R')) * (W + τ • W'))
      (fderiv ℝ (A.f ℓ) (n * R) (n * R') * W + A.f ℓ (n * R) * W') 0 := by
  -- the line `τ ↦ n (R + τ R')` has the derivative `n R'`
  have hl : HasDerivAt (fun τ : ℝ => n * (R + τ • R')) (n * R') 0 :=
    (hasDerivAt_mul_gpr (hasDerivAt_const (0 : ℝ) n) (hasDerivAt_line_gpr R R')).congr_deriv
      (by simp only [Matrix.zero_mul, zero_add])
  -- the chain rule through `f_ℓ`
  have hc := (hd (n * R)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
    (by rw [zero_smul, add_zero])
  have hc' : HasDerivAt (fun τ : ℝ => A.f ℓ (n * (R + τ • R')))
      (fderiv ℝ (A.f ℓ) (n * R) (n * R')) 0 := hc
  -- the product rule with the write
  have h := hasDerivAt_mul_gpr hc' (hasDerivAt_line_gpr W W')
  exact h.congr_deriv (by simp only [zero_smul, add_zero])

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `blockSum_sum_dtgr`): for a network with two kinds of block, the derivative of the
wide block is that of the first part plus that of the second part. -/
private theorem blockSum_sum_gpr {A B : Arch T d L} (hA : ∀ ℓ, Differentiable ℝ (A.f ℓ))
    (hB : ∀ ℓ, Differentiable ℝ (B.f ℓ)) (θ η : Params (A.sum B) dIn dOut) (n : Matrix T d ℝ) :
    blockSum_gpr (A.sum B) θ η n
      = blockSum_gpr A θ.sumFst η.sumFst n + blockSum_gpr B θ.sumSnd η.sumSnd n := by
  unfold blockSum_gpr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  -- along the line of reads and writes, block `ℓ` of the sum is the sum of its two parts
  have hcurve : ∀ τ : ℝ,
      (A.sum B).f ℓ (n * (θ.read ℓ + τ • η.read ℓ)) * (θ.write ℓ + τ • η.write ℓ)
        = A.f ℓ (n * (θ.sumFst.read ℓ + τ • η.sumFst.read ℓ))
            * (θ.sumFst.write ℓ + τ • η.sumFst.write ℓ)
          + B.f ℓ (n * (θ.sumSnd.read ℓ + τ • η.sumSnd.read ℓ))
            * (θ.sumSnd.write ℓ + τ • η.sumSnd.write ℓ) := by
    intro τ
    rw [f_sum_mul]
    rfl
  have h1 := hasDerivAt_block_gpr ℓ (differentiable_f_sum (hA ℓ) (hB ℓ)) n (θ.read ℓ) (η.read ℓ)
    (θ.write ℓ) (η.write ℓ)
  have h2 := (hasDerivAt_block_gpr ℓ (hA ℓ) n (θ.sumFst.read ℓ) (η.sumFst.read ℓ)
    (θ.sumFst.write ℓ) (η.sumFst.write ℓ)).add (hasDerivAt_block_gpr ℓ (hB ℓ) n
      (θ.sumSnd.read ℓ) (η.sumSnd.read ℓ) (θ.sumSnd.write ℓ) (η.sumSnd.write ℓ))
  exact h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall hcurve))

/-- Helper (as `analyticOnNhd_clm_apply_dtgr`): an analytic family of continuous linear maps,
applied to an analytic family of vectors, is analytic. -/
private theorem analyticOnNhd_clm_apply_gpr {X E F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {J : X → E →L[ℝ] F} {v : X → E} {s : Set X} (hJ : AnalyticOnNhd ℝ J s)
    (hv : AnalyticOnNhd ℝ v s) : AnalyticOnNhd ℝ (fun x => J x (v x)) s :=
  fun x hx => ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear (J x, v x)).comp₂
    (hJ x hx) (hv x hx)

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `analyticOnNhd_blockSum_dtgr`, for any analytic blocks): `n ↦ D_θ g(n) η` is
real-analytic. -/
private theorem analyticOnNhd_blockSum_gpr {A : Arch T d L}
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ η : Params A dIn dOut) :
    AnalyticOnNhd ℝ (blockSum_gpr A θ η) Set.univ := by
  unfold blockSum_gpr
  refine Finset.analyticOnNhd_fun_sum _ fun ℓ _ => ?_
  have hr : AnalyticOnNhd ℝ (fun n : Matrix T d ℝ => n * θ.read ℓ) Set.univ :=
    analyticOnNhd_matrix_mul analyticOnNhd_id analyticOnNhd_const
  have he : AnalyticOnNhd ℝ (fun n : Matrix T d ℝ => n * η.read ℓ) Set.univ :=
    analyticOnNhd_matrix_mul analyticOnNhd_id analyticOnNhd_const
  -- `n ↦ D f_ℓ(n W_read)(n η_read)`
  have h1 := analyticOnNhd_clm_apply_gpr ((hf ℓ).fderiv.comp hr (Set.mapsTo_univ _ _)) he
  -- `n ↦ f_ℓ(n W_read)`
  have h2 := (hf ℓ).comp hr (Set.mapsTo_univ _ _)
  exact (analyticOnNhd_matrix_mul h1 analyticOnNhd_const).add
    (analyticOnNhd_matrix_mul h2 analyticOnNhd_const)

omit [Fintype T] [DecidableEq d] in
/-- Helper (as `rmsNorm_zero_dtgr`): `N_ε(0) = 0`. -/
private theorem rmsNorm_zero_gpr : rmsNorm ε (0 : Matrix T d ℝ) = 0 := by
  ext t k
  simp [rmsNorm, rmsRow]

/-! ### Helpers: the gated part -/

omit [DecidableEq d] in
/-- Helper (as `fderiv_f_gated_apply_dtgr`): the derivative of the map of a gated block at `M`
along `N`: entry `(t, i)` is `σ'(M_{t, g i}) N_{t, g i} M_{t, v i} + σ(M_{t, g i}) N_{t, v i}`. -/
private theorem fderiv_f_gated_apply_gpr (hσ : ∀ z, HasDerivAt σ (σ' z) z) (ℓ : Fin L)
    (M N : Matrix T (hid ℓ ⊕ hid ℓ) ℝ) (t : T) (i : hid ℓ) :
    fderiv ℝ ((Arch.gated (T := T) (d := d) σ (rmsNorm ε) hid).f ℓ) M N t i
      = σ' (M t (Sum.inl i)) * N t (Sum.inl i) * M t (Sum.inr i)
        + σ (M t (Sum.inl i)) * N t (Sum.inr i) := by
  have hd := differentiable_f_gated (T := T) (d := d) (χ := rmsNorm ε) (hid := hid)
    (fun z => (hσ z).differentiableAt) ℓ
  -- the chain rule along the line `τ ↦ M + τ N`
  have h1 := (hd M).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line_gpr M N)
    (by rw [zero_smul, add_zero])
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 t) i
  -- the same derivative computed on the entry `(t, i)`
  have h3 : HasDerivAt (fun τ : ℝ => σ (M t (Sum.inl i) + τ * N t (Sum.inl i))
      * (M t (Sum.inr i) + τ * N t (Sum.inr i)))
      (σ' (M t (Sum.inl i)) * N t (Sum.inl i) * M t (Sum.inr i)
        + σ (M t (Sum.inl i)) * N t (Sum.inr i)) 0 := by
    have hu := hasDerivAt_affine_gpr (M t (Sum.inl i)) (N t (Sum.inl i))
    have hw := hasDerivAt_affine_gpr (M t (Sum.inr i)) (N t (Sum.inr i))
    have h := ((hσ _).comp (0 : ℝ) hu).mul hw
    convert h using 1
    · rfl
    · simp only [Function.comp_apply, zero_mul, add_zero]
  exact h2.unique h3

/-- Helper (as `gatedDir_dtgr`): the derivative of `n ↦ f(n W_read) W_write` along the entries
`R'` (of the read) and `W'` (of the write), entry by entry, at the read `R` and the write `W`. -/
private noncomputable def gatedDir_gpr (σ σ' : ℝ → ℝ) {q : Type*} [Fintype q]
    (R R' : Matrix d (q ⊕ q) ℝ) (W W' : Matrix q d ℝ) (n : Matrix T d ℝ) : Matrix T d ℝ :=
  Matrix.of fun t k => ∑ i : q,
    (σ ((n * R) t (Sum.inl i)) * (n * R) t (Sum.inr i) * W' i k
      + σ' ((n * R) t (Sum.inl i)) * (n * R') t (Sum.inl i) * (n * R) t (Sum.inr i) * W i k
      + σ ((n * R) t (Sum.inl i)) * (n * R') t (Sum.inr i) * W i k)

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (as `blockSum_gated_dtgr`): the derivative of the wide block of a network of gated
blocks is the sum over the blocks of `gatedDir_gpr`. -/
private theorem blockSum_gated_gpr (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    (θ η : Params (Arch.gated (T := T) (d := d) σ (rmsNorm ε) hid) dIn dOut)
    (n : Matrix T d ℝ) :
    blockSum_gpr (Arch.gated (T := T) (d := d) σ (rmsNorm ε) hid) θ η n
      = ∑ ℓ, gatedDir_gpr σ σ' (θ.read ℓ) (η.read ℓ) (θ.write ℓ) (η.write ℓ) n := by
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  ext t k
  rw [gatedDir_gpr, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_f_gated_apply_gpr hσ]
  have hf : (Arch.gated (T := T) (d := d) σ (rmsNorm ε) hid).f ℓ (n * θ.read ℓ) t i
      = σ ((n * θ.read ℓ) t (Sum.inl i)) * (n * θ.read ℓ) t (Sum.inr i) := rfl
  rw [hf]
  ring

/-! ### Helpers: the attention part on inputs with equal tokens -/

/-- Helper (as `attnWeights_sum_dtgr`): row `t` of the weights sums to `1` when token `t` sees
some token. -/
private theorem attnWeights_sum_gpr (Z : Matrix T T ℝ) (t : T) (ht : ∃ s, sees t s) :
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
/-- Helper: on an input `M` whose rows are all equal to `m`, entry `(t, (i, k))` of the output of
an attention block with a position kernel is the value coordinate `m_{(i, v k)}`, for a token `t`
that sees itself (the weights of row `t` sum to `1`, whatever the scores, kernel and bias). -/
private theorem f_attentionPos_const_gpr {χ : Matrix T d ℝ → Matrix T d ℝ} (ℓ : Fin L)
    (M : Matrix T (H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))) ℝ) (m : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ)) → ℝ)
    (hM : ∀ s, M s = m) (t : T) (ht : sees t t) (p : H ℓ × dh ℓ) :
    (Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ M t p
      = m (p.1, Sum.inr (Sum.inr p.2)) := by
  show ∑ s', attnWeights sees _ t s' * M s' (p.1, Sum.inr (Sum.inr p.2)) = _
  simp only [hM, ← Finset.sum_mul, attnWeights_sum_gpr _ t ⟨t, ht⟩, one_mul]

omit [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: at an input `M` with all rows equal to `m`, along a direction `N` with all rows equal
to `m'`, entry `(t, (i, k))` of the derivative of an attention block with a position kernel is
`m'_{(i, v k)}`: along the line `M + τ N` the rows stay equal, and the entry is
`m_{(i, v k)} + τ m'_{(i, v k)}`. -/
private theorem fderiv_f_attentionPos_const_gpr {χ : Matrix T d ℝ → Matrix T d ℝ} (ℓ : Fin L)
    (M N : Matrix T (H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))) ℝ) (m m' : H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ)) → ℝ)
    (hM : ∀ s, M s = m) (hN : ∀ s, N s = m') (t : T) (ht : sees t t) (p : H ℓ × dh ℓ) :
    fderiv ℝ ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ) M N t p
      = m' (p.1, Sum.inr (Sum.inr p.2)) := by
  have hd0 := differentiable_f_attentionPos (T := T) (d := d) sees χ H dh K b ℓ
  have hd1 : DifferentiableAt ℝ ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ) M :=
    hd0 M
  -- the chain rule along the line `τ ↦ M + τ N`
  have h1 := hd1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line_gpr M N)
    (by rw [zero_smul, add_zero])
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 t) p
  -- the same derivative computed on the entry: it is affine in `τ`
  have h3 : HasDerivAt (fun τ : ℝ => (Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ
      (M + τ • N) t p) (m' (p.1, Sum.inr (Sum.inr p.2))) 0 := by
    have e : (fun τ : ℝ => (Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ
          (M + τ • N) t p)
        = fun τ => m (p.1, Sum.inr (Sum.inr p.2)) + τ * m' (p.1, Sum.inr (Sum.inr p.2)) := by
      funext τ
      have hMN : ∀ s, (M + τ • N) s = m + τ • m' := fun s => by
        show M s + τ • N s = m + τ • m'
        rw [hM s, hN s]
      rw [f_attentionPos_const_gpr K b ℓ (M + τ • N) (m + τ • m') hMN t ht p]
      rfl
    rw [e]
    exact hasDerivAt_affine_gpr _ _
  exact h2.unique h3

/-- Helper: the matrix `Ψ = ∑_ℓ (η_V^ℓ W_O^ℓ + W_V^ℓ η_O^ℓ)`, with `W_V^ℓ` the value columns of
all heads of the read of block `ℓ` and `W_O^ℓ` its write: the derivative of the matrices
`W_V W_O` of all heads along `η`, summed. -/
private noncomputable def psi_gpr {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ η : Params (Arch.attentionPos (T := T) (d := d) sees χ H dh K b) dIn dOut) :
    Matrix d d ℝ :=
  ∑ ℓ, ((η.read ℓ).submatrix id (fun p : H ℓ × dh ℓ => (p.1, Sum.inr (Sum.inr p.2)))
      * θ.write ℓ
    + (θ.read ℓ).submatrix id (fun p : H ℓ × dh ℓ => (p.1, Sum.inr (Sum.inr p.2)))
      * η.write ℓ)

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: at an input whose rows all equal `u`, row `t` of the derivative of the wide block of
a network of attention blocks with a position kernel is `u Ψ`, for a token `t` that sees itself:
every head gives row `t` the value of the common row, whatever the scores. -/
private theorem blockSum_attentionPos_row_gpr {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ η : Params (Arch.attentionPos (T := T) (d := d) sees χ H dh K b) dIn dOut) (u : d → ℝ)
    (t : T) (ht : sees t t) :
    blockSum_gpr (Arch.attentionPos (T := T) (d := d) sees χ H dh K b) θ η
        (Matrix.of fun _ => u) t
      = u ᵥ* psi_gpr K b θ η := by
  funext k
  rw [psi_gpr, Matrix.vecMul_sum, Finset.sum_apply, blockSum_gpr, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  -- block `ℓ`: the rows of `n W_read` and of `n η_read` are `u W_read` and `u η_read`
  have h1 : ∀ p : H ℓ × dh ℓ,
      fderiv ℝ ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ)
        ((Matrix.of fun _ => u) * θ.read ℓ) ((Matrix.of fun _ => u) * η.read ℓ) t p
      = (u ᵥ* η.read ℓ) (p.1, Sum.inr (Sum.inr p.2)) := fun p =>
    fderiv_f_attentionPos_const_gpr K b ℓ _ _ (u ᵥ* θ.read ℓ) (u ᵥ* η.read ℓ) (fun _ => rfl)
      (fun _ => rfl) t ht p
  have h2 : ∀ p : H ℓ × dh ℓ, (Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ
      ((Matrix.of fun _ => u) * θ.read ℓ) t p = (u ᵥ* θ.read ℓ) (p.1, Sum.inr (Sum.inr p.2)) :=
    fun p => f_attentionPos_const_gpr K b ℓ _ (u ᵥ* θ.read ℓ) (fun _ => rfl) t ht p
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.vecMul_add, Pi.add_apply,
    ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    Finset.sum_congr rfl fun p _ => congrArg (· * θ.write ℓ p k) (h1 p),
    Finset.sum_congr rfl fun p _ => congrArg (· * η.write ℓ p k) (h2 p)]
  rfl

/-- **The flat directions of the limit `J_0` under pre-RMSNorm, attention blocks with a position
kernel and gated blocks:** let token `t` see itself and two other tokens `s₁`, `s₂` with `K ℓ t s₁
= R ℓ` and `K ℓ t s₂ = R ℓ * R ℓ` in every block, `R ℓ` invertible. Under the conditions of the
two kinds of block, a direction `η` with `J_0 η = 0` at every input has `η_E = E Y` and `η_D = −Y
D` with `Y` antisymmetric; in every block the reads and the writes of its heads are those of the
directions of the changes of basis inside the heads, with query and key matrices `Γ` that commute
with `R ℓ`, and the reads and the writes of its gated units are those of a rescaling of the values
of the units. -/
theorem smallWritesLimitNorm_eq_zero_attentionPosGated_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' d d (Σ ℓ, hid ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut)
    (hθa : SmallWritesGenericAttentionPosRMS θ.sumFst.ofPos R)
    (hθm : SmallWritesGenericGatedRMS θ.sumSnd)
    (η : Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut)
    (hη : ∀ x, smallWritesLimitNorm (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) θ η x
      = 0) :
    ∃ (Y : Matrix d d ℝ) (Γ Γ' : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) (α : ∀ ℓ, hid ℓ → ℝ),
      Yᵀ = -Y ∧ (∀ ℓ i, Γ ℓ i * R ℓ = R ℓ * Γ ℓ i) ∧ η.E = θ.E * Y ∧ η.D = -(Y * θ.D)
        ∧ (∀ ℓ, η.sumFst.ofPos.read ℓ
            = (headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').read ℓ)
        ∧ (∀ ℓ, η.sumFst.ofPos.write ℓ
            = (headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').write ℓ)
        ∧ (∀ ℓ (i : hid ℓ) a, η.sumSnd.read ℓ a (Sum.inl i) = 0)
        ∧ (∀ ℓ (i : hid ℓ) a,
          η.sumSnd.read ℓ a (Sum.inr i) = -(α ℓ i) * θ.sumSnd.read ℓ a (Sum.inr i))
        ∧ (∀ ℓ (i : hid ℓ) a, η.sumSnd.write ℓ i a = α ℓ i * θ.sumSnd.write ℓ i a) := by
  classical
  have : Nonempty T := ⟨t⟩
  -- the blocks of the two parts, and so those of the sum, are real-analytic
  have hfA : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_attentionPos sees (rmsNorm ε) H dh K b ℓ
  have hfB : ∀ ℓ, AnalyticOnNhd ℝ ((Arch.gated (T := T) (d := d) σ (rmsNorm ε) hid).f ℓ)
      Set.univ := fun ℓ => analyticOnNhd_f_gated hσa ℓ
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
      ((Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b).f ℓ)
      Set.univ :=
    fun ℓ => analyticOnNhd_f_sum (hfA ℓ) (hfB ℓ)
  -- the ranks of `E` and `D` (the same matrices in all views of the parameters)
  have hE : θ.E.rank = Fintype.card d := by
    have h := hθa.rank_E
    rw [Params.ofPos_E] at h
    exact h
  have hD : θ.D.rank = Fintype.card d := by
    have h := hθa.rank_D
    rw [Params.ofPos_D] at h
    exact h
  -- Steps 1 to 3 (`Residual/SmallWritesRMSSteps.lean`): the derivative `D_θ g(n) η` of the wide
  -- block vanishes at every `n = N_ε(x E)`
  obtain ⟨-, -, -, -, hF⟩ := exists_antisymm_of_smallWritesLimitNorm_rmsNorm hε rfl
    (fun ℓ => (hf ℓ).contDiff) θ hE hD η hη
  -- so on the open range of `N_ε` (`E` has a left inverse `B`), which contains `N_ε(0) = 0`; it is
  -- real-analytic in `n`, so it vanishes at every `n`
  obtain ⟨B, hB⟩ : ∃ B : Matrix d dIn ℝ, B * θ.E = 1 :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.mp
      (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hE)
  have hev : blockSum_gpr
      (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) θ η
      =ᶠ[𝓝 0] 0 :=
    Filter.eventually_of_mem ((isOpenMap_rmsNorm (T := T) (d := d) hε).isOpen_range.mem_nhds
      ⟨0, rmsNorm_zero_gpr⟩) fun n hn => by
        obtain ⟨h, hh⟩ := hn
        have e := hF (h * B)
        rw [Matrix.mul_assoc h B θ.E, hB, Matrix.mul_one, hh] at e
        exact e
  have hall : ∀ n, blockSum_gpr
      (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) θ η n = 0 :=
    fun n => (analyticOnNhd_blockSum_gpr hf θ η).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 0) hev (Set.mem_univ n)
  -- by `f_sum_mul`, it is the term of the attention part plus that of the gated part
  have hsplit : ∀ n, blockSum_gpr
      (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) θ η n
      = blockSum_gpr (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) θ.sumFst
          η.sumFst n
        + blockSum_gpr (Arch.gated (T := T) (d := d) σ (rmsNorm ε) hid) θ.sumSnd η.sumSnd n :=
    blockSum_sum_gpr (fun ℓ => differentiable_f_attentionPos sees (rmsNorm ε) H dh K b ℓ)
      (fun ℓ => differentiable_f_gated (fun z => (hσ z).differentiableAt) ℓ) θ η
  -- the hidden units first, on inputs with equal tokens: at an input whose rows all equal `v`,
  -- row `t` of the attention part is `v Ψ` (the weights of a row sum to `1`, whatever the
  -- kernel and the bias); Lemma B.3 for the hidden units of all blocks together, with the linear
  -- term `ψ_M = Ψ`: no component at the gates, and every unit only rescales its value
  obtain ⟨-, -, hc, -, α, hα⟩ := hU
    (fun p => (θ.sumSnd.read p.1)ᵀ (Sum.inl p.2)) 0
    (fun p => (θ.sumSnd.read p.1)ᵀ (Sum.inr p.2)) 0 (fun p => θ.sumSnd.write p.1 p.2)
    (psi_gpr K b θ.sumFst η.sumFst) 0 (fun p => (η.sumSnd.read p.1)ᵀ (Sum.inl p.2)) 0
    (fun p => (η.sumSnd.read p.1)ᵀ (Sum.inr p.2)) 0 (fun p => η.sumSnd.write p.1 p.2)
    (fun p => hθm.row_ne_zero p.1 p.2) (fun p => hθm.gate_ne_zero p.1 p.2)
    (fun p q hpq => hθm.gate_not_collinear p q hpq) (fun p => hθm.value_ne_zero p.1 p.2) (by
      intro v
      funext k
      have h := congrFun (congrFun (hall (Matrix.of fun _ => v)) t) k
      rw [hsplit, Matrix.add_apply, blockSum_attentionPos_row_gpr K b _ _ v t htt,
        blockSum_gated_gpr hσ, Matrix.sum_apply] at h
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        add_zero]
      rw [Fintype.sum_sigma]
      exact h)
  -- the terms of the units then vanish at every input: for unit `i`,
  -- `σ(z_i) w_i (α_i W_i) + σ'(z_i) · 0 · w_i W_i + σ(z_i) (−α_i w_i) W_i = 0`
  have hgz : ∀ n, blockSum_gpr (Arch.gated (T := T) (d := d) σ (rmsNorm ε) hid) θ.sumSnd
      η.sumSnd n = 0 := by
    intro n
    rw [blockSum_gated_gpr hσ]
    ext t' k
    rw [Matrix.sum_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun ℓ _ => Finset.sum_eq_zero fun i _ => ?_
    have hg : (n * η.sumSnd.read ℓ) t' (Sum.inl i) = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      have h0 : η.sumSnd.read ℓ a (Sum.inl i) = 0 := congrFun (congrFun hc ⟨ℓ, i⟩) a
      rw [h0, mul_zero]
    have hv : (n * η.sumSnd.read ℓ) t' (Sum.inr i)
        = -(α ⟨ℓ, i⟩) * (n * θ.sumSnd.read ℓ) t' (Sum.inr i) := by
      rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have h1 : η.sumSnd.read ℓ a (Sum.inr i) = -(α ⟨ℓ, i⟩) * θ.sumSnd.read ℓ a (Sum.inr i) :=
        congrFun (hα ⟨ℓ, i⟩).1 a
      rw [h1]
      ring
    have hw : η.sumSnd.write ℓ i k = α ⟨ℓ, i⟩ * θ.sumSnd.write ℓ i k :=
      congrFun (hα ⟨ℓ, i⟩).2.2 k
    show σ ((n * θ.sumSnd.read ℓ) t' (Sum.inl i)) * (n * θ.sumSnd.read ℓ) t' (Sum.inr i)
          * η.sumSnd.write ℓ i k
        + σ' ((n * θ.sumSnd.read ℓ) t' (Sum.inl i)) * (n * η.sumSnd.read ℓ) t' (Sum.inl i)
          * (n * θ.sumSnd.read ℓ) t' (Sum.inr i) * θ.sumSnd.write ℓ i k
        + σ ((n * θ.sumSnd.read ℓ) t' (Sum.inl i)) * (n * η.sumSnd.read ℓ) t' (Sum.inr i)
          * θ.sumSnd.write ℓ i k = 0
    rw [hg, hv, hw]
    ring
  -- so the attention part `η.sumFst` is flat for `J_0` of the network of attention blocks with
  -- the position kernel, and so is `η.sumFst.ofPos.toPos = η.sumFst`
  have hηA : ∀ x, smallWritesLimitNorm (Arch.attentionPos sees (rmsNorm ε) H dh K b)
      ((Params.ofPos (K := K) (b := b) θ.sumFst).toPos K b)
      ((Params.ofPos (K := K) (b := b) η.sumFst).toPos K b) x = 0 := by
    intro x
    rw [Params.toPos_ofPos, Params.toPos_ofPos]
    have e := hη x
    rw [smallWritesLimitNorm_eq_gpr, hsplit, hgz, add_zero] at e
    rw [smallWritesLimitNorm_eq_gpr]
    exact e
  -- the flat directions of the network of attention blocks with the position kernel
  -- (`Residual/DepthAttentionPosRMS.lean`): `Y`, and the changes of basis inside the heads with
  -- `Γ` in the commutant of `R ℓ`
  obtain ⟨Y, Γ, Γ', hY, hΓR, hEY, hDY, hr, hw⟩ :=
    smallWritesLimitNorm_eq_zero_attentionPos_rmsNorm K b hε t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1
      hK2 θ.sumFst.ofPos hθa η.sumFst.ofPos hηA
  rw [Params.ofPos_E, Params.ofPos_E] at hEY
  rw [Params.ofPos_D, Params.ofPos_D] at hDY
  refine ⟨Y, Γ, Γ', fun ℓ i => α ⟨ℓ, i⟩, hY, hΓR, hEY, hDY, hr, hw, fun ℓ i a => ?_,
    fun ℓ i a => ?_, fun ℓ i a => ?_⟩
  · exact congrFun (congrFun hc ⟨ℓ, i⟩) a
  · exact congrFun (hα ⟨ℓ, i⟩).1 a
  · exact congrFun (hα ⟨ℓ, i⟩).2.2 a

/-! ### Helpers: the space of the flat directions of `J_0` -/

/-- Helper (as `flatEDLin_prm` of `Residual/DepthAttentionPosRMS.lean`): the directions
`Y ↦ (E Y, 0, 0, −Y D)` of one change of basis at all hidden states, as a linear map. -/
private def flatEDLin_gpr {A : Arch T d L} (θ : Params A dIn dOut) :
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

/-- Helper (as `headDirQKLin_prm`): `Γ ↦ headDirQK θ Γ` is linear. -/
private noncomputable def headDirQKLin_gpr {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut where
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
      · simp only [headDirQK, Params.smul_read, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp only [headDirQK, Params.smul_read, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
      · simp [headDirQK]
    · intro ℓ
      simp [headDirQK]
    · simp [headDirQK]

/-- Helper (as `headDirVOLin_prm`): `Γ' ↦ headDirVO θ Γ'` is linear. -/
private noncomputable def headDirVOLin_gpr {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut where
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
      ext p b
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
      · simp only [headDirVO, Params.smul_read, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    · intro ℓ
      ext p b
      simp only [headDirVO, Params.smul_write, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
    · simp [headDirVO]

/-- Helper (as `commIncl_prm`): the inclusion of the families of matrices `Γ ℓ i` of the
commutants `C(R ℓ)` into all families of `d_h × d_h` matrices. -/
private def commIncl_gpr (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    (∀ ℓ, H ℓ → commutant (R ℓ)) →ₗ[ℝ] (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) where
  toFun Γ ℓ i := (Γ ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (as `finrank_heads_prm`): the head directions `(Γ, Γ')`, with `Γ ℓ i ∈ C(R ℓ)`, form
a space of dimension `∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
private theorem finrank_heads_gpr (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    Module.finrank ℝ ((∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ))
      = ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
  -- `∑_ℓ H_ℓ c_ℓ` for the first factor and `∑_ℓ H_ℓ d_{h,ℓ}²` for the second
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self, mul_one,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, sq, mul_add, Finset.sum_add_distrib]

/-- Helper (as `rescaleLin_dtgr` of `Residual/DepthTransformerGatedRMS.lean`): the rescalings of
the hidden units, `α ↦ (0, the reads with gate columns `0` and value columns `-α_{ℓ,i}` times
those of `W_read^ℓ`, the writes with rows `α_{ℓ,i}` times those of `W_write^ℓ`, 0)`, as a linear
map. -/
private noncomputable def rescaleLin_gpr {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.gated (T := T) (d := d) σ χ hid) dIn dOut) :
    (∀ ℓ, hid ℓ → ℝ) →ₗ[ℝ] Params (Arch.gated (T := T) (d := d) σ χ hid) dIn dOut where
  toFun α := ⟨0,
    fun ℓ => Matrix.of fun k j =>
      Sum.elim (fun _ => 0) (fun i => -(α ℓ i) * θ.read ℓ k (Sum.inr i)) j,
    fun ℓ => Matrix.of fun i k => α ℓ i * θ.write ℓ i k, 0⟩
  map_add' p q := by
    apply Params.ext'
    · exact (add_zero 0).symm
    · intro ℓ
      ext k j
      rcases j with i | i
      · exact (add_zero 0).symm
      · show -((p + q) ℓ i) * θ.read ℓ k (Sum.inr i)
          = -(p ℓ i) * θ.read ℓ k (Sum.inr i) + -(q ℓ i) * θ.read ℓ k (Sum.inr i)
        rw [Pi.add_apply, Pi.add_apply]
        ring
    · intro ℓ
      ext i k
      show (p + q) ℓ i * θ.write ℓ i k = p ℓ i * θ.write ℓ i k + q ℓ i * θ.write ℓ i k
      rw [Pi.add_apply, Pi.add_apply]
      ring
    · exact (add_zero 0).symm
  map_smul' c p := by
    apply Params.ext'
    · exact (smul_zero c).symm
    · intro ℓ
      ext k j
      rcases j with i | i
      · exact (smul_zero c).symm
      · show -((c • p) ℓ i) * θ.read ℓ k (Sum.inr i) = c * (-(p ℓ i) * θ.read ℓ k (Sum.inr i))
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
        ring
    · intro ℓ
      ext i k
      show (c • p) ℓ i * θ.write ℓ i k = c * (p ℓ i * θ.write ℓ i k)
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · exact (smul_zero c).symm

/-- Helper (as `finrank_hidFun_dtgr`): the families `α` of numbers, one for each hidden unit of
each block, form a space of dimension `∑_ℓ d_hidden,ℓ`. -/
private theorem finrank_hidFun_gpr :
    Module.finrank ℝ (∀ ℓ, hid ℓ → ℝ) = ∑ ℓ, Fintype.card (hid ℓ) := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card]

/-- **Small writes under pre-RMSNorm, attention blocks with a position kernel and gated blocks,
under the conditions of the proof:** if moreover every matrix that commutes with `R ℓ` commutes
with `K ℓ t' s'` whenever `t'` sees `s'`, then for all small `τ ≠ 0` the residual network has
`fd(θ_τ) = P − d(d−1)/2 − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) − ∑_ℓ d_hidden,ℓ`. -/
theorem eventually_funDim_smallWrites_attentionPosGated_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' d d (Σ ℓ, hid ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ)
    (θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut)
    (hθa : SmallWritesGenericAttentionPosRMS θ.sumFst.ofPos R)
    (hθm : SmallWritesGenericGatedRMS θ.sumSnd) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℝ),
      funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 (θ.smallWrites τ)
          + (Fintype.card d * (Fintype.card d - 1) / 2
            + (∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
        = Module.finrank ℝ
            (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
              dIn dOut) := by
  classical
  -- the flat directions of `J_0` lie in the range `V` of the linear map
  -- `(Y, (Γ, Γ'), α) ↦ (E Y, 0, 0, −Y D) + (posEquiv (headDirQK Γ + headDirVO Γ') on the
  -- attention part) + (the rescalings α on the gated part)` on antisymmetric `Y`, `Γ ℓ i` in the
  -- commutant of `R ℓ` and any `Γ' ℓ i` (the first theorem)
  let Ψ := ((headDirQKLin_gpr θ.sumFst.ofPos).coprod (headDirVOLin_gpr θ.sumFst.ofPos)) ∘ₗ
    (commIncl_gpr R).prodMap LinearMap.id
  let Φ := ((flatEDLin_gpr θ).comp (antisymmetric d).subtype).coprod
    (((sumInlLin_ibl (A := Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b)
        (B := Arch.gated (T := T) (d := d) σ (rmsNorm ε) hid) (dIn := dIn) (dOut := dOut)).comp
      ((Params.posEquiv K b).toLinearMap ∘ₗ Ψ)).coprod
      ((sumInrLin_ibl (A := Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b)
        (B := Arch.gated (T := T) (d := d) σ (rmsNorm ε) hid) (dIn := dIn) (dOut := dOut)).comp
        (rescaleLin_gpr θ.sumSnd)))
  have hV : ∀ η, (∀ x, smallWritesLimitNorm
      (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) θ η x = 0)
      → η ∈ LinearMap.range Φ := by
    intro η hη
    obtain ⟨Y, Γ, Γ', α, hY, hΓR, hE, hD, hr, hw, hg, hv, hwr⟩ :=
      smallWritesLimitNorm_eq_zero_attentionPosGated_rmsNorm K b hε hσ hσa hU t s₁ s₂ h1 h2 htt
        ht1 ht2 R hR hK1 hK2 θ hθa hθm η hη
    refine ⟨(⟨Y, hY⟩, (fun ℓ i => ⟨Γ ℓ i, hΓR ℓ i⟩, Γ'), α), ?_⟩
    simp only [Φ, LinearMap.coprod_apply, LinearMap.comp_apply]
    apply Params.ext'
    · show θ.E * Y + (((0 : Matrix dIn d ℝ) + 0) + 0) = η.E
      rw [add_zero, add_zero, add_zero, hE]
    · intro ℓ
      ext a p
      rcases p with j | i | i
      · show (0 : ℝ)
            + ((headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').read ℓ a j + 0)
          = η.read ℓ a (Sum.inl j)
        rw [zero_add, add_zero, ← hr ℓ, Params.ofPos_read]
        rfl
      · show (0 : ℝ) + (0 + 0) = η.read ℓ a (Sum.inr (Sum.inl i))
        rw [add_zero, add_zero]
        exact (hg ℓ i a).symm
      · show (0 : ℝ) + (0 + -(α ℓ i) * θ.sumSnd.read ℓ a (Sum.inr i))
          = η.read ℓ a (Sum.inr (Sum.inr i))
        rw [zero_add, zero_add]
        exact (hv ℓ i a).symm
    · intro ℓ
      ext p k
      rcases p with j | i
      · show (0 : ℝ)
            + ((headDirQK θ.sumFst.ofPos Γ + headDirVO θ.sumFst.ofPos Γ').write ℓ j k + 0)
          = η.write ℓ (Sum.inl j) k
        rw [zero_add, add_zero, ← hw ℓ, Params.ofPos_write]
        rfl
      · show (0 : ℝ) + (0 + α ℓ i * θ.sumSnd.write ℓ i k) = η.write ℓ (Sum.inr i) k
        rw [zero_add, zero_add]
        exact (hwr ℓ i k).symm
    · show -(Y * θ.D) + (((0 : Matrix d dOut ℝ) + 0) + 0) = η.D
      rw [add_zero, add_zero, add_zero, hD]
  -- `dim V ≤ d(d−1)/2 + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) + ∑_ℓ d_hidden,ℓ`, the dimension of the domain
  have hdim : Module.finrank ℝ (LinearMap.range Φ)
      ≤ Fintype.card d * (Fintype.card d - 1) / 2
        + (∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ)) := by
    have h := LinearMap.finrank_range_le Φ
    rwa [Module.finrank_prod, Module.finrank_prod, finrank_antisymmetric, finrank_heads_gpr,
      finrank_hidFun_gpr] at h
  -- the rank conditions of the upper bound, from those of the two parts
  have hE : θ.E.rank = Fintype.card d := by
    have h := hθa.rank_E
    rw [Params.ofPos_E] at h
    exact h
  have hQ : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
        = Fintype.card (dh ℓ) := fun ℓ i => by
    have h := hθa.rank_Q ℓ i
    rw [Params.ofPos_read] at h
    exact h
  have hVr : ∀ ℓ (i : H ℓ),
      ((θ.sumFst.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ) := fun ℓ i => by
    have h := hθa.rank_V ℓ i
    rw [Params.ofPos_read] at h
    exact h
  -- `≥`: "The rank" of the proof of Lemma A.27 (`N_ε` and the blocks are analytic); `≤`: the
  -- upper bound for residual networks of attention blocks with a position kernel and gated
  -- blocks under pre-RMSNorm, as `θ ↦ θ_τ` changes neither `E` nor the reads
  filter_upwards [eventually_funDim_smallWrites_ge_norm
    (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) θ
    (analyticOnNhd_rmsNorm hε) (fun ℓ => analyticOnNhd_f_sum
      (analyticOnNhd_f_attentionPos sees (rmsNorm ε) H dh K b ℓ) (analyticOnNhd_f_gated hσa ℓ))
    _ hV] with τ hτ
  have hle := funDim_add_le_residual_attentionPosGated_rmsNorm K b R ε hcomm (θ.smallWrites τ)
    hE hQ hVr (fun ℓ i => hθm.value_ne_zero ℓ i)
  generalize Fintype.card d * (Fintype.card d - 1) / 2 = N at hle hdim ⊢
  omega

/-! ### Helpers: the conditions on the gated part at generic parameters -/

/-- Helper (as `rank_eq_of_isUnit_det_rows_dtgr` of `Residual/DepthTransformerGatedRMS.lean`): a
matrix with `d` columns has rank `d` if some `d` of its rows form an invertible matrix. -/
private theorem rank_eq_of_isUnit_det_rows_gpr {m : Type*} (M : Matrix m d ℝ) (ρ : d ↪ m)
    (h : IsUnit (M.submatrix ρ id).det) : M.rank = Fintype.card d :=
  le_antisymm (Matrix.rank_le_card_width M)
    ((Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 h)).symm.le.trans
      (Matrix.rank_submatrix_le M ρ id))

/-- Helper (a copy of `ae_smallWritesGenericGatedRMS_dtgr` of
`Residual/DepthTransformerGatedRMS.lean`, without `[Nonempty T]`): the conditions under
pre-RMSNorm for gated blocks hold at generic parameters, for `d_in, d_out ≥ d ≥ 2`. -/
private theorem ae_smallWritesGenericGatedRMS_gpr
    (μ : Measure (Params (Arch.gated (T := T) (d := d) σ (rmsNorm ε) hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∀ᵐ θ ∂μ, SmallWritesGenericGatedRMS θ := by
  classical
  -- two distinct coordinates `k₁ ≠ k₂` of the hidden states, `d` rows of `E`, `d` columns of `D`
  obtain ⟨k₁, k₂, hk⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card d by omega)
  obtain ⟨ρE⟩ := Function.Embedding.nonempty_of_card_le hdIn
  obtain ⟨cD⟩ := Function.Embedding.nonempty_of_card_le hdOut
  -- the ranks of `E` and `D`: invertible `d × d` minors (`Generic/Params.lean`)
  have h1 := ae_isUnit_det_submatrix μ
  -- an entry of a write or of a read is a linear functional of the parameters, not zero at the
  -- parameters with all entries `1`
  let θ₁ : Params (Arch.gated (T := T) (d := d) σ (rmsNorm ε) hid) dIn dOut :=
    ⟨Matrix.of fun _ _ => 1, fun _ => Matrix.of fun _ _ => 1, fun _ => Matrix.of fun _ _ => 1,
      Matrix.of fun _ _ => 1⟩
  have hr : ∀ ℓ (k : d) (j : hid ℓ ⊕ hid ℓ), AnalyticOnNhd ℝ
      (fun θ : Params (Arch.gated (T := T) (d := d) σ (rmsNorm ε) hid) dIn dOut =>
        θ.read ℓ k j) Set.univ := fun ℓ k j =>
    analyticOnNhd_linear ((Matrix.entryLinearMap ℝ ℝ k j).comp
      (Params.linRead (A := Arch.gated (T := T) (d := d) σ (rmsNorm ε) hid) (dIn := dIn)
        (dOut := dOut) ℓ))
  have hw : ∀ ℓ (i : hid ℓ) (k : d), AnalyticOnNhd ℝ
      (fun θ : Params (Arch.gated (T := T) (d := d) σ (rmsNorm ε) hid) dIn dOut =>
        θ.write ℓ i k) Set.univ := fun ℓ i k =>
    analyticOnNhd_linear ((Matrix.entryLinearMap ℝ ℝ i k).comp
      (Params.linWrite (A := Arch.gated (T := T) (d := d) σ (rmsNorm ε) hid) (dIn := dIn)
        (dOut := dOut) ℓ))
  have h2 : ∀ᵐ θ ∂μ, ∀ ℓ (i : hid ℓ), θ.write ℓ i k₁ ≠ 0 :=
    ae_all_iff.2 fun ℓ => ae_all_iff.2 fun i =>
      ae_ne_zero_of_analytic μ (hw ℓ i k₁) ⟨θ₁, one_ne_zero⟩
  have h3 : ∀ᵐ θ ∂μ, ∀ ℓ (j : hid ℓ ⊕ hid ℓ), θ.read ℓ k₁ j ≠ 0 :=
    ae_all_iff.2 fun ℓ => ae_all_iff.2 fun j =>
      ae_ne_zero_of_analytic μ (hr ℓ k₁ j) ⟨θ₁, one_ne_zero⟩
  -- two gate columns, of the same block or of two blocks, are not collinear: a `2 × 2` minor does
  -- not vanish (it is not `0` for the reads cut out of a matrix `E₀ W₀` of `exists_minor_ne_zero`)
  have h4 : ∀ᵐ θ ∂μ, ∀ p q : (Σ ℓ, hid ℓ), p ≠ q →
      θ.read p.1 k₁ (Sum.inl p.2) * θ.read q.1 k₂ (Sum.inl q.2)
        - θ.read q.1 k₁ (Sum.inl q.2) * θ.read p.1 k₂ (Sum.inl p.2) ≠ 0 := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
    by_cases hpq : p = q
    · exact Filter.Eventually.of_forall fun _ h _ => absurd hpq h
    · obtain ⟨E₀, W₀, hEW⟩ := exists_minor_ne_zero (q := Σ ℓ, hid ℓ) hk hk hpq
      -- the gate column of unit `p` of the read is column `p` of `E₀ W₀`, the values `0`
      let θ₀ : Params (Arch.gated (T := T) (d := d) σ (rmsNorm ε) hid) dIn dOut :=
        ⟨0, fun ℓ => Matrix.of fun k j => Sum.elim (fun i => (E₀ * W₀) k ⟨ℓ, i⟩) (fun _ => 0) j,
          0, 0⟩
      have hg := ((hr p.1 k₁ (Sum.inl p.2)).mul (hr q.1 k₂ (Sum.inl q.2))).sub
        ((hr q.1 k₁ (Sum.inl q.2)).mul (hr p.1 k₂ (Sum.inl p.2)))
      exact (ae_ne_zero_of_analytic μ hg ⟨θ₀, hEW⟩).mono fun _ h _ => h
  filter_upwards [h1, h2, h3, h4] with θ h1 h2 h3 h4
  refine ⟨rank_eq_of_isUnit_det_rows_gpr θ.E ρE (h1.2.2.1 ρE),
    rank_eq_card_of_isUnit_det θ.D cD (h1.2.1 cD), fun ℓ i hi => h2 ℓ i (congrFun hi k₁),
    fun ℓ i hi => h3 ℓ (Sum.inl i) (congrFun hi k₁), ?_,
    fun ℓ i hi => h3 ℓ (Sum.inr i) (congrFun hi k₁)⟩
  -- if `c_p = r c_q`, the minor of the gate columns `p`, `q` vanishes
  intro p q hpq r hr
  have e1 : θ.read p.1 k₁ (Sum.inl p.2) = r * θ.read q.1 k₁ (Sum.inl q.2) := congrFun hr k₁
  have e2 : θ.read p.1 k₂ (Sum.inl p.2) = r * θ.read q.1 k₂ (Sum.inl q.2) := congrFun hr k₂
  apply h4 p q hpq
  rw [e1, e2]
  ring

/-- **The conditions of the proof hold at generic parameters,** for `d_in, d_out ≥ d ≥ 2`,
heads of width `1 ≤ d_h ≤ d`, invertible matrices `R ℓ` and blocks of any widths. -/
theorem ae_smallWritesGeneric_attentionPosGated_rmsNorm
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det) :
    ∀ᵐ θ ∂μ, SmallWritesGenericAttentionPosRMS θ.sumFst.ofPos R
      ∧ SmallWritesGenericGatedRMS θ.sumSnd := by
  -- the attention part: the continuous linear equivalence `ofPos` maps an additive Haar measure
  -- to an additive Haar measure, so the conditions hold at `θ.ofPos` for almost every `θ`
  let e : Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) dIn dOut
      ≃L[ℝ] Params (Arch.attention (T := T) (d := d) sees (rmsNorm ε) H dh) dIn dOut :=
    (Params.posEquiv K b).symm.toContinuousLinearEquiv
  have hA : ∀ᵐ θ ∂(Measure.addHaar : Measure
      (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) dIn dOut)),
      SmallWritesGenericAttentionPosRMS θ.ofPos R :=
    ae_of_ae_map e.continuous.measurable.aemeasurable
      (ae_smallWritesGenericAttentionPosRMS (Measure.addHaar.map e) hd hdIn hdOut hdh hdh0 R hR)
  -- the conditions on the two parts, each at generic parameters of its part; the parts of
  -- generic parameters of the sum are generic (`Generic/Sum.lean`)
  filter_upwards [ae_sumFst μ hA,
    ae_sumSnd μ (ae_smallWritesGenericGatedRMS_gpr Measure.addHaar hd hdIn hdOut)] with θ h1 h2
  exact ⟨h1, h2⟩

/-- **Theorem 2 of the note, attention blocks with a position kernel and gated blocks, under
pre-RMSNorm with `ε > 0`:** at almost every parameter the residual network has the functional
dimension `P − d(d−1)/2 − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) − ∑_ℓ d_hidden,ℓ`. -/
theorem ae_funDim_attentionPosGated_residual_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' d d (Σ ℓ, hid ℓ))
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + (∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ
          (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
            dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- one parameter `θ₀` with the conditions of the proof, and one small `τ ≠ 0`:
  -- `fd(θ₀_τ) = P − d(d−1)/2 − s`
  obtain ⟨θ₀, hθ₀a, hθ₀m⟩ :=
    (ae_smallWritesGeneric_attentionPosGated_rmsNorm K b μ hd hdIn hdOut hdh hdh0 R hR).exists
  obtain ⟨τ, hτ⟩ := (eventually_funDim_smallWrites_attentionPosGated_rmsNorm K b hε hσ hσa hU
    t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm θ₀ hθ₀a hθ₀m).exists
  -- at almost every `θ`, `fd(θ) ≥ fd(θ₀_τ)` (analytic blocks and `N_ε`) and
  -- `fd(θ) ≤ P − d(d−1)/2 − s` (`Dimension/UpperBoundTransformerPosGated.lean`)
  filter_upwards [ae_funDim_ge (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1
      (fun ℓ => analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees (rmsNorm ε) H dh K b ℓ)
        (analyticOnNhd_f_gated hσa ℓ)) (analyticOnNhd_rmsNorm hε) μ (θ₀.smallWrites τ),
    ae_funDim_add_le_residual_attentionPosGated_rmsNorm K b R ε hcomm μ hdIn hdh] with θ hg hl
  generalize Fintype.card d * (Fintype.card d - 1) / 2 = N at hτ hl ⊢
  omega

/-- **Theorem 2 of the note, the gain, under pre-RMSNorm with `ε > 0`:** if moreover every block
has total width `H d_h + d_hidden ≥ d`, at almost every parameter the skips raise the functional
dimension by at least `L d(d−1)/2`. -/
theorem ae_funDim_attentionPosGated_residual_rmsNorm_ge_add [DecidableEq T] (hε : 0 < ε)
    (hσ : ∀ z, HasDerivAt σ (σ' z) z) (hσa : AnalyticOnNhd ℝ σ Set.univ)
    (hU : GatedUnitsRescale σ σ' d d (Σ ℓ, hid ℓ))
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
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
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2)
      ≤ funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- `fd₁ = P − d(d−1)/2 − s` and `fd₀ ≤ P − (L + 1) d(d−1)/2 − s`
  filter_upwards [ae_funDim_attentionPosGated_residual_rmsNorm K b hε hσ hσa hU μ hd hdIn hdOut
      hdh hdh0 t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm,
    ae_funDim_add_le_skipless_attentionPosGated_rmsNorm K b R ε hcomm μ hdIn hdh hW]
    with θ hθ1 hθ0
  rw [add_one_mul] at hθ0
  generalize Fintype.card d * (Fintype.card d - 1) / 2 = N at hθ1 hθ0 ⊢
  omega

/-- **Theorem 2 of the note for attention blocks with a position kernel and SwiGLU blocks, under
pre-RMSNorm with `ε > 0`:** at almost every parameter the residual network has the functional
dimension `P − d(d−1)/2 − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) − ∑_ℓ d_hidden,ℓ`. -/
theorem ae_funDim_attentionPos_swiglu_residual_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionPosGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees silu (rmsNorm ε) H dh hid K b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + (∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ
          (Params (Arch.attentionPosGated (T := T) (d := d) sees silu (rmsNorm ε) H dh hid K b)
            dIn dOut) := by
  exact ae_funDim_attentionPosGated_residual_rmsNorm K b hε hasDerivAt_silu analyticOnNhd_silu
    (silu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hdh hdh0 t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1
    hK2 hcomm

/-- **Theorem 2 of the note for attention blocks with a position kernel and GeGLU blocks, under
pre-RMSNorm with `ε > 0`:** at almost every parameter the residual network has the functional
dimension `P − d(d−1)/2 − ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²) − ∑_ℓ d_hidden,ℓ`. -/
theorem ae_funDim_attentionPos_geglu_residual_rmsNorm [DecidableEq T] (hε : 0 < ε)
    (μ : Measure (Params
      (Arch.attentionPosGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid K b)
      dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) (hR : ∀ ℓ, IsUnit (R ℓ).det)
    (hK1 : ∀ ℓ, K ℓ t s₁ = R ℓ) (hK2 : ∀ ℓ, K ℓ t s₂ = R ℓ * R ℓ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t' s', sees t' s' → Γ * K ℓ t' s' = K ℓ t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees gelu (rmsNorm ε) H dh hid K b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + (∑ ℓ, Fintype.card (H ℓ)
                * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
              + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ
          (Params (Arch.attentionPosGated (T := T) (d := d) sees gelu (rmsNorm ε) H dh hid K b)
            dIn dOut) := by
  exact ae_funDim_attentionPosGated_residual_rmsNorm K b hε hasDerivAt_gelu analyticOnNhd_gelu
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
variable {H hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (hid ℓ)] {ε : ℝ}

/-- **Theorem 2 of the note for a transformer with rotary embeddings and SwiGLU blocks, under
pre-RMSNorm with `ε > 0`:** `L` blocks in any order, the attention blocks with heads of width `d_h
= 2 m_ℓ ≥ 2` and rotary embeddings with the angles `10000^{−2j/d_h}`, the MLP blocks SwiGLU, on
the tokens at the positions `0, 1, 2, …`, where token `2` sees the tokens `0`, `1` and itself. At
almost every parameter `fd + (d(d−1)/2 + ∑_ℓ H_ℓ (d_{h,ℓ} + d_{h,ℓ}²) + ∑_ℓ d_hidden,ℓ) = P`. -/
theorem ae_funDim_attentionRotaryStandard_swiglu_residual_rmsNorm (hε : 0 < ε) (m : Fin L → ℕ)
    (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPosGated (T := Fin (n + 3)) (d := d) sees silu
      (rmsNorm ε) H (fun ℓ => Fin (m ℓ) × Fin 2) hid
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d)
    (hm : ∀ ℓ, 0 < m ℓ) (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees silu (rmsNorm ε) H
          (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + (∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params (Arch.attentionPosGated (T := Fin (n + 3)) (d := d) sees silu
      (rmsNorm ε) H (fun ℓ => Fin (m ℓ) × Fin 2) hid
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut) := by
  -- the rotary matrices are orthogonal, hence invertible; `d_{h,ℓ} = |Fin (m ℓ) × Fin 2| = 2 m ℓ`
  have hR : ∀ ℓ, rotaryPow (standardAngle (m ℓ)) 1 * (rotaryPow (standardAngle (m ℓ)) 1)ᵀ = 1 :=
    fun ℓ => rotaryPow_one_mul_transpose (standardAngle (m ℓ))
  have hdet : ∀ ℓ, IsUnit (rotaryPow (standardAngle (m ℓ)) 1).det := fun ℓ =>
    Matrix.isUnit_det_of_right_inverse (hR ℓ)
  have hcard : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) = 2 * m ℓ := fun ℓ => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hdh' : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) ≤ Fintype.card d := fun ℓ =>
    (hcard ℓ).symm ▸ hdh ℓ
  have hdh0 : ∀ ℓ, 0 < Fintype.card (Fin (m ℓ) × Fin 2) := fun ℓ => by
    rw [hcard ℓ]; have := hm ℓ; omega
  -- the tokens `2, 1, 0` sit at the positions `2, 1, 0`, so `1 ≠ 2` and `0 ≠ 2`
  have hp1 : (2 : Fin (n + 3)).val = (1 : Fin (n + 3)).val + 1 := by simp
  have hp2 : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val + 2 := by simp
  have h1 : (1 : Fin (n + 3)) ≠ 2 := by
    intro h
    rw [h] at hp1
    omega
  have h2 : (0 : Fin (n + 3)) ≠ 2 := by
    intro h
    rw [h] at hp2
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
  -- the commutant of the rotary matrix with the standard angles has dimension `2 m ℓ`
  have hc : ∀ ℓ, Module.finrank ℝ (commutant (rotaryPow (standardAngle (m ℓ)) 1)) = 2 * m ℓ :=
    fun ℓ => by
      rw [finrank_commutant_rotaryPow (standardAngle (m ℓ)) (sin_standardAngle_ne_zero (m ℓ))
        (cos_standardAngle_ne (m ℓ)), Fintype.card_fin]
  have h := ae_funDim_attentionPos_swiglu_residual_rmsNorm (dh := fun ℓ => Fin (m ℓ) × Fin 2)
    (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b hε μ hd hdIn hdOut hdh'
    hdh0 2 1 0 h1 h2 h22 h21 h20 (fun ℓ => rotaryPow (standardAngle (m ℓ)) 1) hdet hK1 hK2 hcomm
  filter_upwards [h] with θ hθ
  simp only [hc, hcard] at hθ
  exact hθ

/-- **The gain for a transformer with rotary embeddings and SwiGLU blocks, under pre-RMSNorm with
`ε > 0`:** if moreover every block has total width `H d_h + d_hidden ≥ d`, at almost every
parameter the skips raise the functional dimension by at least `L d(d−1)/2`. -/
theorem ae_funDim_attentionRotaryStandard_swiglu_residual_rmsNorm_ge_add (hε : 0 < ε)
    (m : Fin L → ℕ)
    (b : ∀ ℓ, H ℓ → Fin (n + 3) → Fin (n + 3) → ℝ)
    (μ : Measure (Params (Arch.attentionPosGated (T := Fin (n + 3)) (d := d) sees silu
      (rmsNorm ε) H (fun ℓ => Fin (m ℓ) × Fin 2) hid
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, 2 * m ℓ ≤ Fintype.card d)
    (hm : ∀ ℓ, 0 < m ℓ)
    (hW : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * (2 * m ℓ) + Fintype.card (hid ℓ))
    (h22 : sees 2 2) (h21 : sees 2 1) (h20 : sees 2 0) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees silu (rmsNorm ε) H
          (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 0 θ
        + L * (Fintype.card d * (Fintype.card d - 1) / 2)
      ≤ funDim (Arch.attentionPosGated sees silu (rmsNorm ε) H
          (fun ℓ => Fin (m ℓ) × Fin 2) hid
          (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b) 1 θ := by
  -- the rotary matrices are orthogonal, hence invertible; `d_{h,ℓ} = |Fin (m ℓ) × Fin 2| = 2 m ℓ`
  have hR : ∀ ℓ, rotaryPow (standardAngle (m ℓ)) 1 * (rotaryPow (standardAngle (m ℓ)) 1)ᵀ = 1 :=
    fun ℓ => rotaryPow_one_mul_transpose (standardAngle (m ℓ))
  have hdet : ∀ ℓ, IsUnit (rotaryPow (standardAngle (m ℓ)) 1).det := fun ℓ =>
    Matrix.isUnit_det_of_right_inverse (hR ℓ)
  have hcard : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) = 2 * m ℓ := fun ℓ => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hdh' : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) ≤ Fintype.card d := fun ℓ =>
    (hcard ℓ).symm ▸ hdh ℓ
  have hdh0 : ∀ ℓ, 0 < Fintype.card (Fin (m ℓ) × Fin 2) := fun ℓ => by
    rw [hcard ℓ]; have := hm ℓ; omega
  -- the tokens `2, 1, 0` sit at the positions `2, 1, 0`, so `1 ≠ 2` and `0 ≠ 2`
  have hp1 : (2 : Fin (n + 3)).val = (1 : Fin (n + 3)).val + 1 := by simp
  have hp2 : (2 : Fin (n + 3)).val = (0 : Fin (n + 3)).val + 2 := by simp
  have h1 : (1 : Fin (n + 3)) ≠ 2 := by
    intro h
    rw [h] at hp1
    omega
  have h2 : (0 : Fin (n + 3)) ≠ 2 := by
    intro h
    rw [h] at hp2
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
  have hW' : ∀ ℓ, Fintype.card d
      ≤ Fintype.card (H ℓ) * Fintype.card (Fin (m ℓ) × Fin 2) + Fintype.card (hid ℓ) :=
    fun ℓ => (hcard ℓ).symm ▸ hW ℓ
  -- the gain with SwiGLU blocks (`silu`)
  exact ae_funDim_attentionPosGated_residual_rmsNorm_ge_add (dh := fun ℓ => Fin (m ℓ) × Fin 2)
    (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) Fin.val) b hε hasDerivAt_silu
    analyticOnNhd_silu (silu_gatedUnitsRescale _ _ _) μ hd hdIn hdOut hdh' hdh0 hW' 2 1 0 h1 h2
    h22 h21 h20 (fun ℓ => rotaryPow (standardAngle (m ℓ)) 1) hdet hK1 hK2 hcomm

end Skips
