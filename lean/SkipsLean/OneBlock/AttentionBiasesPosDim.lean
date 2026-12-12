import SkipsLean.OneBlock.AttentionBiasesDim
import SkipsLean.OneBlock.AttentionPosDim
import SkipsLean.Symmetry.AttentionPosHeadsBiases

/-!
# One attention block with a position bias on the scores and bias vectors: the dimension

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 3: "Let every head have a fixed bias `b_i(t, s)` on its scores, as
in ALiBi. Then Theorem B.1 for attention blocks, Lemma A.27 and Theorem 4.7 hold as stated, with
`2 d_h²` layer symmetries per head, on sequences of at least two tokens." Theorem B.1 (i) of the
skips paper: "Let the network have no normalization, with or without biases, and let the block
have width at least `d_model`, where the width of an attention block is `H d_h`. For generic
parameters the skipless network has functional dimension `P − 2 d_model² − s` and the residual
network `P − d_model² − s`; with biases on the embedding, the block and the readout, counted in
`P`, both values are `2 d_model` lower, and `2 d_model + 2 H d_h` lower for attention. Both
networks satisfy the equality condition, and the skip raises the functional dimension by exactly
`d_model²`." The note's proof of Theorem 3: "So equation (16) holds with `log κ_i` in the place
of `log k`. These constants are biases of the tanh units, which Lemma B.3 allows […]. With biases
on the queries and keys, the key biases still shift all scores of a token equally."

Here, for one attention block with a fixed bias `b 0 i t s` on the scores and no kernel
(`Arch.attentionPos sees id H dh (fun _ _ _ => 1) b`), with bias vectors (`Network/Biases.lean`),
the twins of the statements of `OneBlock/AttentionBiasesDim.lean`: for a mask in which every
token sees at least one token and a token `t₂` that sees itself and another token `t₁`,

* `funDimB_attentionBias_oneBlock`, `funDimB_attentionBias_oneBlock_residual`:
  `fd = P − 2 d² − 2 d − 2 H d_h² − 2 H d_h` without the skip and
  `fd = P − d² − 2 d − 2 H d_h² − 2 H d_h` with it, `P` counting the bias vectors, under the
  conditions `OneBlockGenericAttention` on the weights;
* `ae_funDimB_attentionBias_oneBlock`, `…_residual`, `…_residual_eq_add`: the same at generic
  weights and bias vectors for `d_in, d_out ≥ d ≥ 2`, `d_h ≤ d`, `H d_h ≥ d`, and the skip raises
  the functional dimension by exactly `d²`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh : Fin 1 → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)]
variable (b : ∀ ℓ, H ℓ → T → T → ℝ)

/-! ### Helpers: the parameters with bias vectors of the two architectures -/

/-- Helper: bias vectors of `Arch.attention`, as bias vectors of the network with the position
bias `b` (the same rows). -/
private def biasTo_bpd (c : Biases (Arch.attention (T := T) (d := d) sees id H dh) dOut) :
    Biases (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b) dOut :=
  ⟨c.E, c.read, c.write, c.D⟩

/-- Helper: bias vectors of the network with the position bias `b`, as bias vectors of
`Arch.attention` (the same rows). -/
private def biasOf_bpd
    (c : Biases (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b) dOut) :
    Biases (Arch.attention (T := T) (d := d) sees id H dh) dOut :=
  ⟨c.E, c.read, c.write, c.D⟩

omit [Fintype d] [DecidableEq d] [Fintype dOut] in
/-- Helper: `biasOf_bpd` undoes `biasTo_bpd`. -/
private theorem biasOf_biasTo_bpd
    (c : Biases (Arch.attention (T := T) (d := d) sees id H dh) dOut) :
    biasOf_bpd b (biasTo_bpd b c) = c := by
  cases c
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dOut] in
/-- Helper: `biasTo_bpd` undoes `biasOf_bpd`. -/
private theorem biasTo_biasOf_bpd
    (c : Biases (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b) dOut) :
    biasTo_bpd b (biasOf_bpd b c) = c := by
  cases c
  rfl

/-- Helper: the parameters with bias vectors of `Arch.attention` and of the network with the
position bias `b` are the same vector space (`Params.posEquiv` on the weights, the identity on
the bias vectors). -/
private def eqv_bpd :
    ParamsB (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut
      ≃ₗ[ℝ] ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
        dIn dOut where
  toFun q := (Params.toPos (fun _ _ _ => 1) b q.1, biasTo_bpd b q.2)
  invFun q := (Params.ofPos (K := fun _ _ _ => 1) (b := b) q.1, biasOf_bpd b q.2)
  left_inv q := Prod.ext (Params.ofPos_toPos _ b q.1) (biasOf_biasTo_bpd b q.2)
  right_inv q := Prod.ext (Params.toPos_ofPos q.1) (biasTo_biasOf_bpd b q.2)
  map_add' q r := Prod.ext ((Params.posEquiv _ b).map_add q.1 r.1)
    (Biases.ext' rfl (fun _ => rfl) (fun _ => rfl) rfl)
  map_smul' c q := Prod.ext ((Params.posEquiv _ b).map_smul c q.1)
    (Biases.ext' rfl (fun _ => rfl) (fun _ => rfl) rfl)

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the weights of `eqv_bpd b q` are those of `q`. -/
private theorem eqv_fst_bpd
    (q : ParamsB (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) :
    (eqv_bpd b q).1 = q.1.toPos _ b := rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the read bias vectors of `eqv_bpd b q` are those of `q`. -/
private theorem eqv_snd_read_bpd
    (q : ParamsB (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) (ℓ : Fin 1) :
    (eqv_bpd b q).2.read ℓ = q.2.read ℓ := rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the write bias vectors of `eqv_bpd b q` are those of `q`. -/
private theorem eqv_snd_write_bpd
    (q : ParamsB (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) (ℓ : Fin 1) :
    (eqv_bpd b q).2.write ℓ = q.2.write ℓ := rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the bias vectors of `eqv_bpd b q` are `biasTo_bpd b q.2`. -/
private theorem eqv_snd_bpd
    (q : ParamsB (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) :
    (eqv_bpd b q).2 = biasTo_bpd b q.2 := rfl

omit [Fintype d] [DecidableEq d] [Fintype dOut] in
/-- Helper: `biasTo_bpd` keeps the embedding bias. -/
private theorem biasTo_E_bpd (c : Biases (Arch.attention (T := T) (d := d) sees id H dh) dOut) :
    (biasTo_bpd b c).E = c.E := by
  cases c
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dOut] in
/-- Helper: `biasTo_bpd` keeps the readout bias. -/
private theorem biasTo_D_bpd (c : Biases (Arch.attention (T := T) (d := d) sees id H dh) dOut) :
    (biasTo_bpd b c).D = c.D := by
  cases c
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the weights of `(eqv_bpd b).symm q` are those of `q`. -/
private theorem eqv_symm_fst_bpd
    (q : ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
      dIn dOut) :
    ((eqv_bpd b).symm q).1 = Params.ofPos q.1 := rfl

/-! ### Helpers: the block with the position bias -/

omit [Fintype d] [DecidableEq d] in
/-- Helper: the map of block `ℓ` with the position bias `b` and no kernel: head `q.1` has the
scores `⟨q_t, k_s⟩ / √d_h + b ℓ q.1 t s` (the sum with the kernel `1` collapses). -/
private theorem fPos_apply_bpd (ℓ : Fin 1) (M : Matrix T (H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))) ℝ)
    (t : T) (q : H ℓ × dh ℓ) :
    (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b).f ℓ M t q
      = ∑ s, attnWeights sees (Matrix.of fun t' s' => (Real.sqrt (Fintype.card (dh ℓ)))⁻¹
          * ∑ k, M t' (q.1, Sum.inl k) * M s' (q.1, Sum.inr (Sum.inl k)) + b ℓ q.1 t' s') t s
        * M s (q.1, Sum.inr (Sum.inr q.2)) := by
  -- the score matrices agree entrywise
  have hZ : (Matrix.of fun t' s' => (Real.sqrt (Fintype.card (dh ℓ)))⁻¹
        * (∑ k, ∑ k', M t' (q.1, Sum.inl k) * (1 : Matrix (dh ℓ) (dh ℓ) ℝ) k k'
            * M s' (q.1, Sum.inr (Sum.inl k'))) + b ℓ q.1 t' s' : Matrix T T ℝ)
      = Matrix.of fun t' s' => (Real.sqrt (Fintype.card (dh ℓ)))⁻¹
        * ∑ k, M t' (q.1, Sum.inl k) * M s' (q.1, Sum.inr (Sum.inl k)) + b ℓ q.1 t' s' := by
    ext t' s'
    simp [Matrix.one_apply]
  show ∑ s, attnWeights sees (Matrix.of fun t' s' => (Real.sqrt (Fintype.card (dh ℓ)))⁻¹
        * (∑ k, ∑ k', M t' (q.1, Sum.inl k) * (1 : Matrix (dh ℓ) (dh ℓ) ℝ) k k'
            * M s' (q.1, Sum.inr (Sum.inl k'))) + b ℓ q.1 t' s') t s
      * M s (q.1, Sum.inr (Sum.inr q.2)) = _
  rw [hZ]

omit [Fintype d] [DecidableEq d] in
/-- Helper: `fPos_apply_bpd` for the whole matrix, so that it rewrites under sums. -/
private theorem fPos_eq_bpd (ℓ : Fin 1) (M : Matrix T (H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))) ℝ) :
    (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b).f ℓ M
      = Matrix.of fun t (q : H ℓ × dh ℓ) =>
        ∑ s, attnWeights sees (Matrix.of fun t' s' => (Real.sqrt (Fintype.card (dh ℓ)))⁻¹
          * ∑ k, M t' (q.1, Sum.inl k) * M s' (q.1, Sum.inr (Sum.inl k)) + b ℓ q.1 t' s') t s
        * M s (q.1, Sum.inr (Sum.inr q.2)) := by
  ext t q
  exact fPos_apply_bpd b ℓ M t q

omit [Fintype d] [DecidableEq d] [Fintype dOut] in
/-- Helper: `biasTo_bpd` keeps the write biases. -/
private theorem biasTo_write_bpd (c : Biases (Arch.attention (T := T) (d := d) sees id H dh) dOut)
    (ℓ : Fin 1) :
    (biasTo_bpd b c).write ℓ = c.write ℓ := by
  cases c
  rfl

/-! ### Helpers: the reduction with the position bias -/

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (twin of `f_attention_bias_abi`): the block with the position bias on
`h W_read + b_read`, times the write: head `i` has the scores `(q_t · k_s) / √d_h + b 0 i t s`
with the queries `h W_{Q,i} + b_{Q,i}` and the keys `h W_{K,i} + b_{K,i}`, and the values
`h W_{V,i} + b_{V,i}`. -/
private theorem f_pos_bias_bpd (p : ParamsB (Arch.attention (T := T) (d := d) sees id H dh) dIn
    dOut) (h : Matrix T d ℝ) :
    (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b).f 0 (h * (eqv_bpd b
        p).1.read 0 + Matrix.of fun _ => (eqv_bpd b p).2.read 0)
        * (eqv_bpd b p).1.write 0
      = ∑ i, attnWeights sees ((Real.sqrt (Fintype.card (dh 0)))⁻¹ •
          ((h * attnQ p.1 i + Matrix.of fun _ => attnBQ p.2 i)
            * (h * attnK p.1 i + Matrix.of fun _ => attnBK p.2 i)ᵀ)
          + Matrix.of fun t s => b 0 i t s)
        * (h * attnV p.1 i + Matrix.of fun _ => attnBV p.2 i) * attnO p.1 i := by
  rw [eqv_fst_bpd, Params.toPos_read, Params.toPos_write, eqv_snd_read_bpd, fPos_eq_bpd]
  ext t a
  simp only [Matrix.sum_apply]
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  rfl

/-- Helper (copy of the private `attnWeights_add_row_abi`): adding to the scores a function of
the row index alone does not change the weights. -/
private theorem attnWeights_add_row_bpd (Z : Matrix T T ℝ) (r : T → ℝ) :
    attnWeights sees (Z + Matrix.of fun t _ => r t) = attnWeights sees Z := by
  ext t s
  simp only [attnWeights, Matrix.of_apply, Matrix.add_apply]
  split_ifs with h
  · have e : (∑ s', if sees t s' then Real.exp (Z t s' + r t) else 0)
        = (∑ s', if sees t s' then Real.exp (Z t s') else 0) * Real.exp (r t) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s' _ => ?_
      split_ifs
      · rw [Real.exp_add]
      · rw [zero_mul]
    rw [e, Real.exp_add, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  · rfl

/-- Helper: the same with the position bias `Y` added after the function of the row. -/
private theorem attnWeights_add_row2_bpd (Z Y : Matrix T T ℝ) (r : T → ℝ) :
    attnWeights sees (Z + (Matrix.of fun t _ => r t) + Y) = attnWeights sees (Z + Y) := by
  rw [add_right_comm, attnWeights_add_row_bpd]

/-- Helper (copy of the private `attnWeights_sum_abi`): row `t` of the weights sums to `1` when
token `t` sees some token. -/
private theorem attnWeights_sum_bpd (Z : Matrix T T ℝ) (t : T) (ht : ∃ s, sees t s) :
    ∑ s, attnWeights sees Z t s = 1 := by
  have hS : 0 < ∑ s', if sees t s' then Real.exp (Z t s') else 0 := by
    obtain ⟨s, hs⟩ := ht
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

/-- Helper (copy of the private `dot_vecMul_abi`): `(a P) · (c N) = a (P Nᵀ) cᵀ`. -/
private theorem dot_vecMul_bpd {m n : Type*} [Fintype m] [Fintype n] (a c : m → ℝ)
    (P N : Matrix m n ℝ) : (a ᵥ* P) ⬝ᵥ (c ᵥ* N) = a ⬝ᵥ ((P * Nᵀ) *ᵥ c) := by
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- Helper (copy of the private `smul_mul_transpose_apply_abi`): an entry of `c A Bᵀ`. -/
private theorem smul_mul_transpose_apply_bpd {m n : Type*} [Fintype n] (c : ℝ)
    (A B : Matrix m n ℝ) (t s : m) : (c • (A * Bᵀ)) t s = c * (A t ⬝ᵥ B s) := rfl

omit [DecidableEq d] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (copy of the private `scores_abi`): the scores of head `i` with bias vectors at
`h_0 = x E + b_E`, before the position bias, are `x B_i xᵀ + 1 (x β_iᵀ)ᵀ` plus a function of
the row index alone. -/
private theorem scores_bpd (p : ParamsB (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (x : Matrix T dIn ℝ) (i : H 0) :
    (Real.sqrt (Fintype.card (dh 0)))⁻¹ •
        (((x * p.1.E + Matrix.of fun _ => p.2.E) * attnQ p.1 i
            + Matrix.of fun _ => attnBQ p.2 i)
          * ((x * p.1.E + Matrix.of fun _ => p.2.E) * attnK p.1 i
            + Matrix.of fun _ => attnBK p.2 i)ᵀ)
      = x * attnScore p.1 i * xᵀ + (Matrix.of fun _ s => (x *ᵥ attnScoreBias p i) s)
        + Matrix.of fun t _ => (Real.sqrt (Fintype.card (dh 0)))⁻¹ *
          ((x t ᵥ* (p.1.E * attnQ p.1 i) + (p.2.E ᵥ* attnQ p.1 i + attnBQ p.2 i))
            ⬝ᵥ (p.2.E ᵥ* attnK p.1 i + attnBK p.2 i)) := by
  -- the rows `q_t = x_t E W_Q + (b_E W_Q + b_Q)` and `k_s = x_s E W_K + (b_E W_K + b_K)`
  have hq : ∀ t, ((x * p.1.E + Matrix.of fun _ => p.2.E) * attnQ p.1 i
      + Matrix.of fun _ => attnBQ p.2 i : Matrix T (dh 0) ℝ) t
      = x t ᵥ* (p.1.E * attnQ p.1 i) + (p.2.E ᵥ* attnQ p.1 i + attnBQ p.2 i) := by
    intro t
    show (x t ᵥ* p.1.E + p.2.E) ᵥ* attnQ p.1 i + attnBQ p.2 i = _
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, add_assoc]
  have hk : ∀ s, ((x * p.1.E + Matrix.of fun _ => p.2.E) * attnK p.1 i
      + Matrix.of fun _ => attnBK p.2 i : Matrix T (dh 0) ℝ) s
      = x s ᵥ* (p.1.E * attnK p.1 i) + (p.2.E ᵥ* attnK p.1 i + attnBK p.2 i) := by
    intro s
    show (x s ᵥ* p.1.E + p.2.E) ᵥ* attnK p.1 i + attnBK p.2 i = _
    rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, add_assoc]
  -- `x_t B_i x_sᵀ = (x_t E W_Q) · (x_s E W_K) / √d_h`
  have hB : ∀ t s, (x * attnScore p.1 i * xᵀ) t s = (Real.sqrt (Fintype.card (dh 0)))⁻¹
      * ((x t ᵥ* (p.1.E * attnQ p.1 i)) ⬝ᵥ (x s ᵥ* (p.1.E * attnK p.1 i))) := by
    intro t s
    rw [Matrix.mul_mul_apply, Matrix.transpose_transpose, attnScore, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, dot_vecMul_bpd, Matrix.transpose_mul, ← Matrix.mul_assoc]
  -- `x_s β_iᵀ = (b_E W_Q + b_Q) · (x_s E W_K) / √d_h`
  have hβ : ∀ s, (x *ᵥ attnScoreBias p i) s = (Real.sqrt (Fintype.card (dh 0)))⁻¹
      * ((p.2.E ᵥ* attnQ p.1 i + attnBQ p.2 i) ⬝ᵥ (x s ᵥ* (p.1.E * attnK p.1 i))) := by
    intro s
    show x s ⬝ᵥ attnScoreBias p i = _
    rw [attnScoreBias, dotProduct_smul, smul_eq_mul, ← Matrix.transpose_mul,
      Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
  ext t s
  rw [smul_mul_transpose_apply_bpd, hq, hk, Matrix.add_apply, Matrix.add_apply, Matrix.of_apply,
    Matrix.of_apply, hB, hβ]
  simp only [add_dotProduct, dotProduct_add]
  ring

/-- Helper (copy of the private `vecMul_rows_abi`): a probability vector `a` against rows
`Y_s = X_s P + w` gives `(a X) P + w`. -/
private theorem vecMul_rows_bpd {m n k : Type*} [Fintype m] [Fintype n] (a : m → ℝ)
    (ha : ∑ s, a s = 1) (X : Matrix m n ℝ) (Y : Matrix m k ℝ) (P : Matrix n k ℝ) (w : k → ℝ)
    (hY : ∀ s, Y s = X s ᵥ* P + w) : a ᵥ* Y = (a ᵥ* X) ᵥ* P + w := by
  rw [Matrix.vecMul_eq_sum, Matrix.vecMul_eq_sum a X]
  simp only [hY, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, ha, one_smul,
    Matrix.sum_vecMul, Matrix.smul_vecMul]

/-- Helper: row `t` of `A + B`. -/
private theorem row_add_bpd {m n : Type*} (A B : Matrix m n ℝ) (t : m) :
    (A + B) t = A t + B t := rfl

/-- Helper: row `t` of the matrix whose rows are all `v`. -/
private theorem row_of_bpd {m n : Type*} (v : n → ℝ) (t : m) :
    (Matrix.of fun _ : m => v) t = v := rfl

/-- Helper: row `t` of a sum of matrices. -/
private theorem row_sum_bpd {ι m n : Type*} [Fintype ι] (F : ι → Matrix m n ℝ) (t : m) :
    (∑ i, F i) t = ∑ i, F i t :=
  Finset.sum_apply t _ _

omit [DecidableEq d] [Fintype dOut] in
/-- Helper (twin of `evalB_attention_oneBlock_row`): the reduction with the position bias. At a
token `t` that sees at least one token, the network of one block with the position bias and bias
vectors and the stream matrix `S 0` gives the row `x_t E S_0 D + ∑_i ∑_s a_ts^{(i)} x_s C_i + γ`,
where the weights `a_ts^{(i)}` are those of the scores `x_t B_i x_s^⊤ + β_i x_s^⊤ + b 0 i t s`:
the key biases drop out with or without the position bias. -/
private theorem evalB_pos_row_bpd (S : Fin 1 → Matrix d d ℝ) (p : ParamsB (Arch.attention (T := T)
    (d := d) sees id H dh) dIn dOut)
    (x : Matrix T dIn ℝ) (t : T) (ht : ∃ s, sees t s) :
    evalB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b) S (eqv_bpd b p).1
        (eqv_bpd b p).2 x t
      = (x * (p.1.E * S 0 * p.1.D)
          + ∑ i, attnWeights sees (x * attnScore p.1 i * xᵀ
              + (Matrix.of fun _ s => (x *ᵥ attnScoreBias p i) s)
              + Matrix.of fun t s => b 0 i t s) * x * attnValue p.1 i) t
        + attnConst S p := by
  have h1 : (Fin.last 1 : Fin 2) = (0 : Fin 1).succ := rfl
  have hχ : (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b).χ = id := rfl
  -- `h_1 = h_0 S_0 + f(h_0 W_read + b_read) W_write + b_write` with `h_0 = x E + b_E`
  rw [evalB, h1, hiddenB_succ, Fin.castSucc_zero, hiddenB_zero, hχ, id_eq, id_eq,
    f_pos_bias_bpd]
  rw [eqv_fst_bpd, Params.toPos_E, Params.toPos_D, eqv_snd_bpd, biasTo_E_bpd, biasTo_write_bpd,
    biasTo_D_bpd]
  -- the scores: the key biases drop out
  simp only [scores_bpd, attnWeights_add_row2_bpd]
  -- row `t` of head `i`: `(∑_s a_ts x_s) C_i + (b_E W_V + b_V) W_O`, as the weights sum to `1`
  have hi : ∀ i, (attnWeights sees (x * attnScore p.1 i * xᵀ
        + (Matrix.of fun _ s => (x *ᵥ attnScoreBias p i) s) + Matrix.of fun t s => b 0 i t s)
      * ((x * p.1.E + Matrix.of fun _ => p.2.E) * attnV p.1 i
        + Matrix.of fun _ => attnBV p.2 i) * attnO p.1 i : Matrix T d ℝ) t
      = (attnWeights sees (x * attnScore p.1 i * xᵀ
          + (Matrix.of fun _ s => (x *ᵥ attnScoreBias p i) s)
          + Matrix.of fun t s => b 0 i t s) t ᵥ* x)
          ᵥ* (p.1.E * attnV p.1 i * attnO p.1 i)
        + (p.2.E ᵥ* attnV p.1 i + attnBV p.2 i) ᵥ* attnO p.1 i := by
    intro i
    rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul,
      vecMul_rows_bpd _ (attnWeights_sum_bpd _ t ht) x _ (p.1.E * attnV p.1 i) _ fun s => by
        show (x s ᵥ* p.1.E + p.2.E) ᵥ* attnV p.1 i + attnBV p.2 i = _
        rw [Matrix.add_vecMul, Matrix.vecMul_vecMul, add_assoc],
      Matrix.add_vecMul, Matrix.vecMul_vecMul]
  rw [row_add_bpd, Matrix.mul_apply_eq_vecMul, row_add_bpd, row_add_bpd, row_sum_bpd,
    Finset.sum_congr rfl fun i _ => hi i]
  simp only [row_add_bpd, row_of_bpd, row_sum_bpd, Matrix.mul_apply_eq_vecMul]
  -- collect the terms
  simp only [attnValue, attnConst, Matrix.add_vecMul, Matrix.sum_vecMul, Matrix.vecMul_vecMul,
    Finset.sum_add_distrib, Matrix.mul_assoc]
  abel

/-! ### Helpers: the row of the second token -/

/-- Helper (copy of `one_sub_weight_ob2`): `1 - e^z / (e^z + k e^{z - w})
= ½ - ½ tanh(½ (w - log k))` for `k > 0`. -/
private theorem one_sub_weight_bpd (z w k : ℝ) (hk : 0 < k) :
    1 - Real.exp z / (Real.exp z + k * Real.exp (z - w))
      = 1 / 2 - 1 / 2 * Real.tanh (1 / 2 * (w - Real.log k)) := by
  obtain ⟨y, hy⟩ : ∃ y, y = 1 / 2 * (w - Real.log k) := ⟨_, rfl⟩
  rw [← hy]
  have hw : w = y + y + Real.log k := by rw [hy]; ring
  have he : Real.exp w = Real.exp y * Real.exp y * k := by
    rw [hw, Real.exp_add, Real.exp_add, Real.exp_log hk]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_sub, he, Real.exp_neg]
  have h1 := Real.exp_pos z
  have h2 := Real.exp_pos y
  field_simp
  ring

/-- Helper (copy of `vecMul_rows_ob2`): a probability vector `p` against the rows `u` at `t₂`
and `u - v` elsewhere gives `u - (1 - p_{t₂}) v`. -/
private theorem vecMul_two_rows_bpd {m n : Type*} [Fintype m] [DecidableEq m] (t₂ : m)
    (p : m → ℝ) (hp : ∑ s, p s = 1) (X : Matrix m n ℝ) (u v : n → ℝ) (hX2 : X t₂ = u)
    (hXs : ∀ s, s ≠ t₂ → X s = u - v) :
    p ᵥ* X = u - (1 - p t₂) • v := by
  have h1 : ∑ s ∈ Finset.univ.erase t₂, p s = 1 - p t₂ := by
    rw [← hp, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₂)]
    ring
  have h2 : ∑ s ∈ Finset.univ.erase t₂, p s • X s = ∑ s ∈ Finset.univ.erase t₂, p s • (u - v) :=
    Finset.sum_congr rfl fun s hs => by rw [hXs s (Finset.ne_of_mem_erase hs)]
  rw [Matrix.vecMul_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₂), hX2, h2,
    ← Finset.sum_smul, h1]
  module

/-- Helper: a line `τ ↦ M + τ N` of matrices has the derivative `N`. -/
private theorem hasDerivAt_line_bpd {m n : Type*} [Fintype m] [Fintype n] (M N : Matrix m n ℝ) :
    HasDerivAt (fun τ : ℝ => M + τ • N) N 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const N).const_add M
  rw [one_smul] at h
  exact h

/-- Helper: a line `τ ↦ u + τ w` of vectors has the derivative `w`. -/
private theorem hasDerivAt_vline_bpd {n : Type*} [Fintype n] (u w : n → ℝ) :
    HasDerivAt (fun τ : ℝ => u + τ • w) w 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add u
  rw [one_smul] at h
  exact h

/-- Helper: the product rule for two matrix curves, entry by entry. -/
private theorem hasDerivAt_mul_bpd {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ} {A' : Matrix m n ℝ} {B' : Matrix n p ℝ}
    (hA : HasDerivAt A A' 0) (hB : HasDerivAt B B' 0) :
    HasDerivAt (fun τ => A τ * B τ) (A' * B 0 + A 0 * B') 0 := by
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun c => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA a) b).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB b) c)
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact h

/-- Helper: the transpose of a matrix curve has the transposed derivative. -/
private theorem hasDerivAt_transpose_bpd {m n : Type*} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} (hA : HasDerivAt A A' 0) :
    HasDerivAt (fun τ => (A τ)ᵀ) A'ᵀ 0 :=
  hasDerivAt_pi.2 fun b => hasDerivAt_pi.2 fun a => hasDerivAt_pi.1 (hasDerivAt_pi.1 hA a) b

/-- Helper: the product rule for a vector curve times a matrix curve. -/
private theorem hasDerivAt_vecMul2_bpd {m n : Type*} [Fintype m] [Fintype n]
    {a : ℝ → m → ℝ} {N : ℝ → Matrix m n ℝ} {a' : m → ℝ} {N' : Matrix m n ℝ}
    (ha : HasDerivAt a a' 0) (hN : HasDerivAt N N' 0) :
    HasDerivAt (fun τ => a τ ᵥ* N τ) (a' ᵥ* N 0 + a 0 ᵥ* N') 0 := by
  refine hasDerivAt_pi.2 fun b => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_pi.1 ha j).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hN j) b)
  have e : (a' ᵥ* N 0 + a 0 ᵥ* N') b = ∑ j, (a' j * N 0 j b + a 0 j * N' j b) := by
    rw [Finset.sum_add_distrib]
    rfl
  rw [e]
  exact h

/-- Helper: `τ ↦ f(τ) ⬝ v` has the derivative `f' ⬝ v`. -/
private theorem hasDerivAt_dotProduct_bpd {n : Type*} [Fintype n] (v : n → ℝ) {f : ℝ → n → ℝ}
    {f' : n → ℝ} (hf : HasDerivAt f f' 0) : HasDerivAt (fun τ => f τ ⬝ᵥ v) (f' ⬝ᵥ v) 0 :=
  HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (hasDerivAt_pi.1 hf j).mul_const (v j)

/-- Helper (copy of `hasDerivAt_vecMul_ob2`): `τ ↦ x N(τ)` has the derivative `x N'`. -/
private theorem hasDerivAt_vecMul_bpd {m n : Type*} [Fintype m] [Fintype n] (x : m → ℝ)
    {N : ℝ → Matrix m n ℝ} {N' : Matrix m n ℝ} (hN : HasDerivAt N N' 0) :
    HasDerivAt (fun τ => x ᵥ* N τ) (x ᵥ* N') 0 :=
  hasDerivAt_pi.2 fun b => HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hN a) b).const_mul (x a)

/-- Helper (copy of `hasDerivAt_mulVec_ob2`): `τ ↦ N(τ) y` has the derivative `N' y`. -/
private theorem hasDerivAt_mulVec_bpd {m n : Type*} [Fintype m] [Fintype n] (y : n → ℝ)
    {N : ℝ → Matrix m n ℝ} {N' : Matrix m n ℝ} (hN : HasDerivAt N N' 0) :
    HasDerivAt (fun τ => N τ *ᵥ y) (N' *ᵥ y) 0 :=
  hasDerivAt_pi.2 fun a => HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hN a) b).mul_const (y b)

/-- Helper (`hasDerivAt_units_ob2` with moving biases): the derivative at `0` of
`τ ↦ x M(τ) + γ(τ) + ∑_i tanh(x c_i(τ) + β_i(τ)) a_i(τ)`, in the form of `UnitsRigid`. -/
private theorem hasDerivAt_units_bpd {n k q : Type*} [Fintype n] [Fintype k] [Fintype q]
    (x : n → ℝ) {Mf : ℝ → Matrix n k ℝ} {γf : ℝ → k → ℝ} {cf : q → ℝ → n → ℝ}
    {βf : q → ℝ → ℝ} {af : q → ℝ → k → ℝ} {M' : Matrix n k ℝ} {γ' : k → ℝ}
    {c' c0 : q → n → ℝ} {β' β0 : q → ℝ} {a' a0 : q → k → ℝ} (hM : HasDerivAt Mf M' 0)
    (hγ : HasDerivAt γf γ' 0) (hc : ∀ i, HasDerivAt (cf i) (c' i) 0)
    (hβ : ∀ i, HasDerivAt (βf i) (β' i) 0) (ha : ∀ i, HasDerivAt (af i) (a' i) 0)
    (hc0 : ∀ i, cf i 0 = c0 i) (hβ0 : ∀ i, βf i 0 = β0 i) (ha0 : ∀ i, af i 0 = a0 i) :
    HasDerivAt (fun τ => x ᵥ* Mf τ + γf τ + ∑ i, Real.tanh (x ⬝ᵥ cf i τ + βf i τ) • af i τ)
      (x ᵥ* M' + γ' + ∑ i, (Real.tanh (x ⬝ᵥ c0 i + β0 i) • a' i
        + ((1 - Real.tanh (x ⬝ᵥ c0 i + β0 i) ^ 2) * (x ⬝ᵥ c' i + β' i)) • a0 i)) 0 := by
  -- the chain rule through `tanh` for every unit
  have hth : ∀ i, HasDerivAt (fun τ => Real.tanh (x ⬝ᵥ cf i τ + βf i τ))
      ((1 - Real.tanh (x ⬝ᵥ c0 i + β0 i) ^ 2) * (x ⬝ᵥ c' i + β' i)) 0 := by
    intro i
    have hdot : HasDerivAt (fun τ => x ⬝ᵥ cf i τ + βf i τ) (x ⬝ᵥ c' i + β' i) 0 :=
      (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (hasDerivAt_pi.1 (hc i) j).const_mul (x j)).fun_add (hβ i)
    exact (hasDerivAt_tanh _).comp_of_eq (0 : ℝ) hdot (by simp only [hc0, hβ0])
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hth i).smul (ha i)
  exact (((hasDerivAt_vecMul_bpd x hM).add hγ).add hsum).congr_deriv
    (by simp only [hc0, hβ0, ha0])

/-- Helper (copy of `eq_zero_of_mulVec_ob2`): a matrix `N` with `N v = 0` for all `v` near `v₀`
is `0`. -/
private theorem eq_zero_of_mulVec_bpd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {P : (n → ℝ) → Prop} {v₀ : n → ℝ} (hP : ∀ᶠ v in nhds v₀, P v) (N : Matrix m n ℝ)
    (h : ∀ v, P v → N *ᵥ v = 0) : N = 0 := by
  -- the kernel of `v ↦ N v` has nonempty interior, so it is everything
  have hK : LinearMap.ker (Matrix.mulVecLin N) = ⊤ := by
    refine Submodule.eq_top_of_nonempty_interior' _ ⟨v₀, ?_⟩
    exact interior_mono (fun v hv => LinearMap.mem_ker.2 (h v hv))
      (mem_interior_iff_mem_nhds.2 hP)
  ext a b
  have h1 : Pi.single b 1 ∈ LinearMap.ker (Matrix.mulVecLin N) := hK ▸ Submodule.mem_top
  have h2 := congrFun (LinearMap.mem_ker.1 h1) a
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at h2
  exact h2

/-- Helper (copy of `eq_zero_of_vecMul_ob2`): a matrix `N` with `v N = 0` for all `v` near `v₀`
is `0`. -/
private theorem eq_zero_of_vecMul_bpd {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {P : (m → ℝ) → Prop} {v₀ : m → ℝ} (hP : ∀ᶠ v in nhds v₀, P v) (N : Matrix m n ℝ)
    (h : ∀ v, P v → v ᵥ* N = 0) : N = 0 :=
  Matrix.transpose_eq_zero.1 (eq_zero_of_mulVec_bpd hP Nᵀ fun v hv => by
    rw [Matrix.mulVec_transpose]
    exact h v hv)

/-- Helper: a row `w` with `w vᵀ = 0` for all `v` near `v₀` is `0`. -/
private theorem eq_zero_of_dotProduct_bpd {n : Type*} [Fintype n] [DecidableEq n]
    {P : (n → ℝ) → Prop} {v₀ : n → ℝ} (hP : ∀ᶠ v in nhds v₀, P v) (w : n → ℝ)
    (h : ∀ v, P v → w ⬝ᵥ v = 0) : w = 0 := by
  have hN := eq_zero_of_mulVec_bpd hP (Matrix.of fun _ : Unit => w) fun v hv => by
    funext u
    exact h v hv
  exact congrFun hN ()

/-- Helper (twin of `attnWeights_row_abi`): the weights of row `t₂` when `t₂` sees itself with
the score `z` and every other token `s` with the score `z - w + δ s`: they sum to `1`, and the
weight at `t₂` is `e^z / (e^z + κ e^{z-w})` with `κ = ∑_{s ≠ t₂, t₂ sees s} e^{δ s}`. -/
private theorem attnWeights_row_bpd [DecidableEq T] (t₂ : T) (hs2 : sees t₂ t₂)
    (Z : Matrix T T ℝ) (z w : ℝ) (δ : T → ℝ) (hz : Z t₂ t₂ = z)
    (hzw : ∀ s, s ≠ t₂ → Z t₂ s = z - w + δ s) :
    (∑ s, attnWeights sees Z t₂ s = 1) ∧ attnWeights sees Z t₂ t₂
      = Real.exp z / (Real.exp z
        + (∑ s ∈ Finset.univ.filter (fun s => sees t₂ s ∧ s ≠ t₂), Real.exp (δ s))
          * Real.exp (z - w)) := by
  obtain ⟨den, hden⟩ : ∃ den, den = ∑ s', if sees t₂ s' then Real.exp (Z t₂ s') else 0 :=
    ⟨_, rfl⟩
  have hpos : 0 < den := by
    rw [hden]
    refine Finset.sum_pos' (fun s _ => ?_) ⟨t₂, Finset.mem_univ _, ?_⟩
    · split_ifs <;> positivity
    · rw [ite_eq_left hs2]
      exact Real.exp_pos _
  -- the denominator is `e^z + κ e^{z - w}`
  have hden' : den = Real.exp z
      + (∑ s ∈ Finset.univ.filter (fun s => sees t₂ s ∧ s ≠ t₂), Real.exp (δ s))
        * Real.exp (z - w) := by
    have hs : ∀ s, (if sees t₂ s then Real.exp (Z t₂ s) else 0)
        = (if s = t₂ then Real.exp z else 0)
          + (if sees t₂ s ∧ s ≠ t₂ then Real.exp (δ s) * Real.exp (z - w) else 0) := by
      intro s
      by_cases h : s = t₂
      · subst h
        simp [hs2, hz]
      · by_cases hst : sees t₂ s
        · rw [ite_eq_left hst, ite_eq_right h, ite_eq_left ⟨hst, h⟩, zero_add, hzw s h,
            Real.exp_add, mul_comm]
        · simp [h, hst]
    rw [hden, Finset.sum_congr rfl fun s _ => hs s, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ← Finset.sum_filter, ← Finset.sum_mul, ite_eq_left (Finset.mem_univ t₂)]
  have hP : ∀ s, attnWeights sees Z t₂ s
      = (if sees t₂ s then Real.exp (Z t₂ s) else 0) / den := by
    intro s
    simp only [attnWeights, Matrix.of_apply, ← hden]
    split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_congr rfl fun s _ => hP s, ← Finset.sum_div, ← hden, div_self hpos.ne']
  · rw [hP, ite_eq_left hs2, hz, hden']

/-- Helper (twin of `row_two_tokens_abi`): row `t₂` of `P_i(x) x`, with the scores
`x B xᵀ + 1 (x βᵀ)ᵀ + bb`, at the input with the row `u` at `t₂` and `u - v` elsewhere is
`u - (½ - ½ tanh(½ (u B v^⊤ + β v^⊤ - log κ))) v`, with
`κ = ∑_{s ≠ t₂, t₂ sees s} e^{bb t₂ s − bb t₂ t₂}`. -/
private theorem row_two_tokens_bpd [DecidableEq T] (t₁ t₂ : T) (h12 : t₁ ≠ t₂)
    (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) (B : Matrix dIn dIn ℝ) (β u v : dIn → ℝ)
    (bb : T → T → ℝ) :
    (attnWeights sees ((Matrix.of fun t => if t = t₂ then u else u - v : Matrix T dIn ℝ) * B
        * (Matrix.of fun t => if t = t₂ then u else u - v : Matrix T dIn ℝ)ᵀ
        + (Matrix.of fun _ s =>
          ((Matrix.of fun t => if t = t₂ then u else u - v : Matrix T dIn ℝ) *ᵥ β) s)
        + Matrix.of fun t s => bb t s)
      * (Matrix.of fun t => if t = t₂ then u else u - v : Matrix T dIn ℝ)) t₂
      = u - ((1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.tanh ((1 / 2) * (u ⬝ᵥ (B *ᵥ v) + β ⬝ᵥ v
          - Real.log (∑ s ∈ Finset.univ.filter (fun s => sees t₂ s ∧ s ≠ t₂),
            Real.exp (bb t₂ s - bb t₂ t₂))))) • v := by
  obtain ⟨X, hX⟩ : ∃ X : Matrix T dIn ℝ, X = Matrix.of fun t => if t = t₂ then u else u - v :=
    ⟨_, rfl⟩
  rw [← hX]
  have hX2 : X t₂ = u := by
    rw [hX]
    exact ite_eq_left rfl
  have hXs : ∀ s, s ≠ t₂ → X s = u - v := fun s hs => by
    rw [hX]
    exact ite_eq_right hs
  -- the scores of row `t₂`: `u B X_sᵀ + X_s βᵀ + bb t₂ s`
  have hZ : ∀ s, (X * B * Xᵀ + (Matrix.of fun _ s => (X *ᵥ β) s)
      + Matrix.of fun t s => bb t s : Matrix T T ℝ) t₂ s
      = u ⬝ᵥ (B *ᵥ X s) + X s ⬝ᵥ β + bb t₂ s := by
    intro s
    rw [Matrix.add_apply, Matrix.add_apply, Matrix.of_apply, Matrix.of_apply,
      Matrix.mul_mul_apply, Matrix.transpose_transpose, hX2]
    rfl
  -- `κ > 0`: it has the term of `t₁`
  have hk : 0 < ∑ s ∈ Finset.univ.filter (fun s => sees t₂ s ∧ s ≠ t₂),
      Real.exp (bb t₂ s - bb t₂ t₂) :=
    Finset.sum_pos (fun s _ => Real.exp_pos _)
      ⟨t₁, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs1, h12⟩⟩
  obtain ⟨h1, h2⟩ := attnWeights_row_bpd t₂ hs2 (X * B * Xᵀ
      + (Matrix.of fun _ s => (X *ᵥ β) s) + Matrix.of fun t s => bb t s)
    (u ⬝ᵥ (B *ᵥ u) + u ⬝ᵥ β + bb t₂ t₂) (u ⬝ᵥ (B *ᵥ v) + β ⬝ᵥ v)
    (fun s => bb t₂ s - bb t₂ t₂) (by rw [hZ, hX2])
    (fun s hs => by
      rw [hZ, hXs s hs, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, dotProduct_comm v β]
      ring)
  rw [Matrix.mul_apply_eq_vecMul, vecMul_two_rows_bpd t₂ _ h1 X u v hX2 hXs, h2,
    one_sub_weight_bpd _ _ _ hk]

omit [DecidableEq d] [Fintype dOut] in
/-- Helper (twin of `evalB_attention_two_tokens`, equation (16) with the position bias and bias
vectors): let token `t₂` see itself and another token `t₁`. At the input with the row `u` at
`t₂` and the row `u − v` at every other token, the output at `t₂` is
`u (E S_0 D + ∑_i C_i) − ½ v ∑_i C_i + ½ ∑_i tanh(½ ((u B_i + β_i) v^⊤ − log κ_i)) v C_i + γ`,
with `κ_i = ∑_{s ≠ t₂, t₂ sees s} e^{b 0 i t₂ s − b 0 i t₂ t₂}`. -/
private theorem evalB_pos_two_tokens_bpd [DecidableEq T] (S : Fin 1 → Matrix d d ℝ)
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁)
    (p : ParamsB (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) (u v : dIn → ℝ) (κ : H
        0 → ℝ) (hκ : ∀ i, κ i = ∑ s ∈ Finset.univ.filter (fun s => sees t₂ s ∧ s ≠ t₂), Real.exp
        (b 0 i t₂ s - b 0 i t₂ t₂)) :
    evalB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b) S (eqv_bpd b p).1
        (eqv_bpd b p).2
        (Matrix.of fun t => if t = t₂ then u else u - v) t₂
      = u ᵥ* (p.1.E * S 0 * p.1.D + ∑ i, attnValue p.1 i)
        - (1 / 2 : ℝ) • (v ᵥ* ∑ i, attnValue p.1 i)
        + ∑ i, ((1 / 2 : ℝ) * Real.tanh ((1 / 2) * (u ⬝ᵥ (attnScore p.1 i *ᵥ v)
            + attnScoreBias p i ⬝ᵥ v - Real.log (κ i))))
          • (v ᵥ* attnValue p.1 i)
        + attnConst S p := by
  -- the reduction, at row `t₂`: head `i` gives `(u - (½ - ½ tanh(…)) v) C_i`
  have hi : ∀ i, (attnWeights sees ((Matrix.of fun t => if t = t₂ then u else u - v
        : Matrix T dIn ℝ) * attnScore p.1 i
        * (Matrix.of fun t => if t = t₂ then u else u - v : Matrix T dIn ℝ)ᵀ
        + (Matrix.of fun _ s => ((Matrix.of fun t => if t = t₂ then u else u - v
          : Matrix T dIn ℝ) *ᵥ attnScoreBias p i) s)
        + Matrix.of fun t s => b 0 i t s)
      * (Matrix.of fun t => if t = t₂ then u else u - v : Matrix T dIn ℝ) * attnValue p.1 i) t₂
      = (u - ((1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.tanh ((1 / 2) * (u ⬝ᵥ (attnScore p.1 i *ᵥ v)
          + attnScoreBias p i ⬝ᵥ v - Real.log (κ i)))) • v)
        ᵥ* attnValue p.1 i := fun i => by
    rw [hκ i, Matrix.mul_apply_eq_vecMul, row_two_tokens_bpd t₁ t₂ h12 hs2 hs1]
  have hu : (Matrix.of fun t => if t = t₂ then u else u - v : Matrix T dIn ℝ) t₂ = u :=
    ite_eq_left rfl
  rw [evalB_pos_row_bpd b S p _ t₂ ⟨t₂, hs2⟩, row_add_bpd, Matrix.mul_apply_eq_vecMul,
    hu, row_sum_bpd, Finset.sum_congr rfl fun i _ => hi i]
  -- collect the terms
  simp only [Matrix.vecMul_add, Matrix.vecMul_sum, Matrix.sub_vecMul, Matrix.smul_vecMul,
    sub_smul, Finset.sum_sub_distrib, Finset.smul_sum]
  abel

omit [DecidableEq d] in
/-- Helper (twin of `flatB_attention_oneBlock_keeps`, Step 2 with the position bias): let
token `t₂` see itself and another token `t₁`, and let some `v` have the columns `B_i v^⊤` nonzero
and pairwise non-collinear and every row `v C_i` nonzero. Then a flat direction `eqv η` of the
network with the position bias, bias vectors and the stream matrix `S 0` keeps `E S_0 D`, every
`B_i`, every `C_i`, every `β_i` and the constant `γ` to first order: the constants `log κ_i` are
biases of the tanh units, which Lemma B.3 allows. -/
private theorem flatB_pos_keeps_bpd [DecidableEq T] (S : Fin 1 → Matrix d d ℝ) (t₁ t₂ : T) (h12 :
    t₁ ≠ t₂)
    (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁)
    (p : ParamsB (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hv : ∃ v : dIn → ℝ, (∀ i, attnScore p.1 i *ᵥ v ≠ 0)
      ∧ (∀ i j, i ≠ j → ∀ r : ℝ, attnScore p.1 i *ᵥ v ≠ r • (attnScore p.1 j *ᵥ v))
      ∧ (∀ i, v ᵥ* attnValue p.1 i ≠ 0))
    (η : ParamsB (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hη : eqv_bpd b η ∈ flatB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1)
        b) S (eqv_bpd b p)) :
    (η.1.E * S 0 * p.1.D + p.1.E * S 0 * η.1.D = 0
        ∧ ∀ i, dAttnScore p.1 η.1 i = 0 ∧ dAttnValue p.1 η.1 i = 0)
      ∧ (∀ i, dAttnScoreBias p η i = 0) ∧ dAttnConst S p η = 0 := by
  classical
  -- the constants `κ_i = ∑_{s ≠ t₂, t₂ sees s} e^{b 0 i t₂ s − b 0 i t₂ t₂}` of the heads
  obtain ⟨κ, hκ⟩ : ∃ κ : H 0 → ℝ, ∀ i, κ i = ∑ s ∈ Finset.univ.filter (fun s => sees t₂ s ∧ s ≠
      t₂), Real.exp (b 0 i t₂ s - b 0 i t₂ t₂) := ⟨_, fun _ => rfl⟩
  -- along a flat direction the output at every input has the derivative `0`
  have hflat : ∀ x : Matrix T dIn ℝ, HasDerivAt (fun τ : ℝ =>
      evalB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b) S (eqv_bpd b (p
          + τ • η)).1 (eqv_bpd b (p + τ • η)).2 x) 0 0 := by
    intro x
    have hdiff := differentiable_evalB (A := (Arch.attentionPos (T := T) (d := d) sees id H dh
        (fun _ _ _ => 1) b)) (S := S) (dIn := dIn) (dOut := dOut)
      (fun ℓ => differentiable_f_attentionPos sees id H dh (fun _ _ _ => 1) b ℓ)
      differentiable_id x
    have h0 : fderiv ℝ (fun q : ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _
        _ => 1) b) dIn dOut => evalB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _
        => 1) b) S q.1 q.2 x) (eqv_bpd b p)
        (eqv_bpd b η) = 0 :=
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hη x)
    -- the line `τ ↦ p + τ η` has velocity `η`, and `eqv_bpd b` is linear
    have hline : HasDerivAt (fun τ : ℝ => p + τ • η) η 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add p
      rw [one_smul] at h
      exact h
    have hline' : HasDerivAt (fun τ : ℝ => eqv_bpd b (p + τ • η)) (eqv_bpd b η) 0 := by
      have h := (LinearMap.toContinuousLinearMap
        (eqv_bpd (dIn := dIn) (dOut := dOut) b).toLinearMap).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) hline
      exact h
    have hp0 : eqv_bpd b p = eqv_bpd b (p + (0 : ℝ) • η) := by rw [zero_smul, add_zero]
    exact ((hdiff (eqv_bpd b p)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline' hp0).congr_deriv
      h0
  -- the derivative of `E(τ) S_0 D(τ)`
  have hEMD : HasDerivAt (fun τ : ℝ => (p + τ • η).1.E * S 0 * (p + τ • η).1.D)
      (η.1.E * S 0 * p.1.D + p.1.E * S 0 * η.1.D) 0 :=
    (hasDerivAt_mul_bpd (hasDerivAt_mul_bpd (hasDerivAt_line_bpd p.1.E η.1.E)
      (hasDerivAt_const (0 : ℝ) (S 0))) (hasDerivAt_line_bpd p.1.D η.1.D)).congr_deriv
      (by simp only [zero_smul, add_zero, Matrix.mul_zero])
  -- equation (16) with biases along the line `p + τ η`, differentiated at `τ = 0`, for all `u`, `v`
  have hzero : ∀ u v : dIn → ℝ,
      u ᵥ* (η.1.E * S 0 * p.1.D + p.1.E * S 0 * η.1.D + ∑ i, dAttnValue p.1 η.1 i)
        + (-(1 / 2 : ℝ) • (v ᵥ* ∑ i, dAttnValue p.1 η.1 i) + dAttnConst S p η)
        + ∑ i, (Real.tanh (u ⬝ᵥ ((1 / 2 : ℝ) • (attnScore p.1 i *ᵥ v))
              + ((1 / 2) * (attnScoreBias p i ⬝ᵥ v) + -(1 / 2)
                * Real.log (κ i)))
            • ((1 / 2 : ℝ) • (v ᵥ* dAttnValue p.1 η.1 i))
          + ((1 - Real.tanh (u ⬝ᵥ ((1 / 2 : ℝ) • (attnScore p.1 i *ᵥ v))
              + ((1 / 2) * (attnScoreBias p i ⬝ᵥ v) + -(1 / 2)
                * Real.log (κ i))) ^ 2)
              * (u ⬝ᵥ ((1 / 2 : ℝ) • (dAttnScore p.1 η.1 i *ᵥ v))
                + (1 / 2) * (dAttnScoreBias p η i ⬝ᵥ v)))
            • ((1 / 2 : ℝ) • (v ᵥ* attnValue p.1 i))) = 0 := by
    intro u v
    have hG := hasDerivAt_units_bpd u
      (Mf := fun τ => (p + τ • η).1.E * S 0 * (p + τ • η).1.D
        + ∑ i, attnValue (p + τ • η).1 i)
      (γf := fun τ => -(1 / 2 : ℝ) • (v ᵥ* ∑ i, attnValue (p + τ • η).1 i)
        + attnConst S (p + τ • η))
      (cf := fun i τ => (1 / 2 : ℝ) • (attnScore (p + τ • η).1 i *ᵥ v))
      (βf := fun i τ => (1 / 2) * (attnScoreBias (p + τ • η) i ⬝ᵥ v) + -(1 / 2)
        * Real.log (κ i))
      (af := fun i τ => (1 / 2 : ℝ) • (v ᵥ* attnValue (p + τ • η).1 i))
      (c0 := fun i => (1 / 2 : ℝ) • (attnScore p.1 i *ᵥ v))
      (β0 := fun i => (1 / 2) * (attnScoreBias p i ⬝ᵥ v) + -(1 / 2)
        * Real.log (κ i))
      (a0 := fun i => (1 / 2 : ℝ) • (v ᵥ* attnValue p.1 i))
      (hEMD.add (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        hasDerivAt_attnValue p.1 η.1 i))
      (((hasDerivAt_vecMul_bpd v (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        hasDerivAt_attnValue p.1 η.1 i)).const_smul (-(1 / 2 : ℝ))).add
          (hasDerivAt_attnConst S p η))
      (fun i => (hasDerivAt_mulVec_bpd v (hasDerivAt_attnScore p.1 η.1 i)).const_smul
        (1 / 2 : ℝ))
      (fun i => ((hasDerivAt_dotProduct_bpd v (hasDerivAt_attnScoreBias p η i)).const_mul
        (1 / 2 : ℝ)).add_const _)
      (fun i => (hasDerivAt_vecMul_bpd v (hasDerivAt_attnValue p.1 η.1 i)).const_smul
        (1 / 2 : ℝ))
      (fun i => by simp only [zero_smul, add_zero]) (fun i => by simp only [zero_smul, add_zero])
      (fun i => by simp only [zero_smul, add_zero])
    have hF := hasDerivAt_pi.1 (hflat (Matrix.of fun t => if t = t₂ then u else u - v)) t₂
    refine hG.unique (hF.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ => ?_))
    dsimp only
    -- equation (16) with biases at `p + τ η`
    rw [evalB_pos_two_tokens_bpd b S t₁ t₂ h12 hs2 hs1 (p + τ • η) u v κ hκ, neg_smul]
    have hs : ∑ i, Real.tanh (u ⬝ᵥ ((1 / 2 : ℝ) • (attnScore (p + τ • η).1 i *ᵥ v))
          + ((1 / 2) * (attnScoreBias (p + τ • η) i ⬝ᵥ v) + -(1 / 2)
            * Real.log (κ i)))
          • ((1 / 2 : ℝ) • (v ᵥ* attnValue (p + τ • η).1 i))
        = ∑ i, ((1 / 2 : ℝ) * Real.tanh ((1 / 2) * (u ⬝ᵥ (attnScore (p + τ • η).1 i *ᵥ v)
            + attnScoreBias (p + τ • η) i ⬝ᵥ v
            - Real.log (κ i))))
          • (v ᵥ* attnValue (p + τ • η).1 i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have harg : u ⬝ᵥ ((1 / 2 : ℝ) • (attnScore (p + τ • η).1 i *ᵥ v))
          + ((1 / 2) * (attnScoreBias (p + τ • η) i ⬝ᵥ v) + -(1 / 2)
            * Real.log (κ i))
          = (1 / 2) * (u ⬝ᵥ (attnScore (p + τ • η).1 i *ᵥ v)
            + attnScoreBias (p + τ • η) i ⬝ᵥ v
            - Real.log (κ i)) := by
        rw [dotProduct_smul, smul_eq_mul]
        ring
      rw [harg, smul_smul, mul_comm]
    rw [hs]
    abel
  -- Step 2, Lemma B.3 for tanh, at every `v` with the three properties
  have hstep : ∀ v : dIn → ℝ, (∀ i, attnScore p.1 i *ᵥ v ≠ 0)
      → (∀ i j, i ≠ j → ∀ r : ℝ, attnScore p.1 i *ᵥ v ≠ r • (attnScore p.1 j *ᵥ v))
      → (∀ i, v ᵥ* attnValue p.1 i ≠ 0)
      → (η.1.E * S 0 * p.1.D + p.1.E * S 0 * η.1.D + ∑ i, dAttnValue p.1 η.1 i = 0
          ∧ -(1 / 2 : ℝ) • (v ᵥ* ∑ i, dAttnValue p.1 η.1 i) + dAttnConst S p η = 0)
        ∧ (∀ i, dAttnScore p.1 η.1 i *ᵥ v = 0) ∧ (∀ i, dAttnScoreBias p η i ⬝ᵥ v = 0)
        ∧ (∀ i, v ᵥ* dAttnValue p.1 η.1 i = 0) := by
    intro v h1 h2 h3
    have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
    obtain ⟨hψM, hψγ, hψc, hψβ, hψa⟩ := tanh_unitsRigid dIn dOut (H 0)
      (fun i => (1 / 2 : ℝ) • (attnScore p.1 i *ᵥ v))
      (fun i => (1 / 2) * (attnScoreBias p i ⬝ᵥ v) + -(1 / 2)
        * Real.log (κ i))
      (fun i => (1 / 2 : ℝ) • (v ᵥ* attnValue p.1 i))
      (η.1.E * S 0 * p.1.D + p.1.E * S 0 * η.1.D + ∑ i, dAttnValue p.1 η.1 i)
      (-(1 / 2 : ℝ) • (v ᵥ* ∑ i, dAttnValue p.1 η.1 i) + dAttnConst S p η)
      (fun i => (1 / 2 : ℝ) • (dAttnScore p.1 η.1 i *ᵥ v))
      (fun i => (1 / 2) * (dAttnScoreBias p η i ⬝ᵥ v))
      (fun i => (1 / 2 : ℝ) • (v ᵥ* dAttnValue p.1 η.1 i))
      (fun i => smul_ne_zero hhalf (h3 i)) (fun i => smul_ne_zero hhalf (h1 i))
      (fun i j hij r hr => h2 i j hij r (by
        rw [smul_comm r] at hr
        exact smul_right_injective _ hhalf hr))
      (fun x => hzero x v)
    refine ⟨⟨hψM, hψγ⟩, fun i => ?_, fun i => ?_, fun i => ?_⟩
    · have h := congrFun hψc i
      simpa [hhalf] using h
    · have h := congrFun hψβ i
      simpa [hhalf] using h
    · have h := congrFun hψa i
      simpa [hhalf] using h
  -- the `v` with the three properties form a neighbourhood of the given one
  obtain ⟨v₀, hv1, hv2, hv3⟩ := hv
  have hB : ∀ i, Continuous fun v : dIn → ℝ => attnScore p.1 i *ᵥ v :=
    fun i => continuous_const.matrix_mulVec continuous_id
  have hC : ∀ i, Continuous fun v : dIn → ℝ => v ᵥ* attnValue p.1 i :=
    fun i => continuous_id.matrix_vecMul continuous_const
  have hnhds : ∀ᶠ v in nhds v₀, (∀ i, attnScore p.1 i *ᵥ v ≠ 0)
      ∧ (∀ i j, i ≠ j → ∀ r : ℝ, attnScore p.1 i *ᵥ v ≠ r • (attnScore p.1 j *ᵥ v))
      ∧ (∀ i, v ᵥ* attnValue p.1 i ≠ 0) := by
    refine (Filter.eventually_all.2 fun i => (hB i).continuousAt.eventually_ne (hv1 i)).and
      ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_).and
        (Filter.eventually_all.2 fun i => (hC i).continuousAt.eventually_ne (hv3 i)))
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    · -- non-collinearity of a pair is linear independence, an open condition
      have hli : LinearIndependent ℝ ![attnScore p.1 i *ᵥ v₀, attnScore p.1 j *ᵥ v₀] := by
        rw [linearIndependent_fin2]
        exact ⟨hv1 j, fun r h => hv2 i j hij r h.symm⟩
      have hcont : Continuous fun v : dIn → ℝ => ![attnScore p.1 i *ᵥ v, attnScore p.1 j *ᵥ v] :=
        continuous_pi (Fin.forall_fin_two.2 ⟨hB i, hB j⟩)
      refine ((hcont.tendsto v₀).eventually hli.eventually).mono fun v hv _ r h => ?_
      rw [linearIndependent_fin2] at hv
      exact hv.2 r h.symm
  -- a matrix (a row) that kills every `v` of a neighbourhood is `0`
  have hdB : ∀ i, dAttnScore p.1 η.1 i = 0 := fun i =>
    eq_zero_of_mulVec_bpd hnhds _ fun v hv => (hstep v hv.1 hv.2.1 hv.2.2).2.1 i
  have hdβ : ∀ i, dAttnScoreBias p η i = 0 := fun i =>
    eq_zero_of_dotProduct_bpd hnhds _ fun v hv => (hstep v hv.1 hv.2.1 hv.2.2).2.2.1 i
  have hdC : ∀ i, dAttnValue p.1 η.1 i = 0 := fun i =>
    eq_zero_of_vecMul_bpd hnhds _ fun v hv => (hstep v hv.1 hv.2.1 hv.2.2).2.2.2 i
  obtain ⟨hM, hγ⟩ := (hstep v₀ hv1 hv2 hv3).1
  simp only [hdC, Finset.sum_const_zero, add_zero] at hM
  simp only [hdC, Finset.sum_const_zero, Matrix.vecMul_zero, smul_zero, zero_add] at hγ
  exact ⟨⟨hM, fun i => ⟨hdB i, hdC i⟩⟩, hdβ, hγ⟩

/-! ### Helpers: the count -/

omit [Fintype T] in
/-- Helper (copy of `cobTrAtLin_mlb` of `OneBlock/MlpBiases.lean`):
`(X, g) ↦ cobDirB p X + (0, translateAtDir θ g)`, as a linear map. -/
private noncomputable def cobTrAtLin_bpd {L : ℕ} {A : Arch T d L} (p : ParamsB A dIn dOut) :
    (Fin (L + 1) → Matrix d d ℝ) × (Fin (L + 1) → d → ℝ) →ₗ[ℝ] ParamsB A dIn dOut where
  toFun Xg := cobDirB p Xg.1 + (0, translateAtDir p.1 Xg.2)
  map_add' Xg Yg := by
    refine Prod.ext ?_ ?_
    · show cobDir p.1 (Xg.1 + Yg.1) + 0 = cobDir p.1 Xg.1 + 0 + (cobDir p.1 Yg.1 + 0)
      rw [add_zero, add_zero, add_zero]
      exact (cobDirLin p.1).map_add Xg.1 Yg.1
    · apply Biases.ext' <;> intros <;>
        simp only [cobDirB, translateAtDir, Prod.snd_add, Biases.add_E, Biases.add_read,
          Biases.add_write, Biases.add_D, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          Matrix.vecMul_add, Matrix.add_vecMul, neg_add, zero_add] <;> abel
  map_smul' c Xg := by
    refine Prod.ext ?_ ?_
    · show cobDir p.1 (c • Xg.1) + 0 = c • (cobDir p.1 Xg.1 + 0)
      rw [add_zero, add_zero]
      exact (cobDirLin p.1).map_smul c Xg.1
    · apply Biases.ext' <;> intros <;>
        simp only [cobDirB, translateAtDir, Prod.smul_snd, Prod.smul_fst, Biases.smul_E,
          Biases.smul_read, Biases.smul_write, Biases.smul_D, Biases.add_E, Biases.add_read,
          Biases.add_write, Biases.add_D, Prod.snd_add, Pi.smul_apply, Matrix.vecMul_smul,
          Matrix.smul_vecMul, smul_neg, smul_add, smul_zero, zero_add, RingHom.id_apply]

omit [Fintype T] in
/-- Helper (copy of `cobTrLin_mlb` of `OneBlock/MlpBiases.lean`):
`(X, g) ↦ cobDirB p (X, …, X) + (0, translateDir θ g)`, as a linear map. -/
private noncomputable def cobTrLin_bpd {L : ℕ} {A : Arch T d L} (p : ParamsB A dIn dOut) :
    Matrix d d ℝ × (Fin (L + 1) → d → ℝ) →ₗ[ℝ] ParamsB A dIn dOut where
  toFun Xg := cobDirB p (fun _ => Xg.1) + (0, translateDir p.1 Xg.2)
  map_add' Xg Yg := by
    refine Prod.ext ?_ ?_
    · show cobDir p.1 (fun _ => Xg.1 + Yg.1) + 0
        = cobDir p.1 (fun _ => Xg.1) + 0 + (cobDir p.1 (fun _ => Yg.1) + 0)
      rw [add_zero, add_zero, add_zero]
      exact (cobDirLin p.1).map_add (fun _ => Xg.1) (fun _ => Yg.1)
    · apply Biases.ext' <;> intros <;>
        simp only [cobDirB, translateDir, Prod.snd_add, Biases.add_E, Biases.add_read,
          Biases.add_write, Biases.add_D, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          Finset.sum_add_distrib, Matrix.vecMul_add, Matrix.add_vecMul, neg_add,
          zero_add] <;> abel
  map_smul' c Xg := by
    refine Prod.ext ?_ ?_
    · show cobDir p.1 (fun _ => c • Xg.1) + 0 = c • (cobDir p.1 (fun _ => Xg.1) + 0)
      rw [add_zero, add_zero]
      exact (cobDirLin p.1).map_smul c (fun _ => Xg.1)
    · apply Biases.ext' <;> intros <;>
        simp only [cobDirB, translateDir, Prod.smul_snd, Prod.smul_fst, Biases.smul_E,
          Biases.smul_read, Biases.smul_write, Biases.smul_D, Biases.add_E, Biases.add_read,
          Biases.add_write, Biases.add_D, Prod.snd_add, Pi.smul_apply, ← Finset.smul_sum,
          Matrix.vecMul_smul, Matrix.smul_vecMul, smul_neg, smul_add, smul_zero, zero_add,
          RingHom.id_apply]

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the `L + 1` translations form a space of dimension `(L + 1) d`. -/
private theorem finrank_trDomain_bpd (L : ℕ) :
    Module.finrank ℝ (Fin (L + 1) → d → ℝ) = (L + 1) * Fintype.card d := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_fintype_fun_eq_card, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (copy of `finrank_headFun_obd` of `OneBlock/AttentionDim.lean`): the families `Γ` of
`d_h × d_h` matrices, one for each head of the one block, form a space of dimension `H d_h²`. -/
private theorem finrank_headFun_bpd :
    Module.finrank ℝ (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)
      = Fintype.card (H 0) * Fintype.card (dh 0) ^ 2 := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self, mul_one,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, sq, Fin.sum_univ_one]

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the families `κ` of rows of length `d_h`, one for each head of the one block, form a
space of dimension `H d_h`. -/
private theorem finrank_headVec_bpd :
    Module.finrank ℝ (∀ ℓ, H ℓ → dh ℓ → ℝ) = Fintype.card (H 0) * Fintype.card (dh 0) := by
  rw [Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Module.finrank_self, mul_one, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, Fin.sum_univ_one]

/-- Helper: the conditions on the weights hold at almost every weight of the network with the
position bias, read as weights of `Arch.attention` (`ae_oneBlockGenericAttention`, moved along
the linear equivalence `Params.ofPos`). -/
private theorem ae_generic_bpd (ν : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H
    dh (fun _ _ _ => 1) b) dIn dOut)) [ν.IsAddHaarMeasure]
    (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0)) :
    ∀ᵐ θ ∂ν, OneBlockGenericAttention (Params.ofPos θ) := by
  -- the continuous linear equivalence `ofPos` maps `ν` to an additive Haar measure
  let e : Params (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b) dIn dOut
      ≃L[ℝ] Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut :=
    (Params.posEquiv (fun _ _ _ => 1) b).symm.toContinuousLinearEquiv
  -- the conditions hold almost everywhere for the image measure, so at `e θ` for a.e. `θ`
  exact ae_of_ae_map e.continuous.measurable.aemeasurable
    (ae_oneBlockGenericAttention (ν.map e) hd hdIn hdOut hdh hH)

/-- **Theorem 3 of the note with bias vectors, the skipless network, at one parameter:** under
the conditions `OneBlockGenericAttention` on the weights, for a mask in which every token sees
at least one token and a token that sees itself and another token, the skipless network of one
attention block with a position bias and bias vectors has
`fd = P − 2 d² − 2 d − 2 H d_h² − 2 H d_h`, with `P` counting the bias vectors. -/
theorem funDimB_attentionBias_oneBlock [DecidableEq T] (hsee : ∀ t, ∃ s, sees t s)
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁)
    (p : ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
      dIn dOut)
    (hp : OneBlockGenericAttention p.1.ofPos) :
    funDimB (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 0 p
        + (2 * Fintype.card d ^ 2 + 2 * Fintype.card d
          + (2 * (Fintype.card (H 0) * Fintype.card (dh 0) ^ 2)
            + 2 * (Fintype.card (H 0) * Fintype.card (dh 0))))
      = Module.finrank ℝ
          (ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
            dIn dOut) := by
  classical
  -- `p = eqv p'` for the parameters `p'` of `Arch.attention` with the same matrices
  obtain ⟨p', rfl⟩ : ∃ p', eqv_bpd b p' = p := ⟨_, (eqv_bpd b).apply_symm_apply p⟩
  have hp' : OneBlockGenericAttention p'.1 := by
    rw [eqv_fst_bpd, Params.ofPos_toPos] at hp
    exact hp
  -- `fd = P − dim K(θ, b)` (Appendix B)
  have hP := funDimB_add_finrank_flatB' (A := (Arch.attentionPos (T := T) (d := d) sees id H dh
      (fun _ _ _ => 1) b)) (S := 0) (eqv_bpd b p')
  -- the lower bound `dim K ≥ 2 d² + 2 d + 2 H d_h² + 2 H d_h`: the symmetries inside the heads
  -- (`Symmetry/AttentionPosHeadsBiases.lean`)
  have hlow := funDimB_add_le_skipless_attentionBias b hsee (eqv_bpd b p')
    (by rw [eqv_fst_bpd, Params.toPos_E]; exact hp'.rank_E)
    (fun ℓ => by
      obtain rfl : ℓ = 0 := Subsingleton.elim _ _
      rw [eqv_fst_bpd, Params.toPos_write]; exact hp'.rank_write)
    (fun ℓ i => by
      obtain rfl : ℓ = 0 := Subsingleton.elim _ _
      rw [eqv_fst_bpd, Params.toPos_read]; exact hp'.rank_Q i)
    (fun ℓ i => by
      obtain rfl : ℓ = 0 := Subsingleton.elim _ _
      rw [eqv_fst_bpd, Params.toPos_read]; exact hp'.rank_V i)
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at hlow
  -- the upper bound: every flat direction is `eqv (Φ ((X, g), q))` (Steps 1 and 2), for the
  -- linear map `Φ ((X, g), q) = cobDirB p' X + (0, translateAtDir θ g) + headDirB p' q`
  let Φ := (eqv_bpd b).toLinearMap ∘ₗ
    (cobTrAtLin_bpd p').coprod ((isLinearMap_headDirB p').mk' _)
  have hle : flatB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b) 0
      (eqv_bpd b p') ≤ LinearMap.range Φ := by
    intro η hη
    obtain ⟨η', rfl⟩ : ∃ η', eqv_bpd b η' = η := ⟨_, (eqv_bpd b).apply_symm_apply η⟩
    -- Step 2 with the stream matrix `0`: `η'` keeps every `B_i`, `C_i`, `β_i` and `γ`
    obtain ⟨⟨-, h⟩, hβ, hγ⟩ :=
      flatB_pos_keeps_bpd b 0 t₁ t₂ h12 hs2 hs1 p' hp'.exists_v η' hη
    -- Step 1
    obtain ⟨X, g, Γ, Γ', κ, ν, rfl⟩ := exists_dirs_of_keeps_attention_biases p' hp' η'
      (fun i => (h i).1) (fun i => (h i).2) hβ hγ
    exact ⟨((X, g), (Γ, Γ', κ, ν)), rfl⟩
  have hup := (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le Φ)
  simp only [Module.finrank_prod, finrank_cobDomain, finrank_trDomain_bpd, finrank_headFun_bpd,
    finrank_headVec_bpd] at hup
  omega

/-- **Theorem 3 of the note with bias vectors, the residual network, at one parameter:** under
the same conditions, the residual network has `fd = P − d² − 2 d − 2 H d_h² − 2 H d_h`, with `P`
counting the bias vectors. -/
theorem funDimB_attentionBias_oneBlock_residual [DecidableEq T] (hsee : ∀ t, ∃ s, sees t s)
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁)
    (p : ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
      dIn dOut)
    (hp : OneBlockGenericAttention p.1.ofPos) :
    funDimB (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 1 p
        + (Fintype.card d ^ 2 + 2 * Fintype.card d
          + (2 * (Fintype.card (H 0) * Fintype.card (dh 0) ^ 2)
            + 2 * (Fintype.card (H 0) * Fintype.card (dh 0))))
      = Module.finrank ℝ
          (ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
            dIn dOut) := by
  classical
  -- `p = eqv p'` for the parameters `p'` of `Arch.attention` with the same matrices
  obtain ⟨p', rfl⟩ : ∃ p', eqv_bpd b p' = p := ⟨_, (eqv_bpd b).apply_symm_apply p⟩
  have hp' : OneBlockGenericAttention p'.1 := by
    rw [eqv_fst_bpd, Params.ofPos_toPos] at hp
    exact hp
  -- `fd = P − dim K(θ, b)` (Appendix B)
  have hP := funDimB_add_finrank_flatB' (A := (Arch.attentionPos (T := T) (d := d) sees id H dh
      (fun _ _ _ => 1) b)) (S := 1) (eqv_bpd b p')
  -- the lower bound `dim K ≥ d² + 2 d + 2 H d_h² + 2 H d_h`: the symmetries inside the heads
  have hlow := funDimB_add_le_residual_attentionBias b hsee (eqv_bpd b p')
    (by rw [eqv_fst_bpd, Params.toPos_E]; exact hp'.rank_E)
    (fun ℓ i => by
      obtain rfl : ℓ = 0 := Subsingleton.elim _ _
      rw [eqv_fst_bpd, Params.toPos_read]; exact hp'.rank_Q i)
    (fun ℓ i => by
      obtain rfl : ℓ = 0 := Subsingleton.elim _ _
      rw [eqv_fst_bpd, Params.toPos_read]; exact hp'.rank_V i)
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at hlow
  -- the upper bound: every flat direction is `eqv (Ψ ((X, g), q))` (Steps 1 and 2), for the
  -- linear map `Ψ ((X, g), q) = cobDirB p' (X, X) + (0, translateDir θ g) + headDirB p' q`
  let Ψ := (eqv_bpd b).toLinearMap ∘ₗ
    (cobTrLin_bpd p').coprod ((isLinearMap_headDirB p').mk' _)
  have hle : flatB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b) 1
      (eqv_bpd b p') ≤ LinearMap.range Ψ := by
    intro η hη
    obtain ⟨η', rfl⟩ : ∃ η', eqv_bpd b η' = η := ⟨_, (eqv_bpd b).apply_symm_apply η⟩
    -- Step 2 with the stream matrix `1`: `η'` keeps `M = E D`, every `B_i`, `C_i`, `β_i`, `γ`
    obtain ⟨⟨hM, h⟩, hβ, hγ⟩ :=
      flatB_pos_keeps_bpd b 1 t₁ t₂ h12 hs2 hs1 p' hp'.exists_v η' hη
    rw [Pi.one_apply, Matrix.mul_one, Matrix.mul_one] at hM
    -- Step 1
    obtain ⟨X, g, Γ, Γ', κ, ν, rfl⟩ := exists_dirs_of_keeps_attention_biases_residual p' hp' η'
      hM (fun i => (h i).1) (fun i => (h i).2) hβ hγ
    exact ⟨((X, g), (Γ, Γ', κ, ν)), rfl⟩
  have hup := (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le Ψ)
  simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one,
    finrank_trDomain_bpd, finrank_headFun_bpd, finrank_headVec_bpd] at hup
  have hsq : Fintype.card d * Fintype.card d = Fintype.card d ^ 2 := (sq _).symm
  omega

/-- **Theorem 3 of the note with bias vectors, the skipless network:** for `d_in, d_out ≥ d ≥ 2`,
`H` heads of width `d_h ≤ d` with `H d_h ≥ d`, a mask in which every token sees at least one
token and a token that sees itself and another token, at generic weights and bias vectors the
skipless network has `fd = P − 2 d² − 2 d − 2 H d_h² − 2 H d_h`. -/
theorem ae_funDimB_attentionBias_oneBlock [DecidableEq T] (hsee : ∀ t, ∃ s, sees t s)
    (μ : Measure
      (ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
        dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ p ∂μ, funDimB (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 0 p
        + (2 * Fintype.card d ^ 2 + 2 * Fintype.card d
          + (2 * (Fintype.card (H 0) * Fintype.card (dh 0) ^ 2)
            + 2 * (Fintype.card (H 0) * Fintype.card (dh 0))))
      = Module.finrank ℝ
          (ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
            dIn dOut) := by
  -- the conditions on the weights hold at generic weights, hence at generic weights and biases
  classical
  exact (ae_paramsB_of_forall_ae (P := fun θ => OneBlockGenericAttention (Params.ofPos θ))
    (fun ν _ => ae_generic_bpd b ν hd hdIn hdOut hdh hH) μ).mono
    fun p hp => funDimB_attentionBias_oneBlock b hsee t₁ t₂ h12 hs2 hs1 p hp

/-- **Theorem 3 of the note with bias vectors, the residual network:** under the same
hypotheses, at generic weights and bias vectors the residual network has
`fd = P − d² − 2 d − 2 H d_h² − 2 H d_h`. -/
theorem ae_funDimB_attentionBias_oneBlock_residual [DecidableEq T]
    (hsee : ∀ t, ∃ s, sees t s)
    (μ : Measure
      (ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
        dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ p ∂μ, funDimB (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 1 p
        + (Fintype.card d ^ 2 + 2 * Fintype.card d
          + (2 * (Fintype.card (H 0) * Fintype.card (dh 0) ^ 2)
            + 2 * (Fintype.card (H 0) * Fintype.card (dh 0))))
      = Module.finrank ℝ
          (ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
            dIn dOut) := by
  -- the conditions on the weights hold at generic weights, hence at generic weights and biases
  classical
  exact (ae_paramsB_of_forall_ae (P := fun θ => OneBlockGenericAttention (Params.ofPos θ))
    (fun ν _ => ae_generic_bpd b ν hd hdIn hdOut hdh hH) μ).mono
    fun p hp => funDimB_attentionBias_oneBlock_residual b hsee t₁ t₂ h12 hs2 hs1 p hp

/-- **Theorem 3 of the note with bias vectors, "the skip raises the functional dimension by
exactly `d_model²`":** under the same hypotheses, at generic weights and bias vectors. -/
theorem ae_funDimB_attentionBias_oneBlock_residual_eq_add [DecidableEq T]
    (hsee : ∀ t, ∃ s, sees t s)
    (μ : Measure
      (ParamsB (Arch.attentionPos (T := T) (d := d) sees id H dh (fun _ _ _ => 1) b)
        dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (t₁ t₂ : T) (h12 : t₁ ≠ t₂) (hs2 : sees t₂ t₂) (hs1 : sees t₂ t₁) :
    ∀ᵐ p ∂μ, funDimB (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 1 p
      = funDimB (Arch.attentionPos sees id H dh (fun _ _ _ => 1) b) 0 p
        + Fintype.card d ^ 2 := by
  -- both values hold at almost every parameter, and they differ by `d²`
  filter_upwards [ae_funDimB_attentionBias_oneBlock b hsee μ hd hdIn hdOut hdh hH t₁ t₂ h12 hs2
    hs1, ae_funDimB_attentionBias_oneBlock_residual b hsee μ hd hdIn hdOut hdh hH t₁ t₂ h12 hs2
    hs1] with p h0 h1
  omega

end Skips
