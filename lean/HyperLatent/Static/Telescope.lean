import HyperLatent.Streams.Defs

/-!
# Static mixing reduces to the identity (equation (6) and Theorem 3)

Paper, Section 4.1. "The streams have changes of basis of their own. For invertible `n × n` matrices
`M_0, …, M_L` with `M_0 𝟏 = 𝟏` and `𝟏^⊤ M_L = 𝟏^⊤`, the hidden states `M_ℓ h_ℓ` are those of the
network (5) with the connections `a_ℓ ↦ a_ℓ M_{ℓ-1}⁻¹`, `A_ℓ ↦ M_ℓ A_ℓ M_{ℓ-1}⁻¹`,
`b_ℓ ↦ M_ℓ b_ℓ`."

**Theorem 3** (Static mixing reduces to the identity). "Let every `A_ℓ` be invertible, and let
`κ = 𝟏^⊤ A_L ⋯ A_1 𝟏 / n` not be zero. With or without pre-RMSNorm, the network (5) computes the
same function as a network (5) with `A_ℓ = I` for all `ℓ`, with other weights `a_ℓ` and `b_ℓ`, with
the embedding `κ E`, and with the same layers and readout."

The layers `Lyr ℓ` and the maps `χ ℓ` are arbitrary here: the proof uses nothing of them.

* `mixing A j k`: the product `A_{k-1} ⋯ A_j` (numbered from `0`) of the mixing matrices between the
  hidden states `j` and `k`; `mixing A 0 (Fin.last L)` is `A_L ⋯ A_1` of the paper.
* `streamHidden_changeOfBasis`, `staticEval_changeOfBasis`: Equation (6).
* `exists_identity_mixing`: Theorem 3; the new read and write weights do not depend on the layers,
  on `χ`, `E`, `D` or on the input.
* `exists_identity_mixing_of_sums`: for matrices whose rows add up to `1`, such as the doubly
  stochastic matrices of mHC, `κ = 1` and the embedding does not change.
-/

namespace HyperLatent

open Matrix

variable {T d dIn dOut : Type} {n L : ℕ} [Fintype d] [Fintype dIn]

/-- **The product of the mixing matrices between two hidden states:** `mixing A j k` is
`A_{k-1} ⋯ A_j` (layers numbered from `0`) for `j ≤ k`, and `1` for `k ≤ j`. -/
def mixing (A : Fin L → Matrix (Fin n) (Fin n) ℝ) (j : Fin (L + 1)) :
    Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ :=
  Fin.induction 1 fun ℓ P => if j ≤ ℓ.castSucc then A ℓ * P else 1

/-- The product `A_L ⋯ A_1`, one factor at a time: `mixing A 0 (ℓ + 1) = A_ℓ mixing A 0 ℓ`. -/
private theorem mixing_zero_succ_tel (A : Fin L → Matrix (Fin n) (Fin n) ℝ) (ℓ : Fin L) :
    mixing A 0 ℓ.succ = A ℓ * mixing A 0 ℓ.castSucc := by
  simp only [mixing, Fin.induction_succ, Fin.zero_le, ite_true]

omit [Fintype d] in
/-- **The hidden states under a linear map between the streams.** If the matrices `M_ℓ` carry the
connections `(a, A, b)` to `(a', A', b')`, that is `a'_ℓ M_{ℓ-1} = a_ℓ`,
`A'_ℓ M_{ℓ-1} = M_ℓ A_ℓ`, `M_ℓ b_ℓ = ω_ℓ b'_ℓ`, and `M_0 𝟏 = κ 𝟏`, then the network with
`(a', A', b')`, the writes multiplied by `ω_ℓ` and the start `κ u` has the hidden states
`M_ℓ h_ℓ`. The `M_ℓ` need not be invertible. -/
theorem streamHidden_intertwine_tel (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ) {a a' : Fin L → Fin n → ℝ}
    {A A' : Fin L → Matrix (Fin n) (Fin n) ℝ} {b b' : Fin L → Fin n → ℝ}
    {M : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} {ω : Fin L → ℝ}
    (h0 : M 0 *ᵥ 1 = κ • 1) (ha : ∀ ℓ, a' ℓ ᵥ* M ℓ.castSucc = a ℓ)
    (hA : ∀ ℓ, A' ℓ * M ℓ.castSucc = M ℓ.succ * A ℓ) (hb : ∀ ℓ, M ℓ.succ *ᵥ b ℓ = ω ℓ • b' ℓ)
    (u : Matrix T d ℝ) (ℓ : Fin (L + 1)) (i : Fin n) :
    streamHidden (fun ℓ v => ω ℓ • Lyr ℓ v) χ
        (fun ℓ _ => Connections.static (a' ℓ) (A' ℓ) (b' ℓ)) (κ • u) ℓ i
      = ∑ j, M ℓ i j • streamHidden Lyr χ
          (fun ℓ _ => Connections.static (a ℓ) (A ℓ) (b ℓ)) u ℓ j := by
  induction ℓ using Fin.induction generalizing i with
  | zero =>
    -- all streams start with `u`, and `M_0 𝟏 = κ 𝟏`
    have h := congrFun h0 i
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply,
      smul_eq_mul] at h
    simp only [streamHidden_zero, ← Finset.sum_smul, h]
  | succ ℓ ih =>
    rw [streamHidden_succ, streamHidden_succ]
    set h := streamHidden Lyr χ (fun ℓ _ => Connections.static (a ℓ) (A ℓ) (b ℓ)) u ℓ.castSucc
    set h' := streamHidden (fun ℓ v => ω ℓ • Lyr ℓ v) χ
      (fun ℓ _ => Connections.static (a' ℓ) (A' ℓ) (b' ℓ)) (κ • u) ℓ.castSucc
    -- the hidden states, at a token and a coordinate, are the vectors `M h`
    have hvec : ∀ t k, (fun i => h' i t k) = M ℓ.castSucc *ᵥ fun j => h j t k := by
      intro t k
      funext i
      rw [ih i]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    -- the layer reads the same: `a' (M h) = a h`
    have hread : (Connections.static (T := T) (a' ℓ) (A' ℓ) (b' ℓ)).read h'
        = (Connections.static (a ℓ) (A ℓ) (b ℓ)).read h := by
      ext t k
      change a' ℓ ⬝ᵥ (fun i => h' i t k) = a ℓ ⬝ᵥ fun j => h j t k
      rw [hvec, Matrix.dotProduct_mulVec, ha]
    rw [hread]
    set o := Lyr ℓ (χ ℓ.castSucc ((Connections.static (a ℓ) (A ℓ) (b ℓ)).read h))
    -- the step: `A' (M h) + b' (ω o) = M (A h + b o)`
    ext t k
    have hstep : A' ℓ *ᵥ (fun i => h' i t k) + (ω ℓ * o t k) • b' ℓ
        = M ℓ.succ *ᵥ (A ℓ *ᵥ (fun j => h j t k) + o t k • b ℓ) := by
      rw [hvec, Matrix.mulVec_mulVec, hA, Matrix.mulVec_add, Matrix.mulVec_smul, hb,
        Matrix.mulVec_mulVec, smul_smul, mul_comm]
    have hi := congrFun hstep i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hi
    simp only [Connections.step, Connections.static, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [mul_comm (b' ℓ i), hi]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm (o t k)]

/-- **The function under a linear map between the streams:** if the matrices `M_ℓ` carry the
connections `(a, A, b)` to `(a', A', b')` as in `streamHidden_intertwine_tel` and
`𝟏^⊤ M_L = 𝟏^⊤`, the network with `(a', A', b')`, the writes multiplied by `ω_ℓ` and the
embedding `κ E` computes the same as the network with `(a, A, b)` and `E`. -/
theorem staticEval_intertwine_tel (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ) {a a' : Fin L → Fin n → ℝ}
    {A A' : Fin L → Matrix (Fin n) (Fin n) ℝ} {b b' : Fin L → Fin n → ℝ}
    {M : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} {ω : Fin L → ℝ}
    (h0 : M 0 *ᵥ 1 = κ • 1) (ha : ∀ ℓ, a' ℓ ᵥ* M ℓ.castSucc = a ℓ)
    (hA : ∀ ℓ, A' ℓ * M ℓ.castSucc = M ℓ.succ * A ℓ) (hb : ∀ ℓ, M ℓ.succ *ᵥ b ℓ = ω ℓ • b' ℓ)
    (hL : 1 ᵥ* M (Fin.last L) = 1) (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ)
    (x : Matrix T dIn ℝ) :
    staticEval (fun ℓ v => ω ℓ • Lyr ℓ v) χ a' A' b' (κ • E) D x
      = staticEval Lyr χ a A b E D x := by
  unfold staticEval streamEval
  -- the readout reads `𝟏^⊤ M_L h_L = 𝟏^⊤ h_L`
  have hcol : ∀ j, ∑ i, M (Fin.last L) i j = 1 := fun j => by
    simpa only [Matrix.vecMul, dotProduct, Pi.one_apply, one_mul] using congrFun hL j
  rw [Matrix.mul_smul]
  simp only [streamHidden_intertwine_tel Lyr χ h0 ha hA hb]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hcol, one_smul]

/-- **An invertible matrix with a given row and a given column relation:** if `N` is invertible
with `t N = s`, and `t e = s c ≠ 0`, then `M = N + (e - N c) s / (s c)` is invertible, with
`t M = s` and `M c = e`. For `N = I`, `s = t = 𝟏^⊤`, `c = ϖ`, `e = κ 𝟏` it is the matrix
`M_L = I + (1/n)(𝟏 - ϖ/κ) 𝟏^⊤` of the paper. -/
theorem exists_isUnit_mulVec_eq_tel {N : Matrix (Fin n) (Fin n) ℝ} (hN : IsUnit N.det)
    {s t c e : Fin n → ℝ} (hts : t ᵥ* N = s) (hsc : s ⬝ᵥ c ≠ 0) (hte : t ⬝ᵥ e = s ⬝ᵥ c) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, IsUnit M.det ∧ t ᵥ* M = s ∧ M *ᵥ c = e := by
  -- `t (e - N c) = 0`
  have h0 : t ⬝ᵥ (e - N *ᵥ c) = 0 := by
    rw [dotProduct_sub, hte, Matrix.dotProduct_mulVec, hts, sub_self]
  -- `M = (I + v t) N` with `v = (e - N c) / (s c)` and `det (I + v t) = 1 + t v = 1`
  set v := (s ⬝ᵥ c)⁻¹ • (e - N *ᵥ c) with hv
  have htv : t ⬝ᵥ v = 0 := by rw [hv, dotProduct_smul, h0, smul_zero]
  have hdet : (1 + Matrix.vecMulVec v t).det = 1 := by
    rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow, htv,
      add_zero]
  refine ⟨(1 + Matrix.vecMulVec v t) * N, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul, hdet, one_mul]
    exact hN
  · rw [← Matrix.vecMul_vecMul, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_vecMulVec,
      htv, zero_smul, add_zero, hts]
  · rw [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec,
      Matrix.dotProduct_mulVec, hts, hv]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    field_simp
    ring

omit [Fintype d] in
/-- **Equation (6), the hidden states:** under the changes of basis `M_ℓ` between the streams, with
`M_0 𝟏 = 𝟏`, the hidden states become `M_ℓ h_ℓ`. -/
theorem streamHidden_changeOfBasis (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ) (a : Fin L → Fin n → ℝ)
    (A : Fin L → Matrix (Fin n) (Fin n) ℝ) (b : Fin L → Fin n → ℝ)
    (M : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ ℓ, IsUnit (M ℓ).det)
    (h0 : M 0 *ᵥ 1 = 1) (u : Matrix T d ℝ) (ℓ : Fin (L + 1)) (i : Fin n) :
    streamHidden Lyr χ (fun ℓ _ => Connections.static (a ℓ ᵥ* (M ℓ.castSucc)⁻¹)
        (M ℓ.succ * A ℓ * (M ℓ.castSucc)⁻¹) (M ℓ.succ *ᵥ b ℓ)) u ℓ i
      = ∑ j, M ℓ i j • streamHidden Lyr χ
          (fun ℓ _ => Connections.static (a ℓ) (A ℓ) (b ℓ)) u ℓ j := by
  have h := streamHidden_intertwine_tel Lyr χ (a := a) (A := A) (b := b)
    (a' := fun ℓ => a ℓ ᵥ* (M ℓ.castSucc)⁻¹)
    (A' := fun ℓ => M ℓ.succ * A ℓ * (M ℓ.castSucc)⁻¹) (b' := fun ℓ => M ℓ.succ *ᵥ b ℓ)
    (M := M) (κ := 1) (ω := fun _ => 1) (by rw [h0, one_smul])
    (fun ℓ => by rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (hM _), Matrix.vecMul_one])
    (fun ℓ => by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hM _), Matrix.mul_one])
    (fun ℓ => (one_smul ℝ _).symm) u ℓ i
  simpa only [one_smul] using h

/-- **Equation (6):** the changes of basis between the streams, with `M_0 𝟏 = 𝟏` and
`𝟏^⊤ M_L = 𝟏^⊤`, preserve the function of the network. -/
theorem staticEval_changeOfBasis (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ) (a : Fin L → Fin n → ℝ)
    (A : Fin L → Matrix (Fin n) (Fin n) ℝ) (b : Fin L → Fin n → ℝ)
    (M : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ ℓ, IsUnit (M ℓ).det)
    (h0 : M 0 *ᵥ 1 = 1) (hL : 1 ᵥ* M (Fin.last L) = 1) (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ)
    (x : Matrix T dIn ℝ) :
    staticEval Lyr χ (fun ℓ => a ℓ ᵥ* (M ℓ.castSucc)⁻¹)
        (fun ℓ => M ℓ.succ * A ℓ * (M ℓ.castSucc)⁻¹) (fun ℓ => M ℓ.succ *ᵥ b ℓ) E D x
      = staticEval Lyr χ a A b E D x := by
  have h := staticEval_intertwine_tel Lyr χ (a := a) (A := A) (b := b)
    (a' := fun ℓ => a ℓ ᵥ* (M ℓ.castSucc)⁻¹)
    (A' := fun ℓ => M ℓ.succ * A ℓ * (M ℓ.castSucc)⁻¹) (b' := fun ℓ => M ℓ.succ *ᵥ b ℓ)
    (M := M) (κ := 1) (ω := fun _ => 1) (by rw [h0, one_smul])
    (fun ℓ => by rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (hM _), Matrix.vecMul_one])
    (fun ℓ => by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hM _), Matrix.mul_one])
    (fun ℓ => (one_smul ℝ _).symm) hL E D x
  simpa only [one_smul] using h

/-- **Theorem 3 (Static mixing reduces to the identity).** If every `A_ℓ` is invertible and
`κ = 𝟏^⊤ A_L ⋯ A_1 𝟏 / n` is not zero, there are read weights `a'` and write weights `b'` such that,
for all layers, for every `χ`, `E`, `D` and every input, the network with the connections `a`, `A`,
`b` computes the same as the network with the connections `a'`, `I`, `b'` and the embedding
`κ E`. -/
theorem exists_identity_mixing (a : Fin L → Fin n → ℝ) (A : Fin L → Matrix (Fin n) (Fin n) ℝ)
    (b : Fin L → Fin n → ℝ) (hA : ∀ ℓ, IsUnit (A ℓ).det)
    (hκ : (1 ⬝ᵥ mixing A 0 (Fin.last L) *ᵥ 1) / (n : ℝ) ≠ 0) :
    ∃ a' b' : Fin L → Fin n → ℝ, ∀ (T d dIn dOut : Type) [Fintype d] [Fintype dIn]
      (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ) (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
      (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ),
      staticEval Lyr χ a A b E D x
        = staticEval Lyr χ a' (fun _ => 1) b'
            (((1 ⬝ᵥ mixing A 0 (Fin.last L) *ᵥ 1) / (n : ℝ)) • E) D x := by
  set ϖ := mixing A 0 (Fin.last L) *ᵥ (1 : Fin n → ℝ) with hϖ
  set κ := (1 ⬝ᵥ ϖ) / (n : ℝ) with hκdef
  have hsum : (1 : Fin n → ℝ) ⬝ᵥ ϖ ≠ 0 := fun h => hκ (by rw [hκdef, h, zero_div])
  have hn : (n : ℝ) ≠ 0 := fun h => hκ (by rw [hκdef, h, div_zero])
  -- `M_L` is invertible with `𝟏^⊤ M_L = 𝟏^⊤` and `M_L ϖ = κ 𝟏`, as `𝟏^⊤ κ 𝟏 = n κ = 𝟏^⊤ ϖ`
  obtain ⟨ML, hdet, hrow, hcol⟩ := exists_isUnit_mulVec_eq_tel (N := 1) (s := 1) (t := 1)
    (c := ϖ) (e := κ • 1) (by rw [Matrix.det_one]; exact isUnit_one) (Matrix.vecMul_one _) hsum
    (by
      rw [dotProduct_smul, one_dotProduct_one, Fintype.card_fin, smul_eq_mul, hκdef,
        div_mul_cancel₀ _ hn])
  -- `M_{ℓ-1} = M_ℓ A_ℓ`, from the last layer to the first
  let M : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ :=
    Fin.reverseInduction ML fun ℓ P => P * A ℓ
  have hlast : M (Fin.last L) = ML := Fin.reverseInduction_last
  have hcast : ∀ ℓ : Fin L, M ℓ.castSucc = M ℓ.succ * A ℓ := fun ℓ =>
    Fin.reverseInduction_castSucc ℓ
  have hunit : ∀ ℓ, IsUnit (M ℓ).det := by
    intro ℓ
    induction ℓ using Fin.reverseInduction with
    | last => rw [hlast]; exact hdet
    | cast ℓ ih => rw [hcast, Matrix.det_mul]; exact ih.mul (hA ℓ)
  -- the products telescope: `M_ℓ A_ℓ ⋯ A_1 = M_0`
  have htel : ∀ ℓ, M ℓ * mixing A 0 ℓ = M 0 := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => exact Matrix.mul_one _
    | succ ℓ ih => rw [mixing_zero_succ_tel, ← Matrix.mul_assoc, ← hcast, ih]
  have h0 : M 0 *ᵥ 1 = κ • 1 := by
    rw [← htel (Fin.last L), hlast, ← Matrix.mulVec_mulVec, ← hϖ, hcol]
  refine ⟨fun ℓ => a ℓ ᵥ* (M ℓ.castSucc)⁻¹, fun ℓ => M ℓ.succ *ᵥ b ℓ, ?_⟩
  intro T d dIn dOut _ _ Lyr χ E D x
  have h := staticEval_intertwine_tel Lyr χ (a := a) (A := A) (b := b)
    (a' := fun ℓ => a ℓ ᵥ* (M ℓ.castSucc)⁻¹) (A' := fun _ => 1)
    (b' := fun ℓ => M ℓ.succ *ᵥ b ℓ) (M := M) (κ := κ) (ω := fun _ => 1) h0
    (fun ℓ => by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (hunit _), Matrix.vecMul_one])
    (fun ℓ => by rw [Matrix.one_mul, hcast])
    (fun ℓ => (one_smul ℝ _).symm) (by rw [hlast, hrow]) E D x
  simp only [one_smul] at h
  exact h.symm

/-- **Theorem 3 for matrices whose rows and columns add up to `1`,** as the doubly stochastic
matrices of mHC: the embedding does not change (`n ≥ 1`). -/
theorem exists_identity_mixing_of_sums (hn : 0 < n) (a : Fin L → Fin n → ℝ)
    (A : Fin L → Matrix (Fin n) (Fin n) ℝ) (b : Fin L → Fin n → ℝ) (hA : ∀ ℓ, IsUnit (A ℓ).det)
    (hrow : ∀ ℓ, A ℓ *ᵥ 1 = 1) :
    ∃ a' b' : Fin L → Fin n → ℝ, ∀ (T d dIn dOut : Type) [Fintype d] [Fintype dIn]
      (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ) (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
      (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ),
      staticEval Lyr χ a A b E D x = staticEval Lyr χ a' (fun _ => 1) b' E D x := by
  -- `A_L ⋯ A_1 𝟏 = 𝟏`, so `κ = n / n = 1`
  have hmix : ∀ ℓ, mixing A 0 ℓ *ᵥ (1 : Fin n → ℝ) = 1 := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => exact Matrix.one_mulVec _
    | succ ℓ ih => rw [mixing_zero_succ_tel, ← Matrix.mulVec_mulVec, ih, hrow]
  have hκ : (1 ⬝ᵥ mixing A 0 (Fin.last L) *ᵥ 1) / (n : ℝ) = 1 := by
    rw [hmix, one_dotProduct_one, Fintype.card_fin, div_self (Nat.cast_ne_zero.2 hn.ne')]
  obtain ⟨a', b', h⟩ := exists_identity_mixing a A b hA (by rw [hκ]; exact one_ne_zero)
  refine ⟨a', b', ?_⟩
  intro T d dIn dOut _ _ Lyr χ E D x
  rw [h T d dIn dOut Lyr χ E D x, hκ, one_smul]

end HyperLatent
