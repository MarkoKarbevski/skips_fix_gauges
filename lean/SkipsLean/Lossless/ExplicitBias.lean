import SkipsLean.Lossless.ExplicitRotary
import SkipsLean.Lossless.ExplicitReachZero
import SkipsLean.PositionDepth.Bias
import SkipsLean.ResidualZero.Bias
import SkipsLean.ResidualZero.Rotary

/-!
# The explicit reductions with a bias on the scores, and with rotary embeddings for `ε = 0`

Paper (extended abstract): Appendix B, "Exact reduction inside the layers", parts (iii) and (iv),
and "RMSNorm with `ε = 0`": "The reductions then reach the bound of part (i) for `ε = 0` as well",
for the other networks of its scope: attention with a fixed bias on the scores (ALiBi), in the
three cases of the normalization, and attention with rotary embeddings for `ε = 0`. The cases with
rotary embeddings without normalization and for `ε > 0` are in `Lossless/ExplicitRotary.lean`.

The changes of basis inside a head keep the matrix `W_Q W_Kᵀ` of the head, so a fixed bias does not
matter: the fixed entries and their values are those of `Lossless/Explicit.lean`, whose networks
have the same weights (`posEntryGated`, `posEntryMlp`). A network with a bias `b` is
`Arch.attentionPosGated` or `Arch.attentionPosMlp` with the position kernel `1`. For `ε = 0` one
more entry is fixed per change of basis (`Lossless/ExplicitVariants.lean`).
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### The private argument of the earlier files

The next sections repeat the private helpers of `Lossless/ExplicitVariants.lean` (the scale of a
change of basis for `ε = 0`) and of `Lossless/ExplicitRotary.lean` (the reductions for any choice of
maps inside the blocks, `BlockRule`). New are the two reductions for `ε = 0` in that generality, and
one rule for the heads that has the maps for the queries and the keys as a parameter
(`QueryRule`): the rows of `W_Q` become the identity without a kernel, and one row becomes
`(1, 0, …, 1, 0)` with rotary embeddings. -/

/-! ### Scaled orthogonal changes of basis for `ε = 0` -/

section Scale

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype d]

/-- A nonzero multiple `a Q` of an orthogonal matrix is `|a| K` with the orthogonal matrix
`K = sign(a) Q`; here `sign(a) = |a|⁻¹ a`. -/
private theorem exists_smul_orthogonal_exb [DecidableEq d] (Q : GL d ℝ)
    (hQ : (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) {a : ℝ} (ha : a ≠ 0) :
    ∃ G K : GL d ℝ, (G : Matrix d d ℝ) = a • (Q : Matrix d d ℝ) ∧
      (K : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧
      (G : Matrix d d ℝ) = |a| • (K : Matrix d d ℝ) ∧
      (↑K⁻¹ : Matrix d d ℝ) = (|a|⁻¹ * a) • (↑Q⁻¹ : Matrix d d ℝ) := by
  have ha' : |a| ≠ 0 := abs_ne_zero.2 ha
  have hs : (|a|⁻¹ * a) * (|a|⁻¹ * a) = 1 := by
    rw [mul_mul_mul_comm, ← abs_mul_abs_self a, mul_mul_mul_comm, inv_mul_cancel₀ ha', one_mul]
  refine ⟨⟨a • (Q : Matrix d d ℝ), a⁻¹ • (↑Q⁻¹ : Matrix d d ℝ), ?_, ?_⟩,
    ⟨(|a|⁻¹ * a) • (Q : Matrix d d ℝ), (|a|⁻¹ * a) • (↑Q⁻¹ : Matrix d d ℝ), ?_, ?_⟩,
    rfl, ?_, ?_, rfl⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha, Units.mul_inv, one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha, Units.inv_mul, one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, Units.mul_inv, one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, Units.inv_mul, one_smul]
  · show (|a|⁻¹ * a) • (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ
    rw [Matrix.mem_orthogonalGroup_iff d ℝ, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hs, (Matrix.mem_orthogonalGroup_iff d ℝ).1 hQ, one_smul]
  · show a • (Q : Matrix d d ℝ) = |a| • ((|a|⁻¹ * a) • (Q : Matrix d d ℝ))
    rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ ha', one_mul]

/-- **Changes of basis `c K` with `c > 0` and `K` orthogonal keep the function and its domain for
`ε = 0`:** the hidden states of `θ'` are those of `θ` times `c K`, so a row of one vanishes if and
only if the row of the other does. -/
private theorem inputsDefined_eval_exb [DecidableEq d] [Fintype dIn] {A : Arch T d L}
    (hA : A.χ = rmsNorm 0) (S : Fin L → Matrix d d ℝ) (θ θ' : Params A dIn dOut)
    (G K : Fin (L + 1) → GL d ℝ) (c : Fin (L + 1) → ℝ) (hc : ∀ ℓ, 0 < c ℓ)
    (hK : ∀ ℓ, (K ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ)
    (hG : ∀ ℓ, (G ℓ : Matrix d d ℝ) = c ℓ • (K ℓ : Matrix d d ℝ)) (hS : cobSkip S G = S)
    (h : ∀ x, (∀ j, hidden A S θ' x j = hidden A S (θ.cob G K) x j) ∧
      eval A S θ' x = eval A S (θ.cob G K) x) :
    inputsDefined A S θ' = inputsDefined A S θ ∧
      ∀ x ∈ inputsDefined A S θ, eval A S θ' x = eval A S θ x := by
  have hχ : ∀ ℓ (h : Matrix T d ℝ),
      A.χ (h * (G ℓ : Matrix d d ℝ)) = A.χ h * (K ℓ : Matrix d d ℝ) := by
    intro ℓ h
    rw [hA, hG ℓ]
    exact rmsNorm_zero_mul_smul_orthogonal (hc ℓ) (hK ℓ) h
  have h1 := fun x => hidden_cob S θ G K x hχ
  have h2 := fun x => eval_cob S θ G K x hχ
  rw [hS] at h1 h2
  -- `h'_j = h_j G_j`, and `G_j` is invertible
  have h3 : ∀ x j, hidden A S θ' x j = hidden A S θ x j * (G j : Matrix d d ℝ) :=
    fun x j => ((h x).1 j).trans (h1 x j)
  refine ⟨Set.ext fun x => ⟨fun hx j t h0 => hx j t ?_, fun hx j t h0 => hx j t ?_⟩,
    fun x _ => (h x).2.trans (h2 x)⟩
  · funext b
    rw [h3, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [h0, Pi.zero_apply, zero_mul]
  · have h4 : hidden A S θ x j = hidden A S θ' x j * (↑(G j)⁻¹ : Matrix d d ℝ) := by
      rw [h3, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    funext b
    rw [h4, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [h0, Pi.zero_apply, zero_mul]

/-- Without skips the stream matrices stay zero. -/
private theorem cobSkip_zero_exb [DecidableEq d] (G : Fin (L + 1) → GL d ℝ) :
    cobSkip (0 : Fin L → Matrix d d ℝ) G = 0 := by
  funext ℓ
  simp only [cobSkip, Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul]

/-- One change of basis at all hidden states keeps identity skips. -/
private theorem cobSkip_one_exb [DecidableEq d] (G : GL d ℝ) :
    cobSkip (1 : Fin L → Matrix d d ℝ) (fun _ => G) = 1 := by
  funext ℓ
  simp only [cobSkip, Pi.one_apply, Matrix.mul_one, Units.inv_mul]

/-- **The scales along a network without skips:** the sign of the scale `a_{ℓ-1}` enters the number
`ρ_ℓ` in front of a row of the write of block `ℓ`, and `a_ℓ` is then chosen so that the entry
`ρ_ℓ a_ℓ m_ℓ` is `1`. -/
private theorem exists_scales_exb (m : Fin (L + 1) → ℝ) (hm : ∀ ℓ, m ℓ ≠ 0) (ρ : Fin L → ℝ → ℝ)
    (hρ : ∀ ℓ s, s ≠ 0 → ρ ℓ s ≠ 0) : ∃ a : Fin (L + 1) → ℝ, (∀ ℓ, a ℓ ≠ 0) ∧ a 0 * m 0 = 1 ∧
      ∀ ℓ : Fin L, ρ ℓ (|a ℓ.castSucc|⁻¹ * a ℓ.castSucc) * (a ℓ.succ * m ℓ.succ) = 1 := by
  obtain ⟨a, h0, hs⟩ : ∃ a : Fin (L + 1) → ℝ, a 0 = (m 0)⁻¹ ∧
      ∀ ℓ : Fin L, a ℓ.succ = (ρ ℓ (|a ℓ.castSucc|⁻¹ * a ℓ.castSucc) * m ℓ.succ)⁻¹ :=
    ⟨Fin.induction (motive := fun _ => ℝ) (m 0)⁻¹ fun ℓ b => (ρ ℓ (|b|⁻¹ * b) * m ℓ.succ)⁻¹,
      Fin.induction_zero _ _, fun ℓ => Fin.induction_succ _ _ ℓ⟩
  have ha : ∀ ℓ, a ℓ ≠ 0 := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => rw [h0]; exact inv_ne_zero (hm 0)
    | succ ℓ ih =>
      rw [hs]
      exact inv_ne_zero (mul_ne_zero (hρ _ _ (mul_ne_zero (inv_ne_zero (abs_ne_zero.2 ih)) ih))
        (hm _))
  refine ⟨a, ha, by rw [h0, inv_mul_cancel₀ (hm 0)], fun ℓ => ?_⟩
  rw [mul_left_comm]
  nth_rw 1 [hs]
  exact inv_mul_cancel₀ (mul_ne_zero
    (hρ _ _ (mul_ne_zero (inv_ne_zero (abs_ne_zero.2 (ha _))) (ha _))) (hm _))

/-- The first diagonal entry of the triangular matrix `M Q` is not zero: otherwise the first row of
`M` would vanish, and with it the first row of `orthoRows M`. -/
private theorem first_entry_ne_zero_exb [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (M : Matrix d d ℝ) (hM : (orthoRows M).det ≠ 0) (Q : GL d ℝ)
    (htri : ∀ i j, i < j → (M * (Q : Matrix d d ℝ)) i j = 0) :
    (M * (Q : Matrix d d ℝ)) i₀ i₀ ≠ 0 := by
  intro h0
  have h1 : ∀ j, (M * (Q : Matrix d d ℝ)) i₀ j = 0 := fun j =>
    (hi₀ j).eq_or_lt.elim (fun h => h ▸ h0) (htri i₀ j)
  have h2 : ∀ b, M i₀ b = 0 := by
    intro b
    have h3 : M = M * (Q : Matrix d d ℝ) * (↑Q⁻¹ : Matrix d d ℝ) := by
      rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [h3, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [h1, zero_mul]
  refine hM (Matrix.det_eq_zero_of_row_eq_zero i₀ fun b => ?_)
  simp only [orthoRows, Matrix.of_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i ≤ i₀
  · rw [le_antisymm hi (hi₀ i), h2, mul_zero, ite_self]
  · simp only [hi, ite_false]

/-- With identity skips, the entry of `E` that becomes `1` is not zero before the scale, for almost
all weights: a polynomial in `E` and `D`. -/
private theorem ae_embedding_entry_exb [LinearOrder d] [Fintype dIn] [Fintype dOut]
    {A : Arch T d L} (rowE : d ↪ dIn) (colD : d ↪ dOut) (i₀ : d) (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, (θ.E * (orthoRows (θ.D.submatrix id colD)ᵀ)ᵀ) (rowE i₀) i₀ ≠ 0 := by
  classical
  have hE : EntriesAnalytic fun θ : Params A dIn dOut => θ.E := fun i j =>
    analyticOnNhd_params_entry (.inl (i, j))
  have hD : EntriesAnalytic fun θ : Params A dIn dOut => (θ.D.submatrix id colD)ᵀ := fun i j =>
    analyticOnNhd_params_entry (.inr (.inr (.inr (j, colD i))))
  -- a point at which the entry is `1`
  let θ₀ : Params A dIn dOut := ⟨Matrix.of fun x j => if x = rowE j then 1 else 0, 0, 0,
    Matrix.of fun i y => if y = colD i then 1 else 0⟩
  have h0 : (θ₀.D.submatrix id colD)ᵀ = 1 := by
    ext i j
    show (if colD i = colD j then (1 : ℝ) else 0) = _
    simp only [colD.injective.eq_iff, Matrix.one_apply]
  have h1 : (θ₀.E * (orthoRows (θ₀.D.submatrix id colD)ᵀ)ᵀ) (rowE i₀) i₀ ≠ 0 := by
    rw [h0, orthoRows_one, Matrix.transpose_one, Matrix.mul_one]
    show (if rowE i₀ = rowE i₀ then (1 : ℝ) else 0) ≠ 0
    simp only [ite_true, ne_eq, one_ne_zero, not_false_eq_true]
  have h2 := measure_zeroSet_of_analytic μ (hE.mul hD.orthoRows.transpose (rowE i₀) i₀) ⟨θ₀, h1⟩
  rw [ae_iff]
  simpa only [ne_eq, not_not] using h2

/-- The same entry in terms of the orthogonal matrix `Q` with `Q⁻¹ = diag(δ) N`. -/
private theorem mul_orthogonal_apply_ne_zero_exb [DecidableEq d] {E : Matrix dIn d ℝ}
    {N : Matrix d d ℝ} {δ : d → ℝ} (hδ : ∀ i, δ i ≠ 0) (Q : GL d ℝ)
    (hQ : (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ)
    (hinv : (↑Q⁻¹ : Matrix d d ℝ) = Matrix.diagonal δ * N) (x : dIn) (i : d)
    (h : (E * Nᵀ) x i ≠ 0) : (E * (Q : Matrix d d ℝ)) x i ≠ 0 := by
  have h1 : (Q : Matrix d d ℝ) = Nᵀ * Matrix.diagonal δ := by
    rw [← Matrix.transpose_transpose (Q : Matrix d d ℝ), ← coe_inv_of_mem_orthogonalGroup Q hQ,
      hinv, Matrix.transpose_mul, Matrix.diagonal_transpose]
  rw [h1, ← Matrix.mul_assoc, Matrix.mul_diagonal]
  exact mul_ne_zero h (hδ i)

end Scale

/-! ### The maps inside a block as a parameter

What the changes of basis need to know about the maps inside a block, whatever the block is:
how they change the write, when they exist, and which entries of the read they fix. -/

section Rule

/-- **A choice of maps inside a block with the fixed map `f`.** For the read `X` it changes the
write `W` to `write X W`, a polynomial in both, that commutes with changes of basis on the right;
numbers `δ` in front of the rows of `X` give the numbers `factor δ` in front of the rows of the
write. If no polynomial `cond q` vanishes at `X`, there is a read with the values `value` at the
entries in `fixed` that has, with the new write, the same block map. -/
private structure BlockRule_exb (d : Type) [Fintype d] [DecidableEq d] {T r w : Type} [Fintype w]
    (f : Matrix T r ℝ → Matrix T w ℝ) where
  /-- the new write -/
  write : Matrix d r ℝ → Matrix w d ℝ → Matrix w d ℝ
  /-- the numbers in front of its rows -/
  factor : (d → ℝ) → w → ℝ
  /-- the index set of the conditions on the read -/
  Cond : Type
  /-- it is finite -/
  finite_cond : Finite Cond
  /-- the conditions on the read -/
  cond : Cond → Matrix d r ℝ → ℝ
  /-- the entries of the read that the maps fix -/
  fixed : d → r → Prop
  /-- their values -/
  value : d → r → ℝ
  write_mul : ∀ X W (G : Matrix d d ℝ), write X (W * G) = write X W * G
  write_diagonal : ∀ (δ : d → ℝ) X W p b,
    write (Matrix.diagonal δ * X) W p b = factor δ p * write X W p b
  factor_one : ∀ p, factor (fun _ => 1) p = 1
  factor_ne_zero : ∀ δ, (∀ j, δ j ≠ 0) → ∀ p, factor δ p ≠ 0
  cond_diagonal : ∀ q (δ : d → ℝ), (∀ j, δ j ≠ 0) → ∀ X,
    cond q X ≠ 0 → cond q (Matrix.diagonal δ * X) ≠ 0
  analytic_write : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {X : P → Matrix d r ℝ}
    {W : P → Matrix w d ℝ}, EntriesAnalytic X → EntriesAnalytic W →
      EntriesAnalytic fun θ => write (X θ) (W θ)
  analytic_cond : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {X : P → Matrix d r ℝ},
    EntriesAnalytic X → ∀ q, AnalyticOnNhd ℝ (fun θ => cond q (X θ)) Set.univ
  point : ∃ X, (∀ q, cond q X ≠ 0) ∧ ∀ W, write X W = W
  exists_read : ∀ X, (∀ q, cond q X ≠ 0) → ∃ X',
    (∀ (h : Matrix T d ℝ) W, f (h * X') * write X W = f (h * X) * W) ∧
      ∀ j k, fixed j k → X' j k = value j k

variable {T d dIn dOut : Type} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut] {A : Arch T d L} (B : ∀ ℓ, BlockRule_exb d (A.f ℓ))

/-- The conditions of invertibility for matrices `N ℓ` that stand, up to numbers in front of the
rows, for the inverses of the changes of basis at the hidden states. -/
private def Generic_exb (N : Fin (L + 1) → Matrix d d ℝ) (θ : Params A dIn dOut) : Prop :=
  (∀ ℓ, (N ℓ).det ≠ 0) ∧ ∀ ℓ q, (B ℓ).cond q (N ℓ.castSucc * θ.read ℓ) ≠ 0

omit [Fintype T] [Fintype dOut] in
/-- **Changes of basis at the hidden states, then the maps inside the blocks:** with
`K_ℓ⁻¹ = diag(δ_ℓ) N_ℓ`, the write of block `ℓ` becomes that of the maps inside the block for the
read `N_{ℓ-1} W_read`, times `G_ℓ`, with numbers in front of the rows. -/
private theorem exists_cob_inside_exb (N : Fin (L + 1) → Matrix d d ℝ) (θ : Params A dIn dOut)
    (hN : Generic_exb B N θ) (G K : Fin (L + 1) → GL d ℝ) (δ : Fin (L + 1) → d → ℝ)
    (hδ : ∀ ℓ i, δ ℓ i ≠ 0)
    (hK : ∀ ℓ, (↑(K ℓ)⁻¹ : Matrix d d ℝ) = Matrix.diagonal (δ ℓ) * N ℓ) :
    ∃ θ' : Params A dIn dOut, θ'.E = θ.E * (G 0 : Matrix d d ℝ) ∧
      θ'.D = (↑(K (Fin.last L))⁻¹ : Matrix d d ℝ) * θ.D ∧
      (∀ ℓ p b, θ'.write ℓ p b = (B ℓ).factor (δ ℓ.castSucc) p
        * ((B ℓ).write (N ℓ.castSucc * θ.read ℓ) (θ.write ℓ)
          * (G ℓ.succ : Matrix d d ℝ)) p b) ∧
      (∀ ℓ j k, (B ℓ).fixed j k → θ'.read ℓ j k = (B ℓ).value j k) ∧
      ∀ S x, (∀ j, hidden A S θ' x j = hidden A S (θ.cob G K) x j) ∧
        eval A S θ' x = eval A S (θ.cob G K) x := by
  -- the read after the changes of basis is `diag(δ) (N W_read)`
  have hr : ∀ ℓ, (θ.cob G K).read ℓ
      = Matrix.diagonal (δ ℓ.castSucc) * (N ℓ.castSucc * θ.read ℓ) := by
    intro ℓ
    show (↑(K ℓ.castSucc)⁻¹ : Matrix d d ℝ) * θ.read ℓ = _
    rw [hK, Matrix.mul_assoc]
  choose X hX hfix using fun ℓ => (B ℓ).exists_read ((θ.cob G K).read ℓ) fun q => by
    rw [hr]
    exact (B ℓ).cond_diagonal q _ (hδ _) _ (hN.2 ℓ q)
  let θ' : Params A dIn dOut := ⟨(θ.cob G K).E, X,
    fun ℓ => (B ℓ).write ((θ.cob G K).read ℓ) ((θ.cob G K).write ℓ), (θ.cob G K).D⟩
  refine ⟨θ', rfl, rfl, fun ℓ p b => ?_, hfix, fun S x =>
    (hidden_eval_eq_of_blocks (θ.cob G K) θ' rfl rfl (fun ℓ h => hX ℓ h _) S x)⟩
  show (B ℓ).write ((θ.cob G K).read ℓ) (θ.write ℓ * (G ℓ.succ : Matrix d d ℝ)) p b = _
  rw [hr, (B ℓ).write_diagonal, (B ℓ).write_mul]

omit [Fintype T] in
/-- **The conditions hold at almost all weights** if the matrices `N ℓ` have analytic entries and
are the identity at weights whose reads satisfy the conditions. -/
private theorem ae_generic_exb (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure]
    (N : Params A dIn dOut → Fin (L + 1) → Matrix d d ℝ)
    (hN : ∀ ℓ, EntriesAnalytic fun θ => N θ ℓ) (θ₀ : Params A dIn dOut) (h1 : ∀ ℓ, N θ₀ ℓ = 1)
    (h2 : ∀ ℓ q, (B ℓ).cond q (θ₀.read ℓ) ≠ 0) : ∀ᵐ θ ∂μ, Generic_exb B (N θ) θ := by
  have hae : ∀ g : Params A dIn dOut → ℝ, AnalyticOnNhd ℝ g Set.univ → g θ₀ ≠ 0 →
      ∀ᵐ θ ∂μ, g θ ≠ 0 := by
    intro g hg h0
    rw [ae_iff]
    simpa only [ne_eq, not_not] using measure_zeroSet_of_analytic μ hg ⟨_, h0⟩
  refine (ae_all_iff.2 fun ℓ => ?_).and (ae_all_iff.2 fun ℓ => ?_)
  · refine hae _ (hN ℓ).det ?_
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · have := (B ℓ).finite_cond
    refine ae_all_iff.2 fun q => hae _ ((B ℓ).analytic_cond ((hN ℓ.castSucc).mul fun i j =>
      analyticOnNhd_params_entry (.inr (.inl ⟨ℓ, i, j⟩))) q) ?_
    rw [h1, Matrix.one_mul]
    exact h2 ℓ q

variable (rowE : d ↪ dIn) (colD : d ↪ dOut) (rowWrite : ∀ ℓ, d ↪ A.w ℓ)

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Weights at which all the square matrices are the identity. -/
private theorem exists_point_exb : ∃ θ₀ : Params A dIn dOut,
    θ₀.E.submatrix rowE id = 1 ∧ θ₀.D.submatrix id colD = 1 ∧
      (∀ ℓ, (θ₀.write ℓ).submatrix (rowWrite ℓ) id = 1) ∧
      ∀ ℓ, (∀ q, (B ℓ).cond q (θ₀.read ℓ) ≠ 0) ∧ ∀ W, (B ℓ).write (θ₀.read ℓ) W = W := by
  classical
  choose X hX using fun ℓ => (B ℓ).point
  refine ⟨⟨Matrix.of fun x j => if x = rowE j then 1 else 0, X,
    fun ℓ => Matrix.of fun p j => if p = rowWrite ℓ j then 1 else 0,
    Matrix.of fun i y => if colD i = y then 1 else 0⟩, ?_, ?_, fun ℓ => ?_, hX⟩
  · ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id, rowE.injective.eq_iff,
      Matrix.one_apply]
  · ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id, colD.injective.eq_iff,
      Matrix.one_apply]
  · ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id, (rowWrite ℓ).injective.eq_iff,
      Matrix.one_apply]

/-- **The square matrices along a network without skips:** `N_0 = Ψ(E)` at the rows `rowE`, and
`N_ℓ = Ψ(W)` at the rows `rowWrite` of the write `W` of block `ℓ` after the maps inside the block,
for the read `N_{ℓ-1} W_read`. -/
private noncomputable def chain_exb (Ψ : Matrix d d ℝ → Matrix d d ℝ) (θ : Params A dIn dOut) :
    Fin (L + 1) → Matrix d d ℝ :=
  Fin.induction (motive := fun _ => Matrix d d ℝ) (Ψ (θ.E.submatrix rowE id)) fun ℓ M =>
    Ψ (((B ℓ).write (M * θ.read ℓ) (θ.write ℓ)).submatrix (rowWrite ℓ) id)

/-- The matrix `M_ℓ` with `N_ℓ = Ψ(M_ℓ)`. -/
private noncomputable def chainArg_exb (Ψ : Matrix d d ℝ → Matrix d d ℝ) (θ : Params A dIn dOut) :
    Fin (L + 1) → Matrix d d ℝ :=
  Fin.cases (θ.E.submatrix rowE id) fun ℓ => ((B ℓ).write
    (chain_exb B rowE rowWrite Ψ θ ℓ.castSucc * θ.read ℓ) (θ.write ℓ)).submatrix (rowWrite ℓ) id

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- `N_ℓ = Ψ(M_ℓ)` at every hidden state. -/
private theorem chain_eq_exb (Ψ : Matrix d d ℝ → Matrix d d ℝ) (θ : Params A dIn dOut)
    (ℓ : Fin (L + 1)) :
    chain_exb B rowE rowWrite Ψ θ ℓ = Ψ (chainArg_exb B rowE rowWrite Ψ θ ℓ) := by
  induction ℓ using Fin.cases with
  | zero => rfl
  | succ ℓ =>
    simp only [chain_exb, Fin.induction_succ, chainArg_exb, Fin.cases_succ]

omit [Fintype T] in
include colD in
/-- The conditions along a network without skips hold at almost all weights. -/
private theorem ae_generic_chain_exb (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure]
    (Ψ : Matrix d d ℝ → Matrix d d ℝ) (hΨ1 : Ψ 1 = 1)
    (hΨ : ∀ F : Params A dIn dOut → Matrix d d ℝ, EntriesAnalytic F →
      EntriesAnalytic fun θ => Ψ (F θ)) :
    ∀ᵐ θ ∂μ, Generic_exb B (chain_exb B rowE rowWrite Ψ θ) θ := by
  obtain ⟨θ₀, hE, -, hW, hX⟩ := exists_point_exb B rowE colD rowWrite
  refine ae_generic_exb B μ (chain_exb B rowE rowWrite Ψ) (fun ℓ => ?_) θ₀ (fun ℓ => ?_)
    fun ℓ => (hX ℓ).1
  · -- the entries are analytic, by induction along the network
    induction ℓ using Fin.induction with
    | zero => exact hΨ _ fun i j => analyticOnNhd_params_entry (.inl (rowE i, j))
    | succ ℓ ih =>
      simp only [chain_eq_exb B rowE rowWrite Ψ _ ℓ.succ]
      have hR : EntriesAnalytic fun θ : Params A dIn dOut => θ.read ℓ := fun i j =>
        analyticOnNhd_params_entry (.inr (.inl ⟨ℓ, i, j⟩))
      have hY := (B ℓ).analytic_write (ih.mul hR) (W := fun θ => θ.write ℓ) fun p b =>
        analyticOnNhd_params_entry (.inr (.inr (.inl ⟨ℓ, p, b⟩)))
      exact hΨ _ fun i j => hY (rowWrite ℓ i) j
  · -- at the chosen weights all matrices are the identity
    induction ℓ using Fin.induction with
    | zero =>
      rw [chain_eq_exb]
      exact (congrArg Ψ hE).trans hΨ1
    | succ ℓ ih =>
      rw [chain_eq_exb]
      refine (congrArg Ψ ?_).trans hΨ1
      show ((B ℓ).write (chain_exb B rowE rowWrite Ψ θ₀ ℓ.castSucc * θ₀.read ℓ)
        (θ₀.write ℓ)).submatrix (rowWrite ℓ) id = 1
      rw [ih, Matrix.one_mul, (hX ℓ).2, hW]

/-! ### The four reductions for any kind of block -/

omit [Fintype T] in
include colD in
/-- **Without skips and without normalization.** -/
private theorem ae_exists_skipless_exb (hA : A.χ = id)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : Params A dIn dOut,
      (∀ ℓ j k, (B ℓ).fixed j k → θ'.read ℓ j k = (B ℓ).value j k) ∧
      (∀ i j, θ'.E (rowE i) j = (1 : Matrix d d ℝ) i j) ∧
      (∀ ℓ i j, θ'.write ℓ (rowWrite ℓ i) j = (1 : Matrix d d ℝ) i j) ∧
      eval A 0 θ' = eval A 0 θ := by
  filter_upwards [ae_generic_chain_exb B rowE colD rowWrite μ (fun M => M) rfl fun F hF => hF]
    with θ hθ
  -- `G_ℓ = N_ℓ⁻¹`
  choose U hU using fun ℓ => (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hθ.1 ℓ))
  obtain ⟨θ', hE, -, hw, hin, hev⟩ := exists_cob_inside_exb B _ θ hθ (fun ℓ => (U ℓ)⁻¹)
    (fun ℓ => (U ℓ)⁻¹) (fun _ _ => 1) (fun _ _ => one_ne_zero) fun ℓ => by
      rw [inv_inv, hU, Matrix.diagonal_one, Matrix.one_mul]
  have key : ∀ ℓ, chainArg_exb B rowE rowWrite (fun M => M) θ ℓ
      * ((U ℓ)⁻¹ : GL d ℝ).1 = 1 := by
    intro ℓ
    rw [← chain_eq_exb B rowE rowWrite (fun M => M) θ ℓ, ← hU, Units.mul_inv]
  refine ⟨θ', hin, fun i j => ?_, fun ℓ i j => ?_,
    funext fun x => (hev 0 x).2.trans (eval_cob_skipless θ _ x hA)⟩
  · rw [hE]
    exact congrFun (congrFun (key 0) i) j
  · rw [hw, (B ℓ).factor_one, one_mul]
    exact congrFun (congrFun (key ℓ.succ) i) j

omit [Fintype T] in
/-- **Without skips, under pre-RMSNorm.** -/
private theorem ae_exists_skipless_rmsNorm_exb {d : Type} [Fintype d] [LinearOrder d]
    {A : Arch T d L} (B : ∀ ℓ, BlockRule_exb d (A.f ℓ)) (rowE : d ↪ dIn)
    (colD : d ↪ dOut) (rowWrite : ∀ ℓ, d ↪ A.w ℓ) {ε : ℝ} (hA : A.χ = rmsNorm ε)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : Params A dIn dOut,
      (∀ ℓ j k, (B ℓ).fixed j k → θ'.read ℓ j k = (B ℓ).value j k) ∧
      (∀ i j, i < j → θ'.E (rowE i) j = 0) ∧
      (∀ ℓ i j, i < j → θ'.write ℓ (rowWrite ℓ i) j = 0) ∧ eval A 0 θ' = eval A 0 θ := by
  filter_upwards [ae_generic_chain_exb B rowE colD rowWrite μ orthoRows orthoRows_one
    fun F hF => hF.orthoRows] with θ hθ
  -- an orthogonal matrix at every hidden state
  choose Q δ hδ hQ hinv htri using fun ℓ => exists_orthogonal_of_orthoRows
    (chainArg_exb B rowE rowWrite orthoRows θ ℓ) (by
      rw [← chain_eq_exb B rowE rowWrite orthoRows θ ℓ]
      exact hθ.1 ℓ)
  obtain ⟨θ', hE, -, hw, hin, hev⟩ := exists_cob_inside_exb B _ θ hθ Q Q δ hδ
    fun ℓ => by rw [chain_eq_exb]; exact hinv ℓ
  refine ⟨θ', hin, fun i j hij => ?_, fun ℓ i j hij => ?_,
    funext fun x => (hev 0 x).2.trans (eval_cob_rmsNorm θ x ε hA Q hQ)⟩
  · rw [hE]
    exact htri 0 i j hij
  · rw [hw]
    exact mul_eq_zero_of_right _ (htri ℓ.succ i j hij)

omit [Fintype T] in
/-- With one change of basis that depends on the readout alone, the conditions hold at almost all
weights. -/
private theorem ae_generic_readout_exb (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure]
    (Ψ : Matrix d d ℝ → Matrix d d ℝ) (hΨ1 : Ψ 1 = 1)
    (hΨ : ∀ F : Params A dIn dOut → Matrix d d ℝ, EntriesAnalytic F →
      EntriesAnalytic fun θ => Ψ (F θ)) :
    ∀ᵐ θ ∂μ, Generic_exb B (fun _ => Ψ (θ.D.submatrix id colD)) θ := by
  classical
  choose X hX using fun ℓ => (B ℓ).point
  refine ae_generic_exb B μ (fun θ _ => Ψ (θ.D.submatrix id colD))
    (fun _ => hΨ _ fun i j => analyticOnNhd_params_entry (.inr (.inr (.inr (i, colD j)))))
    ⟨0, X, fun _ => 0, Matrix.of fun i y => if colD i = y then 1 else 0⟩ (fun _ => ?_)
    fun ℓ => (hX ℓ).1
  refine (congrArg Ψ ?_).trans hΨ1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, id, colD.injective.eq_iff, Matrix.one_apply]

/-- **With identity skips and without normalization.** -/
private theorem ae_exists_residual_exb (hA : A.χ = id) (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : Params A dIn dOut,
      (∀ ℓ j k, (B ℓ).fixed j k → θ'.read ℓ j k = (B ℓ).value j k) ∧
      (∀ i j, θ'.D i (colD j) = (1 : Matrix d d ℝ) i j) ∧ eval A 1 θ' = eval A 1 θ := by
  filter_upwards [ae_generic_readout_exb B colD μ Matrix.adjugate Matrix.adjugate_one
    fun F hF => hF.adjugate, ae_isUnit_det_submatrix μ] with θ hθ hθD
  -- `G` is the square matrix `M` of the columns `colD`, and `M⁻¹ = adj(M) / det M`
  have hdet := hθD.2.1 colD
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hdet
  have hinv : (↑U⁻¹ : Matrix d d ℝ) = Matrix.diagonal (fun _ => (θ.D.submatrix id colD).det⁻¹)
      * (θ.D.submatrix id colD).adjugate := by
    rw [Matrix.coe_units_inv, hU, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_eq_diagonal_mul]
  obtain ⟨θ', -, hD, -, hin, hev⟩ := exists_cob_inside_exb B _ θ hθ (fun _ => U) (fun _ => U)
    (fun _ _ => (θ.D.submatrix id colD).det⁻¹)
    (fun _ _ => inv_ne_zero (isUnit_iff_ne_zero.1 hdet)) fun _ => hinv
  refine ⟨θ', hin, fun i j => ?_,
    funext fun x => (hev 1 x).2.trans (eval_cob_residual θ x hA U)⟩
  have h1 : (↑U⁻¹ : Matrix d d ℝ) * θ.D.submatrix id colD = 1 := by rw [← hU, Units.inv_mul]
  rw [hD]
  exact congrFun (congrFun h1 i) j

omit [Fintype T] in
/-- **With identity skips, under pre-RMSNorm.** -/
private theorem ae_exists_residual_rmsNorm_exb {d : Type} [Fintype d] [LinearOrder d]
    {A : Arch T d L} (B : ∀ ℓ, BlockRule_exb d (A.f ℓ)) (colD : d ↪ dOut) {ε : ℝ}
    (hA : A.χ = rmsNorm ε) (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : Params A dIn dOut,
      (∀ ℓ j k, (B ℓ).fixed j k → θ'.read ℓ j k = (B ℓ).value j k) ∧
      (∀ i j, j < i → θ'.D i (colD j) = 0) ∧ eval A 1 θ' = eval A 1 θ := by
  filter_upwards [ae_generic_readout_exb B colD μ (fun M => orthoRows Mᵀ)
    (by rw [Matrix.transpose_one]; exact orthoRows_one)
    fun F hF => hF.transpose.orthoRows] with θ hθ
  -- one orthogonal matrix, from the columns `colD` of the readout
  obtain ⟨Q, δ, hδ, hQ, hinv, htri⟩ :=
    exists_orthogonal_of_orthoRows (θ.D.submatrix id colD)ᵀ (hθ.1 0)
  obtain ⟨θ', -, hD, -, hin, hev⟩ := exists_cob_inside_exb B _ θ hθ (fun _ => Q) (fun _ => Q)
    (fun _ => δ) (fun _ => hδ) fun _ => hinv
  refine ⟨θ', hin, fun i j hij => ?_, funext fun x =>
    (hev 1 x).2.trans (eval_cob_residual_rmsNorm θ x ε hA Q hQ)⟩
  -- `(Q⁻¹ D)_{ij} = (Dᵀ Q)_{ji} = 0` for `j < i`
  have h2 := htri j i hij
  rw [← Matrix.transpose_apply (_ * _), Matrix.transpose_mul, Matrix.transpose_transpose] at h2
  rw [hD, coe_inv_of_mem_orthogonalGroup Q hQ]
  exact h2

/-! ### The two reductions for `ε = 0` -/

omit [Fintype T] in
/-- **Without skips, under pre-RMSNorm with `ε = 0`:** the first diagonal entries become `1` too. -/
private theorem ae_exists_skipless_zero_exb {d : Type} [Fintype d] [LinearOrder d]
    {A : Arch T d L} (B : ∀ ℓ, BlockRule_exb d (A.f ℓ)) {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (hA : A.χ = rmsNorm 0) (rowE : d ↪ dIn) (colD : d ↪ dOut)
    (rowWrite : ∀ ℓ, d ↪ A.w ℓ) (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : Params A dIn dOut,
      (∀ ℓ j k, (B ℓ).fixed j k → θ'.read ℓ j k = (B ℓ).value j k) ∧
      (∀ i j, i < j → θ'.E (rowE i) j = 0) ∧ θ'.E (rowE i₀) i₀ = 1 ∧
      (∀ ℓ i j, i < j → θ'.write ℓ (rowWrite ℓ i) j = 0) ∧
      (∀ ℓ, θ'.write ℓ (rowWrite ℓ i₀) i₀ = 1) ∧ inputsDefined A 0 θ' = inputsDefined A 0 θ ∧
      ∀ x ∈ inputsDefined A 0 θ, eval A 0 θ' x = eval A 0 θ x := by
  filter_upwards [ae_generic_chain_exb B rowE colD rowWrite μ orthoRows orthoRows_one
    fun F hF => hF.orthoRows] with θ hθ
  -- an orthogonal matrix at every hidden state, as for the other values of `ε`
  obtain ⟨M, hM⟩ : ∃ M, M = chainArg_exb B rowE rowWrite orthoRows θ := ⟨_, rfl⟩
  have hN : ∀ ℓ, chain_exb B rowE rowWrite orthoRows θ ℓ = orthoRows (M ℓ) := fun ℓ => by
    rw [hM]
    exact chain_eq_exb B rowE rowWrite orthoRows θ ℓ
  have hdet : ∀ ℓ, (orthoRows (M ℓ)).det ≠ 0 := fun ℓ => by rw [← hN]; exact hθ.1 ℓ
  choose Q δ hδ hQ hinv htri using fun ℓ => exists_orthogonal_of_orthoRows (M ℓ) (hdet ℓ)
  -- the scales and signs `a ℓ`, that make the first diagonal entries `1`
  obtain ⟨a, ha, ha0, has⟩ := exists_scales_exb (fun ℓ => (M ℓ * (Q ℓ : Matrix d d ℝ)) i₀ i₀)
    (fun ℓ => first_entry_ne_zero_exb hi₀ (M ℓ) (hdet ℓ) (Q ℓ) (htri ℓ))
    (fun ℓ s => (B ℓ).factor (fun j => s * δ ℓ.castSucc j) (rowWrite ℓ i₀))
    fun ℓ s hs => (B ℓ).factor_ne_zero _ (fun j => mul_ne_zero hs (hδ _ j)) _
  choose G K hG hK hGK hinvK using fun ℓ => exists_smul_orthogonal_exb (Q ℓ) (hQ ℓ) (ha ℓ)
  obtain ⟨θ', hE, -, hw, hin, hev⟩ := exists_cob_inside_exb B _ θ hθ G K
    (fun ℓ i => |a ℓ|⁻¹ * a ℓ * δ ℓ i)
    (fun ℓ i => mul_ne_zero (mul_ne_zero (inv_ne_zero (abs_ne_zero.2 (ha ℓ))) (ha ℓ)) (hδ ℓ i))
    fun ℓ => by
      rw [hinvK, hinv, hN, ← Matrix.smul_mul, ← Matrix.diagonal_smul]
      rfl
  -- an entry of `M_ℓ G_ℓ` is `a_ℓ` times that of the triangular matrix `M_ℓ Q_ℓ`
  have hMG : ∀ ℓ i j, (M ℓ * (G ℓ : Matrix d d ℝ)) i j
      = a ℓ * (M ℓ * (Q ℓ : Matrix d d ℝ)) i j := by
    intro ℓ i j
    rw [hG, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  have hE' : ∀ i j, θ'.E (rowE i) j = a 0 * (M 0 * (Q 0 : Matrix d d ℝ)) i j := fun i j => by
    rw [hE, ← hMG, hM]
    rfl
  have hw' : ∀ ℓ i j, θ'.write ℓ (rowWrite ℓ i) j
      = (B ℓ).factor (fun j => |a ℓ.castSucc|⁻¹ * a ℓ.castSucc * δ ℓ.castSucc j) (rowWrite ℓ i)
        * (a ℓ.succ * (M ℓ.succ * (Q ℓ.succ : Matrix d d ℝ)) i j) := fun ℓ i j => by
    rw [hw, ← hMG, hM]
    rfl
  refine ⟨θ', hin, fun i j hij => ?_, (hE' i₀ i₀).trans ha0, fun ℓ i j hij => ?_,
    fun ℓ => (hw' ℓ i₀ i₀).trans (has ℓ), inputsDefined_eval_exb hA 0 θ θ' G K (fun ℓ => |a ℓ|)
      (fun ℓ => abs_pos.2 (ha ℓ)) hK hGK (cobSkip_zero_exb G) (hev 0)⟩
  · rw [hE', htri 0 i j hij, mul_zero]
  · rw [hw', htri ℓ.succ i j hij, mul_zero, mul_zero]

omit [Fintype T] in
/-- **With identity skips, under pre-RMSNorm with `ε = 0`:** one entry of the embedding becomes `1`
too. -/
private theorem ae_exists_residual_zero_exb {d : Type} [Fintype d] [LinearOrder d]
    {A : Arch T d L} (B : ∀ ℓ, BlockRule_exb d (A.f ℓ)) (i₀ : d)
    (hA : A.χ = rmsNorm 0) (rowE : d ↪ dIn) (colD : d ↪ dOut)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : Params A dIn dOut,
      (∀ ℓ j k, (B ℓ).fixed j k → θ'.read ℓ j k = (B ℓ).value j k) ∧
      (∀ i j, j < i → θ'.D i (colD j) = 0) ∧ θ'.E (rowE i₀) i₀ = 1 ∧
      inputsDefined A 1 θ' = inputsDefined A 1 θ ∧
      ∀ x ∈ inputsDefined A 1 θ, eval A 1 θ' x = eval A 1 θ x := by
  filter_upwards [ae_generic_readout_exb B colD μ (fun M => orthoRows Mᵀ)
    (by rw [Matrix.transpose_one]; exact orthoRows_one)
    fun F hF => hF.transpose.orthoRows, ae_embedding_entry_exb rowE colD i₀ μ] with θ hθ hθE
  -- one orthogonal matrix, from the columns `colD` of the readout, and one scale with a sign
  obtain ⟨Q, δ, hδ, hQ, hinv, htri⟩ :=
    exists_orthogonal_of_orthoRows (θ.D.submatrix id colD)ᵀ (hθ.1 0)
  have hEQ := mul_orthogonal_apply_ne_zero_exb hδ Q hQ hinv (rowE i₀) i₀ hθE
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((θ.E * (Q : Matrix d d ℝ)) (rowE i₀) i₀)⁻¹ := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := by rw [ha]; exact inv_ne_zero hEQ
  obtain ⟨G, K, hG, hK, hGK, hinvK⟩ := exists_smul_orthogonal_exb Q hQ ha0
  obtain ⟨θ', hE, hD, -, hin, hev⟩ := exists_cob_inside_exb B _ θ hθ (fun _ => G) (fun _ => K)
    (fun _ i => |a|⁻¹ * a * δ i)
    (fun _ i => mul_ne_zero (mul_ne_zero (inv_ne_zero (abs_ne_zero.2 ha0)) ha0) (hδ i))
    fun _ => by
      rw [hinvK, hinv, ← Matrix.smul_mul, ← Matrix.diagonal_smul]
      rfl
  refine ⟨θ', hin, fun i j hij => ?_, ?_, inputsDefined_eval_exb hA 1 θ θ' (fun _ => G)
    (fun _ => K) (fun _ => |a|) (fun _ => abs_pos.2 ha0) (fun _ => hK) (fun _ => hGK)
    (cobSkip_one_exb G) (hev 1)⟩
  · -- `(Q⁻¹ D)_{ij} = (Dᵀ Q)_{ji} = 0` for `j < i`
    have h1 : ((↑Q⁻¹ : Matrix d d ℝ) * θ.D) i (colD j) = 0 := by
      have h2 := htri j i hij
      rw [← Matrix.transpose_apply (_ * _), Matrix.transpose_mul, Matrix.transpose_transpose] at h2
      rw [coe_inv_of_mem_orthogonalGroup Q hQ]
      exact h2
    rw [hD, hinvK, Matrix.smul_mul, Matrix.smul_apply, h1, smul_zero]
  · rw [hE, hG, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ha, inv_mul_cancel₀ hEQ]

end Rule

/-! ### The maps inside a block, kind by kind -/

section Kinds

variable {T d : Type} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]

/-- MLP units: no map. -/
private def mlpRule_exb {r w : Type} [Fintype w] (f : Matrix T r ℝ → Matrix T w ℝ) :
    BlockRule_exb d f where
  write _ W := W
  factor _ _ := 1
  Cond := Empty
  finite_cond := inferInstance
  cond _ _ := 1
  fixed _ _ := False
  value _ _ := 0
  write_mul _ _ _ := rfl
  write_diagonal _ _ W p b := (one_mul (W p b)).symm
  factor_one _ := rfl
  factor_ne_zero _ _ _ := one_ne_zero
  cond_diagonal q := q.elim
  analytic_write _ hW := hW
  analytic_cond _ q := q.elim
  point := ⟨0, fun q => q.elim, fun _ => rfl⟩
  exists_read X _ := ⟨X, fun _ _ => rfl, fun _ _ h => h.elim⟩

/-- **Gated units:** `(e_u, a_u) ↦ (e_u / λ, λ a_u)` with `λ` the entry of the value `e_u` in the
row `j₀`. -/
private noncomputable def gatedRule_exb (σ : ℝ → ℝ) (χ : Matrix T d ℝ → Matrix T d ℝ)
    (hid : Fin L → Type) [∀ ℓ, Fintype (hid ℓ)] (ℓ : Fin L) (j₀ : d) :
    BlockRule_exb d ((Arch.gated σ χ hid).f ℓ) where
  write X W := Matrix.of fun u b => X j₀ (.inr u) * W u b
  factor δ _ := δ j₀
  Cond := hid ℓ
  finite_cond := inferInstance
  cond u X := X j₀ (.inr u)
  fixed j k := match k with
    | .inl _ => False
    | .inr _ => j = j₀
  value _ _ := 1
  write_mul X W G := by
    ext u b
    simp only [Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  write_diagonal δ X W u b := by
    simp only [Matrix.of_apply, Matrix.diagonal_mul, mul_assoc]
  factor_one _ := rfl
  factor_ne_zero _ hδ _ := hδ _
  cond_diagonal u δ hδ X h := by
    rw [Matrix.diagonal_mul]
    exact mul_ne_zero (hδ _) h
  analytic_write hX hW := fun u b => (hX _ _).mul (hW _ _)
  analytic_cond hX u := hX _ _
  point := ⟨Matrix.of fun _ _ => 1, fun _ => one_ne_zero, fun W => by
    ext u b
    simp only [Matrix.of_apply, one_mul]⟩
  exists_read X hX := by
    obtain ⟨Y, hY1, hY2⟩ : ∃ Y : Matrix d (hid ℓ ⊕ hid ℓ) ℝ,
        (∀ a u, Y a (.inl u) = X a (.inl u)) ∧
          ∀ a u, Y a (.inr u) = X a (.inr u) * (X j₀ (.inr u))⁻¹ :=
      ⟨Matrix.of fun a p => match p with
        | .inl u => X a (.inl u)
        | .inr u => X a (.inr u) * (X j₀ (.inr u))⁻¹, fun _ _ => rfl, fun _ _ => rfl⟩
    refine ⟨Y, fun h W => ?_, ?_⟩
    · -- the factor `λ⁻¹` of the value cancels the factor `λ` of the write
      ext t b
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h0 : (h * Y) t (.inl u) = (h * X) t (.inl u) := by
        simp only [Matrix.mul_apply, hY1]
      have h1 : (h * Y) t (.inr u) = (h * X) t (.inr u) * (X j₀ (.inr u))⁻¹ := by
        simp only [Matrix.mul_apply, hY2, Finset.sum_mul, mul_assoc]
      show σ ((h * Y) t (.inl u)) * (h * Y) t (.inr u) * (X j₀ (.inr u) * W u b)
        = σ ((h * X) t (.inl u)) * (h * X) t (.inr u) * W u b
      rw [h0, h1]
      have := hX u
      field_simp
    · rintro j (u | u) hj
      · exact hj.elim
      · obtain rfl : j = j₀ := hj
        exact (hY2 j u).trans (mul_inv_cancel₀ (hX u))

/-- Numbers in front of the rows of a matrix keep a square matrix of its rows invertible. -/
private theorem det_rows_diagonal_exb {n : Type} [Fintype n] [DecidableEq n] (r : n → d)
    {δ : d → ℝ} (hδ : ∀ j, δ j ≠ 0) (X : Matrix d n ℝ) (h : (X.submatrix r id).det ≠ 0) :
    ((Matrix.diagonal δ * X).submatrix r id).det ≠ 0 := by
  have e : (Matrix.diagonal δ * X).submatrix r id
      = Matrix.diagonal (fun k => δ (r k)) * X.submatrix r id := by
    ext k k'
    simp only [Matrix.submatrix_apply, Matrix.diagonal_mul, id]
  rw [e, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hδ _) h

omit [Fintype d] in
/-- A matrix whose rows `r` form the identity. -/
private theorem submatrix_rows_one_exb {n : Type} [DecidableEq n] (r : n ↪ d) :
    (Matrix.of fun j k => if j = r k then (1 : ℝ) else 0).submatrix r id = 1 := by
  ext k k'
  simp only [Matrix.submatrix_apply, Matrix.of_apply, id, r.injective.eq_iff, Matrix.one_apply]

omit [Fintype d] in
/-- `X B⁻¹` has the identity at the rows `r`, if `B` is the matrix of these rows of `X`. -/
private theorem mul_inv_rows_exb {n : Type} [Fintype n] [DecidableEq n] (r : n ↪ d)
    (X : Matrix d n ℝ) (h : (X.submatrix r id).det ≠ 0) (j : d) (k : n) (hj : ∃ k₀, j = r k₀) :
    (X * (X.submatrix r id)⁻¹) j k = if j = r k then 1 else 0 := by
  obtain ⟨k₀, rfl⟩ := hj
  have e : (X.submatrix r id * (X.submatrix r id)⁻¹) k₀ k = if k₀ = k then 1 else 0 := by
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), Matrix.one_apply]
  simp only [r.injective.eq_iff]
  exact e

/-- **A choice of maps for the queries and the keys of a head with the position kernel `Kr`:** if no
polynomial `cond q` vanishes at `W_Q`, there are queries and keys with the same products
`W_Q K_{t s} W_Kᵀ` whose queries have the values `value` in the rows `fixed`. -/
private structure QueryRule_exb (d : Type) [Fintype d] [DecidableEq d] {T n : Type} [Fintype n]
    (Kr : T → T → Matrix n n ℝ) where
  /-- the index set of the conditions on the queries -/
  Cond : Type
  /-- it is finite -/
  finite_cond : Finite Cond
  /-- the conditions on the queries -/
  cond : Cond → Matrix d n ℝ → ℝ
  /-- the rows of the queries that the maps fix -/
  fixed : d → Prop
  /-- the values in these rows -/
  value : d → n → ℝ
  cond_diagonal : ∀ q (δ : d → ℝ), (∀ j, δ j ≠ 0) → ∀ X,
    cond q X ≠ 0 → cond q (Matrix.diagonal δ * X) ≠ 0
  analytic_cond : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {X : P → Matrix d n ℝ},
    EntriesAnalytic X → ∀ q, AnalyticOnNhd ℝ (fun θ => cond q (X θ)) Set.univ
  point : ∃ X, ∀ q, cond q X ≠ 0
  exists_queries : ∀ WQ WK : Matrix d n ℝ, (∀ q, cond q WQ ≠ 0) → ∃ WQ' WK' : Matrix d n ℝ,
    (∀ t s, WQ' * Kr t s * WK'ᵀ = WQ * Kr t s * WKᵀ) ∧ ∀ j k, fixed j → WQ' j k = value j k

/-- **Without a kernel:** `(W_Q, W_K) ↦ (W_Q B⁻¹, W_K Bᵀ)` with `B` the rows `r` of `W_Q`. -/
private noncomputable def oneQueryRule_exb {n : Type} [Fintype n] [DecidableEq n] (r : n ↪ d) :
    QueryRule_exb d (fun _ _ : T => (1 : Matrix n n ℝ)) where
  Cond := Unit
  finite_cond := inferInstance
  cond _ X := (X.submatrix r id).det
  fixed j := ∃ k, j = r k
  value j k := if j = r k then 1 else 0
  cond_diagonal _ _ hδ X h := det_rows_diagonal_exb r hδ X h
  analytic_cond hX _ := EntriesAnalytic.det fun k k' => hX (r k) k'
  point := ⟨_, fun _ => by
    rw [submatrix_rows_one_exb r, Matrix.det_one]
    exact one_ne_zero⟩
  exists_queries WQ WK h := by
    refine ⟨WQ * (WQ.submatrix r id)⁻¹, WK * (WQ.submatrix r id)ᵀ, fun _ _ => ?_,
      mul_inv_rows_exb r WQ (h ())⟩
    rw [Matrix.mul_one, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc _⁻¹, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.2 (h ())), Matrix.one_mul]

/-- **With a kernel that commutes with the matrices that multiply every plane by a complex number:**
such a matrix turns the row `j₁` of `W_Q` into `(1, 0, …, 1, 0)`. -/
private noncomputable def planeQueryRule_exb {k : ℕ}
    (Kr : T → T → Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ)
    (hKr : ∀ t s a c, planeMatrix a c * Kr t s = Kr t s * planeMatrix a c) (j₁ : d) :
    QueryRule_exb d Kr where
  Cond := Fin k
  finite_cond := inferInstance
  cond c X := X j₁ (c, 0)
  fixed j := j = j₁
  value _ k := if k.2 = 0 then 1 else 0
  cond_diagonal c δ hδ X h := by
    rw [Matrix.diagonal_mul]
    exact mul_ne_zero (hδ _) h
  analytic_cond hX _ := hX _ _
  point := ⟨Matrix.of fun _ _ => 1, fun _ => one_ne_zero⟩
  exists_queries WQ WK h := by
    obtain ⟨WQ', WK', h1, h2⟩ := exists_queries_first_row (fun ts : T × T => Kr ts.1 ts.2)
      (fun ts => hKr ts.1 ts.2) WQ WK j₁ fun c => .inl (h c)
    refine ⟨WQ', WK', fun t s => h1 (t, s), ?_⟩
    rintro j ⟨c, k⟩ rfl
    show WQ' j (c, k) = if k = 0 then 1 else 0
    fin_cases k
    · exact (h2 c).1
    · exact (h2 c).2

omit [Fintype T] [DecidableEq d] in
/-- The scores with a position kernel depend on the queries and the keys only through the products
`W_Q K_{t s} W_Kᵀ`. -/
private theorem posScores_congr_exb {n : Type} [Fintype n] (c : ℝ) (Kr : T → T → Matrix n n ℝ)
    (b : T → T → ℝ) (h : Matrix T d ℝ) {WQ WK WQ' WK' : Matrix d n ℝ}
    (hs : ∀ t s, WQ' * Kr t s * WK'ᵀ = WQ * Kr t s * WKᵀ) :
    posScores c Kr b (h * WQ') (h * WK') = posScores c Kr b (h * WQ) (h * WK) := by
  have key : ∀ (P Q : Matrix d n ℝ) t s, (h * P) t ⬝ᵥ (Kr t s *ᵥ (h * Q) s)
      = (h * (P * Kr t s * Qᵀ) * hᵀ) t s := by
    intro P Q t s
    have e : h * (P * Kr t s * Qᵀ) * hᵀ = h * P * Kr t s * (h * Q)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul, Matrix.dotProduct_mulVec]
    rfl
  ext t s
  simp only [posScores, Matrix.of_apply, key, hs]

/-- **The heads of a block with a position kernel and a position bias:** a rule for the queries and
the keys, and `(W_V, W_O) ↦ (W_V B⁻¹, B W_O)` with `B` the rows `r` of `W_V`. The bias does not
matter, because the products `W_Q K_{t s} W_Kᵀ` stay. -/
private noncomputable def headsRule_exb (sees : T → T → Prop) [DecidableRel sees]
    (χ : Matrix T d ℝ → Matrix T d ℝ) (H dh : Fin L → Type) [∀ ℓ, Fintype (H ℓ)]
    [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, DecidableEq (dh ℓ)]
    (Kr : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ) (ℓ : Fin L)
    (Q : QueryRule_exb d (Kr ℓ)) (r : dh ℓ ↪ d) :
    BlockRule_exb d ((Arch.attentionPos sees χ H dh Kr b).f ℓ) where
  write X W := Matrix.of fun p a => ∑ k', X (r p.2) (p.1, .inr (.inr k')) * W (p.1, k') a
  factor δ p := δ (r p.2)
  Cond := H ℓ ⊕ (H ℓ × Q.Cond)
  finite_cond := by
    have := Q.finite_cond
    infer_instance
  cond q X := match q with
    | .inl i => ((Matrix.of fun j k => X j (i, .inr (.inr k))).submatrix r id).det
    | .inr (i, c) => Q.cond c (Matrix.of fun j k => X j (i, .inl k))
  fixed j p := match p with
    | (_, .inl _) => Q.fixed j
    | (_, .inr (.inl _)) => False
    | (_, .inr (.inr _)) => ∃ k, j = r k
  value j p := match p with
    | (_, .inl k) => Q.value j k
    | (_, .inr (.inl _)) => 0
    | (_, .inr (.inr k)) => if j = r k then 1 else 0
  write_mul X W G := by
    ext p a
    simp only [Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  write_diagonal δ X W p a := by
    simp only [Matrix.of_apply, Matrix.diagonal_mul, Finset.mul_sum, mul_assoc]
  factor_one _ := rfl
  factor_ne_zero _ hδ _ := hδ _
  cond_diagonal q δ hδ X h := by
    -- the columns of `diag(δ) X` are those of `X`, times `diag(δ)`
    have e : ∀ (i : H ℓ) (c : dh ℓ → dh ℓ ⊕ (dh ℓ ⊕ dh ℓ)),
        (Matrix.of fun j k => (Matrix.diagonal δ * X) j (i, c k))
          = Matrix.diagonal δ * Matrix.of fun j k => X j (i, c k) := by
      intro i c
      ext j k
      simp only [Matrix.of_apply, Matrix.diagonal_mul]
    rcases q with i | ⟨i, c⟩
    · show ((Matrix.of fun j k => (Matrix.diagonal δ * X) j (i, .inr (.inr k))).submatrix r
        id).det ≠ 0
      rw [e i fun k => .inr (.inr k)]
      exact det_rows_diagonal_exb r hδ _ h
    · show Q.cond c (Matrix.of fun j k => (Matrix.diagonal δ * X) j (i, .inl k)) ≠ 0
      rw [e i fun k => .inl k]
      exact Q.cond_diagonal c δ hδ _ h
  analytic_write hX hW := fun p a =>
    Finset.analyticOnNhd_fun_sum _ fun k' _ => (hX _ _).mul (hW _ _)
  analytic_cond hX q := by
    rcases q with i | ⟨i, c⟩
    · exact EntriesAnalytic.det fun k k' => hX (r k) (i, .inr (.inr k'))
    · exact Q.analytic_cond (fun j k => hX j (i, .inl k)) c
  point := by
    obtain ⟨Y, hY⟩ := Q.point
    refine ⟨Matrix.of fun j p => match p with
      | (_, .inl k) => Y j k
      | (_, .inr (.inl _)) => 0
      | (_, .inr (.inr k)) => if j = r k then 1 else 0, fun q => ?_, fun W => ?_⟩
    · rcases q with i | ⟨i, c⟩
      · show ((Matrix.of fun j k => if j = r k then (1 : ℝ) else 0).submatrix r id).det ≠ 0
        rw [submatrix_rows_one_exb r, Matrix.det_one]
        exact one_ne_zero
      · exact hY c
    · ext ⟨i, k⟩ a
      show ∑ k', (if r k = r k' then (1 : ℝ) else 0) * W (i, k') a = W (i, k) a
      simp only [r.injective.eq_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
  exists_read X hX := by
    -- the maps for the queries and the keys of every head
    choose WQ WK hs hrow using fun i : H ℓ => Q.exists_queries
      (Matrix.of fun j k => X j (i, .inl k)) (Matrix.of fun j k => X j (i, .inr (.inl k)))
      fun c => hX (.inr (i, c))
    -- the values, and their rows `r`
    obtain ⟨V, hV⟩ : ∃ V : H ℓ → Matrix d (dh ℓ) ℝ,
        V = fun i => Matrix.of fun j k => X j (i, .inr (.inr k)) := ⟨_, rfl⟩
    have hdet : ∀ i, ((V i).submatrix r id).det ≠ 0 := fun i => by
      rw [hV]
      exact hX (.inl i)
    refine ⟨Matrix.of fun j p => match p with
      | (i, .inl k) => WQ i j k
      | (i, .inr (.inl k)) => WK i j k
      | (i, .inr (.inr k)) => (V i * ((V i).submatrix r id)⁻¹) j k, fun h W => ?_, ?_⟩
    · rw [f_attentionPos_mul, f_attentionPos_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      -- the scores depend on `W_Q K_{t s} W_Kᵀ`, and the output on `W_V W_O`
      refine congrArg₂ (fun Z C => attnWeights sees Z * h * C)
        (posScores_congr_exb _ _ _ h fun t s => hs i t s) ?_
      have e : (Matrix.of fun k (a : d) => ∑ k', X (r k) (i, .inr (.inr k')) * W (i, k') a)
          = (V i).submatrix r id * Matrix.of fun k a => W (i, k) a := by
        rw [hV]
        ext k a
        simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.of_apply, id]
      show (V i * ((V i).submatrix r id)⁻¹)
          * (Matrix.of fun k (a : d) => ∑ k', X (r k) (i, .inr (.inr k')) * W (i, k') a) = _
      rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc _⁻¹, Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.2 (hdet i)), Matrix.one_mul, hV]
      rfl
    · rintro j ⟨i, k | k | k⟩ hj
      · exact hrow i j k hj
      · exact hj.elim
      · exact mul_inv_rows_exb r (V i) (hdet i) j k hj

/-- **Two parts side by side:** the maps inside the two parts. -/
private def sumRule_exb {A B : Arch T d L} (ℓ : Fin L) (a : BlockRule_exb d (A.f ℓ))
    (b : BlockRule_exb d (B.f ℓ)) : BlockRule_exb d ((A.sum B).f ℓ) where
  write X W := Matrix.of fun p c => Sum.elim
    (fun p => a.write (X.submatrix id Sum.inl) (W.submatrix Sum.inl id) p c)
    (fun p => b.write (X.submatrix id Sum.inr) (W.submatrix Sum.inr id) p c) p
  factor δ := Sum.elim (a.factor δ) (b.factor δ)
  Cond := a.Cond ⊕ b.Cond
  finite_cond := by
    have := a.finite_cond
    have := b.finite_cond
    infer_instance
  cond q X := Sum.elim (fun q => a.cond q (X.submatrix id Sum.inl))
    (fun q => b.cond q (X.submatrix id Sum.inr)) q
  fixed j := Sum.elim (a.fixed j) (b.fixed j)
  value j := Sum.elim (a.value j) (b.value j)
  write_mul X W G := by
    ext (p | p) c
    · exact congrFun (congrFun (a.write_mul _ (W.submatrix Sum.inl id) G) p) c
    · exact congrFun (congrFun (b.write_mul _ (W.submatrix Sum.inr id) G) p) c
  write_diagonal δ X W p c := by
    rcases p with p | p
    · exact a.write_diagonal δ (X.submatrix id Sum.inl) _ p c
    · exact b.write_diagonal δ (X.submatrix id Sum.inr) _ p c
  factor_one := by
    rintro (p | p)
    · exact a.factor_one p
    · exact b.factor_one p
  factor_ne_zero := by
    rintro δ hδ (p | p)
    · exact a.factor_ne_zero δ hδ p
    · exact b.factor_ne_zero δ hδ p
  cond_diagonal := by
    rintro (q | q) δ hδ X h
    · exact a.cond_diagonal q δ hδ (X.submatrix id Sum.inl) h
    · exact b.cond_diagonal q δ hδ (X.submatrix id Sum.inr) h
  analytic_write hX hW := by
    rintro (p | p) c
    · exact a.analytic_write (fun i j => hX i (.inl j)) (fun i j => hW (.inl i) j) p c
    · exact b.analytic_write (fun i j => hX i (.inr j)) (fun i j => hW (.inr i) j) p c
  analytic_cond hX := by
    rintro (q | q)
    · exact a.analytic_cond (fun i j => hX i (.inl j)) q
    · exact b.analytic_cond (fun i j => hX i (.inr j)) q
  point := by
    obtain ⟨X, h1, h2⟩ := a.point
    obtain ⟨Y, h3, h4⟩ := b.point
    refine ⟨Matrix.of fun j => Sum.elim (X j) (Y j), ?_, fun W => ?_⟩
    · rintro (q | q)
      · exact h1 q
      · exact h3 q
    · ext (p | p) c
      · exact congrFun (congrFun (h2 (W.submatrix Sum.inl id)) p) c
      · exact congrFun (congrFun (h4 (W.submatrix Sum.inr id)) p) c
  exists_read X hX := by
    obtain ⟨Y, h1, h2⟩ := a.exists_read (X.submatrix id Sum.inl) fun q => hX (.inl q)
    obtain ⟨Z, h3, h4⟩ := b.exists_read (X.submatrix id Sum.inr) fun q => hX (.inr q)
    refine ⟨Matrix.of fun j => Sum.elim (Y j) (Z j), fun h W => ?_, ?_⟩
    · refine (f_sum_mul A B ℓ h _ _).trans (Eq.trans ?_ (f_sum_mul A B ℓ h X W).symm)
      exact congrArg₂ (· + ·) (h1 h (W.submatrix Sum.inl id)) (h3 h (W.submatrix Sum.inr id))
    · rintro j (k | k) hj
      · exact h2 j k hj
      · exact h4 j k hj

end Kinds

variable {T d dIn dOut : Type} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {H hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (hid ℓ)]
  {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}

/-- An entry of the weights of a network with a position kernel and a bias, attention blocks and
gated blocks, seen as the same entry of the network without them. -/
def posEntryGated {dh : Fin L → Type} [∀ ℓ, Fintype (dh ℓ)] {χ : Matrix T d ℝ → Matrix T d ℝ}
    {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} :
    Params.Entry (Arch.attentionPosGated (d := d) sees σ χ H dh hid K b) dIn dOut →
      Params.Entry (Arch.attentionGated (d := d) sees σ χ H dh hid) dIn dOut
  | .inl p => .inl p
  | .inr (.inl ⟨ℓ, j, k⟩) => .inr (.inl ⟨ℓ, j, k⟩)
  | .inr (.inr (.inl ⟨ℓ, p, j⟩)) => .inr (.inr (.inl ⟨ℓ, p, j⟩))
  | .inr (.inr (.inr p)) => .inr (.inr (.inr p))

/-- The same with attention blocks and MLP blocks. -/
def posEntryMlp {dh : Fin L → Type} [∀ ℓ, Fintype (dh ℓ)] {χ : Matrix T d ℝ → Matrix T d ℝ}
    {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} :
    Params.Entry (Arch.attentionPosMlp (d := d) sees σ χ H dh hid K b) dIn dOut →
      Params.Entry (Arch.attentionMlp (d := d) sees σ χ H dh hid) dIn dOut
  | .inl p => .inl p
  | .inr (.inl ⟨ℓ, j, k⟩) => .inr (.inl ⟨ℓ, j, k⟩)
  | .inr (.inr (.inl ⟨ℓ, p, j⟩)) => .inr (.inr (.inl ⟨ℓ, p, j⟩))
  | .inr (.inr (.inr p)) => .inr (.inr (.inr p))

/-! ### Entries, counts and blocks of these networks -/

/-- The number of entries with a property that is seen through a bijection. -/
private theorem card_comp_exb {X Y : Type} {f : X → Y} (hf : Function.Bijective f)
    (p : Y → Prop) : Nat.card {x // p (f x)} = Nat.card {y // p y} :=
  Nat.card_congr ((Equiv.ofBijective f hf).subtypeEquiv fun _ => Iff.rfl)

omit [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- The entries of the network with a kernel and a bias are those of the network without them. -/
private theorem posEntryGated_bijective_exb {dh : Fin L → Type} [∀ ℓ, Fintype (dh ℓ)]
    {χ : Matrix T d ℝ → Matrix T d ℝ} {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} :
    Function.Bijective (posEntryGated (dIn := dIn) (dOut := dOut) (sees := sees) (σ := σ) (χ := χ)
      (H := H) (hid := hid) (b := b) (K := K)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun e => match e with
    | .inl e => .inl e
    | .inr (.inl e) => .inr (.inl e)
    | .inr (.inr (.inl e)) => .inr (.inr (.inl e))
    | .inr (.inr (.inr e)) => .inr (.inr (.inr e)), ?_, ?_⟩ <;>
    rintro (_ | _ | _ | _) <;> rfl

omit [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- The entries of the network with a kernel and a bias are those of the network without them. -/
private theorem posEntryMlp_bijective_exb {dh : Fin L → Type} [∀ ℓ, Fintype (dh ℓ)]
    {χ : Matrix T d ℝ → Matrix T d ℝ} {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} :
    Function.Bijective (posEntryMlp (dIn := dIn) (dOut := dOut) (sees := sees) (σ := σ) (χ := χ)
      (H := H) (hid := hid) (b := b) (K := K)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun e => match e with
    | .inl e => .inl e
    | .inr (.inl e) => .inr (.inl e)
    | .inr (.inr (.inl e)) => .inr (.inr (.inl e))
    | .inr (.inr (.inr e)) => .inr (.inr (.inr e)), ?_, ?_⟩ <;>
    rintro (_ | _ | _ | _) <;> rfl

omit [Fintype d] in
/-- The blocks are real-analytic. -/
private theorem analyticOnNhd_f_posGated_exb {dh : Fin L → Type} [∀ ℓ, Fintype (dh ℓ)]
    (χ : Matrix T d ℝ → Matrix T d ℝ) (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (hσ : σ = silu ∨ σ = gelu) (ℓ : Fin L) :
    AnalyticOnNhd ℝ
      ((Arch.attentionPosGated (d := d) sees σ χ H dh hid K b).f ℓ) Set.univ := by
  refine analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H _ _ b ℓ) ?_
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_f_gated analyticOnNhd_silu ℓ
  · exact analyticOnNhd_f_gated analyticOnNhd_gelu ℓ

omit [Fintype d] in
/-- The blocks are real-analytic. -/
private theorem analyticOnNhd_f_posMlp_exb {dh : Fin L → Type} [∀ ℓ, Fintype (dh ℓ)]
    (χ : Matrix T d ℝ → Matrix T d ℝ) (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (hσ : σ = Real.tanh ∨ σ = gelu) (ℓ : Fin L) :
    AnalyticOnNhd ℝ
      ((Arch.attentionPosMlp (d := d) sees σ χ H dh hid K b).f ℓ) Set.univ := by
  refine analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H _ _ b ℓ) ?_
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ
  · exact analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ

omit [Fintype T] in
/-- A lossless reduction that fixes `k` entries reaches the bound if the functional dimension is
`P - k` at almost all weights. The predicate `p` may be decided in any way. -/
private theorem reachesBoundZero_of_card_exb {A : Arch T d L} {S : Fin L → Matrix d d ℝ}
    {μ : Measure (Params A dIn dOut)} {p : Params.Entry A dIn dOut → Prop} {inst : DecidablePred p}
    {c : Params.Entry A dIn dOut → ℝ}
    (h : IsLosslessReductionSameInputs A S μ (Finset.univ.filter p) c) {k k' : ℕ}
    (hp : Nat.card {e // p e} = k) (hk : k' = k)
    (hr : ∀ᵐ θ ∂μ, funDim A S θ + k' = Module.finrank ℝ (Params A dIn dOut)) :
    ReachesBoundZero A S μ (Finset.univ.filter p) c := by
  have hI : (Finset.univ.filter p).card = k := by
    rw [← hp, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨h, ?_⟩
  filter_upwards [hr] with θ hθ
  rw [hI, ← hk, add_comm]
  exact hθ

/-- Every matrix commutes with `1`: the commutant of `1` has dimension `d_h²`. -/
private theorem finrank_commutant_one_exb (p : Type) [Fintype p] [DecidableEq p] :
    Module.finrank ℝ (commutant (1 : Matrix p p ℝ)) = Fintype.card p ^ 2 := by
  have htop : commutant (1 : Matrix p p ℝ) = ⊤ :=
    eq_top_iff.2 fun Γ _ => by simp [mem_commutant]
  rw [htop, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, sq]

/-! ### A fixed bias on the scores -/

section Bias

variable {dh : Fin L → Type} [∀ ℓ, Fintype (dh ℓ)] (R : ReductionRows dIn d dOut H dh hid)

/-- Attention blocks with a bias and gated blocks. -/
private noncomputable def biasGatedRule_exb [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    (sees : T → T → Prop) [DecidableRel sees] (σ : ℝ → ℝ) (χ : Matrix T d ℝ → Matrix T d ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) (ℓ : Fin L) : BlockRule_exb d
      ((Arch.attentionPosGated (d := d) sees σ χ H dh hid (fun _ _ _ => 1) b).f ℓ) :=
  sumRule_exb ℓ (headsRule_exb sees χ H dh (fun _ _ _ => 1) b ℓ (oneQueryRule_exb (R.rowHead ℓ))
    (R.rowHead ℓ)) (gatedRule_exb σ χ hid ℓ R.rowValue)

omit [Fintype dIn] [Fintype dOut] in
/-- The entries of `insideGated` get their values if the reads have the entries that the rules
fix. -/
private theorem entry_insideBiasGated_exb [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    {χ : Matrix T d ℝ → Matrix T d ℝ}
    {θ' : Params (Arch.attentionPosGated (d := d) sees σ χ H dh hid (fun _ _ _ => 1) b) dIn dOut}
    (h : ∀ ℓ j k, (biasGatedRule_exb R sees σ χ b ℓ).fixed j k →
      θ'.read ℓ j k = (biasGatedRule_exb R sees σ χ b ℓ).value j k)
    (e : Params.Entry (Arch.attentionPosGated (d := d) sees σ χ H dh hid (fun _ _ _ => 1) b) dIn
      dOut) (he : insideGated sees σ χ R (posEntryGated e)) :
    θ'.entry e = fixedValueGated sees σ χ R (posEntryGated e) := by
  rcases e with ⟨x, j⟩ | ⟨ℓ, j, (⟨i, k | k | k⟩ | (u | u))⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
  · exact he.elim
  · exact (h ℓ j (.inl (i, .inl k)) he).trans (by
      show (if j = R.rowHead ℓ k then (1 : ℝ) else 0) = _
      simp only [fixedValueGated, posEntryGated]
      congr)
  · exact he.elim
  · exact (h ℓ j (.inl (i, .inr (.inr k))) he).trans (by
      show (if j = R.rowHead ℓ k then (1 : ℝ) else 0) = _
      simp only [fixedValueGated, posEntryGated]
      congr)
  · exact he.elim
  · exact h ℓ j (.inr (.inr u)) he
  · exact he.elim
  · exact he.elim

/-- Attention blocks with a bias and MLP blocks. -/
private noncomputable def biasMlpRule_exb [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    (sees : T → T → Prop) [DecidableRel sees] (σ : ℝ → ℝ) (χ : Matrix T d ℝ → Matrix T d ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) (ℓ : Fin L) : BlockRule_exb d
      ((Arch.attentionPosMlp (d := d) sees σ χ H dh hid (fun _ _ _ => 1) b).f ℓ) :=
  sumRule_exb ℓ (headsRule_exb sees χ H dh (fun _ _ _ => 1) b ℓ (oneQueryRule_exb (R.rowHead ℓ))
    (R.rowHead ℓ)) (mlpRule_exb ((Arch.mlp (T := T) (d := d) σ χ hid).f ℓ))

omit [Fintype dIn] [Fintype dOut] in
/-- The entries of `insideMlp` get their values if the reads have the entries that the rules
fix. -/
private theorem entry_insideBiasMlp_exb [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    {χ : Matrix T d ℝ → Matrix T d ℝ}
    {θ' : Params (Arch.attentionPosMlp (d := d) sees σ χ H dh hid (fun _ _ _ => 1) b) dIn dOut}
    (h : ∀ ℓ j k, (biasMlpRule_exb R sees σ χ b ℓ).fixed j k →
      θ'.read ℓ j k = (biasMlpRule_exb R sees σ χ b ℓ).value j k)
    (e : Params.Entry (Arch.attentionPosMlp (d := d) sees σ χ H dh hid (fun _ _ _ => 1) b) dIn
      dOut) (he : insideMlp sees σ χ R (posEntryMlp e)) :
    θ'.entry e = fixedValueMlp sees σ χ R (posEntryMlp e) := by
  rcases e with ⟨x, j⟩ | ⟨ℓ, j, (⟨i, k | k | k⟩ | u)⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
  · exact he.elim
  · exact (h ℓ j (.inl (i, .inl k)) he).trans (by
      show (if j = R.rowHead ℓ k then (1 : ℝ) else 0) = _
      simp only [fixedValueMlp, posEntryMlp]
      congr)
  · exact he.elim
  · exact (h ℓ j (.inl (i, .inr (.inr k))) he).trans (by
      show (if j = R.rowHead ℓ k then (1 : ℝ) else 0) = _
      simp only [fixedValueMlp, posEntryMlp]
      congr)
  · exact he.elim
  · exact he.elim
  · exact he.elim

/-- **The value with identity skips, without normalization, a bias on the scores and
SwiGLU or GeGLU blocks:** one token `t₂` sees itself and another token. -/
private theorem ae_funDim_biasGated_residual_exb [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosGated (d := d) sees σ id H dh hid (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ id H dh hid (fun _ _ _ => 1) b) 1 θ
        + (Fintype.card d ^ 2
          + ∑ ℓ, (Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (d := d) sees σ id H dh hid (fun _ _ _ => 1) b) dIn
            dOut) := by
  classical
  have hK := kernelAt_one (dh := dh) h12 hs
  rcases hσ with rfl | rfl
  · filter_upwards [ae_funDim_attentionPos_swiglu_residual _ b μ hd hdIn hdOut hdh hdh0
      t₂ t₁ t₁ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ _ hK.isUnit hK.eq₁ hK.eq₂ hK.comm] with θ h
    simp only [finrank_commutant_one_exb, ← two_mul] at h
    rw [Finset.sum_add_distrib]
    exact h
  · filter_upwards [ae_funDim_attentionPos_geglu_residual _ b μ hd hdIn hdOut hdh hdh0
      t₂ t₁ t₁ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ _ hK.isUnit hK.eq₁ hK.eq₂ hK.comm] with θ h
    simp only [finrank_commutant_one_exb, ← two_mul] at h
    rw [Finset.sum_add_distrib]
    exact h

/-- **The value with identity skips, under pre-RMSNorm with `ε > 0`, a bias on the scores and
SwiGLU or GeGLU blocks:** one token `t₂` sees itself and another token. -/
private theorem ae_funDim_biasGated_residual_rmsNorm_exb [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    {ε : ℝ} (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosGated (d := d) sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + ∑ ℓ, (Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionPosGated (d := d) sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) dIn
            dOut) := by
  classical
  have hK := kernelAt_one (dh := dh) h12 hs
  rcases hσ with rfl | rfl
  · filter_upwards [ae_funDim_attentionPos_swiglu_residual_rmsNorm _ b hε μ hd hdIn hdOut hdh hdh0
      t₂ t₁ t₁ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ _ hK.isUnit hK.eq₁ hK.eq₂ hK.comm] with θ h
    simp only [finrank_commutant_one_exb, ← two_mul] at h
    rw [Finset.sum_add_distrib]
    exact h
  · filter_upwards [ae_funDim_attentionPos_geglu_residual_rmsNorm _ b hε μ hd hdIn hdOut hdh hdh0
      t₂ t₁ t₁ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ _ hK.isUnit hK.eq₁ hK.eq₂ hK.comm] with θ h
    simp only [finrank_commutant_one_exb, ← two_mul] at h
    rw [Finset.sum_add_distrib]
    exact h

/-- **The value with identity skips, without normalization, a bias on the scores and
`tanh` or GELU blocks:** one token `t₂` sees itself and another token. -/
private theorem ae_funDim_biasMlp_residual_exb [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosMlp (d := d) sees σ id H dh hid (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ id H dh hid (fun _ _ _ => 1) b) 1 θ
        + (Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (d := d) sees σ id H dh hid (fun _ _ _ => 1) b) dIn
            dOut) := by
  classical
  have hK := kernelAt_one (dh := dh) h12 hs
  rcases hσ with rfl | rfl
  · filter_upwards [ae_funDim_attentionPos_tanh_residual _ b μ hd hdIn hdOut hdh hdh0
      t₂ t₁ t₁ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ _ hK.isUnit hK.eq₁ hK.eq₂ hK.comm] with θ h
    simp only [finrank_commutant_one_exb, ← two_mul] at h
    exact h
  · filter_upwards [ae_funDim_attentionPos_gelu_residual _ b μ hd hdIn hdOut hdh hdh0
      t₂ t₁ t₁ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ _ hK.isUnit hK.eq₁ hK.eq₂ hK.comm] with θ h
    simp only [finrank_commutant_one_exb, ← two_mul] at h
    exact h

/-- **The value with identity skips, under pre-RMSNorm with `ε > 0`, a bias on the scores and
`tanh` or GELU blocks:** one token `t₂` sees itself and another token. -/
private theorem ae_funDim_biasMlp_residual_rmsNorm_exb [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)]
    {ε : ℝ} (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosMlp (d := d) sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + ∑ ℓ, Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2))
      = Module.finrank ℝ (Params
          (Arch.attentionPosMlp (d := d) sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) dIn
            dOut) := by
  classical
  have hK := kernelAt_one (dh := dh) h12 hs
  rcases hσ with rfl | rfl
  · filter_upwards [ae_funDim_attentionPos_tanh_residual_rmsNorm _ b hε μ hd hdIn hdOut hdh hdh0
      t₂ t₁ t₁ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ _ hK.isUnit hK.eq₁ hK.eq₂ hK.comm] with θ h
    simp only [finrank_commutant_one_exb, ← two_mul] at h
    exact h
  · filter_upwards [ae_funDim_attentionPos_gelu_residual_rmsNorm _ b hε μ hd hdIn hdOut hdh hdh0
      t₂ t₁ t₁ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ _ hK.isUnit hK.eq₁ hK.eq₂ hK.comm] with θ h
    simp only [finrank_commutant_one_exb, ← two_mul] at h
    exact h

open Classical in
/-- **A fixed bias on the scores, attention blocks and SwiGLU or GeGLU blocks, without skips,
without normalization:** the explicit reduction reaches the bound, and no entry that remains is
redundant. -/
theorem reachesBound_skiplessBiasGated (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosGated (d := d) sees σ id H dh hid (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBound (Arch.attentionPosGated sees σ id H dh hid (fun _ _ _ => 1) b) 0 μ
      (Finset.univ.filter fun e =>
        insideGated sees σ id R (posEntryGated e)
          ∨ basisSkiplessGated sees σ id R (posEntryGated e))
      (fun e => fixedValueGated sees σ id R (posEntryGated e)) := by
  have k2 := (card_comp_exb (posEntryGated_bijective_exb (b := b) (K := fun _ _ _ => 1)) _).trans
    (card_fixedSkiplessGated sees σ R id)
  have k3 := ae_funDim_attentionBiasGated_skipless hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl h12 hs
  refine reachesBound_of_card_of_decidable ?_
    (analyticOnNhd_f_posGated_exb id _ hσ) analyticOnNhd_id k2 ?_ k3
  · -- the reduction is lossless
    filter_upwards [ae_exists_skipless_exb (biasGatedRule_exb R sees σ id b)
      R.rowE R.colD R.rowWrite rfl μ] with θ ⟨θ', hin, hE, hW, hev⟩
    refine ⟨θ', fun e he => ?_, hev⟩
    rcases (Finset.mem_filter.1 he).2 with h | h
    · exact entry_insideBiasGated_exb R hin e h
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · obtain ⟨i, rfl⟩ := h
        refine (hE i j).trans ?_
        simp only [fixedValueGated, posEntryGated, R.rowE.injective.eq_iff, Matrix.one_apply]
      · exact h.elim
      · obtain ⟨i, rfl⟩ := h
        refine (hW ℓ i j).trans ?_
        simp only [fixedValueGated, posEntryGated, (R.rowWrite ℓ).injective.eq_iff,
          Matrix.one_apply]
      · exact h.elim
  · simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

open Classical in
/-- **A fixed bias on the scores, attention blocks and SwiGLU or GeGLU blocks, with identity skips,
without normalization:** the explicit reduction reaches the bound, and no entry that remains is
redundant. -/
theorem reachesBound_residualBiasGated (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosGated (d := d) sees σ id H dh hid (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ReachesBound (Arch.attentionPosGated sees σ id H dh hid (fun _ _ _ => 1) b) 1 μ
      (Finset.univ.filter fun e =>
        insideGated sees σ id R (posEntryGated e)
          ∨ basisResidualGated sees σ id R (posEntryGated e))
      (fun e => fixedValueGated sees σ id R (posEntryGated e)) := by
  have k2 := (card_comp_exb (posEntryGated_bijective_exb (b := b) (K := fun _ _ _ => 1)) _).trans
    (card_fixedResidualGated sees σ R id)
  have k3 := ae_funDim_biasGated_residual_exb hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) hdh0 h12 htt hs
  refine reachesBound_of_card_of_decidable ?_
    (analyticOnNhd_f_posGated_exb id _ hσ) analyticOnNhd_id k2 rfl k3
  · -- the reduction is lossless
    filter_upwards [ae_exists_residual_exb (biasGatedRule_exb R sees σ id b)
      R.colD rfl μ] with θ ⟨θ', hin, hD, hev⟩
    refine ⟨θ', fun e he => ?_, hev⟩
    rcases (Finset.mem_filter.1 he).2 with h | h
    · exact entry_insideBiasGated_exb R hin e h
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · exact h.elim
      · exact h.elim
      · exact h.elim
      · obtain ⟨j, rfl⟩ := h
        refine (hD i j).trans ?_
        simp only [fixedValueGated, posEntryGated, R.colD.injective.eq_iff,
          Matrix.one_apply, eq_comm]

open Classical in
/-- **A fixed bias on the scores, attention blocks and `tanh` or GELU blocks, without skips, without
normalization:** the explicit reduction reaches the bound, and no entry that remains is redundant.
-/
theorem reachesBound_skiplessBiasMlp (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosMlp (d := d) sees σ id H dh hid (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBound (Arch.attentionPosMlp sees σ id H dh hid (fun _ _ _ => 1) b) 0 μ
      (Finset.univ.filter fun e =>
        insideMlp sees σ id R (posEntryMlp e)
          ∨ basisSkiplessMlp sees σ id R (posEntryMlp e))
      (fun e => fixedValueMlp sees σ id R (posEntryMlp e)) := by
  have k2 := (card_comp_exb (posEntryMlp_bijective_exb (b := b) (K := fun _ _ _ => 1)) _).trans
    (card_fixedSkiplessMlp sees σ R id)
  have k3 := ae_funDim_attentionBiasMlp_skipless hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl h12 hs
  refine reachesBound_of_card_of_decidable ?_
    (analyticOnNhd_f_posMlp_exb id _ hσ) analyticOnNhd_id k2 ?_ k3
  · -- the reduction is lossless
    filter_upwards [ae_exists_skipless_exb (biasMlpRule_exb R sees σ id b)
      R.rowE R.colD R.rowWrite rfl μ] with θ ⟨θ', hin, hE, hW, hev⟩
    refine ⟨θ', fun e he => ?_, hev⟩
    rcases (Finset.mem_filter.1 he).2 with h | h
    · exact entry_insideBiasMlp_exb R hin e h
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · obtain ⟨i, rfl⟩ := h
        refine (hE i j).trans ?_
        simp only [fixedValueMlp, posEntryMlp, R.rowE.injective.eq_iff, Matrix.one_apply]
      · exact h.elim
      · obtain ⟨i, rfl⟩ := h
        refine (hW ℓ i j).trans ?_
        simp only [fixedValueMlp, posEntryMlp, (R.rowWrite ℓ).injective.eq_iff, Matrix.one_apply]
      · exact h.elim
  · simp only [Finset.mul_sum, mul_left_comm]

open Classical in
/-- **A fixed bias on the scores, attention blocks and `tanh` or GELU blocks, with identity skips,
without normalization:** the explicit reduction reaches the bound, and no entry that remains is
redundant. -/
theorem reachesBound_residualBiasMlp (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosMlp (d := d) sees σ id H dh hid (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ReachesBound (Arch.attentionPosMlp sees σ id H dh hid (fun _ _ _ => 1) b) 1 μ
      (Finset.univ.filter fun e =>
        insideMlp sees σ id R (posEntryMlp e)
          ∨ basisResidualMlp sees σ id R (posEntryMlp e))
      (fun e => fixedValueMlp sees σ id R (posEntryMlp e)) := by
  have k2 := (card_comp_exb (posEntryMlp_bijective_exb (b := b) (K := fun _ _ _ => 1)) _).trans
    (card_fixedResidualMlp sees σ R id)
  have k3 := ae_funDim_biasMlp_residual_exb hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) hdh0 h12 htt hs
  refine reachesBound_of_card_of_decidable ?_
    (analyticOnNhd_f_posMlp_exb id _ hσ) analyticOnNhd_id k2 rfl k3
  · -- the reduction is lossless
    filter_upwards [ae_exists_residual_exb (biasMlpRule_exb R sees σ id b)
      R.colD rfl μ] with θ ⟨θ', hin, hD, hev⟩
    refine ⟨θ', fun e he => ?_, hev⟩
    rcases (Finset.mem_filter.1 he).2 with h | h
    · exact entry_insideBiasMlp_exb R hin e h
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · exact h.elim
      · exact h.elim
      · exact h.elim
      · obtain ⟨j, rfl⟩ := h
        refine (hD i j).trans ?_
        simp only [fixedValueMlp, posEntryMlp, R.colD.injective.eq_iff, Matrix.one_apply, eq_comm]

open Classical in
/-- **A fixed bias on the scores, attention blocks and SwiGLU or GeGLU blocks, without skips, under
pre-RMSNorm with `ε > 0`:** the explicit reduction reaches the bound, and no entry that remains is
redundant. -/
theorem reachesBound_skiplessBiasGated_rmsNorm [LinearOrder d] {ε : ℝ} (hε : 0 < ε)
    (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosGated (d := d) sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBound (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) 0 μ
      (Finset.univ.filter fun e =>
        insideGated sees σ (rmsNorm ε) R (posEntryGated e)
          ∨ basisSkiplessGatedRMS sees σ (rmsNorm ε) R (posEntryGated e))
      (fun e => fixedValueGated sees σ (rmsNorm ε) R (posEntryGated e)) := by
  have k2 := (card_comp_exb (posEntryGated_bijective_exb (b := b) (K := fun _ _ _ => 1)) _).trans
    (card_fixedSkiplessGatedRMS sees σ R (rmsNorm ε))
  have k3 := ae_funDim_attentionBiasGated_skipless_rmsNorm hε hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl h12 hs
  refine reachesBound_of_card_of_decidable ?_
    (analyticOnNhd_f_posGated_exb (rmsNorm ε) _ hσ) (analyticOnNhd_rmsNorm hε) k2 ?_ k3
  · -- the reduction is lossless
    filter_upwards [ae_exists_skipless_rmsNorm_exb (biasGatedRule_exb R sees σ (rmsNorm ε) b)
      R.rowE R.colD R.rowWrite rfl μ] with θ ⟨θ', hin, hE, hW, hev⟩
    refine ⟨θ', fun e he => ?_, hev⟩
    rcases (Finset.mem_filter.1 he).2 with h | h
    · exact entry_insideBiasGated_exb R hin e h
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · obtain ⟨i, rfl, hij⟩ := h
        refine (hE i j hij).trans ?_
        simp only [fixedValueGated, posEntryGated, R.rowE.injective.eq_iff, hij.ne, ite_false]
      · exact h.elim
      · obtain ⟨i, rfl, hij⟩ := h
        refine (hW ℓ i j hij).trans ?_
        simp only [fixedValueGated, posEntryGated, (R.rowWrite ℓ).injective.eq_iff,
          hij.ne, ite_false]
      · exact h.elim
  · simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

open Classical in
/-- **A fixed bias on the scores, attention blocks and SwiGLU or GeGLU blocks, with identity skips,
under pre-RMSNorm with `ε > 0`:** the explicit reduction reaches the bound, and no entry that
remains is redundant. -/
theorem reachesBound_residualBiasGated_rmsNorm [LinearOrder d] {ε : ℝ} (hε : 0 < ε)
    (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosGated (d := d) sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ReachesBound (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) 1 μ
      (Finset.univ.filter fun e =>
        insideGated sees σ (rmsNorm ε) R (posEntryGated e)
          ∨ basisResidualGatedRMS sees σ (rmsNorm ε) R (posEntryGated e))
      (fun e => fixedValueGated sees σ (rmsNorm ε) R (posEntryGated e)) := by
  have k2 := (card_comp_exb (posEntryGated_bijective_exb (b := b) (K := fun _ _ _ => 1)) _).trans
    (card_fixedResidualGatedRMS sees σ R (rmsNorm ε))
  have k3 := ae_funDim_biasGated_residual_rmsNorm_exb hε hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) hdh0 h12 htt hs
  refine reachesBound_of_card_of_decidable ?_
    (analyticOnNhd_f_posGated_exb (rmsNorm ε) _ hσ) (analyticOnNhd_rmsNorm hε) k2 rfl k3
  · -- the reduction is lossless
    filter_upwards [ae_exists_residual_rmsNorm_exb (biasGatedRule_exb R sees σ (rmsNorm ε) b)
      R.colD rfl μ] with θ ⟨θ', hin, hD, hev⟩
    refine ⟨θ', fun e he => ?_, hev⟩
    rcases (Finset.mem_filter.1 he).2 with h | h
    · exact entry_insideBiasGated_exb R hin e h
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · exact h.elim
      · exact h.elim
      · exact h.elim
      · obtain ⟨j, rfl, hij⟩ := h
        refine (hD i j hij).trans ?_
        simp only [fixedValueGated, posEntryGated, R.colD.injective.eq_iff, hij.ne, ite_false]

open Classical in
/-- **A fixed bias on the scores, attention blocks and `tanh` or GELU blocks, without skips, under
pre-RMSNorm with `ε > 0`:** the explicit reduction reaches the bound, and no entry that remains is
redundant. -/
theorem reachesBound_skiplessBiasMlp_rmsNorm [LinearOrder d] {ε : ℝ} (hε : 0 < ε)
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosMlp (d := d) sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBound (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) 0 μ
      (Finset.univ.filter fun e =>
        insideMlp sees σ (rmsNorm ε) R (posEntryMlp e)
          ∨ basisSkiplessMlpRMS sees σ (rmsNorm ε) R (posEntryMlp e))
      (fun e => fixedValueMlp sees σ (rmsNorm ε) R (posEntryMlp e)) := by
  have k2 := (card_comp_exb (posEntryMlp_bijective_exb (b := b) (K := fun _ _ _ => 1)) _).trans
    (card_fixedSkiplessMlpRMS sees σ R (rmsNorm ε))
  have k3 := ae_funDim_attentionBiasMlp_skipless_rmsNorm hε hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl h12 hs
  refine reachesBound_of_card_of_decidable ?_
    (analyticOnNhd_f_posMlp_exb (rmsNorm ε) _ hσ) (analyticOnNhd_rmsNorm hε) k2 ?_ k3
  · -- the reduction is lossless
    filter_upwards [ae_exists_skipless_rmsNorm_exb (biasMlpRule_exb R sees σ (rmsNorm ε) b)
      R.rowE R.colD R.rowWrite rfl μ] with θ ⟨θ', hin, hE, hW, hev⟩
    refine ⟨θ', fun e he => ?_, hev⟩
    rcases (Finset.mem_filter.1 he).2 with h | h
    · exact entry_insideBiasMlp_exb R hin e h
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · obtain ⟨i, rfl, hij⟩ := h
        refine (hE i j hij).trans ?_
        simp only [fixedValueMlp, posEntryMlp, R.rowE.injective.eq_iff, hij.ne, ite_false]
      · exact h.elim
      · obtain ⟨i, rfl, hij⟩ := h
        refine (hW ℓ i j hij).trans ?_
        simp only [fixedValueMlp, posEntryMlp, (R.rowWrite ℓ).injective.eq_iff, hij.ne, ite_false]
      · exact h.elim
  · simp only [Finset.mul_sum, mul_left_comm]

open Classical in
/-- **A fixed bias on the scores, attention blocks and `tanh` or GELU blocks, with identity skips,
under pre-RMSNorm with `ε > 0`:** the explicit reduction reaches the bound, and no entry that
remains is redundant. -/
theorem reachesBound_residualBiasMlp_rmsNorm [LinearOrder d] {ε : ℝ} (hε : 0 < ε)
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosMlp (d := d) sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ)) :
    ReachesBound (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid (fun _ _ _ => 1) b) 1 μ
      (Finset.univ.filter fun e =>
        insideMlp sees σ (rmsNorm ε) R (posEntryMlp e)
          ∨ basisResidualMlpRMS sees σ (rmsNorm ε) R (posEntryMlp e))
      (fun e => fixedValueMlp sees σ (rmsNorm ε) R (posEntryMlp e)) := by
  have k2 := (card_comp_exb (posEntryMlp_bijective_exb (b := b) (K := fun _ _ _ => 1)) _).trans
    (card_fixedResidualMlpRMS sees σ R (rmsNorm ε))
  have k3 := ae_funDim_biasMlp_residual_rmsNorm_exb hε hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) hdh0 h12 htt hs
  refine reachesBound_of_card_of_decidable ?_
    (analyticOnNhd_f_posMlp_exb (rmsNorm ε) _ hσ) (analyticOnNhd_rmsNorm hε) k2 rfl k3
  · -- the reduction is lossless
    filter_upwards [ae_exists_residual_rmsNorm_exb (biasMlpRule_exb R sees σ (rmsNorm ε) b)
      R.colD rfl μ] with θ ⟨θ', hin, hD, hev⟩
    refine ⟨θ', fun e he => ?_, hev⟩
    rcases (Finset.mem_filter.1 he).2 with h | h
    · exact entry_insideBiasMlp_exb R hin e h
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · exact h.elim
      · exact h.elim
      · exact h.elim
      · obtain ⟨j, rfl, hij⟩ := h
        refine (hD i j hij).trans ?_
        simp only [fixedValueMlp, posEntryMlp, R.colD.injective.eq_iff, hij.ne, ite_false]

open Classical in
/-- **A fixed bias on the scores, attention blocks and SwiGLU or GeGLU blocks, without skips, for `ε
= 0`:** the explicit reduction reaches the bound. -/
theorem reachesBoundZero_skiplessBiasGated [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosGated (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBoundZero (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 0 μ
      (Finset.univ.filter fun e =>
        insideGated sees σ (rmsNorm 0) R (posEntryGated e)
          ∨ basisSkiplessGatedRMS sees σ (rmsNorm 0) R (posEntryGated e)
          ∨ scaleSkiplessGated sees σ R (rmsNorm 0) i₀ (posEntryGated e))
      (fun e => fixedValueGated sees σ (rmsNorm 0) R (posEntryGated e)) := by
  have k2 := (card_comp_exb (posEntryGated_bijective_exb (b := b) (K := fun _ _ _ => 1)) _).trans
    (card_fixedSkiplessGatedZero sees σ R i₀ (rmsNorm 0))
  have k3 := ae_funDim_attentionBiasGated_skipless_rmsNorm_zero hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl h12 hs
  refine reachesBoundZero_of_card_exb ?_ k2 ?_ k3
  · -- the reduction is lossless
    filter_upwards [ae_exists_skipless_zero_exb (biasGatedRule_exb R sees σ (rmsNorm 0) b) hi₀ rfl
      R.rowE R.colD R.rowWrite μ] with θ ⟨θ', hin, hE, hE₀, hW, hW₀, hev⟩
    refine ⟨θ', fun e he => ?_, hev⟩
    rcases (Finset.mem_filter.1 he).2 with h | h | h
    · exact entry_insideBiasGated_exb R hin e h
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · obtain ⟨i, rfl, hij⟩ := h
        refine (hE i j hij).trans ?_
        simp only [fixedValueGated, posEntryGated, R.rowE.injective.eq_iff, hij.ne, ite_false]
      · exact h.elim
      · obtain ⟨i, rfl, hij⟩ := h
        refine (hW ℓ i j hij).trans ?_
        simp only [fixedValueGated, posEntryGated, (R.rowWrite ℓ).injective.eq_iff,
          hij.ne, ite_false]
      · exact h.elim
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · obtain ⟨rfl, rfl⟩ := h
        refine hE₀.trans ?_
        simp only [fixedValueGated, posEntryGated, ite_true]
      · exact h.elim
      · obtain ⟨rfl, rfl⟩ := h
        refine (hW₀ ℓ).trans ?_
        simp only [fixedValueGated, posEntryGated, ite_true]
      · exact h.elim
  · simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

open Classical in
/-- **A fixed bias on the scores, attention blocks and SwiGLU or GeGLU blocks, with identity skips,
for `ε = 0`:** the explicit reduction reaches the bound. -/
theorem reachesBoundZero_residualBiasGated [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosGated (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ReachesBoundZero (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 1 μ
      (Finset.univ.filter fun e =>
        insideGated sees σ (rmsNorm 0) R (posEntryGated e)
          ∨ basisResidualGatedRMS sees σ (rmsNorm 0) R (posEntryGated e)
          ∨ scaleResidualGated sees σ R (rmsNorm 0) i₀ (posEntryGated e))
      (fun e => fixedValueGated sees σ (rmsNorm 0) R (posEntryGated e)) := by
  have k2 := (card_comp_exb (posEntryGated_bijective_exb (b := b) (K := fun _ _ _ => 1)) _).trans
    (card_fixedResidualGatedZero sees σ R i₀ (rmsNorm 0))
  have k3 := ae_funDim_attentionBiasGated_residual_rmsNorm_zero hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) h12 htt hs
  refine reachesBoundZero_of_card_exb ?_ k2 ?_ k3
  · -- the reduction is lossless
    filter_upwards [ae_exists_residual_zero_exb (biasGatedRule_exb R sees σ (rmsNorm 0) b) i₀ rfl
      R.rowE R.colD μ] with θ ⟨θ', hin, hD, hE₀, hev⟩
    refine ⟨θ', fun e he => ?_, hev⟩
    rcases (Finset.mem_filter.1 he).2 with h | h | h
    · exact entry_insideBiasGated_exb R hin e h
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · exact h.elim
      · exact h.elim
      · exact h.elim
      · obtain ⟨j, rfl, hij⟩ := h
        refine (hD i j hij).trans ?_
        simp only [fixedValueGated, posEntryGated, R.colD.injective.eq_iff, hij.ne, ite_false]
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · obtain ⟨rfl, rfl⟩ := h
        refine hE₀.trans ?_
        simp only [fixedValueGated, posEntryGated, ite_true]
      · exact h.elim
      · exact h.elim
      · exact h.elim
  · simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

open Classical in
/-- **A fixed bias on the scores, attention blocks and `tanh` or GELU blocks, without skips, for `ε
= 0`:** the explicit reduction reaches the bound. -/
theorem reachesBoundZero_skiplessBiasMlp [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosMlp (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (hs : sees t₂ t₁) :
    ReachesBoundZero (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 0 μ
      (Finset.univ.filter fun e =>
        insideMlp sees σ (rmsNorm 0) R (posEntryMlp e)
          ∨ basisSkiplessMlpRMS sees σ (rmsNorm 0) R (posEntryMlp e)
          ∨ scaleSkiplessMlp sees σ R (rmsNorm 0) i₀ (posEntryMlp e))
      (fun e => fixedValueMlp sees σ (rmsNorm 0) R (posEntryMlp e)) := by
  have k2 := (card_comp_exb (posEntryMlp_bijective_exb (b := b) (K := fun _ _ _ => 1)) _).trans
    (card_fixedSkiplessMlpZero sees σ R i₀ (rmsNorm 0))
  have k3 := ae_funDim_attentionBiasMlp_skipless_rmsNorm_zero hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    hk hrefl h12 hs
  refine reachesBoundZero_of_card_exb ?_ k2 ?_ k3
  · -- the reduction is lossless
    filter_upwards [ae_exists_skipless_zero_exb (biasMlpRule_exb R sees σ (rmsNorm 0) b) hi₀ rfl
      R.rowE R.colD R.rowWrite μ] with θ ⟨θ', hin, hE, hE₀, hW, hW₀, hev⟩
    refine ⟨θ', fun e he => ?_, hev⟩
    rcases (Finset.mem_filter.1 he).2 with h | h | h
    · exact entry_insideBiasMlp_exb R hin e h
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · obtain ⟨i, rfl, hij⟩ := h
        refine (hE i j hij).trans ?_
        simp only [fixedValueMlp, posEntryMlp, R.rowE.injective.eq_iff, hij.ne, ite_false]
      · exact h.elim
      · obtain ⟨i, rfl, hij⟩ := h
        refine (hW ℓ i j hij).trans ?_
        simp only [fixedValueMlp, posEntryMlp, (R.rowWrite ℓ).injective.eq_iff, hij.ne, ite_false]
      · exact h.elim
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · obtain ⟨rfl, rfl⟩ := h
        refine hE₀.trans ?_
        simp only [fixedValueMlp, posEntryMlp, ite_true]
      · exact h.elim
      · obtain ⟨rfl, rfl⟩ := h
        refine (hW₀ ℓ).trans ?_
        simp only [fixedValueMlp, posEntryMlp, ite_true]
      · exact h.elim
  · simp only [Finset.mul_sum, mul_left_comm]

open Classical in
/-- **A fixed bias on the scores, attention blocks and `tanh` or GELU blocks, with identity skips,
for `ε = 0`:** the explicit reduction reaches the bound. -/
theorem reachesBoundZero_residualBiasMlp [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionPosMlp (d := d) sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁) :
    ReachesBoundZero (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid (fun _ _ _ => 1) b) 1 μ
      (Finset.univ.filter fun e =>
        insideMlp sees σ (rmsNorm 0) R (posEntryMlp e)
          ∨ basisResidualMlpRMS sees σ (rmsNorm 0) R (posEntryMlp e)
          ∨ scaleResidualMlp sees σ R (rmsNorm 0) i₀ (posEntryMlp e))
      (fun e => fixedValueMlp sees σ (rmsNorm 0) R (posEntryMlp e)) := by
  have k2 := (card_comp_exb (posEntryMlp_bijective_exb (b := b) (K := fun _ _ _ => 1)) _).trans
    (card_fixedResidualMlpZero sees σ R i₀ (rmsNorm 0))
  have k3 := ae_funDim_attentionBiasMlp_residual_rmsNorm_zero hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) h12 htt hs
  refine reachesBoundZero_of_card_exb ?_ k2 ?_ k3
  · -- the reduction is lossless
    filter_upwards [ae_exists_residual_zero_exb (biasMlpRule_exb R sees σ (rmsNorm 0) b) i₀ rfl
      R.rowE R.colD μ] with θ ⟨θ', hin, hD, hE₀, hev⟩
    refine ⟨θ', fun e he => ?_, hev⟩
    rcases (Finset.mem_filter.1 he).2 with h | h | h
    · exact entry_insideBiasMlp_exb R hin e h
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · exact h.elim
      · exact h.elim
      · exact h.elim
      · obtain ⟨j, rfl, hij⟩ := h
        refine (hD i j hij).trans ?_
        simp only [fixedValueMlp, posEntryMlp, R.colD.injective.eq_iff, hij.ne, ite_false]
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · obtain ⟨rfl, rfl⟩ := h
        refine hE₀.trans ?_
        simp only [fixedValueMlp, posEntryMlp, ite_true]
      · exact h.elim
      · exact h.elim
      · exact h.elim
  · simp only [Finset.mul_sum, mul_left_comm]

end Bias

/-! ### Rotary embeddings, `ε = 0` -/

section Rotary

variable {m : Fin L → ℕ} {pos : T → ℕ}
  (R : ReductionRows dIn d dOut H (fun ℓ => Fin (m ℓ) × Fin 2) hid) (rowQuery : Fin L → d)

omit [Fintype T] in
/-- The kernel of rotary embeddings with the standard angles commutes with the matrices that
multiply every plane by a complex number. -/
private theorem planeMatrix_mul_standard_exb (pos : T → ℕ) (k : ℕ) (t s : T) (a c : Fin k → ℝ) :
    planeMatrix a c * rotKernel (rotaryPow (standardAngle k) 1) pos t s
      = rotKernel (rotaryPow (standardAngle k) 1) pos t s * planeMatrix a c := by
  have h : rotaryPow (standardAngle k) 1 = planeMatrix
      (fun c => Real.cos (((1 : ℤ) : ℝ) * standardAngle k c))
      fun c => -Real.sin (((1 : ℤ) : ℝ) * standardAngle k c) := by
    ext p q
    simp only [rotaryPow, planeMatrix, Matrix.of_apply, neg_neg]
  rw [h]
  exact planeMatrix_mul_rotKernel _ _ pos t s a c

/-- Attention blocks with rotary embeddings and gated blocks. -/
private noncomputable def rotaryGatedRule_exb [DecidableEq d] (sees : T → T → Prop)
    [DecidableRel sees] (σ : ℝ → ℝ) (χ : Matrix T d ℝ → Matrix T d ℝ) (pos : T → ℕ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) (ℓ : Fin L) :
    BlockRule_exb d ((Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b).f ℓ) :=
  sumRule_exb ℓ (headsRule_exb sees χ H (fun ℓ => Fin (m ℓ) × Fin 2)
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) pos) b ℓ
      (planeQueryRule_exb _ (planeMatrix_mul_standard_exb pos (m ℓ)) (rowQuery ℓ)) (R.rowHead ℓ))
    (gatedRule_exb σ χ hid ℓ R.rowValue)

omit [Fintype dIn] [Fintype dOut] in
/-- The entries of `insideRotaryGated` get their values if the reads have the entries that the rules
fix. -/
private theorem entry_insideRotaryGated_exb [DecidableEq d] {χ : Matrix T d ℝ → Matrix T d ℝ}
    {θ' : Params (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn dOut}
    (h : ∀ ℓ j k, (rotaryGatedRule_exb R rowQuery sees σ χ pos b ℓ).fixed j k →
      θ'.read ℓ j k = (rotaryGatedRule_exb R rowQuery sees σ χ pos b ℓ).value j k)
    (e : Params.Entry (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn dOut)
    (he : insideRotaryGated sees σ χ pos b R rowQuery e) :
    θ'.entry e = fixedValueRotaryGated sees σ χ pos b R e := by
  rcases e with ⟨x, j⟩ | ⟨ℓ, j, (⟨i, k | k | k⟩ | (u | u))⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
  · exact he.elim
  · exact (h ℓ j (.inl (i, .inl k)) he).trans (by
      show (if k.2 = 0 then (1 : ℝ) else 0) = _
      simp only [fixedValueRotaryGated])
  · exact he.elim
  · exact (h ℓ j (.inl (i, .inr (.inr k))) he).trans (by
      show (if j = R.rowHead ℓ k then (1 : ℝ) else 0) = _
      simp only [fixedValueRotaryGated]
      congr)
  · exact he.elim
  · exact h ℓ j (.inr (.inr u)) he
  · exact he.elim
  · exact he.elim

/-- Attention blocks with rotary embeddings and MLP blocks. -/
private noncomputable def rotaryMlpRule_exb [DecidableEq d] (sees : T → T → Prop)
    [DecidableRel sees] (σ : ℝ → ℝ) (χ : Matrix T d ℝ → Matrix T d ℝ) (pos : T → ℕ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) (ℓ : Fin L) :
    BlockRule_exb d ((Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b).f ℓ) :=
  sumRule_exb ℓ (headsRule_exb sees χ H (fun ℓ => Fin (m ℓ) × Fin 2)
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) pos) b ℓ
      (planeQueryRule_exb _ (planeMatrix_mul_standard_exb pos (m ℓ)) (rowQuery ℓ)) (R.rowHead ℓ))
    (mlpRule_exb ((Arch.mlp (T := T) (d := d) σ χ hid).f ℓ))

omit [Fintype dIn] [Fintype dOut] in
/-- The entries of `insideRotaryMlp` get their values if the reads have the entries that the rules
fix. -/
private theorem entry_insideRotaryMlp_exb [DecidableEq d] {χ : Matrix T d ℝ → Matrix T d ℝ}
    {θ' : Params (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut}
    (h : ∀ ℓ j k, (rotaryMlpRule_exb R rowQuery sees σ χ pos b ℓ).fixed j k →
      θ'.read ℓ j k = (rotaryMlpRule_exb R rowQuery sees σ χ pos b ℓ).value j k)
    (e : Params.Entry (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut)
    (he : insideRotaryMlp sees σ χ pos b R rowQuery e) :
    θ'.entry e = fixedValueRotaryMlp sees σ χ pos b R e := by
  rcases e with ⟨x, j⟩ | ⟨ℓ, j, (⟨i, k | k | k⟩ | u)⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
  · exact he.elim
  · exact (h ℓ j (.inl (i, .inl k)) he).trans (by
      show (if k.2 = 0 then (1 : ℝ) else 0) = _
      simp only [fixedValueRotaryMlp])
  · exact he.elim
  · exact (h ℓ j (.inl (i, .inr (.inr k))) he).trans (by
      show (if j = R.rowHead ℓ k then (1 : ℝ) else 0) = _
      simp only [fixedValueRotaryMlp]
      congr)
  · exact he.elim
  · exact he.elim
  · exact he.elim

/-- The fixed entries of the changes of basis are as many as without rotary embeddings, and only the
entries inside the layers are counted anew: if `p ∨ q` has `n + k` elements and `p` has `k`, then
`p' ∨ q` has `n + k'` elements, where `k'` is the number for `p'` and `q` excludes `p` and `p'`. -/
private theorem card_or_exb {X : Type} [Finite X] {p p' q q' : X → Prop} {n k k' : ℕ}
    (h : Nat.card {e // p e ∨ q e} = n + k) (hp : Nat.card {e // p e} = k)
    (hp' : Nat.card {e // p' e} = k') (hq : ∀ e, q' e ↔ q e) (hd : ∀ e, q e → ¬ p e)
    (hd' : ∀ e, q e → ¬ p' e) : Nat.card {e // p' e ∨ q' e} = n + k' := by
  classical
  have key : ∀ s : X → Prop, (∀ e, q e → ¬ s e) →
      Nat.card {e // s e ∨ q e} = Nat.card {e // s e} + Nat.card {e // q e} := by
    intro s hs
    rw [← Nat.card_sum, ← Nat.card_congr (subtypeOrEquiv s q
      (Pi.disjoint_iff.2 fun e => Prop.disjoint_iff.2 fun he => hs e he.2 he.1))]
  rw [key p hd, hp] at h
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun e => or_congr_right (hq e)), key p' hd', hp']
  omega

omit [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- The entries fixed inside the layers are `2 m + (2 m)²` per head and `1` per gated hidden unit.
-/
private theorem card_insideRotaryGated_exb (sees : T → T → Prop) [DecidableRel sees] (σ : ℝ → ℝ)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (pos : T → ℕ) (b : ∀ ℓ, H ℓ → T → T → ℝ) :
    Nat.card {e : Params.Entry (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn
        dOut //
        insideRotaryGated sees σ χ pos b R rowQuery e}
      = ∑ ℓ, (Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) + Fintype.card (hid ℓ)) := by
  let F : (Σ ℓ, ((H ℓ × (Fin (m ℓ) × Fin 2))
        ⊕ (H ℓ × ((Fin (m ℓ) × Fin 2) × (Fin (m ℓ) × Fin 2)))) ⊕ hid ℓ) →
      {e : Params.Entry (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn dOut //
        insideRotaryGated sees σ χ pos b R rowQuery e} := fun x => match x with
      | ⟨ℓ, .inl (.inl (i, c))⟩ => ⟨.inr (.inl ⟨ℓ, rowQuery ℓ, .inl (i, .inl c)⟩), rfl⟩
      | ⟨ℓ, .inl (.inr (i, k, c))⟩ =>
        ⟨.inr (.inl ⟨ℓ, R.rowHead ℓ k, .inl (i, .inr (.inr c))⟩), k, rfl⟩
      | ⟨ℓ, .inr u⟩ => ⟨.inr (.inl ⟨ℓ, R.rowValue, .inr (.inr u)⟩), rfl⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨ℓ, x⟩ ⟨ℓ', x'⟩ he
      -- the entry tells the block
      have hℓ : ℓ = ℓ' := by
        have h := congrArg (fun e => match e.1 with
          | .inr (.inl ⟨ℓ, _⟩) => some ℓ
          | _ => none) he
        rcases x with ((⟨i, c⟩ | ⟨i, k, c⟩) | u) <;>
          rcases x' with ((⟨i', c'⟩ | ⟨i', k', c'⟩) | u') <;>
          exact Option.some.inj h
      subst hℓ
      have h := congrArg Subtype.val he
      rcases x with ((⟨i, c⟩ | ⟨i, k, c⟩) | u) <;>
        rcases x' with ((⟨i', c'⟩ | ⟨i', k', c'⟩) | u') <;> simp_all [F]
    · rintro ⟨⟨x, j⟩ | ⟨ℓ, j, (⟨i, k | k | k⟩ | (u | u))⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩, he⟩
      · exact he.elim
      · obtain rfl : j = rowQuery ℓ := he
        exact ⟨⟨ℓ, .inl (.inl (i, k))⟩, rfl⟩
      · exact he.elim
      · obtain ⟨k', rfl⟩ := he
        exact ⟨⟨ℓ, .inl (.inr (i, k', k))⟩, rfl⟩
      · exact he.elim
      · obtain rfl : j = R.rowValue := he
        exact ⟨⟨ℓ, .inr u⟩, rfl⟩
      · exact he.elim
      · exact he.elim
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sigma]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

omit [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- The entries fixed inside the layers are `2 m + (2 m)²` per head. -/
private theorem card_insideRotaryMlp_exb (sees : T → T → Prop) [DecidableRel sees] (σ : ℝ → ℝ)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (pos : T → ℕ) (b : ∀ ℓ, H ℓ → T → T → ℝ) :
    Nat.card {e : Params.Entry (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut //
        insideRotaryMlp sees σ χ pos b R rowQuery e}
      = ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) := by
  let F : (Σ ℓ, (H ℓ × (Fin (m ℓ) × Fin 2)) ⊕ (H ℓ × ((Fin (m ℓ) × Fin 2) × (Fin (m ℓ) × Fin 2)))) →
      {e : Params.Entry (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut //
        insideRotaryMlp sees σ χ pos b R rowQuery e} := fun x => match x with
      | ⟨ℓ, .inl (i, c)⟩ => ⟨.inr (.inl ⟨ℓ, rowQuery ℓ, .inl (i, .inl c)⟩), rfl⟩
      | ⟨ℓ, .inr (i, k, c)⟩ => ⟨.inr (.inl ⟨ℓ, R.rowHead ℓ k, .inl (i, .inr (.inr c))⟩), k, rfl⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨ℓ, x⟩ ⟨ℓ', x'⟩ he
      -- the entry tells the block
      have hℓ : ℓ = ℓ' := by
        have h := congrArg (fun e => match e.1 with
          | .inr (.inl ⟨ℓ, _⟩) => some ℓ
          | _ => none) he
        rcases x with (⟨i, c⟩ | ⟨i, k, c⟩) <;> rcases x' with (⟨i', c'⟩ | ⟨i', k', c'⟩) <;>
          exact Option.some.inj h
      subst hℓ
      have h := congrArg Subtype.val he
      rcases x with (⟨i, c⟩ | ⟨i, k, c⟩) <;>
        rcases x' with (⟨i', c'⟩ | ⟨i', k', c'⟩) <;> simp_all [F]
    · rintro ⟨⟨x, j⟩ | ⟨ℓ, j, (⟨i, k | k | k⟩ | u)⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩, he⟩
      · exact he.elim
      · obtain rfl : j = rowQuery ℓ := he
        exact ⟨⟨ℓ, .inl (i, k)⟩, rfl⟩
      · exact he.elim
      · obtain ⟨k', rfl⟩ := he
        exact ⟨⟨ℓ, .inr (i, k', k)⟩, rfl⟩
      · exact he.elim
      · exact he.elim
      · exact he.elim
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sigma]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The count without skips for `ε = 0`, gated blocks. -/
private theorem card_fixedSkiplessRotaryGatedZero_exb [LinearOrder d] (sees : T → T → Prop)
    [DecidableRel sees] (σ : ℝ → ℝ) (i₀ : d) :
    Nat.card {e : Params.Entry
        (Arch.attentionRotaryGated (d := d) sees σ (rmsNorm 0) H m hid pos b) dIn dOut //
        insideRotaryGated sees σ (rmsNorm 0) pos b R rowQuery e
          ∨ basisSkiplessRotaryGatedRMS sees σ (rmsNorm 0) pos b R e
          ∨ scaleSkiplessGated sees σ R (rmsNorm 0) i₀ (posEntryGated e)}
      = (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
        + ∑ ℓ, (Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) + Fintype.card (hid ℓ)) :=
  card_or_exb ((card_comp_exb posEntryGated_bijective_exb _).trans
      (card_fixedSkiplessGatedZero sees σ R i₀ (rmsNorm 0)))
    ((card_comp_exb posEntryGated_bijective_exb _).trans (card_insideGated sees σ R (rmsNorm 0)))
    (card_insideRotaryGated_exb R rowQuery sees σ (rmsNorm 0) pos b)
    (by rintro (_ | _ | _ | _) <;> exact Iff.rfl)
    (by rintro (_ | _ | _ | _) (h | h) h' <;> first | exact h.elim | exact h'.elim)
    (by rintro (_ | _ | _ | _) (h | h) h' <;> first | exact h.elim | exact h'.elim)

/-- The count with identity skips for `ε = 0`, gated blocks. -/
private theorem card_fixedResidualRotaryGatedZero_exb [LinearOrder d] (sees : T → T → Prop)
    [DecidableRel sees] (σ : ℝ → ℝ) (i₀ : d) :
    Nat.card {e : Params.Entry
        (Arch.attentionRotaryGated (d := d) sees σ (rmsNorm 0) H m hid pos b) dIn dOut //
        insideRotaryGated sees σ (rmsNorm 0) pos b R rowQuery e
          ∨ basisResidualRotaryGatedRMS sees σ (rmsNorm 0) pos b R e
          ∨ scaleResidualGated sees σ R (rmsNorm 0) i₀ (posEntryGated e)}
      = Fintype.card d * (Fintype.card d - 1) / 2 + 1
        + ∑ ℓ, (Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) + Fintype.card (hid ℓ)) :=
  card_or_exb ((card_comp_exb posEntryGated_bijective_exb _).trans
      (card_fixedResidualGatedZero sees σ R i₀ (rmsNorm 0)))
    ((card_comp_exb posEntryGated_bijective_exb _).trans (card_insideGated sees σ R (rmsNorm 0)))
    (card_insideRotaryGated_exb R rowQuery sees σ (rmsNorm 0) pos b)
    (by rintro (_ | _ | _ | _) <;> exact Iff.rfl)
    (by rintro (_ | _ | _ | _) (h | h) h' <;> first | exact h.elim | exact h'.elim)
    (by rintro (_ | _ | _ | _) (h | h) h' <;> first | exact h.elim | exact h'.elim)

/-- The count without skips for `ε = 0`, MLP blocks. -/
private theorem card_fixedSkiplessRotaryMlpZero_exb [LinearOrder d] (sees : T → T → Prop)
    [DecidableRel sees] (σ : ℝ → ℝ) (i₀ : d) :
    Nat.card {e : Params.Entry
        (Arch.attentionRotaryMlp (d := d) sees σ (rmsNorm 0) H m hid pos b) dIn dOut //
        insideRotaryMlp sees σ (rmsNorm 0) pos b R rowQuery e
          ∨ basisSkiplessRotaryMlpRMS sees σ (rmsNorm 0) pos b R e
          ∨ scaleSkiplessMlp sees σ R (rmsNorm 0) i₀ (posEntryMlp e)}
      = (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
        + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) :=
  card_or_exb ((card_comp_exb posEntryMlp_bijective_exb _).trans
      (card_fixedSkiplessMlpZero sees σ R i₀ (rmsNorm 0)))
    ((card_comp_exb posEntryMlp_bijective_exb _).trans (card_insideMlp sees σ R (rmsNorm 0)))
    (card_insideRotaryMlp_exb R rowQuery sees σ (rmsNorm 0) pos b)
    (by rintro (_ | _ | _ | _) <;> exact Iff.rfl)
    (by rintro (_ | _ | _ | _) (h | h) h' <;> first | exact h.elim | exact h'.elim)
    (by rintro (_ | _ | _ | _) (h | h) h' <;> first | exact h.elim | exact h'.elim)

/-- The count with identity skips for `ε = 0`, MLP blocks. -/
private theorem card_fixedResidualRotaryMlpZero_exb [LinearOrder d] (sees : T → T → Prop)
    [DecidableRel sees] (σ : ℝ → ℝ) (i₀ : d) :
    Nat.card {e : Params.Entry
        (Arch.attentionRotaryMlp (d := d) sees σ (rmsNorm 0) H m hid pos b) dIn dOut //
        insideRotaryMlp sees σ (rmsNorm 0) pos b R rowQuery e
          ∨ basisResidualRotaryMlpRMS sees σ (rmsNorm 0) pos b R e
          ∨ scaleResidualMlp sees σ R (rmsNorm 0) i₀ (posEntryMlp e)}
      = Fintype.card d * (Fintype.card d - 1) / 2 + 1
        + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) :=
  card_or_exb ((card_comp_exb posEntryMlp_bijective_exb _).trans
      (card_fixedResidualMlpZero sees σ R i₀ (rmsNorm 0)))
    ((card_comp_exb posEntryMlp_bijective_exb _).trans (card_insideMlp sees σ R (rmsNorm 0)))
    (card_insideRotaryMlp_exb R rowQuery sees σ (rmsNorm 0) pos b)
    (by rintro (_ | _ | _ | _) <;> exact Iff.rfl)
    (by rintro (_ | _ | _ | _) (h | h) h' <;> first | exact h.elim | exact h'.elim)
    (by rintro (_ | _ | _ | _) (h | h) h' <;> first | exact h.elim | exact h'.elim)

open Classical in
/-- **Rotary embeddings, attention blocks and SwiGLU or GeGLU blocks, without skips, for `ε = 0`:**
the explicit reduction reaches the bound. -/
theorem reachesBoundZero_skiplessRotaryGated [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryGated (d := d) sees σ (rmsNorm 0) H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H (fun ℓ => Fin (m ℓ) × Fin 2) hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ReachesBoundZero (Arch.attentionRotaryGated sees σ (rmsNorm 0) H m hid pos b) 0 μ
      (Finset.univ.filter fun e =>
        insideRotaryGated sees σ (rmsNorm 0) pos b R rowQuery e
          ∨ basisSkiplessRotaryGatedRMS sees σ (rmsNorm 0) pos b R e
          ∨ scaleSkiplessGated sees σ R (rmsNorm 0) i₀ (posEntryGated e))
      (fixedValueRotaryGated sees σ (rmsNorm 0) pos b R) := by
  have k2 := card_fixedSkiplessRotaryGatedZero_exb (b := b) (pos := pos) R rowQuery sees σ i₀
  have k3 := ae_funDim_attentionRotaryGated_skipless_rmsNorm_zero hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD) hk hrefl
    h1 h2 ht1 ht2
  refine reachesBoundZero_of_card_exb ?_ k2 ?_ k3
  · -- the reduction is lossless
    filter_upwards [ae_exists_skipless_zero_exb
      (rotaryGatedRule_exb R rowQuery sees σ (rmsNorm 0) pos b) hi₀ rfl
      R.rowE R.colD R.rowWrite μ] with θ ⟨θ', hin, hE, hE₀, hW, hW₀, hev⟩
    refine ⟨θ', fun e he => ?_, hev⟩
    rcases (Finset.mem_filter.1 he).2 with h | h | h
    · exact entry_insideRotaryGated_exb R rowQuery hin e h
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · obtain ⟨i, rfl, hij⟩ := h
        refine (hE i j hij).trans ?_
        simp only [fixedValueRotaryGated, R.rowE.injective.eq_iff, hij.ne, ite_false]
      · exact h.elim
      · obtain ⟨i, rfl, hij⟩ := h
        refine (hW ℓ i j hij).trans ?_
        simp only [fixedValueRotaryGated, (R.rowWrite ℓ).injective.eq_iff, hij.ne, ite_false]
      · exact h.elim
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · obtain ⟨rfl, rfl⟩ := h
        refine hE₀.trans ?_
        simp only [fixedValueRotaryGated, ite_true]
      · exact h.elim
      · obtain ⟨rfl, rfl⟩ := h
        refine (hW₀ ℓ).trans ?_
        simp only [fixedValueRotaryGated, ite_true]
      · exact h.elim
  · simp only [Finset.sum_add_distrib]

open Classical in
/-- **Rotary embeddings, attention blocks and SwiGLU or GeGLU blocks, with identity skips, for `ε =
0`:** the explicit reduction reaches the bound. -/
theorem reachesBoundZero_residualRotaryGated [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryGated (d := d) sees σ (rmsNorm 0) H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (htt : sees t t)
    (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ReachesBoundZero (Arch.attentionRotaryGated sees σ (rmsNorm 0) H m hid pos b) 1 μ
      (Finset.univ.filter fun e =>
        insideRotaryGated sees σ (rmsNorm 0) pos b R rowQuery e
          ∨ basisResidualRotaryGatedRMS sees σ (rmsNorm 0) pos b R e
          ∨ scaleResidualGated sees σ R (rmsNorm 0) i₀ (posEntryGated e))
      (fixedValueRotaryGated sees σ (rmsNorm 0) pos b R) := by
  have k2 := card_fixedResidualRotaryGatedZero_exb (b := b) (pos := pos) R rowQuery sees σ i₀
  have k3 := ae_funDim_attentionRotaryGated_residual_rmsNorm_zero hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => by simpa [mul_comm] using Fintype.card_le_of_embedding (R.rowHead ℓ))
    h1 h2 htt ht1 ht2
  refine reachesBoundZero_of_card_exb ?_ k2 ?_ k3
  · -- the reduction is lossless
    filter_upwards [ae_exists_residual_zero_exb
      (rotaryGatedRule_exb R rowQuery sees σ (rmsNorm 0) pos b) i₀ rfl
      R.rowE R.colD μ] with θ ⟨θ', hin, hD, hE₀, hev⟩
    refine ⟨θ', fun e he => ?_, hev⟩
    rcases (Finset.mem_filter.1 he).2 with h | h | h
    · exact entry_insideRotaryGated_exb R rowQuery hin e h
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · exact h.elim
      · exact h.elim
      · exact h.elim
      · obtain ⟨j, rfl, hij⟩ := h
        refine (hD i j hij).trans ?_
        simp only [fixedValueRotaryGated, R.colD.injective.eq_iff, hij.ne, ite_false]
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · obtain ⟨rfl, rfl⟩ := h
        refine hE₀.trans ?_
        simp only [fixedValueRotaryGated, ite_true]
      · exact h.elim
      · exact h.elim
      · exact h.elim
  · simp only [Finset.sum_add_distrib]

open Classical in
/-- **Rotary embeddings, attention blocks and `tanh` or GELU blocks, without skips, for `ε = 0`:**
the explicit reduction reaches the bound. -/
theorem reachesBoundZero_skiplessRotaryMlp [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryMlp (d := d) sees σ (rmsNorm 0) H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H (fun ℓ => Fin (m ℓ) × Fin 2) hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ReachesBoundZero (Arch.attentionRotaryMlp sees σ (rmsNorm 0) H m hid pos b) 0 μ
      (Finset.univ.filter fun e =>
        insideRotaryMlp sees σ (rmsNorm 0) pos b R rowQuery e
          ∨ basisSkiplessRotaryMlpRMS sees σ (rmsNorm 0) pos b R e
          ∨ scaleSkiplessMlp sees σ R (rmsNorm 0) i₀ (posEntryMlp e))
      (fixedValueRotaryMlp sees σ (rmsNorm 0) pos b R) := by
  have k2 := card_fixedSkiplessRotaryMlpZero_exb (b := b) (pos := pos) R rowQuery sees σ i₀
  have k3 := ae_funDim_attentionRotaryMlp_skipless_rmsNorm_zero hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD) hk hrefl
    h1 h2 ht1 ht2
  refine reachesBoundZero_of_card_exb ?_ k2 rfl k3
  · -- the reduction is lossless
    filter_upwards [ae_exists_skipless_zero_exb
      (rotaryMlpRule_exb R rowQuery sees σ (rmsNorm 0) pos b) hi₀ rfl
      R.rowE R.colD R.rowWrite μ] with θ ⟨θ', hin, hE, hE₀, hW, hW₀, hev⟩
    refine ⟨θ', fun e he => ?_, hev⟩
    rcases (Finset.mem_filter.1 he).2 with h | h | h
    · exact entry_insideRotaryMlp_exb R rowQuery hin e h
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · obtain ⟨i, rfl, hij⟩ := h
        refine (hE i j hij).trans ?_
        simp only [fixedValueRotaryMlp, R.rowE.injective.eq_iff, hij.ne, ite_false]
      · exact h.elim
      · obtain ⟨i, rfl, hij⟩ := h
        refine (hW ℓ i j hij).trans ?_
        simp only [fixedValueRotaryMlp, (R.rowWrite ℓ).injective.eq_iff, hij.ne, ite_false]
      · exact h.elim
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · obtain ⟨rfl, rfl⟩ := h
        refine hE₀.trans ?_
        simp only [fixedValueRotaryMlp, ite_true]
      · exact h.elim
      · obtain ⟨rfl, rfl⟩ := h
        refine (hW₀ ℓ).trans ?_
        simp only [fixedValueRotaryMlp, ite_true]
      · exact h.elim

open Classical in
/-- **Rotary embeddings, attention blocks and `tanh` or GELU blocks, with identity skips, for `ε =
0`:** the explicit reduction reaches the bound. -/
theorem reachesBoundZero_residualRotaryMlp [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryMlp (d := d) sees σ (rmsNorm 0) H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (htt : sees t t)
    (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ReachesBoundZero (Arch.attentionRotaryMlp sees σ (rmsNorm 0) H m hid pos b) 1 μ
      (Finset.univ.filter fun e =>
        insideRotaryMlp sees σ (rmsNorm 0) pos b R rowQuery e
          ∨ basisResidualRotaryMlpRMS sees σ (rmsNorm 0) pos b R e
          ∨ scaleResidualMlp sees σ R (rmsNorm 0) i₀ (posEntryMlp e))
      (fixedValueRotaryMlp sees σ (rmsNorm 0) pos b R) := by
  have k2 := card_fixedResidualRotaryMlpZero_exb (b := b) (pos := pos) R rowQuery sees σ i₀
  have k3 := ae_funDim_attentionRotaryMlp_residual_rmsNorm_zero hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => by simpa [mul_comm] using Fintype.card_le_of_embedding (R.rowHead ℓ))
    h1 h2 htt ht1 ht2
  refine reachesBoundZero_of_card_exb ?_ k2 rfl k3
  · -- the reduction is lossless
    filter_upwards [ae_exists_residual_zero_exb
      (rotaryMlpRule_exb R rowQuery sees σ (rmsNorm 0) pos b) i₀ rfl
      R.rowE R.colD μ] with θ ⟨θ', hin, hD, hE₀, hev⟩
    refine ⟨θ', fun e he => ?_, hev⟩
    rcases (Finset.mem_filter.1 he).2 with h | h | h
    · exact entry_insideRotaryMlp_exb R rowQuery hin e h
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · exact h.elim
      · exact h.elim
      · exact h.elim
      · obtain ⟨j, rfl, hij⟩ := h
        refine (hD i j hij).trans ?_
        simp only [fixedValueRotaryMlp, R.colD.injective.eq_iff, hij.ne, ite_false]
    · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
      · obtain ⟨rfl, rfl⟩ := h
        refine hE₀.trans ?_
        simp only [fixedValueRotaryMlp, ite_true]
      · exact h.elim
      · exact h.elim
      · exact h.elim

end Rotary

end Skips
