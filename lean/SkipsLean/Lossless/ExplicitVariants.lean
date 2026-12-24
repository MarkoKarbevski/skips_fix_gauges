import SkipsLean.Lossless.ExplicitCount
import SkipsLean.Lossless.ExplicitMlp
import SkipsLean.Lossless.RMSNormZero
import SkipsLean.Network.TransformerPos

/-!
# The explicit reductions for `ε = 0`, and with rotary embeddings

Paper (extended abstract): Appendix B.

* "RMSNorm with `ε = 0`": "The reductions above leave the scale `c` of each change of basis unused.
  With this scale and the sign of `Q`, one more entry can be fixed per change of basis: the first
  entry of `E` becomes `1` in a residual network, and the first diagonal entry of each triangular
  matrix in a skipless one. The reductions then reach the bound of part (i) for `ε = 0` as well."
  The extra entries: `scaleSkiplessGated`, `scaleResidualGated` and the twins for MLP blocks. The
  first coordinate is `i₀`, the least one. The values are those of `fixedValueGated`,
  `fixedValueMlp`, which are `1` at these entries. The reduced network is defined at the same inputs
  (`IsLosslessReductionSameInputs`).
* "Exact reduction inside the layers", part (i): "With rotary position embeddings, `K` must commute
  with the rotations: it turns the first row of `W_{Q,i}` into `(1, 0, …, 1, 0)`, and `d_h² + d_h`
  entries are fixed per head." Here `d_h = 2 pl`, the coordinates of a head are pairs `(c, 0), (c,
  1)`, the planes that the rotations turn, and the position kernel `K` commutes with the matrices
  that multiply every plane by a complex number (`planeMatrix`), as the kernel of rotary embeddings
  does. The row of the queries is `rowQuery`; the values keep the `d_h` rows `rowHead`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### Lossless for `ε = 0`, in the paper's sense -/

/-- **Lossless parameter reduction for `ε = 0`:** for almost all weights `θ` some weights with the
values `c` at the entries in `I` compute the same function, that is, the two networks are defined
at the same inputs and agree there. -/
def IsLosslessReductionSameInputs {T d dIn dOut : Type*} {L : ℕ} [Fintype d]
    [Fintype dIn] [Fintype dOut] (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params A dIn dOut)) (I : Finset (Params.Entry A dIn dOut))
    (c : Params.Entry A dIn dOut → ℝ) : Prop :=
  ∀ᵐ θ ∂μ, ∃ θ' : Params A dIn dOut, (∀ e ∈ I, θ'.entry e = c e) ∧
    inputsDefined A S θ' = inputsDefined A S θ ∧
      ∀ x ∈ inputsDefined A S θ, eval A S θ' x = eval A S θ x

/-- Such a reduction is one in the weaker sense of `Lossless/RMSNormZero.lean`, for which the bound
on the number of fixed entries is proved. -/
theorem IsLosslessReductionSameInputs.isLosslessReductionZero {T d dIn dOut : Type*} {L : ℕ}
    [Fintype d] [Fintype dIn] [Fintype dOut] {A : Arch T d L}
    {S : Fin L → Matrix d d ℝ} {μ : Measure (Params A dIn dOut)}
    {I : Finset (Params.Entry A dIn dOut)} {c : Params.Entry A dIn dOut → ℝ}
    (h : IsLosslessReductionSameInputs A S μ I c) : IsLosslessReductionZero A S μ I c := by
  filter_upwards [h] with θ ⟨θ', h1, h2, h3⟩
  exact ⟨θ', h1, fun x hx => ⟨h2 ▸ hx, h3 x hx⟩⟩

/-! ### Scaled orthogonal changes of basis for `ε = 0` -/

section Scale

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype d]

/-- A nonzero multiple `a Q` of an orthogonal matrix is `|a| K` with the orthogonal matrix
`K = sign(a) Q`; here `sign(a) = |a|⁻¹ a`. -/
private theorem exists_smul_orthogonal_exv [DecidableEq d] (Q : GL d ℝ)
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
private theorem inputsDefined_eval_exv [DecidableEq d] [Fintype dIn] {A : Arch T d L}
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
private theorem cobSkip_zero_exv [DecidableEq d] (G : Fin (L + 1) → GL d ℝ) :
    cobSkip (0 : Fin L → Matrix d d ℝ) G = 0 := by
  funext ℓ
  simp only [cobSkip, Pi.zero_apply, Matrix.mul_zero, Matrix.zero_mul]

/-- One change of basis at all hidden states keeps identity skips. -/
private theorem cobSkip_one_exv [DecidableEq d] (G : GL d ℝ) :
    cobSkip (1 : Fin L → Matrix d d ℝ) (fun _ => G) = 1 := by
  funext ℓ
  simp only [cobSkip, Pi.one_apply, Matrix.mul_one, Units.inv_mul]

/-- **The scales along a network without skips:** the sign of the scale `a_{ℓ-1}` enters the number
`ρ_ℓ` in front of a row of the write of block `ℓ`, and `a_ℓ` is then chosen so that the entry
`ρ_ℓ a_ℓ m_ℓ` is `1`. -/
private theorem exists_scales_exv (m : Fin (L + 1) → ℝ) (hm : ∀ ℓ, m ℓ ≠ 0) (ρ : Fin L → ℝ → ℝ)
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
private theorem first_entry_ne_zero_exv [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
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
private theorem ae_embedding_entry_exv [LinearOrder d] [Fintype dIn] [Fintype dOut]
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
private theorem mul_orthogonal_apply_ne_zero_exv [DecidableEq d] {E : Matrix dIn d ℝ}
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

/-! ### Counting the extra entries -/

/-- The entries of a set and the extra entries, when no entry is in both. -/
private theorem card_or_exv {X : Type*} [Finite X] {p q s : X → Prop}
    (h : ∀ e, s e → ¬ (p e ∨ q e)) :
    Nat.card {e // p e ∨ q e ∨ s e} = Nat.card {e // p e ∨ q e} + Nat.card {e // s e} := by
  classical
  rw [← Nat.card_sum, ← Nat.card_congr (subtypeOrEquiv (fun e => p e ∨ q e) s
    (Pi.disjoint_iff.2 fun e => Prop.disjoint_iff.2 fun he => h e he.2 he.1))]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun e => or_assoc.symm)

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
  (sees : T → T → Prop) [DecidableRel sees] (σ : ℝ → ℝ)

/-! ### One more entry per change of basis for `ε = 0` -/

section Zero

variable (R : ReductionRows dIn d dOut H dh hid)

/-- The extra entries for `ε = 0` without skips, attention blocks and gated blocks: the entry `(i₀,
i₀)` of the square matrices of the rows `rowE` and `rowWrite`. -/
def scaleSkiplessGated (χ : Matrix T d ℝ → Matrix T d ℝ) (i₀ : d) :
    Params.Entry (Arch.attentionGated (d := d) sees σ χ H dh hid) dIn dOut → Prop
  | .inl (x, j) => x = R.rowE i₀ ∧ j = i₀
  | .inr (.inr (.inl ⟨ℓ, p, j⟩)) => p = R.rowWrite ℓ i₀ ∧ j = i₀
  | _ => False

/-- The extra entry for `ε = 0` with identity skips, attention blocks and gated blocks: one entry
of the embedding. -/
def scaleResidualGated (χ : Matrix T d ℝ → Matrix T d ℝ) (i₀ : d) :
    Params.Entry (Arch.attentionGated (d := d) sees σ χ H dh hid) dIn dOut → Prop
  | .inl (x, j) => x = R.rowE i₀ ∧ j = i₀
  | _ => False

open Classical in
/-- **`ε = 0` without skips, attention blocks and gated blocks:** the reduction with one more entry
per change of basis is lossless. -/
theorem isLosslessReductionSameInputs_skiplessGated [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (μ : Measure (Params (Arch.attentionGated (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReductionSameInputs (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 0 μ
      (Finset.univ.filter fun e =>
        insideGated sees σ (rmsNorm 0) R e ∨ basisSkiplessGatedRMS sees σ (rmsNorm 0) R e
          ∨ scaleSkiplessGated sees σ R (rmsNorm 0) i₀ e)
      (fixedValueGated sees σ (rmsNorm 0) R) := by
  filter_upwards [ae_genericGated_chain R μ orthoRows orthoRows_one
    fun F hF => hF.orthoRows] with θ hθ
  -- an orthogonal matrix at every hidden state, as for the other values of `ε`
  let M : Fin (L + 1) → Matrix d d ℝ := Fin.cases (θ.E.submatrix R.rowE id) fun ℓ =>
    (insideWriteGated (R.rowHead ℓ) R.rowValue (chainGated R orthoRows θ ℓ.castSucc * θ.read ℓ)
      (θ.write ℓ)).submatrix (R.rowWrite ℓ) id
  have hM : ∀ ℓ, chainGated R orthoRows θ ℓ = orthoRows (M ℓ) := by
    intro ℓ
    induction ℓ using Fin.cases with
    | zero => rfl
    | succ ℓ => exact chainGated_succ R orthoRows θ ℓ
  have hdet : ∀ ℓ, (orthoRows (M ℓ)).det ≠ 0 := fun ℓ => by rw [← hM]; exact hθ.1 ℓ
  choose Q δ hδ hQ hinv htri using fun ℓ => exists_orthogonal_of_orthoRows (M ℓ) (hdet ℓ)
  -- the scales and signs `a ℓ`, that make the first diagonal entries `1`
  obtain ⟨a, ha, ha0, has⟩ := exists_scales_exv (fun ℓ => (M ℓ * (Q ℓ : Matrix d d ℝ)) i₀ i₀)
    (fun ℓ => first_entry_ne_zero_exv hi₀ (M ℓ) (hdet ℓ) (Q ℓ) (htri ℓ))
    (fun ℓ s => s * δ ℓ.castSucc (insideRowGated (R.rowHead ℓ) R.rowValue (R.rowWrite ℓ i₀)))
    fun ℓ s hs => mul_ne_zero hs (hδ _ _)
  choose G K hG hK hGK hinvK using fun ℓ => exists_smul_orthogonal_exv (Q ℓ) (hQ ℓ) (ha ℓ)
  obtain ⟨θ', hE, -, hw, hin, hev⟩ := exists_cob_insideGated R _ θ hθ G K
    (fun ℓ i => |a ℓ|⁻¹ * a ℓ * δ ℓ i)
    (fun ℓ i => mul_ne_zero (mul_ne_zero (inv_ne_zero (abs_ne_zero.2 (ha ℓ))) (ha ℓ)) (hδ ℓ i))
    fun ℓ => by
      rw [hinvK, hinv, hM, ← Matrix.smul_mul, ← Matrix.diagonal_smul]
      rfl
  refine ⟨θ', fun e he => ?_, inputsDefined_eval_exv rfl 0 θ θ' G K (fun ℓ => |a ℓ|)
    (fun ℓ => abs_pos.2 (ha ℓ)) hK hGK (cobSkip_zero_exv G) (hev 0)⟩
  -- an entry of `M_ℓ G_ℓ` is `a_ℓ` times that of the triangular matrix `M_ℓ Q_ℓ`
  have hMG : ∀ ℓ i j, (M ℓ * (G ℓ : Matrix d d ℝ)) i j
      = a ℓ * (M ℓ * (Q ℓ : Matrix d d ℝ)) i j := by
    intro ℓ i j
    rw [hG, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  rcases (Finset.mem_filter.1 he).2 with h | h | h
  · exact hin e h
  · -- above the diagonal
    rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
    · obtain ⟨i, rfl, hij⟩ := h
      show θ'.E (R.rowE i) j = _
      rw [hE]
      refine (hMG 0 i j).trans ?_
      simp only [htri 0 i j hij, mul_zero, fixedValueGated, R.rowE.injective.eq_iff, hij.ne,
        ite_false]
    · rcases p with _ | _ <;> exact h.elim
    · obtain ⟨i, rfl, hij⟩ := h
      show θ'.write ℓ (R.rowWrite ℓ i) j = _
      rw [hw]
      refine (mul_eq_zero_of_right _ ((hMG ℓ.succ i j).trans
        (mul_eq_zero_of_right _ (htri ℓ.succ i j hij)))).trans ?_
      simp only [fixedValueGated, (R.rowWrite ℓ).injective.eq_iff, hij.ne, ite_false]
    · exact h.elim
  · -- the first diagonal entries
    rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
    · obtain ⟨rfl, rfl⟩ := h
      show θ'.E (R.rowE j) j = _
      rw [hE]
      refine ((hMG 0 j j).trans ha0).trans ?_
      simp only [fixedValueGated, ite_true]
    · exact h.elim
    · obtain ⟨rfl, rfl⟩ := h
      show θ'.write ℓ (R.rowWrite ℓ j) j = _
      rw [hw]
      refine ((congrArg (_ * ·) (hMG ℓ.succ j j)).trans (has ℓ)).trans ?_
      simp only [fixedValueGated, ite_true]
    · exact h.elim

open Classical in
/-- **`ε = 0` with identity skips, attention blocks and gated blocks:** the reduction with one more
entry is lossless. -/
theorem isLosslessReductionSameInputs_residualGated [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (μ : Measure (Params (Arch.attentionGated (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReductionSameInputs (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) 1 μ
      (Finset.univ.filter fun e =>
        insideGated sees σ (rmsNorm 0) R e ∨ basisResidualGatedRMS sees σ (rmsNorm 0) R e
          ∨ scaleResidualGated sees σ R (rmsNorm 0) i₀ e)
      (fixedValueGated sees σ (rmsNorm 0) R) := by
  filter_upwards [ae_genericGated_readout R μ (fun M => orthoRows Mᵀ)
    (by rw [Matrix.transpose_one]; exact orthoRows_one)
    fun F hF => hF.transpose.orthoRows, ae_embedding_entry_exv R.rowE R.colD i₀ μ] with θ hθ hθE
  -- one orthogonal matrix, from the columns `colD` of the readout, and one scale with a sign
  obtain ⟨Q, δ, hδ, hQ, hinv, htri⟩ :=
    exists_orthogonal_of_orthoRows (θ.D.submatrix id R.colD)ᵀ (hθ.1 0)
  have hEQ := mul_orthogonal_apply_ne_zero_exv hδ Q hQ hinv (R.rowE i₀) i₀ hθE
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((θ.E * (Q : Matrix d d ℝ)) (R.rowE i₀) i₀)⁻¹ := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := by rw [ha]; exact inv_ne_zero hEQ
  obtain ⟨G, K, hG, hK, hGK, hinvK⟩ := exists_smul_orthogonal_exv Q hQ ha0
  obtain ⟨θ', hE, hD, -, hin, hev⟩ := exists_cob_insideGated R _ θ hθ (fun _ => G) (fun _ => K)
    (fun _ i => |a|⁻¹ * a * δ i)
    (fun _ i => mul_ne_zero (mul_ne_zero (inv_ne_zero (abs_ne_zero.2 ha0)) ha0) (hδ i))
    fun _ => by
      rw [hinvK, hinv, ← Matrix.smul_mul, ← Matrix.diagonal_smul]
      rfl
  refine ⟨θ', fun e he => ?_, inputsDefined_eval_exv rfl 1 θ θ' (fun _ => G) (fun _ => K)
    (fun _ => |a|) (fun _ => abs_pos.2 ha0) (fun _ => hK) (fun _ => hGK) (cobSkip_one_exv G)
    (hev 1)⟩
  rcases (Finset.mem_filter.1 he).2 with h | h | h
  · exact hin e h
  · -- below the diagonal in the readout: `(Q⁻¹ D)_{ij} = (Dᵀ Q)_{ji} = 0` for `j < i`
    rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
    · exact h.elim
    · rcases p with _ | _ <;> exact h.elim
    · exact h.elim
    · obtain ⟨j, rfl, hij⟩ := h
      show θ'.D i (R.colD j) = _
      have h1 : ((↑Q⁻¹ : Matrix d d ℝ) * θ.D) i (R.colD j) = 0 := by
        have h2 := htri j i hij
        rw [← Matrix.transpose_apply (_ * _), Matrix.transpose_mul,
          Matrix.transpose_transpose] at h2
        rw [coe_inv_of_mem_orthogonalGroup Q hQ]
        exact h2
      rw [hD, hinvK, Matrix.smul_mul, Matrix.smul_apply, h1, smul_zero]
      simp only [fixedValueGated, R.colD.injective.eq_iff, hij.ne, ite_false]
  · -- the entry of the embedding
    rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
    · obtain ⟨rfl, rfl⟩ := h
      show θ'.E (R.rowE j) j = _
      rw [hE, hG, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ha, inv_mul_cancel₀ hEQ]
      simp only [fixedValueGated, ite_true]
    · exact h.elim
    · exact h.elim
    · exact h.elim

/-- The extra entries for `ε = 0` without skips, attention blocks and MLP blocks: the entry `(i₀,
i₀)` of the square matrices of the rows `rowE` and `rowWrite`. -/
def scaleSkiplessMlp (χ : Matrix T d ℝ → Matrix T d ℝ) (i₀ : d) :
    Params.Entry (Arch.attentionMlp (d := d) sees σ χ H dh hid) dIn dOut → Prop
  | .inl (x, j) => x = R.rowE i₀ ∧ j = i₀
  | .inr (.inr (.inl ⟨ℓ, p, j⟩)) => p = R.rowWrite ℓ i₀ ∧ j = i₀
  | _ => False

/-- The extra entry for `ε = 0` with identity skips, attention blocks and MLP blocks: one entry of
the embedding. -/
def scaleResidualMlp (χ : Matrix T d ℝ → Matrix T d ℝ) (i₀ : d) :
    Params.Entry (Arch.attentionMlp (d := d) sees σ χ H dh hid) dIn dOut → Prop
  | .inl (x, j) => x = R.rowE i₀ ∧ j = i₀
  | _ => False

open Classical in
/-- **`ε = 0` without skips, attention blocks and MLP blocks:** the reduction with one more entry
per change of basis is lossless. -/
theorem isLosslessReductionSameInputs_skiplessMlp [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReductionSameInputs (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 0 μ
      (Finset.univ.filter fun e =>
        insideMlp sees σ (rmsNorm 0) R e ∨ basisSkiplessMlpRMS sees σ (rmsNorm 0) R e
          ∨ scaleSkiplessMlp sees σ R (rmsNorm 0) i₀ e)
      (fixedValueMlp sees σ (rmsNorm 0) R) := by
  filter_upwards [ae_genericMlp_chain R μ orthoRows orthoRows_one
    fun F hF => hF.orthoRows] with θ hθ
  -- an orthogonal matrix at every hidden state, as for the other values of `ε`
  let M : Fin (L + 1) → Matrix d d ℝ := Fin.cases (θ.E.submatrix R.rowE id) fun ℓ =>
    (insideWriteMlp (R.rowHead ℓ) (chainMlp R orthoRows θ ℓ.castSucc * θ.read ℓ)
      (θ.write ℓ)).submatrix (R.rowWrite ℓ) id
  have hM : ∀ ℓ, chainMlp R orthoRows θ ℓ = orthoRows (M ℓ) := by
    intro ℓ
    induction ℓ using Fin.cases with
    | zero => rfl
    | succ ℓ => exact chainMlp_succ R orthoRows θ ℓ
  have hdet : ∀ ℓ, (orthoRows (M ℓ)).det ≠ 0 := fun ℓ => by rw [← hM]; exact hθ.1 ℓ
  choose Q δ hδ hQ hinv htri using fun ℓ => exists_orthogonal_of_orthoRows (M ℓ) (hdet ℓ)
  -- the scales and signs `a ℓ`, that make the first diagonal entries `1`
  obtain ⟨a, ha, ha0, has⟩ := exists_scales_exv (fun ℓ => (M ℓ * (Q ℓ : Matrix d d ℝ)) i₀ i₀)
    (fun ℓ => first_entry_ne_zero_exv hi₀ (M ℓ) (hdet ℓ) (Q ℓ) (htri ℓ))
    (fun ℓ s => insideFactorMlp (R.rowHead ℓ) (fun j => s * δ ℓ.castSucc j) (R.rowWrite ℓ i₀))
    fun ℓ s hs => insideFactorMlp_ne_zero _ (fun j => mul_ne_zero hs (hδ _ j)) _
  choose G K hG hK hGK hinvK using fun ℓ => exists_smul_orthogonal_exv (Q ℓ) (hQ ℓ) (ha ℓ)
  obtain ⟨θ', hE, -, hw, hin, hev⟩ := exists_cob_insideMlp R _ θ hθ G K
    (fun ℓ i => |a ℓ|⁻¹ * a ℓ * δ ℓ i)
    (fun ℓ i => mul_ne_zero (mul_ne_zero (inv_ne_zero (abs_ne_zero.2 (ha ℓ))) (ha ℓ)) (hδ ℓ i))
    fun ℓ => by
      rw [hinvK, hinv, hM, ← Matrix.smul_mul, ← Matrix.diagonal_smul]
      rfl
  refine ⟨θ', fun e he => ?_, inputsDefined_eval_exv rfl 0 θ θ' G K (fun ℓ => |a ℓ|)
    (fun ℓ => abs_pos.2 (ha ℓ)) hK hGK (cobSkip_zero_exv G) (hev 0)⟩
  -- an entry of `M_ℓ G_ℓ` is `a_ℓ` times that of the triangular matrix `M_ℓ Q_ℓ`
  have hMG : ∀ ℓ i j, (M ℓ * (G ℓ : Matrix d d ℝ)) i j
      = a ℓ * (M ℓ * (Q ℓ : Matrix d d ℝ)) i j := by
    intro ℓ i j
    rw [hG, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  rcases (Finset.mem_filter.1 he).2 with h | h | h
  · exact hin e h
  · -- above the diagonal
    rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
    · obtain ⟨i, rfl, hij⟩ := h
      show θ'.E (R.rowE i) j = _
      rw [hE]
      refine (hMG 0 i j).trans ?_
      simp only [htri 0 i j hij, mul_zero, fixedValueMlp, R.rowE.injective.eq_iff, hij.ne,
        ite_false]
    · rcases p with _ | _ <;> exact h.elim
    · obtain ⟨i, rfl, hij⟩ := h
      show θ'.write ℓ (R.rowWrite ℓ i) j = _
      rw [hw]
      refine (mul_eq_zero_of_right _ ((hMG ℓ.succ i j).trans
        (mul_eq_zero_of_right _ (htri ℓ.succ i j hij)))).trans ?_
      simp only [fixedValueMlp, (R.rowWrite ℓ).injective.eq_iff, hij.ne, ite_false]
    · exact h.elim
  · -- the first diagonal entries
    rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
    · obtain ⟨rfl, rfl⟩ := h
      show θ'.E (R.rowE j) j = _
      rw [hE]
      refine ((hMG 0 j j).trans ha0).trans ?_
      simp only [fixedValueMlp, ite_true]
    · exact h.elim
    · obtain ⟨rfl, rfl⟩ := h
      show θ'.write ℓ (R.rowWrite ℓ j) j = _
      rw [hw]
      refine ((congrArg (_ * ·) (hMG ℓ.succ j j)).trans (has ℓ)).trans ?_
      simp only [fixedValueMlp, ite_true]
    · exact h.elim

open Classical in
/-- **`ε = 0` with identity skips, attention blocks and MLP blocks:** the reduction with one more
entry is lossless. -/
theorem isLosslessReductionSameInputs_residualMlp [LinearOrder d] {i₀ : d} (hi₀ : ∀ i, i₀ ≤ i)
    (μ : Measure (Params (Arch.attentionMlp (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReductionSameInputs (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) 1 μ
      (Finset.univ.filter fun e =>
        insideMlp sees σ (rmsNorm 0) R e ∨ basisResidualMlpRMS sees σ (rmsNorm 0) R e
          ∨ scaleResidualMlp sees σ R (rmsNorm 0) i₀ e)
      (fixedValueMlp sees σ (rmsNorm 0) R) := by
  filter_upwards [ae_genericMlp_readout R μ (fun M => orthoRows Mᵀ)
    (by rw [Matrix.transpose_one]; exact orthoRows_one)
    fun F hF => hF.transpose.orthoRows, ae_embedding_entry_exv R.rowE R.colD i₀ μ] with θ hθ hθE
  -- one orthogonal matrix, from the columns `colD` of the readout, and one scale with a sign
  obtain ⟨Q, δ, hδ, hQ, hinv, htri⟩ :=
    exists_orthogonal_of_orthoRows (θ.D.submatrix id R.colD)ᵀ (hθ.1 0)
  have hEQ := mul_orthogonal_apply_ne_zero_exv hδ Q hQ hinv (R.rowE i₀) i₀ hθE
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((θ.E * (Q : Matrix d d ℝ)) (R.rowE i₀) i₀)⁻¹ := ⟨_, rfl⟩
  have ha0 : a ≠ 0 := by rw [ha]; exact inv_ne_zero hEQ
  obtain ⟨G, K, hG, hK, hGK, hinvK⟩ := exists_smul_orthogonal_exv Q hQ ha0
  obtain ⟨θ', hE, hD, -, hin, hev⟩ := exists_cob_insideMlp R _ θ hθ (fun _ => G) (fun _ => K)
    (fun _ i => |a|⁻¹ * a * δ i)
    (fun _ i => mul_ne_zero (mul_ne_zero (inv_ne_zero (abs_ne_zero.2 ha0)) ha0) (hδ i))
    fun _ => by
      rw [hinvK, hinv, ← Matrix.smul_mul, ← Matrix.diagonal_smul]
      rfl
  refine ⟨θ', fun e he => ?_, inputsDefined_eval_exv rfl 1 θ θ' (fun _ => G) (fun _ => K)
    (fun _ => |a|) (fun _ => abs_pos.2 ha0) (fun _ => hK) (fun _ => hGK) (cobSkip_one_exv G)
    (hev 1)⟩
  rcases (Finset.mem_filter.1 he).2 with h | h | h
  · exact hin e h
  · -- below the diagonal in the readout: `(Q⁻¹ D)_{ij} = (Dᵀ Q)_{ji} = 0` for `j < i`
    rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
    · exact h.elim
    · rcases p with _ | _ <;> exact h.elim
    · exact h.elim
    · obtain ⟨j, rfl, hij⟩ := h
      show θ'.D i (R.colD j) = _
      have h1 : ((↑Q⁻¹ : Matrix d d ℝ) * θ.D) i (R.colD j) = 0 := by
        have h2 := htri j i hij
        rw [← Matrix.transpose_apply (_ * _), Matrix.transpose_mul,
          Matrix.transpose_transpose] at h2
        rw [coe_inv_of_mem_orthogonalGroup Q hQ]
        exact h2
      rw [hD, hinvK, Matrix.smul_mul, Matrix.smul_apply, h1, smul_zero]
      simp only [fixedValueMlp, R.colD.injective.eq_iff, hij.ne, ite_false]
  · -- the entry of the embedding
    rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
    · obtain ⟨rfl, rfl⟩ := h
      show θ'.E (R.rowE j) j = _
      rw [hE, hG, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ha, inv_mul_cancel₀ hEQ]
      simp only [fixedValueMlp, ite_true]
    · exact h.elim
    · exact h.elim
    · exact h.elim

/-- The number of fixed entries for `ε = 0` without skips: `L + 1` more. -/
theorem card_fixedSkiplessGatedZero [LinearOrder d] (i₀ : d) (χ : Matrix T d ℝ → Matrix T d ℝ) :
    Nat.card {e // insideGated sees σ χ R e ∨ basisSkiplessGatedRMS sees σ χ R e
        ∨ scaleSkiplessGated sees σ R χ i₀ e}
      = (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
        + ∑ ℓ, (Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ)) := by
  have h1 : Nat.card {e // scaleSkiplessGated sees σ R χ i₀ e} = L + 1 := by
    -- the entry of `E`, and one for every write
    have e : Option (Fin L) ≃ {e // scaleSkiplessGated sees σ R χ i₀ e} := by
      refine Equiv.ofBijective (fun o => o.elim ⟨.inl (R.rowE i₀, i₀), rfl, rfl⟩
        fun ℓ => ⟨.inr (.inr (.inl ⟨ℓ, R.rowWrite ℓ i₀, i₀⟩)), rfl, rfl⟩) ⟨?_, ?_⟩
      · -- the entry tells the block of the write
        intro o o' he
        have h2 := congrArg (fun e => match e.1 with
          | .inr (.inr (.inl ⟨ℓ, _⟩)) => some ℓ
          | _ => none) he
        rcases o with _ | ℓ <;> rcases o' with _ | ℓ' <;> exact h2
      · rintro ⟨⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩, hp⟩
        · obtain ⟨rfl, rfl⟩ := hp
          exact ⟨none, rfl⟩
        · exact hp.elim
        · obtain ⟨rfl, rfl⟩ := hp
          exact ⟨some ℓ, rfl⟩
        · exact hp.elim
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  rw [card_or_exv, card_fixedSkiplessGatedRMS, h1]
  · ring
  · -- the extra entries are on the diagonal
    rintro (⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩) hs
    · obtain ⟨rfl, rfl⟩ := hs
      rintro (h | ⟨i, h, hij⟩)
      · exact h
      · exact hij.ne (R.rowE.injective h).symm
    · exact hs.elim
    · obtain ⟨rfl, rfl⟩ := hs
      rintro (h | ⟨i, h, hij⟩)
      · exact h
      · exact hij.ne ((R.rowWrite ℓ).injective h).symm
    · exact hs.elim

/-- The number of fixed entries for `ε = 0` with identity skips: one more. -/
theorem card_fixedResidualGatedZero [LinearOrder d] (i₀ : d) (χ : Matrix T d ℝ → Matrix T d ℝ) :
    Nat.card {e // insideGated sees σ χ R e ∨ basisResidualGatedRMS sees σ χ R e
        ∨ scaleResidualGated sees σ R χ i₀ e}
      = Fintype.card d * (Fintype.card d - 1) / 2 + 1
        + ∑ ℓ, (Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) + Fintype.card (hid ℓ)) := by
  have h1 : Nat.card {e // scaleResidualGated sees σ R χ i₀ e} = 1 := by
    have : Unique {e // scaleResidualGated sees σ R χ i₀ e} :=
      { default := ⟨.inl (R.rowE i₀, i₀), rfl, rfl⟩
        uniq := by
          rintro ⟨⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩, hp⟩
          · obtain ⟨rfl, rfl⟩ := hp
            rfl
          · exact hp.elim
          · exact hp.elim
          · exact hp.elim }
    exact Nat.card_unique
  rw [card_or_exv, card_fixedResidualGatedRMS, h1]
  · ring
  · -- the other entries are in the reads and in the readout
    rintro (⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩) hs
    · rintro (h | h) <;> exact h
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim

/-- The number of fixed entries for `ε = 0` without skips: `L + 1` more. -/
theorem card_fixedSkiplessMlpZero [LinearOrder d] (i₀ : d) (χ : Matrix T d ℝ → Matrix T d ℝ) :
    Nat.card {e // insideMlp sees σ χ R e ∨ basisSkiplessMlpRMS sees σ χ R e
        ∨ scaleSkiplessMlp sees σ R χ i₀ e}
      = (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
        + ∑ ℓ, Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) := by
  have h1 : Nat.card {e // scaleSkiplessMlp sees σ R χ i₀ e} = L + 1 := by
    -- the entry of `E`, and one for every write
    have e : Option (Fin L) ≃ {e // scaleSkiplessMlp sees σ R χ i₀ e} := by
      refine Equiv.ofBijective (fun o => o.elim ⟨.inl (R.rowE i₀, i₀), rfl, rfl⟩
        fun ℓ => ⟨.inr (.inr (.inl ⟨ℓ, R.rowWrite ℓ i₀, i₀⟩)), rfl, rfl⟩) ⟨?_, ?_⟩
      · -- the entry tells the block of the write
        intro o o' he
        have h2 := congrArg (fun e => match e.1 with
          | .inr (.inr (.inl ⟨ℓ, _⟩)) => some ℓ
          | _ => none) he
        rcases o with _ | ℓ <;> rcases o' with _ | ℓ' <;> exact h2
      · rintro ⟨⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩, hp⟩
        · obtain ⟨rfl, rfl⟩ := hp
          exact ⟨none, rfl⟩
        · exact hp.elim
        · obtain ⟨rfl, rfl⟩ := hp
          exact ⟨some ℓ, rfl⟩
        · exact hp.elim
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  rw [card_or_exv, card_fixedSkiplessMlpRMS, h1]
  · ring
  · -- the extra entries are on the diagonal
    rintro (⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩) hs
    · obtain ⟨rfl, rfl⟩ := hs
      rintro (h | ⟨i, h, hij⟩)
      · exact h
      · exact hij.ne (R.rowE.injective h).symm
    · exact hs.elim
    · obtain ⟨rfl, rfl⟩ := hs
      rintro (h | ⟨i, h, hij⟩)
      · exact h
      · exact hij.ne ((R.rowWrite ℓ).injective h).symm
    · exact hs.elim

/-- The number of fixed entries for `ε = 0` with identity skips: one more. -/
theorem card_fixedResidualMlpZero [LinearOrder d] (i₀ : d) (χ : Matrix T d ℝ → Matrix T d ℝ) :
    Nat.card {e // insideMlp sees σ χ R e ∨ basisResidualMlpRMS sees σ χ R e
        ∨ scaleResidualMlp sees σ R χ i₀ e}
      = Fintype.card d * (Fintype.card d - 1) / 2 + 1
        + ∑ ℓ, Fintype.card (H ℓ) * (2 * Fintype.card (dh ℓ) ^ 2) := by
  have h1 : Nat.card {e // scaleResidualMlp sees σ R χ i₀ e} = 1 := by
    have : Unique {e // scaleResidualMlp sees σ R χ i₀ e} :=
      { default := ⟨.inl (R.rowE i₀, i₀), rfl, rfl⟩
        uniq := by
          rintro ⟨⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩, hp⟩
          · obtain ⟨rfl, rfl⟩ := hp
            rfl
          · exact hp.elim
          · exact hp.elim
          · exact hp.elim }
    exact Nat.card_unique
  rw [card_or_exv, card_fixedResidualMlpRMS, h1]
  · ring
  · -- the other entries are in the reads and in the readout
    rintro (⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩) hs
    · rintro (h | h) <;> exact h
    · exact hs.elim
    · exact hs.elim
    · exact hs.elim

end Zero

/-! ### Rotary embeddings: one head -/

section Rotary

variable {pl : Type*} [Fintype pl] [DecidableEq pl]

/-- The matrix that multiplies the plane `c` of the coordinates `(c, 0), (c, 1)` of a head by the
complex number `a c + i b c`, on rows. -/
def planeMatrix (a b : pl → ℝ) : Matrix (pl × Fin 2) (pl × Fin 2) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then
    (if p.2 = q.2 then a p.1 else if p.2 = 0 then b p.1 else -b p.1) else 0

/-- The product of two such matrices is that of the complex numbers. -/
private theorem planeMatrix_mul_exv (a b a' b' : pl → ℝ) :
    planeMatrix a b * planeMatrix a' b'
      = planeMatrix (fun c => a c * a' c - b c * b' c) fun c => a c * b' c + b c * a' c := by
  ext ⟨c, i⟩ ⟨c', j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c]
  · by_cases hc : c = c'
    · subst hc
      fin_cases i <;> fin_cases j <;> simp [planeMatrix, Fin.sum_univ_two] <;> ring
    · simp [planeMatrix, hc]
  · intro c'' _ hc
    simp [planeMatrix, Ne.symm hc]
  · exact fun h => absurd (Finset.mem_univ c) h

omit [Fintype pl] in
/-- The number `1` in every plane is the identity. -/
private theorem planeMatrix_one_exv : planeMatrix (fun _ : pl => 1) (fun _ => 0) = 1 := by
  ext ⟨c, i⟩ ⟨c', j⟩
  by_cases hc : c = c'
  · subst hc
    fin_cases i <;> fin_cases j <;> simp [planeMatrix]
  · simp [planeMatrix, hc]

omit [Fintype pl] in
/-- The transpose is the matrix of the complex conjugates. -/
private theorem planeMatrix_transpose_exv (a b : pl → ℝ) :
    (planeMatrix a b)ᵀ = planeMatrix a fun c => -b c := by
  ext ⟨c, i⟩ ⟨c', j⟩
  by_cases hc : c = c'
  · subst hc
    fin_cases i <;> fin_cases j <;> simp [planeMatrix, Matrix.transpose_apply]
  · simp [planeMatrix, Matrix.transpose_apply, hc, Ne.symm hc]

/-- Two such matrices commute. -/
private theorem commute_planeMatrix_exv (a b a' b' : pl → ℝ) :
    Commute (planeMatrix a b) (planeMatrix a' b') := by
  show _ * _ = _ * _
  rw [planeMatrix_mul_exv, planeMatrix_mul_exv]
  congr 1 <;> funext c <;> ring

omit [Fintype d] in
/-- **Rotary embeddings, the queries and keys of one head:** let the kernel `Rot` commute with the
matrices that multiply every plane by a complex number. If in the row `j₀` of `W_Q` no plane has
two zero entries, there are `W_Q'` and `W_K'` with the same scores `h W_Q Rot W_Kᵀ hᵀ`, for every
pair of positions, whose queries have the row `(1, 0, …, 1, 0)` at `j₀`. -/
theorem exists_queries_first_row {n : Type*} (Rot : n → Matrix (pl × Fin 2) (pl × Fin 2) ℝ)
    (hRot : ∀ m a b, planeMatrix a b * Rot m = Rot m * planeMatrix a b)
    (WQ WK : Matrix d (pl × Fin 2) ℝ) (j₀ : d)
    (h0 : ∀ c, WQ j₀ (c, 0) ≠ 0 ∨ WQ j₀ (c, 1) ≠ 0) :
    ∃ WQ' WK' : Matrix d (pl × Fin 2) ℝ, (∀ m, WQ' * Rot m * WK'ᵀ = WQ * Rot m * WKᵀ) ∧
      ∀ c, WQ' j₀ (c, 0) = 1 ∧ WQ' j₀ (c, 1) = 0 := by
  -- the row `j₀` holds the complex numbers `z_c = x_c + i y_c`; multiply them by `z_c⁻¹`
  let x : pl → ℝ := fun c => WQ j₀ (c, 0)
  let y : pl → ℝ := fun c => WQ j₀ (c, 1)
  have hn : ∀ c, x c * x c + y c * y c ≠ 0 := by
    intro c h
    have h1 : x c = 0 := by nlinarith [mul_self_nonneg (x c), mul_self_nonneg (y c)]
    have h2 : y c = 0 := by nlinarith [mul_self_nonneg (x c), mul_self_nonneg (y c)]
    exact (h0 c).elim (fun h => h h1) fun h => h h2
  let a : pl → ℝ := fun c => x c / (x c * x c + y c * y c)
  let b : pl → ℝ := fun c => -y c / (x c * x c + y c * y c)
  have h1 : ∀ c, x c * a c - y c * b c = 1 := by
    intro c
    rw [← div_self (hn c)]
    show x c * (x c / _) - y c * (-y c / _) = _
    ring
  have h2 : ∀ c, x c * b c + y c * a c = 0 := by
    intro c
    show x c * (-y c / _) + y c * (x c / _) = 0
    ring
  have hinv : planeMatrix a b * planeMatrix x y = 1 := by
    rw [planeMatrix_mul_exv, ← planeMatrix_one_exv]
    congr 1 <;> funext c
    · linarith [h1 c]
    · linarith [h2 c]
  refine ⟨WQ * planeMatrix a b, WK * (planeMatrix x y)ᵀ, fun m => ?_, fun c => ?_⟩
  · -- `W_Q K Rot K⁻¹ W_Kᵀ = W_Q Rot W_Kᵀ`, since `K` commutes with `Rot`
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc WQ, hRot,
      ← Matrix.mul_assoc WQ, Matrix.mul_assoc (WQ * Rot m), ← Matrix.mul_assoc (planeMatrix a b),
      hinv, Matrix.one_mul]
  · -- the row `j₀` of `W_Q K`
    have hrow : ∀ i, (WQ * planeMatrix a b) j₀ (c, i)
        = x c * planeMatrix a b (c, 0) (c, i) + y c * planeMatrix a b (c, 1) (c, i) := by
      intro i
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single c]
      · rw [Fin.sum_univ_two]
      · intro c' _ hc'
        simp [planeMatrix, hc']
      · exact fun h => absurd (Finset.mem_univ c) h
    constructor
    · rw [hrow, ← h1 c]
      simp [planeMatrix, sub_eq_add_neg]
    · rw [hrow, ← h2 c]
      simp [planeMatrix]

omit [Fintype T] in
/-- The kernel of rotary embeddings, `R^{pos t} (R^{pos s})ᵀ` for a matrix `R` that rotates every
plane, commutes with the matrices that multiply every plane by a complex number. -/
theorem planeMatrix_mul_rotKernel (co si : pl → ℝ) (pos : T → ℕ) (t s : T) (a b : pl → ℝ) :
    planeMatrix a b * rotKernel (planeMatrix co si) pos t s
      = rotKernel (planeMatrix co si) pos t s * planeMatrix a b := by
  -- the two matrices of the kernel are powers of such matrices
  have h1 := (commute_planeMatrix_exv a b co si).pow_right (pos t)
  have h2 := (commute_planeMatrix_exv a b co fun c => -si c).pow_right (pos s)
  rw [← planeMatrix_transpose_exv, ← Matrix.transpose_pow] at h2
  exact h1.mul_right h2

omit [Fintype d] [DecidableEq pl] in
/-- The number of entries fixed in the queries and values of a head with rotary embeddings:
`d_h² + d_h`. -/
theorem card_fixed_rotary (rowHead : pl × Fin 2 ↪ d) (j₀ : d) :
    Nat.card {e : d × ((pl × Fin 2) ⊕ (pl × Fin 2)) //
        (∃ k, e = (j₀, Sum.inl k)) ∨ ∃ k k', e = (rowHead k', Sum.inr k)}
      = Fintype.card (pl × Fin 2) ^ 2 + Fintype.card (pl × Fin 2) := by
  have e : (pl × Fin 2) ⊕ ((pl × Fin 2) × (pl × Fin 2)) ≃ {e : d × ((pl × Fin 2) ⊕ (pl × Fin 2)) //
      (∃ k, e = (j₀, Sum.inl k)) ∨ ∃ k k', e = (rowHead k', Sum.inr k)} := by
    refine Equiv.ofBijective (Sum.elim (fun k => ⟨(j₀, .inl k), .inl ⟨k, rfl⟩⟩)
      fun k => ⟨(rowHead k.2, .inr k.1), .inr ⟨k.1, k.2, rfl⟩⟩) ⟨?_, ?_⟩
    · rintro (k | ⟨k, k'⟩) (l | ⟨l, l'⟩) he <;> simp_all
    · rintro ⟨_, ⟨k, rfl⟩ | ⟨k, k', rfl⟩⟩
      · exact ⟨.inl k, rfl⟩
      · exact ⟨.inr (k, k'), rfl⟩
  rw [← Nat.card_congr e, Nat.card_sum, Nat.card_prod (pl × Fin 2) (pl × Fin 2),
    Nat.card_eq_fintype_card (α := pl × Fin 2), sq, add_comm]

end Rotary

end Skips
