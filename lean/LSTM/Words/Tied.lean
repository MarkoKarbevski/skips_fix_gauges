import LSTM.Words.SkipNetwork

/-!
# Tied weights

Paper, Appendix C.4: "In a language model with *tied weights* the readout is `D = Eᵀ`, so
`y = χ(h_L) Eᵀ`, or `y = χ(h_L) Eᵀ + b_D` with a bias, and the table is counted once."
**Proposition 9** (Tied weights): "Let a network of Proposition 8 have tied weights and end with a
softmax. If the vocabulary is large enough, then for almost all weights its flat directions are
those of Proposition 8 that satisfy `Ḋ = Ėᵀ`."

Here the layers before the readout are abstract `Block`s with the properties of Theorem 1.

* `tie`: the weights of the network with a readout of its own that has the value `Eᵀ`.
* `tiedFam`: the network with tied weights and a softmax at the end.
* `exists_ae_funDimWords_tied`: the count if the first layer has no skip. The changes of basis are
  those of the later free segments and one affine map of the word vectors; the matrix of this map is
  given by the change of basis `Z_L` of the last hidden state, "`Z_0 = -Z_Lᵀ`", and its row is free
  without normalization and zero under pre-RMSNorm.
* `exists_ae_funDimWords_tied_identity`: the count if all layers have identity skips and the readout
  has a bias. "With identity skips all `Z_ℓ` are equal to one matrix `Z = -Zᵀ`."
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent LinearHybrid WordNetwork
open scoped Matrix.Norms.Elementwise

variable {d β V : Type} [Fintype d] [DecidableEq d] [Fintype β] [Fintype V] {L : ℕ}

/-- **Tied weights:** the weights `((E, w), B)`, with a bias `B` in the rows `β`, belong to the
network with the readout `D = Eᵀ` and the same bias. -/
def tie {W : Type} (θ : ReadParams (Matrix V d ℝ × W) β V) :
    ReadParams (Matrix V d ℝ × W) (d ⊕ β) V :=
  (θ.1, Matrix.of (Sum.elim θ.1.1ᵀ θ.2))

/-- **A network with tied weights and a softmax at the end.** Here `H` is what the readout reads. -/
noncomputable def tiedFam {W T : Type} (β : Type) [Fintype β]
    (H : Matrix V d ℝ × W → Matrix T V ℝ → Matrix T d ℝ)
    (θ : ReadParams (Matrix V d ℝ × W) β V) (x : Matrix T V ℝ) : Matrix T V ℝ :=
  softmaxReadFam β H (tie θ) x

namespace WordNetwork

/-! ### Almost all weights, and the softmax -/

/-- What holds at almost all points of a space holds at almost all points of a larger one, for their
images under a linear map that is onto. -/
theorem ae_comp_of_surjective {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] (l : X →ₗ[ℝ] Y)
    (hl : Function.Surjective l) (μ : Measure X) [μ.IsAddHaarMeasure] {p : Y → Prop}
    (h : ∀ (ν : Measure Y) [ν.IsAddHaarMeasure], ∀ᵐ y ∂ν, p y) : ∀ᵐ x ∂μ, p (l x) := by
  have : ProperSpace X := FiniteDimensional.proper ℝ _
  have : ProperSpace Y := FiniteDimensional.proper ℝ _
  -- the exceptional set lies in a measurable null set, whose preimage is null
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (h Measure.addHaar))
  have h1 := (ae_comp_linearMap_mem_iff l μ Measure.addHaar hl hN.compl).2
    (compl_mem_ae_iff.2 hN0)
  refine h1.mono fun θ hθ => ?_
  by_contra hn
  exact hθ (hsub hn)

/-- The softmax of a differentiable function is differentiable. -/
theorem differentiableAt_softmaxRows {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {T O : Type} [Fintype T] [Fintype O] {F : P → Matrix T O ℝ} {θ : P}
    (hF : DifferentiableAt ℝ F θ) : DifferentiableAt ℝ (fun θ => Skips.softmaxRows (F θ)) θ := by
  have hF1 : ∀ t j, DifferentiableAt ℝ (fun θ => F θ t j) θ := fun t j =>
    differentiableAt_pi.1 (differentiableAt_pi.1 hF t) j
  refine differentiableAt_pi.2 fun t => differentiableAt_pi.2 fun j => ?_
  have h1 : DifferentiableAt ℝ (fun θ => ∑ k, Real.exp (F θ t k)) θ :=
    DifferentiableAt.fun_sum fun k _ => (hF1 t k).exp
  have h2 : (∑ k, Real.exp (F θ t k)) ≠ 0 :=
    (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨j, Finset.mem_univ j⟩).ne'
  have h3 := (hF1 t j).exp.fun_mul (h1.fun_inv h2)
  simp only [← div_eq_mul_inv] at h3
  exact h3

/-- **The softmax stands still** exactly if all entries of a row move by the same number. -/
theorem fderiv_softmax_eq_zero_iff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {T O : Type} [Fintype T] [Fintype O] {F : P → Matrix T O ℝ} {θ : P}
    (hF : DifferentiableAt ℝ F θ) (η : P) :
    fderiv ℝ (fun θ => Skips.softmaxRows (F θ)) θ η = 0
      ↔ ∃ s : T → ℝ, fderiv ℝ F θ η = Matrix.of fun t _ => s t := by
  classical
  have hpos : ∀ (_ : O) (f : O → ℝ), 0 < ∑ k, Real.exp (f k) := fun j f =>
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
  have hS := differentiableAt_softmaxRows hF
  -- the derivatives along the line through `θ` along `η`
  have h1 := hasDerivAt_comp_line hF η
  have h2 := hasDerivAt_comp_line hS η
  have h3 : ∀ t j, HasDerivAt (fun s : ℝ => F (θ + s • η) t j) (fderiv ℝ F θ η t j) 0 :=
    fun t j => hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 t) j
  have h0 : θ + (0 : ℝ) • η = θ := by rw [zero_smul, add_zero]
  have h4 : ∀ t j, fderiv ℝ (fun θ => Skips.softmaxRows (F θ)) θ η t j
      = (Real.exp (F θ t j) * fderiv ℝ F θ η t j * (∑ k, Real.exp (F θ t k))
        - Real.exp (F θ t j) * ∑ k, Real.exp (F θ t k) * fderiv ℝ F θ η t k)
          / (∑ k, Real.exp (F θ t k)) ^ 2 := by
    intro t j
    have h5 : HasDerivAt (fun s : ℝ => Real.exp (F (θ + s • η) t j)
        / ∑ k, Real.exp (F (θ + s • η) t k)) _ 0 :=
      (h3 t j).exp.fun_div (HasDerivAt.fun_sum fun k _ => (h3 t k).exp) (hpos j _).ne'
    have h6 := (hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 t) j).unique h5
    rw [h0] at h6
    exact h6
  constructor
  · -- `ż_j = ∑ p_k ż_k` for all `j`
    intro h
    refine ⟨fun t => (∑ k, Real.exp (F θ t k) * fderiv ℝ F θ η t k) / ∑ k, Real.exp (F θ t k),
      Matrix.ext fun t j => ?_⟩
    have h5 := h4 t j
    rw [h] at h5
    have hp := (hpos j (F θ t)).ne'
    have h6 := (div_eq_zero_iff.1 h5.symm).resolve_right (pow_ne_zero 2 hp)
    rw [mul_assoc, ← mul_sub] at h6
    have h7 := (mul_eq_zero.1 h6).resolve_left (Real.exp_pos _).ne'
    show fderiv ℝ F θ η t j = (∑ k, Real.exp (F θ t k) * fderiv ℝ F θ η t k)
      / ∑ k, Real.exp (F θ t k)
    rw [eq_div_iff hp]
    exact sub_eq_zero.1 h7
  · rintro ⟨s, hs⟩
    refine Matrix.ext fun t j => ?_
    rw [h4 t j, hs]
    simp only [Matrix.of_apply, ← Finset.sum_mul]
    rw [Matrix.zero_apply, mul_assoc, mul_comm (s t), sub_self, zero_div]

/-- **The directions that are flat on all sequences of words** for the network with a softmax. -/
noncomputable def softFlat (β : Type) [Fintype β] {n : ℕ} (b : Fin n → Block d) (χ : Normalization)
    (T : ℕ) {V O : Type} [Fintype V] [DecidableEq V] [Fintype O]
    (θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O) :
    Submodule ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O) :=
  LinearMap.ker (fderiv ℝ (onWords (softmaxReadFam β (wordRead b χ T))) θ).toLinearMap

omit [DecidableEq d] in
/-- A direction is flat for the network with a softmax if on every sequence of words all outputs of
a token move by the same number. -/
theorem mem_softFlat {n : ℕ} {b : Fin n → Block d} {V O : Type} [Fintype V] [DecidableEq V]
    [Fintype O]
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos) (T : ℕ)
    (θ η : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O) :
    η ∈ softFlat β b χ T θ ↔ ∀ c : Fin T → V, ∃ s : Fin T → ℝ,
      fderiv ℝ (fun θ => readFam β (wordRead b χ T) θ (Skips.oneHot c)) θ η
        = Matrix.of fun t _ => s t := by
  have hd : ∀ c : Fin T → V, DifferentiableAt ℝ
      (fun θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O =>
        readFam β (wordRead b χ T) θ (Skips.oneHot c)) θ := fun c =>
    (analyticOnNhd_readFam hb hχ T (Skips.oneHot c) θ (Set.mem_univ _)).differentiableAt
  have h1 : fderiv ℝ (onWords (softmaxReadFam β (wordRead b χ T))) θ
      = ContinuousLinearMap.pi fun c =>
        fderiv ℝ (fun θ => softmaxReadFam β (wordRead b χ T) θ (Skips.oneHot c)) θ :=
    fderiv_pi fun c => differentiableAt_softmaxRows (hd c)
  have h2 : η ∈ softFlat β b χ T θ ↔
      fderiv ℝ (onWords (softmaxReadFam β (wordRead b χ T))) θ η = 0 := LinearMap.mem_ker
  rw [h2, h1]
  exact funext_iff.trans (forall_congr' fun c => fderiv_softmax_eq_zero_iff (hd c) η)

/-! ### Tied weights as a linear map, and parts of the vocabulary -/

/-- `tie` as a linear map. -/
def tieL {W : Type} [AddCommGroup W] [Module ℝ W] (V β : Type) :
    (Matrix V d ℝ × W) × Matrix β V ℝ →ₗ[ℝ] (Matrix V d ℝ × W) × Matrix (d ⊕ β) V ℝ where
  toFun θ := (θ.1, Matrix.of (Sum.elim θ.1.1ᵀ θ.2))
  map_add' θ θ' := Prod.ext rfl (funext fun i => by cases i <;> rfl)
  map_smul' c θ := Prod.ext rfl (funext fun i => by cases i <;> rfl)

/-- **A part of the vocabulary:** the words with the property `p` are read, the others are the
outputs, with their word vectors as the columns of a readout. -/
def partL {W : Type} [AddCommGroup W] [Module ℝ W] {V : Type} (β : Type) (p : V → Prop) :
    (Matrix V d ℝ × W) × Matrix β V ℝ →ₗ[ℝ]
      (Matrix {v // p v} d ℝ × W) × Matrix (d ⊕ β) {v // ¬ p v} ℝ where
  toFun θ := ((θ.1.1.submatrix Subtype.val id, θ.1.2),
    (Matrix.of (Sum.elim θ.1.1ᵀ θ.2)).submatrix id Subtype.val)
  map_add' θ θ' := Prod.ext rfl (funext fun i => by cases i <;> rfl)
  map_smul' c θ := Prod.ext rfl (funext fun i => by cases i <;> rfl)

omit [DecidableEq d] in
/-- **The flat directions of the network with tied weights** are those that `tie` maps to flat
directions of the network with a readout of its own. -/
theorem mem_ker_tiedFam {n : ℕ} {b : Fin n → Block d} [DecidableEq V]
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos) (T : ℕ)
    (θ x : ReadParams (Matrix V d ℝ × BlockWts b) β V) :
    x ∈ LinearMap.ker (fderiv ℝ (onWords (tiedFam β (wordRead b χ T))) θ).toLinearMap
      ↔ tie x ∈ softFlat β b χ T (tie θ) := by
  let l : ReadParams (Matrix V d ℝ × BlockWts b) β V →L[ℝ]
      ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) V :=
    LinearMap.toContinuousLinearMap (tieL (W := BlockWts b) V β)
  have hd : DifferentiableAt ℝ (onWords (softmaxReadFam β (wordRead b χ T)) :
      ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) V → _) (l θ) :=
    differentiableAt_pi.2 fun c => differentiableAt_softmaxRows
      (analyticOnNhd_readFam hb hχ T (Skips.oneHot c) (l θ) (Set.mem_univ _)).differentiableAt
  have h1 := DFunLike.congr_fun (hd.hasFDerivAt.comp θ l.hasFDerivAt).fderiv x
  rw [softFlat, LinearMap.mem_ker, LinearMap.mem_ker]
  exact Eq.congr_left h1

omit [DecidableEq d] in
/-- **Reading only some words:** a flat direction gives a flat direction of the network that reads
only the words with the property `p` and has the other words as its outputs. -/
theorem partL_mem_softFlat {n : ℕ} {b : Fin n → Block d} [DecidableEq V]
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos) (T : ℕ) (p : V → Prop) [DecidablePred p]
    (θ x : ReadParams (Matrix V d ℝ × BlockWts b) β V)
    (hx : tie x ∈ softFlat β b χ T (tie θ)) :
    (partL β p x : ReadParams (Matrix {v // p v} d ℝ × BlockWts b) (d ⊕ β) {v // ¬ p v})
      ∈ softFlat β b χ T (partL β p θ) := by
  let l : ReadParams (Matrix V d ℝ × BlockWts b) β V →ₗ[ℝ]
    ReadParams (Matrix {v // p v} d ℝ × BlockWts b) (d ⊕ β) {v // ¬ p v} := partL β p
  refine (mem_softFlat hb hχ T (l θ) (l x)).2 fun c => ?_
  obtain ⟨s, hs⟩ := (mem_softFlat hb hχ T (tie θ) (tie x)).1 hx fun t => (c t).1
  refine ⟨s, ?_⟩
  -- the outputs on the line through the weights are some columns of those of the whole network
  have h1 := hasDerivAt_comp_line
    (F := fun θ => readFam β (wordRead b χ T) θ (Skips.oneHot c))
    ((analyticOnNhd_readFam hb hχ T (Skips.oneHot c)) (l θ) (Set.mem_univ _)).differentiableAt (l x)
  have h2 := (hasDerivAt_comp_line
    (F := fun θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) V =>
      readFam β (wordRead b χ T) θ (Skips.oneHot fun t => (c t).1))
    ((analyticOnNhd_readFam hb hχ T _) (tie θ) (Set.mem_univ _)).differentiableAt
    (tie x)).congr_deriv hs
  have h3 : HasDerivAt (fun r : ℝ => (readFam β (wordRead b χ T) (tie θ + r • tie x)
      (Skips.oneHot fun t => (c t).1)).submatrix id (Subtype.val : {v // ¬ p v} → V))
      (Matrix.of fun t _ => s t) 0 :=
    hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun o =>
      hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 t) o.1
  refine h1.unique (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_))
  have e1 : l θ + r • l x = l (θ + r • x) := by rw [map_add, map_smul]
  have e2 : tie θ + r • tie x = tie (θ + r • x) :=
    ((tieL (W := BlockWts b) V β).map_add _ _ |>.trans
      (congrArg (tieL (W := BlockWts b) V β θ + ·) ((tieL V β).map_smul r x))).symm
  -- the same at one point of the line
  have e3 : ∀ ψ : ReadParams (Matrix V d ℝ × BlockWts b) β V,
      readFam β (wordRead b χ T) (l ψ) (Skips.oneHot c) = (readFam β (wordRead b χ T) (tie ψ)
        (Skips.oneHot fun t => (c t).1)).submatrix id (Subtype.val : {v // ¬ p v} → V) := by
    intro ψ
    have e4 : (Skips.oneHot c * (l ψ).1.1 : Matrix (Fin T) d ℝ)
        = Skips.oneHot (fun t => (c t).1) * (tie ψ).1.1 := by
      rw [oneHot_mul, oneHot_mul]
      rfl
    exact congrArg (fun u => withOnes β (χ.map (hidden b T ψ.1.2 u (Fin.last n))) * (l ψ).2) e4
  exact (congrArg (fun ψ => readFam β (wordRead b χ T) ψ (Skips.oneHot c)) e1).trans
    ((e3 _).trans (congrArg (fun ψ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) V =>
      (readFam β (wordRead b χ T) ψ (Skips.oneHot fun t => (c t).1)).submatrix id
        (Subtype.val : {v // ¬ p v} → V)) e2.symm))

/-! ### The motion of a table under a normalization -/

omit [DecidableEq d] in
/-- The derivative of a normalization acts row by row. -/
theorem fderiv_map_submatrix {U W : Type} [Fintype U] [Fintype W] {χ : Normalization} (hχ : χ.Pos)
    (E E' : Matrix U d ℝ) (c : W → U) :
    fderiv ℝ (χ.map : Matrix W d ℝ → Matrix W d ℝ) (E.submatrix c id) (E'.submatrix c id)
      = (fderiv ℝ (χ.map : Matrix U d ℝ → Matrix U d ℝ) E E').submatrix c id := by
  have h1 := hasDerivAt_comp_line (F := (χ.map : Matrix U d ℝ → Matrix U d ℝ))
    ((Normalization.analyticOnNhd_map hχ) E (Set.mem_univ _)).differentiableAt E'
  have h2 := hasDerivAt_comp_line (F := (χ.map : Matrix W d ℝ → Matrix W d ℝ))
    ((Normalization.analyticOnNhd_map hχ) (E.submatrix c id) (Set.mem_univ _)).differentiableAt
    (E'.submatrix c id)
  have h3 : HasDerivAt (fun s : ℝ => (χ.map (E + s • E')).submatrix c id)
      ((fderiv ℝ (χ.map : Matrix U d ℝ → Matrix U d ℝ) E E').submatrix c id) 0 :=
    hasDerivAt_pi.2 fun t => hasDerivAt_pi.1 h1 (c t)
  exact h2.unique (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
    map_submatrix χ (E + s • E') c))

/-- `(Z, u) ↦ (-Zᵀ, u)`: the affine map of the word vectors that a change of basis `Z` of the last
hidden state and a column `u` in all columns of the readout belong to. -/
def negT : (Matrix d d ℝ × (d → ℝ)) →ₗ[ℝ] (Matrix d d ℝ × (d → ℝ)) where
  toFun p := (-p.1ᵀ, p.2)
  map_add' p q := Prod.ext (by
    show -(p.1 + q.1)ᵀ = -p.1ᵀ + -q.1ᵀ
    rw [Matrix.transpose_add, neg_add]) rfl
  map_smul' c p := Prod.ext (by
    show -(c • p.1)ᵀ = c • -p.1ᵀ
    rw [Matrix.transpose_smul, smul_neg]) rfl

/-- **The two formulas for the word vectors:** the difference between the motion of `χ₁(E)` when
`E` moves as a readout, by `-E Zᵀ + u`, and the motion `χ₁(E) Z_0 + a_0`. -/
noncomputable def bothL (χ₁ : Normalization) {U : Type} [Fintype U] (E : Matrix U d ℝ) :
    ((Matrix d d ℝ × (d → ℝ)) × (Matrix d d ℝ × (d → ℝ))) →ₗ[ℝ] Matrix U d ℝ :=
  (fderiv ℝ (χ₁.map : Matrix U d ℝ → Matrix U d ℝ) E).toLinearMap ∘ₗ affL .none E ∘ₗ negT
      ∘ₗ LinearMap.fst ℝ _ _
    - affL χ₁ E ∘ₗ LinearMap.snd ℝ _ _

omit [DecidableEq d] in
/-- The affine map of a table acts row by row. -/
theorem affL_submatrix {U W : Type} [Fintype U] [Fintype W] (χ₁ : Normalization)
    (E : Matrix U d ℝ) (c : W → U) (q) :
    affL χ₁ (E.submatrix c id) q = (affL χ₁ E q).submatrix c id := by
  show χ₁.map (E.submatrix c id) * q.1 + _ = _
  rw [map_submatrix]
  rfl

omit [DecidableEq d] in
/-- The columns of the readout move by `-Z Eᵀ` if the word vectors move by `-E Zᵀ`. -/
theorem mul_neg_transpose_apply {U : Type} [Fintype U] (E : Matrix U d ℝ) (Z : Matrix d d ℝ)
    (v : U) (i : d) : (E * -Zᵀ) v i = -(Z * Eᵀ) i v := by
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, mul_neg,
    Finset.sum_neg_distrib, mul_comm]

omit [DecidableEq d] in
/-- The map acts row by row. -/
theorem bothL_submatrix {U W : Type} [Fintype U] [Fintype W] {χ₁ : Normalization} (hχ₁ : χ₁.Pos)
    (E : Matrix U d ℝ) (c : W → U) (q) :
    bothL χ₁ (E.submatrix c id) q = (bothL χ₁ E q).submatrix c id := by
  have h1 := fderiv_map_submatrix hχ₁ E (affL .none E (negT q.1)) c
  exact congrArg₂ (· - ·) h1 (affL_submatrix χ₁ E c q.2)

/-- The one-row matrix with the row `e`. -/
def rowM (e : d → ℝ) : Matrix Unit d ℝ := Matrix.of fun _ => e

omit [DecidableEq d] in
/-- The two formulas agree for a table if they agree for each of its rows. -/
theorem bothL_eq_zero_iff {U : Type} [Fintype U] {χ₁ : Normalization} (hχ₁ : χ₁.Pos)
    (E : Matrix U d ℝ) (q) : bothL χ₁ E q = 0 ↔ ∀ v, bothL χ₁ (rowM (E v)) q = 0 := by
  have h : ∀ v, bothL χ₁ (rowM (E v)) q = (bothL χ₁ E q).submatrix (fun _ => v) id := fun v =>
    bothL_submatrix hχ₁ E (fun _ : Unit => v) q
  constructor
  · intro h1 v
    rw [h v, h1]
    rfl
  · intro h1
    refine funext fun v => ?_
    have h2 := h1 v
    rw [h v] at h2
    exact congrFun h2 ()

omit [DecidableEq d] in
/-- **Many generic words are enough:** for a generic table with at least `k` rows, two formulas that
agree on it agree for every word vector. -/
theorem exists_generically_bothL {χ₁ : Normalization} (hχ₁ : χ₁.Pos) :
    ∃ k : ℕ, ∀ (U : Type) [Fintype U], k ≤ Fintype.card U → Generically fun E : Matrix U d ℝ =>
      ∀ q, bothL χ₁ E q = 0 → ∀ e, bothL χ₁ (rowM e) q = 0 := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_iInf_eq
    fun e : d → ℝ => LinearMap.ker (bothL χ₁ (rowM e))
  refine ⟨s.card, fun U _ hU => ?_⟩
  -- a table that contains the finitely many words that are enough
  obtain ⟨ι⟩ : Nonempty (s ↪ U) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_coe])
  let E₀ : Matrix U d ℝ := Function.extend ι Subtype.val fun _ => 0
  let N := ⨅ e : d → ℝ, LinearMap.ker (bothL χ₁ (rowM e))
  have hN : ∀ (E : Matrix U d ℝ), N ≤ LinearMap.ker (bothL χ₁ E) := fun E q hq =>
    LinearMap.mem_ker.2 ((bothL_eq_zero_iff hχ₁ E q).2 fun v => (Submodule.mem_iInf _).1 hq (E v))
  have h0 : LinearMap.ker (bothL χ₁ E₀) ≤ N := by
    intro q hq
    show q ∈ ⨅ e : d → ℝ, LinearMap.ker (bothL χ₁ (rowM e))
    rw [← hs]
    refine (Submodule.mem_iInf _).2 fun e => (Submodule.mem_iInf _).2 fun he => ?_
    have h1 := (bothL_eq_zero_iff hχ₁ E₀ q).1 hq (ι ⟨e, he⟩)
    have h2 : E₀ (ι ⟨e, he⟩) = e := ι.injective.extend_apply _ _ _
    rw [h2] at h1
    exact h1
  let J : Matrix U d ℝ → Unit → _ →ₗ[ℝ] Matrix U d ℝ := fun E _ => bothL χ₁ E
  have hJ : ∀ (x : Unit) q, AnalyticOnNhd ℝ (fun E => J E x q) Set.univ := by
    intro _ q E _
    have h1 : AnalyticAt ℝ (fun E : Matrix U d ℝ => affL .none E (negT q.1)) E :=
      ((Skips.analyticOnNhd_matrix_mul analyticOnNhd_id analyticOnNhd_const).add
        analyticOnNhd_const) E (Set.mem_univ E)
    have h2 : AnalyticAt ℝ (fun E : Matrix U d ℝ => affL χ₁ E q.2) E :=
      ((Skips.analyticOnNhd_matrix_mul (Normalization.analyticOnNhd_map hχ₁)
        analyticOnNhd_const).add analyticOnNhd_const) E (Set.mem_univ E)
    exact (analyticAt_fderiv_apply ((Normalization.analyticOnNhd_map hχ₁) E (Set.mem_univ E))
      analyticAt_id h1).sub h2
  have hker : ∀ E, commonKer (J E) = LinearMap.ker (bothL χ₁ E) := fun E => by
    ext q
    exact mem_commonKer.trans ⟨fun h => h (), fun h _ => h⟩
  refine (generically_finrank_commonKer_le J hJ E₀).mono fun E hE q hq e => ?_
  rw [hker, hker] at hE
  have h1 : N = LinearMap.ker (bothL χ₁ E) := Submodule.eq_of_le_of_finrank_le (hN E)
    (hE.trans (Submodule.finrank_mono h0))
  have h2 : q ∈ N := h1 ▸ LinearMap.mem_ker.2 hq
  exact (Submodule.mem_iInf _).1 h2 e

/-! ### The tuples of the symmetries -/

variable (β) in
/-- **The symmetries at the weights `w` of the blocks:** a space `Tup` of tuples, and what a tuple
gives: the motion `lw` of the blocks, the affine map `(Z_0, a_0)` of the word vectors, read through
`χ₁`, and the change of basis `Z_L` and the shift `a_L` that the readout and its bias take back.
These directions are flat for every table and every readout. -/
structure SymData {n : ℕ} (b : Fin n → Block d) (χ χ₁ : Normalization) (T : ℕ)
    (w : BlockWts b) where
  Tup : Type
  [addTup : AddCommGroup Tup]
  [modTup : Module ℝ Tup]
  [finTup : FiniteDimensional ℝ Tup]
  lw : Tup →ₗ[ℝ] BlockWts b
  start : Tup →ₗ[ℝ] (Matrix d d ℝ × (d → ℝ))
  ZL : Tup →ₗ[ℝ] Matrix d d ℝ
  aL : Tup →ₗ[ℝ] (d → ℝ)
  inj : ∀ t, lw t = 0 → start t = 0 → t = 0
  flat : ∀ {V O : Type} [Fintype V] [DecidableEq V] [Fintype O] (E E' : Matrix V d ℝ)
    (D : Matrix (d ⊕ β) O ℝ) (t : Tup),
    fderiv ℝ (χ₁.map : Matrix V d ℝ → Matrix V d ℝ) E E' = affL χ₁ E (start t) →
      ∀ c : Fin T → V, fderiv ℝ (fun θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O =>
        readFam β (wordRead b χ T) θ (Skips.oneHot c)) ((E, w), D)
          ((E', lw t), endMove D (ZL t) + biasMove D (aL t)) = 0

attribute [instance] SymData.addTup SymData.modTup SymData.finTup

/-- The matrix with the number `k i` everywhere in the row `i`. -/
def rowsL {e O : Type} : (e → ℝ) →ₗ[ℝ] Matrix e O ℝ where
  toFun k := Matrix.of fun i _ => k i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq d] in
/-- **The motion of the outputs when only the readout moves.** -/
theorem fderiv_readFam_end {n : ℕ} {b : Fin n → Block d} {V O : Type} [Fintype V] [DecidableEq V]
    [Fintype O]
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos) (T : ℕ)
    (θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O) (K : Matrix (d ⊕ β) O ℝ)
    (c : Fin T → V) :
    fderiv ℝ (fun θ => readFam β (wordRead b χ T) θ (Skips.oneHot c)) θ
        ((0, K) : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O)
      = withOnes β (wordRead b χ T θ.1 (Skips.oneHot c)) * K := by
  have h1 := hasDerivAt_comp_line
    (F := fun θ => readFam β (wordRead b χ T) θ (Skips.oneHot c))
    ((analyticOnNhd_readFam hb hχ T (Skips.oneHot c)) θ (Set.mem_univ _)).differentiableAt
    ((0, K) : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O)
  have h2 := hasDerivAt_matrix_mul
    (hasDerivAt_const (0 : ℝ) (withOnes β (wordRead b χ T θ.1 (Skips.oneHot c))))
    (hasDerivAt_line θ.2 K)
  rw [Matrix.zero_mul, zero_add] at h2
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  show withOnes β (wordRead b χ T (θ.1 + s • 0) (Skips.oneHot c)) * (θ.2 + s • K) = _
  rw [smul_zero, add_zero]

omit [DecidableEq d] in
/-- **The direction of a tuple is flat,** also with the same column added to all columns of the
readout. -/
theorem SymData.mem_softFlat {n : ℕ} {b : Fin n → Block d} {χ χ₁ : Normalization} {T : ℕ}
    {w : BlockWts b} (S : SymData β b χ χ₁ T w) {V O : Type} [Fintype V] [DecidableEq V]
    [Fintype O]
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) (hχ : χ.Pos) (E E' : Matrix V d ℝ) (D : Matrix (d ⊕ β) O ℝ) (t : S.Tup)
    (k : d ⊕ β → ℝ)
    (hE : fderiv ℝ (χ₁.map : Matrix V d ℝ → Matrix V d ℝ) E E' = affL χ₁ E (S.start t)) :
    (((E', S.lw t), endMove D (S.ZL t) + biasMove D (S.aL t) + rowsL k) :
        ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O) ∈ softFlat β b χ T ((E, w), D) := by
  refine (WordNetwork.mem_softFlat hb hχ T _ _).2 fun c =>
    ⟨fun t => ∑ i, withOnes β (wordRead b χ T (E, w) (Skips.oneHot c)) t i * k i, ?_⟩
  have e : (((E', S.lw t), endMove D (S.ZL t) + biasMove D (S.aL t) + rowsL k) :
        ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O)
      = (((E', S.lw t), endMove D (S.ZL t) + biasMove D (S.aL t)) :
        ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O)
      + ((0, rowsL k) : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O) :=
    Prod.ext (add_zero _).symm rfl
  rw [e]
  refine (map_add (fderiv ℝ (fun θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O =>
    readFam β (wordRead b χ T) θ (Skips.oneHot c)) ((E, w), D)) _ _).trans ?_
  exact (congrArg₂ (· + ·) (S.flat E E' D t hE c)
    (fderiv_readFam_end hb hχ T ((E, w), D) (rowsL k) c)).trans (zero_add _)

omit [DecidableEq d] in
/-- **All flat directions of a network with a readout of its own:** if their number is the dimension
of the tuples plus the number of the rows of the readout, every flat direction is that of a tuple
and of one column in all columns of the readout. -/
theorem SymData.exists_of_flat {n : ℕ} {b : Fin n → Block d} {χ χ₁ : Normalization} {T : ℕ}
    {w : BlockWts b} (S : SymData β b χ χ₁ T w) {V O : Type} [Fintype V] [DecidableEq V]
    [Fintype O] [Nonempty O]
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) (hχ : χ.Pos) (hχ₁ : χ₁.Pos) (E : Matrix V d ℝ) (D : Matrix (d ⊕ β) O ℝ)
    (hE : ∀ (Z : Matrix d d ℝ) (a : d → ℝ),
      χ₁.map E * Z + Matrix.of (fun _ => a) = 0 → Z = 0 ∧ a = 0)
    (hcount : Module.finrank ℝ (softFlat β b χ T ((E, w), D))
      ≤ Module.finrank ℝ S.Tup + (Fintype.card d + Fintype.card β))
    (η : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O)
    (hη : η ∈ softFlat β b χ T ((E, w), D)) :
    ∃ (t : S.Tup) (k : d ⊕ β → ℝ),
      fderiv ℝ (χ₁.map : Matrix V d ℝ → Matrix V d ℝ) E η.1.1 = affL χ₁ E (S.start t)
      ∧ η.1.2 = S.lw t ∧ η.2 = endMove D (S.ZL t) + biasMove D (S.aL t) + rowsL k := by
  obtain ⟨m, hm, hmc⟩ : ∃ m : Matrix V d ℝ →ₗ[ℝ] Matrix V d ℝ, Function.Injective m ∧
      ∀ Y, fderiv ℝ (χ₁.map : Matrix V d ℝ → Matrix V d ℝ) E (m Y) = Y := by
    let e : Matrix V d ℝ ≃ₗ[ℝ] Matrix V d ℝ := LinearEquiv.ofInjectiveEndo
      (fderiv ℝ (χ₁.map : Matrix V d ℝ → Matrix V d ℝ) E).toLinearMap (injective_fderiv_map hχ₁ E)
    exact ⟨e.symm.toLinearMap, e.symm.injective, fun Y => e.apply_symm_apply Y⟩
  -- the direction of a tuple and a column
  let Φ : (S.Tup × (d ⊕ β → ℝ)) →ₗ[ℝ] ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O :=
    ((m ∘ₗ affL χ₁ E ∘ₗ S.start ∘ₗ LinearMap.fst ℝ _ _).prod (S.lw ∘ₗ LinearMap.fst ℝ _ _)).prod
      ((endMove D ∘ₗ S.ZL + biasMove D ∘ₗ S.aL) ∘ₗ LinearMap.fst ℝ _ _
        + rowsL ∘ₗ LinearMap.snd ℝ _ _)
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have h1 : m (affL χ₁ E (S.start p.1)) = 0 := congrArg
      (fun z : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O => z.1.1) hp
    have h2 : S.lw p.1 = 0 := congrArg
      (fun z : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O => z.1.2) hp
    have h3 : endMove D (S.ZL p.1) + biasMove D (S.aL p.1) + rowsL p.2 = 0 := congrArg
      (fun z : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O => z.2) hp
    obtain ⟨h4, h5⟩ := hE _ _ ((map_eq_zero_iff m hm).1 h1)
    have h6 : p.1 = 0 := S.inj _ h2 (Prod.ext h4 h5)
    rw [h6, map_zero, map_zero, map_zero, map_zero, add_zero, zero_add] at h3
    obtain ⟨o⟩ := ‹Nonempty O›
    exact Prod.ext h6 (funext fun i => congrFun (congrFun h3 i) o)
  have hle : LinearMap.range Φ ≤ softFlat β b χ T ((E, w), D) := by
    rintro _ ⟨p, rfl⟩
    exact S.mem_softFlat hb hχ E _ D p.1 p.2 (hmc _)
  have heq : LinearMap.range Φ = softFlat β b χ T ((E, w), D) := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_pi,
      Fintype.card_sum]
    exact hcount
  rw [← heq] at hη
  obtain ⟨p, rfl⟩ := hη
  exact ⟨p.1, p.2, hmc _, rfl, rfl⟩

/-- **The tuples that tied weights allow,** with a column `u`: those for which the motion
`-e Z_Lᵀ + u` of a word vector as a column of the readout is its motion `(Z_0, a_0)` as a row of the
table. -/
noncomputable def SymData.tied {n : ℕ} {b : Fin n → Block d} {χ χ₁ : Normalization} {T : ℕ}
    {w : BlockWts b} (S : SymData β b χ χ₁ T w) : Submodule ℝ (S.Tup × (d → ℝ)) :=
  ⨅ e : d → ℝ, LinearMap.ker (bothL χ₁ (rowM e)
    ∘ₗ (S.ZL.prodMap LinearMap.id).prod (S.start ∘ₗ LinearMap.fst ℝ _ _))

omit [DecidableEq d] in
/-- What it means for a tuple and a column to be allowed by tied weights. -/
theorem SymData.mem_tied {n : ℕ} {b : Fin n → Block d} {χ χ₁ : Normalization} {T : ℕ}
    {w : BlockWts b} (S : SymData β b χ χ₁ T w) (p : S.Tup × (d → ℝ)) :
    p ∈ S.tied ↔ ∀ e, bothL χ₁ (rowM e) ((S.ZL p.1, p.2), S.start p.1) = 0 :=
  Submodule.mem_iInf _

omit [DecidableEq d] in
/-- If no affine map other than zero vanishes on some of the normalized word vectors, none vanishes
on all of them. -/
theorem eq_zero_of_affL {U W : Type} [Fintype U] [Fintype W] {χ₁ : Normalization}
    (E : Matrix U d ℝ) (c : W → U)
    (h : ∀ (Z : Matrix d d ℝ) (a : d → ℝ),
      χ₁.map (E.submatrix c id) * Z + Matrix.of (fun _ => a) = 0 → Z = 0 ∧ a = 0)
    (Z : Matrix d d ℝ) (a : d → ℝ) (hZ : χ₁.map E * Z + Matrix.of (fun _ => a) = 0) :
    Z = 0 ∧ a = 0 := by
  refine h Z a ?_
  rw [map_submatrix]
  exact congrArg (fun M : Matrix U d ℝ => M.submatrix c id) hZ

omit [DecidableEq d] in
/-- **The flat directions of a network with tied weights,** at one point of the weights. The words
with the property `p₁`, and those with the property `p₂`, are read by two networks whose readouts
are the other words, and every word has one of the properties. If all flat directions of these two
networks come from tuples, and if the word vectors are in general position, then the flat directions
of the network with tied weights are those of the tuples and columns in `SymData.tied`, and the
motions of the bias by the same number at all words. -/
theorem SymData.finrank_ker_tiedFam [Subsingleton β] [DecidableEq V] [Nonempty V] {n : ℕ}
    {b : Fin n → Block d} {χ χ₁ : Normalization} {T : ℕ} [NeZero T]
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) (hχ : χ.Pos) (hχ₁ : χ₁.Pos)
    (θ : ReadParams (Matrix V d ℝ × BlockWts b) β V) (S : SymData β b χ χ₁ T θ.1.2)
    (p₁ p₂ : V → Prop) [DecidablePred p₁] [DecidablePred p₂] (hpp : ∀ v, p₁ v ∨ p₂ v)
    [Nonempty {v // ¬ p₁ v}] [Nonempty {v // ¬ p₂ v}]
    (hA : ∀ (Z : Matrix d d ℝ) (a : d → ℝ),
      χ₁.map (θ.1.1.submatrix (Subtype.val : {v // p₁ v ∧ p₂ v} → V) id) * Z
        + Matrix.of (fun _ => a) = 0 → Z = 0 ∧ a = 0)
    (hN : ∀ (Z : Matrix d d ℝ) (a : d → ℝ),
      Normalization.none.map θ.1.1 * Z + Matrix.of (fun _ => a) = 0 → Z = 0 ∧ a = 0)
    (hC : ∀ q, bothL χ₁ (θ.1.1.submatrix (Subtype.val : {v // ¬ p₁ v} → V) id) q = 0 →
      ∀ e, bothL χ₁ (rowM e) q = 0)
    (h₁ : Module.finrank ℝ (softFlat β b χ T (partL β p₁ θ :
        ReadParams (Matrix {v // p₁ v} d ℝ × BlockWts b) (d ⊕ β) {v // ¬ p₁ v}))
      ≤ Module.finrank ℝ S.Tup + (Fintype.card d + Fintype.card β))
    (h₂ : Module.finrank ℝ (softFlat β b χ T (partL β p₂ θ :
        ReadParams (Matrix {v // p₂ v} d ℝ × BlockWts b) (d ⊕ β) {v // ¬ p₂ v}))
      ≤ Module.finrank ℝ S.Tup + (Fintype.card d + Fintype.card β)) :
    Module.finrank ℝ (LinearMap.ker
        (fderiv ℝ (onWords (tiedFam β (wordRead b χ T))) θ).toLinearMap)
      = Module.finrank ℝ S.tied + Fintype.card β := by
  let E : Matrix V d ℝ := θ.1.1
  let D : Matrix (d ⊕ β) V ℝ := (tie θ).2
  let F := LinearMap.ker (fderiv ℝ (onWords (tiedFam β (wordRead b χ T))) θ).toLinearMap
  have hF : ∀ x, x ∈ F ↔ tie x ∈ softFlat β b χ T (tie θ) := mem_ker_tiedFam hb hχ T θ
  -- the direction of a tuple, a column and a number
  let inrL : Matrix (d ⊕ β) V ℝ →ₗ[ℝ] Matrix β V ℝ :=
    { toFun := fun M => M.submatrix Sum.inr id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Ψ : (S.tied × (β → ℝ)) →ₗ[ℝ] ReadParams (Matrix V d ℝ × BlockWts b) β V :=
    ((affL .none E ∘ₗ negT ∘ₗ S.ZL.prodMap LinearMap.id ∘ₗ S.tied.subtype
        ∘ₗ LinearMap.fst ℝ _ _).prod
      (S.lw ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ S.tied.subtype ∘ₗ LinearMap.fst ℝ _ _)).prod
      (inrL ∘ₗ biasMove D ∘ₗ S.aL ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ S.tied.subtype ∘ₗ LinearMap.fst ℝ _ _
        + rowsL ∘ₗ LinearMap.snd ℝ _ _)
  have hΨE : ∀ p, (Ψ p).1.1 = affL .none E (negT (S.ZL p.1.1.1, p.1.1.2)) := fun _ => rfl
  have hΨw : ∀ p, (Ψ p).1.2 = S.lw p.1.1.1 := fun _ => rfl
  have hΨB : ∀ p i v, (Ψ p).2 i v = biasMove D (S.aL p.1.1.1) (Sum.inr i) v + p.2 i :=
    fun _ _ _ => rfl
  -- the words with both properties determine an affine map
  have hA' : ∀ q, (∀ v, p₁ v → p₂ v → affL χ₁ (rowM (E v)) q = 0) → q = 0 := by
    intro q hq
    obtain ⟨e8, e9⟩ := hA q.1 q.2 (funext fun v => by
      have e1 := affL_submatrix χ₁ (E.submatrix (Subtype.val : {v // p₁ v ∧ p₂ v} → V) id)
        (fun _ : Unit => v) q
      exact (congrFun e1 ()).symm.trans (congrFun (hq v.1 v.2.1 v.2.2) ()))
    exact Prod.ext e8 e9
  -- the two formulas agree for the tuples in `SymData.tied`
  have htied : ∀ p ∈ S.tied, ∀ e, fderiv ℝ (χ₁.map : Matrix Unit d ℝ → Matrix Unit d ℝ) (rowM e)
      (affL .none (rowM e) (negT (S.ZL p.1, p.2))) = affL χ₁ (rowM e) (S.start p.1) :=
    fun p hp e => sub_eq_zero.1 ((S.mem_tied p).1 hp e)
  have hrange : LinearMap.range Ψ ≤ F := by
    rintro _ ⟨p, rfl⟩
    refine (hF _).2 ?_
    have h3 : fderiv ℝ (χ₁.map : Matrix V d ℝ → Matrix V d ℝ) E (Ψ p).1.1
        = affL χ₁ E (S.start p.1.1.1) := sub_eq_zero.1
      ((bothL_eq_zero_iff hχ₁ E ((S.ZL p.1.1.1, p.1.1.2), S.start p.1.1.1)).2 fun v =>
        (S.mem_tied p.1.1).1 p.1.2 (E v))
    have h4 := S.mem_softFlat hb hχ E (Ψ p).1.1 D p.1.1.1 (Sum.elim p.1.1.2 p.2) h3
    have h5 : tie (Ψ p) = (((Ψ p).1.1, S.lw p.1.1.1), endMove D (S.ZL p.1.1.1)
        + biasMove D (S.aL p.1.1.1) + rowsL (Sum.elim p.1.1.2 p.2)) := by
      refine Prod.ext rfl (Matrix.ext fun i v => ?_)
      cases i with
      | inl i =>
        show (E * -(S.ZL p.1.1.1)ᵀ) v i + p.1.1.2 i
          = -(S.ZL p.1.1.1 * Eᵀ) i v + 0 + p.1.1.2 i
        exact congrArg (· + p.1.1.2 i)
          ((mul_neg_transpose_apply E (S.ZL p.1.1.1) v i).trans (add_zero _).symm)
      | inr i =>
        show biasMove D (S.aL p.1.1.1) (Sum.inr i) v + p.2 i
          = 0 + biasMove D (S.aL p.1.1.1) (Sum.inr i) v + p.2 i
        rw [zero_add]
    rw [h5]
    exact h4
  have hinj : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have e1 : (Ψ p).1.1 = 0 := congrArg
      (fun z : ReadParams (Matrix V d ℝ × BlockWts b) β V => z.1.1) hp
    have e2 : S.lw p.1.1.1 = 0 := congrArg
      (fun z : ReadParams (Matrix V d ℝ × BlockWts b) β V => z.1.2) hp
    obtain ⟨e3, e4⟩ := hN _ _ ((hΨE p).symm.trans e1)
    have e5 : negT (S.ZL p.1.1.1, p.1.1.2) = 0 := Prod.ext e3 e4
    -- the formula of the readout gives no motion, so that of the table gives none
    have e6 : S.start p.1.1.1 = 0 := by
      have e7 : ∀ v, affL χ₁ (rowM (E v)) (S.start p.1.1.1) = 0 := fun v => by
        rw [← htied p.1.1 p.1.2 (E v), e5, map_zero, map_zero]
      exact hA' _ fun v _ _ => e7 v
    have e7 : p.1.1.1 = 0 := S.inj _ e2 e6
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine Prod.ext (Subtype.ext (Prod.ext e7 e4)) (funext fun i => ?_)
    have e8 : (Ψ p).2 i v₀ = 0 := congrArg
      (fun z : ReadParams (Matrix V d ℝ × BlockWts b) β V => z.2 i v₀) hp
    rw [hΨB, e7, map_zero, map_zero, Matrix.zero_apply, zero_add] at e8
    exact e8
  -- every flat direction comes from a tuple
  have hsurj : F ≤ LinearMap.range Ψ := by
    intro x hx
    -- one of the two networks
    have part : ∀ (p : V → Prop) [DecidablePred p] [Nonempty {v // ¬ p v}],
        (∀ (Z : Matrix d d ℝ) (a : d → ℝ),
          χ₁.map (E.submatrix (Subtype.val : {v // p v} → V) id) * Z + Matrix.of (fun _ => a) = 0 →
            Z = 0 ∧ a = 0) →
        Module.finrank ℝ (softFlat β b χ T (partL β p θ :
          ReadParams (Matrix {v // p v} d ℝ × BlockWts b) (d ⊕ β) {v // ¬ p v}))
            ≤ Module.finrank ℝ S.Tup + (Fintype.card d + Fintype.card β) →
        ∃ (t : S.Tup) (u : d → ℝ), x.1.2 = S.lw t
          ∧ (∀ v, p v → fderiv ℝ (χ₁.map : Matrix Unit d ℝ → Matrix Unit d ℝ) (rowM (E v))
            (rowM (x.1.1 v)) = affL χ₁ (rowM (E v)) (S.start t))
          ∧ ∀ v, ¬ p v → rowM (x.1.1 v) = affL .none (rowM (E v)) (negT (S.ZL t, u)) := by
      intro p _ _ hEp hcp
      obtain ⟨t, k, e1, e2, e3⟩ := S.exists_of_flat hb hχ hχ₁
        (E.submatrix (Subtype.val : {v // p v} → V) id) (D.submatrix id Subtype.val) hEp hcp
        (partL β p x) (partL_mem_softFlat hb hχ T p θ x ((hF x).1 hx))
      refine ⟨t, fun i => k (Sum.inl i), e2, fun v hv => ?_, fun v hv => ?_⟩
      · have e4 := fderiv_map_submatrix hχ₁ (E.submatrix (Subtype.val : {v // p v} → V) id)
          (x.1.1.submatrix (Subtype.val : {v // p v} → V) id) fun _ : Unit => (⟨v, hv⟩ : {v // p v})
        refine e4.trans ?_
        exact (congrArg (fun M : Matrix {v // p v} d ℝ =>
          M.submatrix (fun _ : Unit => (⟨v, hv⟩ : {v // p v})) id) e1).trans
            (affL_submatrix χ₁ (E.submatrix (Subtype.val : {v // p v} → V) id) _ _).symm
      · refine Matrix.ext fun _ i => ?_
        have e4 : x.1.1 v i = -(S.ZL t * Eᵀ) i v + 0 + k (Sum.inl i) :=
          congrFun (congrFun e3 (Sum.inl i)) ⟨v, hv⟩
        show x.1.1 v i = (E * -(S.ZL t)ᵀ) v i + k (Sum.inl i)
        rw [e4, add_zero, mul_neg_transpose_apply]
    obtain ⟨t, u, a1, a2, a3⟩ := part p₁
      (eq_zero_of_affL _ (fun v : {v // p₁ v ∧ p₂ v} => (⟨v.1, v.2.1⟩ : {v // p₁ v})) hA) h₁
    obtain ⟨t', u', b1, b2, -⟩ := part p₂
      (eq_zero_of_affL _ (fun v : {v // p₁ v ∧ p₂ v} => (⟨v.1, v.2.2⟩ : {v // p₂ v})) hA) h₂
    -- both have the same tuple
    have htt : t' = t := by
      refine sub_eq_zero.1 (S.inj _ ?_ ?_)
      · rw [map_sub, ← a1, ← b1, sub_self]
      · have e7 : ∀ v, p₁ v → p₂ v → affL χ₁ (rowM (E v)) (S.start (t' - t)) = 0 :=
          fun v hv hv' => by rw [map_sub, map_sub, ← a2 v hv, ← b2 v hv', sub_self]
        exact hA' _ e7
    subst htt
    have htable : ∀ v, fderiv ℝ (χ₁.map : Matrix Unit d ℝ → Matrix Unit d ℝ) (rowM (E v))
        (rowM (x.1.1 v)) = affL χ₁ (rowM (E v)) (S.start t') := fun v =>
      (hpp v).elim (a2 v) (b2 v)
    -- the two formulas agree for the words without the property `p₁`, hence for all word vectors
    have hmem : ((t', u) : S.Tup × (d → ℝ)) ∈ S.tied := by
      refine (S.mem_tied _).2 (hC _ ((bothL_eq_zero_iff hχ₁ _ _).2 fun v => ?_))
      refine sub_eq_zero.2 ?_
      have e1 := htable v.1
      rw [a3 v.1 v.2] at e1
      exact e1
    -- so all word vectors move by the formula of the readout
    have hxE : x.1.1 = affL .none E (negT (S.ZL t', u)) := by
      refine funext fun v => ?_
      have e1 := injective_fderiv_map hχ₁ (rowM (E v))
        ((htable v).trans (htied _ hmem (E v)).symm)
      exact congrFun e1 ()
    -- what is left moves only the bias, by the same number at all words
    let p₀ : S.tied × (β → ℝ) := (⟨(t', u), hmem⟩, 0)
    have hy : x - Ψ p₀ ∈ F := F.sub_mem hx (hrange ⟨p₀, rfl⟩)
    have hy1 : tie (x - Ψ p₀) = ((0, (tie (x - Ψ p₀)).2) :
        ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) V) := by
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · exact sub_eq_zero.2 hxE
      · exact sub_eq_zero.2 a1
    obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨s, hs⟩ := (WordNetwork.mem_softFlat hb hχ T _ _).1 ((hF _).1 hy) fun _ => v₀
    rw [hy1, fderiv_readFam_end hb hχ T] at hs
    have hbias : ∀ i v, (x - Ψ p₀).2 i v = s 0 := by
      intro i v
      have e1 := congrFun (congrFun hs 0) v
      have e2 : ∀ j : d, (tie (x - Ψ p₀)).2 (Sum.inl j) v = 0 := fun j =>
        congrFun (congrFun (sub_eq_zero.2 hxE) v) j
      have e3 : (withOnes β (wordRead b χ T (tie θ).1 (Skips.oneHot fun _ : Fin T => v₀))
          * (tie (x - Ψ p₀)).2) 0 v = ∑ i : β, (x - Ψ p₀).2 i v := by
        rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simp only [e2, mul_zero, Finset.sum_const_zero, zero_add]
        exact Finset.sum_congr rfl fun i _ => one_mul _
      have e4 : ∑ i : β, (x - Ψ p₀).2 i v = (x - Ψ p₀).2 i v := by
        have : Unique β := ⟨⟨i⟩, fun j => Subsingleton.elim j i⟩
        rw [Fintype.sum_subsingleton _ i]
      exact e4.symm.trans (e3.symm.trans e1)
    refine ⟨(⟨(t', u), hmem⟩, fun _ => s 0), ?_⟩
    refine Prod.ext (Prod.ext hxE.symm a1.symm) (Matrix.ext fun i v => ?_)
    have e1 : x.2 i v - (Ψ p₀).2 i v = s 0 := hbias i v
    rw [hΨB] at e1 ⊢
    show biasMove D (S.aL t') (Sum.inr i) v + s 0 = x.2 i v
    have e2 : x.2 i v - (biasMove D (S.aL t') (Sum.inr i) v + 0) = s 0 := e1
    linarith
  have heq : F = LinearMap.range Ψ := le_antisymm hsurj hrange
  show Module.finrank ℝ F = _
  rw [heq, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_pi]

/-- The word vectors of some words, as a linear map of the weights of the network with tied
weights. -/
noncomputable def someL {n : ℕ} (b : Fin n → Block d) (β : Type) [Fintype β] {W : Type} [Fintype W]
    (c : W → V) : ReadParams (Matrix V d ℝ × BlockWts b) β V →L[ℝ] Matrix W d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.1.1.submatrix c id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [DecidableEq d] in
/-- Different words can have any word vectors. -/
theorem someL_surjective {n : ℕ} (b : Fin n → Block d) {W : Type} [Fintype W] {c : W → V}
    (hc : Function.Injective c) : Function.Surjective (someL b β c) := fun E =>
  ⟨((Matrix.of (Function.extend c E 0), 0), 0), funext fun v => hc.extend_apply _ _ v⟩

omit [Fintype d] [DecidableEq d] [Fintype β] [Fintype V] in
/-- Every network with a readout of its own is a part of a network with tied weights. -/
theorem partL_surjective {W : Type} [AddCommGroup W] [Module ℝ W] (p : V → Prop)
    [DecidablePred p] : Function.Surjective (partL (d := d) (W := W) β p) := by
  rintro ⟨⟨E, w⟩, D⟩
  refine ⟨((Matrix.of fun v i => if h : p v then E ⟨v, h⟩ i else D (Sum.inl i) ⟨v, h⟩, w),
    Matrix.of fun i v => if h : p v then 0 else D (Sum.inr i) ⟨v, h⟩),
    Prod.ext (Prod.ext (Matrix.ext fun v i => ?_) rfl) (Matrix.ext fun i v => ?_)⟩
  · exact dite_eq_left v.2
  · cases i with
    | inl i => exact dite_eq_right v.2
    | inr i => exact dite_eq_right v.2

omit [Fintype V] in
/-- **The count for tied weights,** from the count for a readout of its own: if at generic weights
of the blocks there are tuples of symmetries, as many as there are redundant parameters without tied
weights, then for a large vocabulary and almost all tied weights the redundant parameters are the
tuples that tied weights allow, and one more if the readout has a bias. -/
theorem exists_ae_tied_of_symData [Subsingleton β] {n : ℕ} {b : Fin n → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ χ₁ : Normalization} (hχ : χ.Pos) (hχ₁ : χ₁.Pos) {T : ℕ} [NeZero T] {ρ ν : ℕ}
    (hcount : ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (O : Type) [Fintype O] [DecidableEq O]
        (μ : Measure (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O)) [μ.IsAddHaarMeasure],
      Fintype.card d + 1 ≤ Fintype.card O → ∀ᵐ θ ∂μ,
        funDimWords (softmaxReadFam β (wordRead b χ T)) θ + (Fintype.card d + Fintype.card β + ρ)
          = Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) O))
    (hdata : Generically fun w : BlockWts b => ∃ S : SymData β b χ χ₁ T w,
      Module.finrank ℝ S.Tup = ρ ∧ Module.finrank ℝ S.tied = ν) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (μ : Measure (ReadParams (Matrix V d ℝ × BlockWts b) β V)) [μ.IsAddHaarMeasure],
        ∀ᵐ θ ∂μ, funDimWords (tiedFam β (wordRead b χ T)) θ + (ν + Fintype.card β)
          = Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) β V) := by
  classical
  obtain ⟨n₀, hn₀⟩ := hcount
  obtain ⟨k, hk⟩ := exists_generically_bothL (d := d) hχ₁
  let m : ℕ := max (Fintype.card d + 1) k
  have hm : Fintype.card d + 1 ≤ m := le_max_left _ _
  refine ⟨n₀ + (Fintype.card d + 1) + 2 * m, fun V _ _ hV μ _ => ?_⟩
  have hVV : Fintype.card d + 1 ≤ Fintype.card V := by omega
  -- two disjoint sets of `m` words
  obtain ⟨C, -, hC⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V)) (n := m)
    (by rw [Finset.card_univ]; omega)
  have hCc : Cᶜ.card = Fintype.card V - m := by rw [Finset.card_compl, hC]
  obtain ⟨B, hBC, hB⟩ := Finset.exists_subset_card_eq (s := Cᶜ) (n := m) (by omega)
  let p₁ : V → Prop := fun v => v ∉ C
  let p₂ : V → Prop := fun v => v ∉ B
  have hpp : ∀ v, p₁ v ∨ p₂ v := fun v => by
    by_cases hv : v ∈ C
    · exact Or.inr fun hv' => Finset.mem_compl.1 (hBC hv') hv
    · exact Or.inl hv
  have cN : ∀ F : Finset V, F.card = m → Fintype.card {v // ¬ v ∉ F} = m := fun F hF => by
    rw [← hF, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.ext fun v => by simp)
  have cP : ∀ F : Finset V, F.card = m → Fintype.card {v // v ∉ F} = Fintype.card V - m :=
    fun F hF => by
      rw [← hF, ← Finset.card_compl, Fintype.card_subtype]
      exact congrArg Finset.card (Finset.ext fun v => by simp)
  have cA : Fintype.card d + 1 ≤ Fintype.card {v // p₁ v ∧ p₂ v} := by
    have h1 : Fintype.card {v // p₁ v ∧ p₂ v} = (C ∪ B)ᶜ.card := by
      rw [Fintype.card_subtype]
      exact congrArg Finset.card (Finset.ext fun v => by simp [p₁, p₂])
    have h2 := Finset.card_union_le C B
    rw [h1, Finset.card_compl]
    omega
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty {v // ¬ p₁ v} := Fintype.card_pos_iff.1 (by rw [cN C hC]; omega)
  have : Nonempty {v // ¬ p₂ v} := Fintype.card_pos_iff.1 (by rw [cN B hB]; omega)
  -- the count for the two networks that read a part of the words
  have hpart : ∀ F : Finset V, F.card = m → ∀ᵐ θ ∂μ,
      Module.finrank ℝ (softFlat β b χ T (partL β (fun v => v ∉ F) θ :
        ReadParams (Matrix {v // v ∉ F} d ℝ × BlockWts b) (d ⊕ β) {v // ¬ v ∉ F}))
          = ρ + (Fintype.card d + Fintype.card β) := by
    intro F hF
    refine ae_comp_of_surjective (X := ReadParams (Matrix V d ℝ × BlockWts b) β V)
      (Y := ReadParams (Matrix {v // v ∉ F} d ℝ × BlockWts b) (d ⊕ β) {v // ¬ v ∉ F})
      (partL β fun v => v ∉ F) (partL_surjective _) μ
      (p := fun θ' => Module.finrank ℝ (softFlat β b χ T θ')
        = ρ + (Fintype.card d + Fintype.card β)) fun ν' _ => ?_
    filter_upwards [hn₀ {v // v ∉ F} (by rw [cP F hF]; omega) {v // ¬ v ∉ F} ν'
      (by rw [cN F hF]; exact hm)] with θ' hθ'
    have h1 : funDimWords (softmaxReadFam β (wordRead b χ T)) θ'
        + Module.finrank ℝ (softFlat β b χ T θ') = _ := funDimWords_add_finrank_ker _ θ'
    omega
  -- the word vectors are in general position, and there are the tuples
  let wL : ReadParams (Matrix V d ℝ × BlockWts b) β V →L[ℝ] BlockWts b :=
    LinearMap.toContinuousLinearMap
      { toFun := fun θ => θ.1.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have g1 := (generically_affine (V := {v // p₁ v ∧ p₂ v}) hχ₁ cA).comp_linearMap
    (someL b β Subtype.val) (someL_surjective b Subtype.val_injective)
  have g2 := (generically_affine (V := V) (χ₀ := .none) trivial hVV).comp_linearMap
    (someL b β id) (someL_surjective b Function.injective_id)
  have g3 := (hk {v // ¬ p₁ v} (by rw [cN C hC]; exact le_max_right _ _)).comp_linearMap
    (someL b β Subtype.val) (someL_surjective b Subtype.val_injective)
  have g4 := hdata.comp_linearMap wL fun w => ⟨((0, w), 0), rfl⟩
  filter_upwards [hpart C hC, hpart B hB, ((g1.and g2).and (g3.and g4)).ae μ] with θ h1 h2 h3
  obtain ⟨⟨h4, h5⟩, h6, S, h7, h8⟩ := h3
  have h9 := SymData.finrank_ker_tiedFam hb hχ hχ₁ θ S p₁ p₂ hpp h4 h5 h6 (by rw [h7]; exact h1.le)
    (by rw [h7]; exact h2.le)
  have h10 := funDimWords_add_finrank_ker (tiedFam β (wordRead b χ T)) θ
  rw [h9] at h10
  exact (congrArg (fun j => funDimWords (tiedFam β (wordRead b χ T)) θ + (j + Fintype.card β))
    h8).symm.trans h10

/-! ### Which tuples tied weights allow -/

omit [DecidableEq d] in
/-- Without a normalization, the derivative of the normalization is the identity. -/
theorem fderiv_none_map {U : Type} [Fintype U] (E X : Matrix U d ℝ) :
    fderiv ℝ (Normalization.none.map : Matrix U d ℝ → Matrix U d ℝ) E X = X := by
  show fderiv ℝ (fun h : Matrix U d ℝ => h) E X = X
  rw [fderiv_fun_id]
  rfl

/-- An affine map that vanishes on all normalized word vectors is zero. -/
theorem eq_zero_of_forall_affL {χ₁ : Normalization} (hχ₁ : χ₁.Pos) (q : Matrix d d ℝ × (d → ℝ))
    (h : ∀ e, affL χ₁ (rowM e) q = 0) : q = 0 := by
  obtain ⟨E, hE⟩ := (generically_affine (d := d) (V := Option d) hχ₁
    (by rw [Fintype.card_option])).exists_mem
  obtain ⟨h1, h2⟩ := hE q.1 q.2 (funext fun v =>
    (congrFun (affL_submatrix χ₁ E (fun _ : Unit => v) q) ()).symm.trans (congrFun (h (E v)) ()))
  exact Prod.ext h1 h2

/-- **Without a normalization** the two formulas for the word vectors agree if they are the same
affine map. -/
theorem forall_bothL_none (Z : Matrix d d ℝ) (u : d → ℝ) (q : Matrix d d ℝ × (d → ℝ)) :
    (∀ e, bothL .none (rowM e) ((Z, u), q) = 0) ↔ q = negT (Z, u) := by
  have h1 : ∀ e, bothL .none (rowM e) ((Z, u), q) = affL .none (rowM e) (negT (Z, u) - q) :=
    fun e => by
      rw [map_sub]
      exact congrArg (· - affL .none (rowM e) q) (fderiv_none_map _ _)
  constructor
  · intro h
    refine (sub_eq_zero.1 (eq_zero_of_forall_affL (χ₁ := .none) trivial _ fun e => ?_)).symm
    rw [← h1, h]
  · rintro rfl e
    rw [h1, sub_self, map_zero]

omit [DecidableEq d] in
/-- RMSNorm is an odd function. -/
theorem rms_map_neg (ε : ℝ) {U : Type} (h : Matrix U d ℝ) :
    (Normalization.rms ε).map (-h) = -(Normalization.rms ε).map h := by
  refine Matrix.ext fun t i => ?_
  show Skips.rmsRow ε (-h t) i = -Skips.rmsRow ε (h t) i
  simp [Skips.rmsRow]

omit [DecidableEq d] in
/-- **Under RMSNorm the derivative along a fixed row `u ≠ 0` is not constant.** -/
theorem eq_zero_of_fderiv_rms_const {ε : ℝ} (hε : 0 < ε) (u a : d → ℝ)
    (h : ∀ e, fderiv ℝ ((Normalization.rms ε).map : Matrix Unit d ℝ → Matrix Unit d ℝ) (rowM e)
      (rowM u) = rowM a) : u = 0 := by
  have hχ : (Normalization.rms ε).Pos := hε
  let q : ℝ := (u ⬝ᵥ u) / (Fintype.card d : ℝ)
  refine funext fun i => ?_
  -- the entry `i` of `χ(s u)` as a function of `s`
  let g : ℝ → ℝ := fun s => (Real.sqrt (s ^ 2 * q + ε))⁻¹ * (s * u i)
  have hg : ∀ s, (Normalization.rms ε).map (s • rowM u) () i = g s := by
    intro s
    show (Real.sqrt (((s • u) ⬝ᵥ (s • u)) / (Fintype.card d : ℝ) + ε))⁻¹ * (s * u i) = _
    have e : ((s • u) ⬝ᵥ (s • u)) / (Fintype.card d : ℝ) = s ^ 2 * q := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
  -- it has the constant derivative `a i`, so it is `s ↦ s (a i)`
  have hd : ∀ s, HasDerivAt g (a i) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s • rowM u) (rowM u) s := by
      have h2 := (hasDerivAt_id s).smul_const (rowM u)
      rw [one_smul] at h2
      exact h2
    have h3 := ((Normalization.analyticOnNhd_map (T := Unit) (d := d) hχ) (s • rowM u)
      (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt s h1
    have h4 := h3.congr_deriv (h (s • u))
    exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 h4 ()) i).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => (hg s).symm)
  have hlin : ∀ s, g s = s * a i := by
    intro s
    have h1 : ∀ s, HasDerivAt (fun s => g s - s * a i) 0 s := fun s => by
      have h2 := (hd s).sub ((hasDerivAt_id s).mul_const (a i))
      rw [one_mul, sub_self] at h2
      exact h2
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
      (fun s => (h1 s).deriv) s 0
    have h3 : g 0 = 0 := by simp [g]
    simp only [h3, zero_mul, sub_zero] at h2
    exact sub_eq_zero.1 h2
  -- the values at `1` and `2` are not proportional
  by_contra hu
  have hu' : u i ≠ 0 := hu
  have hq : 0 < q := by
    have : Nonempty d := ⟨i⟩
    refine div_pos ?_ (Nat.cast_pos.2 Fintype.card_pos)
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (u j))
      ⟨i, Finset.mem_univ i, mul_self_pos.2 hu'⟩
  have e1 := hlin 1
  have e2 := hlin 2
  have e3 : (Real.sqrt (1 ^ 2 * q + ε))⁻¹ = (Real.sqrt (2 ^ 2 * q + ε))⁻¹ := by
    have e4 : (Real.sqrt (1 ^ 2 * q + ε))⁻¹ * u i = (Real.sqrt (2 ^ 2 * q + ε))⁻¹ * u i := by
      simp only [g] at e1 e2
      linarith
    exact mul_right_cancel₀ hu' e4
  have e5 := (Real.sqrt_inj (by positivity) (by positivity)).1 (inv_injective e3)
  linarith

/-- **Under RMSNorm,** if `Z` is antisymmetric, the two formulas for the word vectors agree if the
column is zero and the affine map is the matrix `-Zᵀ = Z`. -/
theorem forall_bothL_rms {ε : ℝ} (hε : 0 < ε) {Z : Matrix d d ℝ}
    (hZ : Z ∈ (Normalization.rms ε).lie d) (u : d → ℝ) (q : Matrix d d ℝ × (d → ℝ)) :
    (∀ e, bothL (.rms ε) (rowM e) ((Z, u), q) = 0) ↔ u = 0 ∧ q = negT (Z, 0) := by
  have hχ : (Normalization.rms ε).Pos := hε
  have hZ' : -Zᵀ = Z := by
    have h1 : Zᵀ = -Z := hZ
    rw [h1, neg_neg]
  have hn : ∀ v : d → ℝ, negT (Z, v) = (Z, v) := fun v => Prod.ext hZ' rfl
  -- the motion `e Z` gives `χ(e) Z`
  have h1 : ∀ e, bothL (.rms ε) (rowM e) ((Z, u), q)
      = fderiv ℝ ((Normalization.rms ε).map : Matrix Unit d ℝ → Matrix Unit d ℝ) (rowM e) (rowM u)
        - affL (.rms ε) (rowM e) (q - (Z, 0)) := by
    intro e
    have e1 : affL .none (rowM e) (negT (Z, u)) = rowM e * Z + rowM u := by
      rw [hn]
      rfl
    have e2 : affL (.rms ε) (rowM e) (Z, 0) = (Normalization.rms ε).map (rowM e) * Z := add_zero _
    show fderiv ℝ ((Normalization.rms ε).map : Matrix Unit d ℝ → Matrix Unit d ℝ) (rowM e)
      (affL .none (rowM e) (negT (Z, u))) - affL (.rms ε) (rowM e) q = _
    rw [e1, map_add, Normalization.fderiv_map_mul_of_mem_lie hχ _ hZ, map_sub, e2]
    abel
  constructor
  · intro h
    have h2 : ∀ e, fderiv ℝ ((Normalization.rms ε).map : Matrix Unit d ℝ → Matrix Unit d ℝ)
        (rowM e) (rowM u) = affL (.rms ε) (rowM e) (q - (Z, 0)) := fun e =>
      sub_eq_zero.1 ((h1 e).symm.trans (h e))
    -- compare `e` and `-e`
    have h3 : ∀ e, fderiv ℝ ((Normalization.rms ε).map : Matrix Unit d ℝ → Matrix Unit d ℝ)
        (rowM (-e)) (rowM u)
          = fderiv ℝ ((Normalization.rms ε).map : Matrix Unit d ℝ → Matrix Unit d ℝ)
            (rowM e) (rowM u) := by
      intro e
      have e1 := hasDerivAt_comp_line
        (F := ((Normalization.rms ε).map : Matrix Unit d ℝ → Matrix Unit d ℝ))
        ((Normalization.analyticOnNhd_map hχ) (rowM (-e)) (Set.mem_univ _)).differentiableAt
        (rowM u)
      have e2 := (hasDerivAt_comp_line
        (F := ((Normalization.rms ε).map : Matrix Unit d ℝ → Matrix Unit d ℝ))
        ((Normalization.analyticOnNhd_map hχ) (rowM e) (Set.mem_univ _)).differentiableAt
        (-rowM u)).neg
      rw [map_neg, neg_neg] at e2
      refine e1.unique (e2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
      show (Normalization.rms ε).map (rowM (-e) + s • rowM u)
        = -(Normalization.rms ε).map (rowM e + s • -rowM u)
      rw [← rms_map_neg]
      refine congrArg _ ?_
      have e3 : rowM (-e) = -rowM e := rfl
      rw [e3, smul_neg, neg_add, neg_neg]
    have h4 : ∀ e, (Normalization.rms ε).map (rowM e) * (q - (Z, 0)).1 = 0 := by
      intro e
      have e1 := (h2 (-e)).symm.trans ((h3 e).trans (h2 e))
      have e2 : (Normalization.rms ε).map (rowM (-e)) = -(Normalization.rms ε).map (rowM e) :=
        rms_map_neg ε (rowM e)
      have e3 : (Normalization.rms ε).map (rowM (-e)) * (q - (Z, 0)).1
          = (Normalization.rms ε).map (rowM e) * (q - (Z, 0)).1 := add_right_cancel e1
      rw [e2, Matrix.neg_mul] at e3
      refine Matrix.ext fun t i => ?_
      have e4 : -((Normalization.rms ε).map (rowM e) * (q - (Z, 0)).1) t i
          = ((Normalization.rms ε).map (rowM e) * (q - (Z, 0)).1) t i := congrFun (congrFun e3 t) i
      rw [Matrix.zero_apply]
      linarith
    have h5 : (((q - (Z, 0)).1, 0) : Matrix d d ℝ × (d → ℝ)) = 0 :=
      eq_zero_of_forall_affL hχ _ fun e => (add_zero _).trans (h4 e)
    have h6 : (q - (Z, 0)).1 = 0 := congrArg Prod.fst h5
    have h7 : ∀ e, fderiv ℝ ((Normalization.rms ε).map : Matrix Unit d ℝ → Matrix Unit d ℝ)
        (rowM e) (rowM u) = rowM (q - (Z, 0)).2 := fun e => by
      rw [h2 e]
      show (Normalization.rms ε).map (rowM e) * (q - (Z, 0)).1 + rowM (q - (Z, 0)).2 = _
      rw [h6, Matrix.mul_zero, zero_add]
    have h8 := eq_zero_of_fderiv_rms_const hε u _ h7
    refine ⟨h8, ?_⟩
    have h9 : rowM (q - (Z, 0)).2 = 0 := by
      rw [← h7 0, h8]
      exact map_zero _
    rw [hn]
    exact sub_eq_zero.1 (Prod.ext h6 (congrFun h9 ()))
  · rintro ⟨rfl, rfl⟩ e
    rw [h1, hn, sub_self, map_zero, sub_zero]
    exact map_zero _

/-! ### The tuples of the networks of Proposition 8 -/

/-- A space has a subspace of every smaller dimension. -/
theorem exists_le_finrank_eq {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (W : Submodule ℝ M) {n : ℕ} (h : n ≤ Module.finrank ℝ W) :
    ∃ U : Submodule ℝ M, U ≤ W ∧ Module.finrank ℝ U = n := by
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.1
    (show Module.finrank ℝ (Fin n → ℝ) ≤ Module.finrank ℝ W by rwa [Module.finrank_fin_fun])
  refine ⟨LinearMap.range (W.subtype ∘ₗ f), ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact (f v).2
  · rw [LinearMap.finrank_range_of_inj (show Function.Injective (W.subtype ∘ₗ f) from
      fun x y h => hf (Subtype.ext h)), Module.finrank_fin_fun]

omit [DecidableEq d] in
/-- **At generic weights of the blocks** every block has a space of flat directions of dimension
`sym ℓ`, and no change of basis of its output is without effect. -/
theorem generically_blocks {n : ℕ} {b : Fin n → Block d} {κ : Fin n → Link} {sym : Fin n → ℕ}
    {χ : Normalization} (hs : ∀ ℓ, (b ℓ).HasSymmetries (χ.lie d) (κ ℓ) (sym ℓ))
    (hp : ∀ ℓ, (b ℓ).Passes (χ.dim (Fintype.card d)) (κ ℓ) (sym ℓ)) :
    Generically fun w : BlockWts b => ∀ ℓ, (∃ W : Submodule ℝ (b ℓ).Wt,
        Module.finrank ℝ W = sym ℓ ∧ ∀ η ∈ W, ∀ (T : ℕ) (h : Matrix (Fin T) d ℝ),
          fderiv ℝ (fun q' => (b ℓ).out T q' h) (w ℓ) η = 0)
      ∧ ∀ Z : Matrix d d ℝ, (∀ h, (b ℓ).out 2 (w ℓ) h * Z = 0) → Z = 0 := by
  classical
  refine Generically.all fun ℓ => ?_
  have h1 := ((hs ℓ).generic_flat.and
    (generically_out_mul_eq_zero ((hs ℓ).analytic 2) (hp ℓ))).comp_linearMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (b ℓ).Wt) ℓ)
      fun q => ⟨Pi.single (M := fun ℓ => (b ℓ).Wt) ℓ q,
        Pi.single_eq_same (M := fun ℓ => (b ℓ).Wt) ℓ q⟩
  refine h1.mono fun w hw => ⟨?_, hw.2⟩
  obtain ⟨V, hV, hV'⟩ := hw.1
  obtain ⟨W, hW, hW'⟩ := exists_le_finrank_eq V hV
  exact ⟨W, hW', fun η hη => hV' η (hW hη)⟩

omit [DecidableEq d] in
/-- **Changes of basis that no weights take back are zero:** if the weights of every block stand
still although the hidden states move by `h Z_ℓ`, and `Z_0 = 0`, then all `Z_ℓ` and all motions
inside the blocks are zero. -/
theorem eq_zero_of_chain {n : ℕ} {b : Fin n → Block d} {w : BlockWts b}
    (hO : ∀ ℓ, ∀ Z : Matrix d d ℝ, (∀ h, (b ℓ).out 2 (w ℓ) h * Z = 0) → Z = 0)
    {Z : Fin (n + 1) → Matrix d d ℝ} {r σ : BlockWts b}
    (hσ : ∀ ℓ (h : Matrix (Fin 2) d ℝ), fderiv ℝ (fun q => (b ℓ).out 2 q h) (w ℓ) (σ ℓ) = 0)
    (hr : ∀ ℓ (h : Matrix (Fin 2) d ℝ), fderiv ℝ (fun q => (b ℓ).out 2 q h) (w ℓ) (r ℓ)
      + fderiv ℝ ((b ℓ).out 2 (w ℓ)) h (h * Z ℓ.castSucc) = (b ℓ).out 2 (w ℓ) h * Z ℓ.succ)
    (h0 : Z 0 = 0) (h : ∀ ℓ, r ℓ + σ ℓ = 0) : ∀ ℓ, Z ℓ = 0 := by
  intro ℓ
  induction ℓ using Fin.induction with
  | zero => exact h0
  | succ ℓ ih =>
    refine hO ℓ _ fun X => ?_
    have h2 := congrArg (fderiv ℝ (fun q => (b ℓ).out 2 q X) (w ℓ)) (h ℓ)
    rw [map_add, hσ ℓ X, add_zero, map_zero] at h2
    rw [← hr ℓ X, h2, ih, Matrix.mul_zero, map_zero, add_zero]

open Classical in
/-- **The tuples if the first layer has no skip,** and the number of those that tied weights
allow. -/
theorem generically_symData {b : Fin (L + 1) → Block d} {κ : Fin (L + 1) → Link}
    {sym : Fin (L + 1) → ℕ} {χ χ₀ : Normalization} (hχ : χ.Pos) (hχ₀ : χ₀.Pos)
    (hχχ₀ : χ₀ = .none ↔ χ = .none) (T : ℕ)
    (hs : ∀ ℓ, (b ℓ).HasSymmetries (χ.lie d) (κ ℓ) (sym ℓ))
    (hp : ∀ ℓ, (b ℓ).Passes (χ.dim (Fintype.card d)) (κ ℓ) (sym ℓ))
    (h0 : (b 0).ReadsWords (κ 0).plain χ₀) (ht : ¬ (κ 0).tied) :
    Generically fun w : BlockWts b => ∃ S : SymData β b χ χ₀ T w,
      Module.finrank ℝ S.Tup = Fintype.card d ^ 2 + Fintype.card d
        + (laterFree κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
      ∧ Module.finrank ℝ S.tied = laterFree κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ
        + if χ = .none then Fintype.card d else 0 := by
  have hb := fun ℓ => (hs ℓ).analytic
  obtain ⟨K₁, _, _, _, S₁, hS₁, hS₁0, hrel₁, hK₁⟩ := exists_laterSegments κ ht (χ.lie d)
  obtain ⟨K, -, hK⟩ := exists_le_finrank_eq
    (n := laterFree κ * Module.finrank ℝ (χ.lie d)) (⊤ : Submodule ℝ K₁) (by rwa [finrank_top])
  rw [Normalization.finrank_lie] at hK
  refine (generically_blocks hs hp).mono fun w hw => ?_
  choose hW hO using hw
  choose W hWdim hWflat using hW
  choose ρ hρ using fun ℓ => (hs ℓ).changeOfBasis (w ℓ)
  obtain ⟨τ, hτ⟩ := h0.absorbs (w 0)
  -- the matrix `Z_k` of the hidden state `k`
  let Z : Fin (L + 1 + 1) → K →ₗ[ℝ] Matrix d d ℝ := fun k =>
    (χ.lie d).subtype ∘ₗ LinearMap.proj k ∘ₗ S₁ ∘ₗ K.subtype
  have hZ0 : ∀ ζ, Z 0 ζ = 0 := fun ζ => congrArg Subtype.val (hS₁0 ζ)
  have hZinj : ∀ ζ, (∀ k, Z k ζ = 0) → ζ = 0 := fun ζ h => Subtype.ext (hS₁ (by
    rw [ZeroMemClass.coe_zero, map_zero]
    exact funext fun k => Subtype.ext (h k)))
  have hmove : ∀ ζ ℓ (T : ℕ) (h : Matrix (Fin T) d ℝ),
      fderiv ℝ (fun q => (b ℓ).out T q h) (w ℓ) (ρ ℓ (Z ℓ.castSucc ζ, Z ℓ.succ ζ))
        + fderiv ℝ ((b ℓ).out T (w ℓ)) h (h * Z ℓ.castSucc ζ)
          = (b ℓ).out T (w ℓ) h * Z ℓ.succ ζ := fun ζ ℓ T h =>
    hρ ℓ _ (S₁ ζ ℓ.castSucc).2 _ (S₁ ζ ℓ.succ).2 (hrel₁ ζ ℓ) T h
  -- the space of the tuples, and the motion of the blocks
  let M : Type := (Matrix d d ℝ × (d → ℝ)) × K × ∀ ℓ, W ℓ
  let πK : M →ₗ[ℝ] K := LinearMap.fst ℝ K (∀ ℓ, W ℓ) ∘ₗ LinearMap.snd ℝ _ _
  let πW : ∀ ℓ, M →ₗ[ℝ] (b ℓ).Wt := fun ℓ => (W ℓ).subtype ∘ₗ LinearMap.proj ℓ ∘ₗ
    LinearMap.snd ℝ K (∀ ℓ, W ℓ) ∘ₗ LinearMap.snd ℝ _ _
  let τ' : ∀ ℓ, (Matrix d d ℝ × (d → ℝ)) →ₗ[ℝ] (b ℓ).Wt := Fin.cons τ fun _ => 0
  let lw : M →ₗ[ℝ] BlockWts b := LinearMap.pi fun ℓ =>
    τ' ℓ ∘ₗ LinearMap.fst ℝ _ _ + (ρ ℓ ∘ₗ ((Z ℓ.castSucc).prod (Z ℓ.succ)) ∘ₗ πK + πW ℓ)
  have hlw : ∀ p ℓ, lw p ℓ = τ' ℓ p.1
      + (ρ ℓ (Z ℓ.castSucc p.2.1, Z ℓ.succ p.2.1) + (p.2.2 ℓ : (b ℓ).Wt)) := fun _ _ => rfl
  have hlw0 : ∀ p, lw p 0 = τ p.1
      + (ρ 0 (Z 0 p.2.1, Z (Fin.succ 0) p.2.1) + (p.2.2 0 : (b 0).Wt)) := fun _ => rfl
  have hlws : ∀ p (ℓ : Fin L), lw p ℓ.succ
      = ρ ℓ.succ (Z ℓ.succ.castSucc p.2.1, Z ℓ.succ.succ p.2.1) + (p.2.2 ℓ.succ : (b ℓ.succ).Wt) :=
    fun _ _ => zero_add _
  let S : SymData β b χ χ₀ T w :=
    { Tup := M
      lw := lw
      start := LinearMap.fst ℝ _ _
      ZL := Z (Fin.last (L + 1)) ∘ₗ πK
      aL := 0
      inj := by
        intro p h1 h2
        have h2' : p.1 = 0 := h2
        have h3 : ∀ ℓ, ρ ℓ (Z ℓ.castSucc p.2.1, Z ℓ.succ p.2.1) + (p.2.2 ℓ : (b ℓ).Wt) = 0 := by
          intro ℓ
          have h4 : lw p ℓ = 0 := congrFun h1 ℓ
          rw [hlw, h2', map_zero, zero_add] at h4
          exact h4
        have h5 := eq_zero_of_chain (w := w) hO (Z := fun k => Z k p.2.1)
          (r := fun ℓ => ρ ℓ (Z ℓ.castSucc p.2.1, Z ℓ.succ p.2.1))
          (σ := fun ℓ => (p.2.2 ℓ : (b ℓ).Wt)) (fun ℓ h => hWflat ℓ _ (p.2.2 ℓ).2 2 h)
          (fun ℓ h => hmove p.2.1 ℓ 2 h) (hZ0 _) h3
        refine Prod.ext h2' (Prod.ext (hZinj _ h5) (funext fun ℓ => Subtype.ext ?_))
        have h6 := h3 ℓ
        have h7 : Z ℓ.castSucc p.2.1 = 0 := h5 _
        have h8 : Z ℓ.succ p.2.1 = 0 := h5 _
        rw [h7, h8, Prod.mk_zero_zero, map_zero, zero_add] at h6
        exact h6
      flat := by
        intro V O _ _ _ E E' D p hE c
        refine fderiv_readFam_eq_zero hb hχ T ((E, w), D)
          ((E', lw p), endMove D (Z (Fin.last (L + 1)) p.2.1) + biasMove D 0) c
          (Z := fun k => Z k.succ p.2.1) (S₁ p.2.1 (Fin.last (L + 1))).2 ?_ (fun ℓ h => ?_) ?_ ?_
        · -- the table and `τ(Z, a)` together do not move the first block
          have h2 := hτ p.1.1 p.1.2 T (E.submatrix c id) (E'.submatrix c id) (by
            rw [fderiv_map_submatrix hχ₀, hE]
            exact (affL_submatrix χ₀ E c p.1).symm)
          have h3 := hmove p.2.1 0 T (E.submatrix c id)
          have h4 : Z (Fin.castSucc 0) p.2.1 = 0 := hZ0 _
          rw [h4, Matrix.mul_zero, map_zero, add_zero] at h3
          show fderiv ℝ (fun q => (b 0).out T q (E.submatrix c id)) (w 0) (lw p 0) + _ = _
          rw [hlw0, map_add, map_add, hWflat 0 _ (p.2.2 0).2, add_zero, add_right_comm]
          refine (congrArg (· + _) h2).trans ((zero_add _).trans ?_)
          rw [← h4] at h3
          exact h3
        · show fderiv ℝ (fun q => (b ℓ.succ).out T q h) (w ℓ.succ) (lw p ℓ.succ) + _ = _
          rw [hlws, map_add, hWflat ℓ.succ _ (p.2.2 ℓ.succ).2, add_zero]
          exact hmove p.2.1 ℓ.succ T h
        · rw [map_zero, add_zero]
          rfl
        · intro i j
          rw [map_zero, add_zero]
          rfl }
  have hsum : Module.finrank ℝ (∀ ℓ, W ℓ) = ∑ ℓ, sym ℓ := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun ℓ _ => hWdim ℓ
  refine ⟨S, ?_, ?_⟩
  · show Module.finrank ℝ M = _
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_matrix,
      Module.finrank_self, mul_one, Module.finrank_pi, hK, hsum, sq]
  -- the tuples that tied weights allow: `Z_0` and `a_0` are given by the rest
  let j : ((K × ∀ ℓ, W ℓ) × (d → ℝ)) →ₗ[ℝ] M × (d → ℝ) :=
    ((negT ∘ₗ (Z (Fin.last (L + 1)) ∘ₗ LinearMap.fst ℝ K (∀ ℓ, W ℓ)).prodMap LinearMap.id).prod
      (LinearMap.fst ℝ (K × ∀ ℓ, W ℓ) (d → ℝ))).prod (LinearMap.snd ℝ (K × ∀ ℓ, W ℓ) (d → ℝ))
  have hj : ∀ q, j q = ((negT (Z (Fin.last (L + 1)) q.1.1, q.2), q.1), q.2) := fun _ => rfl
  by_cases hχn : χ = .none
  · -- without normalization the column is free
    rw [ite_eq_left hχn]
    have hχ₀n := hχχ₀.2 hχn
    have h1 : S.tied = LinearMap.range j := by
      ext p
      refine (S.mem_tied p).trans ?_
      have h2 := forall_bothL_none (Z (Fin.last (L + 1)) p.1.2.1) p.2 p.1.1
      constructor
      · intro h
        refine ⟨(p.1.2, p.2), Prod.ext (Prod.ext (h2.1 ?_).symm rfl) rfl⟩
        intro e
        have h3 := h e
        subst hχ₀n
        exact h3
      · rintro ⟨q, rfl⟩ e
        have h3 := (forall_bothL_none (Z (Fin.last (L + 1)) q.1.1) q.2 _).2 rfl e
        subst hχ₀n
        exact h3
    have h2 : Function.Injective j := fun q q' h =>
      Prod.ext (congrArg (fun z => z.1.2) h) (congrArg (fun z => z.2) h)
    rw [h1, LinearMap.finrank_range_of_inj h2, Module.finrank_prod, Module.finrank_prod, hK, hsum,
      Module.finrank_pi]
  · -- under RMSNorm it is zero
    rw [ite_eq_right hχn, add_zero]
    obtain ⟨ε₀, rfl⟩ : ∃ ε, χ₀ = .rms ε := by
      cases χ₀ with
      | none => exact absurd (hχχ₀.1 rfl) hχn
      | rms ε => exact ⟨ε, rfl⟩
    have hlie : ∀ ζ, Z (Fin.last (L + 1)) ζ ∈ (Normalization.rms ε₀).lie d := fun ζ => by
      have h1 := (S₁ ζ (Fin.last (L + 1))).2
      cases χ with
      | none => exact absurd rfl hχn
      | rms ε => exact h1
    let j' : (K × ∀ ℓ, W ℓ) →ₗ[ℝ] M × (d → ℝ) := j ∘ₗ LinearMap.inl ℝ _ _
    have h1 : S.tied = LinearMap.range j' := by
      ext p
      refine (S.mem_tied p).trans
        ((forall_bothL_rms hχ₀ (hlie p.1.2.1) p.2 p.1.1).trans ⟨fun h => ?_, ?_⟩)
      · exact ⟨p.1.2, Prod.ext (Prod.ext h.2.symm rfl) h.1.symm⟩
      · rintro ⟨q, rfl⟩
        exact ⟨rfl, rfl⟩
    have h2 : Function.Injective j' := fun q q' h => congrArg (fun z => z.1.2) h
    rw [h1, LinearMap.finrank_range_of_inj h2, Module.finrank_prod, hK, hsum]

open Classical in
/-- If all layers have identity skips, the only free segment is that of `h_0`, if it is free. -/
theorem freeSegments_of_tied {n : ℕ} {κ : Fin n → Link} (ht : ∀ ℓ, (κ ℓ).tied) :
    freeSegments κ = if firstFree κ then 1 else 0 := by
  have h1 : laterFree κ = 0 := by
    rw [laterFree]
    have : IsEmpty {k : Fin (n + 1) // k ≠ 0 ∧ StartsSegment κ k ∧ FreeFrom κ k} := ⟨by
      rintro ⟨k, hk, hs, -⟩
      obtain ⟨ℓ, rfl⟩ := Fin.exists_succ_eq.2 hk
      exact hs ℓ rfl (ht ℓ)⟩
    exact Nat.card_of_isEmpty
  rw [freeSegments_eq, h1, zero_add]

omit [DecidableEq d] in
/-- One change of basis for every free segment, as a space of dimension `F dim 𝔤`. -/
theorem exists_allSegments {n : ℕ} (κ : Fin n → Link) (𝔤 : Submodule ℝ (Matrix d d ℝ)) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Module ℝ K) (_ : FiniteDimensional ℝ K)
      (S : K →ₗ[ℝ] (Fin (n + 1) → 𝔤)), Function.Injective S
      ∧ (∀ ζ ℓ, (κ ℓ).Rel (S ζ ℓ.castSucc : Matrix d d ℝ) (S ζ ℓ.succ : Matrix d d ℝ))
      ∧ Module.finrank ℝ K = freeSegments κ * Module.finrank ℝ 𝔤 := by
  classical
  obtain ⟨S, hS, hrel⟩ := exists_segments κ 𝔤
  refine ⟨_, inferInstance, inferInstance, inferInstance, S, hS, hrel, ?_⟩
  have hF : freeSegments κ = Fintype.card {k : Fin (n + 1) // StartsSegment κ k ∧ FreeFrom κ k} :=
    Nat.card_eq_fintype_card
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, ← hF, smul_eq_mul]

open Classical in
/-- **The tuples if all layers have identity skips** and the readout has a bias, and the number of
those that tied weights allow. -/
theorem generically_symData_identity [Nonempty β] {n : ℕ} {b : Fin n → Block d}
    {κ : Fin n → Link} {sym : Fin n → ℕ} {χ : Normalization} (hχ : χ.Pos) (T : ℕ)
    (hs : ∀ ℓ, (b ℓ).HasSymmetries (χ.lie d) (κ ℓ) (sym ℓ))
    (hp : ∀ ℓ, (b ℓ).Passes (χ.dim (Fintype.card d)) (κ ℓ) (sym ℓ)) (ht : ∀ ℓ, (κ ℓ).tied)
    {A : ∀ ℓ, (b ℓ).Wt → Matrix d d ℝ} (hA : χ = .none → ∀ ℓ, (b ℓ).HasShifts (A ℓ)) :
    Generically fun w : BlockWts b => ∃ S : SymData β b χ .none T w,
      Module.finrank ℝ S.Tup = freeSegments κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ
        + (if χ = .none then Fintype.card d else 0)
      ∧ Module.finrank ℝ S.tied
        = (if firstFree κ then Fintype.card d * (Fintype.card d - 1) / 2 else 0) + ∑ ℓ, sym ℓ
          + if χ = .none then Fintype.card d else 0 := by
  have hb := fun ℓ => (hs ℓ).analytic
  obtain ⟨K, _, _, _, S₁, hS₁, hrel₁, hK⟩ := exists_allSegments κ (χ.lie d)
  rw [Normalization.finrank_lie] at hK
  refine (generically_blocks hs hp).mono fun w hw => ?_
  choose hW hO using hw
  choose W hWdim hWflat using hW
  choose ρ hρ using fun ℓ => (hs ℓ).changeOfBasis (w ℓ)
  -- the rows `a` by which the word vectors can move, and the motions `a P_ℓ` of the hidden states
  obtain ⟨𝒜, P, τ, h𝒜, hP0, hτ, hPχ⟩ : ∃ (𝒜 : Submodule ℝ (d → ℝ))
      (P : Fin (n + 1) → Matrix d d ℝ) (τ : ∀ ℓ, (d → ℝ) →ₗ[ℝ] (b ℓ).Wt),
      Module.finrank ℝ 𝒜 = (if χ = .none then Fintype.card d else 0) ∧ P 0 = 1
      ∧ (∀ a ∈ 𝒜, ∀ ℓ (T : ℕ) (h : Matrix (Fin T) d ℝ),
        fderiv ℝ (fun q => (b ℓ).out T q h) (w ℓ) (τ ℓ (a ᵥ* P ℓ.castSucc))
          + fderiv ℝ ((b ℓ).out T (w ℓ)) h (Matrix.of fun _ => a ᵥ* P ℓ.castSucc)
            = Matrix.of fun _ => a ᵥ* P ℓ.succ)
      ∧ (∀ a ∈ 𝒜, χ = .none ∨ a ᵥ* P (Fin.last n) = 0) := by
    by_cases hsh : χ = .none
    · choose τ hτ using fun ℓ => hA hsh ℓ (w ℓ)
      refine ⟨⊤, skipProd A w, τ, ?_, rfl, fun a _ ℓ T h => ?_, fun _ _ => Or.inl hsh⟩
      · rw [ite_eq_left hsh, finrank_top, Module.finrank_pi]
      · have e : a ᵥ* skipProd A w ℓ.succ = (a ᵥ* skipProd A w ℓ.castSucc) ᵥ* A ℓ (w ℓ) :=
          (Matrix.vecMul_vecMul _ _ _).symm
        rw [e]
        exact hτ ℓ _ T h
    · refine ⟨⊥, fun _ => 1, fun _ => 0, ?_, rfl, fun a ha ℓ T h => ?_, fun a ha => Or.inr ?_⟩
      · rw [ite_eq_right hsh, finrank_bot]
      · rw [(Submodule.mem_bot ℝ).1 ha, Matrix.zero_vecMul]
        have e : (Matrix.of fun _ => (0 : d → ℝ) : Matrix (Fin T) d ℝ) = 0 := rfl
        rw [e, LinearMap.zero_apply, map_zero, map_zero, add_zero]
      · rw [(Submodule.mem_bot ℝ).1 ha, Matrix.zero_vecMul]
  -- the matrix `Z_k` of the hidden state `k`; all are equal
  let Z : Fin (n + 1) → K →ₗ[ℝ] Matrix d d ℝ := fun k =>
    (χ.lie d).subtype ∘ₗ LinearMap.proj k ∘ₗ S₁
  have hZ : ∀ ζ k, Z k ζ = Z 0 ζ := by
    intro ζ k
    induction k using Fin.induction with
    | zero => rfl
    | succ k ih => exact ((hrel₁ ζ k).2 (ht k)).trans ih
  have hZinj : ∀ ζ, Z 0 ζ = 0 → ζ = 0 := fun ζ h => hS₁ (by
    rw [map_zero]
    exact funext fun k => Subtype.ext ((hZ ζ k).trans h))
  have hmove : ∀ ζ ℓ (T : ℕ) (h : Matrix (Fin T) d ℝ),
      fderiv ℝ (fun q => (b ℓ).out T q h) (w ℓ) (ρ ℓ (Z ℓ.castSucc ζ, Z ℓ.succ ζ))
        + fderiv ℝ ((b ℓ).out T (w ℓ)) h (h * Z ℓ.castSucc ζ)
          = (b ℓ).out T (w ℓ) h * Z ℓ.succ ζ := fun ζ ℓ T h =>
    hρ ℓ _ (S₁ ζ ℓ.castSucc).2 _ (S₁ ζ ℓ.succ).2 (hrel₁ ζ ℓ) T h
  let R : Fin (n + 1) → 𝒜 →ₗ[ℝ] (d → ℝ) := fun k => (P k).vecMulLinear ∘ₗ 𝒜.subtype
  have hR0 : ∀ a, R 0 a = (a : d → ℝ) := fun a => by
    show (a : d → ℝ) ᵥ* P 0 = a
    rw [hP0, Matrix.vecMul_one]
  -- the space of the tuples, and the motion of the blocks
  let M : Type := K × 𝒜 × ∀ ℓ, W ℓ
  let πK : M →ₗ[ℝ] K := LinearMap.fst ℝ K (𝒜 × ∀ ℓ, W ℓ)
  let πA : M →ₗ[ℝ] 𝒜 := LinearMap.fst ℝ 𝒜 (∀ ℓ, W ℓ) ∘ₗ LinearMap.snd ℝ K _
  let πW : ∀ ℓ, M →ₗ[ℝ] (b ℓ).Wt := fun ℓ => (W ℓ).subtype ∘ₗ LinearMap.proj ℓ ∘ₗ
    LinearMap.snd ℝ 𝒜 (∀ ℓ, W ℓ) ∘ₗ LinearMap.snd ℝ K _
  let lw : M →ₗ[ℝ] BlockWts b := LinearMap.pi fun ℓ =>
    ρ ℓ ∘ₗ ((Z ℓ.castSucc).prod (Z ℓ.succ)) ∘ₗ πK + (τ ℓ ∘ₗ R ℓ.castSucc ∘ₗ πA + πW ℓ)
  have hlw : ∀ (p : M) ℓ, lw p ℓ = ρ ℓ (Z ℓ.castSucc p.1, Z ℓ.succ p.1)
      + (τ ℓ (R ℓ.castSucc p.2.1) + (p.2.2 ℓ : (b ℓ).Wt)) := fun _ _ => rfl
  let S : SymData β b χ .none T w :=
    { Tup := M
      lw := lw
      start := (Z 0 ∘ₗ πK).prod (R 0 ∘ₗ πA)
      ZL := Z (Fin.last n) ∘ₗ πK
      aL := R (Fin.last n) ∘ₗ πA
      inj := by
        intro p h1 h2
        have h3 : p.1 = 0 := hZinj _ (congrArg Prod.fst h2)
        have h4 : p.2.1 = 0 := Subtype.ext ((hR0 _).symm.trans (congrArg Prod.snd h2))
        refine Prod.ext h3 (Prod.ext h4 (funext fun ℓ => Subtype.ext ?_))
        have h5 : lw p ℓ = 0 := congrFun h1 ℓ
        rw [hlw, h3, h4, map_zero, map_zero, map_zero, map_zero, Prod.mk_zero_zero, map_zero,
          zero_add, zero_add] at h5
        exact h5
      flat := by
        intro V O _ _ _ E E' D p hE c
        rw [fderiv_none_map] at hE
        refine fderiv_readFam_eq_zero_of_shift hb hχ T ((E, w), D)
          ((E', lw p), endMove D (Z (Fin.last n) p.1) + biasMove D (R (Fin.last n) p.2.1)) c
          (Z := fun k => Z k p.1) (a := fun k => R k p.2.1) (S₁ p.1 (Fin.last n)).2
          (hPχ _ p.2.1.2) hE (fun ℓ h => ?_) (add_zero _) fun j => ?_
        · show fderiv ℝ (fun q => (b ℓ).out T q h) (w ℓ) (lw p ℓ) + _ = _
          rw [hlw, map_add, map_add, hWflat ℓ _ (p.2.2 ℓ).2, add_zero, map_add,
            add_add_add_comm]
          exact congrArg₂ (· + ·) (hmove p.1 ℓ T h) (hτ _ p.2.1.2 ℓ T h)
        · refine Eq.trans ?_ (sum_biasMove D (R (Fin.last n) p.2.1) (Or.inl inferInstance) j)
          exact Finset.sum_congr rfl fun i _ => zero_add _ }
  have hsum : Module.finrank ℝ (∀ ℓ, W ℓ) = ∑ ℓ, sym ℓ := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun ℓ _ => hWdim ℓ
  refine ⟨S, ?_, ?_⟩
  · show Module.finrank ℝ M = _
    rw [Module.finrank_prod, Module.finrank_prod, hK, h𝒜, hsum]
    omega
  -- the tuples that tied weights allow: `Z_0` is antisymmetric, and the column is the row `a`
  let K' : Submodule ℝ K := (Skips.antisymmetric d).comap (Z 0)
  have hK' : Module.finrank ℝ K'
      = if firstFree κ then Fintype.card d * (Fintype.card d - 1) / 2 else 0 := by
    rw [freeSegments_of_tied ht] at hK
    by_cases hf : firstFree κ
    · rw [ite_eq_left hf, one_mul] at hK
      rw [ite_eq_left hf, ← Skips.finrank_antisymmetric (d := d)]
      -- `ζ ↦ Z_0` maps onto `𝔤`, which contains the antisymmetric matrices
      let e : K →ₗ[ℝ] χ.lie d := LinearMap.proj 0 ∘ₗ S₁
      have he : Function.Injective e := (injective_iff_map_eq_zero _).2 fun ζ h =>
        hZinj ζ (congrArg Subtype.val h)
      have he' : Function.Surjective e :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (by rw [hK, Normalization.finrank_lie])).1 he
      have hlie : ∀ X ∈ Skips.antisymmetric d, X ∈ χ.lie d := fun X hX => by
        cases χ with
        | none => exact Submodule.mem_top
        | rms ε => exact hX
      let l : K' →ₗ[ℝ] Skips.antisymmetric d := (Z 0).restrict fun _ h => h
      refine (LinearEquiv.ofBijective l ⟨fun ζ ζ' h => ?_, fun X => ?_⟩).finrank_eq
      · have h1 : ((l ζ : Skips.antisymmetric d) : Matrix d d ℝ) = l ζ' := congrArg Subtype.val h
        have h2 : e ζ.1 = e ζ'.1 := Subtype.ext h1
        exact Subtype.ext (he h2)
      · obtain ⟨ζ, hζ⟩ := he' ⟨X, hlie X X.2⟩
        have h1 : Z 0 ζ = X := congrArg Subtype.val hζ
        exact ⟨⟨ζ, show Z 0 ζ ∈ Skips.antisymmetric d from h1 ▸ X.2⟩, Subtype.ext h1⟩
    · rw [ite_eq_right hf, zero_mul] at hK
      rw [ite_eq_right hf]
      exact Nat.eq_zero_of_le_zero ((Submodule.finrank_le K').trans hK.le)
  let j : (K' × 𝒜 × ∀ ℓ, W ℓ) →ₗ[ℝ] M × (d → ℝ) :=
    (K'.subtype.prodMap LinearMap.id).prod
      (𝒜.subtype ∘ₗ LinearMap.fst ℝ 𝒜 (∀ ℓ, W ℓ) ∘ₗ LinearMap.snd ℝ K' _)
  have h1 : S.tied = LinearMap.range j := by
    ext p
    refine (S.mem_tied p).trans
      ((forall_bothL_none (Z (Fin.last n) p.1.1) p.2 (Z 0 p.1.1, R 0 p.1.2.1)).trans ⟨?_, ?_⟩)
    · intro h
      have h2 : Z 0 p.1.1 = -(Z (Fin.last n) p.1.1)ᵀ := congrArg Prod.fst h
      have h3 : R 0 p.1.2.1 = p.2 := congrArg Prod.snd h
      rw [hZ _ (Fin.last n)] at h2
      have h4 : (Z 0 p.1.1)ᵀ = -Z 0 p.1.1 := neg_eq_iff_eq_neg.1 h2.symm
      exact ⟨(⟨p.1.1, h4⟩, p.1.2), Prod.ext rfl ((hR0 _).symm.trans h3)⟩
    · rintro ⟨q, rfl⟩
      have h4 : (Z 0 q.1)ᵀ = -Z 0 q.1 := q.1.2
      refine Prod.ext ?_ (hR0 _)
      show Z 0 q.1 = -(Z (Fin.last n) q.1)ᵀ
      rw [hZ _ (Fin.last n), h4, neg_neg]
  have h2 : Function.Injective j := fun q q' h =>
    Prod.ext (Subtype.ext (congrArg (fun z => z.1.1) h)) (congrArg (fun z => z.1.2) h)
  rw [h1, LinearMap.finrank_range_of_inj h2, Module.finrank_prod, Module.finrank_prod, hK', h𝒜,
    hsum]
  omega

end WordNetwork

omit [Fintype V] in
open Classical in
/-- **Tied weights, no skip at the first layer.** -/
theorem exists_ae_funDimWords_tied [Subsingleton β] {b : Fin (L + 1) → Block d}
    {κ : Fin (L + 1) → Link} {sym : Fin (L + 1) → ℕ} {χ χ₀ : Normalization} (hχ : χ.Pos)
    (hχ₀ : χ₀.Pos) (hχχ₀ : χ₀ = .none ↔ χ = .none) {T : ℕ} (hT : 2 ≤ T)
    (hs : ∀ ℓ, (b ℓ).HasSymmetries (χ.lie d) (κ ℓ) (sym ℓ))
    (hp : ∀ ℓ, (b ℓ).Passes (χ.dim (Fintype.card d)) (κ ℓ) (sym ℓ))
    (he : ∀ ℓ : Fin L, (b ℓ.succ).EverywhereRegular)
    (h0 : (b 0).ReadsWords (κ 0).plain χ₀) (ht : ¬ (κ 0).tied) (hsym : sym 0 = 0) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (μ : Measure (ReadParams (Matrix V d ℝ × BlockWts b) β V)) [μ.IsAddHaarMeasure],
        ∀ᵐ θ ∂μ, funDimWords (tiedFam β (wordRead b χ T)) θ
            + (laterFree κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ
              + (if χ = .none then Fintype.card d else 0) + Fintype.card β)
          = Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) β V) := by
  have : NeZero T := ⟨by omega⟩
  refine exists_ae_tied_of_symData (fun ℓ => (hs ℓ).analytic) hχ hχ₀ ?_
    (generically_symData hχ hχ₀ hχχ₀ T hs hp h0 ht)
  obtain ⟨n₀, hn₀⟩ := exists_ae_funDimWords_wordRead (β := β) hχ hχ₀ hT hs hp he h0 ht hsym
  exact ⟨n₀, fun V _ _ hV O _ _ μ _ => (hn₀ V hV O μ).2⟩

omit [Fintype V] in
open Classical in
/-- **Tied weights, identity skips at all layers,** with a bias in the readout. -/
theorem exists_ae_funDimWords_tied_identity [Subsingleton β] [Nonempty β]
    {b : Fin (L + 1) → Block d} {κ : Fin (L + 1) → Link} {sym : Fin (L + 1) → ℕ}
    {χ χ₀ : Normalization} (hχ : χ.Pos) (hχχ₀ : χ₀ = .none ↔ χ = .none) {T : ℕ}
    (hT : 2 ≤ T) (hs : ∀ ℓ, (b ℓ).HasSymmetries (χ.lie d) (κ ℓ) (sym ℓ))
    (hp : ∀ ℓ, (b ℓ).Passes (χ.dim (Fintype.card d)) (κ ℓ) (sym ℓ))
    (he : ∀ ℓ : Fin L, (b ℓ.succ).EverywhereRegular)
    (h0 : (b 0).ReadsWordsSkip (κ 0) χ₀) (ht : ∀ ℓ, (κ ℓ).tied) (hsym : sym 0 = 0)
    {A : ∀ ℓ, (b ℓ).Wt → Matrix d d ℝ} (hA : χ = .none → ∀ ℓ, (b ℓ).HasShifts (A ℓ)) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (μ : Measure (ReadParams (Matrix V d ℝ × BlockWts b) β V)) [μ.IsAddHaarMeasure],
        ∀ᵐ θ ∂μ, funDimWords (tiedFam β (wordRead b χ T)) θ
            + ((if firstFree κ then Fintype.card d * (Fintype.card d - 1) / 2 else 0) + ∑ ℓ, sym ℓ
              + (if χ = .none then Fintype.card d else 0) + Fintype.card β)
          = Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) β V) := by
  have : NeZero T := ⟨by omega⟩
  refine exists_ae_tied_of_symData (fun ℓ => (hs ℓ).analytic) hχ (χ₁ := .none) trivial ?_
    (generically_symData_identity hχ T hs hp ht hA)
  obtain ⟨n₀, hn₀⟩ := exists_ae_funDimWords_wordRead_skip (β := β) hχ hχχ₀ hT hs hp he h0 hsym hA
    (absorbed := True) (fun _ => Or.inl inferInstance) fun h => absurd trivial h
  refine ⟨n₀, fun V _ _ hV O _ _ μ _ hO => ?_⟩
  have h1 := (hn₀ V hV O μ).2 hO
  simp only [and_true] at h1
  exact h1

end LSTM
