import LSTM.Words.Readout
import LSTM.Words.Regular
import LinearHybrid.Words.SkipMap

/-!
# Networks that read words

Paper, Proposition 8 (a) and (c), for a first layer without a skip, with the property
`Block.ReadsWords`, and any further layers, `Block`s with the properties of Theorem 1: "If the
vocabulary is large enough, with a bound that does not depend on `d_out`, then for almost all
weights the number of redundant parameters is `F dim 𝔤 + n_s` with the following changes. (a) If the
first layer has no skip, the free segment `{h_0}` contributes `d² + d` in the place of `dim 𝔤`. […]
(c) If the network ends with a softmax and `d_out ≥ d + 1`, there are `d` more, and one more if the
readout has a bias."

* `ae_funDimWords_wordRead_le`: Appendix C.1, "The maps described in the proposition […] preserve
  the function, and for almost all weights their directions are independent."
* `exists_ae_funDimWords_wordRead`: **Proposition 8 (a) and (c) for abstract blocks.** One bound on
  the vocabulary serves all numbers of outputs, with and without a softmax. As the segment `{h_0}`
  is free, `laterFree κ = F - 1`.
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {d β V dOut : Type} [Fintype d] [DecidableEq d] [Fintype β] [Fintype V] [DecidableEq V]
  [Fintype dOut] {L : ℕ}

/-! ### Helpers: the outputs on words -/

omit [Fintype d] [DecidableEq d] [DecidableEq V] [Fintype dOut] in
/-- The first hidden state of a sequence of words has the word vectors as its rows. -/
private theorem oneHot_mul_wnw {T : Type} [DecidableEq V] (c : T → V) (E : Matrix V d ℝ) :
    Skips.oneHot c * E = E.submatrix c id := by
  ext t j
  simp [Skips.oneHot, Matrix.mul_apply]

omit [DecidableEq d] [Fintype V] [DecidableEq V] [Fintype dOut] in
/-- The output of a readout with a bias: the product with the rows of the readout, plus the sum of
the rows of the bias. -/
private theorem withOnes_mul_wnw {T : Type} (h : Matrix T d ℝ) (D : Matrix (d ⊕ β) dOut ℝ) :
    withOnes β h * D = h * D.submatrix Sum.inl id
      + Matrix.of fun _ j => ∑ i : β, D (Sum.inr i) j := by
  ext t j
  simp [withOnes, Matrix.mul_apply, Fintype.sum_sum_type]

omit [DecidableEq d] [Fintype V] [DecidableEq V] [Fintype β] in
/-- The rows with further entries `1` are analytic if the rows are. -/
private theorem analyticOnNhd_withOnes_wnw [Fintype β] {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] {T : ℕ} {f : P → Matrix (Fin T) d ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) :
    AnalyticOnNhd ℝ (fun p => withOnes β (f p)) Set.univ := by
  refine fun p hp => AnalyticAt.pi fun t => AnalyticAt.pi fun i => ?_
  cases i with
  | inl i => exact analyticAt_entry (hf p hp) t i
  | inr i => exact analyticAt_const

omit [DecidableEq d] [DecidableEq V] in
/-- What the readout reads is analytic in the weights before it. -/
private theorem analyticOnNhd_wordRead_wnw {n : ℕ} {b : Fin n → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos) (T : ℕ) (x : Matrix (Fin T) V ℝ) :
    AnalyticOnNhd ℝ (fun p => wordRead b χ T p x) Set.univ := by
  have hw : ∀ ℓ, AnalyticOnNhd ℝ (fun p : Matrix V d ℝ × BlockWts b => p.2 ℓ) Set.univ :=
    fun ℓ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (b ℓ).Wt) ℓ).analyticOnNhd _).comp
      analyticOnNhd_snd (Set.mapsTo_univ _ _)
  exact (Normalization.analyticOnNhd_map hχ).comp
    (analyticOnNhd_hidden (fun ℓ => hb ℓ T) hw
      (Skips.analyticOnNhd_matrix_mul analyticOnNhd_const analyticOnNhd_fst) (Fin.last n))
    (Set.mapsTo_univ _ _)

/-- The weights before the readout, as a linear map of the parameters. -/
private noncomputable def preL_wnw (β : Type) [Fintype β] (dOut : Type) [Fintype dOut] {n : ℕ}
    (b : Fin n → Block d) :
    ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut →L[ℝ] (Matrix V d ℝ × BlockWts b) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- The readout, as a linear map of the parameters. -/
private noncomputable def endL_wnw (β : Type) [Fintype β] (dOut : Type) [Fintype dOut] {n : ℕ}
    (b : Fin n → Block d) :
    ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut →L[ℝ] Matrix (d ⊕ β) dOut ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

omit [DecidableEq d] [DecidableEq V] in
/-- The network is analytic in its parameters, for every input. -/
private theorem analyticOnNhd_readFam_wnw {n : ℕ} {b : Fin n → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos) (T : ℕ) (x : Matrix (Fin T) V ℝ) :
    AnalyticOnNhd ℝ (fun θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut =>
      readFam β (wordRead b χ T) θ x) Set.univ := by
  have h1 := (analyticOnNhd_wordRead_wnw hb hχ T x).comp
    ((preL_wnw β dOut b).analyticOnNhd Set.univ) (Set.mapsTo_univ _ _)
  exact Skips.analyticOnNhd_matrix_mul (analyticOnNhd_withOnes_wnw h1)
    ((endL_wnw β dOut b).analyticOnNhd Set.univ)

omit [DecidableEq d] in
/-- A direction is flat on all sequences of words if the output of every sequence stands still. -/
private theorem mem_ker_onWords_wnw {n : ℕ} {b : Fin n → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos) (T : ℕ)
    (θ η : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut) :
    η ∈ LinearMap.ker (fderiv ℝ (onWords (readFam β (wordRead b χ T))) θ).toLinearMap ↔
      ∀ c : Fin T → V,
        fderiv ℝ (fun θ => readFam β (wordRead b χ T) θ (Skips.oneHot c)) θ η = 0 := by
  have h1 : fderiv ℝ (onWords (readFam β (wordRead b χ T))) θ
      = ContinuousLinearMap.pi fun c =>
        fderiv ℝ (fun θ => readFam β (wordRead b χ T) θ (Skips.oneHot c)) θ :=
    fderiv_pi fun c =>
      (analyticOnNhd_readFam_wnw hb hχ T (Skips.oneHot c) _ (Set.mem_univ _)).differentiableAt
  rw [LinearMap.mem_ker]
  show fderiv ℝ (onWords (readFam β (wordRead b χ T))) θ η = 0 ↔ _
  rw [h1]
  exact funext_iff

/-! ### Helpers: the directions of the symmetries -/

/-- The map `(Z, a) ↦ χ₀(E) Z + a` of a table `E`, with `a` in every row. -/
private noncomputable def affL_wnw (χ₀ : Normalization) (E : Matrix V d ℝ) :
    (Matrix d d ℝ × (d → ℝ)) →ₗ[ℝ] Matrix V d ℝ where
  toFun p := χ₀.map E * p.1 + Matrix.of (fun _ => p.2)
  map_add' p q := by
    have e : (Matrix.of (fun _ : V => p.2 + q.2) : Matrix V d ℝ)
        = Matrix.of (fun _ => p.2) + Matrix.of (fun _ => q.2) := rfl
    show χ₀.map E * (p.1 + q.1) + Matrix.of (fun _ => p.2 + q.2) = _
    rw [e, Matrix.mul_add, add_add_add_comm]
  map_smul' c p := by
    have e : (Matrix.of (fun _ : V => c • p.2) : Matrix V d ℝ)
        = c • Matrix.of (fun _ => p.2) := rfl
    show χ₀.map E * (c • p.1) + Matrix.of (fun _ => c • p.2) = _
    rw [e, Matrix.mul_smul, ← smul_add]
    rfl

/-- **For generic tables with at least `d + 1` words** no map `e ↦ e Z + a` other than zero vanishes
on all normalized word vectors. -/
private theorem generically_affine_wnw {χ₀ : Normalization} (hχ₀ : χ₀.Pos)
    (hV : Fintype.card d + 1 ≤ Fintype.card V) :
    Generically fun E : Matrix V d ℝ => ∀ (Z : Matrix d d ℝ) (a : d → ℝ),
      χ₀.map E * Z + Matrix.of (fun _ => a) = 0 → Z = 0 ∧ a = 0 := by
  let J : Matrix V d ℝ → (Matrix d d ℝ × (d → ℝ)) →ₗ[ℝ] Matrix V d ℝ := affL_wnw χ₀
  have hJ : ∀ p, AnalyticOnNhd ℝ (fun E => J E p) Set.univ := fun p =>
    (Skips.analyticOnNhd_matrix_mul (Normalization.analyticOnNhd_map hχ₀)
      analyticOnNhd_const).add analyticOnNhd_const
  -- a table with the row `0` and the unit rows
  obtain ⟨ι⟩ : Nonempty (Option d ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_option]; exact hV)
  let E₀ : Matrix V d ℝ := Matrix.of fun v j => if v = ι (some j) then 1 else 0
  have hrow : ∀ v, ∃ c : ℝ, 0 < c ∧ χ₀.map E₀ v = c • E₀ v := fun v => by
    obtain ⟨c, hc, h⟩ := exists_map_const (T := Unit) hχ₀ (E₀ v)
    refine ⟨c (), hc (), ?_⟩
    have h1 := map_submatrix χ₀ E₀ fun _ : Unit => v
    exact (congrFun h1 ()).symm.trans (congrFun h ())
  have h0 : Function.Injective (J E₀) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have h1 : ∀ v j, (χ₀.map E₀ v ᵥ* p.1) j + p.2 j = 0 := fun v j =>
      congrFun (congrFun hp v) j
    -- the row `0` gives `a = 0`, the unit rows give `Z = 0`
    have ha : p.2 = 0 := by
      funext j
      obtain ⟨c, -, hc⟩ := hrow (ι none)
      have e : E₀ (ι none) = 0 := by
        funext j
        exact ite_eq_right fun h => by simpa using ι.injective h
      have h2 := h1 (ι none) j
      rw [hc, e, smul_zero, Matrix.zero_vecMul, Pi.zero_apply, zero_add] at h2
      exact h2
    refine Prod.ext (Matrix.ext fun i j => ?_) ha
    obtain ⟨c, hc0, hc⟩ := hrow (ι (some i))
    have e : E₀ (ι (some i)) = Pi.single i 1 := by
      funext j
      show (if ι (some i) = ι (some j) then (1 : ℝ) else 0) = _
      rw [Pi.single_apply]
      exact if_congr (by simp [ι.injective.eq_iff, eq_comm]) rfl rfl
    have h2 := h1 (ι (some i)) j
    rw [hc, e, ha, Pi.zero_apply, add_zero, Matrix.smul_vecMul, Matrix.single_one_vecMul] at h2
    exact (mul_eq_zero.1 h2).resolve_left hc0.ne'
  refine (generically_injective J hJ h0).mono fun E hE Z a h => ?_
  have h1 : ((Z, a) : Matrix d d ℝ × (d → ℝ)) = 0 := hE (h.trans (map_zero (J E)).symm)
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

omit [DecidableEq d] [DecidableEq V] in
/-- **The motion of the table** that moves the normalized word vectors by a given matrix. It is
linear in this matrix, and it acts row by row, also for the rows of a sequence of words. -/
private theorem exists_tableMotion_wnw {χ₀ : Normalization} (hχ₀ : χ₀.Pos) (E : Matrix V d ℝ) :
    ∃ m : Matrix V d ℝ →ₗ[ℝ] Matrix V d ℝ, Function.Injective m ∧
      ∀ (Y : Matrix V d ℝ) (T : ℕ) (c : Fin T → V),
        fderiv ℝ (χ₀.map : Matrix (Fin T) d ℝ → Matrix (Fin T) d ℝ) (E.submatrix c id)
          ((m Y).submatrix c id) = Y.submatrix c id := by
  let D : Matrix V d ℝ →ₗ[ℝ] Matrix V d ℝ :=
    (fderiv ℝ (χ₀.map : Matrix V d ℝ → Matrix V d ℝ) E).toLinearMap
  have hD : Function.Injective D := injective_fderiv_map hχ₀ E
  let e : Matrix V d ℝ ≃ₗ[ℝ] Matrix V d ℝ := LinearEquiv.ofInjectiveEndo D hD
  refine ⟨e.symm.toLinearMap, e.symm.injective, fun Y T c => ?_⟩
  have h0 : D (e.symm Y) = Y := e.apply_symm_apply Y
  -- the derivative along the line through `E`, for the whole table and for the sequence
  have h1 := hasDerivAt_comp_line (F := (χ₀.map : Matrix V d ℝ → Matrix V d ℝ))
    ((Normalization.analyticOnNhd_map hχ₀) E (Set.mem_univ _)).differentiableAt (e.symm Y)
  have h2 := hasDerivAt_comp_line (F := (χ₀.map : Matrix (Fin T) d ℝ → Matrix (Fin T) d ℝ))
    ((Normalization.analyticOnNhd_map hχ₀) (E.submatrix c id) (Set.mem_univ _)).differentiableAt
    ((e.symm Y).submatrix c id)
  have h3 : HasDerivAt (fun s : ℝ => (χ₀.map (E + s • e.symm Y)).submatrix c id)
      ((D (e.symm Y)).submatrix c id) 0 :=
    hasDerivAt_pi.2 fun t => hasDerivAt_pi.1 h1 (c t)
  rw [h0] at h3
  exact h2.unique (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
    map_submatrix χ₀ (E + s • e.symm Y) c))

omit [DecidableEq d] in
/-- **The directions of the symmetries are flat on words:** the motion of the table and that of the
first block together move `h_1` along `h_1 Z_1`, the other blocks turn `Z_ℓ` into `Z_{ℓ+1}`, and the
rows of the readout move along `-Z_L D`, but not those of the bias. -/
private theorem fderiv_readFam_eq_zero_wnw {b : Fin (L + 1) → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos) (T : ℕ)
    (θ η : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut) (c : Fin T → V)
    {Z : Fin (L + 1) → Matrix d d ℝ} (hZ : Z (Fin.last L) ∈ χ.lie d)
    (hfirst : fderiv ℝ (fun q => (b 0).out T q (θ.1.1.submatrix c id)) (θ.1.2 0) (η.1.2 0)
      + fderiv ℝ ((b 0).out T (θ.1.2 0)) (θ.1.1.submatrix c id) (η.1.1.submatrix c id)
        = (b 0).out T (θ.1.2 0) (θ.1.1.submatrix c id) * Z 0)
    (hstep : ∀ (ℓ : Fin L) (h : Matrix (Fin T) d ℝ),
      fderiv ℝ (fun q => (b ℓ.succ).out T q h) (θ.1.2 ℓ.succ) (η.1.2 ℓ.succ)
        + fderiv ℝ ((b ℓ.succ).out T (θ.1.2 ℓ.succ)) h (h * Z ℓ.castSucc)
          = (b ℓ.succ).out T (θ.1.2 ℓ.succ) h * Z ℓ.succ)
    (hDl : η.2.submatrix Sum.inl id = -(Z (Fin.last L) * θ.2.submatrix Sum.inl id))
    (hDr : ∀ i j, η.2 (Sum.inr i) j = 0) :
    fderiv ℝ (fun θ => readFam β (wordRead b χ T) θ (Skips.oneHot c)) θ η = 0 := by
  -- the line `γ` through `θ` along the direction, and its coordinates
  obtain ⟨γ, hγ0, hγ, hγE, hγw, hγD⟩ :
      ∃ γ : ℝ → ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut, γ 0 = θ
      ∧ HasDerivAt γ η 0 ∧ HasDerivAt (fun s => (γ s).1.1) η.1.1 0
      ∧ (∀ ℓ, HasDerivAt (fun s => (γ s).1.2 ℓ) (η.1.2 ℓ) 0)
      ∧ HasDerivAt (fun s => (γ s).2) η.2 0 :=
    ⟨fun s => θ + s • η, by simp only [zero_smul, add_zero], hasDerivAt_line θ η,
      hasDerivAt_line θ.1.1 η.1.1, fun ℓ => hasDerivAt_line (θ.1.2 ℓ) (η.1.2 ℓ),
      hasDerivAt_line θ.2 η.2⟩
  -- the word vectors of the sequence, and the first hidden state behind a block
  have hu : HasDerivAt (fun s => (γ s).1.1.submatrix c id) (η.1.1.submatrix c id) 0 :=
    hasDerivAt_pi.2 fun t => hasDerivAt_pi.1 hγE (c t)
  have h1 : HasDerivAt (fun s => (b 0).out T ((γ s).1.2 0) ((γ s).1.1.submatrix c id))
      ((b 0).out T ((γ 0).1.2 0) ((γ 0).1.1.submatrix c id) * Z 0) 0 := by
    have h := hasDerivAt_comp_prod ((hb 0 T) _ (Set.mem_univ _)).differentiableAt (hγw 0) hu
    refine h.congr_deriv ?_
    rw [hγ0]
    exact hfirst
  -- the last hidden state `h_L` moves along `h_L Z_L`, and `χ(h_L)` along `χ(h_L) Z_L`
  have hh := hasDerivAt_hidden (b := fun ℓ => b ℓ.succ) (w := fun s ℓ => (γ s).1.2 ℓ.succ)
    (w' := fun ℓ => η.1.2 ℓ.succ) (fun ℓ => hb ℓ.succ T) (fun ℓ => hγw ℓ.succ) h1
    (by rw [hγ0]; exact hstep) (Fin.last L)
  have hv := ((Normalization.analyticOnNhd_map (T := Fin T) (d := d) hχ) _
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hh
  have hv' := hv.congr_deriv (Normalization.fderiv_map_mul_of_mem_lie hχ _ hZ)
  -- the output does not move
  have hDl' : HasDerivAt (fun s => (γ s).2.submatrix Sum.inl id) (η.2.submatrix Sum.inl id) 0 :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.1 hγD (Sum.inl i)
  have hDr' : HasDerivAt (fun s => (Matrix.of fun _ j => ∑ i : β, (γ s).2 (Sum.inr i) j :
      Matrix (Fin T) dOut ℝ)) 0 0 := by
    refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun j => ?_
    have h : HasDerivAt (fun s => ∑ i : β, (γ s).2 (Sum.inr i) j)
        (∑ i : β, η.2 (Sum.inr i) j) 0 := HasDerivAt.fun_sum fun i _ =>
      hasDerivAt_pi.1 (hasDerivAt_pi.1 hγD (Sum.inr i)) j
    exact h.congr_deriv (Finset.sum_eq_zero fun i _ => hDr i j)
  have ho := ((hasDerivAt_matrix_mul hv' hDl').add hDr').congr_deriv (g' := 0) (by
    rw [hDl, Function.comp_apply, hγ0, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel, add_zero])
  have hF := ((analyticOnNhd_readFam_wnw hb hχ T (Skips.oneHot c)) (γ 0)
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  rw [hγ0] at hF
  refine hF.unique (ho.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  have e := hidden_succ b T (γ s).1.2 ((γ s).1.1.submatrix c id) (Fin.last L)
  show withOnes β (χ.map (hidden b T (γ s).1.2 (Skips.oneHot c * (γ s).1.1) (Fin.last (L + 1))))
    * (γ s).2 = _
  rw [oneHot_mul_wnw, withOnes_mul_wnw]
  exact congrArg (fun h => χ.map h * (γ s).2.submatrix Sum.inl id
    + Matrix.of fun _ j => ∑ i : β, (γ s).2 (Sum.inr i) j) e

omit [DecidableEq d] in
/-- **One change of basis for every free segment that does not start at `h_0`:** a space of
dimension `laterFree κ * dim 𝔤`, with zero at `h_0`. The first layer has no identity skip. -/
private theorem exists_laterSegments_wnw (κ : Fin (L + 1) → Link) (ht : ¬ (κ 0).tied)
    (𝔤 : Submodule ℝ (Matrix d d ℝ)) :
    ∃ (K : Type) (_ : AddCommGroup K) (_ : Module ℝ K) (_ : FiniteDimensional ℝ K)
      (S : K →ₗ[ℝ] (Fin (L + 1 + 1) → 𝔤)), Function.Injective S ∧ (∀ ζ, S ζ 0 = 0)
      ∧ (∀ ζ ℓ, (κ ℓ).Rel (S ζ ℓ.castSucc : Matrix d d ℝ) (S ζ ℓ.succ : Matrix d d ℝ))
      ∧ laterFree κ * Module.finrank ℝ 𝔤 ≤ Module.finrank ℝ K := by
  classical
  obtain ⟨S, hS, hrel⟩ := exists_segments κ 𝔤
  -- the elements with zero at `h_0`
  let e : ({k : Fin (L + 1 + 1) // StartsSegment κ k ∧ FreeFrom κ k} → 𝔤) →ₗ[ℝ] 𝔤 :=
    LinearMap.proj 0 ∘ₗ S
  refine ⟨LinearMap.ker e, inferInstance, inferInstance, inferInstance,
    S ∘ₗ (LinearMap.ker e).subtype, hS.comp Subtype.val_injective, fun ζ => ζ.2,
    fun ζ ℓ => hrel _ ℓ, ?_⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker e
  have h2 : Module.finrank ℝ (LinearMap.range e) ≤ Module.finrank ℝ 𝔤 := Submodule.finrank_le _
  have h3 : freeSegments κ = Fintype.card {k : Fin (L + 1 + 1) // StartsSegment κ k
      ∧ FreeFrom κ k} := Nat.card_eq_fintype_card
  have h4 : freeSegments κ = laterFree κ + 1 := by
    rw [freeSegments_eq, ite_eq_left ((firstFree_succ κ).2 fun h => absurd h ht)]
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, ← h3, h4, smul_eq_mul,
    add_mul, one_mul] at h1
  omega

/-- The table, as a linear map of the parameters. -/
private noncomputable def tableL_wnw (β : Type) [Fintype β] (dOut : Type) [Fintype dOut] {n : ℕ}
    (b : Fin n → Block d) :
    ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut →L[ℝ] Matrix V d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.1.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- The weights of the block `ℓ`, as a linear map of the parameters. -/
private noncomputable def wtL_wnw (β : Type) [Fintype β] (dOut : Type) [Fintype dOut] {n : ℕ}
    (b : Fin n → Block d) (ℓ : Fin n) :
    ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut →L[ℝ] (b ℓ).Wt :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.1.2 ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

omit [DecidableEq d] [DecidableEq V] in
/-- Every weight of the block `ℓ` occurs. -/
private theorem wtL_surjective_wnw (β : Type) [Fintype β] (dOut : Type) [Fintype dOut] {n : ℕ}
    (b : Fin n → Block d) (ℓ : Fin n) :
    Function.Surjective (wtL_wnw (V := V) β dOut b ℓ) := by
  classical
  exact fun q => ⟨((0, Pi.single (M := fun ℓ => (b ℓ).Wt) ℓ q), 0),
    Pi.single_eq_same (M := fun ℓ => (b ℓ).Wt) ℓ q⟩

/-- The motion `-Z D` of the rows of the readout `D`, with no motion of the bias. -/
private noncomputable def endMove_wnw (D : Matrix (d ⊕ β) dOut ℝ) :
    Matrix d d ℝ →ₗ[ℝ] Matrix (d ⊕ β) dOut ℝ where
  toFun Z := Matrix.of (Sum.elim (-(Z * D.submatrix Sum.inl id)) 0)
  map_add' Z Z' := funext fun i => by
    have h : -((Z + Z') * D.submatrix Sum.inl id)
        = -(Z * D.submatrix Sum.inl id) + -(Z' * D.submatrix Sum.inl id) := by
      rw [Matrix.add_mul, neg_add]
    cases i with
    | inl i => exact congrFun h i
    | inr i => exact (add_zero (0 : dOut → ℝ)).symm
  map_smul' c Z := funext fun i => by
    have h : -(c • Z * D.submatrix Sum.inl id) = c • -(Z * D.submatrix Sum.inl id) := by
      rw [Matrix.smul_mul, smul_neg]
    cases i with
    | inl i => exact congrFun h i
    | inr i => exact (smul_zero c).symm

/-- **At least so many parameters are redundant** on all sequences of words. -/
theorem ae_funDimWords_wordRead_le {b : Fin (L + 1) → Block d} {κ : Fin (L + 1) → Link}
    {sym : Fin (L + 1) → ℕ} {χ χ₀ : Normalization} (hχ : χ.Pos) (hχ₀ : χ₀.Pos) (T : ℕ)
    (hV : Fintype.card d + 1 ≤ Fintype.card V)
    (hs : ∀ ℓ, (b ℓ).HasSymmetries (χ.lie d) (κ ℓ) (sym ℓ))
    (hp : ∀ ℓ, (b ℓ).Passes (χ.dim (Fintype.card d)) (κ ℓ) (sym ℓ))
    (h0 : (b 0).ReadsWords (κ 0).plain χ₀) (ht : ¬ (κ 0).tied)
    (μ : Measure (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimWords (readFam β (wordRead b χ T)) θ + (Fintype.card d ^ 2 + Fintype.card d
        + (laterFree κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ))
      ≤ Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut) := by
  classical
  have hb := fun ℓ => (hs ℓ).analytic
  -- for almost all weights the table lets no affine map vanish, every block has its space of flat
  -- directions, and no change of basis of the output of a block is without effect
  have hgE : Generically fun θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut =>
      ∀ (Z : Matrix d d ℝ) (a : d → ℝ),
        χ₀.map θ.1.1 * Z + Matrix.of (fun _ => a) = 0 → Z = 0 ∧ a = 0 :=
    (generically_affine_wnw hχ₀ hV).comp_linearMap (tableL_wnw β dOut b) fun E =>
      ⟨((E, 0), 0), rfl⟩
  have hgw : Generically fun θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut =>
      ∀ ℓ, ∃ V : Submodule ℝ (b ℓ).Wt, sym ℓ ≤ Module.finrank ℝ V
        ∧ ∀ η ∈ V, ∀ (T : ℕ) (h : Matrix (Fin T) d ℝ),
          fderiv ℝ (fun q' => (b ℓ).out T q' h) (θ.1.2 ℓ) η = 0 :=
    Generically.all fun ℓ => (hs ℓ).generic_flat.comp_linearMap (wtL_wnw β dOut b ℓ)
      (wtL_surjective_wnw β dOut b ℓ)
  have hgo : Generically fun θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut =>
      ∀ ℓ, ∀ Z : Matrix d d ℝ, (∀ h, (b ℓ).out 2 (θ.1.2 ℓ) h * Z = 0) → Z = 0 :=
    Generically.all fun ℓ => (generically_out_mul_eq_zero (hb ℓ 2) (hp ℓ)).comp_linearMap
      (wtL_wnw β dOut b ℓ) (wtL_surjective_wnw β dOut b ℓ)
  obtain ⟨K, _, _, _, S, hS, hS0, hrel, hK⟩ := exists_laterSegments_wnw κ ht (χ.lie d)
  filter_upwards [((hgE.and hgw).and hgo).ae μ] with θ hθ
  obtain ⟨⟨hE, hW⟩, hO⟩ := hθ
  choose W hWdim hWflat using hW
  choose ρ hρ using fun ℓ => (hs ℓ).changeOfBasis (θ.1.2 ℓ)
  obtain ⟨τ, hτ⟩ := h0.absorbs (θ.1.2 0)
  obtain ⟨m, hm, hmc⟩ := exists_tableMotion_wnw hχ₀ θ.1.1
  -- the matrix `Z_k` of the hidden state `k`
  let Z : Fin (L + 1 + 1) → K →ₗ[ℝ] Matrix d d ℝ := fun k =>
    (χ.lie d).subtype ∘ₗ LinearMap.proj k ∘ₗ S
  have hZ0 : ∀ ζ, Z 0 ζ = 0 := fun ζ => congrArg Subtype.val (hS0 ζ)
  -- the directions of `(Z, a)`, of the matrices `Z_k` and of `σ_ℓ ∈ W_ℓ`
  let M : Type := (Matrix d d ℝ × (d → ℝ)) × K × ∀ ℓ, W ℓ
  let πK : M →ₗ[ℝ] K := LinearMap.fst ℝ K (∀ ℓ, W ℓ) ∘ₗ LinearMap.snd ℝ _ _
  let πW : ∀ ℓ, M →ₗ[ℝ] (b ℓ).Wt := fun ℓ => (W ℓ).subtype ∘ₗ LinearMap.proj ℓ ∘ₗ
    LinearMap.snd ℝ K (∀ ℓ, W ℓ) ∘ₗ LinearMap.snd ℝ _ _
  let τ' : ∀ ℓ, (Matrix d d ℝ × (d → ℝ)) →ₗ[ℝ] (b ℓ).Wt := Fin.cons τ fun _ => 0
  let Φw : ∀ ℓ, M →ₗ[ℝ] (b ℓ).Wt := fun ℓ =>
    τ' ℓ ∘ₗ LinearMap.fst ℝ _ _ + (ρ ℓ ∘ₗ ((Z ℓ.castSucc).prod (Z ℓ.succ)) ∘ₗ πK + πW ℓ)
  let ΦE : M →ₗ[ℝ] Matrix V d ℝ := m ∘ₗ affL_wnw χ₀ θ.1.1 ∘ₗ LinearMap.fst ℝ _ _
  let ΦD : M →ₗ[ℝ] Matrix (d ⊕ β) dOut ℝ := endMove_wnw θ.2 ∘ₗ Z (Fin.last (L + 1)) ∘ₗ πK
  let Φ : M →ₗ[ℝ] ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut :=
    (ΦE.prod (LinearMap.pi Φw)).prod ΦD
  have hΦE : ∀ p, (Φ p).1.1 = m (affL_wnw χ₀ θ.1.1 p.1) := fun _ => rfl
  have hΦ0 : ∀ p, (Φ p).1.2 0 = τ p.1
      + (ρ 0 (Z 0 p.2.1, Z (Fin.succ 0) p.2.1) + (p.2.2 0 : (b 0).Wt)) := fun _ => rfl
  have hΦs : ∀ p (ℓ : Fin L), (Φ p).1.2 ℓ.succ
      = ρ ℓ.succ (Z ℓ.succ.castSucc p.2.1, Z ℓ.succ.succ p.2.1) + (p.2.2 ℓ.succ : (b ℓ.succ).Wt) :=
    fun _ _ => zero_add _
  -- the motions `ρ` and those in `W_ℓ` of the block `ℓ`
  have hmove : ∀ p ℓ (T : ℕ) (h : Matrix (Fin T) d ℝ),
      fderiv ℝ (fun q => (b ℓ).out T q h) (θ.1.2 ℓ)
          (ρ ℓ (Z ℓ.castSucc p, Z ℓ.succ p))
        + fderiv ℝ ((b ℓ).out T (θ.1.2 ℓ)) h (h * Z ℓ.castSucc p)
          = (b ℓ).out T (θ.1.2 ℓ) h * Z ℓ.succ p := fun p ℓ T h =>
    hρ ℓ _ (S p ℓ.castSucc).2 _ (S p ℓ.succ).2 (hrel p ℓ) T h
  have hmove0 : ∀ p (T : ℕ) (h : Matrix (Fin T) d ℝ),
      fderiv ℝ (fun q => (b 0).out T q h) (θ.1.2 0) (ρ 0 (Z 0 p, Z (Fin.succ 0) p))
          = (b 0).out T (θ.1.2 0) h * Z (Fin.succ 0) p := fun p T h => by
    have h1 : fderiv ℝ (fun q => (b 0).out T q h) (θ.1.2 0) (ρ 0 (Z 0 p, Z (Fin.succ 0) p))
        + fderiv ℝ ((b 0).out T (θ.1.2 0)) h (h * Z 0 p)
          = (b 0).out T (θ.1.2 0) h * Z (Fin.succ 0) p := hmove p 0 T h
    rw [hZ0, Matrix.mul_zero, map_zero, add_zero] at h1
    rw [hZ0]
    exact h1
  -- they are independent
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    -- the table stands still, so `(Z, a) = 0`
    have h1 : p.1 = 0 := by
      have h2 : m (affL_wnw χ₀ θ.1.1 p.1) = 0 := (hΦE p).symm.trans
        (congrArg (fun η : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut => η.1.1) hp)
      obtain ⟨h3, h4⟩ := hE p.1.1 p.1.2 ((map_eq_zero_iff m hm).1 h2)
      exact Prod.ext h3 h4
    have e2 : ∀ ℓ, ρ ℓ (Z ℓ.castSucc p.2.1, Z ℓ.succ p.2.1) + (p.2.2 ℓ : (b ℓ).Wt) = 0 := by
      intro ℓ
      have h2 : (Φ p).1.2 ℓ = 0 :=
        congrArg (fun η : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut => η.1.2 ℓ) hp
      cases ℓ using Fin.cases with
      | zero =>
        rw [hΦ0, h1, map_zero, zero_add] at h2
        exact h2
      | succ ℓ => exact (hΦs p ℓ).symm.trans h2
    -- `Z_ℓ = 0`, one hidden state after the other
    have hY : ∀ ℓ, Z ℓ p.2.1 = 0 := by
      intro ℓ
      induction ℓ using Fin.induction with
      | zero => exact hZ0 _
      | succ ℓ ih =>
        refine hO ℓ _ fun h => ?_
        have h2 := congrArg (fderiv ℝ (fun q => (b ℓ).out 2 q h) (θ.1.2 ℓ)) (e2 ℓ)
        rw [map_add, hWflat ℓ _ (p.2.2 ℓ).2 2 h, add_zero, map_zero] at h2
        rw [← hmove p.2.1 ℓ 2 h, h2, ih, Matrix.mul_zero, map_zero, add_zero]
    have h3 : p.2.1 = 0 := hS (by
      rw [map_zero]
      exact funext fun ℓ => Subtype.ext (hY ℓ))
    refine Prod.ext h1 (Prod.ext h3 (funext fun ℓ => Subtype.ext ?_))
    have h := e2 ℓ
    rw [hY, hY, Prod.mk_zero_zero, map_zero, zero_add] at h
    exact h
  -- they are flat
  have hflat : LinearMap.range Φ
      ≤ LinearMap.ker (fderiv ℝ (onWords (readFam β (wordRead b χ T))) θ).toLinearMap := by
    rintro _ ⟨p, rfl⟩
    refine (mem_ker_onWords_wnw hb hχ T θ (Φ p)).2 fun c => ?_
    refine fderiv_readFam_eq_zero_wnw hb hχ T θ (Φ p) c (Z := fun k => Z k.succ p.2.1)
      (S p.2.1 (Fin.last (L + 1))).2 ?_ (fun ℓ h => ?_) rfl (fun _ _ => rfl)
    · -- the table and `τ(Z, a)` together do not move the first block
      have h2 := hτ p.1.1 p.1.2 T (θ.1.1.submatrix c id)
        ((m (affL_wnw χ₀ θ.1.1 p.1)).submatrix c id) (by
          rw [hmc, map_submatrix]
          rfl)
      rw [hΦ0, hΦE, map_add, map_add, hWflat 0 _ (p.2.2 0).2, hmove0, add_zero,
        add_right_comm, h2, zero_add]
    · rw [hΦs, map_add, hWflat ℓ.succ _ (p.2.2 ℓ.succ).2, add_zero]
      exact hmove p.2.1 ℓ.succ T h
  -- the count of the directions
  have hdim : Fintype.card d ^ 2 + Fintype.card d
        + (laterFree κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
      ≤ Module.finrank ℝ (LinearMap.range Φ) := by
    rw [Normalization.finrank_lie] at hK
    have h1 : Module.finrank ℝ M = Fintype.card d * Fintype.card d + Fintype.card d
        + (Module.finrank ℝ K + ∑ ℓ, Module.finrank ℝ (W ℓ)) := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_matrix,
        Module.finrank_self, mul_one, Module.finrank_pi, Module.finrank_pi_fintype]
    have h2 : ∑ ℓ, sym ℓ ≤ ∑ ℓ, Module.finrank ℝ (W ℓ) := Finset.sum_le_sum fun ℓ _ => hWdim ℓ
    rw [LinearMap.finrank_range_of_inj hΦ, h1, sq]
    omega
  have h1 := Submodule.finrank_mono hflat
  have h2 := funDimWords_add_finrank_ker (readFam (dOut := dOut) β (wordRead b χ T)) θ
  omega

/-! ### Helpers: weights that attain the bound -/

omit [DecidableEq d] in
/-- **The motion of the output,** when the first hidden state `h`, the weights `w` of the blocks and
the readout `D` move: the sum of the three motions. -/
private theorem hasDerivAt_end_wnw {n : ℕ} {b : Fin n → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos) (w w' : BlockWts b)
    (D D' : Matrix (d ⊕ β) dOut ℝ) (hr : (readoutOnes β χ D).Analytic)
    {h : ℝ → Matrix (Fin 2) d ℝ} {k : Matrix (Fin 2) d ℝ} (hh : HasDerivAt h k 0)
    {y : Matrix (Fin 2) dOut ℝ}
    (hy : fderiv ℝ (fun v => tailOut b (readoutOnes β χ D) v (h 0)) w w'
      + fderiv ℝ (tailOut b (readoutOnes β χ D) w) (h 0) k = y) :
    HasDerivAt (fun s : ℝ => withOnes β (χ.map (hidden b 2 (w + s • w') (h s) (Fin.last n)))
        * (D + s • D'))
      (y + withOnes β (χ.map (hidden b 2 w (h 0) (Fin.last n))) * D') 0 := by
  -- what the readout reads, as a function of the weights and the first hidden state
  let S : BlockWts b × Matrix (Fin 2) d ℝ → Matrix (Fin 2) (d ⊕ β) ℝ := fun z =>
    withOnes β (χ.map (hidden b 2 z.1 z.2 (Fin.last n)))
  have hS : AnalyticOnNhd ℝ S Set.univ := by
    have hw : ∀ ℓ, AnalyticOnNhd ℝ (fun z : BlockWts b × Matrix (Fin 2) d ℝ => z.1 ℓ)
        Set.univ := fun ℓ =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (b ℓ).Wt) ℓ).analyticOnNhd _).comp
        analyticOnNhd_fst (Set.mapsTo_univ _ _)
    exact analyticOnNhd_withOnes_wnw ((Normalization.analyticOnNhd_map hχ).comp
      (analyticOnNhd_hidden (fun ℓ => hb ℓ 2) hw analyticOnNhd_snd (Fin.last n))
      (Set.mapsTo_univ _ _))
  have hw := hasDerivAt_line w w'
  have hz : HasDerivAt (fun s : ℝ => S (w + s • w', h s)) _ 0 :=
    (hS _ (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hw.prodMk hh)
  have h3 := hasDerivAt_matrix_mul hz (hasDerivAt_line D D')
  have h4 := hasDerivAt_matrix_mul hz (hasDerivAt_const (0 : ℝ) D)
  -- the motion with a fixed readout, by the two partial derivatives
  have h5 := hasDerivAt_comp_prod
    (F := fun z : BlockWts b × Matrix (Fin 2) d ℝ => tailOut b (readoutOnes β χ D) z.1 z.2)
    ((analyticOnNhd_tailOut hb hr) _ (Set.mem_univ _)).differentiableAt hw hh
  have h6 := h5.unique (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl))
  simp only [zero_smul, add_zero, Matrix.mul_zero] at h3 h6
  exact h3.congr_deriv (congrArg (· + S (w, h 0) * D') (h6.symm.trans hy))

omit [DecidableEq d] in
/-- **The chain rule for the network** on a sequence `c` of two words: a flat direction does not
move the output of the network from `h_0` on, with the first block apart from the others. -/
private theorem beforeBlock_eq_zero_wnw {b : Fin (L + 1) → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos)
    (θ η : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)
    (hr : (readoutOnes β χ θ.2).Analytic) (c : Fin 2 → V)
    (hη : fderiv ℝ (fun θ => readFam β (wordRead b χ 2) θ (Skips.oneHot c)) θ η = 0) :
    fderiv ℝ (beforeBlock (tailRest (fun ℓ : Fin L => b ℓ.succ) (readoutOnes β χ θ.2)
        fun ℓ => θ.1.2 ℓ.succ) (b 0) (θ.1.2 0)).B (θ.1.1.submatrix c id) (η.1.1.submatrix c id)
      + (beforeBlock (tailRest (fun ℓ : Fin L => b ℓ.succ) (readoutOnes β χ θ.2)
        fun ℓ => θ.1.2 ℓ.succ) (b 0) (θ.1.2 0)).R (θ.1.1.submatrix c id)
          (η.1.2 0, ((fun ℓ => η.1.2 ℓ.succ), η.2)) = 0 := by
  let b' : Fin L → Block d := fun ℓ => b ℓ.succ
  have hb' : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b' ℓ).Wt × Matrix (Fin T) d ℝ =>
      (b' ℓ).out T p.1 p.2) Set.univ := fun ℓ => hb ℓ.succ
  let r₀ : Rest (Fin 2) d := readoutOnes β χ θ.2
  let w : BlockWts b' := fun ℓ => θ.1.2 ℓ.succ
  let η' : BlockWts b' := fun ℓ => η.1.2 ℓ.succ
  let u : Matrix (Fin 2) d ℝ := θ.1.1.submatrix c id
  let h₁ : Matrix (Fin 2) d ℝ := (b 0).out 2 (θ.1.2 0) u
  let k : Matrix (Fin 2) d ℝ := fderiv ℝ (fun q' => (b 0).out 2 q' u) (θ.1.2 0) (η.1.2 0)
  let k' : Matrix (Fin 2) d ℝ := fderiv ℝ ((b 0).out 2 (θ.1.2 0)) u (η.1.1.submatrix c id)
  have h1 := (hasDerivAt_comp_line
    (F := fun θ => readFam β (wordRead b χ 2) θ (Skips.oneHot c))
    ((analyticOnNhd_readFam_wnw hb hχ 2 (Skips.oneHot c)) θ
      (Set.mem_univ _)).differentiableAt η).congr_deriv hη
  -- the word vectors and the state behind the first block
  have hu : HasDerivAt (fun s : ℝ => (θ.1.1 + s • η.1.1).submatrix c id)
      (η.1.1.submatrix c id) 0 :=
    hasDerivAt_pi.2 fun t => hasDerivAt_pi.1 (hasDerivAt_line θ.1.1 η.1.1) (c t)
  have h2 := hasDerivAt_comp_prod (F := fun p : (b 0).Wt × Matrix (Fin 2) d ℝ =>
    (b 0).out 2 p.1 p.2) ((hb 0 2) _ (Set.mem_univ _)).differentiableAt
    (hasDerivAt_line (θ.1.2 0) (η.1.2 0)) hu
  have h2' : HasDerivAt (fun s : ℝ => (b 0).out 2 (θ.1.2 0 + s • η.1.2 0)
      ((θ.1.1 + s • η.1.1).submatrix c id)) (k + k') 0 := by
    simp only [zero_smul, add_zero] at h2
    exact h2
  -- the motion of the output
  have h3 := hasDerivAt_end_wnw hb' hχ w η' θ.2 η.2 hr h2' rfl
  have h6 := h1.unique (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
    have e := hidden_succ b 2 (θ.1.2 + s • η.1.2) ((θ.1.1 + s • η.1.1).submatrix c id)
      (Fin.last L)
    show withOnes β (χ.map (hidden b 2 (θ.1.2 + s • η.1.2)
      (Skips.oneHot c * (θ.1.1 + s • η.1.1)) (Fin.last (L + 1)))) * (θ.2 + s • η.2) = _
    rw [oneHot_mul_wnw]
    exact congrArg (fun h => withOnes β (χ.map h) * (θ.2 + s • η.2)) e))
  simp only [zero_smul, add_zero] at h6
  -- the derivative of the network from `h_0` on
  have h8 : fderiv ℝ (fun h => tailOut b' r₀ w ((b 0).out 2 (θ.1.2 0) h)) u
      (η.1.1.submatrix c id) = fderiv ℝ (tailOut b' r₀ w) h₁ k' := by
    have h9 : DifferentiableAt ℝ ((b 0).out 2 (θ.1.2 0)) u :=
      (((hb 0 2) (θ.1.2 0, u) (Set.mem_univ _)).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
    have h10 : DifferentiableAt ℝ (tailOut b' r₀ w) h₁ :=
      ((analytic_tailRest hb' hr w).output h₁ (Set.mem_univ _)).differentiableAt
    exact DFunLike.congr_fun (HasFDerivAt.comp (g := tailOut b' r₀ w) u
      h10.hasFDerivAt h9.hasFDerivAt).fderiv _
  have h13 : ∀ x y z u v : Matrix (Fin 2) dOut ℝ, 0 = z + v + u → v = y + x →
      x + (y + (z + u)) = 0 := fun x y z u v h h' => by
    rw [h, h']
    abel
  exact (congrArg (fun y : r₀.Y => y + (fderiv ℝ (tailOut b' r₀ w) h₁ k
      + (fderiv ℝ (fun w' => tailOut b' r₀ w' h₁) w η' + r₀.R (hidden b' 2 w h₁ (Fin.last L)) η.2)))
    h8).trans (h13 _ _ _ _ _ h6 (map_add _ _ _))

omit [DecidableEq d] in
/-- **The flat directions on all sequences of two words** have at most the dimension of the
directions `Rest.wordPairs` of the network from `h_0` on, with the first block apart from the
others. -/
private theorem finrank_params_le_wnw {b : Fin (L + 1) → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos)
    (θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)
    (hr : (readoutOnes β χ θ.2).Analytic) :
    Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)
      ≤ funDimWords (readFam β (wordRead b χ 2)) θ
        + Module.finrank ℝ ((beforeBlock (tailRest (fun ℓ : Fin L => b ℓ.succ)
            (readoutOnes β χ θ.2) fun ℓ => θ.1.2 ℓ.succ) (b 0) (θ.1.2 0)).wordPairs θ.1.1) := by
  rw [← funDimWords_add_finrank_ker (readFam (dOut := dOut) β (wordRead b χ 2)) θ]
  refine Nat.add_le_add_left ?_ _
  let l : LinearMap.ker (fderiv ℝ (onWords (readFam β (wordRead b χ 2))) θ).toLinearMap →ₗ[ℝ]
      (beforeBlock (tailRest (fun ℓ : Fin L => b ℓ.succ)
            (readoutOnes β χ θ.2) fun ℓ => θ.1.2 ℓ.succ) (b 0) (θ.1.2 0)).wordPairs θ.1.1 :=
    { toFun := fun η => ⟨(η.1.1.1, (η.1.1.2 0, ((fun ℓ => η.1.1.2 ℓ.succ), η.1.2))), fun c =>
        beforeBlock_eq_zero_wnw hb hχ θ η.1 hr c ((mem_ker_onWords_wnw hb hχ 2 θ η.1).1 η.2 c)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearMap.finrank_le_finrank_of_injective (f := l) fun η η' h => ?_
  refine Subtype.ext (Prod.ext (Prod.ext ?_ (funext fun ℓ => ?_)) ?_)
  · exact congrArg (fun z => z.1.1) h
  · refine Fin.cases ?_ (fun ℓ => ?_) ℓ
    · exact congrArg (fun z => z.1.2.1) h
    · exact congrArg (fun z => z.1.2.2.1 ℓ) h
  · exact congrArg (fun z => z.1.2.2.2) h

omit [DecidableEq d] [Fintype V] [DecidableEq V] in
/-- **Weights that attain the bound, for one number of outputs and two tokens:** for a large
vocabulary there are weights at which the functional dimension on all sequences of words is at least
the claimed number. -/
private theorem exists_words_ge_wnw [Subsingleton β] {b : Fin (L + 1) → Block d}
    {κ : Fin (L + 1) → Link} {sym : Fin (L + 1) → ℕ} {χ χ₀ : Normalization} (hχ : χ.Pos)
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) (hp : ∀ ℓ, (b ℓ).Passes (χ.dim (Fintype.card d)) (κ ℓ) (sym ℓ))
    (he : ∀ ℓ : Fin L, (b ℓ.succ).EverywhereRegular)
    (h0 : (b 0).ReadsWords (κ 0).plain χ₀) (ht : ¬ (κ 0).tied) (hsym : sym 0 = 0)
    (hOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∃ θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut,
        Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)
          ≤ funDimWords (readFam β (wordRead b χ 2)) θ + (Fintype.card d ^ 2 + Fintype.card d
            + (laterFree κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)) := by
  classical
  -- a readout whose rows without the bias have rank `d`, and good weights of the later blocks
  obtain ⟨D₁, hD₁⟩ := (generically_rank_eq_card hOut).exists_mem
  let D : Matrix (d ⊕ β) dOut ℝ := Matrix.of (Sum.elim D₁ᵀ 0)
  have hD : (D.submatrix Sum.inl id).rank = Fintype.card d :=
    (Matrix.rank_transpose D₁).trans hD₁
  obtain ⟨hr, hreg, hg, hk⟩ := readoutOnes_props (β := β) hχ hD
  obtain ⟨𝒦, h𝒦, hwords⟩ := h0.words
  obtain ⟨w, hinj, hP1, hP2, hK⟩ := exists_tailRest_injOn hr hreg hg hk (fun ℓ => b ℓ.succ)
    (fun ℓ => κ ℓ.succ) (fun ℓ => sym ℓ.succ) (fun ℓ => hb ℓ.succ) (fun ℓ => hp ℓ.succ) he h𝒦
  obtain ⟨n₀, hn₀⟩ := hwords _ (analytic_tailRest (fun ℓ => hb ℓ.succ) hr w) hinj
  refine ⟨n₀, fun V _ _ hV => ?_⟩
  obtain ⟨E, q, hE⟩ := hn₀ V hV
  refine ⟨((E, Fin.cons q w), D), (finrank_params_le_wnw hb hχ ((E, Fin.cons q w), D) hr).trans
    (Nat.add_le_add_left (hE.trans (Nat.add_le_add_left ?_ _)) _)⟩
  -- the cases of the link of the first block
  rw [laterFree_succ, Fin.sum_univ_succ, hsym, zero_add]
  by_cases hpl : (κ 0).plain <;> by_cases hf : firstFree (fun ℓ => κ ℓ.succ) <;>
    simp only [ht, hpl, hf, not_true_eq_false, not_false_eq_true, true_and, false_and, and_false,
      ite_true, ite_false, forall_const, add_zero, add_mul, one_mul, IsEmpty.forall_iff]
      at hP1 hP2 ⊢ <;>
    omega

/-! ### Helpers: from two tokens to any number of tokens -/

omit [DecidableEq d] [DecidableEq V] [Fintype dOut] in
/-- **The first tokens of the output depend only on the first tokens of the input.** -/
private theorem readFam_submatrix_wnw {n : ℕ} {b : Fin n → Block d} (χ : Normalization) {T T' : ℕ}
    (hT : T' ≤ T) (hc : ∀ ℓ (q : (b ℓ).Wt) (h : Matrix (Fin T) d ℝ),
      ((b ℓ).out T q h).submatrix (Fin.castLE hT) id
        = (b ℓ).out T' q (h.submatrix (Fin.castLE hT) id))
    (θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut) (x : Matrix (Fin T) V ℝ) :
    (readFam β (wordRead b χ T) θ x).submatrix (Fin.castLE hT) id
      = readFam β (wordRead b χ T') θ (x.submatrix (Fin.castLE hT) id) := by
  -- the same for the hidden states
  have h1 : ∀ ℓ, (hidden b T θ.1.2 (x * θ.1.1) ℓ).submatrix (Fin.castLE hT) id
      = hidden b T' θ.1.2 (x.submatrix (Fin.castLE hT) id * θ.1.1) ℓ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => rfl
    | succ ℓ ih => exact (hc ℓ _ _).trans (congrArg ((b ℓ).out T' (θ.1.2 ℓ)) ih)
  -- the normalization acts row by row
  have h2 := (map_submatrix χ (hidden b T θ.1.2 (x * θ.1.1) (Fin.last n))
    (Fin.castLE hT)).symm.trans (congrArg χ.map (h1 (Fin.last n)))
  exact congrArg (fun h => withOnes β h * θ.2) h2

omit [DecidableEq d] in
/-- **The rank for `T ≥ 2` tokens is at least that for two tokens,** if the blocks are causal: a
direction that is flat on all sequences of `T` words is flat on all sequences of two words. -/
private theorem funDimWords_two_le_wnw {n : ℕ} {b : Fin n → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos) {T : ℕ} (hT : 2 ≤ T)
    (hc : ∀ ℓ (q : (b ℓ).Wt) (h : Matrix (Fin T) d ℝ),
      ((b ℓ).out T q h).submatrix (Fin.castLE hT) id
        = (b ℓ).out 2 q (h.submatrix (Fin.castLE hT) id))
    (θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut) :
    funDimWords (readFam β (wordRead b χ 2)) θ ≤ funDimWords (readFam β (wordRead b χ T)) θ := by
  have hle : LinearMap.ker (fderiv ℝ (onWords (readFam β (wordRead b χ T))) θ).toLinearMap
      ≤ LinearMap.ker (fderiv ℝ (onWords (readFam β (wordRead b χ 2))) θ).toLinearMap := by
    intro η hη
    refine (mem_ker_onWords_wnw hb hχ 2 θ η).2 fun c' => ?_
    -- the sequence `c'` with further words
    let c : Fin T → V := fun t => if ht : (t : ℕ) < 2 then c' ⟨t, ht⟩ else c' 0
    have hx : (Skips.oneHot c).submatrix (Fin.castLE hT) id = Skips.oneHot c' := by
      have h : c ∘ Fin.castLE hT = c' := funext fun t => dite_eq_left t.2
      rw [← h]
      rfl
    -- the first rows, as a linear map of the output
    let l : Matrix (Fin T) dOut ℝ →L[ℝ] Matrix (Fin 2) dOut ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun y => y.submatrix (Fin.castLE hT) id
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h1 : (fun θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut =>
        readFam β (wordRead b χ 2) θ (Skips.oneHot c'))
          = fun θ => l (readFam β (wordRead b χ T) θ (Skips.oneHot c)) := by
      funext θ
      rw [← hx]
      exact (readFam_submatrix_wnw χ hT hc θ (Skips.oneHot c)).symm
    have h2 := l.hasFDerivAt.comp θ (analyticOnNhd_readFam_wnw hb hχ T (Skips.oneHot c) θ
      (Set.mem_univ _)).differentiableAt.hasFDerivAt
    have h3 : fderiv ℝ (fun θ => l (readFam β (wordRead b χ T) θ (Skips.oneHot c))) θ η
        = l (fderiv ℝ (fun θ => readFam β (wordRead b χ T) θ (Skips.oneHot c)) θ η) :=
      DFunLike.congr_fun h2.fderiv η
    rw [h1, h3, (mem_ker_onWords_wnw hb hχ T θ η).1 hη c, map_zero]
  have h1 := Submodule.finrank_mono hle
  have h2 := funDimWords_add_finrank_ker (readFam (dOut := dOut) β (wordRead b χ T)) θ
  have h3 := funDimWords_add_finrank_ker (readFam (dOut := dOut) β (wordRead b χ 2)) θ
  omega

omit [Fintype V] [DecidableEq V] [Fintype dOut] in
/-- **Proposition 8 (a) and (c) for abstract blocks** (see the header). -/
theorem exists_ae_funDimWords_wordRead [Subsingleton β] {b : Fin (L + 1) → Block d}
    {κ : Fin (L + 1) → Link} {sym : Fin (L + 1) → ℕ} {χ χ₀ : Normalization} (hχ : χ.Pos)
    (hχ₀ : χ₀.Pos) {T : ℕ} (hT : 2 ≤ T)
    (hs : ∀ ℓ, (b ℓ).HasSymmetries (χ.lie d) (κ ℓ) (sym ℓ))
    (hp : ∀ ℓ, (b ℓ).Passes (χ.dim (Fintype.card d)) (κ ℓ) (sym ℓ))
    (he : ∀ ℓ : Fin L, (b ℓ.succ).EverywhereRegular)
    (h0 : (b 0).ReadsWords (κ 0).plain χ₀) (ht : ¬ (κ 0).tied) (hsym : sym 0 = 0) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (dOut : Type) [Fintype dOut] [DecidableEq dOut]
        (μ : Measure (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)) [μ.IsAddHaarMeasure],
      (Fintype.card d ≤ Fintype.card dOut → ∀ᵐ θ ∂μ,
        funDimWords (readFam β (wordRead b χ T)) θ + (Fintype.card d ^ 2 + Fintype.card d
            + (laterFree κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ))
          = Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)) ∧
      (Fintype.card d + 1 ≤ Fintype.card dOut → ∀ᵐ θ ∂μ,
        funDimWords (softmaxReadFam β (wordRead b χ T)) θ + (Fintype.card d + Fintype.card β
            + (Fintype.card d ^ 2 + Fintype.card d
              + (laterFree κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)))
          = Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)) := by
  have hb := fun ℓ => (hs ℓ).analytic
  -- the bounds on the vocabulary for `d` and for `d + 1` outputs
  have hd : Fintype.card d ≤ Fintype.card (Option d) := by
    rw [Fintype.card_option]
    exact Nat.le_succ _
  obtain ⟨n₁, hn₁⟩ := exists_words_ge_wnw (β := β) (dOut := d) hχ hb hp he h0 ht hsym le_rfl
  obtain ⟨n₂, hn₂⟩ := exists_words_ge_wnw (β := β) (dOut := Option d) hχ hb hp he h0 ht hsym hd
  refine ⟨max (Fintype.card d + 1) (max n₁ n₂), fun V _ _ hV => ?_⟩
  have hV0 : Fintype.card d + 1 ≤ Fintype.card V := (le_max_left _ _).trans hV
  have hV1 : n₁ ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_right _ _)).trans hV
  have hV2 : n₂ ≤ Fintype.card V := ((le_max_right _ _).trans (le_max_right _ _)).trans hV
  -- the count for one number of outputs, from weights that attain it for two tokens
  have key : ∀ (dOut : Type) [Fintype dOut],
      (∃ θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut,
        Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)
          ≤ funDimWords (readFam β (wordRead b χ 2)) θ + (Fintype.card d ^ 2 + Fintype.card d
            + (laterFree κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ))) →
      ∀ (μ : Measure (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)) [μ.IsAddHaarMeasure],
        ∀ᵐ θ ∂μ, funDimWords (readFam β (wordRead b χ T)) θ + (Fintype.card d ^ 2
            + Fintype.card d + (laterFree κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ))
          = Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut) := by
    rintro dOut _ ⟨θ₀, h₀⟩ μ _
    have h1 := funDimWords_two_le_wnw hb hχ hT (fun ℓ => (hs ℓ).causal T 2 hT) θ₀
    filter_upwards [ae_funDimWords_ge μ (readFam β (wordRead b χ T))
        (analyticOnNhd_readFam_wnw hb hχ T) θ₀,
      ae_funDimWords_wordRead_le hχ hχ₀ T hV0 hs hp h0 ht μ] with θ h2 h3
    omega
  -- one bound for all readouts
  have hall : ∀ (dOut : Type) [Fintype dOut], Fintype.card d ≤ Fintype.card dOut →
      ∀ (μ : Measure (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)) [μ.IsAddHaarMeasure],
        ∀ᵐ θ ∂μ, funDimWords (readFam β (wordRead b χ T)) θ + (Fintype.card d ^ 2
            + Fintype.card d + (laterFree κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ))
          = Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut) :=
    fun dOut _ hOut μ _ => ae_funDimWords_readFam (wordRead b χ T)
      (analyticOnNhd_wordRead_wnw hb hχ T) (key d (hn₁ V hV1)) (key (Option d) (hn₂ V hV2)) hOut μ
  refine fun dOut _ _ μ _ => ⟨fun hOut => hall dOut hOut μ, fun hOut => ?_⟩
  -- with a softmax, one output less
  obtain ⟨o⟩ : Nonempty dOut := Fintype.card_pos_iff.1 (by omega)
  have ho : Fintype.card d ≤ Fintype.card {j : dOut // j ≠ o} := by
    have h1 : Fintype.card {j : dOut // j ≠ o} = Fintype.card dOut - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  exact ae_funDimWords_softmaxReadFam (wordRead b χ T) o μ fun μ' _ => hall _ ho μ'

end LSTM
