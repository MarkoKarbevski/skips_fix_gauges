import LSTM.Words.Defs
import LinearHybrid.Layers.GatedStep

/-!
# The weights after the first layer

Paper, Appendix C.1: "Let `𝓑 = 𝓑_1` be the output as a function of `h_1`. By Appendix B.4 there are
weights after `h_1` that satisfy (G2) at `1`. As `𝓕_1` is the common kernel of linear maps that are
analytic in the weights, almost all weights after `h_1` do. Let `𝒦 ⊂ ℝ^{2 × d}` be compact. The
weights after `h_1` for which `D𝓑(h)` is injective for all `h ∈ 𝒦` form an open set, and it is not
empty. […] So there are weights after `h_1` with (G2) at `1` for which `D𝓑(h)` is injective on `𝒦`."

* `readoutOnes_props`: the readout, with or without a bias, as the end of the network.
* `exists_tailRest_injOn`: the quoted statement.
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {d β dOut : Type} [Fintype d] [Fintype β] [Fintype dOut] {L : ℕ}

/-- **The end of a network** `h ↦ (χ(h), 1) D`, with the readout `D` as its only weights. The rows
of `D` in `β` are the bias. -/
noncomputable def readoutOnes (β : Type) [Fintype β] (χ : Normalization)
    (D : Matrix (d ⊕ β) dOut ℝ) : Rest (Fin 2) d where
  Y := Matrix (Fin 2) dOut ℝ
  U := Matrix (d ⊕ β) dOut ℝ
  B h := withOnes β (χ.map h) * D
  R h := { toFun := fun D' => withOnes β (χ.map h) * D'
           map_add' := fun _ _ => Matrix.mul_add _ _ _
           map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }

/-! ### Helpers: the readout with a bias -/

omit [Fintype d] in
/-- The normalization of the zero state is zero. -/
private theorem map_zero_state [Fintype d] (χ : Normalization) :
    χ.map (0 : Matrix (Fin 2) d ℝ) = 0 := by
  cases χ with
  | none => rfl
  | rms ε => exact Matrix.ext fun t j => mul_zero _

omit [Fintype dOut] in
/-- The rows with the further entries `1` see the bias in every row. -/
private theorem withOnes_mul (v : Matrix (Fin 2) d ℝ) (D : Matrix (d ⊕ β) dOut ℝ) :
    withOnes β v * D = v * D.submatrix Sum.inl id
      + Matrix.of fun _ j => ∑ b, D (Sum.inr b) j := by
  refine Matrix.ext fun t j => ?_
  show ∑ i, Sum.elim (v t) (fun _ => (1 : ℝ)) i * D i j
    = ∑ i, v t i * D (Sum.inl i) j + ∑ b, D (Sum.inr b) j
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul]

omit [Fintype dOut] in
/-- A direction of the readout that does not move the output at `v = 0` does not move the bias. -/
private theorem bias_eq_zero [Subsingleton β] {D : Matrix (d ⊕ β) dOut ℝ}
    (h : withOnes β (0 : Matrix (Fin 2) d ℝ) * D = 0) (b : β) (j : dOut) :
    D (Sum.inr b) j = 0 := by
  rw [withOnes_mul, Matrix.zero_mul, zero_add] at h
  have h1 : ∑ b, D (Sum.inr b) j = 0 := congrFun (congrFun h 0) j
  rwa [Fintype.sum_subsingleton _ b] at h1

omit [Fintype d] [Fintype β] [Fintype dOut] in
/-- A readout is zero if its rows without the bias and the bias are zero. -/
private theorem eq_of_rows {D D' : Matrix (d ⊕ β) dOut ℝ}
    (h : D.submatrix Sum.inl id = D'.submatrix Sum.inl id)
    (h' : ∀ b j, D (Sum.inr b) j = D' (Sum.inr b) j) : D = D' :=
  Matrix.ext fun i j => match i with
    | .inl i => congrFun (congrFun h i) j
    | .inr b => h' b j

/-- **The readout,** Appendix B.4: if the rows of the readout without the bias have rank `d`, the
derivative of the output is injective at every hidden state, the pairs `(Z, Ḋ)` form a space of at
most the dimension of `𝔤`, and every direction of the readout has an effect. There is at most one
bias. -/
theorem readoutOnes_props [Subsingleton β] {χ : Normalization} (hχ : χ.Pos)
    {D : Matrix (d ⊕ β) dOut ℝ} (hD : (D.submatrix Sum.inl id).rank = Fintype.card d) :
    (readoutOnes β χ D).Analytic ∧ (∀ h, Function.Injective (fderiv ℝ (readoutOnes β χ D).B h)) ∧
      Module.finrank ℝ (readoutOnes β χ D).pairs ≤ χ.dim (Fintype.card d) ∧
      Module.finrank ℝ (commonKer (readoutOnes β χ D).R) = 0 := by
  classical
  let D₀ : Matrix d dOut ℝ := D.submatrix Sum.inl id
  let q : Matrix (d ⊕ β) dOut ℝ →ₗ[ℝ] Matrix d dOut ℝ :=
    { toFun := fun D' => D'.submatrix Sum.inl id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨hA, -, hP, hK⟩ := readout_props hχ (D := D₀) hD
  have hχa : AnalyticOnNhd ℝ (χ.map : Matrix (Fin 2) d ℝ → Matrix (Fin 2) d ℝ) Set.univ :=
    Normalization.analyticOnNhd_map hχ
  obtain ⟨Dp, hDp⟩ : ∃ Dp : Matrix dOut d ℝ, D₀ * Dp = 1 :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.1
      (Matrix.mulVec_surjective_iff_rank_eq_card.2 hD)
  -- the output is that of the readout without the bias, plus a matrix that does not move
  have hout : ∀ D' : Matrix (d ⊕ β) dOut ℝ,
      (fun h : Matrix (Fin 2) d ℝ => withOnes β (χ.map h) * D') = fun h =>
        χ.map h * D'.submatrix Sum.inl id + Matrix.of fun _ j => ∑ b, D' (Sum.inr b) j :=
    fun D' => funext fun h => withOnes_mul _ _
  have hBa : ∀ D' : Matrix (d ⊕ β) dOut ℝ,
      AnalyticOnNhd ℝ (fun h : Matrix (Fin 2) d ℝ => withOnes β (χ.map h) * D') Set.univ := by
    intro D'
    rw [hout]
    exact (Skips.analyticOnNhd_matrix_mul hχa analyticOnNhd_const).add analyticOnNhd_const
  have hB₀ : ∀ h, fderiv ℝ (readoutOnes β χ D).B h
      = fderiv ℝ (fun h : Matrix (Fin 2) d ℝ => χ.map h * D₀) h := by
    intro h
    show fderiv ℝ (fun h : Matrix (Fin 2) d ℝ => withOnes β (χ.map h) * D) h = _
    rw [hout]
    exact fderiv_add_const _
  -- the derivative of the output in the hidden state
  have hB : ∀ h k : Matrix (Fin 2) d ℝ, fderiv ℝ (fun h : Matrix (Fin 2) d ℝ => χ.map h * D₀) h k
      = fderiv ℝ (χ.map : Matrix (Fin 2) d ℝ → Matrix (Fin 2) d ℝ) h k * D₀ := by
    intro h k
    have h1 := hasDerivAt_comp_line (hA.output h (Set.mem_univ _)).differentiableAt k
    have h2 := hasDerivAt_matrix_mul (hasDerivAt_comp_line
      (hχa h (Set.mem_univ _)).differentiableAt k) (hasDerivAt_const (0 : ℝ) D₀)
    rw [Matrix.mul_zero, add_zero] at h2
    exact h1.unique h2
  -- the two spaces, with explicit types
  let K : Submodule ℝ (Matrix d d ℝ × Matrix (d ⊕ β) dOut ℝ) := (readoutOnes β χ D).pairs
  let K₀ : Submodule ℝ (Matrix d d ℝ × Matrix d dOut ℝ) := (Rest.readout (T := Fin 2) χ D₀).pairs
  let C : Submodule ℝ (Matrix (d ⊕ β) dOut ℝ) := commonKer (readoutOnes β χ D).R
  let C₀ : Submodule ℝ (Matrix d dOut ℝ) := commonKer (Rest.readout (T := Fin 2) χ D₀).R
  have hKm : ∀ x ∈ K, ∀ h : Matrix (Fin 2) d ℝ,
      fderiv ℝ (fun h : Matrix (Fin 2) d ℝ => χ.map h * D₀) h (h * x.1)
        + withOnes β (χ.map h) * x.2 = 0 := fun x hx h =>
    (congrArg (fun l : Matrix (Fin 2) d ℝ →L[ℝ] Matrix (Fin 2) dOut ℝ =>
      l (h * x.1) + withOnes β (χ.map h) * x.2) (hB₀ h)).symm.trans (hx h)
  have hCm : ∀ x ∈ C, ∀ h : Matrix (Fin 2) d ℝ, withOnes β (χ.map h) * x = 0 := fun x hx =>
    mem_commonKer.1 hx
  -- without the bias, the output moves as before
  have hrest : ∀ x : Matrix (d ⊕ β) dOut ℝ, (∀ b j, x (Sum.inr b) j = 0) →
      ∀ v : Matrix (Fin 2) d ℝ, withOnes β v * x = v * x.submatrix Sum.inl id := by
    intro x hx v
    have h2 : (Matrix.of fun _ j => ∑ b, x (Sum.inr b) j : Matrix (Fin 2) dOut ℝ) = 0 :=
      Matrix.ext fun _ j => Finset.sum_eq_zero fun b _ => hx b j
    rw [withOnes_mul, h2, add_zero]
  refine ⟨⟨hBa D, hBa⟩, fun h => ?_, ?_, ?_⟩
  · -- `Dχ(h)` is injective, and `D₀` has a right inverse
    have h1 : Function.Injective (fderiv ℝ (fun h : Matrix (Fin 2) d ℝ => χ.map h * D₀) h) := by
      intro k k' hk
      rw [hB, hB] at hk
      refine injective_fderiv_map hχ h ?_
      have h2 := congrArg (· * Dp) hk
      simpa only [Matrix.mul_assoc, hDp, Matrix.mul_one] using h2
    rw [hB₀]
    exact h1
  · -- at the hidden state `0` only the bias moves, so it does not move at all
    refine le_trans ?_ hP
    show Module.finrank ℝ K ≤ Module.finrank ℝ K₀
    have hbias : ∀ x ∈ K, ∀ b j, x.2 (Sum.inr b) j = 0 := by
      intro x hx
      have h1 := hKm x hx 0
      rw [Matrix.zero_mul, map_zero, zero_add, map_zero_state] at h1
      exact bias_eq_zero h1
    let l : K →ₗ[ℝ] K₀ :=
      LinearMap.restrict ((LinearMap.id : Matrix d d ℝ →ₗ[ℝ] Matrix d d ℝ).prodMap q)
        fun x hx h => by
          have h1 := hKm x hx h
          rw [hrest x.2 (hbias x hx)] at h1
          exact h1
    refine LinearMap.finrank_le_finrank_of_injective (f := l) fun x y hxy => ?_
    have h1 : x.1.1 = y.1.1 := congrArg (fun z => z.1.1) hxy
    have h2 : q x.1.2 = q y.1.2 := congrArg (fun z => z.1.2) hxy
    exact Subtype.ext (Prod.ext h1 (eq_of_rows h2 fun b j =>
      (hbias _ x.2 b j).trans (hbias _ y.2 b j).symm))
  · -- the same for the directions of the readout alone
    have hbias : ∀ x ∈ C, ∀ b j, x (Sum.inr b) j = 0 := by
      intro x hx
      have h1 := hCm x hx 0
      rw [map_zero_state] at h1
      exact bias_eq_zero h1
    let l : C →ₗ[ℝ] C₀ := LinearMap.restrict q fun x hx => mem_commonKer.2 fun h => by
      have h1 := hCm x hx h
      rw [hrest x (hbias x hx)] at h1
      exact h1
    show Module.finrank ℝ C = 0
    refine Nat.eq_zero_of_le_zero (le_trans (LinearMap.finrank_le_finrank_of_injective (f := l)
      fun x y hxy => ?_) hK.le)
    have h2 : q x.1 = q y.1 := congrArg (fun z => z.1) hxy
    exact Subtype.ext (eq_of_rows h2 fun b j =>
      (hbias _ x.2 b j).trans (hbias _ y.2 b j).symm)

/-! ### Helpers: the blocks after the first layer -/

/-- The partial derivative in the second argument of an analytic map. -/
private theorem fderiv_right_eq {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {F : A × B → C} (hF : AnalyticOnNhd ℝ F Set.univ) (a : A) (b : B) :
    fderiv ℝ (fun b' => F (a, b')) b
      = (fderiv ℝ F (a, b)).comp (ContinuousLinearMap.inr ℝ A B) :=
  (HasFDerivAt.comp (g := F) b (hF (a, b) (Set.mem_univ _)).differentiableAt.hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) a b)).fderiv

/-- The partial derivative in the first argument of an analytic map. -/
private theorem fderiv_left_eq {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {F : A × B → C} (hF : AnalyticOnNhd ℝ F Set.univ) (a : A) (b : B) :
    fderiv ℝ (fun a' => F (a', b)) a
      = (fderiv ℝ F (a, b)).comp (ContinuousLinearMap.inl ℝ A B) :=
  (HasFDerivAt.comp (g := F) a (hF (a, b) (Set.mem_univ _)).differentiableAt.hasFDerivAt
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) a b)).fderiv

/-- The derivative of an analytic map of two arguments along a fixed direction is analytic in the
first argument. -/
private theorem analyticOnNhd_fderiv_fst {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [CompleteSpace C] {F : A × B → C} (hF : AnalyticOnNhd ℝ F Set.univ) (b : B) (u : A × B) :
    AnalyticOnNhd ℝ (fun a => fderiv ℝ F (a, b) u) Set.univ := fun a _ =>
  analyticAt_fderiv_apply (hF (a, b) (Set.mem_univ _)) (analyticAt_id.prod analyticAt_const)
    analyticAt_const

/-- If the derivative of every block and that of the end are injective at all hidden states, so is
that of the output in the first hidden state. -/
private theorem injective_tailOut {r : Rest (Fin 2) d} (hr : r.Analytic)
    (hreg : ∀ h, Function.Injective (fderiv ℝ r.B h)) {b : Fin L → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {w : BlockWts b}
    (hw : ∀ ℓ (h : Matrix (Fin 2) d ℝ), Function.Injective (fderiv ℝ ((b ℓ).out 2 (w ℓ)) h))
    (h : Matrix (Fin 2) d ℝ) : Function.Injective (fderiv ℝ (tailOut b r w) h) := by
  have hd : ∀ ℓ, Differentiable ℝ fun h => hidden b 2 w h ℓ := fun ℓ h =>
    (analyticOnNhd_hidden (fun ℓ => hb ℓ 2) (fun _ => analyticOnNhd_const) analyticOnNhd_id ℓ h
      (Set.mem_univ _)).differentiableAt
  -- the chain rule, block after block
  have hh : ∀ ℓ, Function.Injective (fderiv ℝ (fun h => hidden b 2 w h ℓ) h) := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      show Function.Injective (fderiv ℝ (fun h : Matrix (Fin 2) d ℝ => h) h)
      rw [fderiv_fun_id]
      exact Function.injective_id
    | succ ℓ ih =>
      have h1 : DifferentiableAt ℝ ((b ℓ).out 2 (w ℓ)) (hidden b 2 w h ℓ.castSucc) :=
        ((hb ℓ 2 (w ℓ, hidden b 2 w h ℓ.castSucc) (Set.mem_univ _)).comp_of_eq
          (analyticAt_const.prod analyticAt_id) rfl).differentiableAt
      have h2 : HasFDerivAt (fun h => (b ℓ).out 2 (w ℓ) (hidden b 2 w h ℓ.castSucc)) _ h :=
        HasFDerivAt.comp h h1.hasFDerivAt (hd ℓ.castSucc h).hasFDerivAt
      show Function.Injective
        (fderiv ℝ (fun h => (b ℓ).out 2 (w ℓ) (hidden b 2 w h ℓ.castSucc)) h)
      rw [h2.fderiv]
      exact (hw ℓ _).comp ih
  have h1 : HasFDerivAt (tailOut b r w) _ h :=
    HasFDerivAt.comp h (hr.output _ (Set.mem_univ _)).differentiableAt.hasFDerivAt
      (hd (Fin.last L) h).hasFDerivAt
  rw [h1.fderiv]
  exact (hreg _).comp (hh _)

/-- The weights at which the derivative of the output is injective on a compact set form an open
set. -/
private theorem isOpen_injOn {r : Rest (Fin 2) d} (hr : r.Analytic) {b : Fin L → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {𝒦 : Set (Matrix (Fin 2) d ℝ)} (h𝒦 : IsCompact 𝒦) :
    IsOpen {w : BlockWts b | ∀ h ∈ 𝒦, Function.Injective (fderiv ℝ (tailOut b r w) h)} := by
  have hF := analyticOnNhd_tailOut hb hr
  -- the derivative is continuous in the weights and the hidden state together
  have hc : Continuous fun z : BlockWts b × Matrix (Fin 2) d ℝ =>
      fderiv ℝ (tailOut b r z.1) z.2 := by
    have e : (fun z : BlockWts b × Matrix (Fin 2) d ℝ => fderiv ℝ (tailOut b r z.1) z.2)
        = fun z => (fderiv ℝ
          (fun z : BlockWts b × Matrix (Fin 2) d ℝ => tailOut b r z.1 z.2) z).comp
            (ContinuousLinearMap.inr ℝ (BlockWts b) (Matrix (Fin 2) d ℝ)) :=
      funext fun z => fderiv_right_eq hF z.1 z.2
    rw [e]
    exact (continuousOn_univ.1 hF.fderiv.continuousOn).clm_comp continuous_const
  have ho := ContinuousLinearMap.isOpen_injective.preimage hc
  refine isOpen_iff_mem_nhds.2 fun w hw => ?_
  exact h𝒦.eventually_forall_of_forall_eventually fun h hh => ho.mem_nhds (hw h hh)

/-- **Weights after the first layer:** if all blocks are regular everywhere at some weights, and so
is the end `r`, then there are weights of the blocks at which the derivative of the output in the
first hidden state is injective on the compact set `𝒦`, with the bounds of (G2). -/
theorem exists_tailRest_injOn {g : ℕ} {r : Rest (Fin 2) d} (hr : r.Analytic)
    (hreg : ∀ h, Function.Injective (fderiv ℝ r.B h)) (hg : Module.finrank ℝ r.pairs ≤ g)
    (h0 : Module.finrank ℝ (commonKer r.R) = 0) (b : Fin L → Block d) (κ : Fin L → Link)
    (sym : Fin L → ℕ)
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) (hp : ∀ ℓ, (b ℓ).Passes g (κ ℓ) (sym ℓ)) (he : ∀ ℓ, (b ℓ).EverywhereRegular)
    {𝒦 : Set (Matrix (Fin 2) d ℝ)} (h𝒦 : IsCompact 𝒦) :
    ∃ w : BlockWts b, (∀ h ∈ 𝒦, Function.Injective (fderiv ℝ (tailRest b r w).B h)) ∧
      (firstFree κ → Module.finrank ℝ (tailRest b r w).pairs
        ≤ laterFree κ * g + g + ∑ ℓ, sym ℓ) ∧
      (¬ firstFree κ → Module.finrank ℝ (tailRest b r w).pairs
        ≤ laterFree κ * g + ∑ ℓ, sym ℓ) ∧
      Module.finrank ℝ (commonKer (tailRest b r w).R) ≤ laterFree κ * g + ∑ ℓ, sym ℓ := by
  classical
  obtain ⟨w₀, -, hP1, hP2, hK⟩ := exists_tailRest hr ⟨0, hreg 0⟩ hg h0 b κ sym hb hp
  have hF := analyticOnNhd_tailOut hb hr
  -- the motion of the output is analytic in the weights
  have hRa : ∀ (h : Matrix (Fin 2) d ℝ) (u : BlockWts b × r.U), AnalyticOnNhd ℝ (fun w =>
      fderiv ℝ (fun w' => tailOut b r w' h) w u.1 + r.R (hidden b 2 w h (Fin.last L)) u.2)
        Set.univ := by
    intro h u
    have h1 : AnalyticOnNhd ℝ (fun w => hidden b 2 w h (Fin.last L)) Set.univ :=
      analyticOnNhd_hidden (fun ℓ => hb ℓ 2) (fun ℓ =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (b ℓ).Wt) ℓ).analyticOnNhd _)
          analyticOnNhd_const _
    have h2 : (fun w => fderiv ℝ (fun w' => tailOut b r w' h) w u.1)
        = fun w => fderiv ℝ (fun z : BlockWts b × Matrix (Fin 2) d ℝ => tailOut b r z.1 z.2)
          (w, h) (u.1, 0) := funext fun w => by
      rw [fderiv_left_eq hF w h]
      rfl
    refine AnalyticOnNhd.add ?_ ((hr.motion u.2).comp h1 (Set.mapsTo_univ _ _))
    rw [h2]
    exact analyticOnNhd_fderiv_fst hF h _
  have hBa : ∀ h k : Matrix (Fin 2) d ℝ,
      AnalyticOnNhd ℝ (fun w => fderiv ℝ (tailOut b r w) h k) Set.univ := by
    intro h k
    have h2 : (fun w => fderiv ℝ (tailOut b r w) h k)
        = fun w => fderiv ℝ (fun z : BlockWts b × Matrix (Fin 2) d ℝ => tailOut b r z.1 z.2)
          (w, h) (0, k) := funext fun w =>
      congrArg (fun l => l k) (fderiv_right_eq hF w h)
    rw [h2]
    exact analyticOnNhd_fderiv_fst hF h _
  -- the pairs as a common kernel
  let R : BlockWts b → Matrix (Fin 2) d ℝ → (BlockWts b × r.U) →ₗ[ℝ] r.Y := fun w h =>
    (fderiv ℝ (fun w' => tailOut b r w' h) w).toLinearMap.coprod
      (r.R (hidden b 2 w h (Fin.last L)))
  let X : Matrix (Fin 2) d ℝ → Matrix d d ℝ →ₗ[ℝ] Matrix (Fin 2) d ℝ := fun h =>
    { toFun := fun Z => h * Z
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  let J : BlockWts b → Matrix (Fin 2) d ℝ → (Matrix d d ℝ × (BlockWts b × r.U)) →ₗ[ℝ] r.Y :=
    fun w h => ((fderiv ℝ (tailOut b r w) h).toLinearMap.comp (X h)).coprod (R w h)
  have hJ : ∀ w, Module.finrank ℝ (tailRest b r w).pairs = Module.finrank ℝ (commonKer (J w)) := by
    intro w
    let S : Submodule ℝ (Matrix d d ℝ × (BlockWts b × r.U)) := (tailRest b r w).pairs
    have e : S = commonKer (J w) := Submodule.ext fun x =>
      ⟨fun hx => mem_commonKer.2 hx, fun hx => mem_commonKer.1 hx⟩
    show Module.finrank ℝ S = _
    rw [e]
  have g1 := generically_finrank_commonKer_le J
    (fun h u => (hBa h (h * u.1)).add (hRa h u.2)) w₀
  have g2 := generically_finrank_commonKer_le R hRa w₀
  -- a generic property holds somewhere in the open set of the weights that are injective on `𝒦`
  choose q hq using he
  obtain ⟨w, hw, hw1, hw2⟩ := exists_mem_open_of_generically (g1.and g2) (isOpen_injOn hr hb h𝒦)
    ⟨q, fun h _ => injective_tailOut hr hreg hb hq h⟩
  rw [← hJ, ← hJ] at hw1
  exact ⟨w, hw, fun hf => hw1.trans (hP1 hf), fun hf => hw1.trans (hP2 hf), le_trans hw2 hK⟩

end LSTM
