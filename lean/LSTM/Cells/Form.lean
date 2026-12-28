import LSTM.Cells.Defs
import LinearHybrid.General.FreeNumbers
import LinearHybrid.General.Tangent
import LinearHybrid.Layers.GateNumbers
import LinearHybrid.Layers.GatedStep

/-!
# Cells whose numbers become independent

Paper, Appendix B.2: "When the weights in the argument of a sigmoid grow, the sigmoid approaches `0`
or `1` exponentially fast, and different arguments give different rates. So an identity that holds
for all inputs also holds with independent numbers in the place of the sigmoids." Appendix B.3 then
treats "One layer with independent numbers" (Lemma 7), and Appendix B.4 the step of the induction
over the layers. Everything here is for two tokens.

* `CellForm C K P sym`: what these proofs use of the cells `C`, for a matrix `K` through which the
  cells are read back and a matrix `P` behind the cells: weights that grow with a number `λ`, the
  numbers that become independent, the outputs `m` of the cells and their motion `ṁ` as functions of
  these numbers, and Lemma 7 for the cells (`CellForm.rigid`).
* `cellBlock_passes`: **Appendix B.4, "One more layer":** a layer whose cells have such a form
  passes (G1) and (G2) to the hidden state before it, with any of the skips.
* `Cells.Symmetric`: what the upper bound uses of the cells, Appendix B.1.
* `cellBlock_hasSymmetries`: the symmetries of the layer with its skip.
-/

namespace LSTM

open Matrix HyperLatent LinearHybrid Filter Topology
open scoped Matrix.Norms.Elementwise

variable {d n ρ : Type} [Fintype d] [Fintype n] [Fintype ρ]

/-- **Cells whose numbers become independent when their weights grow** (see the header). Appendix
B.2, "Growing weights": "Multiply the matrices `W_g` by `λ ≥ 1`, let `μ = 1/λ`, and write `λ Ẇ_g`,
`λ ḃ_g`, `λ Ṙ_g` and `λ ṗ_g` for the components of a direction. With independent numbers, `m_t` does
not depend on `λ`, and `ṁ_t` is `λ` times its value at `λ = 1`." -/
structure CellForm (C : Cells d n ρ) (K : Matrix n ρ ℝ) (P : Matrix n d ℝ) (sym : ℕ) where
  /-- The numbers of one token, and the columns of the weights in their arguments. At the input `y`
  the arguments are positive and linearly independent over the rational numbers. -/
  J : Type
  [fintypeJ : Fintype J]
  c : Matrix d J ℝ
  y : d → ℝ
  pos : ∀ j, 0 < (y ᵥ* c) j
  independent : LinearIndependent ℚ (y ᵥ* c)
  /-- The numbers `ς` of both tokens as a function of `e^{-λ v_t c_j}`, and the set of the
  independent numbers. -/
  N : Type
  [normedN : NormedAddCommGroup N]
  [spaceN : NormedSpace ℝ N]
  chart : (Fin 2 × J → ℝ) → N
  isChart : LocalChart chart
  dom : Set N
  isPreconnected_dom : IsPreconnected dom
  chart_mem : chart 0 ∈ dom
  /-- The weights that belong to the number `λ`. -/
  wt : ℝ → C.Wt
  /-- The outputs of the cells, and their motion when the inputs `v` move by `v'` and the weights
  along `w'`, as functions of the numbers. -/
  m : N → Matrix (Fin 2) n ℝ
  move : Matrix (Fin 2) d ℝ → N → (Matrix (Fin 2) d ℝ × C.Wt) →ₗ[ℝ] Matrix (Fin 2) n ℝ
  analytic_m : AnalyticOnNhd ℝ m dom
  analytic_move : ∀ x, AnalyticOnNhd ℝ
    (fun p : Matrix (Fin 2) d ℝ × N => move p.1 p.2 x) (Set.univ ×ˢ dom)
  /-- At the numbers that belong to the inputs they are the outputs and the motion of the cells. -/
  out_eq : ∀ lam : ℝ, 0 < lam → ∀ v, C.out 2 (wt lam) K v
    = m (chart fun i => Real.exp (-(lam * (v * c) i.1 i.2)))
  fderiv_eq : ∀ lam : ℝ, 0 < lam → ∀ (v v' : Matrix (Fin 2) d ℝ) (K' : Matrix n ρ ℝ) (w' : C.Wt),
    fderiv ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin 2) d ℝ => C.out 2 p.1 p.2.1 p.2.2)
        (wt lam, K, v) (lam • w', K', v')
      = lam • move v (chart fun i => Real.exp (-(lam * (v * c) i.1 i.2))) (v', w')
  /-- The outputs take all values. They can vanish and stand still when only the inputs move. And at
  generic values of the outputs, some numbers let every motion of the inputs through. -/
  onto : ∀ M : Matrix (Fin 2) n ℝ, ∃ ς ∈ dom, m ς = M
  closed : ∃ ς ∈ dom, m ς = 0 ∧ ∀ v v', move v ς (v', 0) = 0
  push : Generically fun M : Matrix (Fin 2) n ℝ => ∃ ς ∈ dom, m ς = M ∧
    ∀ v, Function.Injective fun v' => move v ς (v', 0) * P
  /-- **Lemma 7 for the cells.** Let the hidden state `h` move by `h Z` and the weights along `w'`,
  and let `ṁ P` depend only on `h` and `m`, as long as `(h, m)` lies in some open set `O`. Then `Z ∈
  𝔤`, the weights undo the change of basis `Z`, up to directions that never move the outputs, and
  the outputs stand still. -/
  undo : Matrix d d ℝ →ₗ[ℝ] C.Wt
  still : Submodule ℝ C.Wt
  finrank_still : Module.finrank ℝ still ≤ sym
  rigid : ∀ χ : Normalization, χ.Pos → ∀ (Z : Matrix d d ℝ) (w' : C.Wt)
    (O : Set (Matrix (Fin 2) d ℝ × Matrix (Fin 2) n ℝ)), IsOpen O → O.Nonempty →
    (∀ h, ∀ ς ∈ dom, ∀ ς' ∈ dom, m ς = m ς' → (h, m ς) ∈ O →
      move (χ.map h) ς (tangent χ Z (χ.map h), w') * P
        = move (χ.map h) ς' (tangent χ Z (χ.map h), w') * P) →
    Z ∈ χ.lie d ∧ w' + undo Z ∈ still ∧ ∀ v, ∀ ς ∈ dom, move v ς (v * Z, w') = 0

attribute [instance] CellForm.fintypeJ CellForm.normedN CellForm.spaceN

/-- The product of two matrices that move along curves. -/
private theorem hasDerivAt_mul_matrix {m k l : Type} [Fintype m] [Fintype k] [Fintype l]
    {f : ℝ → Matrix m k ℝ} {g : ℝ → Matrix k l ℝ} {f' : Matrix m k ℝ} {g' : Matrix k l ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun r => f r * g r) (f' * g s + f s * g') s :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hasDerivAt_mul_apply
    (fun a => hasDerivAt_pi.1 (hasDerivAt_pi.1 hf i) a)
    fun a => hasDerivAt_pi.1 (hasDerivAt_pi.1 hg a) j

/-- The layer with its skip is analytic in its weights and the hidden state together. -/
private theorem analyticOnNhd_cellBlock {C : Cells d n ρ} {T : ℕ}
    (hC : AnalyticOnNhd ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
      C.out T p.1 p.2.1 p.2.2) Set.univ)
    {read : Matrix n d ℝ → Matrix n ρ ℝ} (hread : AnalyticOnNhd ℝ read Set.univ)
    {write : Slot (Matrix n d ℝ)} {skip : Slot (Matrix d d ℝ)} {χ : Normalization} (hχ : χ.Pos) :
    AnalyticOnNhd ℝ (fun p : (cellBlock C read write skip χ).Wt × Matrix (Fin T) d ℝ =>
      (cellBlock C read write skip χ).out T p.1 p.2) Set.univ := by
  intro p _
  have hh : AnalyticAt ℝ
      (fun p : (C.Wt × write.Q × skip.Q) × Matrix (Fin T) d ℝ => p.2) p := analyticAt_snd
  have hq : AnalyticAt ℝ
      (fun p : (C.Wt × write.Q × skip.Q) × Matrix (Fin T) d ℝ => p.1) p := analyticAt_fst
  have hw := (analyticAt_fst (𝕜 := ℝ) (p := p.1)).comp_of_eq hq rfl
  have hs := (analyticAt_snd (𝕜 := ℝ) (p := p.1)).comp_of_eq hq rfl
  have hP := (write.analyticOnNhd_val _ (Set.mem_univ _)).comp_of_eq
    ((analyticAt_fst (𝕜 := ℝ) (p := p.1.2)).comp_of_eq hs rfl) rfl
  have hA := (skip.analyticOnNhd_val _ (Set.mem_univ _)).comp_of_eq
    ((analyticAt_snd (𝕜 := ℝ) (p := p.1.2)).comp_of_eq hs rfl) rfl
  have hK := (hread _ (Set.mem_univ _)).comp_of_eq hP rfl
  have hv := (Normalization.analyticOnNhd_map hχ _ (Set.mem_univ _)).comp_of_eq hh rfl
  exact (analyticAt_matrix_mul hh hA).fun_add
    (analyticAt_matrix_mul ((hC _ (Set.mem_univ _)).comp_of_eq (hw.prod (hK.prod hv)) rfl) hP)

/-- A point that moves along a line. -/
private theorem hasDerivAt_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x x' : E) :
    HasDerivAt (fun s : ℝ => x + s • x') x' 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x').const_add x

/-- The value of a slot along a line of its trained numbers. -/
private theorem hasDerivAt_slot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Slot E)
    (x x' : s.Q) : HasDerivAt (fun r : ℝ => s.val (x + r • x')) (s.lin x') 0 := by
  simp only [Slot.val_add_smul]
  exact hasDerivAt_line _ _

/-- The two partial derivatives of a map of two variables add up to the derivative along a line in
both variables. -/
private theorem fderiv_add_fderiv {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} (x x' : E) (y y' : F) {g' : G}
    (hf : DifferentiableAt ℝ (fun p : E × F => f p.1 p.2) (x, y))
    (h : HasDerivAt (fun s : ℝ => f (x + s • x') (y + s • y')) g' 0) :
    fderiv ℝ (fun q => f q y) x x' + fderiv ℝ (f x) y y' = g' := by
  have h2 : HasDerivAt (fun s : ℝ => f (x + s • x') (y + s • y'))
      (fderiv ℝ (fun p : E × F => f p.1 p.2) (x, y) (x', y')) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hf.hasFDerivAt
      ((hasDerivAt_line x x').prodMk (hasDerivAt_line y y')) (by simp)
  have h3 : HasFDerivAt (fun q => f q y) ((fderiv ℝ (fun p : E × F => f p.1 p.2) (x, y)).comp
      (ContinuousLinearMap.inl ℝ E F)) x :=
    HasFDerivAt.comp (g := fun p : E × F => f p.1 p.2) x hf.hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
  have h4 : HasFDerivAt (f x) ((fderiv ℝ (fun p : E × F => f p.1 p.2) (x, y)).comp
      (ContinuousLinearMap.inr ℝ E F)) y :=
    HasFDerivAt.comp (g := fun p : E × F => f p.1 p.2) y hf.hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
  rw [← h2.unique h, h3.fderiv, h4.fderiv]
  show fderiv ℝ _ (x, y) (x', 0) + fderiv ℝ _ (x, y) (0, y') = _
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- The layer with its skip is differentiable in its weights and the hidden state together. -/
private theorem differentiable_cellBlock {C : Cells d n ρ} {T : ℕ}
    (hC : AnalyticOnNhd ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
      C.out T p.1 p.2.1 p.2.2) Set.univ)
    {read : Matrix n d ℝ → Matrix n ρ ℝ} (hread : Differentiable ℝ read)
    {write : Slot (Matrix n d ℝ)} {skip : Slot (Matrix d d ℝ)} {χ : Normalization} (hχ : χ.Pos) :
    Differentiable ℝ (fun x : (C.Wt × write.Q × skip.Q) × Matrix (Fin T) d ℝ =>
      x.2 * skip.val x.1.2.2 + C.out T x.1.1 (read (write.val x.1.2.1)) (χ.map x.2)
        * write.val x.1.2.1) := by
  have hval : Differentiable ℝ write.val := fun x =>
    (write.analyticOnNhd_val x (Set.mem_univ _)).differentiableAt
  have hvalA : Differentiable ℝ skip.val := fun x =>
    (skip.analyticOnNhd_val x (Set.mem_univ _)).differentiableAt
  have hmap : Differentiable ℝ (χ.map : Matrix (Fin T) d ℝ → Matrix (Fin T) d ℝ) := fun x =>
    (Normalization.analyticOnNhd_map hχ x (Set.mem_univ _)).differentiableAt
  have hCd : Differentiable ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
      C.out T p.1 p.2.1 p.2.2) := fun x => (hC x (Set.mem_univ _)).differentiableAt
  have hG : Differentiable ℝ (fun x : (C.Wt × write.Q × skip.Q) × Matrix (Fin T) d ℝ =>
      (x.1.1, read (write.val x.1.2.1), χ.map x.2)) := (differentiable_fst.fst).prodMk
    ((hread.comp (hval.comp (differentiable_fst.snd.fst))).prodMk (hmap.comp differentiable_snd))
  have hmul : Differentiable ℝ (fun x : Matrix (Fin T) d ℝ × Matrix d d ℝ => x.1 * x.2) :=
    fun x => (analyticAt_matrix_mul analyticAt_fst analyticAt_snd).differentiableAt
  have hmul' : Differentiable ℝ (fun x : Matrix (Fin T) n ℝ × Matrix n d ℝ => x.1 * x.2) :=
    fun x => (analyticAt_matrix_mul analyticAt_fst analyticAt_snd).differentiableAt
  exact (hmul.comp (differentiable_snd.prodMk (hvalA.comp differentiable_fst.snd.snd))).add
    (hmul'.comp ((hCd.comp hG).prodMk (hval.comp differentiable_fst.snd.fst)))

/-- **The motion of the output of a layer with its skip,** when its weights and the hidden state
move together. -/
private theorem fderiv_cellBlock {C : Cells d n ρ} {T : ℕ}
    (hC : AnalyticOnNhd ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
      C.out T p.1 p.2.1 p.2.2) Set.univ)
    {read : Matrix n d ℝ → Matrix n ρ ℝ} (hread : Differentiable ℝ read)
    {write : Slot (Matrix n d ℝ)} {skip : Slot (Matrix d d ℝ)} {χ : Normalization} (hχ : χ.Pos)
    (w w' : C.Wt) (p p' : write.Q) (a a' : skip.Q) (h h' : Matrix (Fin T) d ℝ) :
    fderiv ℝ (fun q => (cellBlock C read write skip χ).out T q h) (w, p, a) (w', p', a')
        + fderiv ℝ ((cellBlock C read write skip χ).out T (w, p, a)) h h'
      = h' * skip.val a + h * skip.lin a'
        + (fderiv ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ => C.out T p.1 p.2.1 p.2.2)
            (w, read (write.val p), χ.map h)
            (w', fderiv ℝ read (write.val p) (write.lin p'), fderiv ℝ χ.map h h') * write.val p
          + C.out T w (read (write.val p)) (χ.map h) * write.lin p') := by
  -- the derivative along a line, computed by the rules for products
  have e1 := hasDerivAt_mul_matrix (hasDerivAt_line h h') (hasDerivAt_slot skip a a')
  have eK : HasDerivAt (fun s : ℝ => read (write.val (p + s • p')))
      (fderiv ℝ read (write.val p) (write.lin p')) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hread (write.val p)).hasFDerivAt
      (hasDerivAt_slot write p p') (by simp)
  have ev : HasDerivAt (fun s : ℝ => χ.map (h + s • h')) (fderiv ℝ χ.map h h') 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (Normalization.analyticOnNhd_map hχ h
      (Set.mem_univ _)).differentiableAt.hasFDerivAt (hasDerivAt_line h h') (by simp)
  have eC := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hC (w, read (write.val p), χ.map h) (Set.mem_univ _)).differentiableAt.hasFDerivAt
    ((hasDerivAt_line w w').prodMk (eK.prodMk ev)) (by simp)
  have e3 := e1.add (hasDerivAt_mul_matrix eC (hasDerivAt_slot write p p'))
  simp only [zero_smul, add_zero, Function.comp_apply] at e3
  exact fderiv_add_fderiv (E := C.Wt × write.Q × skip.Q)
    (f := (cellBlock C read write skip χ).out T) (w, p, a) (w', p', a') h h'
    (differentiable_cellBlock hC hread hχ _) e3

/-- A linear map that depends analytically on a parameter, at a vector that does so too. -/
private theorem analyticAt_linear_apply {X V E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : X → V →ₗ[ℝ] E} {v : X → V} {x₀ : X}
    (hM : ∀ u, AnalyticAt ℝ (fun x => M x u) x₀) (hv : AnalyticAt ℝ v x₀) :
    AnalyticAt ℝ (fun x => M x (v x)) x₀ := by
  let b := Module.finBasis ℝ V
  have h1 : (fun x => M x (v x)) = fun x => ∑ i, b.repr (v x) i • M x (b i) := funext fun x => by
    conv_lhs => rw [← b.sum_repr (v x), map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h1]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (((LinearMap.toContinuousLinearMap (b.coord i)).analyticAt _).comp_of_eq hv rfl).fun_smul
      (hM (b i))

/-- **Lemma 6 (a) for linear maps:** if a linear map that depends analytically on `μ = 1/λ`, on `x`
and on the numbers is injective for `μ = 1` and some free numbers, then it is injective at the true
numbers, for all large `λ` and some `x`. -/
private theorem eventually_exists_injective {ι X Y V E : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {𝒳 : Set X} (h𝒳 : IsOpen 𝒳)
    (h𝒳c : IsPreconnected 𝒳) {rate : ι → X → ℝ} (hrate : Rates 𝒳 rate) {𝒮 : (ι → ℝ) → Y}
    (h𝒮 : LocalChart 𝒮) {𝒱 : Set Y} (h𝒱 : IsPreconnected 𝒱) (h0 : 𝒮 0 ∈ 𝒱)
    {𝒯 : ℝ × X × Y → V →ₗ[ℝ] E}
    (h𝒯 : ∀ x, AnalyticOnNhd ℝ (fun p => 𝒯 p x) (Set.univ ×ˢ 𝒳 ×ˢ 𝒱))
    (hinj : ∃ x ∈ 𝒳, ∃ ς ∈ 𝒱, Function.Injective (𝒯 (1, x, ς))) :
    ∀ᶠ lam : ℝ in atTop, ∃ x ∈ 𝒳,
      Function.Injective (𝒯 (lam⁻¹, x, numbers 𝒮 rate lam x)) := by
  classical
  obtain ⟨x₁, hx₁, ς₁, hς₁, hi⟩ := hinj
  obtain ⟨L, hL⟩ := (𝒯 (1, x₁, ς₁)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  let b := Module.finBasis ℝ V
  let Δ : ℝ × X × Y → ℝ := fun p => (LinearMap.toMatrix b b (L ∘ₗ 𝒯 p)).det
  have hΔ : AnalyticOnNhd ℝ Δ (Set.univ ×ˢ 𝒳 ×ˢ 𝒱) := by
    have h2 : ∀ i j, AnalyticOnNhd ℝ (fun p => LinearMap.toMatrix b b (L ∘ₗ 𝒯 p) i j)
        (Set.univ ×ˢ 𝒳 ×ˢ 𝒱) := by
      intro i j
      have h3 : (fun p => LinearMap.toMatrix b b (L ∘ₗ 𝒯 p) i j)
          = fun p => LinearMap.toContinuousLinearMap (b.coord i ∘ₗ L) (𝒯 p (b j)) :=
        funext fun p => by
          rw [LinearMap.toMatrix_apply]
          rfl
      rw [h3]
      exact fun p hp => (ContinuousLinearMap.analyticAt _ _).comp (h𝒯 (b j) p hp)
    show AnalyticOnNhd ℝ (fun p => (LinearMap.toMatrix b b (L ∘ₗ 𝒯 p)).det) _
    simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => h2 _ _)
  have hΔ₁ : Δ (1, x₁, ς₁) = 1 := by
    show (LinearMap.toMatrix b b (L ∘ₗ 𝒯 (1, x₁, ς₁))).det = 1
    rw [hL, LinearMap.toMatrix_id, Matrix.det_one]
  have hΔi : ∀ p, Δ p ≠ 0 → Function.Injective (𝒯 p) := by
    intro p hp
    have h2 : IsUnit (LinearMap.det (L ∘ₗ 𝒯 p)) := by
      rw [isUnit_iff_ne_zero, ← LinearMap.det_toMatrix b]
      exact hp
    have h3 : LinearMap.ker (L ∘ₗ 𝒯 p) = ⊥ :=
      LinearMap.ker_eq_bot.2 (LinearEquiv.ofIsUnitDet (f := L ∘ₗ 𝒯 p) (v := b) (v' := b) (by
        rw [LinearMap.det_toMatrix]
        exact h2)).injective
    exact fun x y hxy => LinearMap.ker_eq_bot.1 h3 (congrArg L hxy)
  -- Lemma 6 (b) for the multiplication with the determinant
  have h2 := finrank_iInf_ker_le_of_freeNumbers h𝒳 h𝒳c hrate h𝒮 isPreconnected_univ
    (Set.mem_univ 0) (Set.mem_univ 1) h𝒱 h0 (𝒯 := fun p => Δ p • (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
      fun x p hp => (hΔ p hp).fun_smul analyticAt_const
  have h3 : (⨅ p : (𝒳 ×ˢ 𝒱 : Set (X × Y)),
      LinearMap.ker (Δ (1, p) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) : Submodule ℝ ℝ) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
    have h4 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx ⟨(x₁, ς₁), hx₁, hς₁⟩)
    have h5 : Δ (1, x₁, ς₁) * x = 0 := h4
    rwa [hΔ₁, one_mul] at h5
  filter_upwards [h2] with lam hlam
  rw [h3, finrank_bot] at hlam
  by_contra hall
  push Not at hall
  -- otherwise all determinants vanish, and the common kernel is not zero
  have h4 : (⨅ x : 𝒳, LinearMap.ker (Δ (lam⁻¹, x, numbers 𝒮 rate lam x)
      • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) : Submodule ℝ ℝ) = ⊤ := by
    refine (Submodule.eq_top_iff').2 fun x => (Submodule.mem_iInf _).2 fun h =>
      LinearMap.mem_ker.2 ?_
    have h5 : Δ (lam⁻¹, h, numbers 𝒮 rate lam h) = 0 := by
      by_contra h6
      exact hall h h.2 (hΔi _ h6)
    rw [h5, zero_smul]
    rfl
  rw [h4, finrank_top, Module.finrank_self] at hlam
  exact absurd hlam (by norm_num)

/-- **Lemma 6 (b) for one space of solutions:** a space of solutions at the true numbers has for
large `λ` at most the dimension of the common kernel with free numbers. -/
private theorem eventually_finrank_le_of_kernel {ι X Y V E : Type*} [Fintype ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {𝒳 : Set X}
    (h𝒳 : IsOpen 𝒳) (h𝒳c : IsPreconnected 𝒳) {rate : ι → X → ℝ} (hrate : Rates 𝒳 rate)
    {𝒮 : (ι → ℝ) → Y} (h𝒮 : LocalChart 𝒮) {𝒱 : Set Y} (h𝒱 : IsPreconnected 𝒱) (h0 : 𝒮 0 ∈ 𝒱)
    (𝒯 : ℝ × X × Y → V →ₗ[ℝ] E)
    (h𝒯 : ∀ x, AnalyticOnNhd ℝ (fun p => 𝒯 p x) (Set.univ ×ˢ 𝒳 ×ˢ 𝒱)) :
    ∀ᶠ lam : ℝ in atTop, ∀ N : Submodule ℝ V,
      (∀ x ∈ N, ∀ a, 𝒯 (lam⁻¹, a, numbers 𝒮 rate lam a) x = 0) →
      Module.finrank ℝ N ≤ Module.finrank ℝ
        (⨅ p : (𝒳 ×ˢ 𝒱 : Set (X × Y)), LinearMap.ker (𝒯 (1, p)) : Submodule ℝ V) := by
  filter_upwards [finrank_iInf_ker_le_of_freeNumbers h𝒳 h𝒳c hrate h𝒮 isPreconnected_univ
    (Set.mem_univ 0) (Set.mem_univ 1) h𝒱 h0 h𝒯] with lam h N hN
  refine (Submodule.finrank_mono fun x hx => ?_).trans h
  exact (Submodule.mem_iInf _).2 fun a => LinearMap.mem_ker.2 (hN x hx a)

section Step

variable {C : Cells d n ρ} {K : Matrix n ρ ℝ} {P : Matrix n d ℝ} {sym : ℕ}
  {QP QA : Type} [NormedAddCommGroup QP] [NormedSpace ℝ QP] [NormedAddCommGroup QA]
  [NormedSpace ℝ QA]

/-- **The motion of the output of the network, times `μ`,** as a function of `p = (μ, h, ς)`. The
unknowns are the motion of the hidden state `h`, a direction of the weights of the cells, of the
projection and of the skip, and a direction of the later weights. -/
private noncomputable def layerStep (F : CellForm C K P sym) (A : Matrix d d ℝ)
    (lP : QP →ₗ[ℝ] Matrix n d ℝ) (lA : QA →ₗ[ℝ] Matrix d d ℝ) (χ : Normalization)
    (r : Rest (Fin 2) d) (p : ℝ × Matrix (Fin 2) d ℝ × F.N) :
    (Matrix (Fin 2) d ℝ × (C.Wt × QP × QA) × r.U) →ₗ[ℝ] r.Y where
  toFun x := fderiv ℝ r.B (p.2.1 * A + F.m p.2.2 * P)
      (p.1 • (x.1 * A + p.2.1 * lA x.2.1.2.2 + F.m p.2.2 * lP x.2.1.2.1)
        + F.move (χ.map p.2.1) p.2.2 (fderiv ℝ χ.map p.2.1 x.1, x.2.1.1) * P)
    + p.1 • r.R (p.2.1 * A + F.m p.2.2 * P) x.2.2
  map_add' x y := by
    have h1 : F.move (χ.map p.2.1) p.2.2 (fderiv ℝ χ.map p.2.1 (x + y).1, (x + y).2.1.1)
        = F.move (χ.map p.2.1) p.2.2 (fderiv ℝ χ.map p.2.1 x.1, x.2.1.1)
          + F.move (χ.map p.2.1) p.2.2 (fderiv ℝ χ.map p.2.1 y.1, y.2.1.1) := by
      rw [← map_add, Prod.fst_add, map_add]
      rfl
    rw [h1]
    simp only [Prod.fst_add, Prod.snd_add, map_add, Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  map_smul' c x := by
    have h1 : F.move (χ.map p.2.1) p.2.2 (fderiv ℝ χ.map p.2.1 (c • x).1, (c • x).2.1.1)
        = c • F.move (χ.map p.2.1) p.2.2 (fderiv ℝ χ.map p.2.1 x.1, x.2.1.1) := by
      rw [← map_smul, Prod.smul_fst, map_smul]
      rfl
    rw [h1]
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, map_add, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, RingHom.id_apply, smul_comm c p.1]

variable (F : CellForm C K P sym) (A : Matrix d d ℝ) (lP : QP →ₗ[ℝ] Matrix n d ℝ)
  (lA : QA →ₗ[ℝ] Matrix d d ℝ) {χ : Normalization} {r : Rest (Fin 2) d}

omit [Fintype ρ] in
/-- It is analytic in `p`, along a motion of the hidden state that is analytic in `p`. -/
private theorem analyticAt_layerStep (hχ : χ.Pos) (hr : r.Analytic)
    {p : ℝ × Matrix (Fin 2) d ℝ × F.N} (hp : p.2.2 ∈ F.dom)
    {g : ℝ × Matrix (Fin 2) d ℝ × F.N → Matrix (Fin 2) d ℝ} (hg : AnalyticAt ℝ g p)
    (x : (C.Wt × QP × QA) × r.U) :
    AnalyticAt ℝ (fun p => layerStep F A lP lA χ r p (g p, x)) p := by
  have h1 : AnalyticAt ℝ (fun p : ℝ × Matrix (Fin 2) d ℝ × F.N => p.2.1) p :=
    analyticAt_fst.comp analyticAt_snd
  have h2 : AnalyticAt ℝ (fun p : ℝ × Matrix (Fin 2) d ℝ × F.N => p.2.2) p :=
    analyticAt_snd.comp analyticAt_snd
  have h3 : AnalyticAt ℝ (fun p : ℝ × Matrix (Fin 2) d ℝ × F.N => F.m p.2.2) p :=
    (F.analytic_m _ hp).comp_of_eq h2 rfl
  have hc : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E),
      AnalyticAt ℝ (fun _ : ℝ × Matrix (Fin 2) d ℝ × F.N => e) p := fun e => analyticAt_const
  have hv : AnalyticAt ℝ (fun p : ℝ × Matrix (Fin 2) d ℝ × F.N => χ.map p.2.1) p :=
    (Normalization.analyticOnNhd_map hχ _ (Set.mem_univ _)).comp_of_eq h1 rfl
  have hv' : AnalyticAt ℝ (fun p : ℝ × Matrix (Fin 2) d ℝ × F.N =>
      fderiv ℝ χ.map p.2.1 (g p)) p :=
    analyticAt_fderiv_apply (Normalization.analyticOnNhd_map hχ _ (Set.mem_univ _)) h1 hg
  have hy : AnalyticAt ℝ (fun p : ℝ × Matrix (Fin 2) d ℝ × F.N => p.2.1 * A + F.m p.2.2 * P) p :=
    (analyticAt_matrix_mul h1 (hc A)).fun_add (analyticAt_matrix_mul h3 (hc P))
  have hM : AnalyticAt ℝ (fun p : ℝ × Matrix (Fin 2) d ℝ × F.N =>
      F.move (χ.map p.2.1) p.2.2 (fderiv ℝ χ.map p.2.1 (g p), x.1.1)) p := by
    refine analyticAt_linear_apply (M := fun p : ℝ × Matrix (Fin 2) d ℝ × F.N =>
      F.move (χ.map p.2.1) p.2.2) (fun u => ?_) (hv'.prod (hc x.1.1))
    exact (F.analytic_move u (χ.map p.2.1, p.2.2) ⟨Set.mem_univ _, hp⟩).comp_of_eq
      (hv.prod h2) rfl
  have h4 := ((analyticAt_matrix_mul hg (hc A)).fun_add
    (analyticAt_matrix_mul h1 (hc (lA x.1.2.2)))).fun_add
      (analyticAt_matrix_mul h3 (hc (lP x.1.2.1)))
  exact (analyticAt_fderiv_apply (hr.output _ (Set.mem_univ _)) hy
    ((analyticAt_fst.fun_smul h4).fun_add (analyticAt_matrix_mul hM (hc P)))).fun_add
      (analyticAt_fst.fun_smul ((hr.motion x.2 _ (Set.mem_univ _)).comp_of_eq hy rfl))

omit [Fintype ρ] in
/-- **The equation (G2) with free numbers** holds for all hidden states, if it holds on an open set
of them that is not empty. -/
private theorem layerStep_forall (hχ : χ.Pos) (hr : r.Analytic)
    {𝒳 : Set (Matrix (Fin 2) d ℝ)} (h𝒳 : IsOpen 𝒳) (hne : 𝒳.Nonempty) {Z : Matrix d d ℝ}
    {w' : C.Wt} {p' : QP} {a' : QA} {u : r.U} {ς : F.N} (hς : ς ∈ F.dom)
    (hx : ∀ h ∈ 𝒳, layerStep F A lP lA χ r (1, h, ς) (h * Z, (w', p', a'), u) = 0)
    (h : Matrix (Fin 2) d ℝ) :
    fderiv ℝ r.B (h * A + F.m ς * P) (h * Z * A + h * lA a' + F.m ς * lP p'
        + F.move (χ.map h) ς (tangent χ Z (χ.map h), w') * P)
      + r.R (h * A + F.m ς * P) u = 0 := by
  have e1 : AnalyticOnNhd ℝ (fun h : Matrix (Fin 2) d ℝ =>
      layerStep F A lP lA χ r (1, h, ς) (h * Z, (w', p', a'), u)) Set.univ := fun h _ =>
    (analyticAt_layerStep F A lP lA hχ hr (p := (1, h, ς)) hς (g := fun p => p.2.1 * Z)
      (analyticAt_matrix_mul (analyticAt_fst.comp analyticAt_snd) analyticAt_const)
        ((w', p', a'), u)).comp_of_eq (f := fun h : Matrix (Fin 2) d ℝ => ((1 : ℝ), h, ς))
          (analyticAt_const.prod (analyticAt_id.prod analyticAt_const)) rfl
  obtain ⟨h₀, hh₀⟩ := hne
  have e2 := e1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ h₀) (Filter.eventually_of_mem (h𝒳.mem_nhds hh₀) hx) (Set.mem_univ h)
  have e3 : fderiv ℝ r.B (h * A + F.m ς * P)
      ((1 : ℝ) • (h * Z * A + h * lA a' + F.m ς * lP p')
        + F.move (χ.map h) ς (fderiv ℝ χ.map h (h * Z), w') * P)
        + (1 : ℝ) • r.R (h * A + F.m ς * P) u = 0 := e2
  rwa [one_smul, one_smul, fderiv_map_mul hχ] at e3

/-- A matrix whose products with all matrices of two rows vanish is zero. -/
private theorem eq_zero_of_forall_mul {m l : Type} [Fintype m] {X : Matrix m l ℝ}
    (hX : ∀ h : Matrix (Fin 2) m ℝ, h * X = 0) : X = 0 := by
  classical
  refine Matrix.ext fun i j => ?_
  have e1 := congrFun (congrFun (hX (Matrix.of fun _ => Pi.single i 1)) 0) j
  have e2 : ((Matrix.of fun _ : Fin 2 => Pi.single i (1 : ℝ)) * X) 0 j = X i j := by
    simp [Matrix.mul_apply, Pi.single_apply]
  exact e2.symm.trans e1

/-- **The later part of the network is regular on an open set** of hidden states `h` and outputs `M`
of the cells, which is not empty. -/
private theorem exists_open_regular [DecidableEq d] (hr : r.Analytic) (hreg : r.Regular)
    {P' : Matrix d n ℝ} (hP : P' * P = 1) :
    ∃ O : Set (Matrix (Fin 2) d ℝ × Matrix (Fin 2) n ℝ), IsOpen O ∧ O.Nonempty ∧
      ∀ x ∈ O, Function.Injective (fderiv ℝ r.B (x.1 * A + x.2 * P)) := by
  obtain ⟨y₀, hy₀⟩ := hreg
  obtain ⟨g, hg, ⟨y₁, hy₁⟩, hgi⟩ := generically_injective
    (fun y : Matrix (Fin 2) d ℝ => (fderiv ℝ r.B y).toLinearMap)
    (fun v y _ => analyticAt_fderiv_apply (hr.output y (Set.mem_univ _)) analyticAt_id
      analyticAt_const) (p₀ := y₀) hy₀
  have hya : ∀ x, AnalyticAt ℝ
      (fun x : Matrix (Fin 2) d ℝ × Matrix (Fin 2) n ℝ => x.1 * A + x.2 * P) x := fun x =>
    (analyticAt_matrix_mul analyticAt_fst analyticAt_const).fun_add
      (analyticAt_matrix_mul analyticAt_snd analyticAt_const)
  refine ⟨{x | g (x.1 * A + x.2 * P) ≠ 0}, isOpen_ne_fun (continuous_iff_continuousAt.2 fun x =>
    ((hg _ (Set.mem_univ _)).comp_of_eq (hya x) rfl).continuousAt) continuous_const,
      ⟨(0, y₁ * P'), ?_⟩, fun x hx => hgi _ hx⟩
  show g ((0 : Matrix (Fin 2) d ℝ) * A + y₁ * P' * P) ≠ 0
  rwa [Matrix.zero_mul, zero_add, Matrix.mul_assoc, hP, Matrix.mul_one]

/-- **The change of basis behind the layer:** if for all hidden states `h` and all outputs `M` of
the cells the motion `h X + M X'` of `h A + M P` is compensated by the direction `u` of the later
weights, then it is a change of basis `Z'`, and `(Z', u)` is a pair of the later part. -/
private theorem exists_pair_of_forall [DecidableEq d] {P' : Matrix d n ℝ} (hP : P' * P = 1)
    {O : Set (Matrix (Fin 2) d ℝ × Matrix (Fin 2) n ℝ)} (hO : IsOpen O) (hOne : O.Nonempty)
    (hinj : ∀ x ∈ O, Function.Injective (fderiv ℝ r.B (x.1 * A + x.2 * P)))
    {X : Matrix d d ℝ} {X' : Matrix n d ℝ} {u : r.U}
    (h2 : ∀ (h : Matrix (Fin 2) d ℝ) (M : Matrix (Fin 2) n ℝ),
      fderiv ℝ r.B (h * A + M * P) (h * X + M * X') + r.R (h * A + M * P) u = 0) :
    ∃ Z' : Matrix d d ℝ, X = A * Z' ∧ X' = P * Z' ∧
      ((Z', u) : Matrix d d ℝ × r.U) ∈ r.pairs := by
  have h3 : ∀ y : Matrix (Fin 2) d ℝ, fderiv ℝ r.B y (y * (P' * X')) + r.R y u = 0 := by
    intro y
    have e1 := h2 0 (y * P')
    rw [Matrix.zero_mul, Matrix.zero_mul, zero_add, zero_add, Matrix.mul_assoc y P' P, hP,
      Matrix.mul_one, Matrix.mul_assoc] at e1
    exact e1
  -- the two equations at the same hidden state behind the layer
  have h4 : ∀ (h : Matrix (Fin 2) d ℝ) (M : Matrix (Fin 2) n ℝ),
      h * X + M * X' - (h * A + M * P) * (P' * X') = 0 := by
    intro h M
    have e1 : AnalyticOnNhd ℝ (fun x : Matrix (Fin 2) d ℝ × Matrix (Fin 2) n ℝ =>
        x.1 * X + x.2 * X' - (x.1 * A + x.2 * P) * (P' * X')) Set.univ :=
      fun x _ => ((analyticAt_matrix_mul analyticAt_fst analyticAt_const).fun_add
        (analyticAt_matrix_mul analyticAt_snd analyticAt_const)).fun_sub (analyticAt_matrix_mul
          ((analyticAt_matrix_mul analyticAt_fst analyticAt_const).fun_add
            (analyticAt_matrix_mul analyticAt_snd analyticAt_const)) analyticAt_const)
    have e2 : ∀ x ∈ O, x.1 * X + x.2 * X' - (x.1 * A + x.2 * P) * (P' * X') = 0 := by
      intro x hx
      have e3 := (h2 x.1 x.2).trans (h3 (x.1 * A + x.2 * P)).symm
      exact sub_eq_zero.2 (hinj x hx (add_right_cancel e3))
    obtain ⟨x₀, hx₀⟩ := hOne
    have e4 := e1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ x₀) (Filter.eventually_of_mem (hO.mem_nhds hx₀) e2) (Set.mem_univ (h, M))
    exact e4
  refine ⟨P' * X', sub_eq_zero.1 (eq_zero_of_forall_mul fun h => ?_),
    sub_eq_zero.1 (eq_zero_of_forall_mul fun M => ?_), h3⟩
  · have e1 := h4 h 0
    rwa [Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero, Matrix.mul_assoc,
      ← Matrix.mul_sub] at e1
  · have e1 := h4 0 M
    rwa [Matrix.zero_mul, Matrix.zero_mul, zero_add, zero_add, Matrix.mul_assoc,
      ← Matrix.mul_sub] at e1

omit [Fintype ρ] in
/-- **(G2) with free numbers, one solution:** `Z ∈ 𝔤`, the weights of the cells undo `Z`, and the
other unknowns come from a pair `(Z', u)` of the later part of the network. -/
private theorem layerStep_free [DecidableEq d] (hχ : χ.Pos) (hr : r.Analytic) (hreg : r.Regular)
    {P' : Matrix d n ℝ} (hP : P' * P = 1) {𝒳 : Set (Matrix (Fin 2) d ℝ)} (h𝒳 : IsOpen 𝒳)
    (hne : 𝒳.Nonempty) {Z : Matrix d d ℝ} {w' : C.Wt} {p' : QP} {a' : QA} {u : r.U}
    (hx : ∀ h ∈ 𝒳, ∀ ς ∈ F.dom,
      layerStep F A lP lA χ r (1, h, ς) (h * Z, (w', p', a'), u) = 0) :
    Z ∈ χ.lie d ∧ w' + F.undo Z ∈ F.still ∧ ∃ Z' : Matrix d d ℝ, Z * A + lA a' = A * Z' ∧
      lP p' = P * Z' ∧ ((Z', u) : Matrix d d ℝ × r.U) ∈ r.pairs := by
  have h1 := fun h ς (hς : ς ∈ F.dom) =>
    layerStep_forall F A lP lA hχ hr h𝒳 hne hς (fun h hh => hx h hh ς hς) h
  obtain ⟨O, hO, hOne, hinj⟩ := exists_open_regular A hr hreg hP
  -- Lemma 7 for the cells
  obtain ⟨hZ, hstill, hmove⟩ := F.rigid χ hχ Z w' O hO hOne fun h ς hς ς' hς' hm hmem => by
    have e1 := h1 h ς hς
    have e2 := h1 h ς' hς'
    rw [← hm] at e2
    exact add_left_cancel (hinj _ hmem (add_right_cancel (e1.trans e2.symm)))
  refine ⟨hZ, hstill, exists_pair_of_forall A hP hO hOne hinj fun h M => ?_⟩
  -- the equation for all `h` and all outputs `M` of the cells
  obtain ⟨ς, hς, rfl⟩ := F.onto M
  have e1 := h1 h ς hς
  rwa [tangent_of_mem_lie hZ, hmove _ ς hς, Matrix.zero_mul, add_zero, Matrix.mul_assoc h,
    ← Matrix.mul_add] at e1

omit [Fintype ρ] in
/-- **(G2) with free numbers, the dimension:** the solutions are determined by a direction that
never moves the outputs of the cells and by the matrices `Z`, `Z'` and the direction `u`. If these
depend linearly on a point of a space `W`, the solutions have at most `sym + dim W` dimensions. -/
private theorem finrank_solutions_le [DecidableEq d] [FiniteDimensional ℝ QP]
    [FiniteDimensional ℝ QA] (hlP : Function.Injective lP) (hlA : Function.Injective lA)
    {P' : Matrix d n ℝ} (hP : P' * P = 1)
    {S : Submodule ℝ (Matrix d d ℝ × (C.Wt × QP × QA) × r.U)}
    {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (g : W →ₗ[ℝ] Matrix d d ℝ × Matrix d d ℝ × r.U)
    (hS : ∀ x ∈ S, x.2.1.1 + F.undo x.1 ∈ F.still ∧ ∃ Z' : Matrix d d ℝ,
      x.1 * A + lA x.2.1.2.2 = A * Z' ∧ lP x.2.1.2.1 = P * Z' ∧ ∃ w, g w = (x.1, Z', x.2.2)) :
    Module.finrank ℝ S ≤ sym + Module.finrank ℝ W := by
  -- the matrix `Z'` is `P' Ṗ`
  let Ψ : (Matrix d d ℝ × (C.Wt × QP × QA) × r.U) →ₗ[ℝ]
      C.Wt × (Matrix d d ℝ × Matrix d d ℝ × r.U) :=
    { toFun := fun x => (x.2.1.1 + F.undo x.1, (x.1, P' * lP x.2.1.2.1, x.2.2))
      map_add' := fun x y => by
        refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl))
        · show (x.2.1.1 + y.2.1.1) + F.undo (x.1 + y.1)
            = (x.2.1.1 + F.undo x.1) + (y.2.1.1 + F.undo y.1)
          rw [map_add]
          abel
        · show P' * lP (x.2.1.2.1 + y.2.1.2.1) = P' * lP x.2.1.2.1 + P' * lP y.2.1.2.1
          rw [map_add, Matrix.mul_add]
      map_smul' := fun c x => by
        refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ rfl))
        · show c • x.2.1.1 + F.undo (c • x.1) = c • (x.2.1.1 + F.undo x.1)
          rw [map_smul, smul_add]
        · show P' * lP (c • x.2.1.2.1) = c • (P' * lP x.2.1.2.1)
          rw [map_smul, Matrix.mul_smul] }
  have hZ' : ∀ {p' : QP} {Z' : Matrix d d ℝ}, lP p' = P * Z' → P' * lP p' = Z' := fun h => by
    rw [h, ← Matrix.mul_assoc, hP, Matrix.one_mul]
  have h1 : Function.Injective (Ψ.domRestrict S) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨⟨Z, ⟨w', p', a'⟩, u⟩, hx⟩ h0
    obtain ⟨-, Z', e1, e2, -⟩ := hS _ hx
    have i1 : w' + F.undo Z = 0 := congrArg (fun z => z.1) h0
    have i2 : Z = 0 := congrArg (fun z => z.2.1) h0
    have i3 : P' * lP p' = 0 := congrArg (fun z => z.2.2.1) h0
    have i4 : u = 0 := congrArg (fun z => z.2.2.2) h0
    dsimp only at e1 e2
    rw [hZ' e2] at i3
    rw [i3, Matrix.mul_zero] at e1 e2
    rw [i2, Matrix.zero_mul, zero_add] at e1
    rw [i2, map_zero, add_zero] at i1
    have i5 : p' = 0 := hlP (e2.trans (map_zero lP).symm)
    have i6 : a' = 0 := hlA (e1.trans (map_zero lA).symm)
    subst i1 i2 i4 i5 i6
    rfl
  have h2 : LinearMap.range (Ψ.domRestrict S) ≤ LinearMap.range (F.still.subtype.prodMap g) := by
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨e0, Z', -, e2, w, hw⟩ := hS x hx
    refine ⟨(⟨_, e0⟩, w), Prod.ext rfl ?_⟩
    show g w = (x.1, P' * lP x.2.1.2.1, x.2.2)
    rw [hw, hZ' e2]
  rw [← LinearMap.finrank_range_of_inj h1]
  refine (Submodule.finrank_mono h2).trans ((LinearMap.finrank_range_le _).trans ?_)
  rw [Module.finrank_prod]
  exact Nat.add_le_add_right F.finrank_still _

omit [Fintype ρ] in
/-- `layerStep` for `μ = 1`, if only the hidden state moves. -/
private theorem layerStep_one (h h' : Matrix (Fin 2) d ℝ) (ς : F.N) :
    layerStep F A lP lA χ r (1, h, ς) (h', 0) = fderiv ℝ r.B (h * A + F.m ς * P)
      (h' * A + F.move (χ.map h) ς (fderiv ℝ χ.map h h', 0) * P) := by
  show fderiv ℝ r.B (h * A + F.m ς * P) ((1 : ℝ) • (h' * A + h * lA 0 + F.m ς * lP 0)
      + F.move (χ.map h) ς (fderiv ℝ χ.map h h', 0) * P)
    + (1 : ℝ) • r.R (h * A + F.m ς * P) 0 = _
  rw [map_zero, map_zero, map_zero, Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero,
    smul_zero, add_zero, one_smul]

omit [Fintype ρ] in
/-- **(G1) with free numbers:** for some hidden state and some numbers the derivative of the output
in the hidden state is injective. -/
private theorem exists_injective_layerStep [DecidableEq d] (hχ : χ.Pos) (hr : r.Analytic)
    (hreg : r.Regular) {P' : Matrix d n ℝ} (hP : P' * P = 1) (hA : A = 0 ∨ IsUnit A.det)
    {𝒳 : Set (Matrix (Fin 2) d ℝ)} (h𝒳 : IsOpen 𝒳) (hne : 𝒳.Nonempty) :
    ∃ h ∈ 𝒳, ∃ ς ∈ F.dom,
      Function.Injective fun h' => layerStep F A lP lA χ r (1, h, ς) (h', 0) := by
  obtain ⟨y₀, hy₀⟩ := hreg
  obtain ⟨g, hg, ⟨y₁, hy₁⟩, hgi⟩ := generically_injective
    (fun y : Matrix (Fin 2) d ℝ => (fderiv ℝ r.B y).toLinearMap)
    (fun v y _ => analyticAt_fderiv_apply (hr.output y (Set.mem_univ _)) analyticAt_id
      analyticAt_const) (p₀ := y₀) hy₀
  rcases hA with rfl | hA
  · -- without a skip: generic outputs of the cells, and numbers that let every motion through
    have h1 : Generically fun M : Matrix (Fin 2) n ℝ => g (M * P) ≠ 0 :=
      ⟨fun M => g (M * P), fun M _ => (hg _ (Set.mem_univ _)).comp_of_eq
        (analyticAt_matrix_mul analyticAt_id analyticAt_const) rfl, ⟨y₁ * P', by
          show g (y₁ * P' * P) ≠ 0
          rwa [Matrix.mul_assoc, hP, Matrix.mul_one]⟩, fun _ hM => hM⟩
    obtain ⟨M, hM, ς, hς, rfl, hi⟩ := (h1.and F.push).exists_mem
    obtain ⟨h, hh⟩ := hne
    refine ⟨h, hh, ς, hς, fun x x' hxx => ?_⟩
    simp only [layerStep_one, Matrix.mul_zero, zero_add] at hxx
    exact injective_fderiv_map hχ h (hi _ (hgi _ hM hxx))
  · -- with a skip: numbers at which the outputs of the cells vanish and stand still
    obtain ⟨ς, hς, hm, hmove⟩ := F.closed
    have h1 : Generically fun h : Matrix (Fin 2) d ℝ => g (h * A) ≠ 0 :=
      ⟨fun h => g (h * A), fun h _ => (hg _ (Set.mem_univ _)).comp_of_eq
        (analyticAt_matrix_mul analyticAt_id analyticAt_const) rfl, ⟨y₁ * A⁻¹, by
          show g (y₁ * A⁻¹ * A) ≠ 0
          rwa [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.mul_one]⟩, fun _ hM => hM⟩
    obtain ⟨h, hh, hgh⟩ := exists_mem_open_of_generically h1 h𝒳 hne
    refine ⟨h, hh, ς, hς, fun x x' hxx => ?_⟩
    simp only [layerStep_one, hm, hmove, Matrix.zero_mul, add_zero] at hxx
    have h2 : x * A = x' * A := hgi _ hgh hxx
    have h3 := congrArg (· * A⁻¹) h2
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.mul_one] using h3

/-- **A solution of (G2) with free numbers:** the weights of the cells undo `Z`, and the other
unknowns come from a pair `(Z', u)` of the later part of the network. -/
private def IsSolution (r : Rest (Fin 2) d) (x : Matrix d d ℝ × (C.Wt × QP × QA) × r.U) : Prop :=
  x.2.1.1 + F.undo x.1 ∈ F.still ∧ ∃ Z' : Matrix d d ℝ, x.1 * A + lA x.2.1.2.2 = A * Z' ∧
    lP x.2.1.2.1 = P * Z' ∧ ((Z', x.2.2) : Matrix d d ℝ × r.U) ∈ r.pairs

omit [Fintype ρ] in
/-- **(G1) at the true numbers,** for all large `λ`. -/
private theorem eventually_injective_layerStep [DecidableEq d] (hχ : χ.Pos) (hr : r.Analytic)
    (hreg : r.Regular) {P' : Matrix d n ℝ} (hP : P' * P = 1) (hA : A = 0 ∨ IsUnit A.det)
    {𝒳 : Set (Matrix (Fin 2) d ℝ)} (h𝒳 : IsOpen 𝒳) (h𝒳c : IsPreconnected 𝒳) (hne : 𝒳.Nonempty)
    (hrate : Rates 𝒳 fun (i : Fin 2 × F.J) h => (χ.map h * F.c) i.1 i.2) :
    ∀ᶠ lam : ℝ in atTop, ∃ h, Function.Injective fun h' => layerStep F A lP lA χ r (lam⁻¹, h,
      numbers F.chart (fun (i : Fin 2 × F.J) h => (χ.map h * F.c) i.1 i.2) lam h) (h', 0) := by
  let 𝒯 : ℝ × Matrix (Fin 2) d ℝ × F.N → Matrix (Fin 2) d ℝ →ₗ[ℝ] r.Y := fun p =>
    layerStep F A lP lA χ r p ∘ₗ LinearMap.inl ℝ _ _
  have h1 : ∀ x, AnalyticOnNhd ℝ (fun p => 𝒯 p x) (Set.univ ×ˢ 𝒳 ×ˢ F.dom) := fun x p hp =>
    analyticAt_layerStep F A lP lA hχ hr hp.2.2 (g := fun _ => x) analyticAt_const 0
  have h2 : ∃ h ∈ 𝒳, ∃ ς ∈ F.dom, Function.Injective (𝒯 (1, h, ς)) :=
    exists_injective_layerStep F A lP lA hχ hr hreg hP hA h𝒳 hne
  filter_upwards [eventually_exists_injective h𝒳 h𝒳c hrate F.isChart F.isPreconnected_dom
    F.chart_mem h1 h2] with lam h3
  obtain ⟨h, -, h4⟩ := h3
  exact ⟨h, h4⟩

omit [Fintype ρ] in
/-- **(G2) at the true numbers,** for all large `λ`: the solutions have at most the dimension of a
space of solutions with free numbers. -/
private theorem eventually_finrank_layerStep [DecidableEq d] [FiniteDimensional ℝ QP]
    [FiniteDimensional ℝ QA] (hχ : χ.Pos) (hr : r.Analytic) (hreg : r.Regular) {P' : Matrix d n ℝ}
    (hP : P' * P = 1) {𝒳 : Set (Matrix (Fin 2) d ℝ)} (h𝒳 : IsOpen 𝒳) (h𝒳c : IsPreconnected 𝒳)
    (hne : 𝒳.Nonempty) (hrate : Rates 𝒳 fun (i : Fin 2 × F.J) h => (χ.map h * F.c) i.1 i.2) :
    ∃ S : Submodule ℝ (Matrix d d ℝ × (C.Wt × QP × QA) × r.U),
      (∀ x ∈ S, x.1 ∈ χ.lie d ∧ IsSolution F A lP lA r x) ∧
      ∀ᶠ lam : ℝ in atTop, ∀ N : Submodule ℝ (Matrix d d ℝ × (C.Wt × QP × QA) × r.U),
        (∀ x ∈ N, ∀ h, layerStep F A lP lA χ r (lam⁻¹, h,
          numbers F.chart (fun (i : Fin 2 × F.J) h => (χ.map h * F.c) i.1 i.2) lam h)
            (h * x.1, x.2) = 0) → Module.finrank ℝ N ≤ Module.finrank ℝ S := by
  let mulZ : Matrix (Fin 2) d ℝ → Matrix d d ℝ →ₗ[ℝ] Matrix (Fin 2) d ℝ := fun h =>
    { toFun := fun Z => h * Z
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  let 𝒯 : ℝ × Matrix (Fin 2) d ℝ × F.N → (Matrix d d ℝ × (C.Wt × QP × QA) × r.U) →ₗ[ℝ] r.Y :=
    fun p => layerStep F A lP lA χ r p ∘ₗ (mulZ p.2.1).prodMap LinearMap.id
  have h1 : ∀ x, AnalyticOnNhd ℝ (fun p => 𝒯 p x) (Set.univ ×ˢ 𝒳 ×ˢ F.dom) := fun x p hp =>
    analyticAt_layerStep F A lP lA hχ hr hp.2.2 (g := fun p => p.2.1 * x.1)
      (analyticAt_matrix_mul (analyticAt_fst.comp analyticAt_snd) analyticAt_const) x.2
  refine ⟨⨅ p : (𝒳 ×ˢ F.dom : Set (Matrix (Fin 2) d ℝ × F.N)), LinearMap.ker (𝒯 (1, p)),
    fun x hx => ?_, ?_⟩
  · exact layerStep_free F A lP lA hχ hr hreg hP h𝒳 hne fun h hh ς hς =>
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hx ⟨(h, ς), hh, hς⟩)
  · exact eventually_finrank_le_of_kernel h𝒳 h𝒳c hrate F.isChart F.isPreconnected_dom F.chart_mem
      𝒯 h1

omit [Fintype ρ] in
/-- **(G2) at the true numbers, for the solutions that do not move the hidden state,** for all large
`λ`. -/
private theorem eventually_finrank_layerStep_zero [DecidableEq d] [FiniteDimensional ℝ QP]
    [FiniteDimensional ℝ QA] (hχ : χ.Pos) (hr : r.Analytic) (hreg : r.Regular) {P' : Matrix d n ℝ}
    (hP : P' * P = 1) {𝒳 : Set (Matrix (Fin 2) d ℝ)} (h𝒳 : IsOpen 𝒳) (h𝒳c : IsPreconnected 𝒳)
    (hne : 𝒳.Nonempty) (hrate : Rates 𝒳 fun (i : Fin 2 × F.J) h => (χ.map h * F.c) i.1 i.2) :
    ∃ S : Submodule ℝ (Matrix d d ℝ × (C.Wt × QP × QA) × r.U),
      (∀ x ∈ S, x.1 = 0 ∧ IsSolution F A lP lA r x) ∧
      ∀ᶠ lam : ℝ in atTop, ∀ N : Submodule ℝ ((C.Wt × QP × QA) × r.U),
        (∀ x ∈ N, ∀ h, layerStep F A lP lA χ r (lam⁻¹, h,
          numbers F.chart (fun (i : Fin 2 × F.J) h => (χ.map h * F.c) i.1 i.2) lam h)
            (0, x) = 0) → Module.finrank ℝ N ≤ Module.finrank ℝ S := by
  let 𝒯 : ℝ × Matrix (Fin 2) d ℝ × F.N → ((C.Wt × QP × QA) × r.U) →ₗ[ℝ] r.Y := fun p =>
    layerStep F A lP lA χ r p ∘ₗ LinearMap.inr ℝ _ _
  have h1 : ∀ x, AnalyticOnNhd ℝ (fun p => 𝒯 p x) (Set.univ ×ˢ 𝒳 ×ˢ F.dom) := fun x p hp =>
    analyticAt_layerStep F A lP lA hχ hr hp.2.2 (g := fun _ => 0) analyticAt_const x
  refine ⟨(⨅ p : (𝒳 ×ˢ F.dom : Set (Matrix (Fin 2) d ℝ × F.N)), LinearMap.ker (𝒯 (1, p))).map
    (LinearMap.inr ℝ (Matrix d d ℝ) _), fun x hx => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨rfl, (layerStep_free F A lP lA hχ hr hreg hP h𝒳 hne (Z := 0) (w' := y.1.1)
      (p' := y.1.2.1) (a' := y.1.2.2) (u := y.2) fun h hh ς hς => ?_).2⟩
    rw [Matrix.mul_zero]
    exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hy ⟨(h, ς), hh, hς⟩)
  · have h2 := (Submodule.equivMapOfInjective (LinearMap.inr ℝ (Matrix d d ℝ) _)
      LinearMap.inr_injective (⨅ p : (𝒳 ×ˢ F.dom : Set (Matrix (Fin 2) d ℝ × F.N)),
        LinearMap.ker (𝒯 (1, p)))).finrank_eq
    exact (eventually_finrank_le_of_kernel h𝒳 h𝒳c hrate F.isChart F.isPreconnected_dom F.chart_mem
      𝒯 h1).mono fun lam h3 N hN => (h3 N hN).trans_eq h2

omit [Fintype n] in
/-- A pair `(0, u)` of the later part of the network is a direction `u` that does not move it. -/
private theorem mem_commonKer_of_pair {u : r.U} (hu : ((0, u) : Matrix d d ℝ × r.U) ∈ r.pairs) :
    u ∈ commonKer r.R := by
  refine mem_commonKer.2 fun h => ?_
  have e1 : fderiv ℝ r.B h (h * (0 : Matrix d d ℝ)) + r.R h u = 0 := hu h
  rwa [Matrix.mul_zero, map_zero, zero_add] at e1

/-- In a plain layer `Z' = 0`. -/
private theorem eq_zero_of_plain [DecidableEq d] {P' : Matrix d n ℝ} (hP : P' * P = 1) {k : Link}
    (hplain : k.plain → lP = 0) (hk : k.plain) {p' : QP} {Z' : Matrix d d ℝ}
    (h : lP p' = P * Z') : Z' = 0 := by
  rw [hplain hk, LinearMap.zero_apply] at h
  rw [← Matrix.one_mul Z', ← hP, Matrix.mul_assoc, ← h, Matrix.mul_zero]

/-- With an identity skip `Z = Z'`. -/
private theorem eq_of_tied [DecidableEq d] {k : Link} (htied : k.tied → A = 1 ∧ lA = 0)
    (hk : k.tied) {a' : QA} {Z Z' : Matrix d d ℝ} (h : Z * A + lA a' = A * Z') : Z = Z' := by
  rwa [(htied hk).1, (htied hk).2, LinearMap.zero_apply, add_zero, Matrix.mul_one,
    Matrix.one_mul] at h

omit [Fintype ρ] in
open Classical in
/-- **(G2) with free numbers for the pairs `(Z, η)`,** in all cases of the layer and its skip. -/
private theorem finrank_pairs_le [DecidableEq d] [FiniteDimensional ℝ QP] [FiniteDimensional ℝ QA]
    (hlP : Function.Injective lP) (hlA : Function.Injective lA) {P' : Matrix d n ℝ}
    (hP : P' * P = 1) {k : Link} (hplain : k.plain → lP = 0) (htied : k.tied → A = 1 ∧ lA = 0)
    {S : Submodule ℝ (Matrix d d ℝ × (C.Wt × QP × QA) × r.U)}
    (hS : ∀ x ∈ S, x.1 ∈ χ.lie d ∧ IsSolution F A lP lA r x) :
    Module.finrank ℝ S ≤ sym + (if k.tied then 0 else χ.dim (Fintype.card d))
      + (if k.plain then Module.finrank ℝ (commonKer r.R) else Module.finrank ℝ r.pairs) := by
  by_cases ht : k.tied <;> by_cases hp : k.plain
  · rw [ite_eq_left ht, ite_eq_left hp, add_zero]
    refine finrank_solutions_le F A lP lA hlP hlA hP
      (LinearMap.prod 0 (LinearMap.prod 0 (commonKer r.R).subtype)) fun x hx => ?_
    obtain ⟨-, i1, Z', i2, i3, i4⟩ := hS x hx
    have i5 := eq_zero_of_plain lP hP hplain hp i3
    have i6 := eq_of_tied A lA htied ht i2
    subst i5
    exact ⟨i1, 0, i2, i3, ⟨_, mem_commonKer_of_pair i4⟩, Prod.ext i6.symm rfl⟩
  · rw [ite_eq_left ht, ite_eq_right hp, add_zero]
    refine finrank_solutions_le F A lP lA hlP hlA hP
      (LinearMap.prod (LinearMap.fst ℝ _ _ ∘ₗ r.pairs.subtype) r.pairs.subtype) fun x hx => ?_
    obtain ⟨-, i1, Z', i2, i3, i4⟩ := hS x hx
    exact ⟨i1, Z', i2, i3, ⟨_, i4⟩, Prod.ext (eq_of_tied A lA htied ht i2).symm rfl⟩
  · rw [ite_eq_right ht, ite_eq_left hp, add_assoc, ← Normalization.finrank_lie d χ,
      ← Module.finrank_prod]
    refine finrank_solutions_le F A lP lA hlP hlA hP
      ((χ.lie d).subtype.prodMap (LinearMap.prod 0 (commonKer r.R).subtype)) fun x hx => ?_
    obtain ⟨i0, i1, Z', i2, i3, i4⟩ := hS x hx
    have i5 := eq_zero_of_plain lP hP hplain hp i3
    subst i5
    exact ⟨i1, 0, i2, i3, (⟨_, i0⟩, ⟨_, mem_commonKer_of_pair i4⟩), rfl⟩
  · rw [ite_eq_right ht, ite_eq_right hp, add_assoc, ← Normalization.finrank_lie d χ,
      ← Module.finrank_prod]
    refine finrank_solutions_le F A lP lA hlP hlA hP
      ((χ.lie d).subtype.prodMap r.pairs.subtype) fun x hx => ?_
    obtain ⟨i0, i1, Z', i2, i3, i4⟩ := hS x hx
    exact ⟨i1, Z', i2, i3, (⟨_, i0⟩, ⟨_, i4⟩), rfl⟩

omit [Fintype ρ] in
open Classical in
/-- **(G2) with free numbers for the directions `η` with `Z = 0`,** in all cases of the layer and
its skip. -/
private theorem finrank_commonKer_le [DecidableEq d] [FiniteDimensional ℝ QP]
    [FiniteDimensional ℝ QA] (hlP : Function.Injective lP) (hlA : Function.Injective lA)
    {P' : Matrix d n ℝ} (hP : P' * P = 1) {k : Link} (hplain : k.plain → lP = 0)
    (htied : k.tied → A = 1 ∧ lA = 0)
    {S : Submodule ℝ (Matrix d d ℝ × (C.Wt × QP × QA) × r.U)}
    (hS : ∀ x ∈ S, x.1 = 0 ∧ IsSolution F A lP lA r x) :
    Module.finrank ℝ S ≤ sym + (if k.tied ∨ k.plain then Module.finrank ℝ (commonKer r.R)
      else Module.finrank ℝ r.pairs) := by
  by_cases htp : k.tied ∨ k.plain
  · rw [ite_eq_left htp]
    refine finrank_solutions_le F A lP lA hlP hlA hP
      (LinearMap.prod 0 (LinearMap.prod 0 (commonKer r.R).subtype)) fun x hx => ?_
    obtain ⟨i0, i1, Z', i2, i3, i4⟩ := hS x hx
    have i5 : Z' = 0 := htp.elim (fun ht => (eq_of_tied A lA htied ht i2).symm.trans i0)
      fun hp => eq_zero_of_plain lP hP hplain hp i3
    subst i5
    exact ⟨i1, 0, i2, i3, ⟨_, mem_commonKer_of_pair i4⟩, Prod.ext i0.symm rfl⟩
  · rw [ite_eq_right htp]
    refine finrank_solutions_le F A lP lA hlP hlA hP
      (LinearMap.prod 0 r.pairs.subtype) fun x hx => ?_
    obtain ⟨i0, i1, Z', i2, i3, i4⟩ := hS x hx
    exact ⟨i1, Z', i2, i3, ⟨_, i4⟩, Prod.ext i0.symm rfl⟩

omit [Fintype ρ] in
open Classical in
/-- **What Lemma 6 gives for a layer:** one large `λ` at which (G1) and (G2) hold at the true
numbers. -/
private theorem exists_large [DecidableEq d] [FiniteDimensional ℝ QP] [FiniteDimensional ℝ QA]
    (hχ : χ.Pos) (hr : r.Analytic) (hreg : r.Regular) {P' : Matrix d n ℝ} (hP : P' * P = 1)
    (hA : A = 0 ∨ IsUnit A.det) (hlP : Function.Injective lP) (hlA : Function.Injective lA)
    {k : Link} (hplain : k.plain → lP = 0) (htied : k.tied → A = 1 ∧ lA = 0) :
    ∃ lam : ℝ, 0 < lam ∧
      (∃ h, Function.Injective fun h' => layerStep F A lP lA χ r (lam⁻¹, h,
        numbers F.chart (fun (i : Fin 2 × F.J) h => (χ.map h * F.c) i.1 i.2) lam h) (h', 0)) ∧
      (∀ N : Submodule ℝ (Matrix d d ℝ × (C.Wt × QP × QA) × r.U),
        (∀ x ∈ N, ∀ h, layerStep F A lP lA χ r (lam⁻¹, h,
          numbers F.chart (fun (i : Fin 2 × F.J) h => (χ.map h * F.c) i.1 i.2) lam h)
            (h * x.1, x.2) = 0) →
        Module.finrank ℝ N ≤ sym + (if k.tied then 0 else χ.dim (Fintype.card d))
          + (if k.plain then Module.finrank ℝ (commonKer r.R) else Module.finrank ℝ r.pairs)) ∧
      ∀ N : Submodule ℝ ((C.Wt × QP × QA) × r.U),
        (∀ x ∈ N, ∀ h, layerStep F A lP lA χ r (lam⁻¹, h,
          numbers F.chart (fun (i : Fin 2 × F.J) h => (χ.map h * F.c) i.1 i.2) lam h)
            (0, x) = 0) →
        Module.finrank ℝ N ≤ sym + (if k.tied ∨ k.plain then Module.finrank ℝ (commonKer r.R)
          else Module.finrank ℝ r.pairs) := by
  -- a set of hidden states on which the arguments are positive
  obtain ⟨𝒳, h𝒳, h𝒳c, hne, hpos, -⟩ := exists_nhd_of_gates (T := Fin 2) hχ F.pos
    (ι := Empty) (f := fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
  have hrate := rates_of_gates hχ F.independent h𝒳 hne hpos
  -- one large `λ` for the three claims
  have c₁ := eventually_injective_layerStep F A lP lA hχ hr hreg hP hA h𝒳 h𝒳c hne hrate
  obtain ⟨S, hS, c₂⟩ := eventually_finrank_layerStep F A lP lA hχ hr hreg hP h𝒳 h𝒳c hne hrate
  obtain ⟨S₀, hS₀, c₃⟩ := eventually_finrank_layerStep_zero F A lP lA hχ hr hreg hP h𝒳 h𝒳c hne
    hrate
  obtain ⟨lam, ⟨hh₁, hSN, hS₀N⟩, hlam⟩ :=
    ((c₁.and (c₂.and c₃)).and (eventually_gt_atTop 0)).exists
  exact ⟨lam, hlam, hh₁,
    fun N hN => (hSN N hN).trans (finrank_pairs_le F A lP lA hlP hlA hP hplain htied hS),
    fun N hN => (hS₀N N hN).trans (finrank_commonKer_le F A lP lA hlP hlA hP hplain htied hS₀)⟩

/-- **From weights that move by `λ w'` to weights that move by `w'`:** if linear maps `M h` are up
to the factor `1/λ` the motions of `B'` with the weights scaled by `λ`, then what is known of `M`
holds for `B'`. -/
private theorem transfer {W V U E : Type} [AddCommGroup W] [Module ℝ W] [AddCommGroup V]
    [Module ℝ V] [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B' : Matrix (Fin 2) d ℝ → E} {R' : Matrix (Fin 2) d ℝ → ((W × V) × U) →ₗ[ℝ] E} {lam : ℝ}
    (hlam : 0 < lam) {M : Matrix (Fin 2) d ℝ → (Matrix (Fin 2) d ℝ × (W × V) × U) →ₗ[ℝ] E}
    (key : ∀ h h' w v u, M h (h', (w, v), u)
      = lam⁻¹ • (fderiv ℝ B' h h' + R' h ((lam • w, v), u))) :
    (∀ h, (Function.Injective fun h' => M h (h', 0)) → Function.Injective (fderiv ℝ B' h)) ∧
    (∀ s : ℕ, (∀ N : Submodule ℝ (Matrix d d ℝ × (W × V) × U),
        (∀ x ∈ N, ∀ h, M h (h * x.1, x.2) = 0) → Module.finrank ℝ N ≤ s) →
      ∀ N : Submodule ℝ (Matrix d d ℝ × (W × V) × U),
        (∀ x ∈ N, ∀ h, fderiv ℝ B' h (h * x.1) + R' h x.2 = 0) → Module.finrank ℝ N ≤ s) ∧
    ∀ s : ℕ, (∀ N : Submodule ℝ ((W × V) × U),
        (∀ x ∈ N, ∀ h, M h (0, x) = 0) → Module.finrank ℝ N ≤ s) →
      ∀ N : Submodule ℝ ((W × V) × U),
        (∀ x ∈ N, ∀ h, R' h x = 0) → Module.finrank ℝ N ≤ s := by
  have hlam' : lam⁻¹ ≠ 0 := inv_ne_zero hlam.ne'
  let σ : ((W × V) × U) →ₗ[ℝ] ((W × V) × U) :=
    ((lam⁻¹ • LinearMap.id).prodMap LinearMap.id).prodMap LinearMap.id
  have hσ : ∀ h h' x, M h (h', σ x) = lam⁻¹ • (fderiv ℝ B' h h' + R' h x) := by
    rintro h h' ⟨⟨w, v⟩, u⟩
    refine (key h h' (lam⁻¹ • w) v u).trans ?_
    rw [smul_inv_smul₀ hlam.ne']
  have hσi : Function.Injective σ := by
    rintro ⟨⟨w, v⟩, u⟩ ⟨⟨w', v'⟩, u'⟩ hx
    have i1 : lam⁻¹ • w = lam⁻¹ • w' := congrArg (fun z => z.1.1) hx
    have i2 : v = v' := congrArg (fun z => z.1.2) hx
    have i3 : u = u' := congrArg (fun z => z.2) hx
    have i4 : w = w' := by
      have i5 := congrArg (fun z => lam • z) i1
      simpa only [smul_inv_smul₀ hlam.ne'] using i5
    rw [i4, i2, i3]
  refine ⟨fun h hh x y hxy => hh ?_, fun s hs N hN => ?_, fun s hs N hN => ?_⟩
  · have e1 : ∀ h', M h (h', 0) = lam⁻¹ • fderiv ℝ B' h h' := fun h' => by
      have e2 := hσ h h' 0
      rwa [map_zero, map_zero, add_zero] at e2
    exact (e1 x).trans ((congrArg (fun y => lam⁻¹ • y) hxy).trans (e1 y).symm)
  · have hσ' : Function.Injective ((LinearMap.id : Matrix d d ℝ →ₗ[ℝ] _).prodMap σ) :=
      Function.injective_id.prodMap hσi
    refine (Submodule.equivMapOfInjective _ hσ' N).finrank_eq.trans_le (hs _ ?_)
    rintro _ ⟨x, hx, rfl⟩ h
    refine (hσ h (h * x.1) x.2).trans ?_
    rw [hN x hx h, smul_zero]
  · refine (Submodule.equivMapOfInjective σ hσi N).finrank_eq.trans_le (hs _ ?_)
    rintro _ ⟨x, hx, rfl⟩ h
    rw [hσ, map_zero, zero_add, hN x hx h, smul_zero]

end Step

/-- A differentiable map of two variables is differentiable in the second one. -/
private theorem differentiable_right {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} (hf : Differentiable ℝ (fun p : E × F => f p.1 p.2)) (x : E) :
    Differentiable ℝ (f x) := fun y =>
  (HasFDerivAt.comp (g := fun p : E × F => f p.1 p.2) y (hf (x, y)).hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)).differentiableAt

/-- The layer with its skip is differentiable in the hidden state. -/
private theorem differentiable_cellBlock_out {C : Cells d n ρ} {T : ℕ}
    (hC : AnalyticOnNhd ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
      C.out T p.1 p.2.1 p.2.2) Set.univ)
    {read : Matrix n d ℝ → Matrix n ρ ℝ} (hread : Differentiable ℝ read)
    {write : Slot (Matrix n d ℝ)} {skip : Slot (Matrix d d ℝ)} {χ : Normalization} (hχ : χ.Pos)
    (q : C.Wt × write.Q × skip.Q) :
    Differentiable ℝ ((cellBlock C read write skip χ).out T q) :=
  differentiable_right (E := C.Wt × write.Q × skip.Q)
    (f := (cellBlock C read write skip χ).out T) (differentiable_cellBlock hC hread hχ) q

omit [Fintype n] [Fintype ρ] in
/-- **The motion of the output of the part of the network before a block,** when the hidden state
and all weights move. -/
private theorem fderiv_beforeBlock {b : Block d} {r : Rest (Fin 2) d} (hr : r.Analytic)
    {q q' : b.Wt} {h h' y : Matrix (Fin 2) d ℝ} (hb : DifferentiableAt ℝ (b.out 2 q) h)
    (hy : b.out 2 q h = y)
    (u : r.U) :
    fderiv ℝ (beforeBlock r b q).B h h' + (beforeBlock r b q).R h (q', u)
      = fderiv ℝ r.B y (fderiv ℝ (fun q => b.out 2 q h) q q' + fderiv ℝ (b.out 2 q) h h')
        + r.R y u := by
  subst hy
  have e1 : HasFDerivAt (fun h => r.B (b.out 2 q h)) _ h := HasFDerivAt.comp (g := r.B)
    (f := b.out 2 q) h (hr.output _ (Set.mem_univ (b.out 2 q h))).differentiableAt.hasFDerivAt
      hb.hasFDerivAt
  have e2 : fderiv ℝ (beforeBlock r b q).B h h'
      = fderiv ℝ r.B (b.out 2 q h) (fderiv ℝ (b.out 2 q) h h') := DFunLike.congr_fun e1.fderiv h'
  rw [map_add, add_comm (fderiv ℝ r.B (b.out 2 q h) _), add_assoc]
  exact congrArg₂ (fun x y : r.Y => x + y) e2 rfl

/-- **`layerStep` at the true numbers:** the motion of the output of the part of the network before
the layer, times `μ = 1/λ`, if the weights that grow move by `λ w'`. -/
private theorem layerStep_numbers {C : Cells d n ρ}
    (hC : AnalyticOnNhd ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin 2) d ℝ =>
      C.out 2 p.1 p.2.1 p.2.2) Set.univ)
    {read : Matrix n d ℝ → Matrix n ρ ℝ} (hread : Differentiable ℝ read)
    {write : Slot (Matrix n d ℝ)} {skip : Slot (Matrix d d ℝ)} {χ : Normalization} (hχ : χ.Pos)
    {sym : ℕ} {p₀ : write.Q} (F : CellForm C (read (write.val p₀)) (write.val p₀) sym)
    (a₀ : skip.Q) {r : Rest (Fin 2) d} (hr : r.Analytic) {lam : ℝ} (hlam : 0 < lam)
    (h h' : Matrix (Fin 2) d ℝ) (w' : C.Wt) (p' : write.Q) (a' : skip.Q) (u : r.U) :
    layerStep F (skip.val a₀) write.lin skip.lin χ r (lam⁻¹, h,
        numbers F.chart (fun (i : Fin 2 × F.J) h => (χ.map h * F.c) i.1 i.2) lam h)
        (h', (w', p', a'), u)
      = lam⁻¹ • (fderiv ℝ
            (beforeBlock r (cellBlock C read write skip χ) (F.wt lam, p₀, a₀)).B h h'
          + (beforeBlock r (cellBlock C read write skip χ) (F.wt lam, p₀, a₀)).R h
            ((lam • w', p', a'), u)) := by
  obtain ⟨ς, hς⟩ : ∃ ς, ς = numbers F.chart
    (fun (i : Fin 2 × F.J) h => (χ.map h * F.c) i.1 i.2) lam h := ⟨_, rfl⟩
  have e1 : C.out 2 (F.wt lam) (read (write.val p₀)) (χ.map h) = F.m ς := by
    rw [hς]
    exact F.out_eq lam hlam (χ.map h)
  have e2 := F.fderiv_eq lam hlam (χ.map h) (fderiv ℝ χ.map h h')
    (fderiv ℝ read (write.val p₀) (write.lin p')) w'
  have e3 := fderiv_cellBlock (write := write) (skip := skip) hC hread hχ (F.wt lam) (lam • w') p₀
    p' a₀ a' h h'
  have e4 : (cellBlock C read write skip χ).out 2 (F.wt lam, p₀, a₀) h
      = h * skip.val a₀ + F.m ς * write.val p₀ := by
    rw [← e1]
    rfl
  have e5 := fderiv_beforeBlock (q' := (lam • w', p', a')) (h' := h') hr
    (differentiable_cellBlock_out hC hread hχ (F.wt lam, p₀, a₀) h) e4 u
  have e7 : F.move (χ.map h) ς (fderiv ℝ χ.map h h', w') = lam⁻¹ • fderiv ℝ
      (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin 2) d ℝ => C.out 2 p.1 p.2.1 p.2.2)
        (F.wt lam, read (write.val p₀), χ.map h)
        (lam • w', fderiv ℝ read (write.val p₀) (write.lin p'), fderiv ℝ χ.map h h') := by
    rw [e2, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, hς]
    rfl
  rw [← hς, e5, e3, e1]
  show fderiv ℝ r.B (h * skip.val a₀ + F.m ς * write.val p₀)
      (lam⁻¹ • (h' * skip.val a₀ + h * skip.lin a' + F.m ς * write.lin p')
        + F.move (χ.map h) ς (fderiv ℝ χ.map h h', w') * write.val p₀)
    + lam⁻¹ • r.R (h * skip.val a₀ + F.m ς * write.val p₀) u = _
  rw [e7]
  generalize fderiv ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin 2) d ℝ => C.out 2 p.1 p.2.1 p.2.2)
    _ _ = X
  rw [Matrix.smul_mul, ← smul_add, map_smul, ← smul_add]
  congr 3
  abel

/-- **One more layer,** Appendix B.4. Let the cells of a layer have a `CellForm` for a value `P` of
its projection that has rank `d`, and let its skip be zero and fixed, or have an invertible value.
Then the layer passes (G1) and (G2) to the hidden state before it. -/
theorem cellBlock_passes [DecidableEq d] {C : Cells d n ρ}
    (hC : AnalyticOnNhd ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin 2) d ℝ =>
      C.out 2 p.1 p.2.1 p.2.2) Set.univ)
    {read : Matrix n d ℝ → Matrix n ρ ℝ} (hread : Differentiable ℝ read)
    {write : Slot (Matrix n d ℝ)} {skip : Slot (Matrix d d ℝ)} {χ : Normalization} (hχ : χ.Pos)
    {sym : ℕ} {p₀ : write.Q} (hP : ∃ P' : Matrix d n ℝ, P' * write.val p₀ = 1)
    (F : CellForm C (read (write.val p₀)) (write.val p₀) sym)
    {a₀ : skip.Q} (hA : (skip.val a₀ = 0 ∧ skip.lin = 0) ∨ IsUnit (skip.val a₀).det)
    {k : Link} (hplain : k.plain → write.lin = 0)
    (htied : k.tied → skip.val a₀ = 1 ∧ skip.lin = 0) :
    (cellBlock C read write skip χ).Passes (χ.dim (Fintype.card d)) k sym := by
  intro r hr hreg
  obtain ⟨P', hP⟩ := hP
  obtain ⟨lam, hlam, ⟨h₁, hh₁⟩, hN, hN₀⟩ := exists_large F (skip.val a₀) write.lin skip.lin hχ hr
    hreg hP (hA.imp And.left id) write.lin_injective skip.lin_injective hplain htied
  let B' : Matrix (Fin 2) d ℝ → r.Y :=
    (beforeBlock r (cellBlock C read write skip χ) (F.wt lam, p₀, a₀)).B
  let R' : Matrix (Fin 2) d ℝ → ((C.Wt × write.Q × skip.Q) × r.U) →ₗ[ℝ] r.Y :=
    (beforeBlock r (cellBlock C read write skip χ) (F.wt lam, p₀, a₀)).R
  have key : ∀ h h' w' (v' : write.Q × skip.Q) u, layerStep F (skip.val a₀) write.lin skip.lin χ r
      (lam⁻¹, h, numbers F.chart (fun (i : Fin 2 × F.J) h => (χ.map h * F.c) i.1 i.2) lam h)
        (h', (w', v'), u) = lam⁻¹ • (fderiv ℝ B' h h' + R' h ((lam • w', v'), u)) :=
    fun h h' w' v' u => layerStep_numbers hC hread hχ F a₀ hr hlam h h' w' v'.1 v'.2 u
  obtain ⟨t₁, t₂, t₃⟩ := transfer hlam key
  refine ⟨(F.wt lam, p₀, a₀), ⟨h₁, t₁ h₁ hh₁⟩, ?_, ?_⟩
  · exact t₂ _ hN (beforeBlock r (cellBlock C read write skip χ) (F.wt lam, p₀, a₀)).pairs
      fun x hx => hx
  · exact t₃ _ hN₀ (commonKer R') fun x hx h => mem_commonKer.1 hx h

/-- **The symmetries of cells,** Appendix B.1, as the upper bound uses them. The cells are analytic
in everything together, and causal. At all weights their outputs do not change along a space of
directions of dimension at least `sym`. And if the inputs move by `v Z` and the matrix `K` by
`K Y`, a direction of the weights that is linear in `(Z, Y)` keeps the outputs fixed. -/
structure Cells.Symmetric (C : Cells d n ρ) (sym : ℕ) : Prop where
  analytic : ∀ T, AnalyticOnNhd ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
    C.out T p.1 p.2.1 p.2.2) Set.univ
  causal : ∀ (T T' : ℕ) (hT : T' ≤ T) (w : C.Wt) (K : Matrix n ρ ℝ) (v : Matrix (Fin T) d ℝ),
    (C.out T w K v).submatrix (Fin.castLE hT) id
      = C.out T' w K (v.submatrix (Fin.castLE hT) id)
  flat : ∃ V : Submodule ℝ C.Wt, sym ≤ Module.finrank ℝ V ∧ ∀ η ∈ V, ∀ (w : C.Wt) (T : ℕ)
    (K : Matrix n ρ ℝ) (v : Matrix (Fin T) d ℝ), C.out T (w + η) K v = C.out T w K v
  changeOfBasis : ∀ w : C.Wt, ∃ τ : (Matrix d d ℝ × Matrix ρ ρ ℝ) →ₗ[ℝ] C.Wt,
    ∀ (Z : Matrix d d ℝ) (Y : Matrix ρ ρ ℝ) (T : ℕ) (K : Matrix n ρ ℝ) (v : Matrix (Fin T) d ℝ),
      fderiv ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ => C.out T p.1 p.2.1 p.2.2)
        (w, K, v) (τ (Z, Y), K * Y, v * Z) = 0

/-- **The symmetries of a layer with its skip,** Appendix B.1. The projection and the skip can
follow the changes of basis that `k` lets through, and so can the matrix `K = read P` through which
the cells are read back. -/
theorem cellBlock_hasSymmetries [DecidableEq d] {C : Cells d n ρ} {sym : ℕ} (hC : C.Symmetric sym)
    {read : Matrix n d ℝ → Matrix n ρ ℝ} (hread : AnalyticOnNhd ℝ read Set.univ)
    (hY : ∃ Y : Matrix d d ℝ →ₗ[ℝ] Matrix ρ ρ ℝ, ∀ (P : Matrix n d ℝ) (Z' : Matrix d d ℝ),
      fderiv ℝ read P (P * Z') = read P * Y Z')
    {write : Slot (Matrix n d ℝ)} {skip : Slot (Matrix d d ℝ)} {k : Link}
    (hwrite : ∀ p, ∃ π : Matrix d d ℝ →ₗ[ℝ] write.Q, ∀ Z' : Matrix d d ℝ, (k.plain → Z' = 0) →
      write.lin (π Z') = write.val p * Z')
    (hskip : ∀ a, ∃ α : (Matrix d d ℝ × Matrix d d ℝ) →ₗ[ℝ] skip.Q, ∀ Z Z' : Matrix d d ℝ,
      k.Rel Z Z' → skip.lin (α (Z, Z')) = skip.val a * Z' - Z * skip.val a)
    {χ : Normalization} (hχ : χ.Pos) :
    (cellBlock C read write skip χ).HasSymmetries (χ.lie d) k sym := by
  -- the layer as a function of its weights and the hidden state
  have hd := fun T => (hC.analytic T)
  have hread' : Differentiable ℝ read := fun x => (hread x (Set.mem_univ _)).differentiableAt
  refine ⟨fun T => analyticOnNhd_cellBlock (hd T) hread hχ, ?_, ?_, ?_⟩
  · -- every row of the output depends only on the rows before it
    intro T T' hT q h
    have h1 : (χ.map h).submatrix (Fin.castLE hT) id = χ.map (h.submatrix (Fin.castLE hT) id) := by
      cases χ <;> rfl
    have h2 := hC.causal T T' hT q.1 (read (write.val q.2.1)) (χ.map h)
    rw [h1] at h2
    show h.submatrix (Fin.castLE hT) id * skip.val q.2.2
      + (C.out T q.1 (read (write.val q.2.1)) (χ.map h)).submatrix (Fin.castLE hT) id
        * write.val q.2.1 = _
    rw [h2]
    rfl
  · -- the flat directions of the cells
    obtain ⟨V, hV, hflat⟩ := hC.flat
    refine Generically.of_forall fun q => ⟨V.map (LinearMap.inl ℝ C.Wt (write.Q × skip.Q)), ?_, ?_⟩
    · exact hV.trans_eq (Submodule.equivMapOfInjective
        (LinearMap.inl ℝ C.Wt (write.Q × skip.Q)) LinearMap.inl_injective V).finrank_eq
    · rintro _ ⟨η, hη, rfl⟩ T h
      have h1 : DifferentiableAt ℝ
          (fun q' => (cellBlock C read write skip χ).out T q' h) q :=
        ((analyticOnNhd_cellBlock (hd T) hread hχ (q, h) (Set.mem_univ _)).comp_of_eq
          (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
      have h2 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1.hasFDerivAt
        (hasDerivAt_line (E := C.Wt × write.Q × skip.Q) q (η, 0))
        (by rw [zero_smul]; exact (add_zero (M := C.Wt × write.Q × skip.Q) q).symm)
      refine h2.unique ((hasDerivAt_const (0 : ℝ)
        ((cellBlock C read write skip χ).out T q h)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => ?_))
      show h * skip.val (q.2.2 + s • 0) + C.out T (q.1 + s • η) (read (write.val (q.2.1 + s • 0)))
        (χ.map h) * write.val (q.2.1 + s • 0) = _
      rw [smul_zero, smul_zero, add_zero, add_zero, hflat _ (V.smul_mem s hη)]
      rfl
  · -- the changes of basis
    rintro ⟨w, p, a⟩
    obtain ⟨Y, hY⟩ := hY
    obtain ⟨τ, hτ⟩ := hC.changeOfBasis w
    obtain ⟨π, hπ⟩ := hwrite p
    obtain ⟨α, hα⟩ := hskip a
    refine ⟨(τ ∘ₗ (LinearMap.fst ℝ _ _).prod (Y ∘ₗ LinearMap.snd ℝ _ _)).prod
      ((π ∘ₗ LinearMap.snd ℝ _ _).prod α), fun Z hZ Z' _ hrel T h => ?_⟩
    have h1 := fderiv_cellBlock (write := write) (skip := skip) (hd T) hread' hχ w (τ (Z, Y Z')) p
      (π Z') a (α (Z, Z')) h (h * Z)
    rw [hπ Z' hrel.1, hα Z Z' hrel, hY, Normalization.fderiv_map_mul_of_mem_lie hχ h hZ, hτ,
      Matrix.zero_mul, zero_add] at h1
    refine h1.trans ?_
    show _ = (h * skip.val a + C.out T w (read (write.val p)) (χ.map h) * write.val p) * Z'
    rw [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc h Z, Matrix.mul_assoc h _ Z',
      Matrix.mul_assoc _ _ Z']
    abel

end LSTM
