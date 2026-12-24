import SkipsLean.EqualRows.Good
import SkipsLean.Dimension.GenericRank
import SkipsLean.Generic.ConnectedCompl
import SkipsLean.Generic.AnalyticZeroSetOn
import SkipsLean.Depth.HiddenZero
import SkipsLean.Dimension.SubmersionNull
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Order

/-!
# Good weights give the functional dimension at almost every parameter

Paper (dimension paper), Lemma D.2 (ii). Without normalization the outputs are analytic in the
weights, and one good parameter gives the lower bound almost everywhere. Under pre-RMSNorm with `ε
= 0` they are analytic where no hidden state has a zero row; for the inputs with equal tokens this
set of weights is open and connected and has full measure, and the Taylor coefficients of the
Jacobian in the inputs near them are analytic functions of the weights.
-/

namespace Skips

open Matrix MeasureTheory Filter
open scoped Matrix.Norms.Elementwise Topology

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]

/-! ### Helpers: the flat directions near one input -/

section germ
variable {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The directions `η` of the parameters along which the derivative of `f(·, y)` at `θ` vanishes for
all inputs `y` near `y₀`. -/
private def germKer_rk (f : X × Y → F) (θ : X) (y₀ : Y) : Submodule ℝ X where
  carrier := {η | ∀ᶠ y in 𝓝 y₀, fderiv ℝ f (θ, y) (η, 0) = 0}
  zero_mem' := Eventually.of_forall fun y => by
    rw [show ((0 : X), (0 : Y)) = 0 from rfl, map_zero]
  add_mem' := by
    intro a b ha hb
    filter_upwards [ha, hb] with y h1 h2
    have e : ((a + b, 0) : X × Y) = (a, 0) + (b, 0) := by simp
    rw [e, map_add, h1, h2, add_zero]
  smul_mem' := by
    intro c a ha
    filter_upwards [ha] with y h1
    have e : ((c • a, 0) : X × Y) = c • (a, 0) := by simp
    rw [e, map_smul, h1, smul_zero]

/-- `dirD_rk w j G`: the `j`-th derivative of `G` in the inputs along `w`. -/
private noncomputable def dirD_rk {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] (w : Y)
    (G : X × Y → H) : ℕ → X × Y → H
  | 0 => G
  | j + 1 => fun p => fderiv ℝ (dirD_rk w G j) p (0, w)

private theorem analyticAt_dirD_rk {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (w : Y) {G : X × Y → H} {p : X × Y} (hG : AnalyticAt ℝ G p) (j : ℕ) :
    AnalyticAt ℝ (dirD_rk w G j) p := by
  induction j with
  | zero => exact hG
  | succ j ih =>
    have hc := ((ContinuousLinearMap.apply ℝ H ((0 : X), w)).analyticAt _).comp ih.fderiv
    exact hc

/-- The derivative along the line `s ↦ (θ, y + s w)`. -/
private theorem hasDerivAt_line_rk {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {G : X × Y → H} {θ : X} {y w : Y} (s : ℝ) (hG : DifferentiableAt ℝ G (θ, y + s • w)) :
    HasDerivAt (fun s : ℝ => G (θ, y + s • w)) (fderiv ℝ G (θ, y + s • w) (0, w)) s := by
  have h1 : HasDerivAt (fun s : ℝ => (θ, y + s • w)) ((0 : X), w) s := by
    have h2 : HasDerivAt (fun s : ℝ => y + s • w) w s := by
      have h := ((hasDerivAt_id s).smul_const w).const_add y
      rw [one_smul] at h
      exact h
    exact (hasDerivAt_const s θ).prodMk h2
  exact hG.hasFDerivAt.comp_hasDerivAt s h1

/-- If a derivative vanishes along `η` for all inputs near `y₀`, so do its derivatives in the
inputs. -/
private theorem dirD_eventually_zero_rk [CompleteSpace F] {f : X × Y → F} {θ η : X} {y₀ : Y}
    (hf : AnalyticAt ℝ f (θ, y₀)) (hη : η ∈ germKer_rk f θ y₀) (w : Y) (j : ℕ) :
    ∀ᶠ y in 𝓝 y₀, dirD_rk w (fderiv ℝ f) j (θ, y) (η, 0) = 0 := by
  have hcont : Tendsto (fun y : Y => (θ, y)) (𝓝 y₀) (𝓝 (θ, y₀)) :=
    (Continuous.prodMk_right θ).tendsto y₀
  induction j with
  | zero => exact hη
  | succ j ih =>
    have ha : ∀ᶠ y in 𝓝 y₀, AnalyticAt ℝ (dirD_rk w (fderiv ℝ f) j) (θ, y) :=
      hcont.eventually ((analyticAt_dirD_rk w hf.fderiv j).eventually_analyticAt)
    filter_upwards [ih.eventually_nhds, ha] with y h1 h2
    -- `s ↦ K(θ, y + s w)(η, 0)` is `0` near `s = 0`
    have hd : DifferentiableAt ℝ (dirD_rk w (fderiv ℝ f) j) (θ, y + (0 : ℝ) • w) := by
      rw [zero_smul, add_zero]; exact h2.differentiableAt
    have h3 := (hasDerivAt_line_rk (0 : ℝ) hd)
    have h4 := (ContinuousLinearMap.apply ℝ F ((η, 0) : X × Y)).hasFDerivAt.comp_hasDerivAt
      (0 : ℝ) h3
    have h5 : HasDerivAt (fun s : ℝ => dirD_rk w (fderiv ℝ f) j (θ, y + s • w) (η, 0)) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : F)).congr_of_eventuallyEq ?_
      have ht : Tendsto (fun s : ℝ => y + s • w) (𝓝 0) (𝓝 y) := by
        have hc : Continuous fun s : ℝ => y + s • w := by fun_prop
        have := hc.tendsto 0
        rwa [zero_smul, add_zero] at this
      exact ht.eventually h1
    have h6 := h4.unique h5
    rw [zero_smul, add_zero] at h6
    exact h6

/-- If all derivatives in the inputs at `y₀` vanish along `η`, then the derivative vanishes along
`η` for all inputs near `y₀` (Taylor's formula on the segments from `y₀`). -/
private theorem mem_germKer_of_dirD_rk [CompleteSpace F] {f : X × Y → F} {θ η : X} {y₀ : Y}
    (hf : AnalyticAt ℝ f (θ, y₀))
    (h : ∀ (w : Y) (j : ℕ), dirD_rk w (fderiv ℝ f) j (θ, y₀) (η, 0) = 0) :
    η ∈ germKer_rk f θ y₀ := by
  have hcont : Tendsto (fun y : Y => (θ, y)) (𝓝 y₀) (𝓝 (θ, y₀)) :=
    (Continuous.prodMk_right θ).tendsto y₀
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hcont.eventually hf.eventually_analyticAt)
  refine Metric.eventually_nhds_iff_ball.2 ⟨ρ, hρ, fun y hy => ?_⟩
  obtain ⟨w, hw⟩ : ∃ w, w = y - y₀ := ⟨_, rfl⟩
  have hc : Continuous fun s : ℝ => y₀ + s • w := by fun_prop
  let I : Set ℝ := (fun s : ℝ => y₀ + s • w) ⁻¹' Metric.ball y₀ ρ
  have hIo : IsOpen I := Metric.isOpen_ball.preimage hc
  have hIc : IsPreconnected I := by
    have hconv : Convex ℝ I := by
      have h1 := (convex_ball y₀ ρ).affine_preimage
        (AffineMap.lineMap (k := ℝ) y₀ (y₀ + w))
      have h2 : I = (AffineMap.lineMap (k := ℝ) y₀ (y₀ + w)) ⁻¹' Metric.ball y₀ ρ := by
        ext s
        simp only [I, Set.mem_preimage, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add,
          add_sub_cancel_left, add_comm]
      rw [h2]; exact h1
    exact hconv.isPreconnected
  have h0 : (0 : ℝ) ∈ I := by simp [I, hρ]
  have h1 : (1 : ℝ) ∈ I := by simpa [I, hw] using hy
  let u : ℝ → F := fun s => fderiv ℝ f (θ, y₀ + s • w) (η, 0)
  have hiter : ∀ j, ∀ s ∈ I,
      iteratedDeriv j u s = dirD_rk w (fderiv ℝ f) j (θ, y₀ + s • w) (η, 0) := by
    intro j
    induction j with
    | zero => intro s _; rw [iteratedDeriv_zero]; rfl
    | succ j ih =>
      intro s hs
      rw [iteratedDeriv_succ]
      have he : iteratedDeriv j u =ᶠ[𝓝 s]
          fun s => dirD_rk w (fderiv ℝ f) j (θ, y₀ + s • w) (η, 0) :=
        eventually_of_mem (hIo.mem_nhds hs) fun s' hs' => ih s' hs'
      rw [he.deriv_eq]
      have h3 := hasDerivAt_line_rk s
        (analyticAt_dirD_rk w (hball _ hs).fderiv j).differentiableAt
      have h4 := (ContinuousLinearMap.apply ℝ F ((η, 0) : X × Y)).hasFDerivAt.comp_hasDerivAt
        s h3
      exact h4.deriv
  have hua : AnalyticOnNhd ℝ u I := by
    intro s hs
    have hl : AnalyticAt ℝ (fun s : ℝ => (θ, y₀ + s • w)) s :=
      analyticAt_const.prod (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
    have h2 := ((ContinuousLinearMap.apply ℝ F ((η, 0) : X × Y)).analyticAt _).comp
      (AnalyticAt.comp (f := fun s : ℝ => (θ, y₀ + s • w)) (x := s) (hball _ hs).fderiv hl)
    exact h2
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), u s = 0 := by
    rw [← analyticOrderAt_eq_top, ENat.eq_top_iff_forall_ge]
    intro n
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hua 0 h0)]
    intro i _
    rw [hiter i 0 h0, zero_smul, add_zero]
    exact h w i
  have h7 := hua.eqOn_zero_of_preconnected_of_eventuallyEq_zero hIc h0 hev h1
  have h8 : y₀ + (1 : ℝ) • w = y := by rw [one_smul, hw]; abel
  have h9 : fderiv ℝ f (θ, y₀ + (1 : ℝ) • w) (η, 0) = 0 := h7
  rwa [h8] at h9

end germ

/-- A family of linear maps `J x : E → F`, analytic in `x` on a connected open set `D` with null
complement and injective at one point of `D`, is injective at almost every `x` (the determinant of
`K ∘ J x`, with `K` a left inverse at the point, is analytic and not zero). -/
private theorem ae_injective_of_analytic_rk {X E F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsAddHaarMeasure] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : Set X} (hDo : IsOpen D) (hDc : IsPreconnected D) (hD0 : μ Dᶜ = 0) {J : X → E →ₗ[ℝ] F}
    (hJ : ∀ w, AnalyticOnNhd ℝ (fun x => J x w) D) {x₀ : X} (hx₀ : x₀ ∈ D)
    (h₀ : Function.Injective (J x₀)) : ∀ᵐ x ∂μ, Function.Injective (J x) := by
  obtain ⟨K, hK⟩ := (J x₀).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h₀)
  let b := Module.finBasis ℝ E
  have hentry : ∀ i j, AnalyticOnNhd ℝ (fun x => LinearMap.toMatrix b b (K ∘ₗ J x) i j) D := by
    intro i j
    have e : (fun x => LinearMap.toMatrix b b (K ∘ₗ J x) i j)
        = fun x => LinearMap.toContinuousLinearMap (b.coord i ∘ₗ K) (J x (b j)) := by
      funext x
      rw [LinearMap.toMatrix_apply]
      rfl
    rw [e]
    intro x hx
    have hc := ((LinearMap.toContinuousLinearMap (b.coord i ∘ₗ K)).analyticAt _).comp
      (hJ (b j) x hx)
    exact hc
  let φ : X → ℝ := fun x => (LinearMap.toMatrix b b (K ∘ₗ J x)).det
  have hφ : AnalyticOnNhd ℝ φ D := by
    show AnalyticOnNhd ℝ (fun x => (LinearMap.toMatrix b b (K ∘ₗ J x)).det) D
    simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => hentry (σ i) i)
  have hφ₀ : φ x₀ = 1 := by
    show (LinearMap.toMatrix b b (K ∘ₗ J x₀)).det = 1
    rw [hK, LinearMap.toMatrix_id, Matrix.det_one]
  have hnull := measure_zeroSet_of_analyticOnNhd_of_isPreconnected μ hDo hDc hφ
    ⟨x₀, hx₀, by rw [hφ₀]; exact one_ne_zero⟩
  have hae0 : ∀ᵐ x ∂μ, ¬ (x ∈ D ∧ φ x = 0) := by
    rw [ae_iff]
    simpa only [not_not] using hnull
  have haeD : ∀ᵐ x ∂μ, x ∈ D := mem_ae_iff.2 hD0
  filter_upwards [hae0, haeD] with x hx hxD
  have hdet : LinearMap.det (K ∘ₗ J x) ≠ 0 := by
    rw [← LinearMap.det_toMatrix b]
    exact fun h => hx ⟨hxD, h⟩
  have hbij := (Module.End.isUnit_iff _).1
    ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))
  have hinj := hbij.1
  rw [LinearMap.coe_comp] at hinj
  exact hinj.of_comp

/-- Finitely many members of a family of linear maps have, on a finite-dimensional space, the common
kernel of the whole family. -/
private theorem exists_finset_ker_rk {E F ι : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] (l : ι → E →ₗ[ℝ] F) :
    ∃ s : Finset ι, ∀ x, (∀ i ∈ s, l i x = 0) → ∀ i, l i x = 0 := by
  classical
  let k : Finset ι → Submodule ℝ E := fun s => ⨅ i ∈ s, LinearMap.ker (l i)
  have hk : ∀ s x, x ∈ k s ↔ ∀ i ∈ s, l i x = 0 := by
    intro s x
    simp only [k, Submodule.mem_iInf, LinearMap.mem_ker]
  -- a finite set whose common kernel has least dimension
  obtain ⟨s, hs⟩ := Nat.sInf_mem (s := {n : ℕ | ∃ s, n = Module.finrank ℝ (k s)})
    ⟨_, ∅, rfl⟩
  refine ⟨s, fun x hx i => ?_⟩
  have hle : k (insert i s) ≤ k s := fun y hy =>
    (hk _ _).2 fun j hj => (hk _ _).1 hy j (Finset.mem_insert_of_mem hj)
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [← hs]
    exact Nat.sInf_le ⟨_, rfl⟩)
  have hx' : x ∈ k (insert i s) := by rw [heq]; exact (hk _ _).2 hx
  exact (hk _ _).1 hx' i (Finset.mem_insert_self _ _)

/-- **The rank near one input, at almost every parameter:** let `f(θ, y)` be analytic at `(θ, y₀)`
for all `θ` in a connected open set `D` with null complement. If at one `θ₀ ∈ D` the directions
that are flat at all inputs near `y₀` have dimension at most `r`, then so they have at almost every
`θ`. -/
private theorem ae_finrank_germKer_le_rk {X Y F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsAddHaarMeasure] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : Set X} (hDo : IsOpen D) (hDc : IsPreconnected D) (hD0 : μ Dᶜ = 0) (f : X × Y → F)
    (y₀ : Y) (hf : ∀ θ ∈ D, AnalyticAt ℝ f (θ, y₀)) {θ₀ : X} (hθ₀ : θ₀ ∈ D) :
    ∀ᵐ θ ∂μ, Module.finrank ℝ (germKer_rk f θ y₀) ≤ Module.finrank ℝ (germKer_rk f θ₀ y₀) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  -- the coefficients `η ↦ 𝐃_w^j (𝐃f(θ, ·)(η, 0)) (y₀)`
  let l : X → Y × ℕ → X →ₗ[ℝ] F := fun θ i =>
    (dirD_rk i.1 (fderiv ℝ f) i.2 (θ, y₀)).toLinearMap ∘ₗ LinearMap.inl ℝ X Y
  have hl : ∀ θ i η, l θ i η = dirD_rk i.1 (fderiv ℝ f) i.2 (θ, y₀) (η, 0) := fun _ _ _ => rfl
  -- a complement `C` of the kernel at `θ₀`, and finitely many coefficients that are injective on it
  obtain ⟨C, hC⟩ := (germKer_rk f θ₀ y₀).exists_isCompl
  obtain ⟨s, hs⟩ := exists_finset_ker_rk (l θ₀)
  let J : X → C →ₗ[ℝ] (s → F) := fun θ => LinearMap.pi fun i => l θ i ∘ₗ C.subtype
  have hJ₀ : Function.Injective (J θ₀) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have h1 : ∀ i ∈ s, l θ₀ i x = 0 := fun i hi => congrFun (LinearMap.mem_ker.1 hx) ⟨i, hi⟩
    have h2 := hs _ h1
    have h3 : (x : X) ∈ germKer_rk f θ₀ y₀ :=
      mem_germKer_of_dirD_rk (hf θ₀ hθ₀) fun w j => h2 (w, j)
    exact Subtype.ext (Submodule.disjoint_def.1 hC.disjoint _ h3 x.2)
  have hJa : ∀ c, AnalyticOnNhd ℝ (fun θ => J θ c) D := by
    intro c θ hθ
    refine AnalyticAt.pi fun i => ?_
    have h1 : AnalyticAt ℝ (fun θ : X => (θ, y₀)) θ := analyticAt_id.prod analyticAt_const
    have h2 := ((ContinuousLinearMap.apply ℝ F (((c : X), 0) : X × Y)).analyticAt _).comp
      (AnalyticAt.comp (f := fun θ : X => (θ, y₀)) (x := θ)
        (analyticAt_dirD_rk i.1.1 (hf θ hθ).fderiv i.1.2) h1)
    exact h2
  have haeD : ∀ᵐ x ∂μ, x ∈ D := mem_ae_iff.2 hD0
  filter_upwards [ae_injective_of_analytic_rk μ hDo hDc hD0 hJa hθ₀ hJ₀, haeD] with θ hθ hθD
  -- at such a `θ` the kernel meets `C` only in `0`
  have hdis : Disjoint (germKer_rk f θ y₀) C := by
    rw [Submodule.disjoint_def]
    intro x hx hxC
    have h1 : J θ ⟨x, hxC⟩ = 0 := by
      funext i
      exact (dirD_eventually_zero_rk (hf θ hθD) hx i.1.1 i.1.2).self_of_nhds
    have h2 := hθ (h1.trans (map_zero _).symm)
    exact congrArg Subtype.val h2
  have h1 := Submodule.finrank_add_finrank_le_of_disjoint hdis
  have h2 := Submodule.finrank_add_eq_of_isCompl hC
  omega


/-- The product of two matrix-valued maps analytic at a point is analytic there. -/
private theorem analyticAt_matMul_rk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y * g y) x := by
  let B : Matrix m n ℝ →ₗ[ℝ] Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
      Matrix.mul_add (fun c a b => Matrix.mul_smul a c b)
  let B' : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap :
        (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ B)
  have hB : (fun y => f y * g y) = fun y => B' (f y) (g y) := rfl
  rw [hB]
  exact (B'.analyticAt_bilinear (f x, g x)).comp₂ hf hg

omit [Fintype T] [DecidableEq d] in
/-- A linear map of the parameters is analytic. -/
private theorem analyticAt_lin_rk {A : Arch T d L} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (l : Params A dIn dOut →ₗ[ℝ] F) (θ : Params A dIn dOut) :
    AnalyticAt ℝ l θ := by
  rw [← LinearMap.coe_toContinuousLinearMap' l]
  exact (LinearMap.toContinuousLinearMap l).analyticAt θ

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- `NonzeroFrom` asks this of `h` itself. -/
private theorem nonzeroFrom_ne_rk (A : Arch T d L) (θ : Params A dIn dOut) (k : Fin (L + 1))
    (h : Matrix T d ℝ) (hn : NonzeroFrom A θ k h) : ∀ t, h t ≠ 0 := by
  induction k using Fin.reverseInduction with
  | last => exact (nonzeroFrom_last A θ h).1 hn
  | cast ℓ _ => exact ((nonzeroFrom_castSucc A θ ℓ h).1 hn).1

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- `NonzeroFrom` at the hidden state `h_k` of an input: no row of `h_k, …, h_L` vanishes. -/
private theorem nonzeroFrom_hidden_rk (A : Arch T d L) (θ : Params A dIn dOut)
    (x : Matrix T dIn ℝ) (k : Fin (L + 1)) :
    NonzeroFrom A θ k (hidden A 0 θ x k) ↔ ∀ j, k ≤ j → ∀ t, hidden A 0 θ x j t ≠ 0 := by
  induction k using Fin.reverseInduction with
  | last =>
    rw [nonzeroFrom_last]
    exact ⟨fun h j hj => by rw [Fin.last_le_iff.1 hj]; exact h, fun h => h _ le_rfl⟩
  | cast ℓ ih =>
    have e : A.f ℓ (A.χ (hidden A 0 θ x ℓ.castSucc) * θ.read ℓ) * θ.write ℓ
        = hidden A 0 θ x ℓ.succ := by
      rw [hidden_succ, Pi.zero_apply, Matrix.mul_zero, zero_add]
    rw [nonzeroFrom_castSucc, e, ih]
    constructor
    · rintro ⟨h1, h2⟩ j hj
      rcases hj.eq_or_lt with rfl | hj
      · exact h1
      · exact h2 j (Fin.castSucc_lt_iff_succ_le.1 hj)
    · exact fun h => ⟨h _ le_rfl, fun j hj => h j ((Fin.castSucc_lt_succ (i := ℓ)).le.trans hj)⟩

/-- Where no hidden state after `h` has a zero row, `(θ, h) ↦ 𝓑_{>k}(h)` is analytic, and no hidden
state has a zero row nearby. (`χ` is analytic at the matrices without a zero row.) -/
private theorem suffix_analyticAt_rk (A : Arch T d L)
    (hχ : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → AnalyticAt ℝ A.χ h)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (k : Fin (L + 1))
    (h : Matrix T d ℝ) (hn : NonzeroFrom A θ k h) :
    AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 k p.2) (θ, h) ∧
      ∀ᶠ p in 𝓝 ((θ, h) : Params A dIn dOut × Matrix T d ℝ), NonzeroFrom A p.1 k p.2 := by
  have hrow : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) →
      ∀ᶠ p in 𝓝 ((θ, h) : Params A dIn dOut × Matrix T d ℝ), ∀ t, p.2 t ≠ 0 := by
    intro h hh
    refine eventually_all.2 fun t => ?_
    have h1 : Continuous fun p : Params A dIn dOut × (T → d → ℝ) => p.2 t :=
      (continuous_apply t).comp continuous_snd
    exact h1.continuousAt.eventually_ne (hh t)
  induction k using Fin.reverseInduction generalizing h with
  | last =>
    have hh := (nonzeroFrom_last A θ h).1 hn
    constructor
    · simp only [suffix_last]
      have hN : AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => A.χ p.2) (θ, h) := by
        have hc := (hχ h hh).comp (analyticAt_snd (𝕜 := ℝ) (p := (θ, h)))
        exact hc
      have hD := (analyticAt_lin_rk (Params.linD (A := A) (dIn := dIn) (dOut := dOut)) θ).comp
        (analyticAt_fst (𝕜 := ℝ) (p := (θ, h)))
      exact analyticAt_matMul_rk hN hD
    · simp only [nonzeroFrom_last]
      exact hrow h hh
  | cast ℓ ih =>
    obtain ⟨hh, hn'⟩ := (nonzeroFrom_castSucc A θ ℓ h).1 hn
    have hN : AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => A.χ p.2) (θ, h) := by
      have hc := (hχ h hh).comp (analyticAt_snd (𝕜 := ℝ) (p := (θ, h)))
      exact hc
    have hr : AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => p.1.read ℓ) (θ, h) := by
      have hc := (analyticAt_lin_rk (Params.linRead (A := A) (dIn := dIn) (dOut := dOut) ℓ) θ).comp
        (analyticAt_fst (𝕜 := ℝ) (p := (θ, h)))
      exact hc
    have hw : AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => p.1.write ℓ) (θ, h) := by
      have hc := (analyticAt_lin_rk (Params.linWrite (A := A) (dIn := dIn) (dOut := dOut) ℓ) θ).comp
        (analyticAt_fst (𝕜 := ℝ) (p := (θ, h)))
      exact hc
    have hg : AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T d ℝ =>
        (p.1, A.f ℓ (A.χ p.2 * p.1.read ℓ) * p.1.write ℓ)) (θ, h) :=
      analyticAt_fst.prod (analyticAt_matMul_rk
        ((hf ℓ _ (Set.mem_univ _)).comp (analyticAt_matMul_rk hN hr)) hw)
    obtain ⟨h1, h2⟩ := ih _ hn'
    constructor
    · simp only [suffix_castSucc, Pi.zero_apply, Matrix.mul_zero, zero_add]
      have hc := h1.comp_of_eq hg rfl
      exact hc
    · simp only [nonzeroFrom_castSucc]
      exact (hrow h hh).and (hg.continuousAt.eventually h2)

/-- `x ↦ x M`, as a linear map. -/
private def mulLin_rk {m n p : Type*} [Fintype n] (M : Matrix n p ℝ) :
    Matrix m n ℝ →ₗ[ℝ] Matrix m p ℝ where
  toFun y := y * M
  map_add' a b := Matrix.add_mul a b M
  map_smul' c a := Matrix.smul_mul c a M

/-- The output `(θ, x) ↦ F_θ(x)` is analytic at `(θ, x)` if no hidden state of `x` has a zero row,
and its derivative along `(η, 0)` is `𝐃𝓑_{>0}(x E)(x η_E) + 𝐃_θ 𝓑_{>0}(x E) η`. -/
private theorem eval_analyticAt_rk (A : Arch T d L)
    (hχ : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → AnalyticAt ℝ A.χ h)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (hn : NonzeroFrom A θ 0 (x * θ.E)) :
    AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ => eval A 0 p.1 p.2) (θ, x) ∧
    (∀ᶠ p in 𝓝 ((θ, x) : Params A dIn dOut × Matrix T dIn ℝ),
      NonzeroFrom A p.1 0 (p.2 * p.1.E)) ∧
    (∀ η : Params A dIn dOut,
      fderiv ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ => eval A 0 p.1 p.2) (θ, x) (η, 0)
        = fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ 0 h') (x * θ.E) (x * η.E)
          + fderiv ℝ (fun θ' : Params A dIn dOut => suffix A 0 θ' 0 (x * θ.E)) θ η) ∧
    (∀ η : Params A dIn dOut,
      fderiv ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ => eval A 0 p.1 p.2) (θ, x) (η, 0)
        = fderiv ℝ (fun θ' : Params A dIn dOut => eval A 0 θ' x) θ η) := by
  obtain ⟨hΦa, hΦn⟩ := suffix_analyticAt_rk A hχ hf θ 0 (x * θ.E) hn
  -- `(θ', x') ↦ (θ', x' θ'_E)` is analytic
  have hE : AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ => p.1.E) (θ, x) :=
    (analyticAt_lin_rk (Params.linE (A := A) (dIn := dIn) (dOut := dOut)) θ).comp
      (analyticAt_fst (𝕜 := ℝ) (p := (θ, x)))
  have hg : AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ => (p.1, p.2 * p.1.E))
      (θ, x) := analyticAt_fst.prod (analyticAt_matMul_rk analyticAt_snd hE)
  have hfa : AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ => eval A 0 p.1 p.2)
      (θ, x) := by
    simp only [eval_eq_suffix_zero]
    have hc := hΦa.comp_of_eq hg rfl
    exact hc
  have h4 : ∀ η : Params A dIn dOut,
      fderiv ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ => eval A 0 p.1 p.2) (θ, x) (η, 0)
        = fderiv ℝ (fun θ' : Params A dIn dOut => eval A 0 θ' x) θ η := by
    intro η
    have hl : HasFDerivAt (fun θ' : Params A dIn dOut => (θ', x))
        (ContinuousLinearMap.inl ℝ (Params A dIn dOut) (Matrix T dIn ℝ)) θ :=
      hasFDerivAt_prodMk_left θ x
    have hc := hfa.differentiableAt.hasFDerivAt.comp θ hl
    exact (DFunLike.congr_fun hc.fderiv η).symm
  refine ⟨hfa, hg.continuousAt.eventually hΦn, fun η => (h4 η).trans ?_, h4⟩
  let Φ : Params A dIn dOut × Matrix T d ℝ → Matrix T dOut ℝ := fun p => suffix A 0 p.1 0 p.2
  have hΦ : HasFDerivAt Φ (fderiv ℝ Φ (θ, x * θ.E)) (θ, x * θ.E) :=
    hΦa.differentiableAt.hasFDerivAt
  -- `θ' ↦ x θ'_E`, a continuous linear map
  let lE : Params A dIn dOut →L[ℝ] Matrix T d ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun θ' => x * θ'.E
      map_add' := fun a b => Matrix.mul_add x a.E b.E
      map_smul' := fun c a => Matrix.mul_smul x c a.E }
  have h1 : HasFDerivAt (fun θ' : Params A dIn dOut => eval A 0 θ' x)
      ((fderiv ℝ Φ (θ, x * θ.E)).comp ((ContinuousLinearMap.id ℝ _).prod lE)) θ := by
    have hc := hΦ.comp θ ((hasFDerivAt_id θ).prodMk lE.hasFDerivAt)
    have hfun : (fun θ' : Params A dIn dOut => eval A 0 θ' x) = Φ ∘ fun θ' => (id θ', lE θ') :=
      funext fun θ' => eval_eq_suffix_zero A 0 θ' x
    rw [hfun]
    exact hc
  have h2 : HasFDerivAt (fun θ' : Params A dIn dOut => suffix A 0 θ' 0 (x * θ.E))
      ((fderiv ℝ Φ (θ, x * θ.E)).comp (ContinuousLinearMap.inl ℝ _ _)) θ := by
    have hl : HasFDerivAt (fun θ' : Params A dIn dOut => (θ', x * θ.E))
        (ContinuousLinearMap.inl ℝ (Params A dIn dOut) (Matrix T d ℝ)) θ :=
      hasFDerivAt_prodMk_left θ (x * θ.E)
    have hc := hΦ.comp θ hl
    exact hc
  have h3 : HasFDerivAt (fun h' : Matrix T d ℝ => suffix A 0 θ 0 h')
      ((fderiv ℝ Φ (θ, x * θ.E)).comp (ContinuousLinearMap.inr ℝ _ _)) (x * θ.E) := by
    have hl : HasFDerivAt (fun h' : Matrix T d ℝ => (θ, h'))
        (ContinuousLinearMap.inr ℝ (Params A dIn dOut) (Matrix T d ℝ)) (x * θ.E) :=
      hasFDerivAt_prodMk_right θ (x * θ.E)
    have hc := hΦ.comp (x * θ.E) hl
    exact hc
  rw [h1.fderiv, h2.fderiv, h3.fderiv]
  show fderiv ℝ Φ (θ, x * θ.E) (η, x * η.E)
    = fderiv ℝ Φ (θ, x * θ.E) (0, x * η.E) + fderiv ℝ Φ (θ, x * θ.E) (η, 0)
  rw [← map_add (fderiv ℝ Φ (θ, x * θ.E)), Prod.mk_add_mk, zero_add, add_zero]

/-- **A batch near one input:** near an input `x₀` whose hidden states have no zero row there is a
finite batch with a Jacobian of rank at least `P` minus the dimension of the directions that are
flat near `x₀`. -/
private theorem exists_batch_rk (A : Arch T d L)
    (hχ : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → AnalyticAt ℝ A.χ h)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x₀ : Matrix T dIn ℝ)
    (hn : NonzeroFrom A θ 0 (x₀ * θ.E)) (N : Set (Matrix T dIn ℝ)) (hN : N ∈ 𝓝 x₀) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ N) ∧
      Module.finrank ℝ (Params A dIn dOut) ≤ jacobianRank A 0 X θ + Module.finrank ℝ
        (germKer_rk (fun p : Params A dIn dOut × Matrix T dIn ℝ => eval A 0 p.1 p.2) θ x₀) := by
  have hcont : Tendsto (fun y : Matrix T dIn ℝ => (θ, y)) (𝓝 x₀) (𝓝 (θ, x₀)) :=
    (Continuous.prodMk_right θ).tendsto x₀
  have hev := hcont.eventually (eval_analyticAt_rk A hχ hf θ x₀ hn).2.1
  let U : Set (Matrix T dIn ℝ) := {x | x ∈ N ∧ NonzeroFrom A θ 0 (x * θ.E)}
  have hU : U ∈ 𝓝 x₀ := inter_mem hN hev
  have hUd : ∀ x ∈ U, DifferentiableAt ℝ (fun θ' : Params A dIn dOut => eval A 0 θ' x) θ := by
    intro x hx
    have h1 := (eval_analyticAt_rk A hχ hf θ x hx.2).1.differentiableAt
    have h2 : DifferentiableAt ℝ (fun θ' : Params A dIn dOut => (θ', x)) θ :=
      differentiableAt_id.prodMk (differentiableAt_const x)
    have hc := h1.comp θ h2
    exact hc
  obtain ⟨n, X, hXU, hX⟩ := exists_jacobianRank_add_finrank_flatOn (S := 0) θ U hUd
  refine ⟨n, X, fun i => (hXU i).1, ?_⟩
  have hle : flatOn A 0 θ U ≤ germKer_rk
      (fun p : Params A dIn dOut × Matrix T dIn ℝ => eval A 0 p.1 p.2) θ x₀ := by
    intro η hη
    refine eventually_of_mem hU fun x hx => ?_
    refine ((eval_analyticAt_rk A hχ hf θ x hx.2).2.2.2 η).trans ?_
    exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hη x) hx)
  have h := Submodule.finrank_mono hle
  omega


/-- The matrix with row `t` equal to `u` and all other rows `0`. -/
private noncomputable def rowAt_rk {m : Type*} (t : T) (u : m → ℝ) : Matrix T m ℝ :=
  open Classical in Matrix.of fun t' => if t' = t then u else 0

omit [Fintype T] in
private theorem rowAt_same_rk {m : Type*} (t : T) (u : m → ℝ) : rowAt_rk t u t = u := by
  classical
  show (if t = t then u else 0) = u
  rw [ite_eq_left rfl]

omit [Fintype T] in
private theorem rowAt_ne_rk {m : Type*} {t t' : T} (h : t' ≠ t) (u : m → ℝ) :
    rowAt_rk t u t' = 0 := by
  classical
  show (if t' = t then u else 0) = 0
  rw [ite_eq_right h]

omit [Fintype T] in
private theorem rowAt_mul_rk {m n : Type*} [Fintype m] (t : T) (u : m → ℝ) (M : Matrix m n ℝ) :
    rowAt_rk t u * M = rowAt_rk t (u ᵥ* M) := by
  funext t'
  rw [Matrix.mul_apply_eq_vecMul]
  by_cases h : t' = t
  · rw [h, rowAt_same_rk, rowAt_same_rk]
  · rw [rowAt_ne_rk h, rowAt_ne_rk h, Matrix.zero_vecMul]

omit [DecidableEq d] in
/-- `χ` is analytic at the matrices without a zero row, in both cases. -/
private theorem analyticAt_chi0_rk (z : Bool) (h : Matrix T d ℝ) (hh : ∀ t, h t ≠ 0) :
    AnalyticAt ℝ (chi0 z : Matrix T d ℝ → Matrix T d ℝ) h := by
  cases z with
  | false => exact analyticAt_id
  | true => exact analyticAt_rmsNorm_zero h hh

/-- In the case (0), `𝐃𝓑_{>k}(h)` vanishes on the matrix whose only row is row `t` of `h`. -/
private theorem fderiv_radial_rk (A : Arch T d L) (hχ : A.χ = rmsNorm 0) (θ : Params A dIn dOut)
    (k : Fin (L + 1)) (h : Matrix T d ℝ)
    (hd : DifferentiableAt ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k h') h) (t : T) :
    fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k h') h (rowAt_rk t (h t)) = 0 := by
  classical
  have hγ : HasDerivAt (fun τ : ℝ => h + τ • rowAt_rk t (h t)) (rowAt_rk t (h t)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (rowAt_rk t (h t))).const_add h
    rw [one_smul] at h1
    exact h1
  have h1 : HasDerivAt (fun τ : ℝ => suffix A 0 θ k (h + τ • rowAt_rk t (h t)))
      (fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k h') h (rowAt_rk t (h t))) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  have h2 : HasDerivAt (fun τ : ℝ => suffix A 0 θ k (h + τ • rowAt_rk t (h t))) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (suffix A 0 θ k h)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with τ hτ
    have e : h + τ • rowAt_rk t (h t)
        = Matrix.of fun t' => (if t' = t then 1 + τ else 1) • h t' := by
      funext t'
      show h t' + τ • rowAt_rk t (h t) t' = (if t' = t then 1 + τ else 1) • h t'
      by_cases ht : t' = t
      · rw [ht, rowAt_same_rk, ite_eq_left rfl, add_smul, one_smul]
      · rw [rowAt_ne_rk ht, ite_eq_right ht, smul_zero, add_zero, one_smul]
    rw [e]
    refine suffix_zero_smul_rows A θ hχ k h _ fun t' => ?_
    split_ifs <;> linarith
  exact h1.unique h2

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- If `d` has at least two elements, every row `v` has a row `e` that is not a multiple of `v`. -/
private theorem exists_not_smul_rk [Fintype d] (hd : 2 ≤ Fintype.card d) (v : d → ℝ) :
    ∃ e : d → ℝ, ∀ c : ℝ, e ≠ c • v := by
  classical
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card d)
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha⟩ := hcon (Pi.single i 1)
  obtain ⟨b, hb⟩ := hcon (Pi.single j 1)
  have h1 := congrFun ha i
  have h2 := congrFun ha j
  have h3 := congrFun hb j
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
  have ha0 : a = 0 := by linear_combination a * h3 - b * h2
  rw [ha0, zero_mul] at h1
  exact one_ne_zero h1

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- The derivative of an analytic map is continuous. -/
private theorem tendsto_fderiv_apply_rk {E F α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {x : E}
    (hf : AnalyticAt ℝ f x) {l : Filter α} {c : α → E} (hc : Tendsto c l (𝓝 x)) (w : E) :
    Tendsto (fun s => fderiv ℝ f (c s) w) l (𝓝 (fderiv ℝ f x w)) :=
  ((ContinuousLinearMap.apply ℝ F w).continuous.tendsto _).comp
    (hf.fderiv.continuousAt.tendsto.comp hc)

/-- **(b) near equal rows:** at a good `θ`, a matrix with the only row `u` that is in the kernel of
`𝐃𝓑_{>k}(h)` for all `h` near `1 v` is `0`. -/
private theorem eq_zero_of_ker_rk (A : Arch T d L) (z : Bool) (hχ : A.χ = chi0 z)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (θ : Params A dIn dOut) (k : Fin (L + 1)) (v : d → ℝ) (r : ℕ) (hg : GoodAt A z θ k v r)
    (t : T) (u : d → ℝ)
    (hu : ∀ᶠ h in 𝓝 (rowsEq T v),
      fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k h') h (rowAt_rk t u) = 0) : u = 0 := by
  have hχa : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → AnalyticAt ℝ A.χ h := by
    rw [hχ]; exact analyticAt_chi0_rk z
  have hcont : Tendsto (fun y : Matrix T d ℝ => (θ, y)) (𝓝 (rowsEq T v)) (𝓝 (θ, rowsEq T v)) :=
    (Continuous.prodMk_right θ).tendsto _
  have hn := hcont.eventually (suffix_analyticAt_rk A hχa hf θ k _ hg.nonzero).2
  -- a point `h₀` with (b), near which the hypothesis holds
  obtain ⟨h₀, hker, hu₀, hn₀⟩ :=
    (hg.deriv.and_eventually (hu.eventually_nhds.and hn.eventually_nhds)).exists
  obtain ⟨a, ha, haz⟩ := hker _ hu₀.self_of_nhds t
  rw [rowAt_same_rk] at ha
  cases z with
  | false => rw [ha, haz rfl, zero_smul]
  | true =>
    by_contra hu0
    have ha0 : a ≠ 0 := fun h => hu0 (by rw [ha, h, zero_smul])
    obtain ⟨e, he⟩ := exists_not_smul_rk hd (h₀ t)
    have hB : ∀ h, NonzeroFrom A θ k h →
        AnalyticAt ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k h') h := by
      intro h hh
      have h1 : AnalyticAt ℝ (fun h' : Matrix T d ℝ => (θ, h')) h :=
        analyticAt_const.prod analyticAt_id
      have hc := (suffix_analyticAt_rk A hχa hf θ k h hh).1.comp_of_eq h1 rfl
      exact hc
    -- the line `h₀ + s (e in row t)`: for small `s ≠ 0` the kernel contains `e` in row `t`
    have hl : Tendsto (fun s : ℝ => h₀ + s • rowAt_rk t e) (𝓝 0) (𝓝 h₀) := by
      have hc : Continuous fun s : ℝ => h₀ + s • rowAt_rk t e :=
        continuous_const.add (continuous_id.smul continuous_const)
      have := hc.tendsto 0
      rwa [zero_smul, add_zero] at this
    have hs : ∀ᶠ s in 𝓝[≠] (0 : ℝ), fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k h')
        (h₀ + s • rowAt_rk t e) (rowAt_rk t e) = 0 := by
      filter_upwards [nhdsWithin_le_nhds (hl.eventually hu₀),
        nhdsWithin_le_nhds (hl.eventually hn₀), self_mem_nhdsWithin] with s h1 h2 h3
      have h4 := fderiv_radial_rk A hχ θ k _ (hB _ h2).differentiableAt t
      have h5 : rowAt_rk t ((h₀ + s • rowAt_rk t e) t)
          = a⁻¹ • rowAt_rk t u + s • rowAt_rk t e := by
        have h6 : (h₀ + s • rowAt_rk t e) t = h₀ t + s • e := by
          show h₀ t + s • rowAt_rk t e t = _
          rw [rowAt_same_rk]
        rw [h6]
        funext t'
        show _ = a⁻¹ • rowAt_rk t u t' + s • rowAt_rk t e t'
        by_cases ht : t' = t
        · rw [ht, rowAt_same_rk, rowAt_same_rk, rowAt_same_rk, ha, smul_smul,
            inv_mul_cancel₀ ha0, one_smul]
        · rw [rowAt_ne_rk ht, rowAt_ne_rk ht, rowAt_ne_rk ht, smul_zero, smul_zero, add_zero]
      rw [h5, map_add, map_smul, map_smul, h1, smul_zero, zero_add] at h4
      exact (smul_eq_zero.1 h4).resolve_left h3
    -- by continuity the kernel at `h₀` contains `e` in row `t`, against (b)
    have hc : Tendsto (fun s : ℝ => fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k h')
        (h₀ + s • rowAt_rk t e) (rowAt_rk t e)) (𝓝 0)
        (𝓝 (fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ k h') h₀ (rowAt_rk t e))) := by
      exact tendsto_fderiv_apply_rk (hB h₀ hn₀.self_of_nhds) hl _
    have h0 := tendsto_nhds_unique (hc.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hs.mono fun s h => h.symm))
    obtain ⟨b, hb, -⟩ := hker _ h0 t
    rw [rowAt_same_rk] at hb
    exact he b hb


/-- The map `η ↦ (E⁺ η_E, η with η_E = 0)`. -/
private def splitLin_rk {A : Arch T d L} (Mp : Matrix d dIn ℝ) :
    Params A dIn dOut →ₗ[ℝ] Matrix d d ℝ × Params A dIn dOut where
  toFun η := (Mp * η.E, { η with E := 0 })
  map_add' a b := Prod.ext (Matrix.mul_add Mp a.E b.E)
    (Params.ext' (add_zero 0).symm (fun _ => rfl) (fun _ => rfl) rfl)
  map_smul' c a := Prod.ext (Matrix.mul_smul Mp c a.E)
    (Params.ext' (smul_zero c).symm (fun _ => rfl) (fun _ => rfl) rfl)

/-- `𝓑_{>k}` does not depend on the embedding. -/
private theorem suffix_congr_E_rk (A : Arch T d L) (θ θ' : Params A dIn dOut)
    (hr : ∀ ℓ, θ'.read ℓ = θ.read ℓ) (hw : ∀ ℓ, θ'.write ℓ = θ.write ℓ) (hD : θ'.D = θ.D)
    (k : Fin (L + 1)) (h : Matrix T d ℝ) : suffix A 0 θ' k h = suffix A 0 θ k h := by
  induction k using Fin.reverseInduction generalizing h with
  | last => rw [suffix_last, suffix_last, hD]
  | cast ℓ ih => rw [suffix_castSucc, suffix_castSucc, ih, hr, hw]

/-- Changing only the embedding does not change the derivative of `𝓑_{>k}(h)` in the weights. -/
private theorem fderiv_suffix_congr_E_rk (A : Arch T d L) (θ θ' : Params A dIn dOut)
    (hr : ∀ ℓ, θ'.read ℓ = θ.read ℓ) (hw : ∀ ℓ, θ'.write ℓ = θ.write ℓ) (hD : θ'.D = θ.D)
    (k : Fin (L + 1)) (h : Matrix T d ℝ) :
    fderiv ℝ (fun θ₁ : Params A dIn dOut => suffix A 0 θ₁ k h) θ'
      = fderiv ℝ (fun θ₁ : Params A dIn dOut => suffix A 0 θ₁ k h) θ := by
  obtain ⟨e, he⟩ : ∃ e, e = θ' - θ := ⟨_, rfl⟩
  have hθ' : θ' = θ + e := by rw [he]; abel
  have h1 : (fun θ₁ : Params A dIn dOut => suffix A 0 (θ₁ + e) k h)
      = fun θ₁ => suffix A 0 θ₁ k h := by
    funext θ₁
    refine suffix_congr_E_rk A θ₁ (θ₁ + e) (fun ℓ => ?_) (fun ℓ => ?_) ?_ k h
    · rw [he]
      show θ₁.read ℓ + (θ'.read ℓ - θ.read ℓ) = _
      rw [hr, sub_self, add_zero]
    · rw [he]
      show θ₁.write ℓ + (θ'.write ℓ - θ.write ℓ) = _
      rw [hw, sub_self, add_zero]
    · rw [he]
      show θ₁.D + (θ'.D - θ.D) = _
      rw [hD, sub_self, add_zero]
  have h2 := fderiv_comp_add_right (𝕜 := ℝ)
    (f := fun θ₁ : Params A dIn dOut => suffix A 0 θ₁ k h) (x := θ) e
  rw [hθ']
  refine h2.symm.trans ?_
  exact congrArg (fun g : Params A dIn dOut → Matrix T dOut ℝ => fderiv ℝ g θ) h1

/-- The derivative of `𝓑_{>k}(h)` in the weights vanishes on the directions of the embedding. -/
private theorem fderiv_suffix_E_rk (A : Arch T d L) (θ e : Params A dIn dOut)
    (hr : ∀ ℓ, e.read ℓ = 0) (hw : ∀ ℓ, e.write ℓ = 0) (hD : e.D = 0)
    (k : Fin (L + 1)) (h : Matrix T d ℝ)
    (hd : DifferentiableAt ℝ (fun θ₁ : Params A dIn dOut => suffix A 0 θ₁ k h) θ) :
    fderiv ℝ (fun θ₁ : Params A dIn dOut => suffix A 0 θ₁ k h) θ e = 0 := by
  have hγ : HasDerivAt (fun τ : ℝ => θ + τ • e) e 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add θ
    rw [one_smul] at h1
    exact h1
  have h1 : HasDerivAt (fun τ : ℝ => suffix A 0 (θ + τ • e) k h)
      (fderiv ℝ (fun θ₁ : Params A dIn dOut => suffix A 0 θ₁ k h) θ e) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  have h2 : HasDerivAt (fun τ : ℝ => suffix A 0 (θ + τ • e) k h) 0 0 := by
    have e1 : (fun τ : ℝ => suffix A 0 (θ + τ • e) k h) = fun _ => suffix A 0 θ k h := by
      funext τ
      refine suffix_congr_E_rk A θ (θ + τ • e) (fun ℓ => ?_) (fun ℓ => ?_) ?_ k h
      · rw [Params.add_read, Params.smul_read, hr, smul_zero, add_zero]
      · rw [Params.add_write, Params.smul_write, hw, smul_zero, add_zero]
      · rw [Params.add_D, Params.smul_D, hD, smul_zero, add_zero]
    rw [e1]
    exact hasDerivAt_const _ _
  exact h1.unique h2

/-- "Good at `k`" does not depend on the embedding. -/
private theorem goodAt_congr_E_rk (A : Arch T d L) (z : Bool) (θ θ' : Params A dIn dOut)
    (hr : ∀ ℓ, θ'.read ℓ = θ.read ℓ) (hw : ∀ ℓ, θ'.write ℓ = θ.write ℓ) (hD : θ'.D = θ.D)
    (k : Fin (L + 1)) (v : d → ℝ) (r : ℕ) (h : GoodAt A z θ k v r) : GoodAt A z θ' k v r := by
  have hs : ∀ h, suffix A 0 θ' k h = suffix A 0 θ k h := suffix_congr_E_rk A θ θ' hr hw hD k
  have hs' : (fun h' : Matrix T d ℝ => suffix A 0 θ' k h') = fun h' => suffix A 0 θ k h' :=
    funext hs
  have hn : ∀ (k : Fin (L + 1)) (h : Matrix T d ℝ), NonzeroFrom A θ k h → NonzeroFrom A θ' k h := by
    intro k
    induction k using Fin.reverseInduction with
    | last => intro h; rw [nonzeroFrom_last, nonzeroFrom_last]; exact id
    | cast ℓ ih =>
      intro h
      rw [nonzeroFrom_castSucc, nonzeroFrom_castSucc, hr, hw]
      exact fun h1 => ⟨h1.1, ih _ h1.2⟩
  have hF : FlatAt A θ' k (rowsEq T v) = FlatAt A θ k (rowsEq T v) := by
    ext p
    have e : ∀ h, flatLHS A θ' k h p = flatLHS A θ k h p := by
      intro h
      unfold flatLHS
      rw [hs', fderiv_suffix_congr_E_rk A θ θ' hr hw hD k h]
    show (_ ∧ _ ∧ ∀ᶠ h in 𝓝 (rowsEq T v), flatLHS A θ' k h p = 0) ↔
      (_ ∧ _ ∧ ∀ᶠ h in 𝓝 (rowsEq T v), flatLHS A θ k h p = 0)
    simp only [e]
  refine ⟨hn _ _ h.nonzero, ?_, ?_⟩
  · rw [hs']; exact h.deriv
  · rw [hF]; exact h.finrank_le

/-- **The flat directions near an input with equal rows:** let `θ` be good at `0` with the number
`r`, and let `E` have the left inverse `E⁺`. Then the directions that are flat at all inputs near
`1 ξ`, where `ξ E = v`, have dimension at most `r`. -/
private theorem finrank_germKer_le_rk [Nonempty T] (A : Arch T d L) (z : Bool)
    (hχ : A.χ = chi0 z) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (θ : Params A dIn dOut) (v : d → ℝ) (r : ℕ) (hg : GoodAt A z θ 0 v r)
    (Mp : Matrix d dIn ℝ) (hMp : Mp * θ.E = 1) (ξ : dIn → ℝ)
    (hξ : rowsEq T ξ * θ.E = rowsEq T v) :
    Module.finrank ℝ (germKer_rk
      (fun p : Params A dIn dOut × Matrix T dIn ℝ => eval A 0 p.1 p.2) θ (rowsEq T ξ)) ≤ r := by
  have hχa : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → AnalyticAt ℝ A.χ h := by
    rw [hχ]; exact analyticAt_chi0_rk z
  have hcont : Tendsto (fun y : Matrix T dIn ℝ => (θ, y)) (𝓝 (rowsEq T ξ))
      (𝓝 (θ, rowsEq T ξ)) := (Continuous.prodMk_right θ).tendsto _
  have hn₀ : NonzeroFrom A θ 0 (rowsEq T ξ * θ.E) := by rw [hξ]; exact hg.nonzero
  have hn := hcont.eventually (eval_analyticAt_rk A hχa hf θ _ hn₀).2.1
  -- the identity at the inputs `x = x₀ + (h - 1 v) E⁺ + s w`, with `w E = 0` and so `x E = h`
  have key : ∀ η ∈ germKer_rk (fun p : Params A dIn dOut × Matrix T dIn ℝ => eval A 0 p.1 p.2) θ
      (rowsEq T ξ), ∀ w : Matrix T dIn ℝ, w * θ.E = 0 → ∀ᶠ s in 𝓝 (0 : ℝ),
      ∀ᶠ h in 𝓝 (rowsEq T v),
        NonzeroFrom A θ 0 h ∧
        fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ 0 h') h
            ((rowsEq T ξ + (h - rowsEq T v) * Mp + s • w) * η.E)
          + fderiv ℝ (fun θ' : Params A dIn dOut => suffix A 0 θ' 0 h) θ η = 0 := by
    intro η hη w hw
    have hc : Continuous fun q : ℝ × Matrix T d ℝ =>
        rowsEq T ξ + (q.2 - rowsEq T v) * Mp + q.1 • w :=
      (continuous_const.add ((continuous_snd.sub continuous_const).matrix_mul
        continuous_const)).add (continuous_fst.smul continuous_const)
    have ht : Tendsto (fun q : ℝ × Matrix T d ℝ =>
        rowsEq T ξ + (q.2 - rowsEq T v) * Mp + q.1 • w) (𝓝 (0, rowsEq T v)) (𝓝 (rowsEq T ξ)) := by
      have h1 := hc.tendsto (0, rowsEq T v)
      simpa using h1
    have hev := ht.eventually (Filter.Eventually.and hη hn)
    filter_upwards [hev.curry_nhds] with s hs
    filter_upwards [hs] with h hh
    have hxE : (rowsEq T ξ + (h - rowsEq T v) * Mp + s • w) * θ.E = h := by
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, hw, smul_zero, add_zero, hξ,
        Matrix.mul_assoc, hMp, Matrix.mul_one]
      abel
    obtain ⟨h1, h2⟩ := hh
    have h3 := (eval_analyticAt_rk A hχa hf θ _ h2).2.2.1 η
    have h4 := h3.symm.trans h1
    rw [hxE] at h2 h4
    exact ⟨h2, h4⟩
  -- `k E = 0` implies `k η_E = 0`
  have hker : ∀ η ∈ germKer_rk (fun p : Params A dIn dOut × Matrix T dIn ℝ => eval A 0 p.1 p.2) θ
      (rowsEq T ξ), ∀ k : dIn → ℝ, k ᵥ* θ.E = 0 → k ᵥ* η.E = 0 := by
    intro η hη k hk
    obtain ⟨t⟩ := ‹Nonempty T›
    have hw : rowAt_rk t k * θ.E = 0 := by
      rw [rowAt_mul_rk, hk]
      funext t'
      by_cases h : t' = t
      · rw [h, rowAt_same_rk]; rfl
      · rw [rowAt_ne_rk h]; rfl
    have h1 := key η hη _ hw
    have h0 := h1.self_of_nhds
    have h1' := h1.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
    obtain ⟨s, hs, hs0⟩ := (h1'.and self_mem_nhdsWithin).exists
    refine eq_zero_of_ker_rk A z hχ hf hd θ 0 v r hg t _ ?_
    filter_upwards [hs, h0] with h h2 h3
    have h4 := h2.2
    have h5 := h3.2
    rw [zero_smul, add_zero] at h5
    rw [Matrix.add_mul, map_add, add_right_comm, h5, zero_add, Matrix.smul_mul, map_smul,
      rowAt_mul_rk] at h4
    exact (smul_eq_zero.1 h4).resolve_left hs0
  -- so `η_E = E (E⁺ η_E)`
  have hEZ : ∀ η ∈ germKer_rk (fun p : Params A dIn dOut × Matrix T dIn ℝ => eval A 0 p.1 p.2) θ
      (rowsEq T ξ), η.E = θ.E * (Mp * η.E) := by
    intro η hη
    classical
    have hP : (1 - θ.E * Mp) * θ.E = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hMp, Matrix.mul_one, sub_self]
    have hPη : (1 - θ.E * Mp) * η.E = 0 := by
      funext i
      rw [Matrix.mul_apply_eq_vecMul]
      refine hker η hη _ ?_
      rw [← Matrix.mul_apply_eq_vecMul, hP]
      rfl
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, Matrix.mul_assoc] at hPη
    exact hPη
  -- `η ↦ (E⁺ η_E, η without η_E)` maps the flat directions into `Flat_0`, one-to-one
  have hmap : ∀ η ∈ germKer_rk (fun p : Params A dIn dOut × Matrix T dIn ℝ => eval A 0 p.1 p.2) θ
      (rowsEq T ξ), splitLin_rk Mp η ∈ FlatAt A θ 0 (rowsEq T v) := by
    intro η hη
    refine ⟨rfl, fun ℓ hℓ => absurd hℓ (Fin.not_lt_zero _), ?_⟩
    filter_upwards [(key η hη 0 (Matrix.zero_mul _)).self_of_nhds] with h hh
    obtain ⟨h1, h2⟩ := hh
    have e1 : (rowsEq T ξ + (h - rowsEq T v) * Mp + (0 : ℝ) • (0 : Matrix T dIn ℝ)) * η.E
        = h * (Mp * η.E) := by
      rw [smul_zero, add_zero, hEZ η hη, ← Matrix.mul_assoc _ θ.E, Matrix.add_mul, hξ,
        Matrix.mul_assoc _ Mp, hMp, Matrix.mul_one, add_sub_cancel, ← hEZ η hη]
    rw [e1] at h2
    have hdθ : DifferentiableAt ℝ (fun θ₁ : Params A dIn dOut => suffix A 0 θ₁ 0 h) θ := by
      have h3 := (suffix_analyticAt_rk A hχa hf θ 0 h h1).1.differentiableAt
      have h4 : DifferentiableAt ℝ (fun θ' : Params A dIn dOut => (θ', h)) θ :=
        differentiableAt_id.prodMk (differentiableAt_const h)
      have hc := h3.comp θ h4
      exact hc
    -- the part of `η` at the embedding does not count
    obtain ⟨e, he⟩ : ∃ e : Params A dIn dOut, e = ⟨η.E, 0, 0, 0⟩ := ⟨_, rfl⟩
    have h5 := fderiv_suffix_E_rk A θ e (fun ℓ => by rw [he]; rfl) (fun ℓ => by rw [he]; rfl)
      (by rw [he]) 0 h hdθ
    have h6 : η = (splitLin_rk Mp η).2 + e := by
      rw [he]
      exact Params.ext' (zero_add _).symm (fun ℓ => (add_zero (η.read ℓ)).symm)
        (fun ℓ => (add_zero (η.write ℓ)).symm) (add_zero η.D).symm
    rw [h6, map_add, h5, add_zero, ← h6] at h2
    exact h2
  refine le_trans ?_ hg.finrank_le
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (splitLin_rk Mp).restrict (q := FlatAt A θ 0 (rowsEq T v)) hmap) ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨η, hη⟩ h0
  have h1 : splitLin_rk (A := A) (dOut := dOut) Mp η = 0 := congrArg Subtype.val h0
  have h2 : Mp * η.E = 0 := congrArg Prod.fst h1
  have h3 := congrArg Prod.snd h1
  refine Subtype.ext (Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_)
  · show η.E = 0
    rw [hEZ η hη, h2, Matrix.mul_zero]
  · have h4 := congrFun (congrArg Params.read h3) ℓ
    exact h4
  · have h4 := congrFun (congrArg Params.write h3) ℓ
    exact h4
  · have h4 := congrArg Params.D h3
    exact h4

omit [Fintype T] in
/-- An embedding with a left inverse, and a row `ξ` with `ξ E = v`. -/
private theorem exists_embed_rk (hdIn : Fintype.card d ≤ Fintype.card dIn) (v : d → ℝ) :
    ∃ (E : Matrix dIn d ℝ) (Mp : Matrix d dIn ℝ) (ξ : dIn → ℝ), Mp * E = 1 ∧
      ξ ᵥ* E = v ∧ rowsEq T ξ * E = rowsEq T v := by
  classical
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hdIn
  let E : Matrix dIn d ℝ := Matrix.of fun i j => if i = ρ j then 1 else 0
  have hE : Eᵀ * E = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, E, Matrix.of_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply,
      ρ.injective.eq_iff]
  have hv : (v ᵥ* Eᵀ) ᵥ* E = v := by rw [Matrix.vecMul_vecMul, hE, Matrix.vecMul_one]
  refine ⟨E, Eᵀ, v ᵥ* Eᵀ, hE, hv, ?_⟩
  funext t
  rw [Matrix.mul_apply_eq_vecMul]
  exact hv

/-! ### The theorems -/

/-- **The end, without normalization:** if some `θ` is good at `0` with the number `r`, then
`P ≤ fd + r` at almost every parameter. -/
theorem ae_finrank_le_funDim_of_goodAt [Nonempty T] (A : Arch T d L) (hχ : A.χ = id)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (θ : Params A dIn dOut) (v : d → ℝ) (r : ℕ)
    (h : GoodAt A false θ 0 v r) (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ' ∂μ, Module.finrank ℝ (Params A dIn dOut) ≤ funDim A 0 θ' + r := by
  -- `θ₀`: `θ` with an embedding of rank `d`; it is good as well
  obtain ⟨E, Mp, ξ, hMp, -, hξ⟩ := exists_embed_rk (T := T) hdIn v
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : Params A dIn dOut, θ₀ = { θ with E := E } := ⟨_, rfl⟩
  have hE : θ₀.E = E := by rw [hθ₀]
  have hg : GoodAt A false θ₀ 0 v r := goodAt_congr_E_rk A false θ θ₀ (fun ℓ => by rw [hθ₀])
    (fun ℓ => by rw [hθ₀]) (by rw [hθ₀]) 0 v r h
  rw [← hE] at hMp hξ
  -- a batch on which the Jacobian at `θ₀` has at least the rank `P - r`
  have hle := finrank_germKer_le_rk A false hχ hf hd θ₀ v r hg Mp hMp ξ hξ
  have hχa : AnalyticOnNhd ℝ A.χ Set.univ := by rw [hχ]; exact analyticOnNhd_id
  obtain ⟨n, X, -, hX⟩ := exists_batch_rk A (fun h _ => hχa h trivial) hf θ₀ (rowsEq T ξ)
    (by rw [hξ]; exact hg.nonzero) Set.univ univ_mem
  -- the outputs are analytic in the weights: at almost every parameter the rank is as large
  filter_upwards [ae_jacobianRank_le_funDim A 0 hf hχa μ X θ₀] with θ' hθ'
  omega

/-- Block `ℓ` maps matrices with equal rows to matrices with equal rows, and what the write then
multiplies vanishes only where one of finitely many pairs of independent linear forms of the row
vanishes. (So the rows of the read for which it vanishes have codimension at least two.) -/
def KeepsEqualRows (A : Arch T d L) (ℓ : Fin L) : Prop :=
  ∃ φ : (A.r ℓ → ℝ) → (A.w ℓ → ℝ), (∀ a, A.f ℓ (rowsEq T a) = rowsEq T (φ a)) ∧
    ∃ (m : ℕ) (l : Fin m → (A.r ℓ → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)), (∀ i, Function.Surjective (l i)) ∧
      ∀ a, φ a = 0 → ∃ i, l i a = 0

/-! ### Helpers: the weights at which no hidden state of an input with equal rows vanishes -/

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- **One removal:** removing the zeros of an analytic map into a space of dimension at least two
with an onto derivative keeps an open connected set with null complement so. -/
private theorem removal_rk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure] (hν : ν {0} = 0)
    (hF : 2 ≤ Module.finrank ℝ F) {U : Set E} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hU0 : μ Uᶜ = 0) (g : E → F) (hg : ∀ x ∈ U, AnalyticAt ℝ g x)
    (hs : ∀ x ∈ U, Function.Surjective (fderiv ℝ g x)) :
    ∃ V ⊆ U, IsOpen V ∧ IsPreconnected V ∧ μ Vᶜ = 0 ∧ ∀ x ∈ V, g x ≠ 0 := by
  have hc : ContinuousOn g U := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  refine ⟨U \ {x | g x = 0}, Set.sdiff_subset,
    hc.isOpen_inter_preimage hU isOpen_compl_singleton,
    isPreconnected_diff_zeroSet_of_surjective hF hU hUc g fun x hx _ =>
      ⟨_, (hg x hx).hasStrictFDerivAt, hs x hx⟩, ?_, fun x hx => hx.2⟩
  have h1 := measure_inter_preimage_eq_zero_of_surjective_fderiv μ ν g U
    hU (fun x hx => (hg x hx).contDiffAt.contDiffWithinAt) hs {0} hν
  refine measure_mono_null (fun x hx => ?_) (measure_union_null hU0 h1)
  by_cases hxU : x ∈ U
  · refine Or.inr ⟨hxU, ?_⟩
    by_contra h0
    exact hx ⟨hxU, h0⟩
  · exact Or.inl hxU

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- If `g` is affine along the curve `γ`, `g (γ s) = g x + s y`, then `𝐃g(x)` maps the velocity of
`γ` to `y`. -/
private theorem fderiv_eq_of_curve_rk {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {x η : E} {y : F} (γ : ℝ → E)
    (hg : DifferentiableAt ℝ g x) (hγ : HasDerivAt γ η 0) (hγ0 : γ 0 = x)
    (hline : ∀ s : ℝ, g (γ s) = g x + s • y) : fderiv ℝ g x η = y := by
  have h1 : HasDerivAt (fun s : ℝ => g (γ s)) (fderiv ℝ g x η) 0 :=
    hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ hγ0.symm
  have h2 : HasDerivAt (fun s : ℝ => g (γ s)) y 0 := by
    have e : (fun s : ℝ => g (γ s)) = fun s => g x + s • y := funext hline
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add (g x)
    rw [one_smul] at h
    rw [e]
    exact h
  exact h1.unique h2

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- The line `s ↦ x + s η` has the velocity `η`. -/
private theorem hasDerivAt_add_smul_rk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x η : E) : HasDerivAt (fun s : ℝ => x + s • η) η 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add x
  rw [one_smul] at h
  exact h

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- A nonzero row times a matrix reaches every row. -/
private theorem exists_vecMul_eq_rk {m n : Type*} [Fintype m] (v : m → ℝ) (hv : v ≠ 0)
    (y : n → ℝ) : ∃ M : Matrix m n ℝ, v ᵥ* M = y := by
  have hvv : v ⬝ᵥ v ≠ 0 := fun h0 => hv (dotProduct_self_eq_zero.1 h0)
  refine ⟨Matrix.of fun i j => (v ⬝ᵥ v)⁻¹ * v i * y j, ?_⟩
  funext j
  have e : (v ᵥ* Matrix.of fun i j => (v ⬝ᵥ v)⁻¹ * v i * y j) j
      = ((v ⬝ᵥ v)⁻¹ * y j) * ∑ i, v i * v i := by
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, ← dotProduct, mul_comm, ← mul_assoc, mul_inv_cancel₀ hvv, one_mul]

omit [DecidableEq d] in
/-- `h_j` is analytic in the weights where no earlier hidden state has a zero row. -/
private theorem analyticAt_hidden_rk (A : Arch T d L)
    (hχ : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → AnalyticAt ℝ A.χ h)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (j : Fin (L + 1)) (h : ∀ i, i < j → ∀ t, hidden A 0 θ x i t ≠ 0) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A 0 θ' x j) θ := by
  induction j using Fin.induction with
  | zero =>
    simp only [hidden_zero]
    exact analyticAt_matMul_rk analyticAt_const
      (analyticAt_lin_rk (Params.linE (A := A) (dIn := dIn) (dOut := dOut)) θ)
  | succ ℓ ih =>
    have hlt : ℓ.castSucc < ℓ.succ := Fin.castSucc_lt_succ
    have hh := ih fun i hi t => h i (hi.trans hlt) t
    have hN : AnalyticAt ℝ (fun θ' : Params A dIn dOut => A.χ (hidden A 0 θ' x ℓ.castSucc)) θ :=
      AnalyticAt.comp (f := fun θ' : Params A dIn dOut => hidden A 0 θ' x ℓ.castSucc) (x := θ)
        (hχ _ (h ℓ.castSucc hlt)) hh
    simp only [hidden_succ, Pi.zero_apply, Matrix.mul_zero, zero_add]
    exact analyticAt_matMul_rk ((hf ℓ _ (Set.mem_univ _)).comp (analyticAt_matMul_rk hN
      (analyticAt_lin_rk (Params.linRead (A := A) (dIn := dIn) (dOut := dOut) ℓ) θ)))
      (analyticAt_lin_rk (Params.linWrite (A := A) (dIn := dIn) (dOut := dOut) ℓ) θ)

omit [Fintype T] [DecidableEq d] in
/-- RMSNorm with `ε = 0` maps a nonzero row to a nonzero row. -/
private theorem rmsRow_ne_zero_rk (v : d → ℝ) (hv : v ≠ 0) : rmsRow 0 v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have hcard : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  have hvv : 0 < v ⬝ᵥ v := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)) ?_
    exact fun h0 => hv (dotProduct_self_eq_zero.1 h0.symm)
  have hx : 0 < (v ⬝ᵥ v) / (Fintype.card d : ℝ) + 0 := by
    rw [add_zero]; exact div_pos hvv hcard
  exact smul_ne_zero (inv_ne_zero (Real.sqrt_pos.2 hx).ne') hv

omit [Fintype T] in
/-- `(1 a) M = 1 (a M)`. -/
private theorem rowsEq_mul_rk {m n : Type*} [Fintype m] (a : m → ℝ) (M : Matrix m n ℝ) :
    rowsEq T a * M = rowsEq T (a ᵥ* M) := by
  funext t
  rw [Matrix.mul_apply_eq_vecMul]
  rfl

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- **Equal rows stay equal:** the hidden states of an input with equal rows have equal rows. -/
private theorem hidden_rowsEq_rk (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hrow : ∀ ℓ, KeepsEqualRows A ℓ) (θ : Params A dIn dOut) (ξ : dIn → ℝ) (t₀ : T)
    (j : Fin (L + 1)) :
    hidden A 0 θ (rowsEq T ξ) j = rowsEq T (hidden A 0 θ (rowsEq T ξ) j t₀) := by
  suffices h : ∃ a, hidden A 0 θ (rowsEq T ξ) j = rowsEq T a by
    obtain ⟨a, ha⟩ := h
    rw [ha]; rfl
  induction j using Fin.induction with
  | zero => exact ⟨_, by rw [hidden_zero, rowsEq_mul_rk]⟩
  | succ ℓ ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨φ, hφ, -⟩ := hrow ℓ
    refine ⟨φ (rmsRow 0 a ᵥ* θ.read ℓ) ᵥ* θ.write ℓ, ?_⟩
    have h1 : rmsNorm 0 (rowsEq T a) = rowsEq T (rmsRow 0 a) := rfl
    rw [hidden_succ, Pi.zero_apply, Matrix.mul_zero, zero_add, ha, hχ, h1,
      rowsEq_mul_rk, hφ, rowsEq_mul_rk]

omit [DecidableEq d] in
/-- **The set `𝒪`, by induction on the hidden state:** inside the weights at which no row of
`h_0, …, h_k` vanishes at the input `1 ξ`, `ξ ≠ 0`, there is an open connected set with null
complement. -/
private theorem exists_connected_rk (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (hrow : ∀ ℓ, KeepsEqualRows A ℓ) (ξ : dIn → ℝ) (hξ : ξ ≠ 0) (t₀ : T)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] (k : Fin (L + 1)) :
    ∃ V : Set (Params A dIn dOut), IsOpen V ∧ IsPreconnected V ∧ μ Vᶜ = 0 ∧
      ∀ θ ∈ V, ∀ j, j ≤ k → ∀ t, hidden A 0 θ (rowsEq T ξ) j t ≠ 0 := by
  have hχa : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → AnalyticAt ℝ A.χ h := by
    rw [hχ]; exact analyticAt_rmsNorm_zero
  -- all rows of a hidden state are its row `t₀`
  have hall : ∀ (θ : Params A dIn dOut) j, hidden A 0 θ (rowsEq T ξ) j t₀ ≠ 0 →
      ∀ t, hidden A 0 θ (rowsEq T ξ) j t ≠ 0 := by
    intro θ j h t
    rw [hidden_rowsEq_rk A hχ hrow θ ξ t₀ j]
    exact h
  have hrowa : ∀ (θ : Params A dIn dOut) j,
      (∀ i, i < j → ∀ t, hidden A 0 θ (rowsEq T ξ) i t ≠ 0) →
      AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A 0 θ' (rowsEq T ξ) j t₀) θ :=
    fun θ j h => analyticAt_pi_iff.1 (analyticAt_hidden_rk A hχa hf θ (rowsEq T ξ) j h) t₀
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hdF : 2 ≤ Module.finrank ℝ (d → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card]; exact hd
  induction k using Fin.induction with
  | zero =>
    -- `h_0 = 1 (ξ E)`: `E ↦ ξ E` is onto
    obtain ⟨V, -, hV, hVc, hV0, hVn⟩ := removal_rk μ volume (measure_singleton 0) hdF
      isOpen_univ isPreconnected_univ
      (by rw [Set.compl_univ, measure_empty])
      (fun θ' : Params A dIn dOut => hidden A 0 θ' (rowsEq T ξ) 0 t₀)
      (fun θ _ => hrowa θ 0 fun i hi => absurd hi (Fin.not_lt_zero _)) (fun θ _ y => by
        obtain ⟨M, hM⟩ := exists_vecMul_eq_rk ξ hξ y
        obtain ⟨η, hη⟩ : ∃ η : Params A dIn dOut, η.E = M := ⟨⟨M, 0, 0, 0⟩, rfl⟩
        refine ⟨η, fderiv_eq_of_curve_rk (fun s : ℝ => θ + s • η)
          (hrowa θ 0 fun i hi => absurd hi (Fin.not_lt_zero _)).differentiableAt
          (hasDerivAt_add_smul_rk θ η) (by simp) fun s => ?_⟩
        have e : ∀ θ' : Params A dIn dOut, hidden A 0 θ' (rowsEq T ξ) 0 t₀ = ξ ᵥ* θ'.E := by
          intro θ'
          rw [hidden_zero, Matrix.mul_apply_eq_vecMul]; rfl
        rw [e, e, Params.add_E, Params.smul_E, Matrix.vecMul_add, Matrix.vecMul_smul, hη, hM])
    refine ⟨V, hV, hVc, hV0, fun θ hθ j hj => ?_⟩
    rw [Fin.le_zero_iff.1 hj]
    exact hall θ 0 (hVn θ hθ)
  | succ ℓ ih =>
    obtain ⟨V, hV, hVc, hV0, hVn⟩ := ih
    obtain ⟨φ, hφ, m, l, hl, hφl⟩ := hrow ℓ
    -- the row that the block reads, `a(θ) = n W_read` with `n ≠ 0` the row of `χ(h_ℓ)`
    let a : Params A dIn dOut → (A.r ℓ → ℝ) := fun θ' =>
      (A.χ (hidden A 0 θ' (rowsEq T ξ) ℓ.castSucc) * θ'.read ℓ) t₀
    have hn : ∀ θ ∈ V, A.χ (hidden A 0 θ (rowsEq T ξ) ℓ.castSucc) t₀ ≠ 0 := by
      intro θ hθ
      rw [hχ]
      exact rmsRow_ne_zero_rk _ (hVn θ hθ _ le_rfl t₀)
    have haa : ∀ θ ∈ V, AnalyticAt ℝ a θ := by
      intro θ hθ
      have h1 := analyticAt_hidden_rk A hχa hf θ (rowsEq T ξ) ℓ.castSucc
        fun i hi => hVn θ hθ i hi.le
      have h2 : AnalyticAt ℝ
          (fun θ' : Params A dIn dOut => A.χ (hidden A 0 θ' (rowsEq T ξ) ℓ.castSucc)) θ :=
        AnalyticAt.comp (f := fun θ' : Params A dIn dOut =>
          hidden A 0 θ' (rowsEq T ξ) ℓ.castSucc) (x := θ) (hχa _ (hVn θ hθ _ le_rfl)) h1
      exact analyticAt_pi_iff.1 (analyticAt_matMul_rk h2
        (analyticAt_lin_rk (Params.linRead (A := A) (dIn := dIn) (dOut := dOut) ℓ) θ)) t₀
    -- first the sets `l_i(a(θ)) = 0` are removed
    have hrem : ∀ s : Finset (Fin m), ∃ V' ⊆ V, IsOpen V' ∧ IsPreconnected V' ∧ μ V'ᶜ = 0 ∧
        ∀ θ ∈ V', ∀ i ∈ s, l i (a θ) ≠ 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨V, subset_rfl, hV, hVc, hV0, fun θ _ i hi => absurd hi (by simp)⟩
      | insert i s _ ihs =>
        obtain ⟨V₁, hV₁V, hV₁, hV₁c, hV₁0, hV₁n⟩ := ihs
        have hla : ∀ θ ∈ V₁, AnalyticAt ℝ (fun θ' => l i (a θ')) θ := by
          intro θ hθ
          have hc := ((LinearMap.toContinuousLinearMap (l i)).analyticAt (a θ)).comp
            (haa θ (hV₁V hθ))
          exact hc
        obtain ⟨V₂, hV₂V, hV₂, hV₂c, hV₂0, hV₂n⟩ := removal_rk μ volume (measure_singleton 0)
          (by rw [Module.finrank_fin_fun]) hV₁ hV₁c hV₁0 (fun θ' => l i (a θ')) hla
          (fun θ hθ y => by
            -- the derivative in the read is onto
            obtain ⟨b, hb⟩ := hl i y
            obtain ⟨M, hM⟩ := exists_vecMul_eq_rk _ (hn θ (hV₁V hθ)) b
            obtain ⟨η, hηE, hηr, hηr', hηw⟩ : ∃ η : Params A dIn dOut,
                η.E = 0 ∧ (∀ ℓ', ℓ' ≠ ℓ → η.read ℓ' = 0) ∧ η.read ℓ = M ∧ ∀ ℓ', η.write ℓ' = 0 :=
              ⟨⟨0, Pi.single (M := fun ℓ' => Matrix d (A.r ℓ') ℝ) ℓ M, 0, 0⟩, rfl,
                fun _ hne => Pi.single_eq_of_ne (M := fun ℓ' => Matrix d (A.r ℓ') ℝ) hne M,
                Pi.single_eq_same (M := fun ℓ' => Matrix d (A.r ℓ') ℝ) ℓ M, fun _ => rfl⟩
            refine ⟨η, fderiv_eq_of_curve_rk (fun s : ℝ => θ + s • η)
              (hla θ hθ).differentiableAt (hasDerivAt_add_smul_rk θ η) (by simp) fun s => ?_⟩
            have hc : hidden A 0 (θ + s • η) (rowsEq T ξ) ℓ.castSucc
                = hidden A 0 θ (rowsEq T ξ) ℓ.castSucc := by
              refine hidden_congr _ _ _ _ _ ℓ.castSucc ?_ (fun ℓ' hℓ' => ?_) (fun ℓ' _ => ?_)
              · rw [Params.add_E, Params.smul_E, hηE, smul_zero, add_zero]
              · have hne : ℓ' ≠ ℓ := by
                  rintro rfl
                  exact lt_irrefl _ hℓ'
                rw [Params.add_read, Params.smul_read, hηr ℓ' hne, smul_zero, add_zero]
              · rw [Params.add_write, Params.smul_write, hηw ℓ', smul_zero, add_zero]
            have ha : a (θ + s • η) = a θ + s • b := by
              show (A.χ (hidden A 0 (θ + s • η) (rowsEq T ξ) ℓ.castSucc) *
                (θ + s • η).read ℓ) t₀ = _
              rw [hc, Params.add_read, Params.smul_read, hηr', Matrix.mul_apply_eq_vecMul,
                Matrix.vecMul_add, Matrix.vecMul_smul, hM, ← Matrix.mul_apply_eq_vecMul]
            rw [ha, map_add, map_smul, hb])
        refine ⟨V₂, hV₂V.trans hV₁V, hV₂, hV₂c, hV₂0, fun θ hθ i' hi' => ?_⟩
        rcases Finset.mem_insert.1 hi' with rfl | hi'
        · exact hV₂n θ hθ
        · exact hV₁n θ (hV₂V hθ) i' hi'
    obtain ⟨V₁, hV₁V, hV₁, hV₁c, hV₁0, hV₁n⟩ := hrem Finset.univ
    -- `h_{ℓ+1} = 1 (φ(a(θ)) W_write)`, and now `φ(a(θ)) ≠ 0`
    have hsucc : ∀ θ' : Params A dIn dOut,
        hidden A 0 θ' (rowsEq T ξ) ℓ.succ t₀ = φ (a θ') ᵥ* θ'.write ℓ := by
      intro θ'
      have h1 : A.χ (hidden A 0 θ' (rowsEq T ξ) ℓ.castSucc) * θ'.read ℓ = rowsEq T (a θ') := by
        funext t
        show _ = (A.χ (hidden A 0 θ' (rowsEq T ξ) ℓ.castSucc) * θ'.read ℓ) t₀
        rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul,
          hidden_rowsEq_rk A hχ hrow θ' ξ t₀, hχ]
        rfl
      rw [hidden_succ, Pi.zero_apply, Matrix.mul_zero, zero_add, h1, hφ,
        Matrix.mul_apply_eq_vecMul]
      rfl
    have hφ0 : ∀ θ ∈ V₁, φ (a θ) ≠ 0 := by
      intro θ hθ h0
      obtain ⟨i, hi⟩ := hφl _ h0
      exact hV₁n θ hθ i (Finset.mem_univ i) hi
    have hua : ∀ θ ∈ V₁, AnalyticAt ℝ
        (fun θ' : Params A dIn dOut => hidden A 0 θ' (rowsEq T ξ) ℓ.succ t₀) θ := fun θ hθ =>
      hrowa θ _ fun i hi => hVn θ (hV₁V hθ) i (Fin.le_castSucc_iff.2 hi)
    obtain ⟨V₂, hV₂V, hV₂, hV₂c, hV₂0, hV₂n⟩ :=
      removal_rk μ volume (measure_singleton 0) hdF hV₁ hV₁c hV₁0
      (fun θ' : Params A dIn dOut => hidden A 0 θ' (rowsEq T ξ) ℓ.succ t₀) hua (fun θ hθ y => by
        -- the derivative in the write is onto
        obtain ⟨M, hM⟩ := exists_vecMul_eq_rk _ (hφ0 θ hθ) y
        obtain ⟨η, hηE, hηr, hηw, hηw'⟩ : ∃ η : Params A dIn dOut,
            η.E = 0 ∧ (∀ ℓ', η.read ℓ' = 0) ∧ (∀ ℓ', ℓ' ≠ ℓ → η.write ℓ' = 0) ∧ η.write ℓ = M :=
          ⟨⟨0, 0, Pi.single (M := fun ℓ' => Matrix (A.w ℓ') d ℝ) ℓ M, 0⟩, rfl, fun _ => rfl,
            fun _ hne => Pi.single_eq_of_ne (M := fun ℓ' => Matrix (A.w ℓ') d ℝ) hne M,
            Pi.single_eq_same (M := fun ℓ' => Matrix (A.w ℓ') d ℝ) ℓ M⟩
        refine ⟨η, fderiv_eq_of_curve_rk (fun s : ℝ => θ + s • η)
          (hua θ hθ).differentiableAt (hasDerivAt_add_smul_rk θ η) (by simp) fun s => ?_⟩
        have hc : hidden A 0 (θ + s • η) (rowsEq T ξ) ℓ.castSucc
            = hidden A 0 θ (rowsEq T ξ) ℓ.castSucc := by
          refine hidden_congr _ _ _ _ _ ℓ.castSucc ?_ (fun ℓ' _ => ?_) (fun ℓ' hℓ' => ?_)
          · rw [Params.add_E, Params.smul_E, hηE, smul_zero, add_zero]
          · rw [Params.add_read, Params.smul_read, hηr ℓ', smul_zero, add_zero]
          · have hne : ℓ' ≠ ℓ := by
              rintro rfl
              exact lt_irrefl _ hℓ'
            rw [Params.add_write, Params.smul_write, hηw ℓ' hne, smul_zero, add_zero]
        have ha : a (θ + s • η) = a θ := by
          show (A.χ (hidden A 0 (θ + s • η) (rowsEq T ξ) ℓ.castSucc) *
            (θ + s • η).read ℓ) t₀ = _
          rw [hc, Params.add_read, Params.smul_read, hηr, smul_zero, add_zero]
        rw [hsucc, hsucc, ha, Params.add_write, Params.smul_write, hηw', Matrix.vecMul_add,
          Matrix.vecMul_smul, hM])
    refine ⟨V₂, hV₂, hV₂c, hV₂0, fun θ hθ j hj => ?_⟩
    rcases hj.lt_or_eq with hj | rfl
    · exact hVn θ (hV₁V (hV₂V hθ)) j (Fin.le_castSucc_iff.2 hj)
    · exact hall θ _ (hV₂n θ hθ)

/-- The end in the case (0), with the row `ξ` (the statement is
`exists_ae_exists_batch_of_goodAt_zero` below; the bound on `fd` before it follows from it). -/
private theorem exists_ae_exists_batch_rk [Nonempty T] (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hrow : ∀ ℓ, KeepsEqualRows A ℓ)
    (θ : Params A dIn dOut) (v : d → ℝ) (r : ℕ) (h : GoodAt A true θ 0 v r)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    ∃ ξ : dIn → ℝ, ξ ≠ 0 ∧ ∀ᵐ θ' ∂μ,
      (∀ (j : Fin (L + 1)) (t : T), hidden A 0 θ' (rowsEq T ξ) j t ≠ 0) ∧
      ∀ N ∈ 𝓝 (rowsEq T ξ), ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ N) ∧
        Module.finrank ℝ (Params A dIn dOut) ≤ jacobianRank A 0 X θ' + r := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hχa : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → AnalyticAt ℝ A.χ h := by
    rw [hχ]; exact analyticAt_rmsNorm_zero
  -- `θ₀`: `θ` with an embedding of rank `d`; it is good as well
  obtain ⟨E, Mp, ξ, hMp, hξv, hξ⟩ := exists_embed_rk (T := T) hdIn v
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : Params A dIn dOut, θ₀ = { θ with E := E } := ⟨_, rfl⟩
  have hE : θ₀.E = E := by rw [hθ₀]
  have hg : GoodAt A true θ₀ 0 v r := goodAt_congr_E_rk A true θ θ₀ (fun ℓ => by rw [hθ₀])
    (fun ℓ => by rw [hθ₀]) (by rw [hθ₀]) 0 v r h
  rw [← hE] at hMp hξ
  have hle := finrank_germKer_le_rk A true hχ hf hd θ₀ v r hg Mp hMp ξ hξ
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    rw [Matrix.zero_vecMul] at hξv
    exact nonzeroFrom_ne_rk A θ₀ 0 _ hg.nonzero t₀ hξv.symm
  refine ⟨ξ, hξ0, ?_⟩
  -- the set `𝒪` of the weights at which no hidden state of `1 ξ` has a zero row
  let O : Set (Params A dIn dOut) := {θ' | NonzeroFrom A θ' 0 (rowsEq T ξ * θ'.E)}
  have hOh : ∀ θ' : Params A dIn dOut, θ' ∈ O ↔ ∀ j t, hidden A 0 θ' (rowsEq T ξ) j t ≠ 0 := by
    intro θ'
    have h1 := nonzeroFrom_hidden_rk A θ' (rowsEq T ξ) 0
    rw [hidden_zero] at h1
    exact h1.trans ⟨fun h j => h j (Fin.zero_le _), fun h j _ => h j⟩
  have hO : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 fun θ' hθ' => ?_
    have hcont : Tendsto (fun θ₁ : Params A dIn dOut => (θ₁, rowsEq T ξ)) (𝓝 θ')
        (𝓝 (θ', rowsEq T ξ)) := (Continuous.prodMk_left (rowsEq T ξ)).tendsto θ'
    exact hcont.eventually (eval_analyticAt_rk A hχa hf θ' _ hθ').2.1
  -- it contains an open connected set `V` with null complement, which is dense in it
  obtain ⟨V, -, hVc, hV0, hVn⟩ := exists_connected_rk A hχ hf hd hrow ξ hξ0 t₀ μ (Fin.last L)
  have hVO : V ⊆ O := fun θ' hθ' => (hOh θ').2 fun j => hVn θ' hθ' j (Fin.le_last j)
  have hVd : Dense V := Measure.dense_of_ae (μ := μ) (p := fun x => x ∈ V) (mem_ae_iff.2 hV0)
  have hOc : IsPreconnected O := hVc.subset_closure hVO fun θ' _ => hVd θ'
  have hO0 : μ Oᶜ = 0 := measure_mono_null (Set.compl_subset_compl.2 hVO) hV0
  have hθ₀O : θ₀ ∈ O := by
    show NonzeroFrom A θ₀ 0 (rowsEq T ξ * θ₀.E)
    rw [hξ]; exact hg.nonzero
  -- the generic rank near the input `1 ξ`
  have hae := ae_finrank_germKer_le_rk μ hO hOc hO0
    (fun p : Params A dIn dOut × Matrix T dIn ℝ => eval A 0 p.1 p.2) (rowsEq T ξ)
    (fun θ' hθ' => (eval_analyticAt_rk A hχa hf θ' _ hθ').1) hθ₀O
  have haeO : ∀ᵐ θ' ∂μ, θ' ∈ O := mem_ae_iff.2 hO0
  filter_upwards [hae, haeO] with θ' h1 h2
  refine ⟨(hOh θ').1 h2, fun N hN => ?_⟩
  obtain ⟨n, X, hXN, hX⟩ := exists_batch_rk A hχa hf θ' (rowsEq T ξ) h2 N hN
  exact ⟨n, X, hXN, by omega⟩

/-- **The end, under pre-RMSNorm with `ε = 0`:** if some `θ` is good at `0` with the number `r`, and
all blocks keep equal rows, then `P ≤ fd + r` at almost every parameter. (`fd` is `funDim` of Lean's
total network.) -/
theorem ae_finrank_le_funDim_of_goodAt_zero [Nonempty T] (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hrow : ∀ ℓ, KeepsEqualRows A ℓ)
    (θ : Params A dIn dOut) (v : d → ℝ) (r : ℕ) (h : GoodAt A true θ 0 v r)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ' ∂μ, Module.finrank ℝ (Params A dIn dOut) ≤ funDim A 0 θ' + r := by
  -- the batch near the input `1 ξ` bounds the functional dimension from below
  obtain ⟨ξ, -, hae⟩ := exists_ae_exists_batch_rk A hχ hf hd hdIn hrow θ v r h μ
  filter_upwards [hae] with θ' hθ'
  obtain ⟨n, X, -, hX⟩ := hθ'.2 Set.univ univ_mem
  have := jacobianRank_le_funDim (S := 0) θ' X
  omega

/-- **The same in the note's own sense:** there is a row `ξ ≠ 0` such that at almost every parameter
`θ'` no hidden state of the input with all rows `ξ` has a zero row, and arbitrarily close to this
input there is a finite batch on which the Jacobian has at least the rank `P - r`. -/
theorem exists_ae_exists_batch_of_goodAt_zero [Nonempty T] (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hrow : ∀ ℓ, KeepsEqualRows A ℓ)
    (θ : Params A dIn dOut) (v : d → ℝ) (r : ℕ) (h : GoodAt A true θ 0 v r)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    ∃ ξ : dIn → ℝ, ξ ≠ 0 ∧ ∀ᵐ θ' ∂μ,
      (∀ (j : Fin (L + 1)) (t : T), hidden A 0 θ' (rowsEq T ξ) j t ≠ 0) ∧
      ∀ N ∈ 𝓝 (rowsEq T ξ), ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ N) ∧
        Module.finrank ℝ (Params A dIn dOut) ≤ jacobianRank A 0 X θ' + r := by
  exact exists_ae_exists_batch_rk A hχ hf hd hdIn hrow θ v r h μ

end Skips
