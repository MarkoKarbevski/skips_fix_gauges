import SkipsLean.Literature.Sard
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.LinearAlgebra.Multilinear.Basis

/-!
# Sard's theorem for real-analytic maps

Papers: the skips paper (proofs of Proposition 4.5, of Lemma A.24 and of Lemma A.26) and the
absorb paper (proof of Proposition 4.7) use Sard's theorem. `Literature/Sard.lean` states it for
real-analytic maps between finite-dimensional real normed spaces, as the proposition
`SardCriticalValues`. Here it is proved.

The proof is by induction on the dimension of the source, for maps that are analytic on an open
set. A critical point is of one of three kinds.
(a) The derivative there is not zero. Then some coordinate of the map is one of the coordinates of
the source, near the point, and Fubini's theorem reduces the claim to a source of one dimension
less. The image is a countable union of compact sets, so it is measurable.
(b) The derivative there is zero, and some higher partial derivative of a coordinate of the map is
not zero. Then the point lies on an analytic hypersurface `{w = 0}`, `Dw ≠ 0`, where `w` is a
partial derivative of a coordinate of the map, and it is critical for the map restricted to the
hypersurface.
(c) All derivatives vanish there. Then the map is constant near the point, since it is analytic,
and countably many values come from such points.
-/

namespace Skips

open MeasureTheory

section Helpers

open Topology Set

/-- If every point of `S` has a neighbourhood `N` such that `f (S ∩ N)` is null, then `f (S)` is
null (Lindelöf). -/
private theorem measure_image_null_of_locally_sd {X Y : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace Y] (μ : Measure Y) (f : X → Y) (S : Set X)
    (h : ∀ x ∈ S, ∃ N ∈ 𝓝 x, μ (f '' (S ∩ N)) = 0) : μ (f '' S) = 0 := by
  choose! N hN hN0 using h
  obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := N) (s := S)
    fun x hx => mem_nhdsWithin_of_mem_nhds (hN x hx)
  refine measure_mono_null (t := ⋃ x ∈ t, f '' (S ∩ N x)) ?_
    ((measure_biUnion_null_iff htc).2 fun x hx => hN0 x (hts hx))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  exact mem_iUnion₂.2 ⟨y, hy, x, ⟨hx, hxy⟩, rfl⟩

/-- **A chart in which `w` is the first coordinate:** if `w` is analytic at `x` with `Dw(x) ≠ 0`,
then near `x` the space `E` is the image of an analytic map `ψ` from an open set of
`ℝ × ℝⁿ`, `n = dim E - 1`, with `w (ψ (t, y)) = t`. -/
private theorem exists_chart_sd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E = n + 1) {w : E → ℝ} {x : E}
    (hw : AnalyticAt ℝ w x) (hd : fderiv ℝ w x ≠ 0) {U : Set E} (hU : U ∈ 𝓝 x) :
    ∃ (W : Set (ℝ × (Fin n → ℝ))) (ψ : ℝ × (Fin n → ℝ) → E) (p₀ : ℝ × (Fin n → ℝ)),
      IsOpen W ∧ p₀ ∈ W ∧ AnalyticOnNhd ℝ ψ W ∧ (∀ p ∈ W, ψ p ∈ U) ∧ (∀ p ∈ W, w (ψ p) = p.1) ∧
        ∀ V ∈ 𝓝 p₀, ψ '' V ∈ 𝓝 x := by
  -- a linear isomorphism `e : E ≃ ℝ × ℝⁿ` whose first coordinate is `Dw(x)`
  set l : E →ₗ[ℝ] ℝ := (fderiv ℝ w x : E →ₗ[ℝ] ℝ) with hl
  have hl0 : l ≠ 0 := fun h => hd (ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v)
  have hsurj : Function.Surjective l := LinearMap.surjective hl0
  have hker : Module.finrank ℝ (LinearMap.ker l) = Module.finrank ℝ (Fin n → ℝ) := by
    have h1 := l.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self, hn] at h1
    rw [Module.finrank_fin_fun]
    omega
  let eK : LinearMap.ker l ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofFinrankEq _ _ hker
  obtain ⟨p, hp⟩ := (LinearMap.ker l).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (Submodule.subtype_injective _))
  let A : E →ₗ[ℝ] ℝ × (Fin n → ℝ) := l.prod (eK.toLinearMap ∘ₗ p)
  have hAinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h1 : l v = 0 := congrArg Prod.fst hv
    have h2 : eK (p v) = 0 := congrArg Prod.snd hv
    have h3 : p v = 0 := eK.map_eq_zero_iff.1 h2
    have h4 : p v = ⟨v, h1⟩ := DFunLike.congr_fun hp ⟨v, h1⟩
    rw [h3] at h4
    exact (congrArg Subtype.val h4).symm
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (ℝ × (Fin n → ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, hn, add_comm]
  have hAbij : Function.Bijective A :=
    ⟨hAinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hAinj⟩
  let e : E ≃L[ℝ] ℝ × (Fin n → ℝ) := (LinearEquiv.ofBijective A hAbij).toContinuousLinearEquiv
  let L : E →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap (eK.toLinearMap ∘ₗ p)
  -- the map `h = (w, L)` has the derivative `e` at `x`
  let h : E → ℝ × (Fin n → ℝ) := fun y => (w y, L y)
  have hh : AnalyticAt ℝ h x := hw.prod (L.analyticAt x)
  have hh' : HasFDerivAt h (e : E →L[ℝ] ℝ × (Fin n → ℝ)) x := by
    have h1 := hw.differentiableAt.hasFDerivAt.prodMk (L.hasFDerivAt (x := x))
    exact h1.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  have hs : HasStrictFDerivAt h (e : E →L[ℝ] ℝ × (Fin n → ℝ)) x := by
    have h1 := hh.hasStrictFDerivAt
    rwa [hh'.fderiv] at h1
  -- the inverse function theorem
  let H := hs.toOpenPartialHomeomorph h
  have hxs : x ∈ H.source := hs.mem_toOpenPartialHomeomorph_source
  have hHx : ∀ y, H y = h y := fun y => rfl
  have hsymm : AnalyticAt ℝ H.symm (H x) := by
    obtain ⟨q, hq⟩ := hh
    refine (H.hasFPowerSeriesAt_symm hxs (i := e) hq ?_).analyticAt
    have h1 := hq.hasFDerivAt.unique hh'
    rw [← h1]
    exact ((continuousMultilinearCurryFin1 ℝ E (ℝ × (Fin n → ℝ))).symm_apply_apply _).symm
  have htx : H x ∈ H.target := H.map_source hxs
  have hev : ∀ᶠ p in 𝓝 (H x), AnalyticAt ℝ H.symm p ∧ H.symm p ∈ U ∧ p ∈ H.target := by
    refine hsymm.eventually_analyticAt.and (Filter.Eventually.and ?_ (H.open_target.mem_nhds htx))
    refine (H.continuousAt_symm htx).eventually_mem ?_
    rwa [H.left_inv hxs]
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 hev
  refine ⟨W, H.symm, H x, hWo, hxW, fun p hp => (hW hp).1, fun p hp => (hW hp).2.1,
    fun p hp => ?_, fun V hV => ?_⟩
  · have h1 : H (H.symm p) = p := H.right_inv (hW hp).2.2
    exact congrArg Prod.fst h1
  · have h1 := H.symm.map_nhds_eq (x := H x) htx
    rw [H.left_inv hxs] at h1
    rw [← h1]
    exact Filter.image_mem_map hV

/-- The linear maps that are not onto form a closed set. -/
private theorem isClosed_not_surjective_sd {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    IsClosed {A : E →L[ℝ] F | ¬ Function.Surjective A} := by
  have h := isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := E) (F := F) (Module.finrank ℝ F)
  rw [← isOpen_compl_iff]
  convert h using 1
  ext A
  simp only [mem_compl_iff, mem_ofPred_eq, not_not]
  have h1 : Function.Surjective A ↔ LinearMap.range (A : E →ₗ[ℝ] F) = ⊤ :=
    LinearMap.range_eq_top.symm
  rw [h1, LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le]
  exact ⟨fun h2 => by rw [h2, finrank_top], fun h2 => Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) h2)⟩

/-- **Fubini step:** let `F (t, y)` have `t` as its coordinate `j`. If the critical values of
every map `y ↦ (F (t, y))_{i ≠ j}` form a null set, then so do the values of `F` at its critical
points in a compact set `K`. -/
private theorem volume_image_critical_of_slices_sd {n m : ℕ} {W K : Set (ℝ × (Fin n → ℝ))}
    (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W) {F : ℝ × (Fin n → ℝ) → Fin (m + 1) → ℝ}
    (hF : AnalyticOnNhd ℝ F W) (j : Fin (m + 1)) (hj : ∀ p ∈ W, F p j = p.1)
    (IH : ∀ (V : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → Fin m → ℝ), IsOpen V →
      AnalyticOnNhd ℝ g V →
        volume (g '' {y | y ∈ V ∧ ¬ Function.Surjective (fderiv ℝ g y)}) = 0) :
    volume (F '' {p | p ∈ K ∧ ¬ Function.Surjective (fderiv ℝ F p)}) = 0 := by
  -- the critical points in `K` form a compact set, so the image is measurable
  set S := {p | p ∈ K ∧ ¬ Function.Surjective (fderiv ℝ F p)} with hS
  have hSc : IsCompact S := by
    refine hK.of_isClosed_subset ?_ fun p hp => hp.1
    exact ((hF.fderiv.mono hKW).continuousOn).preimage_isClosed_of_isClosed hK.isClosed
      isClosed_not_surjective_sd
  have hSm : MeasurableSet (F '' S) :=
    (hSc.image_of_continuousOn (hF.continuousOn.mono fun p hp => hKW hp.1)).measurableSet
  -- split off the coordinate `j`
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
  have he : MeasurePreserving e.symm := (volume_preserving_piFinSuccAbove _ j).symm e
  rw [← he.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.measure_prod_null (e.symm.measurable hSm)]
  refine Filter.Eventually.of_forall fun t => ?_
  -- the slice at `t`
  let V : Set (Fin n → ℝ) := {y | (t, y) ∈ W}
  let g : (Fin n → ℝ) → Fin m → ℝ := fun y i => F (t, y) (j.succAbove i)
  have hV : IsOpen V := hW.preimage (Continuous.prodMk_right t)
  let R : (Fin (m + 1) → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (j.succAbove i)
  have hg : AnalyticOnNhd ℝ g V := by
    intro y hy
    have h1 : AnalyticAt ℝ (fun y' : Fin n → ℝ => ((t, y') : ℝ × (Fin n → ℝ))) y :=
      analyticAt_const.prod analyticAt_id
    have h2 : AnalyticAt ℝ (fun y' => F (t, y')) y := AnalyticAt.comp (hF (t, y) hy) h1
    exact AnalyticAt.comp (R.analyticAt _) h2
  refine measure_mono_null ?_ (IH V g hV hg)
  rintro z ⟨⟨t', y⟩, ⟨hpK, hpc⟩, hpz⟩
  have hpW : (t', y) ∈ W := hKW hpK
  have hz : F (t', y) = j.insertNth t z := hpz
  obtain rfl : t' = t := by
    have h1 := hj _ hpW
    rw [hz, Fin.insertNth_apply_same] at h1
    exact h1.symm
  refine ⟨y, ⟨hpW, fun hgs => hpc fun z' => ?_⟩, ?_⟩
  swap
  · funext i
    show F (t', y) (j.succAbove i) = z i
    rw [hz, Fin.insertNth_apply_succAbove]
  -- if the derivative of `g` is onto at `y`, then that of `F` is onto at `(t, y)`
  set F' := fderiv ℝ F (t', y) with hF'
  have hFd : HasFDerivAt F F' (t', y) := (hF _ hpW).differentiableAt.hasFDerivAt
  have hgd : HasFDerivAt g (R ∘L (F' ∘L ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) y :=
    R.hasFDerivAt.comp y (hFd.comp y (hasFDerivAt_prodMk_right t' y))
  have hFj : ∀ v, F' v j = v.1 := by
    have h1 : HasFDerivAt (fun p => F p j)
        ((ContinuousLinearMap.proj j : (Fin (m + 1) → ℝ) →L[ℝ] ℝ) ∘L F') (t', y) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j).hasFDerivAt.comp _ hFd
    have h2 : HasFDerivAt (fun p => F p j) (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)) (t', y) :=
      hasFDerivAt_fst.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW.mem_nhds hpW) fun p hp => hj p hp)
    exact fun v => DFunLike.congr_fun (h1.unique h2) v
  rw [hgd.fderiv] at hgs
  obtain ⟨u, hu⟩ := hgs fun i => z' (j.succAbove i) - F' (z' j, 0) (j.succAbove i)
  refine ⟨(z' j, 0) + (0, u), funext fun k => ?_⟩
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩
  · rw [hFj]
    simp
  · have h1 : F' (0, u) (j.succAbove i) = z' (j.succAbove i) - F' (z' j, 0) (j.succAbove i) :=
      congrFun hu i
    rw [map_add, Pi.add_apply, h1]
    ring

/-- An analytic map whose derivatives of order `≥ 1` all vanish at `x` is constant near `x`. -/
private theorem eventually_eq_of_iteratedFDeriv_eq_zero_sd {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}
    {x : E} (hf : AnalyticAt ℝ f x) (h : ∀ k, 1 ≤ k → iteratedFDeriv ℝ k f x = 0) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  obtain ⟨p, r, hp⟩ := hf
  refine Filter.eventually_of_mem (Metric.eball_mem_nhds x hp.r_pos) fun y hy => ?_
  have hy' : y - x ∈ Metric.eball (0 : E) r := by
    rwa [Metric.mem_eball, eDist_eq_eNorm_sub, sub_zero, ← eDist_eq_eNorm_sub]
  have h1 := hp.hasSum_iteratedFDeriv hy'
  rw [add_sub_cancel] at h1
  refine h1.unique ?_
  convert hasSum_single (f := fun n : ℕ => ((n.factorial : ℝ)⁻¹ •
    iteratedFDeriv ℝ n f x fun _ => y - x)) 0 ?_ using 1
  · simp
  · intro k hk
    rw [h k (Nat.one_le_iff_ne_zero.2 hk)]
    simp

/-- If the derivative of order `k + 1` of `f` does not vanish at `x`, then
one of the partial derivatives of order `k` of a coordinate of `f` has a derivative that is not zero
at `x`. -/
private theorem exists_partial_sd {n m k : ℕ} {f : (Fin n → ℝ) → Fin m → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ (iteratedFDeriv ℝ k f) x) (h : iteratedFDeriv ℝ (k + 1) f x ≠ 0) :
    ∃ (v : Fin k → Fin n) (j : Fin m), fderiv ℝ
      (fun y => iteratedFDeriv ℝ k f y (fun i => Pi.basisFun ℝ (Fin n) (v i)) j) x ≠ 0 := by
  by_contra! hall
  apply h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  refine Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℝ (Fin n)) fun v => ?_
  show iteratedFDeriv ℝ (k + 1) f x (fun i => Pi.basisFun ℝ (Fin n) (v i)) = 0
  rw [iteratedFDeriv_succ_apply_left]
  funext j
  let T : ContinuousMultilinearMap ℝ (fun _ : Fin k => (Fin n → ℝ)) (Fin m → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j) ∘L
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => (Fin n → ℝ)) (Fin m → ℝ)
        (fun i => Pi.basisFun ℝ (Fin n) (v i.succ))
  have h1 : HasFDerivAt
      (fun y => iteratedFDeriv ℝ k f y (fun i => Pi.basisFun ℝ (Fin n) (v i.succ)) j)
      (T ∘L fderiv ℝ (iteratedFDeriv ℝ k f) x) x :=
    T.hasFDerivAt.comp x hf.hasFDerivAt
  have h2 := h1.fderiv.symm.trans (hall (fun i => v i.succ) j)
  exact DFunLike.congr_fun h2 (Pi.basisFun ℝ (Fin n) (v 0))

/-- **Points of kind (a):** the critical points at which the coordinate `j` of `f` has a derivative
that is not zero have a null image. -/
private theorem volume_image_kind_a_sd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n m : ℕ} (hn : Module.finrank ℝ E = n + 1) {U : Set E}
    (hU : IsOpen U) {f : E → Fin (m + 1) → ℝ} (hf : AnalyticOnNhd ℝ f U) (j : Fin (m + 1))
    (IH : ∀ (V : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → Fin m → ℝ), IsOpen V →
      AnalyticOnNhd ℝ g V →
        volume (g '' {y | y ∈ V ∧ ¬ Function.Surjective (fderiv ℝ g y)}) = 0) :
    volume (f '' {x | x ∈ U ∧ ¬ Function.Surjective (fderiv ℝ f x) ∧
      fderiv ℝ (fun y => f y j) x ≠ 0}) = 0 := by
  refine measure_image_null_of_locally_sd volume f _ fun x hx => ?_
  obtain ⟨hxU, -, hxj⟩ := hx
  -- the chart in which `f_j` is the first coordinate
  have hw : AnalyticAt ℝ (fun y => f y j) x := analyticAt_pi_iff.1 (hf x hxU) j
  obtain ⟨W, ψ, p₀, hWo, hpW, hψ, hψU, hwψ, hnhds⟩ := exists_chart_sd hn hw hxj (hU.mem_nhds hxU)
  obtain ⟨K, hKn, hKW, hK⟩ := local_compact_nhds (hWo.mem_nhds hpW)
  refine ⟨ψ '' K, hnhds K hKn, ?_⟩
  have hF : AnalyticOnNhd ℝ (fun p => f (ψ p)) W := fun p hp =>
    AnalyticAt.comp (hf (ψ p) (hψU p hp)) (hψ p hp)
  refine measure_mono_null ?_
    (volume_image_critical_of_slices_sd hWo hK hKW hF j (fun p hp => hwψ p hp) IH)
  rintro _ ⟨y, ⟨⟨-, hyc, -⟩, p, hpK, rfl⟩, rfl⟩
  refine ⟨p, ⟨hpK, fun hs => hyc ?_⟩, rfl⟩
  -- a critical point of `f` is a critical point of `f ∘ ψ`
  have h1 : HasFDerivAt (fun p => f (ψ p)) ((fderiv ℝ f (ψ p)) ∘L (fderiv ℝ ψ p)) p :=
    (hf _ (hψU p (hKW hpK))).differentiableAt.hasFDerivAt.comp p
      (hψ p (hKW hpK)).differentiableAt.hasFDerivAt
  rw [h1.fderiv] at hs
  exact Function.Surjective.of_comp hs

/-- **Points of kind (b):** the points at which the derivative of `f` vanishes and that lie on
the hypersurface `{w = 0}`, `Dw ≠ 0`, have a null image. -/
private theorem volume_image_kind_b_sd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n m : ℕ} (hn : Module.finrank ℝ E = n + 1) {U : Set E}
    (hU : IsOpen U) {f : E → Fin (m + 1) → ℝ} (hf : AnalyticOnNhd ℝ f U) {w : E → ℝ}
    (hw : AnalyticOnNhd ℝ w U)
    (IH : ∀ (V : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → Fin (m + 1) → ℝ), IsOpen V →
      AnalyticOnNhd ℝ g V →
        volume (g '' {y | y ∈ V ∧ ¬ Function.Surjective (fderiv ℝ g y)}) = 0) :
    volume (f '' {x | x ∈ U ∧ fderiv ℝ f x = 0 ∧ w x = 0 ∧ fderiv ℝ w x ≠ 0}) = 0 := by
  refine measure_image_null_of_locally_sd volume f _ fun x hx => ?_
  obtain ⟨hxU, -, -, hxw⟩ := hx
  obtain ⟨W, ψ, p₀, hWo, hpW, hψ, hψU, hwψ, hnhds⟩ :=
    exists_chart_sd hn (hw x hxU) hxw (hU.mem_nhds hxU)
  refine ⟨ψ '' W, hnhds W (hWo.mem_nhds hpW), ?_⟩
  -- the restriction of `f` to the hypersurface
  let V : Set (Fin n → ℝ) := {y | ((0 : ℝ), y) ∈ W}
  let ι : (Fin n → ℝ) → ℝ × (Fin n → ℝ) := fun y => (0, y)
  have hι : ∀ y, AnalyticAt ℝ ι y := fun y => analyticAt_const.prod analyticAt_id
  have hφ : ∀ y ∈ V, AnalyticAt ℝ (fun y => ψ (ι y)) y := fun y hy =>
    AnalyticAt.comp (hψ (ι y) hy) (hι y)
  have hg : AnalyticOnNhd ℝ (fun y => f (ψ (ι y))) V := fun y hy =>
    AnalyticAt.comp (hf (ψ (ι y)) (hψU _ hy)) (hφ y hy)
  refine measure_mono_null ?_ (IH V _ (hWo.preimage (Continuous.prodMk_right 0)) hg)
  rintro _ ⟨y, ⟨⟨-, hy0, hwy, -⟩, ⟨t, y⟩, hpW, rfl⟩, rfl⟩
  obtain rfl : t = 0 := (hwψ _ hpW).symm.trans hwy
  refine ⟨y, ⟨hpW, ?_⟩, rfl⟩
  -- its derivative vanishes at the point, so it is not onto
  have h1 : HasFDerivAt (fun y => f (ψ (ι y)))
      ((fderiv ℝ f (ψ (ι y))) ∘L (fderiv ℝ (fun y => ψ (ι y)) y)) y :=
    (hf _ (hψU _ hpW)).differentiableAt.hasFDerivAt.comp y
      (hφ y hpW).differentiableAt.hasFDerivAt
  have h2 : fderiv ℝ f (ψ (ι y)) = 0 := hy0
  rw [h1.fderiv, h2]
  intro hs
  obtain ⟨u, hu⟩ := hs fun _ => 1
  exact zero_ne_one (congrFun hu 0)

/-- **Sard's theorem on `ℝⁿ`,** by induction on `n`. -/
private theorem volume_image_critical_pi_sd (n : ℕ) : ∀ (m : ℕ) (U : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → Fin m → ℝ), IsOpen U → AnalyticOnNhd ℝ f U →
      volume (f '' {x | x ∈ U ∧ ¬ Function.Surjective (fderiv ℝ f x)}) = 0 := by
  induction n with
  | zero =>
    intro m U f _ _
    cases m with
    | zero =>
      -- no critical points
      refine measure_mono_null ?_ measure_empty
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2 fun z => ⟨0, Subsingleton.elim _ _⟩
    | succ m =>
      -- at most one value
      exact ((subsingleton_of_subsingleton (α := Fin 0 → ℝ)).image f).measure_zero volume
  | succ n IH =>
    intro m U f hU hf
    cases m with
    | zero =>
      refine measure_mono_null ?_ measure_empty
      rintro _ ⟨x, hx, rfl⟩
      exact hx.2 fun z => ⟨0, Subsingleton.elim _ _⟩
    | succ m =>
      have hn : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := Module.finrank_fin_fun ℝ
      -- the partial derivatives of the coordinates of `f`
      let w : (Σ k : ℕ, (Fin k → Fin (n + 1)) × Fin (m + 1)) → (Fin (n + 1) → ℝ) → ℝ :=
        fun a y => iteratedFDeriv ℝ a.1 f y (fun i => Pi.basisFun ℝ (Fin (n + 1)) (a.2.1 i)) a.2.2
      have hw : ∀ a, AnalyticOnNhd ℝ (w a) U := by
        rintro ⟨k, v, j⟩ y hy
        let T : ContinuousMultilinearMap ℝ (fun _ : Fin k => (Fin (n + 1) → ℝ))
            (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j) ∘L
            ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => (Fin (n + 1) → ℝ))
              (Fin (m + 1) → ℝ) (fun i => Pi.basisFun ℝ (Fin (n + 1)) (v i))
        exact AnalyticAt.comp (T.analyticAt _) (hf.iteratedFDeriv k y hy)
      -- the three kinds of critical points
      let A : Fin (m + 1) → Set (Fin (n + 1) → ℝ) := fun j =>
        {x | x ∈ U ∧ ¬ Function.Surjective (fderiv ℝ f x) ∧ fderiv ℝ (fun y => f y j) x ≠ 0}
      let B : (Σ k : ℕ, (Fin k → Fin (n + 1)) × Fin (m + 1)) → Set (Fin (n + 1) → ℝ) := fun a =>
        {x | x ∈ U ∧ fderiv ℝ f x = 0 ∧ w a x = 0 ∧ fderiv ℝ (w a) x ≠ 0}
      let C : Set (Fin (n + 1) → ℝ) :=
        {x | x ∈ U ∧ ∀ k, 1 ≤ k → iteratedFDeriv ℝ k f x = 0}
      have hA : ∀ j, volume (f '' A j) = 0 := fun j =>
        volume_image_kind_a_sd hn hU hf j (IH m)
      have hB : ∀ a, volume (f '' B a) = 0 := fun a =>
        volume_image_kind_b_sd hn hU hf (hw a) (IH (m + 1))
      -- kind (c): `f` is constant near such a point
      have hC : volume (f '' C) = 0 := by
        refine measure_image_null_of_locally_sd volume f _ fun x hx => ?_
        refine ⟨{y | f y = f x}, eventually_eq_of_iteratedFDeriv_eq_zero_sd (hf x hx.1) hx.2, ?_⟩
        refine measure_mono_null (t := {f x}) ?_ (measure_singleton _)
        rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
        exact hy
      refine measure_mono_null (t := (⋃ j, f '' A j) ∪ (⋃ a, f '' B a) ∪ f '' C) ?_
        (measure_union_null (measure_union_null (measure_iUnion_null hA) (measure_iUnion_null hB))
          hC)
      rintro _ ⟨x, ⟨hxU, hxc⟩, rfl⟩
      by_cases hd : fderiv ℝ f x = 0
      swap
      · -- (a) the derivative is not zero, so that of some coordinate is not zero
        obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ f x u ≠ 0 := by
          by_contra! h
          exact hd (ContinuousLinearMap.ext h)
        obtain ⟨j, hj⟩ := Function.ne_iff.1 hu
        refine Or.inl (Or.inl (mem_iUnion.2 ⟨j, x, ⟨hxU, hxc, fun h => hj ?_⟩, rfl⟩))
        have h1 : HasFDerivAt (fun y => f y j)
            ((ContinuousLinearMap.proj j : (Fin (m + 1) → ℝ) →L[ℝ] ℝ) ∘L fderiv ℝ f x) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j).hasFDerivAt.comp x
            (hf x hxU).differentiableAt.hasFDerivAt
        exact DFunLike.congr_fun (h1.fderiv.symm.trans h) u
      by_cases hall : ∀ k, 1 ≤ k → iteratedFDeriv ℝ k f x = 0
      · exact Or.inr ⟨x, ⟨hxU, hall⟩, rfl⟩
      -- (b) the lowest order `k + 1 ≥ 2` at which a derivative does not vanish
      push Not at hall
      classical
      obtain ⟨hk1, hk2⟩ := Nat.find_spec hall
      have hmin := fun {i} => Nat.find_min (m := i) hall
      generalize Nat.find hall = k at hk1 hk2 hmin
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hk0 : 1 ≤ k := by
        by_contra hk0
        obtain rfl : k = 0 := by omega
        apply hk2
        ext v : 1
        rw [iteratedFDeriv_one_apply, hd]
        rfl
      have hk3 : iteratedFDeriv ℝ k f x = 0 := by
        by_contra h
        exact hmin (Nat.lt_succ_self k) ⟨hk0, h⟩
      obtain ⟨v, j, hvj⟩ := exists_partial_sd (hf.iteratedFDeriv k x hxU).differentiableAt hk2
      refine Or.inl (Or.inr (mem_iUnion.2 ⟨⟨k, v, j⟩, x, ⟨hxU, hd, ?_, hvj⟩, rfl⟩))
      show iteratedFDeriv ℝ k f x _ j = 0
      rw [hk3]
      rfl

end Helpers

/-- **Sard's theorem for a map that is real-analytic on an open set `U`:** the image of the points
of `U` at which the derivative is not onto has measure zero. -/
theorem volume_image_critical_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} {U : Set E} (hU : IsOpen U) {f : E → Fin m → ℝ}
    (hf : AnalyticOnNhd ℝ f U) :
    volume (f '' {x | x ∈ U ∧ ¬ Function.Surjective (fderiv ℝ f x)}) = 0 := by
  -- coordinates on `E`
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hf' : AnalyticOnNhd ℝ (fun y => f (e.symm y)) (e.symm ⁻¹' U) := fun y hy =>
    AnalyticAt.comp (hf (e.symm y) hy) ((e.symm : _ →L[ℝ] E).analyticAt y)
  refine measure_mono_null ?_ (volume_image_critical_pi_sd _ m _ _ hU' hf')
  rintro _ ⟨x, ⟨hxU, hxc⟩, rfl⟩
  have hx : e.symm (e x) = x := e.symm_apply_apply x
  refine ⟨e x, ⟨?_, fun hs => hxc ?_⟩, congrArg f hx⟩
  · rwa [Set.mem_preimage, hx]
  · have h1 : HasFDerivAt (fun y => f (e.symm y))
        (fderiv ℝ f (e.symm (e x)) ∘L (e.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)) (e x) :=
      (hf _ (by rwa [hx])).differentiableAt.hasFDerivAt.comp (e x) e.symm.hasFDerivAt
    rw [h1.fderiv, hx] at hs
    exact Function.Surjective.of_comp hs

/-- **Sard's theorem for real-analytic maps `E → F`** between finite-dimensional real normed spaces,
in the form of `Literature/Sard.lean`. -/
theorem sardCriticalValues (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] : SardCriticalValues E F := by
  intro μ _ g hg
  -- coordinates on `F`
  let e : F ≃L[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have hf : AnalyticOnNhd ℝ (fun x => e (g x)) Set.univ := fun x hx =>
    AnalyticAt.comp ((e : F →L[ℝ] (Fin (Module.finrank ℝ F) → ℝ)).analyticAt _) (hg x hx)
  have h0 := volume_image_critical_eq_zero isOpen_univ hf
  -- the image of `μ` in the coordinates is a multiple of Lebesgue measure
  have hH : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hac : μ.map e ≪ volume := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have h1 := hac h0
  have hme : μ.map e = μ.map e.toHomeomorph.toMeasurableEquiv := rfl
  rw [hme, MeasurableEquiv.map_apply] at h1
  refine measure_mono_null ?_ h1
  rintro _ ⟨x, hxc, rfl⟩
  refine ⟨x, ⟨Set.mem_univ x, fun hs => hxc ?_⟩, rfl⟩
  -- the critical points of `e ∘ g` are those of `g`
  have h2 : HasFDerivAt (fun x => e (g x))
      ((e : F →L[ℝ] (Fin (Module.finrank ℝ F) → ℝ)) ∘L fderiv ℝ g x) x :=
    e.hasFDerivAt.comp x (hg x (Set.mem_univ x)).differentiableAt.hasFDerivAt
  rw [h2.fderiv] at hs
  exact Function.Surjective.of_comp_left hs e.injective

end Skips
