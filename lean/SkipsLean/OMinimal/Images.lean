import SkipsLean.OMinimal.Frontier
import SkipsLean.Tame.Sard
import SkipsLean.Generic.AnalyticZeroSet
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Images of definable analytic maps

Paper (skips paper), Lemma A.24 (Images of definable analytic maps): "Let `H : ℝ^p → ℝ^n` be
definable and real-analytic, and let `ρ` be the largest rank of its Jacobian. (i) The Jacobian has
rank `ρ` outside a set of measure zero, and the image `H(ℝ^p)` has dimension `ρ`. (ii) If `C ⊆ ℝ^n`
is a definable set of dimension less than `ρ`, then `H(θ) ∉ C` for almost every `θ ∈ ℝ^p`."

Remark A.25 (Without definability the closure can gain dimension): "The curve
`β ↦ (sin β, sin √2 β)` in `ℝ²` is the image of a map with one parameter. As `√2` is irrational, the
curve comes arbitrarily close to every point of the square `[-1, 1]²`, so its closure is the whole
square. […] With `tanh` in place of the sine, the curve tends to `(1, 1)` and `(-1, -1)` as
`β → ±∞`, and its closure adds only these two points."

The largest rank is given by a point `θ₀` at which the Jacobian has rank `ρ`, and the bound `ρ` at
every point. A map is definable if its entries are definable functions.
-/

namespace Skips

open MeasureTheory Filter
open scoped Topology

namespace OMinimalStructure

variable {M : OMinimalStructure} {p n : ℕ}

/-- Two points of a cell with the same coordinates at the bands are equal (copy of a private lemma
of `Dimension.lean`). -/
private theorem cell_ext_img {k : ℕ} {i : Fin k → Bool} {C : Set (Fin k → ℝ)}
    (hC : M.IsCell k i C) :
    ∀ x ∈ C, ∀ y ∈ C, (∀ j, i j = true → x j = y j) → x = y := by
  induction hC with
  | point => intro x _ y _ _; exact Subsingleton.elim _ _
  | graph hC hf hfc ih =>
    intro x hx y hy h
    have h1 := ih _ hx.1 _ hy.1 fun j hj => h j.castSucc (by rw [Fin.snoc_castSucc]; exact hj)
    funext j
    refine Fin.lastCases ?_ (fun j => congrFun h1 j) j
    rw [hx.2, hy.2, h1]
  | band hC hl hu hlu ih =>
    intro x hx y hy h
    have h1 := ih _ hx.1 _ hy.1 fun j hj => h j.castSucc (by rw [Fin.snoc_castSucc]; exact hj)
    funext j
    exact Fin.lastCases (h _ (by rw [Fin.snoc_last])) (fun j => congrFun h1 j) j

/-- A linear map of rank at least `ρ` is the identity of `ℝ^ρ` between suitable linear maps `N`
into its domain and `K` from its target. -/
private theorem exists_slice_img {A : (Fin p → ℝ) →L[ℝ] (Fin n → ℝ)} {ρ : ℕ}
    (h : ρ ≤ Module.finrank ℝ (LinearMap.range A.toLinearMap)) :
    ∃ (N : (Fin ρ → ℝ) →L[ℝ] (Fin p → ℝ)) (K : (Fin n → ℝ) →L[ℝ] (Fin ρ → ℝ)),
      ∀ u, K (A (N u)) = u := by
  -- `ρ` linearly independent vectors in the range, and their preimages `v j`
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank h
  choose v hv using fun j => (f j).2
  let N : (Fin ρ → ℝ) →ₗ[ℝ] (Fin p → ℝ) := Fintype.linearCombination ℝ v
  have hf' : LinearIndependent ℝ fun j => A (v j) := by
    have h1 := hf.map' (LinearMap.range A.toLinearMap).subtype (Submodule.ker_subtype _)
    convert h1 using 1
    exact funext hv
  -- `A ∘ N` is injective, so it has a left inverse
  have hker : LinearMap.ker (A.toLinearMap ∘ₗ N) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun u hu => ?_
    have h2 : ∑ j, u j • A (v j) = 0 := by
      have h3 : A (∑ j, u j • v j) = 0 := hu
      simpa only [map_sum, map_smul] using h3
    exact funext (Fintype.linearIndependent_iff.1 hf' u h2)
  obtain ⟨K, hK⟩ := (A.toLinearMap ∘ₗ N).exists_leftInverse_of_injective hker
  exact ⟨LinearMap.toContinuousLinearMap N, LinearMap.toContinuousLinearMap K,
    fun u => LinearMap.congr_fun hK u⟩

/-- For a real-analytic map the rank at almost every point is at least the rank at `θ₀`: a minor
that is not zero at `θ₀` is analytic, so it vanishes only on a null set. -/
private theorem ae_rank_ge_img {H : (Fin p → ℝ) → Fin n → ℝ} (hH : AnalyticOnNhd ℝ H Set.univ)
    {ρ : ℕ} {θ₀ : Fin p → ℝ}
    (h0 : ρ ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ H θ₀).toLinearMap)) :
    ∀ᵐ θ, ρ ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ H θ).toLinearMap) := by
  obtain ⟨N, K, hNK⟩ := exists_slice_img h0
  -- the matrix of `K ∘ DH(θ) ∘ N`, and its determinant `φ`
  let B : (Fin p → ℝ) → Matrix (Fin ρ) (Fin ρ) ℝ := fun θ =>
    Matrix.of fun i j => K (fderiv ℝ H θ (N (Pi.single j 1))) i
  have hentry : ∀ i j, AnalyticOnNhd ℝ (fun θ => B θ i j) Set.univ := fun i j =>
    ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ρ => ℝ) i).comp K).comp
      (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (N (Pi.single j 1)))).analyticOnNhd
      Set.univ).comp hH.fderiv (Set.mapsTo_univ _ _)
  have hφ : AnalyticOnNhd ℝ (fun θ => (B θ).det) Set.univ := by
    simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => hentry (σ i) i)
  -- it is `1` at `θ₀`
  have hφ₀ : (B θ₀).det ≠ 0 := by
    have h1 : B θ₀ = 1 := by
      ext i j
      show K (fderiv ℝ H θ₀ (N (Pi.single j 1))) i = _
      rw [hNK, Matrix.one_apply, Pi.single_apply]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  have hae : ∀ᵐ θ, (B θ).det ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using measure_zeroSet_of_analytic volume hφ ⟨θ₀, hφ₀⟩
  refine hae.mono fun θ hθ => ?_
  -- where `φ` is not zero, `DH(θ) ∘ N` is injective
  have hB : Matrix.toLin' (B θ) =
      K.toLinearMap ∘ₗ (fderiv ℝ H θ).toLinearMap ∘ₗ N.toLinearMap := by
    refine (LinearMap.toMatrix' (R := ℝ)).injective ?_
    rw [LinearMap.toMatrix'_toLin']
    ext i j
    rw [LinearMap.toMatrix'_apply]
    rfl
  have hinj : Function.Injective (Matrix.toLin' (B θ)) :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hθ))
  rw [hB, LinearMap.coe_comp] at hinj
  have h2 := LinearMap.finrank_range_of_inj hinj.of_comp
  rw [Module.finrank_fin_fun] at h2
  rw [← h2]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

/-- A linear map has definable entries. -/
private theorem defFunOn_linear_img {k m : ℕ} {S : Set (Fin k → ℝ)} (hS : M.Def k S)
    (N : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ)) (j : Fin m) : M.DefFunOn S fun u => N u j := by
  classical
  -- finite sums of the coordinates with real coefficients are definable
  have hsum : ∀ s : Finset (Fin k),
      M.DefFunOn S fun u => ∑ i ∈ s, u i * N (Pi.single i 1) j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using DefFunOn.const hS 0
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((DefFunOn.coord hS i).mul (DefFunOn.const hS _)).add ih
  refine (hsum Finset.univ).congr fun u _ => ?_
  have h1 : u = ∑ i, u i • (Pi.single i 1 : Fin k → ℝ) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h1]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The box `{u | |u_j| < r for all j}` is definable. -/
private theorem def_ball_img (k : ℕ) (r : ℝ) (hr : 0 < r) :
    M.Def k (Metric.ball (0 : Fin k → ℝ) r) := by
  have hc := fun j => DefFunOn.coord (univ (M := M) k) j
  have h := biInter (M := M) (Finset.univ : Finset (Fin k)) fun j _ =>
    inter (DefFunOn.setOf_lt (DefFunOn.const (univ k) (-r)) (hc j))
      (DefFunOn.setOf_lt (hc j) (DefFunOn.const (univ k) r))
  convert h using 1
  ext u
  rw [mem_ball_zero_iff, pi_norm_lt_iff hr]
  simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, true_and,
    Finset.mem_univ, forall_true_left, Real.norm_eq_abs, abs_lt]

/-- If the rank at a point `θ₁` of the open set `U` is at least `ρ`, then `H(U)` has at least the
dimension `ρ`: on a small box of a `ρ`-dimensional slice through `θ₁` the map is injective. -/
private theorem le_dim_image_img {H : (Fin p → ℝ) → Fin n → ℝ}
    (hdef : ∀ j, M.DefFunOn Set.univ fun θ => H θ j) (hH : AnalyticOnNhd ℝ H Set.univ)
    {ρ : ℕ} {U : Set (Fin p → ℝ)} (hU : IsOpen U) {θ₁ : Fin p → ℝ} (h1 : θ₁ ∈ U)
    (hr : ρ ≤ Module.finrank ℝ (LinearMap.range (fderiv ℝ H θ₁).toLinearMap)) :
    ((ρ : ℕ∞) : WithBot ℕ∞) ≤ M.dim (H '' U) := by
  obtain ⟨N, K, hNK⟩ := exists_slice_img hr
  -- the slice `u ↦ θ₁ + N u`
  let e : (Fin ρ → ℝ) → Fin p → ℝ := fun u => θ₁ + N u
  have he0 : e 0 = θ₁ := by simp only [e, map_zero, add_zero]
  have hed : HasStrictFDerivAt e N 0 := N.hasStrictFDerivAt.const_add θ₁
  -- `K ∘ H ∘ e` has the derivative `1` at `0`, so it is injective near `0`
  have hHd : HasStrictFDerivAt H (fderiv ℝ H θ₁) (e 0) := by
    rw [he0]
    exact (hH θ₁ (Set.mem_univ _)).hasStrictFDerivAt
  have hG : HasStrictFDerivAt (fun u => K (H (e u)))
      ((ContinuousLinearEquiv.refl ℝ (Fin ρ → ℝ) : (Fin ρ → ℝ) ≃L[ℝ] (Fin ρ → ℝ)) :
        (Fin ρ → ℝ) →L[ℝ] (Fin ρ → ℝ)) 0 :=
    (K.hasStrictFDerivAt.comp 0 (hHd.comp 0 hed)).congr_fderiv
      (ContinuousLinearMap.ext fun u => hNK u)
  let Φ := hG.toOpenPartialHomeomorph _
  have hΦ : Φ.source ∈ 𝓝 (0 : Fin ρ → ℝ) :=
    Φ.open_source.mem_nhds hG.mem_toOpenPartialHomeomorph_source
  have hec : Continuous e := continuous_const.add N.continuous
  have hUe : e ⁻¹' U ∈ 𝓝 (0 : Fin ρ → ℝ) :=
    (hU.preimage hec).mem_nhds (by rw [Set.mem_preimage, he0]; exact h1)
  -- a small box `S`
  obtain ⟨r, hr0, hrS⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hΦ hUe)
  set S : Set (Fin ρ → ℝ) := Metric.ball 0 r with hS
  have hSd : M.Def ρ S := def_ball_img ρ r hr0
  have hinj : Set.InjOn (fun u => H (e u)) S := fun a ha b hb hab =>
    Φ.injOn (hrS ha).1 (hrS hb).1 (congrArg K hab)
  have hSdim : M.dim S = ((ρ : ℕ∞) : WithBot ℕ∞) :=
    (dim_eq_iff_interior_nonempty hSd).2
      (by rw [hS, Metric.isOpen_ball.interior_eq]; exact Metric.nonempty_ball.2 hr0)
  -- the image of the box has the dimension `ρ`
  rw [← hSdim, ← dim_image hSd (fun j => (hdef j).comp (v := e)
    (fun l => (DefFunOn.const hSd (θ₁ l)).add (defFunOn_linear_img hSd N l)) hSd
    fun _ _ => Set.mem_univ _) hinj]
  refine dim_mono ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨e u, (hrS hu).2, rfl⟩

/-- **Lemma A.24 (i), first half:** the Jacobian of a real-analytic map has its largest rank at
almost every point. -/
theorem ae_rank_eq_of_analytic {H : (Fin p → ℝ) → Fin n → ℝ} (hH : AnalyticOnNhd ℝ H Set.univ)
    {ρ : ℕ} {θ₀ : Fin p → ℝ}
    (h0 : Module.finrank ℝ (LinearMap.range (fderiv ℝ H θ₀).toLinearMap) = ρ)
    (hρ : ∀ θ, Module.finrank ℝ (LinearMap.range (fderiv ℝ H θ).toLinearMap) ≤ ρ) :
    ∀ᵐ θ, Module.finrank ℝ (LinearMap.range (fderiv ℝ H θ).toLinearMap) = ρ := by
  filter_upwards [ae_rank_ge_img hH h0.ge] with θ hθ
  exact le_antisymm (hρ θ) hθ

/-- **Lemma A.24 (i), second half:** the image of a definable real-analytic map has the dimension
`ρ`, the largest rank of its Jacobian. -/
theorem dim_range_eq_of_analytic {H : (Fin p → ℝ) → Fin n → ℝ}
    (hdef : ∀ j, M.DefFunOn Set.univ fun θ => H θ j) (hH : AnalyticOnNhd ℝ H Set.univ)
    {ρ : ℕ} {θ₀ : Fin p → ℝ}
    (h0 : Module.finrank ℝ (LinearMap.range (fderiv ℝ H θ₀).toLinearMap) = ρ)
    (hρ : ∀ θ, Module.finrank ℝ (LinearMap.range (fderiv ℝ H θ).toLinearMap) ≤ ρ) :
    M.dim (Set.range H) = ((ρ : ℕ∞) : WithBot ℕ∞) := by
  refine le_antisymm (iSup₂_le ?_) ?_
  · -- upper bound: let `C` be a cell in the image with `d > ρ` bands
    rintro i ⟨C, hC, hCS⟩
    rw [WithBot.coe_le_coe, Nat.cast_le]
    by_contra hlt
    push Not at hlt
    -- the projection `π` to the coordinates of the bands is injective on the cell
    let e := (Finset.univ.filter fun j => i j = true).orderEmbOfFin rfl
    let π : (Fin n → ℝ) → Fin (cellDim i) → ℝ := fun y l => y (e l)
    have hπ : ∀ l, M.DefFunOn C fun y => π y l := fun l => DefFunOn.coord hC.definable (e l)
    have hinj : Set.InjOn π C := fun x hx y hy hxy => by
      refine cell_ext_img hC x hx y hy fun j hj => ?_
      obtain ⟨l, rfl⟩ : j ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        simpa using hj
      exact congrFun hxy l
    -- so `π(C)` has dimension `d`, hence an interior point
    have hint : (_root_.interior (π '' C)).Nonempty := by
      rw [← dim_eq_iff_interior_nonempty (image hC.definable hπ),
        dim_image hC.definable hπ hinj, hC.dim_eq]
    -- every point is critical for `π ∘ H`, so its image is a null set by Sard's theorem
    let P : (Fin n → ℝ) →L[ℝ] (Fin (cellDim i) → ℝ) :=
      ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (e l)
    have hg : AnalyticOnNhd ℝ (fun θ => P (H θ)) Set.univ :=
      (P.analyticOnNhd Set.univ).comp hH (Set.mapsTo_univ _ _)
    have hcrit : ∀ θ, ¬ Function.Surjective (fderiv ℝ (fun θ => P (H θ)) θ) := by
      intro θ hs
      have hd : fderiv ℝ (fun θ => P (H θ)) θ = P.comp (fderiv ℝ H θ) :=
        (P.hasFDerivAt.comp θ (hH θ (Set.mem_univ _)).differentiableAt.hasFDerivAt).fderiv
      rw [hd] at hs
      have h1 : LinearMap.range (P.toLinearMap ∘ₗ (fderiv ℝ H θ).toLinearMap) = ⊤ :=
        LinearMap.range_eq_top.2 hs
      have h2 := Submodule.finrank_map_le P.toLinearMap
        (LinearMap.range (fderiv ℝ H θ).toLinearMap)
      rw [← LinearMap.range_comp, h1, finrank_top, Module.finrank_fin_fun] at h2
      exact absurd (h2.trans (hρ θ)) (not_le.2 hlt)
    have hnull := volume_image_critical_eq_zero isOpen_univ hg
    refine (isOpen_interior.measure_pos volume hint).ne'
      (measure_mono_null (interior_subset.trans ?_) hnull)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨θ, rfl⟩ := hCS hy
    exact ⟨θ, ⟨Set.mem_univ _, hcrit θ⟩, rfl⟩
  · -- lower bound: the slice through `θ₀`
    rw [← Set.image_univ]
    exact le_dim_image_img hdef hH isOpen_univ (Set.mem_univ θ₀) h0.ge

/-- **Lemma A.24 (ii):** almost every point is mapped outside a definable set of smaller
dimension. -/
theorem ae_notMem_of_dim_lt {H : (Fin p → ℝ) → Fin n → ℝ}
    (hdef : ∀ j, M.DefFunOn Set.univ fun θ => H θ j) (hH : AnalyticOnNhd ℝ H Set.univ)
    {ρ : ℕ} {θ₀ : Fin p → ℝ}
    (h0 : Module.finrank ℝ (LinearMap.range (fderiv ℝ H θ₀).toLinearMap) = ρ)
    (hρ : ∀ θ, Module.finrank ℝ (LinearMap.range (fderiv ℝ H θ).toLinearMap) ≤ ρ)
    {C : Set (Fin n → ℝ)} (hC : M.Def n C) (hdim : M.dim C < ((ρ : ℕ∞) : WithBot ℕ∞)) :
    ∀ᵐ θ, H θ ∉ C := by
  -- the set `S` of the points that are mapped into `C` is definable
  have hS : M.Def p {θ | θ ∈ Set.univ ∧ H θ ∈ C} := preimage (univ p) hdef hC
  have hnull : volume {θ | θ ∈ Set.univ ∧ H θ ∈ C} = 0 := by
    by_contra hne
    -- if it is not a null set, it has an interior point
    have h1 : ((p : ℕ∞) : WithBot ℕ∞) ≤ M.dim {θ | θ ∈ Set.univ ∧ H θ ∈ C} :=
      not_lt.1 fun h => hne ((volume_eq_zero_iff_dim_lt hS).2 h)
    have h2 : M.dim (Set.univ : Set (Fin p → ℝ)) = ((p : ℕ∞) : WithBot ℕ∞) :=
      (dim_eq_iff_interior_nonempty (univ p)).2 (by rw [interior_univ]; exact Set.univ_nonempty)
    have hint := (dim_eq_iff_interior_nonempty hS).1
      (le_antisymm ((dim_mono (Set.subset_univ _)).trans h2.le) h1)
    -- so the interior has a point of rank `ρ`, and its image has at least the dimension `ρ`
    obtain ⟨θ₁, hθ₁, hr⟩ := (Measure.dense_of_ae
      (ae_rank_eq_of_analytic hH h0 hρ)).inter_open_nonempty _ isOpen_interior hint
    have h3 := le_dim_image_img hdef hH isOpen_interior hθ₁ (ge_of_eq hr)
    refine absurd (h3.trans (dim_mono ?_)) (not_le.2 hdim)
    rintro _ ⟨θ, hθ, rfl⟩
    exact (interior_subset hθ).2
  rw [ae_iff]
  simpa only [not_not, Set.mem_univ, true_and] using hnull

end OMinimalStructure

/-! ### Remark A.25: without definability the closure can gain dimension -/

/-- The curve `β ↦ (sin β, sin √2 β)` comes arbitrarily close to every point of the square. -/
theorem closure_range_sin_sqrt_two :
    closure (Set.range fun β : ℝ => (Real.sin β, Real.sin (Real.sqrt 2 * β)))
      = Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · -- the square is closed
    refine closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc)
    rintro _ ⟨β, rfl⟩
    exact ⟨Real.sin_mem_Icc _, Real.sin_mem_Icc _⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    -- `x = sin s`; the points `(x, sin (√2 s + 2 π r))` with `r = √2 k + m` are on the curve
    set s := Real.arcsin x
    have hs : Real.sin s = x := Real.sin_arcsin hx.1 hx.2
    let Φ : ℝ → ℝ × ℝ := fun r => (x, Real.sin (Real.sqrt 2 * s + 2 * Real.pi * r))
    have hΦ : Continuous Φ := by fun_prop
    have hd : Dense (AddSubgroup.closure {Real.sqrt 2, 1} : Set ℝ) :=
      dense_addSubgroupClosure_pair_iff.2 (by rw [div_one]; exact irrational_sqrt_two)
    have hmaps : Set.MapsTo Φ (AddSubgroup.closure {Real.sqrt 2, 1} : Set ℝ)
        (Set.range fun β : ℝ => (Real.sin β, Real.sin (Real.sqrt 2 * β))) := by
      intro r hr
      obtain ⟨k, m, rfl⟩ := AddSubgroup.mem_closure_pair.1 hr
      refine ⟨s + k * (2 * Real.pi), Prod.ext ?_ ?_⟩
      · exact (Real.sin_add_int_mul_two_pi s k).trans hs
      · show Real.sin (Real.sqrt 2 * (s + k * (2 * Real.pi)))
          = Real.sin (Real.sqrt 2 * s + 2 * Real.pi * (k • Real.sqrt 2 + m • (1 : ℝ)))
        rw [← Real.sin_add_int_mul_two_pi (Real.sqrt 2 * (s + k * (2 * Real.pi))) m]
        congr 1
        simp only [zsmul_eq_mul]
        ring
    -- the numbers `√2 k + m` are dense, and `Φ` is continuous
    have h := map_mem_closure hΦ
      (hd ((Real.arcsin y - Real.sqrt 2 * s) / (2 * Real.pi))) hmaps
    have h2 : Real.sqrt 2 * s + 2 * Real.pi *
        ((Real.arcsin y - Real.sqrt 2 * s) / (2 * Real.pi)) = Real.arcsin y := by
      have := Real.pi_ne_zero
      field_simp
      ring
    simpa only [Φ, h2, Real.sin_arcsin hy.1 hy.2] using h

/-- The curve itself has measure zero in the plane. -/
theorem volume_range_sin_sqrt_two :
    volume (Set.range fun β : ℝ => (Real.sin β, Real.sin (Real.sqrt 2 * β))) = 0 := by
  -- the image of a differentiable curve has Hausdorff dimension at most `1`
  have hc : Differentiable ℝ fun β : ℝ => (Real.sin β, Real.sin (Real.sqrt 2 * β)) := by
    fun_prop
  have h1 := hc.dimH_range_le
  rw [Module.finrank_self] at h1
  refine measure_zero_of_dimH_lt (d := 2) ?_ (h1.trans_lt ?_)
  · rw [← hausdorffMeasure_prod_real]
    exact Measure.AbsolutelyContinuous.rfl
  · exact_mod_cast Nat.one_lt_two

/-- `tanh` is continuous. -/
private theorem continuous_tanh_img : Continuous Real.tanh := by
  have h : Real.tanh = fun z => Real.sinh z / Real.cosh z := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun z => (Real.cosh_pos z).ne'

/-- `tanh` tends to `1` at `+∞`. -/
private theorem tendsto_tanh_atTop_img : Tendsto Real.tanh atTop (𝓝 1) := by
  -- `tanh x = (1 - e^{-2x}) / (1 + e^{-2x})`
  have h : Real.tanh = fun x => (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
    funext x
    have h1 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h3 := Real.exp_pos x
    have h4 := Real.exp_pos (-x)
    rw [Real.tanh_eq, h1, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (2 * Real.exp (-x)) * h2
  have he : Tendsto (fun x : ℝ => Real.exp (-(2 * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
  have h1 := (he.const_sub 1).div (he.const_add 1) (by norm_num)
  rw [sub_zero, add_zero, div_one] at h1
  rw [h]
  exact h1

/-- `tanh` tends to `-1` at `-∞`. -/
private theorem tendsto_tanh_atBot_img : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have h := (tendsto_tanh_atTop_img.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun x => ?_
  rw [Function.comp_apply, Real.tanh_neg, neg_neg]

/-- With `tanh` in place of the sine the closure adds only the two points `(1, 1)` and
`(-1, -1)`. -/
theorem closure_range_tanh_sqrt_two :
    closure (Set.range fun β : ℝ => (Real.tanh β, Real.tanh (Real.sqrt 2 * β)))
      = (Set.range fun β : ℝ => (Real.tanh β, Real.tanh (Real.sqrt 2 * β)))
        ∪ {(1, 1), (-1, -1)} := by
  set f : ℝ → ℝ × ℝ := fun β => (Real.tanh β, Real.tanh (Real.sqrt 2 * β)) with hf
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hfc : Continuous f :=
    continuous_tanh_img.prodMk (continuous_tanh_img.comp (continuous_const.mul continuous_id))
  -- the two limits
  have htop : Tendsto f atTop (𝓝 (1, 1)) :=
    tendsto_tanh_atTop_img.prodMk_nhds
      (tendsto_tanh_atTop_img.comp (tendsto_id.const_mul_atTop h2))
  have hbot : Tendsto f atBot (𝓝 (-1, -1)) :=
    tendsto_tanh_atBot_img.prodMk_nhds
      (tendsto_tanh_atBot_img.comp (tendsto_id.const_mul_atBot h2))
  refine Set.Subset.antisymm ?_ (Set.union_subset subset_closure ?_)
  · -- a point of the closure is the limit of `f` along an ultrafilter `u` on the line
    intro z hz
    obtain ⟨g, hg, hgz⟩ := mem_closure_iff_ultrafilter.1 hz
    rw [← Set.image_univ] at hg
    set u := Ultrafilter.ofComapInfPrincipal hg with hu
    have huz : Tendsto f u (𝓝 z) := by
      have h3 : u.map f = g := Ultrafilter.ofComapInfPrincipal_eq_of_map hg
      rw [Tendsto, ← Ultrafilter.coe_map, h3]
      exact hgz
    by_cases hK : (u : Filter ℝ) ≤ cocompact ℝ
    · -- `u` tends to `+∞` or to `-∞`
      rw [cocompact_eq_atBot_atTop, Ultrafilter.le_sup_iff] at hK
      rcases hK with h | h
      · exact Or.inr (Or.inr (tendsto_nhds_unique huz (hbot.mono_left h)))
      · exact Or.inr (Or.inl (tendsto_nhds_unique huz (htop.mono_left h)))
    · -- `u` contains a compact set, so it converges to a point `b`
      obtain ⟨K, hKc, hKu⟩ : ∃ K : Set ℝ, IsCompact K ∧ Kᶜ ∉ u := by
        by_contra hcon
        push Not at hcon
        refine hK fun s hs => ?_
        obtain ⟨K, hKc, hKs⟩ := mem_cocompact.1 hs
        exact mem_of_superset (hcon K hKc) hKs
      obtain ⟨b, -, hb⟩ := hKc.ultrafilter_le_nhds' u (Ultrafilter.compl_notMem_iff.1 hKu)
      exact Or.inl ⟨b, tendsto_nhds_unique ((hfc.tendsto b).mono_left hb) huz⟩
  · rintro z (rfl | rfl)
    · exact mem_closure_of_tendsto htop (Eventually.of_forall fun β => ⟨β, rfl⟩)
    · exact mem_closure_of_tendsto hbot (Eventually.of_forall fun β => ⟨β, rfl⟩)

end Skips
