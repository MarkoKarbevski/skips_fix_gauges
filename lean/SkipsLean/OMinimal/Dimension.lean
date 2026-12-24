import SkipsLean.OMinimal.Cells

/-!
# The dimension of a definable set

L. van den Dries, *Tame Topology and O-minimal Structures*, Chapter 4, (1.1), (1.3) and (1.5);
Definition A.22 of the skips paper.

The dimension of a definable set is the largest number of bands in the type of a cell that it
contains, and `⊥` for the empty set. The closure of a definable set is in `OMinimal/Frontier.lean`.
-/

namespace Skips

open MeasureTheory

namespace OMinimalStructure

variable (M : OMinimalStructure) {k m : ℕ}

/-- The dimension of a cell of type `i`: the number of its bands. -/
def cellDim (i : Fin k → Bool) : ℕ := (Finset.univ.filter fun j => i j = true).card

/-- **The dimension** of a subset of `ℝ^k`: the largest dimension of a cell that it contains, and
`⊥` for a set that contains no cell (a definable set contains no cell only if it is empty). -/
noncomputable def dim (S : Set (Fin k → ℝ)) : WithBot ℕ∞ :=
  ⨆ (i : Fin k → Bool) (_ : ∃ C, M.IsCell k i C ∧ C ⊆ S), ((cellDim i : ℕ∞) : WithBot ℕ∞)

variable {M}

/-! ### Cells: the graph coordinates, measurability, null cells -/

/-- Two points of a cell with the same coordinates at the bands are equal. -/
private theorem cell_ext_omd {i : Fin k → Bool} {C : Set (Fin k → ℝ)} (hC : M.IsCell k i C) :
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

private theorem measurable_init_omd :
    Measurable fun (x : Fin (k + 1) → ℝ) (j : Fin k) => x j.castSucc :=
  Measurable.of_eval fun j => measurable_pi_apply (Fin.castSucc j)

/-- The points `x` with `x' ∈ C` that satisfy a measurable relation between the last coordinate
and `f x'`, for `f` continuous on `C`. -/
private theorem measurableSet_rel_omd {C : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → ℝ}
    (hC : MeasurableSet C) (hf : ContinuousOn f C) {R : Set (ℝ × ℝ)} (hR : MeasurableSet R) :
    MeasurableSet {x : Fin (k + 1) → ℝ | (fun j : Fin k => x j.castSucc) ∈ C ∧
      (x (Fin.last k), f fun j : Fin k => x j.castSucc) ∈ R} := by
  classical
  have hg : Measurable (C.piecewise f fun _ => 0) := hf.measurable_piecewise continuousOn_const hC
  have h1 : Measurable fun x : Fin (k + 1) → ℝ =>
      (x (Fin.last k), C.piecewise f (fun _ => 0) fun j : Fin k => x j.castSucc) :=
    (measurable_pi_apply _).prodMk (hg.comp measurable_init_omd)
  convert (measurable_init_omd hC).inter (h1 hR) using 1
  ext x
  refine and_congr_right fun hx => ?_
  have h2 : C.piecewise f (fun _ => 0) (fun j : Fin k => x j.castSucc) =
    f fun j : Fin k => x j.castSucc := Set.piecewise_eq_of_mem _ _ _ hx
  rw [Set.mem_preimage, h2]

private theorem cell_measurableSet_omd {i : Fin k → Bool} {C : Set (Fin k → ℝ)}
    (hC : M.IsCell k i C) : MeasurableSet C := by
  induction hC with
  | point => exact MeasurableSet.univ
  | graph hC hf hfc ih =>
    exact measurableSet_rel_omd ih hfc (R := {p | p.1 = p.2})
      (measurableSet_eq_fun measurable_fst measurable_snd)
  | @band k i C l u hC hl hu hlu ih =>
    have h1 : MeasurableSet {x : Fin (k + 1) → ℝ | (fun j : Fin k => x j.castSucc) ∈ C ∧
        ∀ f ∈ l, (f fun j : Fin k => x j.castSucc) < x (Fin.last k)} := by
      rcases l with _ | f
      · convert measurable_init_omd ih using 1
        ext x
        simp
      · simpa using measurableSet_rel_omd ih (hl f rfl).2 (R := {p | p.2 < p.1})
          (measurableSet_lt measurable_snd measurable_fst)
    have h2 : MeasurableSet {x : Fin (k + 1) → ℝ | (fun j : Fin k => x j.castSucc) ∈ C ∧
        ∀ g ∈ u, x (Fin.last k) < g fun j : Fin k => x j.castSucc} := by
      rcases u with _ | f
      · convert measurable_init_omd ih using 1
        ext x
        simp
      · simpa using measurableSet_rel_omd ih (hu f rfl).2 (R := {p | p.1 < p.2})
          (measurableSet_lt measurable_fst measurable_snd)
    convert h1.inter h2 using 1
    ext x
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

/-- A cell with a graph coordinate `j` is null: it meets every line in the direction `j` in at most
one point. -/
private theorem cell_null_omd {i : Fin k → Bool} {C : Set (Fin k → ℝ)} (hC : M.IsCell k i C)
    {j : Fin k} (hj : i j = false) : volume C = 0 := by
  obtain _ | k := k
  · exact j.elim0
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) j
  have he : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) j
  have hm : MeasurableSet (e.symm ⁻¹' C) := e.symm.measurable (cell_measurableSet_omd hC)
  have hes : ∀ p : ℝ × (Fin k → ℝ), e.symm p = Fin.insertNth (α := fun _ => ℝ) j p.1 p.2 :=
    fun _ => rfl
  have h1 : volume C = volume (e.symm ⁻¹' C) := by
    rw [← he.measure_preimage hm.nullMeasurableSet, ← Set.preimage_comp]
    congr 1
    ext x
    simp
  rw [h1, Measure.volume_eq_prod, Measure.prod_apply_symm hm, lintegral_eq_zero_iff']
  · refine Filter.Eventually.of_forall fun y => ?_
    refine Set.Subsingleton.measure_zero (fun s hs t ht => ?_) _
    have h2 := cell_ext_omd hC _ hs _ ht fun l hl => by
      have hlj : l ≠ j := fun h => by rw [h, hj] at hl; exact absurd hl (by decide)
      obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
      rw [hes, hes, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    have h3 := congrFun h2 j
    rwa [hes, hes, Fin.insertNth_apply_same, Fin.insertNth_apply_same] at h3
  · exact (measurable_measure_prodMk_right hm).aemeasurable

/-- A definable set without interior points is null. -/
private theorem null_of_interior_omd {S : Set (Fin k → ℝ)} (hS : M.Def k S)
    (h : ¬(_root_.interior S).Nonempty) : volume S = 0 := by
  obtain ⟨𝒟, hfin, hcell, rfl⟩ := exists_cells hS
  rw [Set.sUnion_eq_biUnion, measure_biUnion_null_iff hfin.countable]
  intro C hC
  obtain ⟨i, hi⟩ := hcell C hC
  by_cases hall : ∀ j, i j = true
  · exact absurd (hi.nonempty.mono (interior_maximal (Set.subset_sUnion_of_mem hC)
      (hi.isOpen_iff.2 hall))) h
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    exact cell_null_omd hi (j := j) (by simpa using hj)

/-- If finitely many definable sets cover a set with an interior point, one of them has an interior
point. -/
private theorem exists_interior_omd {ι : Type*} (s : Finset ι) {A : ι → Set (Fin k → ℝ)}
    (hA : ∀ i ∈ s, M.Def k (A i)) {U : Set (Fin k → ℝ)} (hU : (_root_.interior U).Nonempty)
    (hcov : U ⊆ ⋃ i ∈ s, A i) : ∃ i ∈ s, (_root_.interior (A i)).Nonempty := by
  by_contra hcon
  push Not at hcon
  have h0 : volume (⋃ i ∈ s, A i) = 0 := by
    refine (measure_biUnion_null_iff s.countable_toSet).2 ?_
    exact fun i hi => null_of_interior_omd (hA i hi)
      (by rw [hcon i hi]; exact Set.not_nonempty_empty)
  exact (isOpen_interior.measure_pos volume hU).ne'
    (measure_mono_null (interior_subset.trans hcov) h0)

/-! ### Injective definable maps keep the interior -/

/-- A definable function is continuous near some point of every definable open set. -/
private theorem exists_continuousOn_one_omd {U : Set (Fin k → ℝ)} {g : (Fin k → ℝ) → ℝ}
    (hU : IsOpen U) (hne : U.Nonempty) (hg : M.DefFunOn U g) :
    ∃ U' ⊆ U, IsOpen U' ∧ U'.Nonempty ∧ M.Def k U' ∧ ContinuousOn g U' := by
  obtain ⟨𝒟, h𝒟, hpart, hcont⟩ := exists_isDecomposition_continuousOn hg
  -- a decomposition is finite, its members are definable, and it covers `ℝ^k`
  obtain ⟨hfin, hdef, hcov⟩ : 𝒟.Finite ∧ (∀ C ∈ 𝒟, M.Def k C) ∧ ⋃₀ 𝒟 = Set.univ := by
    obtain _ | k := k
    · obtain rfl : 𝒟 = {Set.univ} := h𝒟
      refine ⟨Set.finite_singleton _, fun C hC => ?_, Set.sUnion_singleton _⟩
      rw [Set.mem_singleton_iff.1 hC]
      exact M.univ 0
    · exact ⟨h𝒟.1, fun C hC => (h𝒟.2.1 C hC).elim fun i hi => hi.definable, h𝒟.2.2.2.1⟩
  -- the members in `U` cover `U`, so one of them has an interior point
  obtain ⟨C, hC, hCi⟩ := exists_interior_omd (ι := Set (Fin k → ℝ))
    (hfin.subset (Set.sep_subset 𝒟 fun C => C ⊆ U)).toFinset (A := fun C => C)
    (fun C hC => hdef C ((Set.Finite.mem_toFinset _).1 hC).1) (U := U)
    (by rwa [hU.interior_eq]) fun x hx => by
      obtain ⟨C, hC, hxC⟩ : x ∈ ⋃₀ 𝒟 := by rw [hcov]; trivial
      refine Set.mem_iUnion₂.2 ⟨C, (Set.Finite.mem_toFinset _).2 ⟨hC, ?_⟩, hxC⟩
      exact (hpart C hC).resolve_right fun h => Set.disjoint_left.1 h hxC hx
  obtain ⟨hC𝒟, hCU⟩ := (Set.Finite.mem_toFinset _).1 hC
  exact ⟨_root_.interior C, interior_subset.trans hCU, isOpen_interior, hCi,
    interior (hdef C hC𝒟), (hcont C hC𝒟 hCU).mono interior_subset⟩

/-- The same for finitely many functions. -/
private theorem exists_continuousOn_omd {U : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → Fin m → ℝ}
    (hU : IsOpen U) (hne : U.Nonempty) (hUd : M.Def k U)
    (hf : ∀ j, M.DefFunOn U fun x => f x j) :
    ∃ U' ⊆ U, IsOpen U' ∧ U'.Nonempty ∧ M.Def k U' ∧ ContinuousOn f U' := by
  have key : ∀ s : Finset (Fin m), ∃ U' ⊆ U, IsOpen U' ∧ U'.Nonempty ∧ M.Def k U' ∧
      ∀ j ∈ s, ContinuousOn (fun x => f x j) U' := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨U, subset_rfl, hU, hne, hUd, fun j hj => absurd hj (Finset.notMem_empty j)⟩
    | insert j s _ ih =>
      obtain ⟨V, hVU, hVo, hVne, hVd, hVc⟩ := ih
      obtain ⟨W, hWV, hWo, hWne, hWd, hWc⟩ :=
        exists_continuousOn_one_omd hVo hVne ((hf j).mono hVd hVU)
      refine ⟨W, hWV.trans hVU, hWo, hWne, hWd, fun l hl => ?_⟩
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact hWc
      · exact (hVc l hl).mono hWV
  obtain ⟨V, hVU, hVo, hVne, hVd, hVc⟩ := key Finset.univ
  exact ⟨V, hVU, hVo, hVne, hVd, continuousOn_pi.2 fun j => hVc j (Finset.mem_univ j)⟩

private theorem continuous_snoc_right_omd (x : Fin k → ℝ) :
    Continuous fun t : ℝ => (Fin.snoc (α := fun _ => ℝ) x t : Fin (k + 1) → ℝ) :=
  continuous_pi fun j => Fin.lastCases (by simpa using continuous_id')
    (fun j => by simpa using continuous_const) j

private theorem continuous_snoc_left_omd (t : ℝ) :
    Continuous fun x : Fin k → ℝ => (Fin.snoc (α := fun _ => ℝ) x t : Fin (k + 1) → ℝ) :=
  continuous_pi fun j => Fin.lastCases (by simpa using continuous_const)
    (fun j => by simpa using continuous_apply j) j

/-- The entries of `x ↦ (v x, g x)` are definable. -/
private theorem defFunOn_snoc_omd {A : Set (Fin k → ℝ)} {v : (Fin k → ℝ) → Fin m → ℝ}
    {g : (Fin k → ℝ) → ℝ} (hv : ∀ j, M.DefFunOn A fun x => v x j) (hg : M.DefFunOn A g)
    (j : Fin (m + 1)) : M.DefFunOn A fun x => Fin.snoc (α := fun _ => ℝ) (v x) (g x) j := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simpa only [Fin.snoc_last] using hg
  · simpa only [Fin.snoc_castSucc] using hv j

/-- **An injective definable map from an open set of `ℝ^n` to `ℝ^n` has an image with an interior
point** (Chapter 4, (1.2)). -/
private theorem interior_image_omd (n : ℕ) : ∀ {U : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → Fin n → ℝ}, IsOpen U → U.Nonempty → M.Def n U →
    (∀ j, M.DefFunOn U fun x => f x j) → Set.InjOn f U →
    (_root_.interior (f '' U)).Nonempty := by
  induction n with
  | zero =>
    intro U f hU hne _ _ _
    have h : f '' U = Set.univ := Set.eq_univ_of_forall fun y =>
      hne.elim fun x hx => ⟨x, hx, Subsingleton.elim _ _⟩
    rw [h, interior_univ]
    exact Set.univ_nonempty
  | succ n ih =>
    intro U f hU hne hUd hf hinj
    by_contra hcon
    -- the image is a finite union of cells, none of them open
    obtain ⟨𝒟, hfin, hcell, hun⟩ := exists_cells (image hUd hf)
    -- the preimage of one of the cells has an interior point
    obtain ⟨C, hC, hCi⟩ := exists_interior_omd hfin.toFinset
      (A := fun C => {x | x ∈ U ∧ f x ∈ C})
      (fun C hC => preimage hUd hf ((hcell C (hfin.mem_toFinset.1 hC)).elim
        fun i hi => hi.definable)) (U := U) (by rwa [hU.interior_eq]) fun x hx => by
        obtain ⟨C, hC, hxC⟩ : f x ∈ ⋃₀ 𝒟 := hun ▸ Set.mem_image_of_mem f hx
        exact Set.mem_iUnion₂.2 ⟨C, hfin.mem_toFinset.2 hC, hx, hxC⟩
    have hC𝒟 := hfin.mem_toFinset.1 hC
    obtain ⟨i, hi⟩ := hcell C hC𝒟
    obtain ⟨j, hj⟩ : ∃ j, i j = false := by
      by_contra hall
      push Not at hall
      refine hcon (hi.nonempty.mono (interior_maximal (hun ▸ Set.subset_sUnion_of_mem hC𝒟)
        (hi.isOpen_iff.2 fun j => by simpa using hall j)))
    -- without its graph coordinate `j` the map is still injective; it is continuous on an open `V`
    set V₀ := _root_.interior {x | x ∈ U ∧ f x ∈ C} with hV₀
    have hV₀U : V₀ ⊆ {x | x ∈ U ∧ f x ∈ C} := interior_subset
    have hV₀d : M.Def (n + 1) V₀ := interior (preimage hUd hf hi.definable)
    obtain ⟨V, hVV₀, hVo, ⟨p, hp⟩, hVd, hVc⟩ := exists_continuousOn_omd (M := M)
      (f := fun x l => f x (j.succAbove l)) isOpen_interior hCi hV₀d
      fun l => (hf (j.succAbove l)).mono hV₀d fun x hx => (hV₀U hx).1
    have hginj : Set.InjOn (fun x l => f x (j.succAbove l)) V := by
      intro x hx y hy hxy
      have hx' := hV₀U (hVV₀ hx)
      have hy' := hV₀U (hVV₀ hy)
      refine hinj hx'.1 hy'.1 (cell_ext_omd hi _ hx'.2 _ hy'.2 fun l hl => ?_)
      have hlj : l ≠ j := fun h => by rw [h, hj] at hl; exact absurd hl (by decide)
      obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hlj
      exact congrFun hxy l'
    set g : (Fin (n + 1) → ℝ) → Fin n → ℝ := fun x l => f x (j.succAbove l) with hg
    have hgd : ∀ l, M.DefFunOn V fun x => g x l := fun l =>
      (hf (j.succAbove l)).mono hVd fun x hx => (hV₀U (hVV₀ hx)).1
    -- the slice of `V` at the last coordinate `t₀` of `p`
    obtain ⟨x₀, t₀, rfl⟩ : ∃ (x₀ : Fin n → ℝ) (t₀ : ℝ),
        p = Fin.snoc (α := fun _ => ℝ) x₀ t₀ :=
      ⟨fun l => p l.castSucc, p (Fin.last n), (Fin.snoc_init_self p).symm⟩
    set W : Set (Fin n → ℝ) := {x | Fin.snoc (α := fun _ => ℝ) x t₀ ∈ V} with hW
    have hWo : IsOpen W := hVo.preimage (continuous_snoc_left_omd t₀)
    have hsn : ∀ {A : Set (Fin n → ℝ)}, M.Def n A → ∀ l, M.DefFunOn A fun x =>
        Fin.snoc (α := fun _ => ℝ) x t₀ l := fun hA =>
      defFunOn_snoc_omd (v := fun x => x) (fun l => DefFunOn.coord hA l) (DefFunOn.const hA t₀)
    have hWd : M.Def n W := by
      simpa using preimage (M.univ n) (hsn (M.univ n)) hVd
    -- induction: the image of the slice has an interior point `g (x₁, t₀)`
    obtain ⟨b, hb⟩ := ih (f := fun x => g (Fin.snoc (α := fun _ => ℝ) x t₀)) hWo ⟨x₀, hp⟩ hWd
      (fun l => (hgd l).comp (hsn hWd) hWd fun x hx => hx) fun x hx y hy hxy =>
        Fin.snoc_injective2 (α := fun _ => ℝ) (hginj hx hy hxy) |>.1
    obtain ⟨x₁, hx₁, rfl⟩ := interior_subset hb
    -- for `t` near `t₀` the point `g (x₁, t)` is in the image of the slice
    have hcs := (continuous_snoc_right_omd x₁).continuousAt (x := t₀)
    have h1 : ∀ᶠ t in nhds t₀, Fin.snoc (α := fun _ => ℝ) x₁ t ∈ V :=
      hcs.eventually (hVo.mem_nhds hx₁)
    have h2 : ∀ᶠ t in nhds t₀, g (Fin.snoc (α := fun _ => ℝ) x₁ t) ∈
        (fun x => g (Fin.snoc (α := fun _ => ℝ) x t₀)) '' W := by
      have h3 : ContinuousAt g (Fin.snoc (α := fun _ => ℝ) x₁ t₀) :=
        hVc.continuousAt (hVo.mem_nhds hx₁)
      exact (ContinuousAt.comp (f := fun t => (Fin.snoc (α := fun _ => ℝ) x₁ t : Fin (n + 1) → ℝ))
        h3 hcs).eventually (mem_interior_iff_mem_nhds.1 hb)
    obtain ⟨t, ht, htne⟩ : ∃ t, (Fin.snoc (α := fun _ => ℝ) x₁ t ∈ V ∧
        g (Fin.snoc (α := fun _ => ℝ) x₁ t) ∈
          (fun x => g (Fin.snoc (α := fun _ => ℝ) x t₀)) '' W) ∧ t ≠ t₀ :=
      (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := ({t₀}ᶜ : Set ℝ)))).exists
    obtain ⟨htV, y, hy, hyt⟩ := ht
    exact htne (Fin.snoc_injective2 (α := fun _ => ℝ) (hginj hy htV hyt)).2.symm

/-- There is no injective definable map from an open set of `ℝ^d` to `ℝ^e` with `e < d`. -/
private theorem le_of_injOn_omd {d e : ℕ} {U : Set (Fin d → ℝ)} {f : (Fin d → ℝ) → Fin e → ℝ}
    (hU : IsOpen U) (hne : U.Nonempty) (hUd : M.Def d U)
    (hf : ∀ j, M.DefFunOn U fun x => f x j) (hinj : Set.InjOn f U) : d ≤ e := by
  by_contra hlt
  push Not at hlt
  -- fill up with zeros
  let F : (Fin d → ℝ) → Fin d → ℝ := fun x j => if h : (j : ℕ) < e then f x ⟨j, h⟩ else 0
  have hF : ∀ j, M.DefFunOn U fun x => F x j := by
    intro j
    by_cases h : (j : ℕ) < e
    · simpa only [F, h, dite_true] using hf ⟨j, h⟩
    · simpa only [F, h, dite_false] using DefFunOn.const hUd 0
  have hFinj : Set.InjOn F U := by
    intro x hx y hy hxy
    refine hinj hx hy (funext fun l => ?_)
    have h := congrFun hxy ⟨l, l.2.trans hlt⟩
    simpa [F] using h
  obtain ⟨b, hb⟩ := interior_image_omd d hU hne hUd hF hFinj
  -- the image is in the null set `x_e = 0`
  have h0 : volume (F '' U) = 0 := by
    refine measure_mono_null (t := (Function.eval (⟨e, hlt⟩ : Fin d)) ⁻¹' {(0 : ℝ)}) ?_ ?_
    · rintro _ ⟨x, _, rfl⟩
      simp [F]
    · exact Measure.pi_hyperplane _ _ _
  exact (isOpen_interior.measure_pos volume ⟨b, hb⟩).ne' (measure_mono_null interior_subset h0)

/-! ### Charts: injective definable maps from open sets -/

/-- `S` contains the image of a nonempty open definable set of `ℝ^d` under an injective definable
map. -/
private def HasChart_omd (M : OMinimalStructure) (S : Set (Fin k → ℝ)) (d : ℕ) : Prop :=
  ∃ (U : Set (Fin d → ℝ)) (φ : (Fin d → ℝ) → Fin k → ℝ), IsOpen U ∧ U.Nonempty ∧ M.Def d U ∧
    (∀ j, M.DefFunOn U fun u => φ u j) ∧ Set.InjOn φ U ∧ ∀ u ∈ U, φ u ∈ S

private theorem cellDim_snoc_omd (i : Fin k → Bool) :
    cellDim (Fin.snoc (α := fun _ => Bool) i false) = cellDim i ∧
      cellDim (Fin.snoc (α := fun _ => Bool) i true) = cellDim i + 1 := by
  unfold cellDim
  simp only [Finset.card_filter]
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  exact ⟨rfl, rfl⟩

/-- The fiber of a band over a point is open and not empty. -/
private theorem band_fiber_omd {C : Set (Fin k → ℝ)} {l u : Option ((Fin k → ℝ) → ℝ)}
    (hlu : ∀ f ∈ l, ∀ g ∈ u, ∀ x ∈ C, f x < g x) {x : Fin k → ℝ} (hx : x ∈ C) :
    IsOpen {t : ℝ | (∀ f ∈ l, f x < t) ∧ ∀ g ∈ u, t < g x} ∧
      {t : ℝ | (∀ f ∈ l, f x < t) ∧ ∀ g ∈ u, t < g x}.Nonempty := by
  rcases l with _ | f <;> rcases u with _ | g
  · simp
  · refine ⟨?_, g x - 1, by simp⟩
    simpa using isOpen_gt' (g x)
  · refine ⟨?_, f x + 1, by simp⟩
    simpa using isOpen_lt' (f x)
  · obtain ⟨t, h1, h2⟩ := exists_between (hlu f rfl g rfl x hx)
    refine ⟨?_, t, by simp [h1, h2]⟩
    convert (isOpen_lt' (f x)).inter (isOpen_gt' (g x)) using 1
    ext t
    simp

private theorem continuous_init_omd :
    Continuous fun (x : Fin (k + 1) → ℝ) (j : Fin k) => x j.castSucc :=
  continuous_pi fun j => continuous_apply (Fin.castSucc j)

/-- The points over a definable open `U` above, or below, the graph of a continuous definable
function form a definable open set. -/
private theorem half_band_omd {U : Set (Fin k → ℝ)} {h : (Fin k → ℝ) → ℝ} (hU : IsOpen U)
    (hUd : M.Def k U) (hh : M.DefFunOn U h) (hc : ContinuousOn h U) :
    (IsOpen {z : Fin (k + 1) → ℝ | (fun j : Fin k => z j.castSucc) ∈ U ∧
        (h fun j : Fin k => z j.castSucc) < z (Fin.last k)} ∧
      M.Def (k + 1) {z : Fin (k + 1) → ℝ | (fun j : Fin k => z j.castSucc) ∈ U ∧
        (h fun j : Fin k => z j.castSucc) < z (Fin.last k)}) ∧
    (IsOpen {z : Fin (k + 1) → ℝ | (fun j : Fin k => z j.castSucc) ∈ U ∧
        z (Fin.last k) < h fun j : Fin k => z j.castSucc} ∧
      M.Def (k + 1) {z : Fin (k + 1) → ℝ | (fun j : Fin k => z j.castSucc) ∈ U ∧
        z (Fin.last k) < h fun j : Fin k => z j.castSucc}) := by
  set A : Set (Fin (k + 1) → ℝ) := {z | (fun j : Fin k => z j.castSucc) ∈ U} with hA
  have hAo : IsOpen A := hU.preimage continuous_init_omd
  have hAd : M.Def (k + 1) A := M.prod_right hUd
  have hfd : M.DefFunOn A fun z => h fun j : Fin k => z j.castSucc :=
    hh.comp (fun j => DefFunOn.coord hAd j.castSucc) hAd fun z hz => hz
  have hfc : ContinuousOn (fun z : Fin (k + 1) → ℝ => h fun j : Fin k => z j.castSucc) A :=
    hc.comp continuous_init_omd.continuousOn fun z hz => hz
  have hld := DefFunOn.coord hAd (Fin.last k)
  have hlc : ContinuousOn (fun z : Fin (k + 1) → ℝ => z (Fin.last k)) A :=
    (continuous_apply _).continuousOn
  exact ⟨⟨(hfc.prodMk hlc).isOpen_inter_preimage hAo (isOpen_lt continuous_fst continuous_snd),
      hfd.setOf_lt hld⟩,
    ⟨(hlc.prodMk hfc).isOpen_inter_preimage hAo (isOpen_lt continuous_fst continuous_snd),
      hld.setOf_lt hfd⟩⟩

/-- A cell of type `i` is parametrized by an open set of `ℝ^(cellDim i)`. -/
private theorem cell_chart_omd {i : Fin k → Bool} {C : Set (Fin k → ℝ)} (hC : M.IsCell k i C) :
    ∃ (U : Set (Fin (cellDim i) → ℝ)) (φ : (Fin (cellDim i) → ℝ) → Fin k → ℝ),
      IsOpen U ∧ U.Nonempty ∧ M.Def (cellDim i) U ∧ (∀ j, M.DefFunOn U fun u => φ u j) ∧
        ContinuousOn φ U ∧ Set.InjOn φ U ∧ ∀ u ∈ U, φ u ∈ C := by
  induction hC with
  | point =>
    refine ⟨Set.univ, fun _ => fun j => j.elim0, isOpen_univ, Set.univ_nonempty, M.univ _,
      fun j => j.elim0, continuousOn_const, fun x _ y _ _ => ?_, fun _ _ => trivial⟩
    have : IsEmpty (Fin (cellDim fun i : Fin 0 => (i.elim0 : Bool))) := by
      simp only [cellDim, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty]
      exact Fin.isEmpty
    exact Subsingleton.elim _ _
  | @graph k i C f hC hf hfc ih =>
    obtain ⟨U, φ, hUo, hne, hUd, hφ, hφc, hinj, hmem⟩ := ih
    rw [(cellDim_snoc_omd i).1]
    refine ⟨U, fun u => Fin.snoc (α := fun _ => ℝ) (φ u) (f (φ u)), hUo, hne, hUd,
      defFunOn_snoc_omd hφ (hf.comp hφ hUd hmem), ?_, ?_, ?_⟩
    · refine continuousOn_pi.2 fun j => Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.snoc_last]
        exact hfc.comp hφc hmem
      · simpa only [Fin.snoc_castSucc] using continuousOn_pi.1 hφc j
    · exact fun x hx y hy hxy => hinj hx hy (Fin.snoc_injective2 (α := fun _ => ℝ) hxy).1
    · intro u hu
      simp only [Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last]
      exact ⟨hmem u hu, trivial⟩
  | @band k i C l u hC hl hu hlu ih =>
    obtain ⟨U, φ, hUo, ⟨u₀, hu₀⟩, hUd, hφ, hφc, hinj, hmem⟩ := ih
    rw [(cellDim_snoc_omd i).2]
    set V : Set (Fin (cellDim i + 1) → ℝ) := {z | (fun j : Fin (cellDim i) => z j.castSucc) ∈ U ∧
      (∀ f ∈ l, (f (φ fun j : Fin (cellDim i) => z j.castSucc)) < z (Fin.last _)) ∧
      ∀ g ∈ u, z (Fin.last _) < g (φ fun j : Fin (cellDim i) => z j.castSucc)} with hV
    have hA : IsOpen {z : Fin (cellDim i + 1) → ℝ | (fun j : Fin (cellDim i) => z j.castSucc) ∈ U} ∧
        M.Def (cellDim i + 1) {z | (fun j : Fin (cellDim i) => z j.castSucc) ∈ U} :=
      ⟨hUo.preimage continuous_init_omd, M.prod_right hUd⟩
    have h1 : IsOpen {z : Fin (cellDim i + 1) → ℝ | (fun j : Fin (cellDim i) => z j.castSucc) ∈ U ∧
          ∀ f ∈ l, (f (φ fun j : Fin (cellDim i) => z j.castSucc)) < z (Fin.last _)} ∧
        M.Def (cellDim i + 1) {z | (fun j : Fin (cellDim i) => z j.castSucc) ∈ U ∧
          ∀ f ∈ l, (f (φ fun j : Fin (cellDim i) => z j.castSucc)) < z (Fin.last _)} := by
      rcases l with _ | f
      · simpa using hA
      · simpa using (half_band_omd hUo hUd ((hl f rfl).1.comp hφ hUd hmem)
          ((hl f rfl).2.comp hφc hmem)).1
    have h2 : IsOpen {z : Fin (cellDim i + 1) → ℝ | (fun j : Fin (cellDim i) => z j.castSucc) ∈ U ∧
          ∀ g ∈ u, z (Fin.last _) < g (φ fun j : Fin (cellDim i) => z j.castSucc)} ∧
        M.Def (cellDim i + 1) {z | (fun j : Fin (cellDim i) => z j.castSucc) ∈ U ∧
          ∀ g ∈ u, z (Fin.last _) < g (φ fun j : Fin (cellDim i) => z j.castSucc)} := by
      rcases u with _ | f
      · simpa using hA
      · simpa using (half_band_omd hUo hUd ((hu f rfl).1.comp hφ hUd hmem)
          ((hu f rfl).2.comp hφc hmem)).2
    have hV12 : V = {z | (fun j : Fin (cellDim i) => z j.castSucc) ∈ U ∧
          ∀ f ∈ l, (f (φ fun j : Fin (cellDim i) => z j.castSucc)) < z (Fin.last _)} ∩
        {z | (fun j : Fin (cellDim i) => z j.castSucc) ∈ U ∧
          ∀ g ∈ u, z (Fin.last _) < g (φ fun j : Fin (cellDim i) => z j.castSucc)} := by
      ext z
      exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
    have hVd : M.Def (cellDim i + 1) V := hV12 ▸ inter h1.2 h2.2
    refine ⟨V, fun z => Fin.snoc (α := fun _ => ℝ) (φ fun j => z j.castSucc) (z (Fin.last _)),
      hV12 ▸ h1.1.inter h2.1, ?_, hVd, defFunOn_snoc_omd (fun j => ?_) (DefFunOn.coord hVd _),
      ?_, ?_, ?_⟩
    · obtain ⟨t, ht⟩ := (band_fiber_omd hlu (hmem u₀ hu₀)).2
      refine ⟨Fin.snoc (α := fun _ => ℝ) u₀ t, ?_⟩
      rw [hV, Set.mem_ofPred_eq]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact ⟨hu₀, ht⟩
    · exact (hφ j).comp (fun j => DefFunOn.coord hVd j.castSucc) hVd fun z hz => hz.1
    · refine continuousOn_pi.2 fun j => Fin.lastCases ?_ (fun j => ?_) j
      · simpa only [Fin.snoc_last] using (continuous_apply _).continuousOn
      · simp only [Fin.snoc_castSucc]
        exact (continuousOn_pi.1 hφc j).comp continuous_init_omd.continuousOn
          fun z (hz : z ∈ V) => hz.1
    · intro x hx y hy hxy
      obtain ⟨h1, h2⟩ := Fin.snoc_injective2 (α := fun _ => ℝ) hxy
      have h3 := hinj hx.1 hy.1 h1
      funext j
      exact Fin.lastCases h2 (fun j => congrFun h3 j) j
    · intro z hz
      simp only [Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last]
      exact ⟨hmem _ hz.1, hz.2⟩

private theorem hasChart_of_cell_omd {i : Fin k → Bool} {C S : Set (Fin k → ℝ)}
    (hC : M.IsCell k i C) (hCS : C ⊆ S) : HasChart_omd M S (cellDim i) := by
  obtain ⟨U, φ, hUo, hne, hUd, hφ, _, hinj, hmem⟩ := cell_chart_omd hC
  exact ⟨U, φ, hUo, hne, hUd, hφ, hinj, fun u hu => hCS (hmem u hu)⟩

/-- A chart of a finite union gives a chart of the same dimension of one of the sets. -/
private theorem hasChart_biUnion_omd {ι : Type*} (s : Finset ι) {A : ι → Set (Fin k → ℝ)}
    (hA : ∀ i ∈ s, M.Def k (A i)) {S : Set (Fin k → ℝ)} (hS : S ⊆ ⋃ i ∈ s, A i) {d : ℕ}
    (h : HasChart_omd M S d) : ∃ i ∈ s, HasChart_omd M (A i) d := by
  obtain ⟨U, φ, hUo, hne, hUd, hφ, hinj, hmem⟩ := h
  obtain ⟨i, hi, hint⟩ := exists_interior_omd s (A := fun i => {u | u ∈ U ∧ φ u ∈ A i})
    (fun i hi => preimage hUd hφ (hA i hi)) (U := U) (by rwa [hUo.interior_eq]) fun u hu => by
      obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.1 (hS (hmem u hu))
      exact Set.mem_iUnion₂.2 ⟨i, hi, hu, h⟩
  have hsub : _root_.interior {u | u ∈ U ∧ φ u ∈ A i} ⊆ {u | u ∈ U ∧ φ u ∈ A i} := interior_subset
  have hd : M.Def d (_root_.interior {u | u ∈ U ∧ φ u ∈ A i}) :=
    interior (preimage hUd hφ (hA i hi))
  exact ⟨i, hi, _, φ, isOpen_interior, hint, hd,
    fun j => (hφ j).mono hd fun u hu => (hsub hu).1,
    hinj.mono fun u hu => (hsub hu).1, fun u hu => (hsub hu).2⟩

/-- A chart in a cell of type `i` has dimension at most `cellDim i`. -/
private theorem le_cellDim_omd {i : Fin k → Bool} {C : Set (Fin k → ℝ)} (hC : M.IsCell k i C)
    {d : ℕ} (h : HasChart_omd M C d) : d ≤ cellDim i := by
  obtain ⟨U, φ, hUo, hne, hUd, hφ, hinj, hmem⟩ := h
  let e := (Finset.univ.filter fun j => i j = true).orderEmbOfFin rfl
  refine le_of_injOn_omd (e := cellDim i) (f := fun u l => φ u (e l)) hUo hne hUd
    (fun l => hφ (e l)) fun x hx y hy hxy => hinj hx hy ?_
  refine cell_ext_omd hC _ (hmem x hx) _ (hmem y hy) fun j hj => ?_
  obtain ⟨l, rfl⟩ : j ∈ Set.range e := by
    rw [Finset.range_orderEmbOfFin]
    simpa using hj
  exact congrFun hxy l

/-! ### The dimension -/

private theorem coe_le_coe_omd {a b : ℕ} :
    ((a : ℕ∞) : WithBot ℕ∞) ≤ ((b : ℕ∞) : WithBot ℕ∞) ↔ a ≤ b := by
  rw [WithBot.coe_le_coe, Nat.cast_le]

private theorem cell_le_dim_omd {i : Fin k → Bool} {C S : Set (Fin k → ℝ)}
    (hC : M.IsCell k i C) (hCS : C ⊆ S) : ((cellDim i : ℕ∞) : WithBot ℕ∞) ≤ M.dim S :=
  le_iSup₂ (f := fun (i : Fin k → Bool) (_ : ∃ C, M.IsCell k i C ∧ C ⊆ S) =>
    ((cellDim i : ℕ∞) : WithBot ℕ∞)) i ⟨C, hC, hCS⟩

/-- A chart in a definable set has at most the dimension of the set. -/
private theorem hasChart_le_dim_omd {S : Set (Fin k → ℝ)} (hS : M.Def k S) {d : ℕ}
    (h : HasChart_omd M S d) : ((d : ℕ∞) : WithBot ℕ∞) ≤ M.dim S := by
  obtain ⟨𝒟, hfin, hcell, hun⟩ := exists_cells hS
  obtain ⟨C, hC, hCd⟩ := hasChart_biUnion_omd hfin.toFinset (A := fun C => C)
    (fun C hC => (hcell C (hfin.mem_toFinset.1 hC)).elim fun i hi => hi.definable) (S := S)
    (fun x hx => by
      obtain ⟨C, hC, hxC⟩ : x ∈ ⋃₀ 𝒟 := hun ▸ hx
      exact Set.mem_iUnion₂.2 ⟨C, hfin.mem_toFinset.2 hC, hxC⟩) h
  have hC𝒟 := hfin.mem_toFinset.1 hC
  obtain ⟨i, hi⟩ := hcell C hC𝒟
  exact (coe_le_coe_omd.2 (le_cellDim_omd hi hCd)).trans
    (cell_le_dim_omd hi (hun ▸ Set.subset_sUnion_of_mem hC𝒟))

/-- The dimension is bounded by `a` if the dimensions of all charts are. -/
private theorem dim_le_omd {S : Set (Fin k → ℝ)} {a : WithBot ℕ∞}
    (h : ∀ d : ℕ, HasChart_omd M S d → ((d : ℕ∞) : WithBot ℕ∞) ≤ a) : M.dim S ≤ a :=
  iSup₂_le fun _ hC => hC.elim fun _ hC => h _ (hasChart_of_cell_omd hC.1 hC.2)

/-- The largest dimension of a cell in a set is attained. -/
private theorem dim_cases_omd (S : Set (Fin k → ℝ)) :
    M.dim S = ⊥ ∨ ∃ i C, M.IsCell k i C ∧ C ⊆ S ∧ M.dim S = ((cellDim i : ℕ∞) : WithBot ℕ∞) := by
  by_cases hne : {i : Fin k → Bool | ∃ C, M.IsCell k i C ∧ C ⊆ S}.Nonempty
  · obtain ⟨i, ⟨C, hC, hCS⟩, hmax⟩ := Set.exists_max_image _ cellDim (Set.toFinite _) hne
    exact Or.inr ⟨i, C, hC, hCS, le_antisymm
      (iSup₂_le fun i' hi' => coe_le_coe_omd.2 (hmax i' hi')) (cell_le_dim_omd hC hCS)⟩
  · exact Or.inl (le_bot_iff.1 (iSup₂_le fun i hi => absurd ⟨i, hi⟩ hne))

private theorem cellDim_le_omd (i : Fin k → Bool) : cellDim i ≤ k :=
  (Finset.card_le_univ _).trans (Fintype.card_fin k).le

private theorem dim_le_nat_omd (S : Set (Fin k → ℝ)) : M.dim S ≤ ((k : ℕ∞) : WithBot ℕ∞) :=
  iSup₂_le fun i _ => coe_le_coe_omd.2 (cellDim_le_omd i)

theorem dim_mono {S S' : Set (Fin k → ℝ)} (h : S ⊆ S') : M.dim S ≤ M.dim S' :=
  iSup₂_le fun _ hC => hC.elim fun _ hC => cell_le_dim_omd hC.1 (hC.2.trans h)

theorem dim_eq_bot_iff {S : Set (Fin k → ℝ)} (hS : M.Def k S) : M.dim S = ⊥ ↔ S = ∅ := by
  constructor
  · intro h
    obtain ⟨𝒟, _, hcell, rfl⟩ := exists_cells hS
    refine Set.sUnion_eq_empty.2 fun C hC => ?_
    obtain ⟨i, hi⟩ := hcell C hC
    have h1 := cell_le_dim_omd hi (Set.subset_sUnion_of_mem hC)
    rw [h, le_bot_iff] at h1
    exact absurd h1 WithBot.coe_ne_bot
  · rintro rfl
    refine (dim_cases_omd ∅).resolve_right ?_
    rintro ⟨i, C, hC, hCS, _⟩
    exact Set.not_nonempty_empty (hC.nonempty.mono hCS)

/-- The dimension of a cell is the number of its bands. -/
theorem IsCell.dim_eq {i : Fin k → Bool} {C : Set (Fin k → ℝ)} (hC : M.IsCell k i C) :
    M.dim C = ((cellDim i : ℕ∞) : WithBot ℕ∞) :=
  le_antisymm (dim_le_omd fun _ hd => coe_le_coe_omd.2 (le_cellDim_omd hC hd))
    (cell_le_dim_omd hC subset_rfl)

/-- **The dimension of a union** (Chapter 4, (1.3) (iii)). -/
theorem dim_union {S S' : Set (Fin k → ℝ)} (hS : M.Def k S) (hS' : M.Def k S') :
    M.dim (S ∪ S') = max (M.dim S) (M.dim S') := by
  refine le_antisymm (dim_le_omd fun d hd => ?_)
    (max_le (dim_mono Set.subset_union_left) (dim_mono Set.subset_union_right))
  obtain ⟨b, -, hb⟩ := hasChart_biUnion_omd (Finset.univ : Finset Bool)
    (A := fun b => if b = true then S else S') (fun b _ => by cases b <;> simpa)
    (S := S ∪ S') (fun x hx => by
      rcases hx with hx | hx
      · exact Set.mem_iUnion₂.2 ⟨true, Finset.mem_univ _, by simpa using hx⟩
      · exact Set.mem_iUnion₂.2 ⟨false, Finset.mem_univ _, by simpa using hx⟩) hd
  cases b
  · exact le_max_of_le_right (hasChart_le_dim_omd hS' (by simpa using hb))
  · exact le_max_of_le_left (hasChart_le_dim_omd hS (by simpa using hb))

/-- **A definable bijection preserves the dimension** (Chapter 4, (1.3) (ii)). -/
theorem dim_image {S : Set (Fin k → ℝ)} {v : (Fin k → ℝ) → Fin m → ℝ} (hS : M.Def k S)
    (hv : ∀ j, M.DefFunOn S fun x => v x j) (hinj : Set.InjOn v S) :
    M.dim (v '' S) = M.dim S := by
  have hSv : M.Def m (v '' S) := image hS hv
  -- the entries of the inverse `w` are definable: the graph is the image of `x ↦ (v x, x_j)`
  let w : (Fin m → ℝ) → Fin k → ℝ := Function.invFunOn v S
  have hwv : ∀ x ∈ S, w (v x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hw : ∀ j, M.DefFunOn (v '' S) fun y => w y j := by
    intro j
    have h := image hS (defFunOn_snoc_omd hv (DefFunOn.coord hS j))
    unfold DefFunOn
    convert h using 1
    ext z
    constructor
    · rintro ⟨⟨x, hx, hxz⟩, hz⟩
      refine ⟨x, hx, ?_⟩
      funext l
      dsimp only
      refine Fin.lastCases ?_ (fun l => ?_) l
      · rw [Fin.snoc_last, hz, ← hxz]
        exact (congrFun (hwv x hx) j).symm
      · rw [Fin.snoc_castSucc, hxz]
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last]
      exact ⟨Set.mem_image_of_mem v hx, by rw [hwv x hx]⟩
  refine le_antisymm (dim_le_omd ?_) (dim_le_omd ?_)
  · -- the composition of a chart of the image with the inverse is a chart of `S`
    rintro d ⟨U, φ, hUo, hne, hUd, hφ, hφi, hmem⟩
    refine hasChart_le_dim_omd hS ⟨U, fun u => w (φ u), hUo, hne, hUd,
      fun j => (hw j).comp hφ hUd hmem, fun a ha b hb hab => hφi ha hb ?_, fun u hu => ?_⟩
    · obtain ⟨x, hx, hxa⟩ := hmem a ha
      obtain ⟨y, hy, hyb⟩ := hmem b hb
      simp only [← hxa, ← hyb, hwv x hx, hwv y hy] at hab
      rw [← hxa, ← hyb, hab]
    · obtain ⟨x, hx, hxu⟩ := hmem u hu
      simpa only [← hxu, hwv x hx] using hx
  · -- the composition of a chart of `S` with `v` is a chart of the image
    rintro d ⟨U, φ, hUo, hne, hUd, hφ, hφi, hmem⟩
    exact hasChart_le_dim_omd hSv ⟨U, fun u => v (φ u), hUo, hne, hUd,
      fun j => (hv j).comp hφ hUd hmem,
      fun a ha b hb hab => hφi ha hb (hinj (hmem a ha) (hmem b hb) hab),
      fun u hu => Set.mem_image_of_mem v (hmem u hu)⟩

/-- A definable subset of `ℝ^k` has dimension `k` exactly when it has an interior point. -/
theorem dim_eq_iff_interior_nonempty {S : Set (Fin k → ℝ)} (hS : M.Def k S) :
    M.dim S = ((k : ℕ∞) : WithBot ℕ∞) ↔ (_root_.interior S).Nonempty := by
  constructor
  · intro h
    rcases dim_cases_omd (M := M) S with h1 | ⟨i, C, hC, hCS, h1⟩
    · rw [h1] at h
      exact absurd h.symm WithBot.coe_ne_bot
    · -- a cell with `k` bands is open
      have hik : k ≤ cellDim i := coe_le_coe_omd.1 (h.symm.trans h1).le
      have hall : ∀ j, i j = true := by
        have h2 : (Finset.univ.filter fun j => i j = true) = Finset.univ :=
          Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _)
            ((Fintype.card_fin k).le.trans hik))
        intro j
        have h3 : j ∈ Finset.univ.filter fun j => i j = true := h2.symm ▸ Finset.mem_univ j
        exact (Finset.mem_filter.1 h3).2
      exact hC.nonempty.mono (interior_maximal hCS (hC.isOpen_iff.2 hall))
  · intro h
    have hd := interior hS
    exact le_antisymm (dim_le_nat_omd S) (hasChart_le_dim_omd hS
      ⟨_, fun x => x, isOpen_interior, h, hd, fun j => DefFunOn.coord hd j,
        fun x _ y _ hxy => hxy, fun x hx => interior_subset hx⟩)

/-- A cell of `ℝ^(k+1)` lies over a cell `B`: it is a graph or a band. -/
private theorem cell_succ_omd {i : Fin (k + 1) → Bool} {C : Set (Fin (k + 1) → ℝ)}
    (hC : M.IsCell (k + 1) i C) :
    ∃ i' : Fin k → Bool, M.IsCell k i' ((fun x (j : Fin k) => x j.castSucc) '' C) ∧
      ((cellDim i = cellDim i' ∧
          ∀ x, {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ C}.Subsingleton) ∨
        (cellDim i = cellDim i' + 1 ∧ ∀ x ∈ (fun x (j : Fin k) => x j.castSucc) '' C,
          (_root_.interior {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ C}).Nonempty)) := by
  cases hC with
  | @graph k i B f hB hf hfc =>
    refine ⟨i, ?_, Or.inl ⟨(cellDim_snoc_omd i).1, fun x s hs t ht => ?_⟩⟩
    · convert hB
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz.1
      · intro hx
        refine ⟨Fin.snoc (α := fun _ => ℝ) x (f x), ?_, ?_⟩
        · simp only [Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last]
          exact ⟨hx, trivial⟩
        · simp only [Fin.snoc_castSucc]
    · simp only [Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last] at hs ht
      rw [hs.2, ht.2]
  | @band k i B l u hB hl hu hlu =>
    have hfib : ∀ x ∈ B, {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈
        {x : Fin (k + 1) → ℝ | (fun j : Fin k => x j.castSucc) ∈ B ∧
          (∀ f ∈ l, (f fun j : Fin k => x j.castSucc) < x (Fin.last k)) ∧
          ∀ g ∈ u, x (Fin.last k) < g fun j : Fin k => x j.castSucc}} =
        {t : ℝ | (∀ f ∈ l, f x < t) ∧ ∀ g ∈ u, t < g x} := by
      intro x hx
      ext t
      simp only [Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last]
      exact and_iff_right hx
    refine ⟨i, ?_, Or.inr ⟨(cellDim_snoc_omd i).2, ?_⟩⟩
    · convert hB
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz.1
      · intro hx
        obtain ⟨t, ht⟩ := (band_fiber_omd hlu hx).2
        rw [← hfib x hx] at ht
        exact ⟨_, ht, by simp only [Fin.snoc_castSucc]⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨h1, h2⟩ := band_fiber_omd hlu hz.1
      rw [hfib _ hz.1, h1.interior_eq]
      exact h2

/-- The dimension of a set that is covered by finitely many definable sets is at most the dimension
of one of them, or `⊥`. -/
private theorem dim_le_of_cover_omd {ι : Type*} (s : Finset ι) {A : ι → Set (Fin k → ℝ)}
    (hA : ∀ i ∈ s, M.Def k (A i)) {S : Set (Fin k → ℝ)} (hS : S ⊆ ⋃ i ∈ s, A i) :
    M.dim S = ⊥ ∨ ∃ i ∈ s, M.dim S ≤ M.dim (A i) := by
  refine (dim_cases_omd S).imp_right ?_
  rintro ⟨i, C, hC, hCS, h⟩
  obtain ⟨l, hl, hlc⟩ := hasChart_biUnion_omd s hA hS (hasChart_of_cell_omd hC hCS)
  exact ⟨l, hl, h ▸ hasChart_le_dim_omd (hA l hl) hlc⟩

/-- **The dimension and the fibers** (Chapter 4, (1.5), for the fibers over the first `k`
coordinates): let `S₀` be the set of the points over which the fiber of `S` is finite and not empty,
and `S₁` the set of those over which it has an interior point. Then
`dim S = max (dim S₀) (dim S₁ + 1)`. -/
theorem dim_eq_max_fibers {S : Set (Fin (k + 1) → ℝ)} (hS : M.Def (k + 1) S) :
    M.dim S = max
      (M.dim {x : Fin k → ℝ | {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}.Finite ∧
        {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}.Nonempty})
      (M.dim {x : Fin k → ℝ | (_root_.interior
        {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}).Nonempty} + 1) := by
  classical
  set S₀ : Set (Fin k → ℝ) := {x | {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}.Finite ∧
    {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}.Nonempty} with hS₀
  set S₁ : Set (Fin k → ℝ) := {x | (_root_.interior
    {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}).Nonempty} with hS₁
  let π : (Fin (k + 1) → ℝ) → Fin k → ℝ := fun x j => x j.castSucc
  have hπs : ∀ (x : Fin k → ℝ) (t : ℝ), π (Fin.snoc (α := fun _ => ℝ) x t) = x := fun x t => by
    simp only [π, Fin.snoc_castSucc]
  -- `S` is the union of finitely many cells; the bands are those over which the fiber has an
  -- interior point
  obtain ⟨𝒟, hfin, hcell, hun⟩ := exists_cells hS
  let G : Finset (Set (Fin (k + 1) → ℝ)) := hfin.toFinset
  let B : Finset (Set (Fin (k + 1) → ℝ)) := G.filter fun C =>
    ∀ x ∈ π '' C, (_root_.interior {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ C}).Nonempty
  have hGS : ∀ C ∈ G, C ⊆ S := fun C hC =>
    hun ▸ Set.subset_sUnion_of_mem (hfin.mem_toFinset.1 hC)
  have hG : ∀ C ∈ G, ∃ i, M.IsCell (k + 1) i C := fun C hC => hcell C (hfin.mem_toFinset.1 hC)
  have hGd : ∀ C ∈ G, M.Def (k + 1) C := fun C hC => (hG C hC).elim fun i hi => hi.definable
  have hcov : ∀ x ∈ S, ∃ C ∈ G, x ∈ C := fun x hx => by
    obtain ⟨C, hC, hxC⟩ : x ∈ ⋃₀ 𝒟 := hun ▸ hx
    exact ⟨C, hfin.mem_toFinset.2 hC, hxC⟩
  have hπd : ∀ C ∈ G, M.Def k (π '' C) := fun C hC => M.proj (hGd C hC)
  have hBG : ∀ C ∈ B, C ∈ G := fun C hC => (Finset.mem_filter.1 hC).1
  -- over a point of no band the fiber is finite
  have hfib : ∀ x, (∀ C ∈ B, x ∉ π '' C) → {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}.Finite := by
    intro x hx
    refine (G.finite_toSet.biUnion (t := fun C => {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ C})
      fun C hC => ?_).subset fun t ht => ?_
    · obtain ⟨i, hi⟩ := hG C hC
      obtain ⟨i', _, ⟨_, h⟩ | ⟨_, h⟩⟩ := cell_succ_omd hi
      · exact (h x).finite
      · refine Set.Finite.subset Set.finite_empty fun t ht => ?_
        exact hx C (Finset.mem_filter.2 ⟨hC, h⟩) ⟨_, ht, hπs x t⟩
    · obtain ⟨C, hC, h⟩ := hcov _ ht
      exact Set.mem_biUnion hC h
  have hS₁B : S₁ = ⋃ C ∈ B, π '' C := by
    ext x
    constructor
    · rintro ⟨t, ht⟩
      by_contra hcon
      have h1 := hfib x fun C hC hxC => hcon (Set.mem_iUnion₂.2 ⟨C, hC, hxC⟩)
      exact (isOpen_interior.measure_pos volume ⟨t, ht⟩).ne'
        (measure_mono_null interior_subset (h1.measure_zero volume))
    · intro hx
      obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.1 hx
      exact ((Finset.mem_filter.1 hC).2 x hxC).mono
        (interior_mono fun t ht => hGS C (hBG C hC) ht)
  have hS₁d : M.Def k S₁ := hS₁B ▸ biUnion B fun C hC => hπd C (hBG C hC)
  -- the points with a finite fiber are the other points of the projection of `S`
  have hS₀e : S₀ = π '' S ∩ S₁ᶜ := by
    ext x
    constructor
    · rintro ⟨h1, t, ht⟩
      refine ⟨⟨_, ht, hπs x t⟩, fun ⟨s, hs⟩ => ?_⟩
      exact (isOpen_interior.measure_pos volume ⟨s, hs⟩).ne'
        (measure_mono_null interior_subset (h1.measure_zero volume))
    · rintro ⟨⟨z, hz, rfl⟩, h2⟩
      refine ⟨hfib _ fun C hC hxC => h2 (hS₁B ▸ Set.mem_iUnion₂.2 ⟨C, hC, hxC⟩), z (Fin.last k), ?_⟩
      have h3 : Fin.snoc (α := fun _ => ℝ) (π z) (z (Fin.last k)) = z := Fin.snoc_init_self z
      rwa [Set.mem_ofPred_eq, h3]
  have hS₀d : M.Def k S₀ := hS₀e ▸ inter (M.proj hS) (M.compl hS₁d)
  refine le_antisymm ?_ (max_le ?_ ?_)
  · -- `dim S` is the dimension of one of the cells
    rcases dim_le_of_cover_omd (M := M) G (A := fun C => C) hGd (S := S) fun x hx => by
      obtain ⟨C, hC, hxC⟩ := hcov x hx
      exact Set.mem_iUnion₂.2 ⟨C, hC, hxC⟩ with h | ⟨C, hC, h⟩
    · rw [h]; exact bot_le
    refine h.trans ?_
    obtain ⟨i, hi⟩ := hG C hC
    obtain ⟨i', hi', ⟨hd, _⟩ | ⟨hd, hb⟩⟩ := cell_succ_omd hi
    · -- a graph over `π(C)`, which is in `S₀ ∪ S₁`
      have h1 : π '' C ⊆ S₀ ∪ S₁ := by
        intro x hx
        by_cases h2 : x ∈ S₁
        · exact Or.inr h2
        · exact Or.inl (hS₀e ▸ ⟨Set.image_mono (hGS C hC) hx, h2⟩)
      have h2 : M.dim C ≤ max (M.dim S₀) (M.dim S₁) := by
        rw [hi.dim_eq, hd, ← hi'.dim_eq, ← dim_union hS₀d hS₁d]
        exact dim_mono h1
      exact h2.trans (max_le_max le_rfl (le_add_of_nonneg_right zero_le_one))
    · -- a band over `π(C)`, which is in `S₁`
      have h1 : π '' C ⊆ S₁ := by
        rw [hS₁B]
        exact Set.subset_biUnion_of_mem (u := fun C => π '' C)
          (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hC, hb⟩))
      refine le_max_of_le_right ?_
      have h2 : M.dim C = M.dim (π '' C) + 1 := by
        rw [hi.dim_eq, hd, hi'.dim_eq]
        push_cast
        rfl
      rw [h2]
      exact add_le_add_left (dim_mono h1) 1
  · -- `S₀` is in the projection of `S`, and a cell has at least the dimension of its projection
    rcases dim_le_of_cover_omd (M := M) G (A := fun C => π '' C) hπd (S := S₀) fun x hx => by
      rw [hS₀e] at hx
      obtain ⟨z, hz, rfl⟩ := hx.1
      obtain ⟨C, hC, hzC⟩ := hcov z hz
      exact Set.mem_iUnion₂.2 ⟨C, hC, z, hzC, rfl⟩ with h | ⟨C, hC, h⟩
    · rw [h]; exact bot_le
    refine h.trans (le_trans ?_ (dim_mono (hGS C hC)))
    obtain ⟨i, hi⟩ := hG C hC
    obtain ⟨i', hi', hd⟩ := cell_succ_omd hi
    rw [hi.dim_eq, hi'.dim_eq, coe_le_coe_omd]
    rcases hd with ⟨hd, _⟩ | ⟨hd, _⟩ <;> omega
  · -- `S₁` is covered by the projections of the bands
    rcases dim_le_of_cover_omd (M := M) B (A := fun C => π '' C) (fun C hC => hπd C (hBG C hC))
      hS₁B.subset with h | ⟨C, hC, h⟩
    · rw [h, WithBot.bot_add]; exact bot_le
    refine le_trans (add_le_add_left h 1) (le_trans ?_ (dim_mono (hGS C (hBG C hC))))
    obtain ⟨i, hi⟩ := hG C (hBG C hC)
    obtain ⟨i', hi', ⟨_, hs⟩ | ⟨hd, _⟩⟩ := cell_succ_omd hi
    · -- a graph is no band
      obtain ⟨z, hz⟩ := hi.nonempty
      obtain ⟨t, ht⟩ := (Finset.mem_filter.1 hC).2 (π z) ⟨z, hz, rfl⟩
      exact absurd (measure_mono_null interior_subset ((hs (π z)).measure_zero volume))
        (isOpen_interior.measure_pos volume ⟨t, ht⟩).ne'
    · rw [hi.dim_eq, hd, hi'.dim_eq]
      push_cast
      rfl

/-- A definable subset of `ℝ^k` has measure zero exactly when its dimension is less than `k`. -/
theorem volume_eq_zero_iff_dim_lt {S : Set (Fin k → ℝ)} (hS : M.Def k S) :
    volume S = 0 ↔ M.dim S < ((k : ℕ∞) : WithBot ℕ∞) := by
  rw [lt_iff_le_and_ne, and_iff_right (dim_le_nat_omd S), Ne, dim_eq_iff_interior_nonempty hS]
  refine ⟨fun h0 hne => ?_, null_of_interior_omd hS⟩
  exact (isOpen_interior.measure_pos volume hne).ne' (measure_mono_null interior_subset h0)

end OMinimalStructure

end Skips
