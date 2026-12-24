import SkipsLean.OMinimal.Structure

/-!
# The monotonicity theorem

L. van den Dries, *Tame Topology and O-minimal Structures*, Chapter 3, Theorem (1.2): for a
definable function on an interval there are finitely many points such that on every interval between
two neighbours the function is constant, or strictly monotone and continuous. Here the function is
defined on the whole of `ℝ`. A definable function on an interval is of this kind after an extension
by `0`.
-/

namespace Skips

namespace OMinimalStructure

section Helpers

open Set

/-! ### Step 1: finite unions of intervals and intervals that avoid finitely many points -/

/-- A finite union of intervals has a finite set `F` of points such that every open interval without
a point of `F` lies in the set or misses it. -/
private theorem exists_finset_om {A : Set ℝ} (hA : IsFiniteUnionOfIntervals A) :
    ∃ F : Finset ℝ, ∀ a b : ℝ, (∀ c ∈ F, c ∉ Ioo a b) →
      Ioo a b ⊆ A ∨ ∀ t ∈ Ioo a b, t ∉ A := by
  classical
  obtain ⟨n, I, hI, rfl⟩ := hA
  -- the end points of the intervals
  refine ⟨Finset.univ.image (fun j => sSup (I j)) ∪ Finset.univ.image (fun j => sInf (I j)),
    fun a b hF => ?_⟩
  by_cases h : ∃ t ∈ Ioo a b, t ∈ ⋃ j, I j
  · obtain ⟨t, ht, htI⟩ := h
    obtain ⟨j, hj⟩ := mem_iUnion.1 htI
    refine Or.inl fun s hs => mem_iUnion.2 ⟨j, ?_⟩
    by_contra hsj
    rcases lt_trichotomy s t with hst | hst | hst
    · -- `s < t`: the infimum of `I j` lies in `[s, t]`
      have hlow : ∀ z ∈ I j, s ≤ z := fun z hz => by
        by_contra hzs
        exact hsj ((hI j).out hz hj ⟨(not_le.1 hzs).le, hst.le⟩)
      refine hF (sInf (I j)) (by simp) ⟨?_, ?_⟩
      · exact lt_of_lt_of_le hs.1 (le_csInf ⟨t, hj⟩ hlow)
      · exact lt_of_le_of_lt (csInf_le ⟨s, hlow⟩ hj) ht.2
    · exact hsj (hst ▸ hj)
    · -- `t < s`: the supremum of `I j` lies in `[t, s]`
      have hup : ∀ z ∈ I j, z ≤ s := fun z hz => by
        by_contra hzs
        exact hsj ((hI j).out hj hz ⟨hst.le, (not_le.1 hzs).le⟩)
      refine hF (sSup (I j)) (by simp) ⟨?_, ?_⟩
      · exact lt_of_lt_of_le ht.1 (le_csSup ⟨s, hup⟩ hj)
      · exact lt_of_le_of_lt (csSup_le ⟨t, hj⟩ hup) hs.2
  · exact Or.inr fun t ht htA => h ⟨t, ht, htA⟩

/-- On the right of a point `t` there is an interval without a point of the finite set `F`. -/
private theorem exists_right_om (F : Finset ℝ) (t : ℝ) :
    ∃ u, t < u ∧ ∀ c ∈ F, c ∉ Ioo t u := by
  induction F using Finset.induction_on with
  | empty => exact ⟨t + 1, by linarith, by simp⟩
  | insert c F _ ih =>
    obtain ⟨u, hu, hF⟩ := ih
    by_cases hc : t < c
    · refine ⟨min u c, lt_min hu hc, fun x hx hxI => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact absurd (lt_min_iff.1 hxI.2).2 (lt_irrefl _)
      · exact hF x hx ⟨hxI.1, (lt_min_iff.1 hxI.2).1⟩
    · refine ⟨u, hu, fun x hx hxI => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hc hxI.1
      · exact hF x hx hxI

/-- On the left of a point `t` there is an interval without a point of the finite set `F`. -/
private theorem exists_left_om (F : Finset ℝ) (t : ℝ) :
    ∃ u, u < t ∧ ∀ c ∈ F, c ∉ Ioo u t := by
  induction F using Finset.induction_on with
  | empty => exact ⟨t - 1, by linarith, by simp⟩
  | insert c F _ ih =>
    obtain ⟨u, hu, hF⟩ := ih
    by_cases hc : c < t
    · refine ⟨max u c, max_lt hu hc, fun x hx hxI => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact absurd (max_lt_iff.1 hxI.1).2 (lt_irrefl _)
      · exact hF x hx ⟨(max_lt_iff.1 hxI.1).1, hxI.2⟩
    · refine ⟨u, hu, fun x hx hxI => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hc hxI.2
      · exact hF x hx hxI

/-! ### Step 2: the behaviour of `f` on the right and on the left of a point -/

/-- `P (f t) (f s)` for all `s > t` near `t`. -/
private def RightOm (P : ℝ → ℝ → Prop) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ u, t < u ∧ ∀ s, t < s → s < u → P (f t) (f s)

/-- `P (f s) (f t)` for all `s < t` near `t`. -/
private def LeftOm (P : ℝ → ℝ → Prop) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  ∃ u, u < t ∧ ∀ s, u < s → s < t → P (f s) (f t)

/-- Local to global: a transitive relation that holds on both sides of every point of an interval
between the values near the point and the value at the point holds on the whole interval. -/
private theorem local_to_global_om {P : ℝ → ℝ → Prop} (htr : ∀ x y z, P x y → P y z → P x z)
    {f : ℝ → ℝ} {a b : ℝ} (hR : ∀ t ∈ Ioo a b, RightOm P f t) (hL : ∀ t ∈ Ioo a b, LeftOm P f t)
    {x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y) : P (f x) (f y) := by
  -- the points up to which the relation with `f x` holds, and their supremum `c`
  let T : Set ℝ := {s | s ∈ Icc x y ∧ ∀ r, x < r → r ≤ s → P (f x) (f r)}
  have hxT : x ∈ T := ⟨⟨le_rfl, hxy.le⟩, fun r h1 h2 => absurd h1 (not_lt.2 h2)⟩
  have hbd : BddAbove T := ⟨y, fun s hs => hs.1.2⟩
  obtain ⟨c, hc⟩ : ∃ c, c = sSup T := ⟨_, rfl⟩
  have hxc : x ≤ c := hc ▸ le_csSup hbd hxT
  have hcy : c ≤ y := hc ▸ csSup_le ⟨x, hxT⟩ fun s hs => hs.1.2
  have hcI : c ∈ Ioo a b := ⟨hx.1.trans_le hxc, hcy.trans_lt hy.2⟩
  -- the supremum belongs to the set
  have hcT : ∀ r, x < r → r ≤ c → P (f x) (f r) := by
    intro r hxr hrc
    rcases hrc.lt_or_eq with hlt | rfl
    · obtain ⟨s, hsT, hrs⟩ := exists_lt_of_lt_csSup ⟨x, hxT⟩ (hc ▸ hlt)
      exact hsT.2 r hxr hrs.le
    · obtain ⟨u, hu, hul⟩ := hL r hcI
      obtain ⟨s, hsT, hrs⟩ := exists_lt_of_lt_csSup ⟨x, hxT⟩ (hc ▸ max_lt hu hxr)
      obtain ⟨hus, hxs⟩ := max_lt_iff.1 hrs
      have hsr : s ≤ r := hc ▸ le_csSup hbd hsT
      rcases hsr.lt_or_eq with hlt | rfl
      · exact htr _ _ _ (hsT.2 s hxs le_rfl) (hul s hus hlt)
      · exact hsT.2 s hxs le_rfl
  -- and it is `y`: otherwise the relation holds a little further
  rcases hcy.lt_or_eq with hlt | rfl
  · exfalso
    obtain ⟨u, hu, hur⟩ := hR c hcI
    obtain ⟨s, hcs, hs⟩ := exists_between (lt_min hu hlt)
    obtain ⟨hsu, hsy⟩ := lt_min_iff.1 hs
    have hsT : s ∈ T := by
      refine ⟨⟨hxc.trans hcs.le, hsy.le⟩, fun r hxr hrs => ?_⟩
      rcases le_or_gt r c with hrc | hrc
      · exact hcT r hxr hrc
      · have h1 := hur r hrc (hrs.trans_lt hsu)
        rcases hxc.lt_or_eq with hxc' | hxc'
        · exact htr _ _ _ (hcT c hxc' le_rfl) h1
        · exact hxc' ▸ h1
    exact absurd (hc ▸ le_csSup hbd hsT) (not_le.2 hcs)
  · exact hcT c hxy le_rfl

/-- A nonempty open interval is not countable (its length is not `0`). -/
private theorem not_countable_om {a b : ℝ} (hab : a < b) : ¬ (Ioo a b).Countable := by
  intro h
  have h1 := h.measure_zero MeasureTheory.volume
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
  linarith

/-- The points of strict local minimum (`P` is `<`) or maximum (`P` is `>`) of any function are
countably many, so they do not fill an interval. -/
private theorem not_extremum_om {P Q : ℝ → ℝ → Prop} (has : ∀ x y, P x y → P y x → False)
    (hQ : ∀ x y, Q x y → P y x) {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hR : ∀ t ∈ Ioo a b, RightOm P f t) (hL : ∀ t ∈ Ioo a b, LeftOm Q f t) : False := by
  -- every such point has an interval with rational ends on which it is the only one
  have key : ∀ t : Ioo a b, ∃ p : ℚ × ℚ, ((p.1 : ℝ) < t ∧ (t : ℝ) < p.2) ∧
      ∀ s : ℝ, (p.1 : ℝ) < s → s < p.2 → s ≠ t → P (f t) (f s) := by
    rintro ⟨t, ht⟩
    obtain ⟨u, hu, hur⟩ := hR t ht
    obtain ⟨v, hv, hvl⟩ := hL t ht
    obtain ⟨p, hvp, hpt⟩ := exists_rat_btwn hv
    obtain ⟨q, htq, hqu⟩ := exists_rat_btwn hu
    refine ⟨(p, q), ⟨hpt, htq⟩, fun s hps hsq hst => ?_⟩
    rcases lt_or_gt_of_ne hst with h | h
    · exact hQ _ _ (hvl s (hvp.trans hps) h)
    · exact hur s h (hsq.trans hqu)
  choose p hp hpu using key
  have hinj : Function.Injective p := by
    intro t t' h
    by_contra hne
    have hne' : (t : ℝ) ≠ t' := fun h' => hne (Subtype.ext h')
    refine has _ _ (hpu t t' ?_ ?_ hne'.symm) (hpu t' t ?_ ?_ hne')
    · rw [h]; exact (hp t').1
    · rw [h]; exact (hp t').2
    · rw [← h]; exact (hp t).1
    · rw [← h]; exact (hp t).2
  exact not_countable_om hab hinj.countable

/-- If `f` is constant on the right of every point of an interval, then on the left of a point the
relation `P` (`<` or `>`) is not possible. -/
private theorem not_right_eq_om {P : ℝ → ℝ → Prop} (hir : ∀ x, ¬ P x x) {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hR : ∀ t ∈ Ioo a b, RightOm (· = ·) f t) (hL : ∀ t ∈ Ioo a b, LeftOm P f t) :
    False := by
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hab
  obtain ⟨u, hu, hur⟩ := hR t ht
  obtain ⟨s, hts, hs⟩ := exists_between (lt_min hu ht.2)
  obtain ⟨hsu, hsb⟩ := lt_min_iff.1 hs
  obtain ⟨v, hv, hvl⟩ := hL s ⟨ht.1.trans hts, hsb⟩
  obtain ⟨r, hr, hrs⟩ := exists_between (max_lt hv hts)
  obtain ⟨hvr, htr⟩ := max_lt_iff.1 hr
  have h1 : f t = f r := hur r htr (hrs.trans hsu)
  have h2 : f t = f s := hur s hts hsu
  have h3 := hvl r hvr hrs
  rw [← h1, ← h2] at h3
  exact hir _ h3

/-- The mirror image of the last lemma. -/
private theorem not_left_eq_om {P : ℝ → ℝ → Prop} (hir : ∀ x, ¬ P x x) {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hR : ∀ t ∈ Ioo a b, RightOm P f t) (hL : ∀ t ∈ Ioo a b, LeftOm (· = ·) f t) :
    False := by
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hab
  obtain ⟨u, hu, hul⟩ := hL t ht
  obtain ⟨s, hs, hst⟩ := exists_between (max_lt hu ht.1)
  obtain ⟨hus, has⟩ := max_lt_iff.1 hs
  obtain ⟨v, hv, hvr⟩ := hR s ⟨has, hst.trans ht.2⟩
  obtain ⟨r, hsr, hr⟩ := exists_between (lt_min hv hst)
  obtain ⟨hrv, hrt⟩ := lt_min_iff.1 hr
  have h1 : f r = f t := hul r (hus.trans hsr) hrt
  have h2 : f s = f t := hul s hus hst
  have h3 := hvr r hsr hrv
  rw [h1, h2] at h3
  exact hir _ h3

/-! ### Step 3: definability -/

variable {M : OMinimalStructure} {f : ℝ → ℝ}

/-- `x ↦ f (x i)` is definable on `ℝ^k`. -/
private theorem defFun_coord_om (hf : M.DefFunOn (k := 1) Set.univ fun x => f (x 0)) {k : ℕ}
    (i : Fin k) : M.DefFunOn (k := k) Set.univ fun x => f (x i) :=
  DefFunOn.comp hf (v := fun (x : Fin k → ℝ) (_ : Fin 1) => x i)
    (fun _ => DefFunOn.coord (univ k) i) (univ k) fun _ _ => mem_univ _

private theorem def_lt_om {k : ℕ} {g h : (Fin k → ℝ) → ℝ} (hg : M.DefFunOn Set.univ g)
    (hh : M.DefFunOn Set.univ h) : M.Def k {x | g x < h x} := by
  have h1 := DefFunOn.setOf_lt hg hh
  simpa using h1

private theorem def_eq_om {k : ℕ} {g h : (Fin k → ℝ) → ℝ} (hg : M.DefFunOn Set.univ g)
    (hh : M.DefFunOn Set.univ h) : M.Def k {x | g x = h x} := by
  have h1 := DefFunOn.setOf_eq hg hh
  simpa using h1

private theorem def_imp_om {k : ℕ} {p q : (Fin k → ℝ) → Prop} (hp : M.Def k {x | p x})
    (hq : M.Def k {x | q x}) : M.Def k {x | p x → q x} := by
  have h1 := M.union (M.compl hp) hq
  have h2 : {x | p x → q x} = {x | p x}ᶜ ∪ {x | q x} := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    exact imp_iff_not_or
  rw [h2]
  exact h1

/-- A coordinate as a definable function. -/
private theorem coord_om {k : ℕ} (i : Fin k) : M.DefFunOn (k := k) Set.univ fun x => x i :=
  DefFunOn.coord (univ k) i

/-- The set of the points `t` with `P (f t) (f s)` for all `s > t` near `t` is definable. -/
private theorem def_right_om {P : ℝ → ℝ → Prop}
    (hP : M.Def 3 {x | P (f (x 0)) (f (x 2))}) : M.Def 1 {x | RightOm P f (x 0)} := by
  have h1 : M.Def 3 {x | x 0 < x 2 → x 2 < x 1 → P (f (x 0)) (f (x 2))} :=
    def_imp_om (def_lt_om (coord_om 0) (coord_om 2))
      (def_imp_om (def_lt_om (coord_om 2) (coord_om 1)) hP)
  have h2 : M.Def 2 {x | ∀ s, x 0 < s → s < x 1 → P (f (x 0)) (f s)} := forall_last h1
  exact exists_last (inter (def_lt_om (coord_om (0 : Fin 2)) (coord_om 1)) h2)

/-- The set of the points `t` with `P (f s) (f t)` for all `s < t` near `t` is definable. -/
private theorem def_left_om {P : ℝ → ℝ → Prop}
    (hP : M.Def 3 {x | P (f (x 2)) (f (x 0))}) : M.Def 1 {x | LeftOm P f (x 0)} := by
  have h1 : M.Def 3 {x | x 1 < x 2 → x 2 < x 0 → P (f (x 2)) (f (x 0))} :=
    def_imp_om (def_lt_om (coord_om 1) (coord_om 2))
      (def_imp_om (def_lt_om (coord_om 2) (coord_om 0)) hP)
  have h2 : M.Def 2 {x | ∀ s, x 1 < s → s < x 0 → P (f s) (f (x 0))} := forall_last h1
  exact exists_last (inter (def_lt_om (coord_om (1 : Fin 2)) (coord_om 0)) h2)

/-- The set of the points at which a definable function is continuous is definable. -/
private theorem def_continuousAt_om (hf : M.DefFunOn (k := 1) Set.univ fun x => f (x 0)) :
    M.Def 1 {x | ContinuousAt f (x 0)} := by
  have h0 : ∀ k, M.DefFunOn (k := k) Set.univ fun _ => (0 : ℝ) := fun k =>
    DefFunOn.const (univ k) 0
  -- the coordinates are `t, e, d, s`
  have h1 : M.Def 4 {x | x 0 - x 2 < x 3 → x 3 < x 0 + x 2 →
      f (x 0) - x 1 < f (x 3) ∧ f (x 3) < f (x 0) + x 1} := by
    have hfs := defFun_coord_om hf (3 : Fin 4)
    have hft := defFun_coord_om hf (0 : Fin 4)
    refine def_imp_om (def_lt_om ?_ (coord_om 3)) (def_imp_om (def_lt_om (coord_om 3)
      ((coord_om 0).add (coord_om 2))) (inter (def_lt_om ?_ hfs)
        (def_lt_om hfs (hft.add (coord_om 1)))))
    · exact ((coord_om 0).add (coord_om 2).neg).congr fun x _ => (sub_eq_add_neg _ _).symm
    · exact (hft.add (coord_om 1).neg).congr fun x _ => (sub_eq_add_neg _ _).symm
  have h2 : M.Def 3 {x | ∀ s, x 0 - x 2 < s → s < x 0 + x 2 →
      f (x 0) - x 1 < f s ∧ f s < f (x 0) + x 1} := forall_last h1
  have h3 : M.Def 2 {x | ∃ d, 0 < d ∧ ∀ s, x 0 - d < s → s < x 0 + d →
      f (x 0) - x 1 < f s ∧ f s < f (x 0) + x 1} :=
    exists_last (inter (def_lt_om (h0 3) (coord_om 2)) h2)
  have h4 : M.Def 1 {x | ∀ e, 0 < e → ∃ d, 0 < d ∧ ∀ s, x 0 - d < s → s < x 0 + d →
      f (x 0) - e < f s ∧ f s < f (x 0) + e} :=
    forall_last (def_imp_om (def_lt_om (h0 2) (coord_om 1)) h3)
  have h5 : {x : Fin 1 → ℝ | ContinuousAt f (x 0)} =
      {x | ∀ e, 0 < e → ∃ d, 0 < d ∧ ∀ s, x 0 - d < s → s < x 0 + d →
        f (x 0) - e < f s ∧ f s < f (x 0) + e} := by
    ext x
    simp only [mem_ofPred_eq, Metric.continuousAt_iff, Real.dist_eq, abs_lt]
    refine forall_congr' fun e => forall_congr' fun _ => exists_congr fun d =>
      and_congr_right fun _ => forall_congr' fun s => ?_
    constructor
    · intro h h1 h2
      have h3 := h ⟨by linarith, by linarith⟩
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    · intro h h1
      have h3 := h (by linarith [h1.1]) (by linarith [h1.2])
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  rw [h5]
  exact h4

/-! ### Step 4: the theorem -/

/-- On the right of every point the values of `f` are all larger than, all equal to, or all smaller
than the value at the point. -/
private theorem right_cases_om (hf : M.DefFunOn (k := 1) Set.univ fun x => f (x 0)) (t : ℝ) :
    RightOm (· < ·) f t ∨ RightOm (· = ·) f t ∨ RightOm (· > ·) f t := by
  classical
  have h0 := DefFunOn.const (univ 1) (M := M) (f t)
  obtain ⟨F₁, h₁⟩ := exists_finset_om ((M.tame {s | f t < f s}).1 (def_lt_om h0 hf))
  obtain ⟨F₂, h₂⟩ := exists_finset_om ((M.tame {s | f s < f t}).1 (def_lt_om hf h0))
  obtain ⟨u, hu, huF⟩ := exists_right_om (F₁ ∪ F₂) t
  rcases h₁ t u fun c hc => huF c (Finset.mem_union_left _ hc) with h | h
  · exact Or.inl ⟨u, hu, fun s h1 h2 => h ⟨h1, h2⟩⟩
  rcases h₂ t u fun c hc => huF c (Finset.mem_union_right _ hc) with h' | h'
  · exact Or.inr (Or.inr ⟨u, hu, fun s h1 h2 => h' ⟨h1, h2⟩⟩)
  · exact Or.inr (Or.inl ⟨u, hu, fun s h1 h2 =>
      le_antisymm (not_lt.1 (h' s ⟨h1, h2⟩)) (not_lt.1 (h s ⟨h1, h2⟩))⟩)

/-- On the left of every point the values of `f` are all smaller than, all equal to, or all larger
than the value at the point. -/
private theorem left_cases_om (hf : M.DefFunOn (k := 1) Set.univ fun x => f (x 0)) (t : ℝ) :
    LeftOm (· < ·) f t ∨ LeftOm (· = ·) f t ∨ LeftOm (· > ·) f t := by
  classical
  have h0 := DefFunOn.const (univ 1) (M := M) (f t)
  obtain ⟨F₁, h₁⟩ := exists_finset_om ((M.tame {s | f t < f s}).1 (def_lt_om h0 hf))
  obtain ⟨F₂, h₂⟩ := exists_finset_om ((M.tame {s | f s < f t}).1 (def_lt_om hf h0))
  obtain ⟨u, hu, huF⟩ := exists_left_om (F₁ ∪ F₂) t
  rcases h₁ u t fun c hc => huF c (Finset.mem_union_left _ hc) with h | h
  · exact Or.inr (Or.inr ⟨u, hu, fun s h1 h2 => h ⟨h1, h2⟩⟩)
  rcases h₂ u t fun c hc => huF c (Finset.mem_union_right _ hc) with h' | h'
  · exact Or.inl ⟨u, hu, fun s h1 h2 => h' ⟨h1, h2⟩⟩
  · exact Or.inr (Or.inl ⟨u, hu, fun s h1 h2 =>
      le_antisymm (not_lt.1 (h s ⟨h1, h2⟩)) (not_lt.1 (h' s ⟨h1, h2⟩))⟩)

/-- The finite set for the sets `{t | RightOm P f t}` and `{t | LeftOm P f t}` of one relation. -/
private theorem exists_finset_sides_om {P : ℝ → ℝ → Prop}
    (hR : M.Def 3 {x | P (f (x 0)) (f (x 2))}) (hL : M.Def 3 {x | P (f (x 2)) (f (x 0))}) :
    ∃ F : Finset ℝ, ∀ a b : ℝ, (∀ c ∈ F, c ∉ Ioo a b) →
      ((∃ t ∈ Ioo a b, RightOm P f t) → ∀ t ∈ Ioo a b, RightOm P f t) ∧
      ((∃ t ∈ Ioo a b, LeftOm P f t) → ∀ t ∈ Ioo a b, LeftOm P f t) := by
  classical
  obtain ⟨F₁, h₁⟩ := exists_finset_om ((M.tame {t | RightOm P f t}).1 (def_right_om hR))
  obtain ⟨F₂, h₂⟩ := exists_finset_om ((M.tame {t | LeftOm P f t}).1 (def_left_om hL))
  refine ⟨F₁ ∪ F₂, fun a b hF => ⟨?_, ?_⟩⟩
  · rintro ⟨t, ht, htR⟩
    rcases h₁ a b fun c hc => hF c (Finset.mem_union_left _ hc) with h | h
    · exact fun s hs => h hs
    · exact absurd htR (h t ht)
  · rintro ⟨t, ht, htL⟩
    rcases h₂ a b fun c hc => hF c (Finset.mem_union_right _ hc) with h | h
    · exact fun s hs => h hs
    · exact absurd htL (h t ht)

/-- The monotonicity theorem without the continuity. -/
private theorem monotone_pieces_om (hf : M.DefFunOn (k := 1) Set.univ fun x => f (x 0)) :
    ∃ F : Finset ℝ, ∀ a b : ℝ, (∀ c ∈ F, c ∉ Ioo a b) →
      (∃ c, ∀ t ∈ Ioo a b, f t = c) ∨ StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b) := by
  classical
  have h0 := defFun_coord_om hf (0 : Fin 3)
  have h2 := defFun_coord_om hf (2 : Fin 3)
  obtain ⟨F₁, h₁⟩ := exists_finset_sides_om (P := (· < ·)) (def_lt_om h0 h2) (def_lt_om h2 h0)
  obtain ⟨F₂, h₂⟩ := exists_finset_sides_om (P := (· = ·)) (def_eq_om h0 h2) (def_eq_om h2 h0)
  obtain ⟨F₃, h₃⟩ := exists_finset_sides_om (P := (· > ·)) (def_lt_om h2 h0) (def_lt_om h0 h2)
  refine ⟨F₁ ∪ F₂ ∪ F₃, fun a b hF => ?_⟩
  rcases le_or_gt b a with hba | hab
  · exact Or.inl ⟨0, fun t ht => absurd (ht.1.trans ht.2) (not_lt.2 hba)⟩
  obtain ⟨hR₁, hL₁⟩ := h₁ a b fun c hc => hF c (by simp [hc])
  obtain ⟨hR₂, hL₂⟩ := h₂ a b fun c hc => hF c (by simp [hc])
  obtain ⟨hR₃, hL₃⟩ := h₃ a b fun c hc => hF c (by simp [hc])
  -- the behaviour at one point of the interval is the behaviour at all its points
  obtain ⟨t, ht⟩ := nonempty_Ioo.2 hab
  rcases right_cases_om hf t with hr | hr | hr
  · have hR := hR₁ ⟨t, ht, hr⟩
    rcases left_cases_om hf t with hl | hl | hl
    · -- increasing at every point
      exact Or.inr (Or.inl fun x hx y hy hxy => local_to_global_om (P := (· < ·))
        (fun _ _ _ => lt_trans) hR (hL₁ ⟨t, ht, hl⟩) hx hy hxy)
    · exact (not_left_eq_om (fun x => lt_irrefl x) hab hR (hL₂ ⟨t, ht, hl⟩)).elim
    · -- a strict local minimum at every point
      exact (not_extremum_om (P := (· < ·)) (Q := (· > ·)) (fun _ _ => lt_asymm)
        (fun _ _ h => h) hab hR (hL₃ ⟨t, ht, hl⟩)).elim
  · have hR := hR₂ ⟨t, ht, hr⟩
    rcases left_cases_om hf t with hl | hl | hl
    · exact (not_right_eq_om (fun x => lt_irrefl x) hab hR (hL₁ ⟨t, ht, hl⟩)).elim
    · -- constant near every point
      have hL := hL₂ ⟨t, ht, hl⟩
      refine Or.inl ⟨f t, fun s hs => ?_⟩
      rcases lt_trichotomy s t with h | h | h
      · exact local_to_global_om (P := (· = ·)) (fun _ _ _ => Eq.trans) hR hL hs ht h
      · rw [h]
      · exact (local_to_global_om (P := (· = ·)) (fun _ _ _ => Eq.trans) hR hL ht hs h).symm
    · exact (not_right_eq_om (P := (· > ·)) (fun x => lt_irrefl x) hab hR
        (hL₃ ⟨t, ht, hl⟩)).elim
  · have hR := hR₃ ⟨t, ht, hr⟩
    rcases left_cases_om hf t with hl | hl | hl
    · -- a strict local maximum at every point
      exact (not_extremum_om (P := (· > ·)) (Q := (· < ·)) (fun _ _ h h' => lt_asymm h h')
        (fun _ _ h => h) hab hR (hL₁ ⟨t, ht, hl⟩)).elim
    · exact (not_left_eq_om (P := (· > ·)) (fun x => lt_irrefl x) hab hR
        (hL₂ ⟨t, ht, hl⟩)).elim
    · -- decreasing at every point
      exact Or.inr (Or.inr fun x hx y hy hxy => local_to_global_om (P := (· > ·))
        (fun _ _ _ h h' => lt_trans h' h) hR (hL₃ ⟨t, ht, hl⟩) hx hy hxy)

/-- A monotone or antitone function on a nonempty open interval is continuous at some point of it
(its discontinuities are countably many). -/
private theorem exists_continuousAt_om {a b : ℝ} (hab : a < b)
    (h : MonotoneOn f (Ioo a b) ∨ AntitoneOn f (Ioo a b)) : ∃ t ∈ Ioo a b, ContinuousAt f t := by
  by_contra hne
  have hcount : {x ∈ Ioo a b | ¬ContinuousWithinAt f (Ioo a b) x}.Countable :=
    h.elim (fun h => h.countable_not_continuousWithinAt) fun h => h.countable_not_continuousWithinAt
  refine not_countable_om hab (hcount.mono ?_)
  intro t ht
  exact ⟨ht, fun hc => hne ⟨t, ht, hc.continuousAt (Ioo_mem_nhds ht.1 ht.2)⟩⟩

end Helpers

/-- **The monotonicity theorem:** a definable function `f : ℝ → ℝ` has a finite set `F` of points
such that on every open interval that contains no point of `F` it is continuous, and constant or
strictly increasing or strictly decreasing. -/
theorem monotonicity (M : OMinimalStructure) {f : ℝ → ℝ}
    (hf : M.DefFunOn (k := 1) Set.univ fun x => f (x 0)) :
    ∃ F : Finset ℝ, ∀ a b : ℝ, (∀ c ∈ F, c ∉ Set.Ioo a b) →
      ContinuousOn f (Set.Ioo a b) ∧
        ((∃ c, ∀ t ∈ Set.Ioo a b, f t = c) ∨ StrictMonoOn f (Set.Ioo a b) ∨
          StrictAntiOn f (Set.Ioo a b)) := by
  classical
  -- `F₁` for the monotony, `F₂` for the set of the points of continuity
  obtain ⟨F₁, h₁⟩ := monotone_pieces_om hf
  obtain ⟨F₂, h₂⟩ := exists_finset_om ((M.tame {t | ContinuousAt f t}).1 (def_continuousAt_om hf))
  refine ⟨F₁ ∪ F₂, fun a b hF => ?_⟩
  have hmon := h₁ a b fun c hc => hF c (Finset.mem_union_left _ hc)
  refine ⟨?_, hmon⟩
  rcases h₂ a b fun c hc => hF c (Finset.mem_union_right _ hc) with h | h
  · exact fun t ht => (h ht).continuousWithinAt
  · -- no point of continuity: impossible for a monotone function on a nonempty interval
    rcases le_or_gt b a with hba | hab
    · exact fun t ht => absurd (ht.1.trans ht.2) (not_lt.2 hba)
    have hmon' : MonotoneOn f (Set.Ioo a b) ∨ AntitoneOn f (Set.Ioo a b) := by
      rcases hmon with ⟨c, hc⟩ | hs | hs
      · exact Or.inl fun x hx y hy _ => (hc x hx).le.trans (hc y hy).ge
      · exact Or.inl hs.monotoneOn
      · exact Or.inr hs.antitoneOn
    obtain ⟨t, ht, htc⟩ := exists_continuousAt_om hab hmon'
    exact absurd htc (h t ht)

/-- **One-sided limits:** a definable function `f : ℝ → ℝ` has at every point `a` a limit from the
right in `[-∞, ∞]`. -/
theorem exists_tendsto_nhdsGT (M : OMinimalStructure) {f : ℝ → ℝ}
    (hf : M.DefFunOn (k := 1) Set.univ fun x => f (x 0)) (a : ℝ) :
    ∃ l : EReal, Filter.Tendsto (fun t => (f t : EReal)) (nhdsWithin a (Set.Ioi a)) (nhds l) := by
  -- on some interval `(a, b)` the function is monotone or antitone, and `[-∞, ∞]` is complete
  obtain ⟨F, hF⟩ := monotonicity M hf
  obtain ⟨b, hab, hb⟩ := exists_right_om F a
  have hne : (Set.Ioo a b).Nonempty := Set.nonempty_Ioo.2 hab
  have hmon' : MonotoneOn f (Set.Ioo a b) ∨ AntitoneOn f (Set.Ioo a b) := by
    rcases (hF a b hb).2 with ⟨c, hc⟩ | hs | hs
    · exact Or.inl fun x hx y hy _ => (hc x hx).le.trans (hc y hy).ge
    · exact Or.inl hs.monotoneOn
    · exact Or.inr hs.antitoneOn
  rcases hmon' with h | h
  · have h' : MonotoneOn (fun t => (f t : EReal)) (Set.Ioo a b) := fun x hx y hy hxy =>
      EReal.coe_le_coe_iff.2 (h hx hy hxy)
    exact ⟨_, h'.tendsto_nhdsWithin_Ioo_right hne (OrderBot.bddBelow _)⟩
  · have h' : AntitoneOn (fun t => (f t : EReal)) (Set.Ioo a b) := fun x hx y hy hxy =>
      EReal.coe_le_coe_iff.2 (h hx hy hxy)
    exact ⟨_, h'.tendsto_nhdsWithin_Ioo_right hne (OrderTop.bddAbove _)⟩

end OMinimalStructure

end Skips
