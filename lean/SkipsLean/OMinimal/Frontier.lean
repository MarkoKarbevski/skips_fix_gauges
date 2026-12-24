import SkipsLean.OMinimal.Dimension
import SkipsLean.Literature.OMinimal

/-!
# The closure of a definable set

L. van den Dries, *Tame Topology and O-minimal Structures*, Chapter 4, (1.8); Lemma A.23 of the
skips paper.

The closure of a nonempty definable set adds only a set of smaller dimension, so a definable set of
measure zero has a closure of measure zero. This gives the property `ClosureNullOfNull`
(`Literature/OMinimal.lean`) for the image of every map with definable entries, which is what the
proof of Lemma A.26 (ii) of the skips paper uses.
-/

namespace Skips

open MeasureTheory

namespace OMinimalStructure

variable {M : OMinimalStructure} {k m : ℕ}

/-- The dimension of a subset of `ℝ^k` is at most `k`. -/
private theorem dim_le_omf (S : Set (Fin k → ℝ)) : M.dim S ≤ ((k : ℕ∞) : WithBot ℕ∞) := by
  refine iSup_le fun i => iSup_le fun _ => ?_
  have h : cellDim i ≤ k := (Finset.card_filter_le _ _).trans (by simp)
  exact_mod_cast h

/-- A definable set without interior points has measure zero. -/
private theorem volume_eq_zero_of_interior_omf {S : Set (Fin k → ℝ)} (hS : M.Def k S)
    (h : ¬ (_root_.interior S).Nonempty) : volume S = 0 :=
  (volume_eq_zero_iff_dim_lt hS).2
    (lt_of_le_of_ne (dim_le_omf S) fun he => h ((dim_eq_iff_interior_nonempty hS).1 he))

/-- A finite union of points and intervals is finite or has an interior point. -/
private theorem finite_or_interior_omf {A : Set ℝ} (hA : IsFiniteUnionOfIntervals A) :
    A.Finite ∨ (_root_.interior A).Nonempty := by
  obtain ⟨n, I, hI, rfl⟩ := hA
  by_cases h : ∀ j, (I j).Subsingleton
  · exact Or.inl (Set.finite_iUnion fun j => (h j).finite)
  · -- an interval with two points contains the open interval between them
    right
    push Not at h
    obtain ⟨j, hj⟩ := h
    obtain ⟨a, ha, b, hb, hab⟩ := hj.exists_lt
    refine (Set.nonempty_Ioo.2 hab).mono (interior_maximal ?_ isOpen_Ioo)
    exact (Set.Ioo_subset_Icc_self.trans ((hI j).out ha hb)).trans (Set.subset_iUnion I j)

/-- The points over which the fiber has an interior point form a definable set. -/
private theorem def_interior_fiber_omf {S : Set (Fin (k + 1) → ℝ)} (hS : M.Def (k + 1) S) :
    M.Def k {x : Fin k → ℝ | (_root_.interior
      {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}).Nonempty} := by
  -- `x_i < x_j` in any number of variables
  have hlt : ∀ {n : ℕ} (i j : Fin n), M.Def n {z | z i < z j} := by
    intro n i j
    have h := comap (M := M) ![i, j] M.lt
    exact h
  -- the coordinates `(x, a, b, t)` of `ℝ^(k+3)`; the fiber point is `(x, t)`
  let σ : Fin (k + 1) → Fin (k + 1 + 1 + 1) :=
    Fin.snoc (α := fun _ => Fin (k + 1 + 1 + 1)) (fun i => i.castSucc.castSucc.castSucc)
      (Fin.last _)
  let a : Fin (k + 1 + 1 + 1) := (Fin.last k).castSucc.castSucc
  let b : Fin (k + 1 + 1 + 1) := (Fin.last (k + 1)).castSucc
  have h1 : M.Def (k + 1 + 1 + 1) ({z | z a < z (Fin.last _)} ∩ {z | z (Fin.last _) < z b} ∩
      {z | (fun i => z (σ i)) ∈ S}ᶜ)ᶜ :=
    M.compl (inter (inter (hlt _ _) (hlt _ _)) (M.compl (comap σ hS)))
  have h2 := exists_last (exists_last (inter (hlt (Fin.last k).castSucc (Fin.last (k + 1)))
    (forall_last h1)))
  convert h2 using 1
  ext x
  have hσ : ∀ a' b' t : ℝ, (fun i => (Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ)
      (Fin.snoc (α := fun _ => ℝ) x a') b') t : Fin (k + 1 + 1 + 1) → ℝ) (σ i)) =
      Fin.snoc (α := fun _ => ℝ) x t := by
    intro a' b' t
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [σ]
    · simp [σ]
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, hσ, a, b, Fin.snoc_castSucc,
    Fin.snoc_last]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_interior t ht
    refine ⟨t - ε, t + ε, by linarith, fun s hs => ?_⟩
    refine hs.2 (interior_subset (s := {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}) (hb ?_))
    rw [Real.ball_eq_Ioo]
    exact hs.1
  · rintro ⟨a', b', hab, h⟩
    refine (Set.nonempty_Ioo.2 hab).mono (interior_maximal (fun t ht => ?_) isOpen_Ioo)
    by_contra hc
    exact h t ⟨ht, hc⟩

/-- **The projection on the first `k` coordinates.** Its dimension is at most that of `S`, and the
set of the points with an infinite fiber has a smaller dimension. -/
private theorem dim_proj_omf {S : Set (Fin (k + 1) → ℝ)} (hS : M.Def (k + 1) S) :
    M.dim {x : Fin k → ℝ | ∃ t : ℝ, Fin.snoc (α := fun _ => ℝ) x t ∈ S} ≤ M.dim S ∧
    M.dim {x : Fin k → ℝ | {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}.Infinite} + 1
      ≤ M.dim S := by
  have hP := exists_last hS
  have h1 := def_interior_fiber_omf hS
  -- an infinite fiber has an interior point, and conversely
  have hinf : ∀ x : Fin k → ℝ, (_root_.interior
      {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}).Nonempty ↔
      {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}.Infinite := by
    intro x
    constructor
    · rintro ⟨t, ht⟩
      exact infinite_of_mem_nhds t (mem_interior_iff_mem_nhds.1 ht)
    · intro h
      exact (finite_or_interior_omf (tame_fiber hS x)).resolve_left h
  have e0 : {x : Fin k → ℝ | {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}.Finite ∧
      {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}.Nonempty} =
      {x : Fin k → ℝ | ∃ t : ℝ, Fin.snoc (α := fun _ => ℝ) x t ∈ S} ∩
        {x : Fin k → ℝ | (_root_.interior
          {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}).Nonempty}ᶜ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, hinf, Set.not_infinite]
    exact and_comm
  have h0 := e0 ▸ inter hP (M.compl h1)
  have hdim := dim_eq_max_fibers hS
  have e1 : {x : Fin k → ℝ | {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}.Infinite} =
      {x : Fin k → ℝ | (_root_.interior
          {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}).Nonempty} := by
    ext x
    exact (hinf x).symm
  refine ⟨?_, ?_⟩
  · -- the projection is the union of the points with a finite and with an infinite fiber
    have eP : {x : Fin k → ℝ | ∃ t : ℝ, Fin.snoc (α := fun _ => ℝ) x t ∈ S} ⊆
        {x : Fin k → ℝ | {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}.Finite ∧
          {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}.Nonempty} ∪
        {x : Fin k → ℝ | (_root_.interior
          {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ S}).Nonempty} := by
      intro x hx
      rcases finite_or_interior_omf (tame_fiber hS x) with h | h
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr h
    refine (dim_mono eP).trans ?_
    rw [dim_union h0 h1, hdim]
    refine max_le_max le_rfl ?_
    exact le_add_of_nonneg_right (by exact_mod_cast (zero_le : (0 : ℕ∞) ≤ 1))
  · rw [e1, hdim]
    exact le_max_right _ _

/-- The points `v` of `ℝ^n` that are projections of points of a definable `A ⊆ ℝ^(n+r)` with
`dim A < n` form a set of measure zero. -/
private theorem volume_proj_omf {n : ℕ} : ∀ (r : ℕ) {A : Set (Fin (n + r) → ℝ)}, M.Def (n + r) A →
    M.dim A < ((n : ℕ∞) : WithBot ℕ∞) →
    volume ((fun (x : Fin (n + r) → ℝ) (j : Fin n) => x (Fin.castAdd r j)) '' A) = 0
  | 0, A, hA, h => by
    have e : (fun (x : Fin (n + 0) → ℝ) (j : Fin n) => x (Fin.castAdd 0 j)) '' A = A := by
      have : (fun (x : Fin (n + 0) → ℝ) (j : Fin n) => x (Fin.castAdd 0 j)) = id := by
        funext x j; rfl
      rw [this]; exact Set.image_id A
    rw [e]
    exact (volume_eq_zero_iff_dim_lt (k := n) hA).2 h
  | r + 1, A, hA, h => by
    -- first the projection that forgets the last coordinate
    have hP := exists_last (k := n + r) hA
    have hd := (dim_proj_omf (k := n + r) hA).1
    refine measure_mono_null ?_ (volume_proj_omf r hP (hd.trans_lt h))
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨fun i => x i.castSucc, ⟨x (Fin.last _), ?_⟩, rfl⟩
    have : Fin.snoc (α := fun _ => ℝ) (fun i : Fin (n + r) => x i.castSucc)
        (x (Fin.last _)) = x := Fin.snoc_init_self x
    rw [this]; exact hx

/-- **The generic fiber is finite:** for a definable `A ⊆ ℝ^(n+r)` with `dim A ≤ n` the points of
`ℝ^n` with an infinite fiber form a set of measure zero. -/
private theorem volume_infinite_fiber_omf {n : ℕ} : ∀ (r : ℕ) {A : Set (Fin (n + r) → ℝ)},
    M.Def (n + r) A → M.dim A ≤ ((n : ℕ∞) : WithBot ℕ∞) →
    volume {v : Fin n → ℝ | {x | x ∈ A ∧ (fun j : Fin n => x (Fin.castAdd r j)) = v}.Infinite} = 0
  | 0, A, hA, h => by
    -- every fiber has at most one point
    have he : {v : Fin n → ℝ | {x | x ∈ A ∧
        (fun j : Fin n => x (Fin.castAdd 0 j)) = v}.Infinite} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun v hv => ?_
      refine Set.not_infinite.2 (Set.Subsingleton.finite ?_) hv
      rintro x ⟨-, hx⟩ y ⟨-, hy⟩
      exact hx.trans hy.symm
    rw [he, measure_empty]
  | r + 1, A, hA, h => by
    have hP := exists_last (k := n + r) hA
    obtain ⟨hd, hd1⟩ := dim_proj_omf (k := n + r) hA
    -- the points of `ℝ^(n+r)` with an infinite fiber
    have hI : M.Def (n + r)
        {x : Fin (n + r) → ℝ | {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ A}.Infinite} := by
      convert def_interior_fiber_omf (k := n + r) hA using 1
      ext x
      constructor
      · intro hx
        exact (finite_or_interior_omf (tame_fiber hA x)).resolve_left hx
      · rintro ⟨t, ht⟩
        exact infinite_of_mem_nhds t (mem_interior_iff_mem_nhds.1 ht)
    have hIn : M.dim {x : Fin (n + r) → ℝ |
        {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ A}.Infinite} < ((n : ℕ∞) : WithBot ℕ∞) := by
      have h2 := hd1.trans h
      generalize M.dim {x : Fin (n + r) → ℝ |
        {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ A}.Infinite} = D at h2
      induction D using WithBot.recBotCoe with
      | bot => exact WithBot.bot_lt_coe _
      | coe D =>
        have h3 : D + 1 ≤ (n : ℕ∞) := by exact_mod_cast h2
        have h4 : D < (n : ℕ∞) :=
          (ENat.add_one_le_iff (ne_top_of_le_ne_top (ENat.natCast_ne_top n)
            (le_self_add.trans h3))).1 h3
        exact_mod_cast h4
    refine measure_mono_null ?_ (measure_union_null
      (volume_infinite_fiber_omf r hP (hd.trans h)) (volume_proj_omf r hI hIn))
    intro v hv
    by_contra hc
    rw [Set.mem_union, not_or] at hc
    obtain ⟨hc1, hc2⟩ := hc
    rw [Set.mem_ofPred_eq, Set.not_infinite] at hc1
    -- finitely many points of the projection, each with a finite fiber
    refine hv ((hc1.biUnion (t := fun y : Fin (n + r) → ℝ =>
      (fun t : ℝ => (Fin.snoc (α := fun _ => ℝ) y t : Fin (n + r + 1) → ℝ)) ''
        {t : ℝ | Fin.snoc (α := fun _ => ℝ) y t ∈ A}) fun y hy => ?_).subset ?_)
    · refine Set.Finite.image _ ?_
      by_contra hinf
      exact hc2 ⟨y, hinf, hy.2⟩
    · rintro x ⟨hx, hxv⟩
      have e : Fin.snoc (α := fun _ => ℝ) (fun i : Fin (n + r) => x i.castSucc)
          (x (Fin.last _)) = x := Fin.snoc_init_self x
      have hx' : Fin.snoc (α := fun _ => ℝ) (fun i : Fin (n + r) => x i.castSucc)
          (x (Fin.last _)) ∈ A := by rw [e]; exact hx
      exact Set.mem_biUnion (x := fun i : Fin (n + r) => x i.castSucc) ⟨⟨_, hx'⟩, hxv⟩
        ⟨x (Fin.last _), hx', e⟩

/-- An open box with rational ends is definable. -/
private theorem def_box_omf {r : ℕ} (c d : Fin r → ℚ) :
    M.Def r {y : Fin r → ℝ | ∀ i, (c i : ℝ) < y i ∧ y i < d i} := by
  have h := biInter (M := M) (k := r) Finset.univ
    (A := fun i => {y : Fin r → ℝ | (c i : ℝ) < y i} ∩ {y | y i < d i}) fun i _ => by
      have h1 := DefFunOn.setOf_lt (DefFunOn.const (M := M) (univ r) (c i : ℝ))
        (DefFunOn.coord (univ r) i)
      have h2 := DefFunOn.setOf_lt (DefFunOn.coord (M := M) (univ r) i)
        (DefFunOn.const (univ r) (d i : ℝ))
      simp only [Set.mem_univ, true_and] at h1 h2
      exact inter h1 h2
  convert h using 1
  ext y
  simp

/-- The boxes with rational ends around a point are arbitrarily small. -/
private theorem exists_box_omf {r : ℕ} {U : Set (Fin r → ℝ)} (hU : IsOpen U) {y : Fin r → ℝ}
    (hy : y ∈ U) : ∃ c d : Fin r → ℚ, (∀ i, (c i : ℝ) < y i ∧ y i < d i) ∧
      {z : Fin r → ℝ | ∀ i, (c i : ℝ) < z i ∧ z i < d i} ⊆ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU y hy
  choose c hc using fun i => exists_rat_btwn (show y i - ε < y i by linarith)
  choose d hd using fun i => exists_rat_btwn (show y i < y i + ε by linarith)
  refine ⟨c, d, fun i => ⟨(hc i).2, (hd i).1⟩, fun z hz => hb ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  rw [Real.dist_eq, abs_lt]
  have h1 := hz i
  have h2 := (hc i).1
  have h3 := (hd i).2
  constructor <;> linarith

/-- **The closure and the fibers** (Chapter 4, (1.7)): over almost every `v ∈ ℝ^n` the fiber of the
closure of a definable `A ⊆ ℝ^(n+r)` lies in the closure of the fiber of `A`. -/
private theorem ae_closure_fiber_omf {n r : ℕ} {A : Set (Fin (n + r) → ℝ)} (hA : M.Def (n + r) A) :
    ∀ᵐ v : Fin n → ℝ, ∀ x ∈ _root_.closure A, (fun j : Fin n => x (Fin.castAdd r j)) = v →
      x ∈ _root_.closure {z | z ∈ A ∧ (fun j : Fin n => z (Fin.castAdd r j)) = v} := by
  let q : (Fin (n + r) → ℝ) → Fin n → ℝ := fun x j => x (Fin.castAdd r j)
  let R : (Fin r → ℚ) → (Fin r → ℚ) → Set (Fin (n + r) → ℝ) := fun c d =>
    {x | (fun i : Fin r => x (Fin.natAdd n i)) ∈
      {y : Fin r → ℝ | ∀ i, (c i : ℝ) < y i ∧ y i < d i}}
  have hR : ∀ c d, M.Def (n + r) (R c d) := fun c d => comap (Fin.natAdd n) (def_box_omf c d)
  -- `E c d`: the points over which the closure of `A` meets the box, but `A` does not
  let E : (Fin r → ℚ) → (Fin r → ℚ) → Set (Fin n → ℝ) := fun c d =>
    q '' (_root_.closure A ∩ R c d) ∩ (q '' (A ∩ R c d))ᶜ
  have hE : ∀ c d, volume (E c d) = 0 := by
    intro c d
    have hdef : M.Def n (E c d) :=
      inter (image_comap (Fin.castAdd r) (inter (closure hA) (hR c d)))
        (M.compl (image_comap (Fin.castAdd r) (inter hA (hR c d))))
    refine volume_eq_zero_of_interior_omf hdef ?_
    -- over an open set of such points `A` would not meet an open set that its closure meets
    rintro ⟨v, hv⟩
    obtain ⟨x, ⟨hxA, hxR⟩, hxv⟩ := (interior_subset hv).1
    have hqc : Continuous q := continuous_pi fun j => continuous_apply _
    have hRo : IsOpen (R c d) := by
      have : R c d = ⋂ i : Fin r, ({x | (c i : ℝ) < x (Fin.natAdd n i)} ∩
          {x | x (Fin.natAdd n i) < (d i : ℝ)}) := by
        ext x; simp [R]
      rw [this]
      exact isOpen_iInter_of_finite fun i =>
        (isOpen_lt continuous_const (continuous_apply _)).inter
          (isOpen_lt (continuous_apply _) continuous_const)
    have hO : IsOpen (q ⁻¹' (_root_.interior (E c d)) ∩ R c d) :=
      (isOpen_interior.preimage hqc).inter hRo
    obtain ⟨z, ⟨hzE, hzR⟩, hzA⟩ := mem_closure_iff.1 hxA _ hO
      ⟨by rw [Set.mem_preimage, hxv]; exact hv, hxR⟩
    exact (interior_subset hzE).2 ⟨z, ⟨hzA, hzR⟩, rfl⟩
  have hall : ∀ᵐ v : Fin n → ℝ, ∀ p : (Fin r → ℚ) × (Fin r → ℚ), v ∉ E p.1 p.2 :=
    ae_all_iff.2 fun p => measure_eq_zero_iff_ae_notMem.1 (hE p.1 p.2)
  filter_upwards [hall] with v hv x hx hxv
  rw [mem_closure_iff]
  intro O hO hxO
  -- a neighborhood of `x` in its fiber is a neighborhood of its last `r` coordinates
  let g : (Fin r → ℝ) → Fin (n + r) → ℝ := fun y => Fin.append v y
  have hg : Continuous g := by
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [g, Fin.append_left]; exact continuous_const
    · simp only [g, Fin.append_right]; exact continuous_apply _
  have hgq : ∀ z : Fin (n + r) → ℝ, q z = v → g (fun i => z (Fin.natAdd n i)) = z := by
    intro z hz
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [g, Fin.append_left]; exact (congrFun hz j).symm
    · simp only [g, Fin.append_right]
  obtain ⟨c, d, hyR, hRO⟩ := exists_box_omf (hO.preimage hg)
    (y := fun i => x (Fin.natAdd n i)) (by rw [Set.mem_preimage, hgq x hxv]; exact hxO)
  -- `v ∉ E c d` gives a point of `A` over `v` in the box
  have hvE := hv (c, d)
  have h1 : v ∈ q '' (A ∩ R c d) := by
    by_contra hc
    exact hvE ⟨⟨x, ⟨hx, hyR⟩, hxv⟩, hc⟩
  obtain ⟨z, ⟨hzA, hzR⟩, hzv⟩ := h1
  refine ⟨z, ?_, hzA, hzv⟩
  have := hRO hzR
  rwa [Set.mem_preimage, hgq z hzv] at this

/-- For a definable `A ⊆ ℝ^(n+r)` with `dim A ≤ n` the points that the closure adds project onto a
set of measure zero in `ℝ^n`. -/
private theorem volume_proj_closure_diff_omf {n r : ℕ} {A : Set (Fin (n + r) → ℝ)}
    (hA : M.Def (n + r) A) (h : M.dim A ≤ ((n : ℕ∞) : WithBot ℕ∞)) :
    volume ((fun (x : Fin (n + r) → ℝ) (j : Fin n) => x (Fin.castAdd r j)) ''
      (_root_.closure A \ A)) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_closure_fiber_omf hA,
    measure_eq_zero_iff_ae_notMem.1 (volume_infinite_fiber_omf r hA h)] with v h1 h2
  -- the fiber of `A` over `v` is finite, so it is closed
  replace h2 := Set.not_infinite.1 h2
  rintro ⟨x, ⟨hx, hxA⟩, hxv⟩
  have h3 := h1 x hx hxv
  rw [h2.isClosed.closure_eq] at h3
  exact hxA h3.1

/-- A point of a cell is determined by its coordinates in the bands. -/
private theorem isCell_inj_omf {i : Fin k → Bool} {C : Set (Fin k → ℝ)} (hC : M.IsCell k i C) :
    ∀ x ∈ C, ∀ y ∈ C, (∀ j, i j = true → x j = y j) → x = y := by
  induction hC with
  | point => intro x _ y _ _; funext j; exact j.elim0
  | @graph k i C f hC hf hfc ih =>
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ hxy
    have e := ih _ hx _ hy fun j hj => hxy j.castSucc (by simpa using hj)
    funext j
    refine Fin.lastCases ?_ (fun j => congrFun e j) j
    rw [hx', hy', e]
  | @band k i C l u hC hl hu hlu ih =>
    rintro x ⟨hx, -⟩ y ⟨hy, -⟩ hxy
    have e := ih _ hx _ hy fun j hj => hxy j.castSucc (by simpa using hj)
    funext j
    exact Fin.lastCases (hxy _ (by simp)) (fun j => congrFun e j) j

/-- The coordinates in an order that starts with the bands of the type `i`. -/
private theorem exists_equiv_omf (i : Fin k → Bool) :
    ∃ (r : ℕ) (e : Fin (cellDim i + r) ≃ Fin k), ∀ j, i j = true →
      ∃ a : Fin (cellDim i), e (Fin.castAdd r a) = j := by
  have h1 : Fintype.card {j // i j = true} = cellDim i := by
    rw [Fintype.card_subtype]; rfl
  let e1 := (Fintype.equivFinOfCardEq h1).symm
  let e2 := (Fintype.equivFin {j // ¬ i j = true}).symm
  refine ⟨_, finSumFinEquiv.symm.trans ((Equiv.sumCongr e1 e2).trans
    (Equiv.sumCompl fun j => i j = true)), fun j hj => ⟨e1.symm ⟨j, hj⟩, ?_⟩⟩
  simp

/-- **No cell of the difference is large:** a cell that the closure of a definable `S` adds has a
dimension less than `dim S`. -/
private theorem cellDim_lt_omf {S : Set (Fin k → ℝ)} (hS : M.Def k S) {i : Fin k → Bool}
    {C : Set (Fin k → ℝ)} (hC : M.IsCell k i C) (hCS : C ⊆ _root_.closure S \ S) :
    ((cellDim i : ℕ∞) : WithBot ℕ∞) < M.dim S := by
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨r, e, he⟩ := exists_equiv_omf i
  -- `A` is `S` with the coordinates of the bands of `C` first
  let p : (Fin k → ℝ) → Fin (cellDim i + r) → ℝ := fun x j => x (e j)
  have hpc : Continuous p := continuous_pi fun j => continuous_apply _
  have hpi : Function.Injective p := by
    intro x y hxy
    funext j
    have := congrFun hxy (e.symm j)
    simpa [p] using this
  have hA : M.Def (cellDim i + r) (p '' S) := image_comap e hS
  have hdA : M.dim (p '' S) = M.dim S :=
    dim_image hS (fun j => DefFunOn.coord hS (e j)) hpi.injOn
  have h0 := volume_proj_closure_diff_omf hA (hdA.trans_le hlt)
  -- the projection `u` of `C` on the coordinates of its bands is null
  let u : (Fin k → ℝ) → Fin (cellDim i) → ℝ := fun x j => x (e (Fin.castAdd r j))
  have hu : volume (u '' C) = 0 := by
    refine measure_mono_null ?_ h0
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨p x, ⟨?_, ?_⟩, rfl⟩
    · exact image_closure_subset_closure_image hpc ⟨x, (hCS hx).1, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      exact (hCS hx).2 (hpi hyx ▸ hy)
  -- but it is injective on `C`, so its image has dimension `cellDim i`
  have hCd := hC.definable
  have huv : ∀ j, M.DefFunOn C fun x => u x j := fun j => DefFunOn.coord hCd _
  have hui : Set.InjOn u C := by
    intro x hx y hy hxy
    refine isCell_inj_omf hC x hx y hy fun j hj => ?_
    obtain ⟨a, rfl⟩ := he j hj
    exact congrFun hxy a
  have h1 := (volume_eq_zero_iff_dim_lt (image hCd huv)).1 hu
  rw [dim_image hCd huv hui, hC.dim_eq] at h1
  exact lt_irrefl _ h1

/-- **The closure of a definable set** (Lemma A.23 of the skips paper; Chapter 4, (1.8)): the points
that the closure of a nonempty definable set adds form a set of smaller dimension. -/
theorem dim_closure_diff_lt {S : Set (Fin k → ℝ)} (hS : M.Def k S) (hne : S.Nonempty) :
    M.dim (_root_.closure S \ S) < M.dim S := by
  have hbot : ⊥ < M.dim S := bot_lt_iff_ne_bot.2 fun h => hne.ne_empty ((dim_eq_bot_iff hS).1 h)
  -- the dimension is the largest of finitely many numbers
  rw [dim, ← Finset.sup_univ_eq_iSup, Finset.sup_lt_iff hbot]
  intro i _
  by_cases h : ∃ C, M.IsCell k i C ∧ C ⊆ _root_.closure S \ S
  · rw [iSup_pos h]
    obtain ⟨C, hC, hCS⟩ := h
    exact cellDim_lt_omf hS hC hCS
  · rw [iSup_neg h]
    exact hbot

/-- The closure of a definable set has the dimension of the set. -/
theorem dim_closure {S : Set (Fin k → ℝ)} (hS : M.Def k S) :
    M.dim (_root_.closure S) = M.dim S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [closure_empty]
  · have h := dim_union hS (inter (closure hS) (M.compl hS))
    rw [← Set.sdiff_eq, Set.union_sdiff_cancel subset_closure] at h
    rw [h, max_eq_left (dim_closure_diff_lt hS hne).le]

/-- **The last sentence of Lemma A.23 of the skips paper:** a definable set of measure zero has a
closure of measure zero. -/
theorem volume_closure_eq_zero {S : Set (Fin k → ℝ)} (hS : M.Def k S) (h0 : volume S = 0) :
    volume (_root_.closure S) = 0 := by
  rw [volume_eq_zero_iff_dim_lt (closure hS), dim_closure hS]
  exact (volume_eq_zero_iff_dim_lt hS).1 h0

/-- **The property that Lemma A.26 (ii) of the skips paper uses, for the image of a map with
definable entries:** every linear image of measure zero has a closure of measure zero. -/
theorem closureNullOfNull_range {G : (Fin k → ℝ) → Fin m → ℝ}
    (hG : ∀ j, M.DefFunOn Set.univ fun x => G x j) : ClosureNullOfNull (Set.range G) := by
  intro r π h0
  -- `π (range G)` is the image of `ℝ^k` under `x ↦ π (G x)`
  have e : π '' Set.range G = (fun x => π (G x)) '' Set.univ := by
    rw [Set.image_univ, ← Set.range_comp]; rfl
  -- the entries of `π (G x)` are linear combinations of the entries of `G x`
  have hsum : ∀ (i : Fin r) (s : Finset (Fin m)), M.DefFunOn Set.univ
      fun x => ∑ j ∈ s, G x j * π (Pi.single j 1) i := by
    intro i s
    induction s using Finset.induction_on with
    | empty => simpa using DefFunOn.const (M := M) (univ k) 0
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((hG j).mul (DefFunOn.const (univ k) _)).add ih
  have hdef : M.Def r (π '' Set.range G) := by
    rw [e]
    refine image (univ k) fun i => (hsum i Finset.univ).congr fun x _ => ?_
    conv_rhs => rw [pi_eq_sum_univ' (G x)]
    simp [map_sum, map_smul, Finset.sum_apply]
  exact volume_closure_eq_zero hdef h0

end OMinimalStructure

end Skips
