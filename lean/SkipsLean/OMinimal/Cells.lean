import SkipsLean.OMinimal.Monotonicity

/-!
# Cells and the cell decomposition theorem

L. van den Dries, *Tame Topology and O-minimal Structures*, Chapter 3, (2.3), (2.10), (2.11),
(2.13); Definition A.22 of the skips paper.

The only cell of `ℝ^0` is its one point. A cell of `ℝ^(k+1)` lies over a cell `C` of `ℝ^k`: it is
the graph of a continuous definable function on `C`, or the band between the graphs of two such
functions `f < g`, where the lower one may be `-∞` and the upper one `+∞`. The type of a cell of
`ℝ^k` is a sequence of `k` signs: `true` for a band, `false` for a graph.
-/

namespace Skips

namespace OMinimalStructure

variable (M : OMinimalStructure)

/-- **Cells,** with their types. In a band a missing function (`none`) stands for `-∞` or `+∞`. -/
inductive IsCell : (k : ℕ) → (Fin k → Bool) → Set (Fin k → ℝ) → Prop
  | point : IsCell 0 (fun i => i.elim0) Set.univ
  | graph {k : ℕ} {i : Fin k → Bool} {C : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → ℝ}
      (hC : IsCell k i C) (hf : M.DefFunOn C f) (hfc : ContinuousOn f C) :
      IsCell (k + 1) (Fin.snoc (α := fun _ => Bool) i false)
        {x | (fun j : Fin k => x j.castSucc) ∈ C ∧
          x (Fin.last k) = f fun j : Fin k => x j.castSucc}
  | band {k : ℕ} {i : Fin k → Bool} {C : Set (Fin k → ℝ)} {l u : Option ((Fin k → ℝ) → ℝ)}
      (hC : IsCell k i C) (hl : ∀ f ∈ l, M.DefFunOn C f ∧ ContinuousOn f C)
      (hu : ∀ f ∈ u, M.DefFunOn C f ∧ ContinuousOn f C)
      (hlu : ∀ f ∈ l, ∀ g ∈ u, ∀ x ∈ C, f x < g x) :
      IsCell (k + 1) (Fin.snoc (α := fun _ => Bool) i true)
        {x | (fun j : Fin k => x j.castSucc) ∈ C ∧
          (∀ f ∈ l, (f fun j : Fin k => x j.castSucc) < x (Fin.last k)) ∧
          ∀ g ∈ u, x (Fin.last k) < g fun j : Fin k => x j.castSucc}

/-- **A decomposition of `ℝ^k`:** a partition into finitely many cells such that the projections of
the cells on the first `k - 1` coordinates form a decomposition of `ℝ^(k-1)`. -/
def IsDecomposition : (k : ℕ) → Set (Set (Fin k → ℝ)) → Prop
  | 0, 𝒟 => 𝒟 = {Set.univ}
  | k + 1, 𝒟 => 𝒟.Finite ∧ (∀ C ∈ 𝒟, ∃ i, M.IsCell (k + 1) i C) ∧ 𝒟.PairwiseDisjoint id ∧
      ⋃₀ 𝒟 = Set.univ ∧
      IsDecomposition k ((fun C => (fun x (j : Fin k) => x j.castSucc) '' C) '' 𝒟)

variable {M} {k : ℕ}

/-- The point `(x, t)` of `ℝ^(k+1)`. -/
local infixl:70 " ⊹ " => Fin.snoc (α := fun _ => ℝ)

/-- The first coordinates of a point. -/
local notation:max "π(" x ")" => fun j => x (Fin.castSucc j)

/-! ### A small calculus of definable conditions -/

private theorem sn_ini_omc (z : Fin (k + 1) → ℝ) :
    (π(z) : Fin k → ℝ) ⊹ z (Fin.last k) = z := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

private theorem def_and_omc {p q : (Fin k → ℝ) → Prop} (hp : M.Def k {x | p x})
    (hq : M.Def k {x | q x}) : M.Def k {x | p x ∧ q x} := inter hp hq

private theorem def_or_omc {p q : (Fin k → ℝ) → Prop} (hp : M.Def k {x | p x})
    (hq : M.Def k {x | q x}) : M.Def k {x | p x ∨ q x} := M.union hp hq

private theorem def_not_omc {p : (Fin k → ℝ) → Prop} (hp : M.Def k {x | p x}) :
    M.Def k {x | ¬ p x} := M.compl hp

private theorem def_imp_omc {p q : (Fin k → ℝ) → Prop} (hp : M.Def k {x | p x})
    (hq : M.Def k {x | q x}) : M.Def k {x | p x → q x} := by
  have h := def_or_omc (def_not_omc hp) hq
  convert h using 3
  exact imp_iff_not_or

/-- "There is a `t`". -/
private theorem def_ex_omc {p : (Fin k → ℝ) → ℝ → Prop}
    (hp : M.Def (k + 1) {w | p π(w) (w (Fin.last k))}) : M.Def k {x | ∃ t, p x t} := by
  have h := exists_last hp
  simpa using h

/-- "For all `t`". -/
private theorem def_all_omc {p : (Fin k → ℝ) → ℝ → Prop}
    (hp : M.Def (k + 1) {w | p π(w) (w (Fin.last k))}) : M.Def k {x | ∀ t, p x t} := by
  have h := forall_last hp
  simpa using h

private theorem coord_omc (i : Fin k) : M.DefFunOn Set.univ fun x : Fin k → ℝ => x i :=
  DefFunOn.coord (univ k) i

private theorem def_lt_omc {f g : (Fin k → ℝ) → ℝ} (hf : M.DefFunOn Set.univ f)
    (hg : M.DefFunOn Set.univ g) : M.Def k {x | f x < g x} := by
  simpa using hf.setOf_lt hg

private theorem def_eq_omc {f g : (Fin k → ℝ) → ℝ} (hf : M.DefFunOn Set.univ f)
    (hg : M.DefFunOn Set.univ g) : M.Def k {x | f x = g x} := by
  simpa using hf.setOf_eq hg

private theorem def_le_omc {f g : (Fin k → ℝ) → ℝ} (hf : M.DefFunOn Set.univ f)
    (hg : M.DefFunOn Set.univ g) : M.Def k {x | f x ≤ g x} := by
  simpa using def_not_omc (def_lt_omc hg hf)

/-- Substitution of definable functions in a definable set. -/
private theorem def_subst_omc {m : ℕ} {B : Set (Fin m → ℝ)} (hB : M.Def m B)
    {v : (Fin k → ℝ) → Fin m → ℝ} (hv : ∀ j, M.DefFunOn Set.univ fun x => v x j) :
    M.Def k {x | v x ∈ B} := by
  simpa using preimage (univ k) hv hB

private theorem defFunOn_sn_omc {m : ℕ} {A : Set (Fin k → ℝ)} {v : (Fin k → ℝ) → Fin m → ℝ}
    {t : (Fin k → ℝ) → ℝ} (hv : ∀ j, M.DefFunOn A fun x => v x j) (ht : M.DefFunOn A t)
    (j : Fin (m + 1)) : M.DefFunOn A fun x => (v x ⊹ t x) j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa using ht
  · simpa using hv i

/-- The condition `(v x, t x) ∈ B`. -/
private theorem def_mem_omc {m : ℕ} {B : Set (Fin (m + 1) → ℝ)} (hB : M.Def (m + 1) B)
    {v : (Fin k → ℝ) → Fin m → ℝ} {t : (Fin k → ℝ) → ℝ}
    (hv : ∀ j, M.DefFunOn Set.univ fun x => v x j) (ht : M.DefFunOn Set.univ t) :
    M.Def k {x | v x ⊹ t x ∈ B} :=
  def_subst_omc hB (defFunOn_sn_omc hv ht)

/-- The points over a definable set. -/
private theorem def_over_omc {A : Set (Fin k → ℝ)} (hA : M.Def k A) :
    M.Def (k + 1) {z | (π(z) : Fin k → ℝ) ∈ A} := M.prod_right hA

/-- A function of the first coordinates. -/
private theorem defFunOn_ini_omc {A : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → ℝ}
    (hf : M.DefFunOn A f) :
    M.DefFunOn {z : Fin (k + 1) → ℝ | (π(z) : Fin k → ℝ) ∈ A} fun z => f π(z) :=
  hf.comp (v := fun z : Fin (k + 1) → ℝ => π(z))
    (fun j => DefFunOn.coord (def_over_omc hf.def_domain) j.castSucc)
    (def_over_omc hf.def_domain) fun _ hx => hx

/-! ### Properties of cells -/

theorem IsCell.definable {i : Fin k → Bool} {C : Set (Fin k → ℝ)} (hC : M.IsCell k i C) :
    M.Def k C := by
  induction hC with
  | point => exact univ 0
  | graph hC hf hfc ih => exact hf
  | @band k i C l u hC hl hu hlu ih =>
    have h0 := def_over_omc ih
    have hlast : M.DefFunOn {z : Fin (k + 1) → ℝ | (π(z) : Fin k → ℝ) ∈ C}
        fun z => z (Fin.last k) := DefFunOn.coord h0 _
    -- the condition of the lower function
    have h1 : M.Def (k + 1) {z | (π(z) : Fin k → ℝ) ∈ C ∧ ∀ f ∈ l, f π(z) < z (Fin.last k)} := by
      rcases l with _ | f
      · simpa using h0
      · simpa using (defFunOn_ini_omc (hl f rfl).1).setOf_lt hlast
    -- the condition of the upper function
    have h2 : M.Def (k + 1) {z | (π(z) : Fin k → ℝ) ∈ C ∧ ∀ g ∈ u, z (Fin.last k) < g π(z)} := by
      rcases u with _ | g
      · simpa using h0
      · simpa using hlast.setOf_lt (defFunOn_ini_omc (hu g rfl).1)
    convert def_and_omc h1 h2 using 3
    tauto

private theorem continuous_ini_omc : Continuous fun z : Fin (k + 1) → ℝ => (π(z) : Fin k → ℝ) :=
  continuous_pi fun _ => continuous_apply _

private theorem continuous_snl_omc (t : ℝ) : Continuous fun y : Fin k → ℝ => y ⊹ t :=
  Continuous.finSnoc (A := fun _ => ℝ) continuous_id' continuous_const

private theorem continuous_snr_omc (y : Fin k → ℝ) : Continuous fun t : ℝ => y ⊹ t :=
  Continuous.finSnoc (A := fun _ => ℝ) continuous_const continuous_id'

/-- Between the two functions of a band there is a continuous function. -/
private theorem exists_between_omc {C : Set (Fin k → ℝ)} {l u : Option ((Fin k → ℝ) → ℝ)}
    (hl : ∀ f ∈ l, M.DefFunOn C f ∧ ContinuousOn f C)
    (hu : ∀ f ∈ u, M.DefFunOn C f ∧ ContinuousOn f C)
    (hlu : ∀ f ∈ l, ∀ g ∈ u, ∀ x ∈ C, f x < g x) :
    ∃ m : (Fin k → ℝ) → ℝ, ContinuousOn m C ∧
      ∀ x ∈ C, (∀ f ∈ l, f x < m x) ∧ ∀ g ∈ u, m x < g x := by
  rcases l with _ | f <;> rcases u with _ | g
  · exact ⟨fun _ => 0, continuousOn_const, by simp⟩
  · exact ⟨fun x => g x - 1, (hu g rfl).2.sub continuousOn_const, by simp⟩
  · exact ⟨fun x => f x + 1, (hl f rfl).2.add continuousOn_const, by simp⟩
  · refine ⟨fun x => (f x + g x) / 2, ((hl f rfl).2.add (hu g rfl).2).div_const 2, ?_⟩
    intro x hx
    have := hlu f rfl g rfl x hx
    simp only [Option.mem_def, Option.some.injEq, forall_eq']
    constructor <;> linarith

theorem IsCell.nonempty {i : Fin k → Bool} {C : Set (Fin k → ℝ)} (hC : M.IsCell k i C) :
    C.Nonempty := by
  induction hC with
  | point => exact Set.univ_nonempty
  | @graph k i C f hC hf hfc ih =>
    obtain ⟨x, hx⟩ := ih
    exact ⟨x ⊹ f x, by simpa using hx⟩
  | band hC hl hu hlu ih =>
    obtain ⟨x, hx⟩ := ih
    obtain ⟨m, -, hm⟩ := exists_between_omc hl hu hlu
    exact ⟨x ⊹ m x, by simpa using ⟨hx, hm x hx⟩⟩

/-- **A cell is connected** (Chapter 3, (2.9), which says definably connected). -/
theorem IsCell.isPreconnected {i : Fin k → Bool} {C : Set (Fin k → ℝ)} (hC : M.IsCell k i C) :
    IsPreconnected C := by
  induction hC with
  | point => exact isPreconnected_univ
  | @graph k i C f hC hf hfc ih =>
    -- the graph is the image of `C`
    have h := ih.image (fun x => x ⊹ f x) ((continuousOn_id' C).finSnoc hfc)
    convert h using 1
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨_, h1, by dsimp only; rw [← h2, sn_ini_omc]⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  | @band k i C l u hC hl hu hlu ih =>
    obtain ⟨m, hmc, hm⟩ := exists_between_omc hl hu hlu
    obtain ⟨x₀, hx₀⟩ := hC.nonempty
    -- every point is joined to the graph of `m` by a vertical segment
    refine isPreconnected_of_forall (x₀ ⊹ m x₀) fun z hz => ?_
    have hG : IsPreconnected ((fun x => x ⊹ m x) '' C) :=
      ih.image _ ((continuousOn_id' C).finSnoc hmc)
    have hS : IsPreconnected ((fun t => (π(z) : Fin k → ℝ) ⊹ t) ''
        {t | (∀ f ∈ l, f π(z) < t) ∧ ∀ g ∈ u, t < g π(z)}) := by
      refine IsPreconnected.image ?_ _ (continuous_snr_omc _).continuousOn
      refine Set.OrdConnected.isPreconnected ⟨fun a ha b hb t ht => ?_⟩
      refine ⟨fun f hf => ?_, fun g hg => ?_⟩
      · exact (ha.1 f hf).trans_le ht.1
      · exact ht.2.trans_lt (hb.2 g hg)
    have hGS := IsPreconnected.union ((π(z) : Fin k → ℝ) ⊹ m π(z))
      (Set.mem_image_of_mem (fun x => x ⊹ m x) hz.1) (Set.mem_image_of_mem _ (hm _ hz.1)) hG hS
    refine ⟨_, ?_, Or.inl ⟨x₀, hx₀, rfl⟩, Or.inr ⟨z (Fin.last k), hz.2, sn_ini_omc z⟩, hGS⟩
    rintro _ (⟨x, hx, rfl⟩ | ⟨t, ht, rfl⟩)
    · simpa using ⟨hx, hm x hx⟩
    · simpa using ⟨hz.1, ht⟩

/-- A cell is open exactly when it is built from bands only. -/
theorem IsCell.isOpen_iff {i : Fin k → Bool} {C : Set (Fin k → ℝ)} (hC : M.IsCell k i C) :
    IsOpen C ↔ ∀ j, i j = true := by
  induction hC with
  | point => exact ⟨fun _ => fun j => j.elim0, fun _ => isOpen_univ⟩
  | @graph k i C f hC hf hfc ih =>
    refine ⟨fun h => ?_, fun h => by simpa using h (Fin.last k)⟩
    -- a graph contains no vertical segment
    exfalso
    obtain ⟨x, hx⟩ := hC.nonempty
    have h1 := (h.preimage (continuous_snr_omc x)).mem_nhds (x := f x) (by simpa using hx)
    obtain ⟨t, ht, hne⟩ := (mem_nhdsWithin_of_mem_nhds h1 |> fun h =>
      (Filter.inter_mem h self_mem_nhdsWithin : _ ∈ nhdsWithin (f x) {f x}ᶜ)) |>
        Filter.nonempty_of_mem
    exact hne (by simpa using ht.2)
  | @band k i C l u hC hl hu hlu ih =>
    have hiff : (∀ j, (Fin.snoc (α := fun _ => Bool) i true : Fin (k + 1) → Bool) j = true) ↔
        ∀ j, i j = true := by
      refine ⟨fun h j => by simpa using h j.castSucc, fun h j => ?_⟩
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simpa using h j
    rw [hiff, ← ih]
    constructor
    · -- the base of an open band is open
      intro h
      obtain ⟨m, -, hm⟩ := exists_between_omc hl hu hlu
      refine isOpen_iff_mem_nhds.2 fun x hx => ?_
      have hx' := (h.preimage (continuous_snl_omc (m x))).mem_nhds (x := x) (by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last]
        exact ⟨hx, hm x hx⟩)
      filter_upwards [hx'] with y hy
      simpa only [Fin.snoc_castSucc] using hy.1
    · intro h
      refine isOpen_iff_mem_nhds.2 fun z hz => ?_
      have hz1 : C ∈ nhds (π(z) : Fin k → ℝ) := h.mem_nhds hz.1
      have hlast : ContinuousAt (fun z : Fin (k + 1) → ℝ => z (Fin.last k)) z :=
        (continuous_apply _).continuousAt
      have hcomp : ∀ f : (Fin k → ℝ) → ℝ, ContinuousOn f C →
          ContinuousAt (fun z : Fin (k + 1) → ℝ => f π(z)) z := fun f hf =>
        ContinuousAt.comp (f := fun z : Fin (k + 1) → ℝ => (π(z) : Fin k → ℝ))
          (hf.continuousAt hz1) continuous_ini_omc.continuousAt
      have hz2 : {z : Fin (k + 1) → ℝ | (π(z) : Fin k → ℝ) ∈ C} ∈ nhds z :=
        continuous_ini_omc.continuousAt hz1
      have hz3 : ∀ᶠ z in nhds z, ∀ f ∈ l, f π(z) < z (Fin.last k) := by
        rcases l with _ | f
        · simp
        · simpa using (hcomp f (hl f rfl).2).eventually_lt hlast (hz.2.1 f rfl)
      have hz4 : ∀ᶠ z in nhds z, ∀ g ∈ u, z (Fin.last k) < g π(z) := by
        rcases u with _ | g
        · simp
        · simpa using hlast.eventually_lt (hcomp g (hu g rfl).2) (hz.2.2 g rfl)
      filter_upwards [hz2, hz3, hz4] with w h1 h2 h3 using ⟨h1, h2, h3⟩

/-! ### Thin sets

A set is thin if one coordinate is on it a continuous definable function of the others. A cell that
is not open is thin. Thin sets are nowhere dense, and they lie in a space of smaller dimension. -/

/-- All coordinates but the `j`-th. -/
private def drop_omc (j : Fin (k + 1)) (x : Fin (k + 1) → ℝ) : Fin k → ℝ :=
  fun a => x (j.succAbove a)

/-- On `T` the coordinate `j` is the continuous definable function `g` of the others. -/
private def IsThin_omc (M : OMinimalStructure) (j : Fin (k + 1)) (g : (Fin k → ℝ) → ℝ)
    (T : Set (Fin (k + 1) → ℝ)) : Prop :=
  M.Def (k + 1) T ∧ M.DefFunOn (drop_omc j '' T) g ∧ ContinuousOn g (drop_omc j '' T) ∧
    ∀ x ∈ T, x j = g (drop_omc j x)

private theorem continuous_drop_omc (j : Fin (k + 1)) : Continuous (drop_omc j) :=
  continuous_pi fun _ => continuous_apply _

private theorem def_drop_omc (j : Fin (k + 1)) {T : Set (Fin (k + 1) → ℝ)}
    (hT : M.Def (k + 1) T) : M.Def k (drop_omc j '' T) :=
  image_comap j.succAbove hT

/-- A graph over a cell is thin. -/
private theorem isThin_graph_omc {C : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → ℝ}
    (hf : M.DefFunOn C f) (hfc : ContinuousOn f C) :
    IsThin_omc M (Fin.last k) f
      {x | (fun j : Fin k => x j.castSucc) ∈ C ∧
          x (Fin.last k) = f fun j : Fin k => x j.castSucc} := by
  have h1 : ∀ x : Fin (k + 1) → ℝ, drop_omc (Fin.last k) x = π(x) := fun x => by
    funext a
    simp [drop_omc]
  have h2 : drop_omc (Fin.last k) '' {x | (fun j : Fin k => x j.castSucc) ∈ C ∧
      x (Fin.last k) = f fun j : Fin k => x j.castSucc} = C := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [h1]
      exact hx.1
    · intro hy
      exact ⟨y ⊹ f y, by simpa using hy, by rw [h1]; simp⟩
  refine ⟨hf, by rw [h2]; exact hf, by rw [h2]; exact hfc, fun x hx => ?_⟩
  rw [h1]
  exact hx.2

/-- A set over a thin set is thin. -/
private theorem isThin_over_omc {j : Fin (k + 1)} {g : (Fin k → ℝ) → ℝ}
    {T : Set (Fin (k + 1) → ℝ)} (hT : IsThin_omc M j g T) {S : Set (Fin (k + 2) → ℝ)}
    (hS : M.Def (k + 2) S) (hST : ∀ z ∈ S, (π(z) : Fin (k + 1) → ℝ) ∈ T) :
    IsThin_omc M j.castSucc (fun y => g π(y)) S := by
  obtain ⟨-, hg, hgc, hj⟩ := hT
  have h1 : ∀ x : Fin (k + 2) → ℝ, (π(drop_omc j.castSucc x) : Fin k → ℝ) = drop_omc j π(x) :=
    fun x => by
      funext a
      simp [drop_omc, Fin.castSucc_succAbove_castSucc]
  have hsub : drop_omc j.castSucc '' S ⊆ {y | (π(y) : Fin k → ℝ) ∈ drop_omc j '' T} := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, hST x hx, (h1 x).symm⟩
  refine ⟨hS, (defFunOn_ini_omc hg).mono (def_drop_omc _ hS) hsub,
    hgc.comp continuous_ini_omc.continuousOn hsub, fun x hx => ?_⟩
  exact (hj _ (hST x hx)).trans (congrArg g (h1 x).symm)

/-- **A cell that is not open is thin.** -/
private theorem IsCell.exists_thin_omc : ∀ (k : ℕ) (i : Fin (k + 1) → Bool)
    (C : Set (Fin (k + 1) → ℝ)), M.IsCell (k + 1) i C → (∃ j, i j = false) →
      ∃ j g, IsThin_omc M j g C := by
  intro k
  induction k with
  | zero =>
    intro i C hC hi
    cases hC with
    | graph hC hf hfc => exact ⟨_, _, isThin_graph_omc hf hfc⟩
    | band hC hl hu hlu =>
      -- a band over the point of `ℝ^0` is open
      obtain ⟨j, hj⟩ := hi
      exact (Fin.lastCases (motive := fun j => ¬ Fin.snoc (α := fun _ => Bool) _ true j = false)
        (by rw [Fin.snoc_last]; decide) (fun j => j.elim0) j hj).elim
  | succ k ih =>
    intro i C hC hi
    have hdef := hC.definable
    cases hC with
    | graph hC hf hfc => exact ⟨_, _, isThin_graph_omc hf hfc⟩
    | band hC hl hu hlu =>
      obtain ⟨j, hj⟩ := hi
      refine Fin.lastCases (fun h => ?_) (fun j h => ?_) j hj
      · simp at h
      · obtain ⟨j', g, hT⟩ := ih _ _ hC ⟨j, by simpa using h⟩
        exact ⟨_, _, isThin_over_omc hT hdef fun z hz => hz.1⟩

/-- **A thin set is nowhere dense.** -/
private theorem IsThin_omc.dense_compl {j : Fin (k + 1)} {g : (Fin k → ℝ) → ℝ}
    {T : Set (Fin (k + 1) → ℝ)} (hT : IsThin_omc M j g T) : Dense (_root_.closure T)ᶜ := by
  obtain ⟨-, -, hg, hj⟩ := hT
  rw [← interior_eq_empty_iff_dense_compl]
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.2 hne
  -- a point `x` of `T` in the interior of the closure
  obtain ⟨x, hxO, hxT⟩ := mem_closure_iff.1 (interior_subset hz) _ isOpen_interior hz
  -- move it a little in the direction `j`
  have hc : Continuous fun t : ℝ => Function.update x j t := continuous_const.update j continuous_id
  have h1 := (isOpen_interior.preimage hc).mem_nhds (x := x j) (by simpa using hxO)
  obtain ⟨s, hs, hne⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds h1) self_mem_nhdsWithin :
      _ ∈ nhdsWithin (x j) {x j}ᶜ)
  have hs' : Function.update x j s ∈ _root_.closure T := interior_subset hs
  have := mem_closure_iff_nhdsWithin_neBot.1 hs'
  -- the coordinate `j` tends to `s`, and also to `g (drop x) = x j`
  have hd : drop_omc j (Function.update x j s) = drop_omc j x := by
    funext a
    simp [drop_omc]
  have h2 : Filter.Tendsto (fun w : Fin (k + 1) → ℝ => w j)
      (nhdsWithin (Function.update x j s) T) (nhds s) := by
    have h := ((continuous_apply j).tendsto (Function.update x j s)).mono_left
      (nhdsWithin_le_nhds (s := T))
    simpa using h
  have h3 : Filter.Tendsto (fun w => g (drop_omc j w))
      (nhdsWithin (Function.update x j s) T) (nhds (g (drop_omc j x))) := by
    have h := (hg _ (Set.mem_image_of_mem _ hxT)).tendsto
    refine h.comp ?_
    rw [← hd]
    exact (continuous_drop_omc j).continuousWithinAt.tendsto_nhdsWithin (Set.mapsTo_image _ _)
  have h4 : (fun w : Fin (k + 1) → ℝ => w j) =ᶠ[nhdsWithin (Function.update x j s) T]
      fun w => g (drop_omc j w) := by
    filter_upwards [self_mem_nhdsWithin] with w hw using hj w hw
  have h5 := tendsto_nhds_unique_of_eventuallyEq h2 h3 h4
  exact hne (by simpa [hj x hxT] using h5)

/-! ### The three statements of the induction, and generic points -/

/-- Cell decomposition in `ℝ^k`. -/
private def CD_omc (M : OMinimalStructure) (k : ℕ) : Prop :=
  ∀ 𝒜 : Set (Set (Fin k → ℝ)), 𝒜.Finite → (∀ A ∈ 𝒜, M.Def k A) →
    ∃ 𝒟, M.IsDecomposition k 𝒟 ∧ ∀ A ∈ 𝒜, ∀ C ∈ 𝒟, C ⊆ A ∨ Disjoint C A

/-- Piecewise continuity in `ℝ^k`. -/
private def PC_omc (M : OMinimalStructure) (k : ℕ) : Prop :=
  ∀ (A : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → ℝ), M.DefFunOn A f →
    ∃ 𝒬 : Set (Set (Fin k → ℝ)), 𝒬.Finite ∧ (∀ P ∈ 𝒬, M.Def k P ∧ ContinuousOn f P) ∧
      A = ⋃₀ 𝒬

/-- Uniform finiteness for the fibers over `ℝ^k`. -/
private def UF_omc (M : OMinimalStructure) (k : ℕ) : Prop :=
  ∀ Y : Set (Fin (k + 1) → ℝ), M.Def (k + 1) Y → (∀ x : Fin k → ℝ, {t : ℝ | x ⊹ t ∈ Y}.Finite) →
    ∃ N : ℕ, ∀ x : Fin k → ℝ, {t : ℝ | x ⊹ t ∈ Y}.encard ≤ N

/-- What a decomposition is, for all `k` at once. -/
private theorem IsDecomposition.facts_omc {𝒟 : Set (Set (Fin k → ℝ))}
    (h : M.IsDecomposition k 𝒟) : 𝒟.Finite ∧ (∀ C ∈ 𝒟, ∃ i, M.IsCell k i C) ∧
      𝒟.PairwiseDisjoint id ∧ ⋃₀ 𝒟 = Set.univ := by
  cases k with
  | zero =>
    obtain rfl : 𝒟 = {Set.univ} := h
    refine ⟨Set.finite_singleton _, ?_, Set.pairwiseDisjoint_singleton _ _, Set.sUnion_singleton _⟩
    rintro C rfl
    exact ⟨_, IsCell.point⟩
  | succ k => exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- Cell decomposition makes a definable set a finite union of cells. -/
private theorem CD_omc.exists_cells {A : Set (Fin k → ℝ)} (hCD : CD_omc M k) (hA : M.Def k A) :
    ∃ 𝒟 : Set (Set (Fin k → ℝ)), 𝒟.Finite ∧ (∀ C ∈ 𝒟, ∃ i, M.IsCell k i C) ∧ A = ⋃₀ 𝒟 := by
  obtain ⟨𝒟, hD, hA'⟩ := hCD {A} (Set.finite_singleton A) (by simpa using hA)
  obtain ⟨h1, h2, -, h4⟩ := hD.facts_omc
  refine ⟨{C ∈ 𝒟 | C ⊆ A}, h1.subset (Set.sep_subset _ _), fun C hC => h2 C hC.1, ?_⟩
  refine Set.Subset.antisymm (fun x hx => ?_) (Set.sUnion_subset fun C hC => hC.2)
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.1 (h4 ▸ Set.mem_univ x)
  refine ⟨C, ⟨hC, (hA' A rfl C hC).resolve_right fun h => ?_⟩, hxC⟩
  exact Set.disjoint_left.1 h hxC hx

/-- A definable set without interior points is a finite union of thin sets. -/
private theorem CD_omc.exists_thin {S : Set (Fin (k + 1) → ℝ)} (hCD : CD_omc M (k + 1))
    (hS : M.Def (k + 1) S) (hint : _root_.interior S = ∅) :
    ∃ 𝒯 : Set (Set (Fin (k + 1) → ℝ)), 𝒯.Finite ∧ (∀ T ∈ 𝒯, ∃ j g, IsThin_omc M j g T) ∧
      S = ⋃₀ 𝒯 := by
  obtain ⟨𝒟, h1, h2, h3⟩ := hCD.exists_cells hS
  refine ⟨𝒟, h1, fun C hC => ?_, h3⟩
  obtain ⟨i, hi⟩ := h2 C hC
  refine hi.exists_thin_omc _ _ _ ?_
  by_contra hno
  -- an open cell in `S` would give interior points
  have ho : IsOpen C := hi.isOpen_iff.2 fun j => by
    by_contra h
    exact hno ⟨j, by simpa using h⟩
  obtain ⟨x, hx⟩ := hi.nonempty
  have : x ∈ _root_.interior S :=
    interior_maximal (h3 ▸ Set.subset_sUnion_of_mem hC) ho hx
  rw [hint] at this
  exact this

/-- **Generic points** (Baire): for countably many definable sets the points that are interior
points of all those sets that contain them form a dense set. -/
private theorem CD_omc.dense_generic (hCD : CD_omc M (k + 1)) {ι : Type*} [Countable ι]
    {S : ι → Set (Fin (k + 1) → ℝ)} (hS : ∀ i, M.Def (k + 1) (S i)) :
    Dense {x | ∀ i, x ∈ S i → x ∈ _root_.interior (S i)} := by
  have key : ∀ i, Dense (_root_.closure (S i \ _root_.interior (S i)))ᶜ := by
    intro i
    have h1 : _root_.interior (S i \ _root_.interior (S i)) = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
      exact (interior_subset hx).2 (interior_mono Set.sdiff_subset hx)
    obtain ⟨𝒯, hf, hT, hU⟩ := hCD.exists_thin (inter (hS i) (M.compl (interior (hS i)))) h1
    rw [Set.sdiff_eq, hU, hf.closure_sUnion, Set.compl_iUnion₂]
    refine dense_biInter_of_isOpen (fun T _ => isClosed_closure.isOpen_compl) hf.countable ?_
    intro T hT'
    obtain ⟨j, g, h⟩ := hT T hT'
    exact h.dense_compl
  refine (dense_iInter_of_isOpen (fun i => isClosed_closure.isOpen_compl) key).mono ?_
  intro x hx i hxi
  by_contra h
  exact Set.mem_iInter.1 hx i (subset_closure ⟨hxi, h⟩)

/-! ### Conditions with two parameters that hold near a point -/

/-- The points `x` over which `Z` is not open: some `(x, a, b) ∈ Z` is not an interior point. -/
private def bad_omc (Z : Set (Fin (k + 2) → ℝ)) : Set (Fin k → ℝ) :=
  {x | ∃ a b : ℝ, x ⊹ a ⊹ b ∈ Z ∧ ¬ x ⊹ a ⊹ b ∈ _root_.interior Z}

private theorem def_bad_omc {Z : Set (Fin (k + 2) → ℝ)} (hZ : M.Def (k + 2) Z) :
    M.Def k (bad_omc Z) := by
  have h : ∀ {B : Set (Fin (k + 2) → ℝ)}, M.Def (k + 2) B →
      M.Def (k + 2)
        {w | (π(π(w)) : Fin k → ℝ) ⊹ w (Fin.last k).castSucc ⊹ w (Fin.last (k + 1)) ∈ B} :=
    fun hB => def_mem_omc hB
      (defFunOn_sn_omc (fun j => coord_omc _) (coord_omc _)) (coord_omc _)
  exact def_ex_omc (def_ex_omc (def_and_omc (h hZ) (def_not_omc (h (interior hZ)))))

/-- Outside the bad set the conditions of `Z` at `x` hold near `x`. -/
private theorem eventually_of_notMem_bad_omc {Z : Set (Fin (k + 2) → ℝ)} {x : Fin k → ℝ}
    (hx : x ∉ bad_omc Z) {a b : ℝ} (h : x ⊹ a ⊹ b ∈ Z) : ∀ᶠ y in nhds x, y ⊹ a ⊹ b ∈ Z := by
  have h1 : x ⊹ a ⊹ b ∈ _root_.interior Z := by
    by_contra h'
    exact hx ⟨a, b, h, h'⟩
  have hc : Continuous fun y : Fin k → ℝ => y ⊹ a ⊹ b :=
    (continuous_snl_omc b).comp (continuous_snl_omc a)
  filter_upwards [(isOpen_interior.preimage hc).mem_nhds h1] with y hy using interior_subset hy

/-- **The bad set has no interior point** if the conditions of `Z` can be checked with rational
parameters. -/
private theorem CD_omc.interior_bad (hCD : CD_omc M (k + 1)) {Z : Set (Fin (k + 1 + 2) → ℝ)}
    (hZ : M.Def (k + 1 + 2) Z)
    (hq : ∀ (x : Fin (k + 1) → ℝ) (a b : ℝ), x ⊹ a ⊹ b ∈ Z → ∃ p q : ℚ, x ⊹ (p : ℝ) ⊹ (q : ℝ) ∈ Z ∧
      ∃ U ∈ nhds a, ∃ V ∈ nhds b, ∀ c ∈ U, ∀ d ∈ V, ∀ y : Fin (k + 1) → ℝ,
        y ⊹ (p : ℝ) ⊹ (q : ℝ) ∈ Z → y ⊹ c ⊹ d ∈ Z) :
    _root_.interior (bad_omc Z) = ∅ := by
  rw [interior_eq_empty_iff_dense_compl]
  have hS : ∀ i : ℚ × ℚ, M.Def (k + 1) {x | x ⊹ (i.1 : ℝ) ⊹ (i.2 : ℝ) ∈ Z} := fun i =>
    def_mem_omc hZ (defFunOn_sn_omc (fun j => coord_omc j) (DefFunOn.const (univ _) _))
      (DefFunOn.const (univ _) _)
  refine (hCD.dense_generic hS).mono ?_
  -- a generic point is not in the bad set
  rintro x hx ⟨a, b, hab, hni⟩
  obtain ⟨p, q, hpq, U, hU, V, hV, h⟩ := hq x a b hab
  refine hni (mem_interior_iff_mem_nhds.2 ?_)
  have h1 : Filter.Tendsto (fun z : Fin (k + 1 + 2) → ℝ => (π(π(z)) : Fin (k + 1) → ℝ))
      (nhds (x ⊹ a ⊹ b)) (nhds x) := by
    have := (continuous_ini_omc.comp continuous_ini_omc).tendsto (x ⊹ a ⊹ b)
    simpa [Function.comp_def] using this
  have h2 : Filter.Tendsto (fun z : Fin (k + 1 + 2) → ℝ => z (Fin.last (k + 1)).castSucc)
      (nhds (x ⊹ a ⊹ b)) (nhds a) := by
    have := (continuous_apply (Fin.last (k + 1)).castSucc).tendsto (x ⊹ a ⊹ b)
    simpa using this
  have h3 : Filter.Tendsto (fun z : Fin (k + 1 + 2) → ℝ => z (Fin.last (k + 2)))
      (nhds (x ⊹ a ⊹ b)) (nhds b) := by
    have := (continuous_apply (Fin.last (k + 2))).tendsto (x ⊹ a ⊹ b)
    simpa using this
  filter_upwards [h1.eventually (mem_interior_iff_mem_nhds.1 (hx (p, q) hpq)),
    h2.eventually hU, h3.eventually hV] with z hz1 hz2 hz3
  have := h _ hz2 _ hz3 _ hz1
  rwa [sn_ini_omc (π(z)), sn_ini_omc z] at this

/-- The fiber of `Y` over `x` meets `(a, b)`. -/
private def meets_omc (Y : Set (Fin (k + 1) → ℝ)) : Set (Fin (k + 2) → ℝ) :=
  {z | ∃ r, (π(π(z)) : Fin k → ℝ) ⊹ r ∈ Y ∧ z (Fin.last k).castSucc < r ∧ r < z (Fin.last (k + 1))}

/-- The fiber of `Y` over `x` has at most one point in `[a, b]`. -/
private def single_omc (Y : Set (Fin (k + 1) → ℝ)) : Set (Fin (k + 2) → ℝ) :=
  {z | ∀ r s, (π(π(z)) : Fin k → ℝ) ⊹ r ∈ Y → (π(π(z)) : Fin k → ℝ) ⊹ s ∈ Y →
    z (Fin.last k).castSucc ≤ r → s ≤ z (Fin.last (k + 1)) → ¬ r < s}

/-- The fiber of `Y` over `x` lies in `(a, b)`. -/
private def inside_omc (Y : Set (Fin (k + 1) → ℝ)) : Set (Fin (k + 2) → ℝ) :=
  {z | ∀ r, (π(π(z)) : Fin k → ℝ) ⊹ r ∈ Y →
    z (Fin.last k).castSucc < r ∧ r < z (Fin.last (k + 1))}

private theorem mem_meets_omc {Y : Set (Fin (k + 1) → ℝ)} {x : Fin k → ℝ} {a b : ℝ} :
    x ⊹ a ⊹ b ∈ meets_omc Y ↔ ∃ r, x ⊹ r ∈ Y ∧ a < r ∧ r < b := by
  simp [meets_omc]

private theorem mem_single_omc {Y : Set (Fin (k + 1) → ℝ)} {x : Fin k → ℝ} {a b : ℝ} :
    x ⊹ a ⊹ b ∈ single_omc Y ↔
      ∀ r s, x ⊹ r ∈ Y → x ⊹ s ∈ Y → a ≤ r → s ≤ b → ¬ r < s := by
  simp [single_omc]

private theorem mem_inside_omc {Y : Set (Fin (k + 1) → ℝ)} {x : Fin k → ℝ} {a b : ℝ} :
    x ⊹ a ⊹ b ∈ inside_omc Y ↔ ∀ r, x ⊹ r ∈ Y → a < r ∧ r < b := by
  simp [inside_omc]

private theorem def_meets_omc {Y : Set (Fin (k + 1) → ℝ)} (hY : M.Def (k + 1) Y) :
    M.Def (k + 2) (meets_omc Y) :=
  def_ex_omc (def_and_omc (def_mem_omc hY (fun _ => coord_omc _) (coord_omc _))
    (def_and_omc (def_lt_omc (coord_omc _) (coord_omc _)) (def_lt_omc (coord_omc _) (coord_omc _))))

private theorem def_single_omc {Y : Set (Fin (k + 1) → ℝ)} (hY : M.Def (k + 1) Y) :
    M.Def (k + 2) (single_omc Y) :=
  def_all_omc (def_all_omc
    (def_imp_omc (def_mem_omc hY (fun _ => coord_omc _) (coord_omc _))
    (def_imp_omc (def_mem_omc hY (fun _ => coord_omc _) (coord_omc _))
    (def_imp_omc (def_le_omc (coord_omc _) (coord_omc _))
    (def_imp_omc (def_le_omc (coord_omc _) (coord_omc _))
    (def_not_omc (def_lt_omc (coord_omc _) (coord_omc _))))))))

private theorem def_inside_omc {Y : Set (Fin (k + 1) → ℝ)} (hY : M.Def (k + 1) Y) :
    M.Def (k + 2) (inside_omc Y) :=
  def_all_omc (def_imp_omc (def_mem_omc hY (fun _ => coord_omc _) (coord_omc _))
    (def_and_omc (def_lt_omc (coord_omc _) (coord_omc _)) (def_lt_omc (coord_omc _) (coord_omc _))))

/-- Right of `a` there is a rational number before all points of a finite set after `a`. -/
private theorem exists_rat_gt_omc {F : Set ℝ} (hF : F.Finite) (a : ℝ) :
    ∃ q : ℚ, a < q ∧ ∀ r ∈ F, a < r → (q : ℝ) < r := by
  have h : ∀ᶠ c in nhdsWithin a (Set.Ioi a), ∀ r ∈ F, a < r → c < r := by
    refine (Filter.eventually_all_finite hF).2 fun r _ => ?_
    by_cases hr : a < r
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with c hc _ using hc
    · exact Filter.Eventually.of_forall fun c h => absurd h hr
  obtain ⟨c, hc, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (Set.mem_Ioi.1 hc)
  exact ⟨q, h1, hsub ⟨h1, h2⟩⟩

/-- Left of `a` there is a rational number after all points of a finite set before `a`. -/
private theorem exists_rat_lt_omc {F : Set ℝ} (hF : F.Finite) (a : ℝ) :
    ∃ q : ℚ, (q : ℝ) < a ∧ ∀ r ∈ F, r < a → r < (q : ℝ) := by
  have h : ∀ᶠ c in nhdsWithin a (Set.Iio a), ∀ r ∈ F, r < a → r < c := by
    refine (Filter.eventually_all_finite hF).2 fun r _ => ?_
    by_cases hr : r < a
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hr)] with c hc _ using hc
    · exact Filter.Eventually.of_forall fun c h => absurd h hr
  obtain ⟨c, hc, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (Set.mem_Iio.1 hc)
  exact ⟨q, h2, hsub ⟨h1, h2⟩⟩

private theorem CD_omc.interior_bad_meets (hCD : CD_omc M (k + 1))
    {Y : Set (Fin (k + 1 + 1) → ℝ)} (hY : M.Def (k + 1 + 1) Y) :
    _root_.interior (bad_omc (meets_omc Y)) = ∅ := by
  refine hCD.interior_bad (def_meets_omc hY) fun x a b h => ?_
  simp only [mem_meets_omc] at h ⊢
  obtain ⟨r, hr, har, hrb⟩ := h
  obtain ⟨p, h1, h2⟩ := exists_rat_btwn har
  obtain ⟨q, h3, h4⟩ := exists_rat_btwn hrb
  refine ⟨p, q, ⟨r, hr, h2, h3⟩, _, Iio_mem_nhds h1, _, Ioi_mem_nhds h4, ?_⟩
  rintro c hc d hd y ⟨s, hs, h5, h6⟩
  exact ⟨s, hs, lt_trans hc h5, lt_trans h6 hd⟩

private theorem CD_omc.interior_bad_single (hCD : CD_omc M (k + 1))
    {Y : Set (Fin (k + 1 + 1) → ℝ)} (hY : M.Def (k + 1 + 1) Y)
    (hfin : ∀ x : Fin (k + 1) → ℝ, {t : ℝ | x ⊹ t ∈ Y}.Finite) :
    _root_.interior (bad_omc (single_omc Y)) = ∅ := by
  refine hCD.interior_bad (def_single_omc hY) fun x a b h => ?_
  simp only [mem_single_omc] at h ⊢
  obtain ⟨p, h1, h2⟩ := exists_rat_lt_omc (hfin x) a
  obtain ⟨q, h3, h4⟩ := exists_rat_gt_omc (hfin x) b
  refine ⟨p, q, fun r s hr hs hpr hsq => ?_, _, Ioi_mem_nhds h1, _, Iio_mem_nhds h3, ?_⟩
  · refine h r s hr hs ?_ ?_
    · by_contra hlt
      exact absurd (h2 r hr (not_le.1 hlt)) (not_lt.2 hpr)
    · by_contra hlt
      exact absurd (h4 s hs (not_le.1 hlt)) (not_lt.2 hsq)
  · intro c hc d hd y hy r s hr hs hcr hsd
    exact hy r s hr hs (le_trans (le_of_lt hc) hcr) (le_trans hsd (le_of_lt hd))

private theorem CD_omc.interior_bad_inside (hCD : CD_omc M (k + 1))
    {Y : Set (Fin (k + 1 + 1) → ℝ)} (hY : M.Def (k + 1 + 1) Y)
    (hfin : ∀ x : Fin (k + 1) → ℝ, {t : ℝ | x ⊹ t ∈ Y}.Finite) :
    _root_.interior (bad_omc (inside_omc Y)) = ∅ := by
  refine hCD.interior_bad (def_inside_omc hY) fun x a b h => ?_
  simp only [mem_inside_omc] at h ⊢
  obtain ⟨p, h1, h2⟩ := exists_rat_gt_omc (hfin x) a
  obtain ⟨q, h3, h4⟩ := exists_rat_lt_omc (hfin x) b
  refine ⟨p, q, fun r hr => ⟨h2 r hr (h r hr).1, h4 r hr (h r hr).2⟩, _, Iio_mem_nhds h1, _,
    Ioi_mem_nhds h3, ?_⟩
  intro c hc d hd y hy r hr
  exact ⟨lt_trans hc (hy r hr).1, lt_trans (hy r hr).2 hd⟩

/-! ### The number of points of a fiber -/

/-- If `F₀` has one point in `(a, b)`, and none of the numbers `a`, `b` is in `F₀`, then `F x` has
exactly one point in `(a, b)` and in `[a, b]` for `x` near `x₀`. -/
private theorem eventually_encard_one_omc {X : Type*} {l : Filter X} {F : X → Set ℝ} {F₀ : Set ℝ}
    (hU : ∀ a b, (∃ r, r ∈ F₀ ∧ a < r ∧ r < b) → ∀ᶠ x in l, ∃ r, r ∈ F x ∧ a < r ∧ r < b)
    (hQ : ∀ a b, (∀ r s, r ∈ F₀ → s ∈ F₀ → a ≤ r → s ≤ b → ¬ r < s) →
      ∀ᶠ x in l, ∀ r s, r ∈ F x → s ∈ F x → a ≤ r → s ≤ b → ¬ r < s)
    {a b e : ℝ} (ha : a ∉ F₀) (hb : b ∉ F₀) (he : F₀ ∩ Set.Ioo a b = {e}) :
    ∀ᶠ x in l, (1 : ℕ∞) ≤ (F x ∩ Set.Ioo a b).encard ∧ (F x ∩ Set.Icc a b).encard ≤ 1 := by
  have heF : e ∈ F₀ ∩ Set.Ioo a b := he ▸ rfl
  -- a point of `F₀` in `[a, b]` is `e`
  have hu : ∀ r ∈ F₀, a ≤ r → r ≤ b → r = e := fun r hr h1 h2 => by
    have : r ∈ F₀ ∩ Set.Ioo a b :=
      ⟨hr, lt_of_le_of_ne h1 fun h => ha (h ▸ hr), lt_of_le_of_ne h2 fun h => hb (h ▸ hr)⟩
    rwa [he] at this
  have hone := hQ a b fun r s hr hs h1 h2 hrs => by
    have e1 := hu r hr h1 (hrs.le.trans h2)
    have e2 := hu s hs (h1.trans hrs.le) h2
    exact absurd hrs (by rw [e1, e2]; exact lt_irrefl e)
  filter_upwards [hU a b ⟨e, heF.1, heF.2.1, heF.2.2⟩, hone] with x h1 h2
  constructor
  · obtain ⟨r, hr, h3, h4⟩ := h1
    exact Set.one_le_encard_iff_nonempty.2 ⟨r, hr, h3, h4⟩
  · refine Set.encard_le_one_iff.2 fun r s hr hs => ?_
    rcases lt_trichotomy r s with h | h | h
    · exact absurd h (h2 r s hr.1 hs.1 hr.2.1 hs.2.2)
    · exact h
    · exact absurd h (h2 s r hs.1 hr.1 hs.2.1 hr.2.2)

/-- Near `x₀` a finite set `F x` has as many points as `F x₀`, if the conditions "`F x` meets
`(a, b)`" and "`F x` has at most one point in `[a, b]`" hold near `x₀` when they hold at `x₀`. -/
private theorem eventually_encard_omc {X : Type*} {l : Filter X} {F : X → Set ℝ} {F₀ : Set ℝ}
    (hfin : F₀.Finite)
    (hU : ∀ a b, (∃ r, r ∈ F₀ ∧ a < r ∧ r < b) → ∀ᶠ x in l, ∃ r, r ∈ F x ∧ a < r ∧ r < b)
    (hQ : ∀ a b, (∀ r s, r ∈ F₀ → s ∈ F₀ → a ≤ r → s ≤ b → ¬ r < s) →
      ∀ᶠ x in l, ∀ r s, r ∈ F x → s ∈ F x → a ≤ r → s ≤ b → ¬ r < s) (n : ℕ) :
    ∀ a b, a ∉ F₀ → b ∉ F₀ → (F₀ ∩ Set.Ioo a b).encard = (n + 1 : ℕ) →
      ∀ᶠ x in l, ((n + 1 : ℕ) : ℕ∞) ≤ (F x ∩ Set.Ioo a b).encard ∧
        (F x ∩ Set.Icc a b).encard ≤ (n + 1 : ℕ) := by
  induction n with
  | zero =>
    intro a b ha hb h
    obtain ⟨e, he⟩ := Set.encard_eq_one.1 (by simpa using h)
    simpa using eventually_encard_one_omc hU hQ ha hb he
  | succ n ih =>
    intro a b ha hb h
    -- the last point `e` of `F₀` in `(a, b)`
    have hne : (F₀ ∩ Set.Ioo a b).Nonempty := by
      rw [← Set.encard_ne_zero, h]
      simp
    obtain ⟨e, heF, hmax⟩ := Set.exists_max_image _ id (hfin.inter_of_left _) hne
    have hrest : ((F₀ ∩ Set.Ioo a b) \ {e}).encard = (n + 1 : ℕ) := by
      have h1 := Set.encard_sdiff_singleton_add_one heF
      rw [h] at h1
      have h2 : ((F₀ ∩ Set.Ioo a b) \ {e}).encard + 1 = ((n + 1 : ℕ) : ℕ∞) + 1 := by
        rw [h1]; push_cast; ring
      exact WithTop.add_right_cancel ENat.one_ne_top h2
    -- a point `c` between `e` and the points before `e`
    obtain ⟨c, hce, hc⟩ := exists_rat_lt_omc hfin e
    have hcF : (c : ℝ) ∉ F₀ := fun h' => absurd (hc _ h' hce) (lt_irrefl _)
    have hset : F₀ ∩ Set.Ioo a c = (F₀ ∩ Set.Ioo a b) \ {e} := by
      ext r
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2, (h3.trans hce).trans heF.2.2⟩, (h3.trans hce).ne⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1.1, h1.2.1, hc r h1.1 (lt_of_le_of_ne (hmax r h1) h2)⟩
    have hac : a < c := by
      have : (F₀ ∩ Set.Ioo a c).Nonempty := by
        rw [← Set.encard_ne_zero, hset, hrest]
        simp
      obtain ⟨r, -, h1, h2⟩ := this
      exact h1.trans h2
    have hset' : F₀ ∩ Set.Ioo c b = {e} := by
      ext r
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine le_antisymm (hmax r ⟨h1, hac.trans h2, h3⟩) ?_
        by_contra hlt
        exact absurd (hc r h1 (not_le.1 hlt)) (not_lt.2 h2.le)
      · rintro rfl
        exact ⟨heF.1, hce, heF.2.2⟩
    have hbase := eventually_encard_one_omc hU hQ hcF hb hset'
    filter_upwards [ih a c ha hcF (hset ▸ hrest), hbase] with x h1 h2
    constructor
    · have hd : Disjoint (F x ∩ Set.Ioo a c) (F x ∩ Set.Ioo (c : ℝ) b) :=
        Set.disjoint_left.2 fun r h3 h4 => absurd (h3.2.2.trans h4.2.1) (lt_irrefl r)
      have hsub : (F x ∩ Set.Ioo a c) ∪ (F x ∩ Set.Ioo (c : ℝ) b) ⊆ F x ∩ Set.Ioo a b := by
        rintro r (h3 | h3)
        · exact ⟨h3.1, h3.2.1, (h3.2.2.trans hce).trans heF.2.2⟩
        · exact ⟨h3.1, hac.trans h3.2.1, h3.2.2⟩
      refine le_trans ?_ (Set.encard_le_encard hsub)
      rw [Set.encard_union_eq hd]
      push_cast
      push_cast at h1
      exact add_le_add h1.1 h2.1
    · have hsub : F x ∩ Set.Icc a b ⊆ (F x ∩ Set.Icc a c) ∪ (F x ∩ Set.Icc (c : ℝ) b) := by
        rintro r ⟨h3, h4, h5⟩
        rcases le_total r c with h6 | h6
        · exact Or.inl ⟨h3, h4, h6⟩
        · exact Or.inr ⟨h3, h6, h5⟩
      refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans ?_)
      push_cast
      push_cast at h1
      exact add_le_add h1.2 h2.2

/-! ### Thin sets lie in a space of smaller dimension -/

/-- The point of a thin set with given other coordinates. -/
private def lift_omc (j : Fin (k + 1)) (g : (Fin k → ℝ) → ℝ) (y : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  j.insertNth (α := fun _ => ℝ) (g y) y

private theorem IsThin_omc.lift_drop {j : Fin (k + 1)} {g : (Fin k → ℝ) → ℝ}
    {T : Set (Fin (k + 1) → ℝ)} (hT : IsThin_omc M j g T) {x : Fin (k + 1) → ℝ} (hx : x ∈ T) :
    lift_omc j g (drop_omc j x) = x := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨a, rfl⟩
  · simp [lift_omc, hT.2.2.2 x hx]
  · simp [lift_omc, drop_omc]

private theorem IsThin_omc.defFunOn_lift {j : Fin (k + 1)} {g : (Fin k → ℝ) → ℝ}
    {T : Set (Fin (k + 1) → ℝ)} (hT : IsThin_omc M j g T) (i : Fin (k + 1)) :
    M.DefFunOn (drop_omc j '' T) fun y => lift_omc j g y i := by
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨a, rfl⟩
  · simpa [lift_omc] using hT.2.1
  · simpa [lift_omc] using DefFunOn.coord (def_drop_omc j hT.1) a

/-- Piecewise continuity on a thin set, from the dimension before. -/
private theorem PC_omc.thin (hPC : PC_omc M k) {j : Fin (k + 1)} {g : (Fin k → ℝ) → ℝ}
    {T : Set (Fin (k + 1) → ℝ)} (hT : IsThin_omc M j g T) {f : (Fin (k + 1) → ℝ) → ℝ}
    (hf : M.DefFunOn T f) :
    ∃ 𝒬 : Set (Set (Fin (k + 1) → ℝ)), 𝒬.Finite ∧
      (∀ P ∈ 𝒬, M.Def (k + 1) P ∧ ContinuousOn f P) ∧ T = ⋃₀ 𝒬 := by
  have hf' : M.DefFunOn (drop_omc j '' T) fun y => f (lift_omc j g y) := by
    refine hf.comp hT.defFunOn_lift (def_drop_omc j hT.1) ?_
    rintro _ ⟨x, hx, rfl⟩
    rwa [hT.lift_drop hx]
  obtain ⟨𝒬, hfin, h1, h2⟩ := hPC _ _ hf'
  refine ⟨(fun P => T ∩ {x | drop_omc j x ∈ P}) '' 𝒬, hfin.image _, ?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    refine ⟨inter hT.1 (comap j.succAbove (h1 P hP).1), ?_⟩
    have h3 : ContinuousOn (fun x => f (lift_omc j g (drop_omc j x)))
        (T ∩ {x | drop_omc j x ∈ P}) :=
      (h1 P hP).2.comp (continuous_drop_omc j).continuousOn fun x hx => hx.2
    refine h3.congr fun x hx => ?_
    dsimp only
    rw [hT.lift_drop hx.1]
  · ext x
    constructor
    · intro hx
      have h3 : drop_omc j x ∈ ⋃₀ 𝒬 := h2 ▸ Set.mem_image_of_mem _ hx
      obtain ⟨P, hP, hxP⟩ := h3
      exact ⟨_, Set.mem_image_of_mem _ hP, hx, hxP⟩
    · rintro ⟨_, ⟨P, hP, rfl⟩, hx, -⟩
      exact hx

/-- The fibers of `Y` over the points of `S` have a bounded number of points. -/
private def Bdd_omc (Y : Set (Fin (k + 1) → ℝ)) (S : Set (Fin k → ℝ)) : Prop :=
  ∃ N : ℕ, ∀ x ∈ S, {t : ℝ | x ⊹ t ∈ Y}.encard ≤ N

private theorem Bdd_omc.union {Y : Set (Fin (k + 1) → ℝ)} {S S' : Set (Fin k → ℝ)}
    (h : Bdd_omc Y S) (h' : Bdd_omc Y S') : Bdd_omc Y (S ∪ S') := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨N', hN'⟩ := h'
  refine ⟨max N N', ?_⟩
  rintro x (hx | hx)
  · exact (hN x hx).trans (by exact_mod_cast le_max_left N N')
  · exact (hN' x hx).trans (by exact_mod_cast le_max_right N N')

private theorem bdd_sUnion_omc {Y : Set (Fin (k + 1) → ℝ)} {𝒯 : Set (Set (Fin k → ℝ))}
    (hfin : 𝒯.Finite) (h : ∀ T ∈ 𝒯, Bdd_omc Y T) : Bdd_omc Y (⋃₀ 𝒯) := by
  induction 𝒯, hfin using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert _ _ ih =>
    rw [Set.sUnion_insert]
    exact (h _ (Set.mem_insert _ _)).union (ih fun T hT => h T (Set.mem_insert_of_mem _ hT))

/-- Uniform finiteness over a thin set, from the dimension before. -/
private theorem UF_omc.thin (hUF : UF_omc M k) {j : Fin (k + 1)} {g : (Fin k → ℝ) → ℝ}
    {T : Set (Fin (k + 1) → ℝ)} (hT : IsThin_omc M j g T) {Y : Set (Fin (k + 1 + 1) → ℝ)}
    (hY : M.Def (k + 1 + 1) Y) (hfin : ∀ x : Fin (k + 1) → ℝ, {t : ℝ | x ⊹ t ∈ Y}.Finite) :
    Bdd_omc Y T := by
  -- the same fibers over the projection of `T`
  have hA := def_over_omc (def_drop_omc j hT.1)
  have hY' : M.Def (k + 1) {z | z ∈ {z : Fin (k + 1) → ℝ | (π(z) : Fin k → ℝ) ∈ drop_omc j '' T} ∧
      lift_omc j g π(z) ⊹ z (Fin.last k) ∈ Y} :=
    preimage hA (defFunOn_sn_omc (fun i => defFunOn_ini_omc (hT.defFunOn_lift i))
      (DefFunOn.coord hA _)) hY
  obtain ⟨N, hN⟩ := hUF _ hY' fun y => (hfin (lift_omc j g y)).subset fun t ht => by
    simpa using ht.2
  refine ⟨N, fun x hx => le_trans (Set.encard_le_encard fun t ht => ?_) (hN (drop_omc j x))⟩
  have h1 : drop_omc j x ∈ drop_omc j '' T := Set.mem_image_of_mem _ hx
  have h2 : x ⊹ t ∈ Y := ht
  refine ⟨by simpa using h1, ?_⟩
  simpa [hT.lift_drop hx] using h2

private theorem CD_omc.bdd_of_interior (hCD : CD_omc M (k + 1)) (hUF : UF_omc M k)
    {Y : Set (Fin (k + 1 + 1) → ℝ)} (hY : M.Def (k + 1 + 1) Y)
    (hfin : ∀ x : Fin (k + 1) → ℝ, {t : ℝ | x ⊹ t ∈ Y}.Finite) {S : Set (Fin (k + 1) → ℝ)}
    (hS : M.Def (k + 1) S) (h0 : _root_.interior S = ∅) : Bdd_omc Y S := by
  obtain ⟨𝒯, h1, h2, rfl⟩ := hCD.exists_thin hS h0
  refine bdd_sUnion_omc h1 fun T hT => ?_
  obtain ⟨j, g, h⟩ := h2 T hT
  exact hUF.thin h hY hfin

/-- Outside the bad sets the number of points of the fiber is locally constant. -/
private theorem eventually_encard_eq_omc {Y : Set (Fin (k + 1) → ℝ)} {x : Fin k → ℝ}
    (hfin : {t : ℝ | x ⊹ t ∈ Y}.Finite) (hne : {t : ℝ | x ⊹ t ∈ Y}.Nonempty)
    (h1 : x ∉ bad_omc (meets_omc Y)) (h2 : x ∉ bad_omc (single_omc Y))
    (h3 : x ∉ bad_omc (inside_omc Y)) :
    ∀ᶠ y in nhds x, {t : ℝ | y ⊹ t ∈ Y}.encard = {t : ℝ | x ⊹ t ∈ Y}.encard := by
  -- an interval that contains the fiber over `x`
  obtain ⟨a, ha⟩ := hfin.bddBelow
  obtain ⟨b, hb⟩ := hfin.bddAbove
  have hab : ∀ r, x ⊹ r ∈ Y → a - 1 < r ∧ r < b + 1 := fun r hr =>
    ⟨by linarith [ha hr], by linarith [hb hr]⟩
  have hI := eventually_of_notMem_bad_omc h3 (mem_inside_omc.2 hab)
  have hsub : ∀ y : Fin k → ℝ, (∀ r, y ⊹ r ∈ Y → a - 1 < r ∧ r < b + 1) →
      {t : ℝ | y ⊹ t ∈ Y} ∩ Set.Ioo (a - 1) (b + 1) = {t : ℝ | y ⊹ t ∈ Y} := fun y hy =>
    Set.inter_eq_left.2 fun r hr => hy r hr
  have hsub' : ∀ y : Fin k → ℝ, (∀ r, y ⊹ r ∈ Y → a - 1 < r ∧ r < b + 1) →
      {t : ℝ | y ⊹ t ∈ Y} ∩ Set.Icc (a - 1) (b + 1) = {t : ℝ | y ⊹ t ∈ Y} := fun y hy =>
    Set.inter_eq_left.2 fun r hr => ⟨(hy r hr).1.le, (hy r hr).2.le⟩
  -- the number of its points
  obtain ⟨n, hn⟩ : ∃ n : ℕ, {t : ℝ | x ⊹ t ∈ Y}.encard = (n + 1 : ℕ) := by
    have h4 := hfin.cast_ncard_eq
    have h5 : {t : ℝ | x ⊹ t ∈ Y}.ncard ≠ 0 := by
      obtain ⟨r, hr⟩ := hne
      exact Set.ncard_ne_zero_of_mem hr hfin
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h5
    exact ⟨n, by rw [← h4, hn]⟩
  have hC := eventually_encard_omc (l := nhds x) (F := fun y => {t : ℝ | y ⊹ t ∈ Y}) hfin
    (fun a b h => (eventually_of_notMem_bad_omc h1 (mem_meets_omc.2 h)).mono fun y hy =>
      mem_meets_omc.1 hy)
    (fun a b h => (eventually_of_notMem_bad_omc h2 (mem_single_omc.2 h)).mono fun y hy =>
      mem_single_omc.1 hy) n (a - 1) (b + 1) (fun h => lt_irrefl _ (hab _ h).1)
    (fun h => lt_irrefl _ (hab _ h).2) (by rw [hsub x hab, hn])
  filter_upwards [hI, hC] with y hy1 hy2
  have hy3 := mem_inside_omc.1 hy1
  rw [hsub y hy3, hsub' y hy3] at hy2
  rw [hn]
  exact le_antisymm hy2.2 hy2.1

/-- **The step of uniform finiteness** (Chapter 3, (2.13)). -/
private theorem UF_omc.succ (hCD : CD_omc M (k + 1)) (hUF : UF_omc M k) : UF_omc M (k + 1) := by
  intro Y hY hfin
  -- over the bad sets
  have b1 := hCD.bdd_of_interior hUF hY hfin (def_bad_omc (def_meets_omc hY))
    (hCD.interior_bad_meets hY)
  have b2 := hCD.bdd_of_interior hUF hY hfin (def_bad_omc (def_single_omc hY))
    (hCD.interior_bad_single hY hfin)
  have b3 := hCD.bdd_of_interior hUF hY hfin (def_bad_omc (def_inside_omc hY))
    (hCD.interior_bad_inside hY hfin)
  -- the rest `E` of the points with a nonempty fiber is a finite union of cells
  have hE : M.Def (k + 1) {x | (∃ t, x ⊹ t ∈ Y) ∧ ¬ x ∈ bad_omc (meets_omc Y) ∧
      ¬ x ∈ bad_omc (single_omc Y) ∧ ¬ x ∈ bad_omc (inside_omc Y)} :=
    def_and_omc (exists_last hY) (def_and_omc (def_not_omc (def_bad_omc (def_meets_omc hY)))
      (def_and_omc (def_not_omc (def_bad_omc (def_single_omc hY)))
        (def_not_omc (def_bad_omc (def_inside_omc hY)))))
  obtain ⟨𝒟, hf, hcell, hU⟩ := hCD.exists_cells hE
  -- the number of points is constant on each of them
  have b4 : Bdd_omc Y (⋃₀ 𝒟) := by
    refine bdd_sUnion_omc hf fun C hC => ?_
    obtain ⟨i, hi⟩ := hcell C hC
    obtain ⟨x, hx⟩ := hi.nonempty
    have hcont : ContinuousOn (fun y : Fin (k + 1) → ℝ => {t : ℝ | y ⊹ t ∈ Y}.ncard) C := by
      intro y hy
      have hy' : y ∈ ⋃₀ 𝒟 := Set.mem_sUnion_of_mem hy hC
      rw [← hU] at hy'
      obtain ⟨h1, h2, h3, h4⟩ := hy'
      refine ContinuousAt.continuousWithinAt ?_
      refine (continuousAt_const (y := {t : ℝ | y ⊹ t ∈ Y}.ncard)).congr ?_
      filter_upwards [eventually_encard_eq_omc (hfin y) h1 h2 h3 h4] with w hw
      rw [Set.ncard, Set.ncard, hw]
    refine ⟨{t : ℝ | x ⊹ t ∈ Y}.ncard, fun y hy => ?_⟩
    rw [hi.isPreconnected.constant hcont hx hy, (hfin y).cast_ncard_eq]
  obtain ⟨N, hN⟩ := ((b1.union b2).union b3).union b4
  refine ⟨N, fun x => ?_⟩
  by_cases hx : x ∈ (bad_omc (meets_omc Y) ∪ bad_omc (single_omc Y) ∪ bad_omc (inside_omc Y)) ∪ ⋃₀ 𝒟
  · exact hN x hx
  · -- otherwise the fiber is empty
    have h0 : {t : ℝ | x ⊹ t ∈ Y} = ∅ := by
      by_contra hne
      refine hx ?_
      rw [← hU]
      by_cases h1 : x ∈ bad_omc (meets_omc Y)
      · exact Or.inl (Or.inl (Or.inl h1))
      by_cases h2 : x ∈ bad_omc (single_omc Y)
      · exact Or.inl (Or.inl (Or.inr h2))
      by_cases h3 : x ∈ bad_omc (inside_omc Y)
      · exact Or.inl (Or.inr h3)
      exact Or.inr ⟨Set.nonempty_iff_ne_empty.2 hne, h1, h2, h3⟩
    rw [h0]
    simp

/-- **The step of piecewise continuity** (Chapter 3, (2.11)). -/
private theorem PC_omc.succ (hCD : CD_omc M (k + 1)) (hPC : PC_omc M k) : PC_omc M (k + 1) := by
  classical
  intro A f hf
  have hA := hf.def_domain
  -- extend `f` by `0`
  have hF : M.DefFunOn Set.univ (A.indicator f) := by
    have h1 : M.DefFunOn A (A.indicator f) :=
      hf.congr fun x hx => (Set.indicator_of_mem hx f).symm
    have h2 : M.DefFunOn Aᶜ (A.indicator f) :=
      (DefFunOn.const (M.compl hA) 0).congr fun x hx => (Set.indicator_of_notMem hx f).symm
    simpa using h1.union h2
  have hY : M.Def (k + 1 + 1) {z | z (Fin.last (k + 1)) = A.indicator f π(z)} := by
    simpa [DefFunOn] using hF
  have hD := def_bad_omc (def_meets_omc hY)
  have hD0 := hCD.interior_bad_meets hY
  set D := bad_omc (meets_omc {z | z (Fin.last (k + 1)) = A.indicator f π(z)}) with hDdef
  -- `f` is continuous outside `D`
  have hc : ∀ x ∉ D, ContinuousAt (A.indicator f) x := by
    intro x hx
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · have h := eventually_of_notMem_bad_omc hx (a := a) (b := A.indicator f x + 1)
        (mem_meets_omc.2 ⟨A.indicator f x, by simp, ha, by linarith⟩)
      filter_upwards [h] with y hy
      obtain ⟨r, hr, h1, -⟩ := mem_meets_omc.1 hy
      have hr' : r = A.indicator f y := by simpa using hr
      exact hr' ▸ h1
    · have h := eventually_of_notMem_bad_omc hx (a := A.indicator f x - 1) (b := b)
        (mem_meets_omc.2 ⟨A.indicator f x, by simp, by linarith, hb⟩)
      filter_upwards [h] with y hy
      obtain ⟨r, hr, -, h1⟩ := mem_meets_omc.1 hy
      have hr' : r = A.indicator f y := by simpa using hr
      exact hr' ▸ h1
  -- `A ∩ D` is a finite union of thin sets
  have hAD : _root_.interior (A ∩ D) = ∅ :=
    Set.eq_empty_of_subset (interior_mono Set.inter_subset_right) hD0
  obtain ⟨𝒯, h1, h2, h3⟩ := hCD.exists_thin (inter hA hD) hAD
  have h4 : ∀ T ∈ 𝒯, ∃ 𝒬 : Set (Set (Fin (k + 1) → ℝ)), 𝒬.Finite ∧
      (∀ P ∈ 𝒬, M.Def (k + 1) P ∧ ContinuousOn f P) ∧ T = ⋃₀ 𝒬 := by
    intro T hT
    obtain ⟨j, g, h⟩ := h2 T hT
    refine hPC.thin h (hf.mono h.1 fun x hx => ?_)
    have : x ∈ ⋃₀ 𝒯 := Set.mem_sUnion_of_mem hx hT
    rw [← h3] at this
    exact this.1
  choose! 𝒬 hQ1 hQ2 hQ3 using h4
  refine ⟨insert (A ∩ Dᶜ) (⋃ T ∈ 𝒯, 𝒬 T), (h1.biUnion hQ1).insert _, ?_, ?_⟩
  · rintro P (rfl | hP)
    · refine ⟨inter hA (M.compl hD), ?_⟩
      have h5 : ContinuousOn (A.indicator f) (A ∩ Dᶜ) := fun x hx =>
        (hc x hx.2).continuousWithinAt
      exact h5.congr fun x hx => (Set.indicator_of_mem hx.1 f).symm
    · obtain ⟨T, hT, hP⟩ := Set.mem_iUnion₂.1 hP
      exact hQ2 T hT P hP
  · have h6 : ⋃₀ (⋃ T ∈ 𝒯, 𝒬 T) = ⋃₀ 𝒯 := by
      ext x
      simp only [Set.mem_sUnion, Set.mem_iUnion]
      constructor
      · rintro ⟨P, ⟨T, hT, hP⟩, hx⟩
        exact ⟨T, hT, by rw [hQ3 T hT]; exact ⟨P, hP, hx⟩⟩
      · rintro ⟨T, hT, hx⟩
        rw [hQ3 T hT] at hx
        obtain ⟨P, hP, hx⟩ := hx
        exact ⟨P, ⟨T, hT, hP⟩, hx⟩
    rw [Set.sUnion_insert, h6, ← h3, Set.union_comm, Set.inter_union_compl]

/-! ### The layers of a definable set with finite fibers

For `Y` with finite fibers the points of `ℝ^(k+1)` are sorted by the number of points of the fiber
below them (the count) and by whether they are in `Y`. These layers are the graphs of the first,
second, … point of the fiber, and the bands between two neighbours. -/

/-- The number of points of the fiber of `Y` over `x` below `r`. -/
private noncomputable def cnt_omc (Y : Set (Fin (k + 1) → ℝ)) (x : Fin k → ℝ) (r : ℝ) : ℕ :=
  ({t : ℝ | x ⊹ t ∈ Y} ∩ Set.Iio r).ncard

section count

variable {Y : Set (Fin (k + 1) → ℝ)} {x : Fin k → ℝ} (hfin : {t : ℝ | x ⊹ t ∈ Y}.Finite)

include hfin

private theorem cnt_mono_omc {r s : ℝ} (h : r ≤ s) : cnt_omc Y x r ≤ cnt_omc Y x s :=
  Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.Iio_subset_Iio h))
    (hfin.inter_of_left _)

private theorem cnt_lt_omc {r s : ℝ} (hr : x ⊹ r ∈ Y) (h : r < s) :
    cnt_omc Y x r < cnt_omc Y x s := by
  refine Set.ncard_lt_ncard ⟨Set.inter_subset_inter_right _ (Set.Iio_subset_Iio h.le), ?_⟩
    (hfin.inter_of_left _)
  intro hsub
  exact lt_irrefl r (hsub ⟨hr, h⟩ : _ ∧ r < r).2

private theorem succ_le_cnt_omc {j : ℕ} {r : ℝ} :
    j + 1 ≤ cnt_omc Y x r ↔ ∃ s, x ⊹ s ∈ Y ∧ s < r ∧ j ≤ cnt_omc Y x s := by
  constructor
  · intro h
    -- take the last point before `r`
    have hf : ({t : ℝ | x ⊹ t ∈ Y} ∩ Set.Iio r).Finite := hfin.inter_of_left _
    have hne : ({t : ℝ | x ⊹ t ∈ Y} ∩ Set.Iio r).Nonempty := by
      refine Set.nonempty_of_ncard_ne_zero ?_
      unfold cnt_omc at h
      omega
    obtain ⟨e, he, hmax⟩ := Set.exists_max_image _ id hf hne
    refine ⟨e, he.1, he.2, ?_⟩
    have h1 : {t : ℝ | x ⊹ t ∈ Y} ∩ Set.Iio e = ({t : ℝ | x ⊹ t ∈ Y} ∩ Set.Iio r) \ {e} := by
      ext s
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, (Set.mem_Iio.1 h2).trans he.2⟩, ne_of_lt h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1.1, lt_of_le_of_ne (hmax s h1) h2⟩
    have h2 := Set.ncard_sdiff_singleton_add_one he hf
    unfold cnt_omc at h ⊢
    rw [h1]
    omega
  · rintro ⟨s, hs, hsr, hj⟩
    exact lt_of_le_of_lt hj (cnt_lt_omc hfin hs hsr)

/-- More than `j` points lie below `r` exactly when the point number `j` lies below `r`. -/
private theorem lt_cnt_omc {j : ℕ} {r : ℝ} :
    j < cnt_omc Y x r ↔ ∃ s, x ⊹ s ∈ Y ∧ s < r ∧ cnt_omc Y x s = j := by
  constructor
  · intro h
    -- the first point `s` with at least `j` points below it
    obtain ⟨s₀, h1, h2, h3⟩ := (succ_le_cnt_omc hfin).1 h
    obtain ⟨s, hs, hmin⟩ := Set.exists_min_image {s | x ⊹ s ∈ Y ∧ s < r ∧ j ≤ cnt_omc Y x s} id
      (hfin.subset fun s hs => hs.1) ⟨s₀, h1, h2, h3⟩
    refine ⟨s, hs.1, hs.2.1, le_antisymm ?_ hs.2.2⟩
    by_contra hlt
    obtain ⟨s', h4, h5, h6⟩ := (succ_le_cnt_omc hfin).1 (Nat.succ_le_of_lt (not_le.1 hlt))
    exact absurd (hmin s' ⟨h4, h5.trans hs.2.1, h6⟩) (not_le.2 h5)
  · rintro ⟨s, hs, hsr, hj⟩
    exact hj ▸ cnt_lt_omc hfin hs hsr

/-- Two points of the fiber with the same count are equal. -/
private theorem eq_of_cnt_omc {r s : ℝ} (hr : x ⊹ r ∈ Y) (hs : x ⊹ s ∈ Y)
    (h : cnt_omc Y x r = cnt_omc Y x s) : r = s := by
  rcases lt_trichotomy r s with h1 | h1 | h1
  · exact absurd h (cnt_lt_omc hfin hr h1).ne
  · exact h1
  · exact absurd h (cnt_lt_omc hfin hs h1).ne'

end count

/-- The layers: `(j, false)` is the graph of the point number `j` of the fiber (from `0`),
`(j, true)` is the band below it. -/
private def lay_omc (Y : Set (Fin (k + 1) → ℝ)) (i : ℕ × Bool) : Set (Fin (k + 1) → ℝ) :=
  {z | (z ∈ Y ↔ i.2 = false) ∧ cnt_omc Y π(z) (z (Fin.last k)) = i.1}

private theorem mem_lay_omc {Y : Set (Fin (k + 1) → ℝ)} {i : ℕ × Bool} {x : Fin k → ℝ} {r : ℝ} :
    x ⊹ r ∈ lay_omc Y i ↔ (x ⊹ r ∈ Y ↔ i.2 = false) ∧ cnt_omc Y x r = i.1 := by
  simp [lay_omc]

private theorem def_le_cnt_omc {Y : Set (Fin (k + 1) → ℝ)} (hY : M.Def (k + 1) Y)
    (hfin : ∀ x : Fin k → ℝ, {t : ℝ | x ⊹ t ∈ Y}.Finite) (j : ℕ) :
    M.Def (k + 1) {z | j ≤ cnt_omc Y π(z) (z (Fin.last k))} := by
  induction j with
  | zero => simpa using univ (M := M) (k + 1)
  | succ j ih =>
    simp only [succ_le_cnt_omc (hfin _)]
    refine def_ex_omc (def_and_omc (def_mem_omc hY (fun _ => coord_omc _) (coord_omc _))
      (def_and_omc (def_lt_omc (coord_omc _) (coord_omc _)) ?_))
    have h := def_mem_omc (k := k + 2) ih (v := fun w => π(π(w))) (t := fun w => w (Fin.last _))
      (fun _ => coord_omc _) (coord_omc _)
    simpa using h

private theorem def_lay_omc {Y : Set (Fin (k + 1) → ℝ)} (hY : M.Def (k + 1) Y)
    (hfin : ∀ x : Fin k → ℝ, {t : ℝ | x ⊹ t ∈ Y}.Finite) (i : ℕ × Bool) :
    M.Def (k + 1) (lay_omc Y i) := by
  have h1 : M.Def (k + 1) {z | cnt_omc Y π(z) (z (Fin.last k)) = i.1} := by
    convert def_and_omc (def_le_cnt_omc hY hfin i.1)
      (def_not_omc (def_le_cnt_omc hY hfin (i.1 + 1))) using 3
    omega
  refine def_and_omc ?_ h1
  rcases i with ⟨j, _ | _⟩
  · simpa using hY
  · simpa using def_not_omc hY

/-- The point number `j` of the fiber. -/
private noncomputable def pt_omc (Y : Set (Fin (k + 1) → ℝ)) (j : ℕ) (x : Fin k → ℝ) : ℝ :=
  sSup {r | x ⊹ r ∈ lay_omc Y (j, false)}

/-- The projection of a set on the first coordinates. -/
private def sh_omc (L : Set (Fin (k + 1) → ℝ)) : Set (Fin k → ℝ) := {x | ∃ r, x ⊹ r ∈ L}

private theorem def_sh_omc {L : Set (Fin (k + 1) → ℝ)} (hL : M.Def (k + 1) L) :
    M.Def k (sh_omc L) := exists_last hL

private theorem pt_eq_omc {Y : Set (Fin (k + 1) → ℝ)} {x : Fin k → ℝ}
    (hfin : {t : ℝ | x ⊹ t ∈ Y}.Finite) {j : ℕ} {r : ℝ} (hr : x ⊹ r ∈ Y)
    (hj : cnt_omc Y x r = j) : pt_omc Y j x = r := by
  have h : {r | x ⊹ r ∈ lay_omc Y (j, false)} = {r} := by
    ext s
    simp only [mem_lay_omc, Set.mem_ofPred_eq, iff_true, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact eq_of_cnt_omc hfin h1 hr (h2.trans hj.symm)
    · rintro rfl
      exact ⟨hr, hj⟩
  rw [pt_omc, h, csSup_singleton]

private theorem pt_spec_omc {Y : Set (Fin (k + 1) → ℝ)} {x : Fin k → ℝ}
    (hfin : {t : ℝ | x ⊹ t ∈ Y}.Finite) {j : ℕ} (hx : x ∈ sh_omc (lay_omc Y (j, false))) :
    x ⊹ pt_omc Y j x ∈ Y ∧ cnt_omc Y x (pt_omc Y j x) = j := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨h1, h2⟩ := mem_lay_omc.1 hr
  have h3 : x ⊹ r ∈ Y := h1.2 rfl
  rw [pt_eq_omc hfin h3 h2]
  exact ⟨h3, h2⟩

/-- The layer `(j, false)` is the graph of the point number `j`. -/
private theorem lay_false_omc {Y : Set (Fin (k + 1) → ℝ)}
    (hfin : ∀ x : Fin k → ℝ, {t : ℝ | x ⊹ t ∈ Y}.Finite) {j : ℕ} {C : Set (Fin k → ℝ)}
    (hC : C ⊆ sh_omc (lay_omc Y (j, false))) :
    lay_omc Y (j, false) ∩ {z | (π(z) : Fin k → ℝ) ∈ C} =
      {z | (fun a : Fin k => z a.castSucc) ∈ C ∧
        z (Fin.last k) = pt_omc Y j fun a : Fin k => z a.castSucc} := by
  ext z
  obtain ⟨x, r, rfl⟩ : ∃ (x : Fin k → ℝ) (r : ℝ), z = x ⊹ r := ⟨_, _, (sn_ini_omc z).symm⟩
  simp only [Set.mem_inter_iff, mem_lay_omc, Set.mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last,
    iff_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, hx⟩
    exact ⟨hx, (pt_eq_omc (hfin x) h1 h2).symm⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨pt_spec_omc (hfin x) (hC hx), hx⟩

private theorem defFunOn_pt_omc {Y : Set (Fin (k + 1) → ℝ)} (hY : M.Def (k + 1) Y)
    (hfin : ∀ x : Fin k → ℝ, {t : ℝ | x ⊹ t ∈ Y}.Finite) (j : ℕ) :
    M.DefFunOn (sh_omc (lay_omc Y (j, false))) (pt_omc Y j) := by
  have h := inter (def_lay_omc hY hfin (j, false))
    (def_over_omc (def_sh_omc (def_lay_omc hY hfin (j, false))))
  rw [lay_false_omc hfin (C := sh_omc (lay_omc Y (j, false))) subset_rfl] at h
  exact h

/-- **The layers over a cell are cells.** -/
private theorem isCell_lay_omc {Y : Set (Fin (k + 1) → ℝ)} (hY : M.Def (k + 1) Y)
    (hfin : ∀ x : Fin k → ℝ, {t : ℝ | x ⊹ t ∈ Y}.Finite) {C : Set (Fin k → ℝ)} {t : Fin k → Bool}
    (hC : M.IsCell k t C) (i : ℕ × Bool)
    (hpart : ∀ j ≤ i.1, C ⊆ sh_omc (lay_omc Y (j, false)) ∨
      Disjoint C (sh_omc (lay_omc Y (j, false))))
    (hcont : ∀ j ≤ i.1, C ⊆ sh_omc (lay_omc Y (j, false)) → ContinuousOn (pt_omc Y j) C)
    (hi : C ⊆ sh_omc (lay_omc Y i)) :
    ∃ t', M.IsCell (k + 1) t' (lay_omc Y i ∩ {z | (π(z) : Fin k → ℝ) ∈ C}) := by
  classical
  have hdef : ∀ j, C ⊆ sh_omc (lay_omc Y (j, false)) → M.DefFunOn C (pt_omc Y j) := fun j h =>
    (defFunOn_pt_omc hY hfin j).mono hC.definable h
  rcases i with ⟨j, _ | _⟩
  · -- a graph
    rw [lay_false_omc hfin hi]
    exact ⟨_, IsCell.graph hC (hdef j hi) (hcont j le_rfl hi)⟩
  · -- a band: the lower function is the point number `j - 1`
    have hlow : ∃ l : Option ((Fin k → ℝ) → ℝ), (∀ f ∈ l, M.DefFunOn C f ∧ ContinuousOn f C) ∧
        (∀ x ∈ C, ∀ r, j ≤ cnt_omc Y x r ↔ ∀ f ∈ l, f x < r) ∧
        ∀ f ∈ l, ∀ x ∈ C, cnt_omc Y x (f x) < j := by
      rcases j with _ | j
      · exact ⟨none, by simp⟩
      · have hsub : C ⊆ sh_omc (lay_omc Y (j, false)) := fun x hx => by
          obtain ⟨r, hr⟩ := hi hx
          have h1 : j < cnt_omc Y x r := by
            rw [(mem_lay_omc.1 hr).2]
            exact Nat.lt_succ_self j
          obtain ⟨s, h2, -, h3⟩ := (lt_cnt_omc (hfin x)).1 h1
          exact ⟨s, mem_lay_omc.2 ⟨by simpa using h2, h3⟩⟩
        refine ⟨some (pt_omc Y j), ?_, ?_, ?_⟩
        · rintro f ⟨⟩
          exact ⟨hdef j hsub, hcont j (Nat.le_succ j) hsub⟩
        · intro x hx r
          have h1 := pt_spec_omc (hfin x) (hsub hx)
          simp only [Option.mem_def, Option.some.injEq, forall_eq']
          constructor
          · intro h
            obtain ⟨s, h2, h3, h4⟩ := (lt_cnt_omc (hfin x)).1 h
            rwa [pt_eq_omc (hfin x) h2 h4]
          · intro h
            exact (lt_cnt_omc (hfin x)).2 ⟨_, h1.1, h, h1.2⟩
        · rintro f ⟨⟩ x hx
          rw [(pt_spec_omc (hfin x) (hsub hx)).2]
          exact Nat.lt_succ_self j
    -- the upper function is the point number `j`, if there is one
    have hup : ∃ u : Option ((Fin k → ℝ) → ℝ), (∀ f ∈ u, M.DefFunOn C f ∧ ContinuousOn f C) ∧
        (∀ x ∈ C, ∀ r, (cnt_omc Y x r ≤ j ∧ ¬ (x ⊹ r ∈ Y ∧ cnt_omc Y x r = j)) ↔
          ∀ f ∈ u, r < f x) ∧
        ∀ f ∈ u, ∀ x ∈ C, cnt_omc Y x (f x) = j := by
      rcases hpart j le_rfl with hsub | hdis
      · refine ⟨some (pt_omc Y j), ?_, ?_, ?_⟩
        · rintro f ⟨⟩
          exact ⟨hdef j hsub, hcont j le_rfl hsub⟩
        · intro x hx r
          have h1 := pt_spec_omc (hfin x) (hsub hx)
          simp only [Option.mem_def, Option.some.injEq, forall_eq']
          constructor
          · rintro ⟨h2, h3⟩
            by_contra hlt
            rcases lt_or_eq_of_le (not_lt.1 hlt) with h4 | h4
            · have := cnt_lt_omc (hfin x) h1.1 h4
              omega
            · rw [h4] at h1
              exact h3 h1
          · intro h
            have h2 := cnt_mono_omc (hfin x) h.le
            refine ⟨h1.2 ▸ h2, fun h3 => ?_⟩
            have := cnt_lt_omc (hfin x) h3.1 h
            omega
        · rintro f ⟨⟩ x hx
          exact (pt_spec_omc (hfin x) (hsub hx)).2
      · refine ⟨none, by simp, fun x hx r => ?_, by simp⟩
        have hno : ∀ s, x ⊹ s ∈ Y → cnt_omc Y x s ≠ j := fun s h1 h2 =>
          Set.disjoint_left.1 hdis hx ⟨s, mem_lay_omc.2 ⟨by simpa using h1, h2⟩⟩
        simp only [Option.mem_def, reduceCtorEq, false_implies, implies_true, iff_true]
        refine ⟨?_, fun h => hno r h.1 h.2⟩
        by_contra hlt
        obtain ⟨s, h1, -, h2⟩ := (lt_cnt_omc (hfin x)).1 (not_le.1 hlt)
        exact hno s h1 h2
    obtain ⟨l, hl1, hl2, hl3⟩ := hlow
    obtain ⟨u, hu1, hu2, hu3⟩ := hup
    have hset : lay_omc Y (j, true) ∩ {z | (π(z) : Fin k → ℝ) ∈ C} =
        {x | (fun j : Fin k => x j.castSucc) ∈ C ∧
          (∀ f ∈ l, (f fun j : Fin k => x j.castSucc) < x (Fin.last k)) ∧
          ∀ g ∈ u, x (Fin.last k) < g fun j : Fin k => x j.castSucc} := by
      ext z
      obtain ⟨x, r, rfl⟩ : ∃ (x : Fin k → ℝ) (r : ℝ), z = x ⊹ r := ⟨_, _, (sn_ini_omc z).symm⟩
      simp only [Set.mem_inter_iff, mem_lay_omc, Set.mem_ofPred_eq, Fin.snoc_castSucc,
        Fin.snoc_last]
      constructor
      · rintro ⟨⟨h1, h2⟩, hx⟩
        have h1' : x ⊹ r ∉ Y := fun h => by simpa using h1.1 h
        exact ⟨hx, (hl2 x hx r).1 h2.ge, (hu2 x hx r).1 ⟨h2.le, fun h => h1' h.1⟩⟩
      · rintro ⟨hx, h1, h2⟩
        have h3 := (hl2 x hx r).2 h1
        have h4 := (hu2 x hx r).2 h2
        have h5 := le_antisymm h4.1 h3
        exact ⟨⟨by simpa using fun h => h4.2 ⟨h, h5⟩, h5⟩, hx⟩
    rw [hset]
    refine ⟨_, IsCell.band hC hl1 hu1 fun f hf g hg x hx => ?_⟩
    by_contra hlt
    have h1 := cnt_mono_omc (hfin x) (not_lt.1 hlt)
    rw [hu3 g hg x hx] at h1
    exact absurd (hl3 f hf x hx) (not_lt.2 h1)

/-! ### The step of the cell decomposition -/

/-- An interval of `ℝ` has finitely many boundary points. -/
private theorem finite_frontier_ordConnected_omc {I : Set ℝ} (hI : I.OrdConnected) :
    (frontier I).Finite := by
  have key : ∀ (a b : ℝ) (J : Set ℝ), Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b →
      (frontier J).Finite := by
    intro a b J h1 h2
    refine (Set.toFinite ({a, b} : Set ℝ)).subset fun x hx => ?_
    have h3 : x ∈ Set.Icc a b := closure_minimal h2 isClosed_Icc hx.1
    have h4 : x ∉ Set.Ioo a b := fun h => hx.2 (interior_maximal h1 isOpen_Ioo h)
    rcases eq_or_lt_of_le h3.1 with h | h
    · exact Or.inl h.symm
    · rcases eq_or_lt_of_le h3.2 with h' | h'
      · exact Or.inr h'
      · exact absurd ⟨h, h'⟩ h4
  rcases hI.isPreconnected.mem_intervals with h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact key _ _ _ Set.Ioo_subset_Icc_self subset_rfl
  · exact key _ _ _ Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self
  · exact key _ _ _ Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self
  · exact key _ _ _ subset_rfl Set.Ioo_subset_Icc_self
  all_goals simp

/-- A connected set that meets `t` and its complement contains a boundary point of `t`. -/
private theorem inter_frontier_nonempty_omc {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsPreconnected s) {p q : X} (hp : p ∈ s) (hq : q ∈ s) (hpt : p ∈ t) (hqt : q ∉ t) :
    (s ∩ frontier t).Nonempty := by
  by_contra hno
  have h : ∀ x ∈ s, x ∉ frontier t := fun x hx hf => hno ⟨x, hx, hf⟩
  have hp' : p ∈ _root_.interior t := by
    by_contra h'
    exact h p hp ⟨subset_closure hpt, h'⟩
  have hq' : q ∈ (_root_.closure t)ᶜ := fun h' => h q hq ⟨h', fun h'' => hqt (interior_subset h'')⟩
  obtain ⟨x, -, h1, h2⟩ := hs _ _ isOpen_interior isClosed_closure.isOpen_compl (fun x hx => by
    by_cases h' : x ∈ _root_.closure t
    · refine Or.inl ?_
      by_contra h''
      exact h x hx ⟨h', h''⟩
    · exact Or.inr h') ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩
  exact h2 (subset_closure (interior_subset h1))

private theorem finite_frontier_omc {A : Set ℝ} (hA : IsFiniteUnionOfIntervals A) :
    (frontier A).Finite := by
  obtain ⟨n, I, hI, rfl⟩ := hA
  have h : ∀ s : Finset (Fin n), (frontier (⋃ j ∈ s, I j)).Finite := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert]
      refine ((finite_frontier_ordConnected_omc (hI a)).union ih).subset ?_
      exact (frontier_union_subset _ _).trans
        (Set.union_subset_union Set.inter_subset_left Set.inter_subset_right)
  simpa using h Finset.univ

/-- The closures of the fibers of a definable set form a definable set. -/
private theorem def_closure_fiber_omc {A : Set (Fin (k + 1) → ℝ)} (hA : M.Def (k + 1) A) :
    M.Def (k + 1) {z | z (Fin.last k) ∈ _root_.closure {t : ℝ | (π(z) : Fin k → ℝ) ⊹ t ∈ A}} := by
  have h : ∀ (S : Set ℝ) (r : ℝ), r ∈ _root_.closure S ↔
      ∀ a b, a < r → r < b → ∃ s, s ∈ S ∧ a < s ∧ s < b := by
    intro S r
    rw [mem_closure_iff_nhds]
    constructor
    · intro h a b ha hb
      obtain ⟨s, hs, hsS⟩ := h _ (Ioo_mem_nhds ha hb)
      exact ⟨s, hsS, hs.1, hs.2⟩
    · intro h t ht
      obtain ⟨a, b, hr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 ht
      obtain ⟨s, hs, h1, h2⟩ := h a b hr.1 hr.2
      exact ⟨s, hsub ⟨h1, h2⟩, hs⟩
  simp only [h]
  exact def_all_omc (def_all_omc
    (def_imp_omc (def_lt_omc (coord_omc _) (coord_omc _))
    (def_imp_omc (def_lt_omc (coord_omc _) (coord_omc _))
    (def_ex_omc (def_and_omc (def_mem_omc hA (fun _ => coord_omc _) (coord_omc _))
      (def_and_omc (def_lt_omc (coord_omc _) (coord_omc _))
        (def_lt_omc (coord_omc _) (coord_omc _))))))))

/-- The boundary points of the fibers of a definable set form a definable set. -/
private theorem def_frontier_fiber_omc {A : Set (Fin (k + 1) → ℝ)} (hA : M.Def (k + 1) A) :
    M.Def (k + 1) {z | z (Fin.last k) ∈ frontier {t : ℝ | (π(z) : Fin k → ℝ) ⊹ t ∈ A}} := by
  simp only [frontier_eq_closure_inter_closure]
  exact def_and_omc (def_closure_fiber_omc hA) (def_closure_fiber_omc (M.compl hA))

/-- Two points of the same layer over the same point are both in `A` or both not in `A`, if the
fiber of `Y` contains the boundary points of the fiber of `A`. -/
private theorem lay_mem_iff_omc {Y A : Set (Fin (k + 1) → ℝ)} {x : Fin k → ℝ}
    (hfin : {t : ℝ | x ⊹ t ∈ Y}.Finite) (hA : ∀ r ∈ frontier {t : ℝ | x ⊹ t ∈ A}, x ⊹ r ∈ Y)
    {i : ℕ × Bool} {r s : ℝ} (hr : x ⊹ r ∈ lay_omc Y i) (hs : x ⊹ s ∈ lay_omc Y i)
    (h : x ⊹ r ∈ A) : x ⊹ s ∈ A := by
  obtain ⟨h1, h2⟩ := mem_lay_omc.1 hr
  obtain ⟨h3, h4⟩ := mem_lay_omc.1 hs
  by_cases hi : i.2 = false
  · rwa [← eq_of_cnt_omc hfin (h1.2 hi) (h3.2 hi) (h2.trans h4.symm)]
  · -- in a band there is no boundary point between `r` and `s`
    by_contra hsA
    have hr' : x ⊹ r ∉ Y := fun h => hi (h1.1 h)
    have hs' : x ⊹ s ∉ Y := fun h => hi (h3.1 h)
    obtain ⟨c, hc, hcA⟩ : (Set.uIcc r s ∩ frontier {t : ℝ | x ⊹ t ∈ A}).Nonempty :=
      inter_frontier_nonempty_omc isPreconnected_uIcc Set.left_mem_uIcc Set.right_mem_uIcc h hsA
    have hcY := hA c hcA
    have key : ∀ {p q : ℝ}, x ⊹ p ∉ Y → x ⊹ q ∉ Y → cnt_omc Y x p = cnt_omc Y x q →
        c ∈ Set.Icc p q → False := by
      intro p q hp hq hpq hc
      have h5 : c < q := lt_of_le_of_ne hc.2 fun h => hq (h ▸ hcY)
      have h6 := cnt_lt_omc hfin hcY h5
      have h7 := cnt_mono_omc hfin hc.1
      omega
    rcases le_total r s with h5 | h5
    · rw [Set.uIcc_of_le h5] at hc
      exact key hr' hs' (h2.trans h4.symm) hc
    · rw [Set.uIcc_of_ge h5] at hc
      exact key hs' hr' (h4.trans h2.symm) hc

/-- **The step of the cell decomposition** (Chapter 3, (2.11)). -/
private theorem CD_omc.succ (hCD : CD_omc M k) (hPC : PC_omc M k) (hUF : UF_omc M k) :
    CD_omc M (k + 1) := by
  intro 𝒜 h𝒜 hdef
  -- the boundary points of the fibers
  let Y : Set (Fin (k + 1) → ℝ) :=
    ⋃ A ∈ 𝒜, {z | z (Fin.last k) ∈ frontier {t : ℝ | (π(z) : Fin k → ℝ) ⊹ t ∈ A}}
  have hmem : ∀ (x : Fin k → ℝ) (t : ℝ),
      x ⊹ t ∈ Y ↔ ∃ A ∈ 𝒜, t ∈ frontier {t : ℝ | x ⊹ t ∈ A} := by
    intro x t
    simp [Y]
  have hY : M.Def (k + 1) Y := by
    have h := biUnion (M := M) h𝒜.toFinset
      (A := fun A : Set (Fin (k + 1) → ℝ) =>
        {z | z (Fin.last k) ∈ frontier {t : ℝ | (π(z) : Fin k → ℝ) ⊹ t ∈ A}})
      fun A hA => def_frontier_fiber_omc (hdef A (h𝒜.mem_toFinset.1 hA))
    simpa [Y] using h
  have hfin : ∀ x : Fin k → ℝ, {t : ℝ | x ⊹ t ∈ Y}.Finite := by
    intro x
    have h : {t : ℝ | x ⊹ t ∈ Y} = ⋃ A ∈ 𝒜, frontier {t : ℝ | x ⊹ t ∈ A} := by
      ext t
      simp only [Set.mem_ofPred_eq, hmem, Set.mem_iUnion, exists_prop]
    rw [h]
    exact h𝒜.biUnion fun A hA => finite_frontier_omc (tame_fiber (hdef A hA) x)
  clear_value Y
  -- uniform finiteness bounds the number of the layers
  obtain ⟨N, hN⟩ := hUF Y hY hfin
  have hcnt : ∀ x r, cnt_omc Y x r ≤ N := by
    intro x r
    refine (Set.ncard_le_ncard Set.inter_subset_left (hfin x)).trans ?_
    have := hN x
    rw [← (hfin x).cast_ncard_eq] at this
    exact_mod_cast this
  have hidx : {i : ℕ × Bool | i.1 ≤ N}.Finite := by
    refine ((Set.finite_Iic N).prod (Set.finite_univ (α := Bool))).subset ?_
    intro i hi
    exact ⟨hi, Set.mem_univ _⟩
  -- the pieces of continuity of the points of the fiber
  choose 𝒬 hQ1 hQ2 hQ3 using fun j => hPC _ _ (defFunOn_pt_omc hY hfin j)
  -- the decomposition of `ℝ^k`
  have hlay := def_lay_omc hY hfin
  obtain ⟨𝒟, hD, hpart⟩ := hCD
    (((fun i => sh_omc (lay_omc Y i)) '' {i | i.1 ≤ N} ∪
      Set.image2 (fun i A => sh_omc (lay_omc Y i ∩ A)) {i | i.1 ≤ N} 𝒜) ∪ ⋃ j ∈ Set.Iic N, 𝒬 j)
    (((hidx.image _).union (hidx.image2 _ h𝒜)).union
      ((Set.finite_Iic N).biUnion fun j _ => hQ1 j)) (by
      rintro S ((⟨i, -, rfl⟩ | ⟨i, -, A, hA, rfl⟩) | hS)
      · exact def_sh_omc (hlay i)
      · exact def_sh_omc (inter (hlay i) (hdef A hA))
      · obtain ⟨j, -, hS⟩ := Set.mem_iUnion₂.1 hS
        exact (hQ2 j S hS).1)
  have hp1 : ∀ i : ℕ × Bool, i.1 ≤ N → ∀ C ∈ 𝒟, C ⊆ sh_omc (lay_omc Y i) ∨
      Disjoint C (sh_omc (lay_omc Y i)) := fun i hi =>
    hpart _ (Or.inl (Or.inl ⟨i, hi, rfl⟩))
  have hp2 : ∀ i : ℕ × Bool, i.1 ≤ N → ∀ A ∈ 𝒜, ∀ C ∈ 𝒟, C ⊆ sh_omc (lay_omc Y i ∩ A) ∨
      Disjoint C (sh_omc (lay_omc Y i ∩ A)) := fun i hi A hA =>
    hpart _ (Or.inl (Or.inr ⟨i, hi, A, hA, rfl⟩))
  have hp3 : ∀ j ≤ N, ∀ P ∈ 𝒬 j, ∀ C ∈ 𝒟, C ⊆ P ∨ Disjoint C P := fun j hj P hP =>
    hpart _ (Or.inr (Set.mem_iUnion₂.2 ⟨j, hj, hP⟩))
  obtain ⟨hf, hcell, hdisj, hunion⟩ := hD.facts_omc
  -- a layer that has a point over a cell has points over the whole cell
  have hsub : ∀ C ∈ 𝒟, ∀ i : ℕ × Bool, i.1 ≤ N →
      (lay_omc Y i ∩ {z | (π(z) : Fin k → ℝ) ∈ C}).Nonempty → C ⊆ sh_omc (lay_omc Y i) := by
    rintro C hC i hi ⟨z, hz, hzC⟩
    refine (hp1 i hi C hC).resolve_right fun h => Set.disjoint_left.1 h hzC ?_
    exact ⟨z (Fin.last k), by rwa [sn_ini_omc]⟩
  -- the projection of a new cell
  have hproj : ∀ C ∈ 𝒟, ∀ i : ℕ × Bool, i.1 ≤ N →
      (lay_omc Y i ∩ {z | (π(z) : Fin k → ℝ) ∈ C}).Nonempty →
      (fun (z : Fin (k + 1) → ℝ) (a : Fin k) => z a.castSucc) ''
        (lay_omc Y i ∩ {z | (π(z) : Fin k → ℝ) ∈ C}) = C := by
    intro C hC i hi hne
    refine Set.Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
      exact hz
    · obtain ⟨r, hr⟩ := hsub C hC i hi hne hx
      exact ⟨x ⊹ r, ⟨hr, by simpa using hx⟩, by simp⟩
  -- the cell of a point
  have hcover : ∀ z : Fin (k + 1) → ℝ, ∃ C ∈ 𝒟, ∃ i : ℕ × Bool, i.1 ≤ N ∧
      z ∈ lay_omc Y i ∩ {z | (π(z) : Fin k → ℝ) ∈ C} := by
    classical
    intro z
    obtain ⟨C, hC, hz⟩ := Set.mem_sUnion.1 (hunion ▸ Set.mem_univ (π(z) : Fin k → ℝ))
    refine ⟨C, hC, (cnt_omc Y π(z) (z (Fin.last k)), if z ∈ Y then false else true), hcnt _ _,
      ⟨?_, rfl⟩, hz⟩
    by_cases h : z ∈ Y <;> simp [h]
  refine ⟨{D | D.Nonempty ∧ ∃ C ∈ 𝒟, ∃ i : ℕ × Bool, i.1 ≤ N ∧
    D = lay_omc Y i ∩ {z | (π(z) : Fin k → ℝ) ∈ C}}, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- finitely many
    refine (hf.image2 (fun C i => lay_omc Y i ∩ {z | (π(z) : Fin k → ℝ) ∈ C}) hidx).subset ?_
    rintro D ⟨-, C, hC, i, hi, rfl⟩
    exact ⟨C, hC, i, hi, rfl⟩
  · -- cells
    rintro D ⟨hne, C, hC, i, hi, rfl⟩
    obtain ⟨t, ht⟩ := hcell C hC
    refine isCell_lay_omc hY hfin ht i (fun j hj => hp1 (j, false) (hj.trans hi) C hC) ?_
      (hsub C hC i hi hne)
    intro j hj hCj
    obtain ⟨x, hx⟩ := ht.nonempty
    have h1 := hCj hx
    rw [hQ3 j] at h1
    obtain ⟨P, hP, hxP⟩ := h1
    exact (hQ2 j P hP).2.mono ((hp3 j (hj.trans hi) P hP C hC).resolve_right fun h =>
      Set.disjoint_left.1 h hx hxP)
  · -- pairwise disjoint
    rintro D ⟨-, C, hC, i, hi, rfl⟩ D' ⟨-, C', hC', i', hi', rfl⟩ hne
    refine Set.disjoint_left.2 ?_
    rintro z ⟨hz, hzC⟩ ⟨hz', hzC'⟩
    refine hne ?_
    have h1 : C = C' := by
      by_contra h
      exact Set.disjoint_left.1 (hdisj hC hC' h) hzC hzC'
    have h2 : i = i' := by
      refine Prod.ext (hz.2.symm.trans hz'.2) ?_
      have h3 : i.2 = false ↔ i'.2 = false := hz.1.symm.trans hz'.1
      revert h3
      cases i.2 <;> cases i'.2 <;> simp
    rw [h1, h2]
  · -- the union
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨C, hC, i, hi, hz⟩ := hcover z
    exact ⟨_, ⟨⟨z, hz⟩, C, hC, i, hi, rfl⟩, hz⟩
  · -- the projections are the cells of `𝒟`
    convert hD using 1
    ext C
    constructor
    · rintro ⟨_, ⟨hne, C, hC, i, hi, rfl⟩, rfl⟩
      dsimp only
      rwa [hproj C hC i hi hne]
    · intro hC
      obtain ⟨t, ht⟩ := hcell C hC
      obtain ⟨x, hx⟩ := ht.nonempty
      obtain ⟨C', hC', i, hi, hz⟩ := hcover (x ⊹ 0)
      have hxC' : x ∈ C' := by simpa using hz.2
      have h1 : C' = C := by
        by_contra h
        exact Set.disjoint_left.1 (hdisj hC' hC h) hxC' hx
      subst h1
      exact ⟨_, ⟨⟨_, hz⟩, C', hC', i, hi, rfl⟩, hproj C' hC' i hi ⟨_, hz⟩⟩
  · -- every set `A` is partitioned
    rintro A hA D ⟨-, C, hC, i, hi, rfl⟩
    have hAY : ∀ x : Fin k → ℝ, ∀ r ∈ frontier {t : ℝ | x ⊹ t ∈ A}, x ⊹ r ∈ Y := fun x r hr =>
      (hmem x r).2 ⟨A, hA, hr⟩
    rcases hp2 i hi A hA C hC with h | h
    · left
      rintro z ⟨hz, hzC⟩
      obtain ⟨r, hr, hrA⟩ := h hzC
      have := lay_mem_iff_omc (hfin π(z)) (hAY π(z)) hr
        (s := z (Fin.last k)) (by rwa [sn_ini_omc]) hrA
      rwa [sn_ini_omc] at this
    · right
      refine Set.disjoint_left.2 ?_
      rintro z ⟨hz, hzC⟩ hzA
      exact Set.disjoint_left.1 h hzC ⟨z (Fin.last k), by rw [sn_ini_omc]; exact ⟨hz, hzA⟩⟩

/-! ### The induction -/

/-- A subset of `ℝ^0` is empty or everything. -/
private theorem subset_or_disjoint_zero_omc (C A : Set (Fin 0 → ℝ)) : C ⊆ A ∨ Disjoint C A := by
  by_cases h : ∃ x, x ∈ A
  · obtain ⟨x, hx⟩ := h
    exact Or.inl fun y _ => Subsingleton.elim x y ▸ hx
  · exact Or.inr (Set.disjoint_left.2 fun x _ hx => h ⟨x, hx⟩)

/-- **The simultaneous induction:** cell decomposition, piecewise continuity and uniform finiteness
in every dimension. -/
private theorem main_omc (M : OMinimalStructure) (k : ℕ) :
    CD_omc M k ∧ PC_omc M k ∧ UF_omc M k := by
  induction k with
  | zero =>
    refine ⟨fun 𝒜 _ _ => ⟨{Set.univ}, rfl, fun A _ C _ => subset_or_disjoint_zero_omc C A⟩, ?_, ?_⟩
    · -- every function on a point is continuous
      intro A f hf
      exact ⟨{A}, Set.finite_singleton A, by
        rintro P rfl
        exact ⟨hf.def_domain, Set.subsingleton_of_subsingleton.continuousOn f⟩,
        (Set.sUnion_singleton A).symm⟩
    · -- one fiber
      intro Y _ hfin
      refine ⟨{t : ℝ | (0 : Fin 0 → ℝ) ⊹ t ∈ Y}.ncard, fun x => ?_⟩
      obtain rfl : x = 0 := Subsingleton.elim _ _
      exact (hfin 0).cast_ncard_eq.ge
  | succ k ih =>
    obtain ⟨hCD, hPC, hUF⟩ := ih
    have h := hCD.succ hPC hUF
    exact ⟨h, hPC.succ h, hUF.succ h⟩

/-! ### The theorems -/

/-- **Uniform finiteness** (Chapter 3, (2.13)): if all fibers of a definable set are finite, one
number bounds the number of their elements. -/
theorem exists_bound_fiber {A : Set (Fin (k + 1) → ℝ)} (hA : M.Def (k + 1) A)
    (hfin : ∀ x : Fin k → ℝ, {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ A}.Finite) :
    ∃ N : ℕ, ∀ x : Fin k → ℝ, {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ A}.encard ≤ N := by
  exact (main_omc M k).2.2 A hA hfin

/-- **The cell decomposition theorem** (Chapter 3, (2.11), first part): for finitely many definable
subsets of `ℝ^k` there is a decomposition of `ℝ^k` that partitions each of them. -/
theorem exists_isDecomposition {𝒜 : Set (Set (Fin k → ℝ))} (h𝒜 : 𝒜.Finite)
    (hdef : ∀ A ∈ 𝒜, M.Def k A) :
    ∃ 𝒟, M.IsDecomposition k 𝒟 ∧ ∀ A ∈ 𝒜, ∀ C ∈ 𝒟, C ⊆ A ∨ Disjoint C A := by
  exact (main_omc M k).1 𝒜 h𝒜 hdef

/-- **Piecewise continuity** (Chapter 3, (2.11), second part): for a definable function `f` on `A`
there is a decomposition of `ℝ^k` that partitions `A` such that `f` is continuous on every cell of
it in `A`. -/
theorem exists_isDecomposition_continuousOn {A : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → ℝ}
    (hf : M.DefFunOn A f) :
    ∃ 𝒟, M.IsDecomposition k 𝒟 ∧ (∀ C ∈ 𝒟, C ⊆ A ∨ Disjoint C A) ∧
      ∀ C ∈ 𝒟, C ⊆ A → ContinuousOn f C := by
  obtain ⟨hCD, hPC, -⟩ := main_omc M k
  obtain ⟨𝒬, hfin, h1, h2⟩ := hPC A f hf
  -- a decomposition that partitions `A` and the pieces of continuity
  obtain ⟨𝒟, hD, hpart⟩ := hCD (insert A 𝒬) (hfin.insert A) (by
    rintro B (rfl | hB)
    · exact hf.def_domain
    · exact (h1 B hB).1)
  refine ⟨𝒟, hD, hpart A (Set.mem_insert _ _), fun C hC hCA => ?_⟩
  obtain ⟨i, hi⟩ := hD.facts_omc.2.1 C hC
  obtain ⟨x, hx⟩ := hi.nonempty
  have hxA := hCA hx
  rw [h2] at hxA
  obtain ⟨P, hP, hxP⟩ := hxA
  exact (h1 P hP).2.mono ((hpart P (Set.mem_insert_of_mem _ hP) C hC).resolve_right fun h =>
    Set.disjoint_left.1 h hx hxP)

/-- A definable set is a union of finitely many cells. -/
theorem exists_cells {A : Set (Fin k → ℝ)} (hA : M.Def k A) :
    ∃ 𝒟 : Set (Set (Fin k → ℝ)), 𝒟.Finite ∧ (∀ C ∈ 𝒟, ∃ i, M.IsCell k i C) ∧ A = ⋃₀ 𝒟 := by
  exact (main_omc M k).1.exists_cells hA

end OMinimalStructure

end Skips
