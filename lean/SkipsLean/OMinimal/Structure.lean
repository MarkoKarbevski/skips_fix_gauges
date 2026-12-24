import SkipsLean.Imports

/-!
# O-minimal structures on the real field

Appendix to the library. The skips paper uses a theorem of o-minimal geometry (Lemma A.23, the
closure of a definable set) for the limits of skipless networks. The main line of the library does
not need it: `SkipsLean/Tame/` proves the property that the paper uses from Khovanskii's bound. This
folder follows the paper's own route, after L. van den Dries, *Tame Topology and O-minimal
Structures* (1998), Chapters 1 to 4.

This file: the definition (Definition A.20 of the skips paper), definable functions, and the
operations that keep definable sets and functions.
-/

namespace Skips

open Set

/-- A finite union of points and intervals of `ℝ`. (A set is order-connected if it contains every
number between two of its elements: these are the intervals of all kinds, the points and the empty
set.) -/
def IsFiniteUnionOfIntervals (A : Set ℝ) : Prop :=
  ∃ (n : ℕ) (I : Fin n → Set ℝ), (∀ j, (I j).OrdConnected) ∧ A = ⋃ j, I j

/-- **An o-minimal structure on the real field** (Definition A.20 of the skips paper): for every `k`
a collection of subsets of `ℝ^k`, the definable sets. (i) Finite unions, finite intersections and
complements of definable sets are definable, with `A` also `ℝ × A` and `A × ℝ`, and the projection
of a definable subset of `ℝ^(k+1)` on its first `k` coordinates. (ii) `{x : x_1 = x_k}`,
`{(x, y) : x < y}` and the graphs of addition and multiplication are definable. (iii) The definable
subsets of `ℝ` are exactly the finite unions of points and intervals. (Finite intersections follow
from unions and complements.) -/
structure OMinimalStructure where
  /-- `Def k A`: the subset `A` of `ℝ^k` is definable -/
  Def : (k : ℕ) → Set (Fin k → ℝ) → Prop
  empty : ∀ k, Def k ∅
  union : ∀ {k A B}, Def k A → Def k B → Def k (A ∪ B)
  compl : ∀ {k A}, Def k A → Def k Aᶜ
  /-- `ℝ × A` -/
  prod_left : ∀ {k A}, Def k A → Def (k + 1) {x | (fun i : Fin k => x i.succ) ∈ A}
  /-- `A × ℝ` -/
  prod_right : ∀ {k A}, Def k A → Def (k + 1) {x | (fun i : Fin k => x i.castSucc) ∈ A}
  /-- the projection on the first `k` coordinates -/
  proj : ∀ {k A}, Def (k + 1) A → Def k ((fun x (i : Fin k) => x i.castSucc) '' A)
  diag : ∀ k, Def (k + 1) {x | x 0 = x (Fin.last k)}
  lt : Def 2 {x | x 0 < x 1}
  add : Def 3 {x | x 0 + x 1 = x 2}
  mul : Def 3 {x | x 0 * x 1 = x 2}
  tame : ∀ A : Set ℝ, Def 1 {x | x 0 ∈ A} ↔ IsFiniteUnionOfIntervals A

namespace OMinimalStructure

variable (M : OMinimalStructure) {k m : ℕ}

/-- **A definable function** on the set `A ⊆ ℝ^k`: its graph over `A` is a definable subset of
`ℝ^(k+1)`. The values of `f` outside `A` play no role. -/
def DefFunOn (A : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → ℝ) : Prop :=
  M.Def (k + 1) {z | (fun i : Fin k => z i.castSucc) ∈ A ∧
    z (Fin.last k) = f fun i : Fin k => z i.castSucc}

/-! ### Definable sets -/

variable {M}

theorem univ (k : ℕ) : M.Def k Set.univ := by
  rw [← Set.compl_empty]
  exact M.compl (M.empty k)

theorem inter {A B : Set (Fin k → ℝ)} (hA : M.Def k A) (hB : M.Def k B) : M.Def k (A ∩ B) := by
  rw [Set.inter_eq_compl_compl_union_compl]
  exact M.compl (M.union (M.compl hA) (M.compl hB))

theorem biUnion {ι : Type*} (s : Finset ι) {A : ι → Set (Fin k → ℝ)}
    (hA : ∀ i ∈ s, M.Def k (A i)) : M.Def k (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using M.empty k
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact M.union (hA a (Finset.mem_insert_self a s))
      (ih fun i hi => hA i (Finset.mem_insert_of_mem hi))

theorem biInter {ι : Type*} (s : Finset ι) {A : ι → Set (Fin k → ℝ)}
    (hA : ∀ i ∈ s, M.Def k (A i)) : M.Def k (⋂ i ∈ s, A i) := by
  have h := M.compl (biUnion s fun i hi => M.compl (hA i hi))
  simpa only [Set.compl_iUnion, compl_compl] using h

/-- Finite intersections, for a condition that depends on an index of a finite type. -/
private theorem forall_fin_os {ι : Type*} [Fintype ι] {P : ι → (Fin k → ℝ) → Prop}
    (h : ∀ i, M.Def k {x | P i x}) : M.Def k {x | ∀ i, P i x} := by
  have h' := biInter (M := M) Finset.univ fun i _ => h i
  have e : {x | ∀ i, P i x} = ⋂ i ∈ (Finset.univ : Finset ι), {x | P i x} := by
    ext x; simp
  rw [e]; exact h'

/-- The set `{z ∈ ℝ^n | z_i = z_j}` for `i < j`: it is `ℝ^i × diag × ℝ^(n-1-j)`. -/
private theorem setOf_coord_eq_of_lt_os :
    ∀ (n : ℕ) (i j : Fin n), i < j → M.Def n {z | z i = z j} := by
  intro n
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
    intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.cases with
      | zero => exact M.diag n
      | succ i =>
        -- both coordinates are successors: `ℝ ×` the set in `ℝ^n`
        obtain ⟨j, hj⟩ : ∃ j : Fin n, j.succ = Fin.last n :=
          Fin.exists_succ_eq.2 (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hij))
        rw [← hj] at hij ⊢
        exact M.prod_left (ih i j (Fin.succ_lt_succ_iff.1 hij))
    | cast j =>
      -- neither coordinate is the last one: the set in `ℝ^n` `× ℝ`
      obtain ⟨i, rfl⟩ : ∃ i' : Fin n, i'.castSucc = i :=
        Fin.exists_castSucc_eq.2 (ne_of_lt (lt_of_lt_of_le hij (Fin.le_last _)))
      exact M.prod_right (ih i j (Fin.castSucc_lt_castSucc_iff.1 hij))

/-- The set `{z ∈ ℝ^n | z_i = z_j}`. -/
private theorem setOf_coord_eq_os (i j : Fin m) : M.Def m {z | z i = z j} := by
  rcases lt_trichotomy i j with h | h | h
  · exact setOf_coord_eq_of_lt_os m i j h
  · subst h; simpa using univ (M := M) m
  · have h' := setOf_coord_eq_of_lt_os (M := M) m j i h
    simpa only [eq_comm] using h'

/-- `ℝ^m × A`, by adding the coordinates on the left one at a time. -/
private theorem prod_left_iter_os {A : Set (Fin k → ℝ)} (hA : M.Def k A) (m : ℕ) :
    M.Def (k + m) {z | (fun i => z (Fin.addNat i m)) ∈ A} := by
  induction m with
  | zero => exact hA
  | succ m ih => exact M.prod_left ih

/-- `ℝ^m × A` as a subset of `ℝ^(m+k)`. -/
private theorem prod_univ_os {A : Set (Fin k → ℝ)} (hA : M.Def k A) (m : ℕ) :
    M.Def (m + k) {z | (fun i => z (Fin.natAdd m i)) ∈ A} := by
  have h : ∀ n (h : n = k + m),
      M.Def n {z | (fun i => z (Fin.cast h.symm (Fin.addNat i m))) ∈ A} := by
    intro n h; subst h; exact prod_left_iter_os hA m
  have e : ∀ i : Fin k, Fin.natAdd m i = Fin.cast (Nat.add_comm m k).symm (Fin.addNat i m) := by
    intro i; ext; simp
  simp only [e]
  exact h (m + k) (Nat.add_comm m k)

/-- The projection of a subset of `ℝ^(m+k)` on the first `m` coordinates. -/
private theorem image_castAdd_os : ∀ (k : ℕ) {B : Set (Fin (m + k) → ℝ)}, M.Def (m + k) B →
    M.Def m ((fun z i => z (Fin.castAdd k i)) '' B) := by
  intro k
  induction k with
  | zero => intro B hB; simpa using hB
  | succ k ih =>
    intro B hB
    have h := ih (M.proj hB)
    rw [Set.image_image] at h
    exact h

/-- The points whose coordinates `σ 0, …, σ (k-1)` form a point of `A` (coordinates may be repeated,
permuted, or added). -/
theorem comap (σ : Fin k → Fin m) {A : Set (Fin k → ℝ)} (hA : M.Def k A) :
    M.Def m {x | (fun i => x (σ i)) ∈ A} := by
  -- the projection of `{(x, y) | y ∈ A, y_i = x_(σ i)}` on the coordinates of `x`
  have h := image_castAdd_os (M := M) (m := m) k (inter (prod_univ_os hA m)
    (forall_fin_os fun i : Fin k =>
      setOf_coord_eq_os (Fin.natAdd m i) (Fin.castAdd k (σ i))))
  convert h using 1
  ext x
  constructor
  · intro hx
    refine ⟨Fin.append x fun i => x (σ i), ⟨?_, fun i => ?_⟩, ?_⟩
    · simpa using hx
    · simp
    · ext i; simp
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    have e : (fun i => z (Fin.castAdd k (σ i))) = fun i => z (Fin.natAdd m i) :=
      funext fun i => (hz' i).symm
    show (fun i => z (Fin.castAdd k (σ i))) ∈ A
    rw [e]; exact hz

/-- The projection of `A` on the coordinates `σ 0, …, σ (k-1)`. -/
theorem image_comap (σ : Fin k → Fin m) {A : Set (Fin m → ℝ)} (hA : M.Def m A) :
    M.Def k ((fun x i => x (σ i)) '' A) := by
  -- the projection of `{(y, x) | x ∈ A, y_i = x_(σ i)}` on the coordinates of `y`
  have h := image_castAdd_os (M := M) (m := k) m (inter (prod_univ_os hA k)
    (forall_fin_os fun i : Fin k =>
      setOf_coord_eq_os (Fin.castAdd m i) (Fin.natAdd k (σ i))))
  convert h using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Fin.append (fun i => x (σ i)) x, ⟨?_, fun i => ?_⟩, ?_⟩
    · simpa using hx
    · simp
    · ext i; simp
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact ⟨_, hz, funext fun i => (hz' i).symm⟩

/-- "There is a `t`". -/
theorem exists_last {A : Set (Fin (k + 1) → ℝ)} (hA : M.Def (k + 1) A) :
    M.Def k {x | ∃ t : ℝ, Fin.snoc (α := fun _ => ℝ) x t ∈ A} := by
  convert M.proj hA using 1
  ext x
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨_, ht, funext fun i => Fin.snoc_castSucc (α := fun _ => ℝ) t x i⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z (Fin.last k), ?_⟩
    have e : Fin.snoc (α := fun _ => ℝ) (fun i : Fin k => z i.castSucc) (z (Fin.last k)) = z :=
      Fin.snoc_init_self (α := fun _ => ℝ) z
    rw [e]; exact hz

/-- "For all `t`". -/
theorem forall_last {A : Set (Fin (k + 1) → ℝ)} (hA : M.Def (k + 1) A) :
    M.Def k {x | ∀ t : ℝ, Fin.snoc (α := fun _ => ℝ) x t ∈ A} := by
  convert M.compl (exists_last (M.compl hA)) using 1
  ext x
  simp

/-- The set `{z | z_i = a}`, as a point of `ℝ` is definable. -/
private theorem setOf_coord_eq_const_os (i : Fin k) (a : ℝ) : M.Def k {z | z i = a} := by
  have h : M.Def 1 {x | x 0 ∈ ({a} : Set ℝ)} :=
    (M.tame {a}).2 ⟨1, fun _ => {a}, fun _ => Set.ordConnected_singleton, by simp⟩
  exact comap (fun _ : Fin 1 => i) h

/-- The fiber of a definable set over a point is a finite union of points and intervals. -/
theorem tame_fiber {A : Set (Fin (k + 1) → ℝ)} (hA : M.Def (k + 1) A) (x : Fin k → ℝ) :
    IsFiniteUnionOfIntervals {t : ℝ | Fin.snoc (α := fun _ => ℝ) x t ∈ A} := by
  rw [← M.tame]
  -- the last coordinates of the points of `A` over `x`
  have h := image_comap (M := M) (fun _ : Fin 1 => Fin.last k) (inter hA
    (forall_fin_os fun i : Fin k => setOf_coord_eq_const_os i.castSucc (x i)))
  convert h using 1
  ext y
  constructor
  · intro hy
    refine ⟨Fin.snoc (α := fun _ => ℝ) x (y 0), ⟨hy, fun i => ?_⟩, ?_⟩
    · simp
    · ext i
      rw [Subsingleton.elim i 0]; simp
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    have e : Fin.snoc (α := fun _ => ℝ) x (z (Fin.last k)) = z := by
      have e' : x = fun i : Fin k => z i.castSucc := funext fun i => (hz' i).symm
      rw [e']; exact Fin.snoc_init_self (α := fun _ => ℝ) z
    show Fin.snoc (α := fun _ => ℝ) x (z (Fin.last k)) ∈ A
    rw [e]; exact hz

/-! ### Definable functions -/

namespace DefFunOn

variable {A B : Set (Fin k → ℝ)} {f g : (Fin k → ℝ) → ℝ}

theorem def_domain (hf : M.DefFunOn A f) : M.Def k A := by
  -- the domain is the projection of the graph
  convert M.proj hf using 1
  ext x
  constructor
  · intro hx
    refine ⟨Fin.snoc (α := fun _ => ℝ) x (f x), ⟨?_, ?_⟩, ?_⟩ <;> simp [hx]
  · rintro ⟨z, ⟨hz, _⟩, rfl⟩
    exact hz

theorem mono (hf : M.DefFunOn A f) (hB : M.Def k B) (hBA : B ⊆ A) : M.DefFunOn B f := by
  unfold DefFunOn
  convert inter hf (M.prod_right hB) using 1
  ext z
  exact ⟨fun h => ⟨⟨hBA h.1, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

theorem congr (hf : M.DefFunOn A f) (hfg : ∀ x ∈ A, f x = g x) : M.DefFunOn A g := by
  unfold DefFunOn at hf ⊢
  convert hf using 1
  ext z
  exact and_congr_right fun h => by rw [hfg _ h]

theorem union (hf : M.DefFunOn A f) (hg : M.DefFunOn B f) : M.DefFunOn (A ∪ B) f := by
  unfold DefFunOn
  convert M.union hf hg using 1
  ext z
  exact or_and_right

theorem const (hA : M.Def k A) (a : ℝ) : M.DefFunOn A fun _ => a :=
  inter (M.prod_right hA) (setOf_coord_eq_const_os (Fin.last k) a)

theorem coord (hA : M.Def k A) (i : Fin k) : M.DefFunOn A fun x => x i :=
  inter (M.prod_right hA) (setOf_coord_eq_os (Fin.last k) i.castSucc)

/-- The graph of `x ↦ (v_1 x, …, v_m x)` over `A`, as a subset of `ℝ^(k+m)`. -/
private theorem def_graph_os {v : (Fin k → ℝ) → Fin m → ℝ} (hA : M.Def k A)
    (hv : ∀ j, M.DefFunOn A fun x => v x j) :
    M.Def (k + m) {z | (fun i => z (Fin.castAdd m i)) ∈ A ∧
      ∀ j, z (Fin.natAdd k j) = v (fun i => z (Fin.castAdd m i)) j} := by
  -- for each `j` the graph of `v_j`, in the coordinates `x` and `y_j`
  have h := inter (comap (M := M) (Fin.castAdd m) hA) (forall_fin_os fun j : Fin m =>
    comap (M := M) (Fin.lastCases (motive := fun _ => Fin (k + m)) (Fin.natAdd k j)
      (Fin.castAdd m)) (hv j))
  convert h using 1
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j => ⟨?_, ?_⟩⟩
    · simpa using h1
    · simpa using h2 j
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j => ?_⟩
    simpa using (h2 j).2

/-- Substitution of definable functions into a definable set. -/
private theorem preimage_os {v : (Fin k → ℝ) → Fin m → ℝ} (hA : M.Def k A)
    (hv : ∀ j, M.DefFunOn A fun x => v x j) {C : Set (Fin m → ℝ)} (hC : M.Def m C) :
    M.Def k {x | x ∈ A ∧ v x ∈ C} := by
  -- "there is a `y ∈ C` with `(x, y)` in the graph of `v`"
  have h := image_comap (M := M) (Fin.castAdd m)
    (inter (def_graph_os hA hv) (comap (M := M) (Fin.natAdd k) hC))
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx, hx'⟩
    refine ⟨Fin.append x (v x), ⟨⟨?_, fun j => ?_⟩, ?_⟩, ?_⟩
    · simpa using hx
    · simp
    · simpa using hx'
    · ext i; simp
  · rintro ⟨z, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    refine ⟨h1, ?_⟩
    have e : v (fun i => z (Fin.castAdd m i)) = fun j => z (Fin.natAdd k j) :=
      funext fun j => (h2 j).symm
    show v (fun i => z (Fin.castAdd m i)) ∈ C
    rw [e]; exact h3

/-- A composition (the theorem `comp` below). -/
private theorem comp_os {C : Set (Fin m → ℝ)} {u : (Fin m → ℝ) → ℝ} (hu : M.DefFunOn C u)
    {v : (Fin k → ℝ) → Fin m → ℝ} (hv : ∀ j, M.DefFunOn A fun x => v x j) (hA : M.Def k A)
    (hvC : ∀ x ∈ A, v x ∈ C) : M.DefFunOn A fun x => u (v x) := by
  -- on `A × ℝ`, the map `(x, t) ↦ (v x, t)` has definable entries
  have hw : ∀ j : Fin (m + 1), M.DefFunOn {z : Fin (k + 1) → ℝ | (fun i : Fin k =>
      z i.castSucc) ∈ A} fun z => Fin.snoc (α := fun _ => ℝ) (v fun i : Fin k => z i.castSucc)
        (z (Fin.last k)) j := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa using coord (M.prod_right hA) (Fin.last k)
    | cast j =>
      have h := comap (M := M) (Fin.lastCases (motive := fun _ => Fin (k + 1 + 1))
        (Fin.last (k + 1)) fun i : Fin k => i.castSucc.castSucc) (hv j)
      simpa [DefFunOn] using h
  -- the graph of `u ∘ v` is the preimage of the graph of `u`
  unfold DefFunOn
  convert preimage_os (M.prod_right hA) hw hu using 1
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_, ?_⟩
    · simpa using hvC _ h1
    · simpa using h2
  · rintro ⟨h1, _, h2⟩
    exact ⟨h1, by simpa using h2⟩

/-- The pair of two definable functions has definable entries. -/
private theorem pair_os (hf : M.DefFunOn A f) (hg : M.DefFunOn A g) :
    ∀ j : Fin 2, M.DefFunOn A fun x => (![f x, g x] : Fin 2 → ℝ) j := by
  intro j
  fin_cases j
  · exact hf
  · exact hg

private theorem setOf_lt_os (hf : M.DefFunOn A f) (hg : M.DefFunOn A g) :
    M.Def k {x | x ∈ A ∧ f x < g x} :=
  preimage_os hf.def_domain (pair_os hf hg) M.lt

private theorem setOf_eq_os (hf : M.DefFunOn A f) (hg : M.DefFunOn A g) :
    M.Def k {x | x ∈ A ∧ f x = g x} :=
  preimage_os hf.def_domain (pair_os hf hg) (setOf_coord_eq_os (0 : Fin 2) 1)

theorem add (hf : M.DefFunOn A f) (hg : M.DefFunOn A g) : M.DefFunOn A fun x => f x + g x := by
  have hu : M.DefFunOn Set.univ fun y : Fin 2 → ℝ => y 0 + y 1 := by
    unfold DefFunOn
    convert M.add using 1
    ext z
    exact ⟨fun h => h.2.symm, fun h => ⟨Set.mem_univ _, h.symm⟩⟩
  exact comp_os hu (pair_os hf hg) hf.def_domain fun _ _ => Set.mem_univ _

theorem mul (hf : M.DefFunOn A f) (hg : M.DefFunOn A g) : M.DefFunOn A fun x => f x * g x := by
  have hu : M.DefFunOn Set.univ fun y : Fin 2 → ℝ => y 0 * y 1 := by
    unfold DefFunOn
    convert M.mul using 1
    ext z
    exact ⟨fun h => h.2.symm, fun h => ⟨Set.mem_univ _, h.symm⟩⟩
  exact comp_os hu (pair_os hf hg) hf.def_domain fun _ _ => Set.mem_univ _

theorem neg (hf : M.DefFunOn A f) : M.DefFunOn A fun x => -f x :=
  ((const hf.def_domain (-1)).mul hf).congr fun x _ => neg_one_mul (f x)

/-- The reciprocal (with the value `0` at the zeros of `f`). -/
theorem inv (hf : M.DefFunOn A f) : M.DefFunOn A fun x => (f x)⁻¹ := by
  -- in the plane, `t = s⁻¹` says: `s t = 1`, or `s = 0` and `t = 0`
  have hs := coord (univ (M := M) 2) 0
  have ht := coord (univ (M := M) 2) 1
  have h0 := const (univ (M := M) 2) 0
  have hu : M.DefFunOn Set.univ fun y : Fin 1 → ℝ => (y 0)⁻¹ := by
    unfold DefFunOn
    convert M.union (setOf_eq_os (hs.mul ht) (const (univ 2) 1))
      (inter (setOf_eq_os hs h0) (setOf_eq_os ht h0)) using 1
    ext z
    show (True ∧ z 1 = (z 0)⁻¹) ↔ (True ∧ z 0 * z 1 = 1) ∨ (True ∧ z 0 = 0) ∧ (True ∧ z 1 = 0)
    simp only [true_and]
    constructor
    · intro h
      by_cases h' : z 0 = 0
      · right; exact ⟨h', by rw [h, h', inv_zero]⟩
      · left; rw [h, mul_inv_cancel₀ h']
    · rintro (h | ⟨h, h'⟩)
      · exact eq_inv_of_mul_eq_one_right h
      · rw [h, h', inv_zero]
  exact comp_os hu (v := fun x _ => f x) (fun _ => hf) hf.def_domain fun _ _ => Set.mem_univ _

theorem sqrt (hf : M.DefFunOn A f) : M.DefFunOn A fun x => Real.sqrt (f x) := by
  -- in the plane, `t = √s` says: `0 ≤ t` and `t t = s`, or `s < 0` and `t = 0`
  have hs := coord (univ (M := M) 2) 0
  have ht := coord (univ (M := M) 2) 1
  have h0 := const (univ (M := M) 2) 0
  have hu : M.DefFunOn Set.univ fun y : Fin 1 → ℝ => Real.sqrt (y 0) := by
    unfold DefFunOn
    convert M.union (inter (M.compl (setOf_lt_os ht h0)) (setOf_eq_os (ht.mul ht) hs))
      (inter (setOf_lt_os hs h0) (setOf_eq_os ht h0)) using 1
    ext z
    show (True ∧ z 1 = Real.sqrt (z 0)) ↔ (¬ (True ∧ z 1 < 0) ∧ (True ∧ z 1 * z 1 = z 0)) ∨
      (True ∧ z 0 < 0) ∧ (True ∧ z 1 = 0)
    simp only [true_and, not_lt]
    constructor
    · intro h
      rcases lt_or_ge (z 0) 0 with h' | h'
      · right; exact ⟨h', by rw [h, Real.sqrt_eq_zero_of_nonpos h'.le]⟩
      · left; rw [h]; exact ⟨Real.sqrt_nonneg _, Real.mul_self_sqrt h'⟩
    · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
      · rw [← h', Real.sqrt_mul_self h]
      · rw [h', Real.sqrt_eq_zero_of_nonpos h.le]
  exact comp_os hu (v := fun x _ => f x) (fun _ => hf) hf.def_domain fun _ _ => Set.mem_univ _

/-- A composition. -/
theorem comp {C : Set (Fin m → ℝ)} {u : (Fin m → ℝ) → ℝ} (hu : M.DefFunOn C u)
    {v : (Fin k → ℝ) → Fin m → ℝ} (hv : ∀ j, M.DefFunOn A fun x => v x j) (hA : M.Def k A)
    (hvC : ∀ x ∈ A, v x ∈ C) : M.DefFunOn A fun x => u (v x) :=
  comp_os hu hv hA hvC

theorem setOf_lt (hf : M.DefFunOn A f) (hg : M.DefFunOn A g) : M.Def k {x | x ∈ A ∧ f x < g x} :=
  setOf_lt_os hf hg

theorem setOf_eq (hf : M.DefFunOn A f) (hg : M.DefFunOn A g) : M.Def k {x | x ∈ A ∧ f x = g x} :=
  setOf_eq_os hf hg

end DefFunOn

/-- **The image of a definable set under a map with definable entries is definable.** -/
theorem image {A : Set (Fin k → ℝ)} {v : (Fin k → ℝ) → Fin m → ℝ} (hA : M.Def k A)
    (hv : ∀ j, M.DefFunOn A fun x => v x j) : M.Def m (v '' A) := by
  -- the projection of the graph of `v` on the coordinates of the values
  convert image_comap (M := M) (Fin.natAdd k) (DefFunOn.def_graph_os hA hv) using 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨Fin.append x (v x), ⟨?_, fun j => ?_⟩, ?_⟩
    · simpa using hx
    · simp
    · ext i; simp
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨_, h1, funext fun j => (h2 j).symm⟩

/-- The preimage of a definable set under a map with definable entries is definable. -/
theorem preimage {A : Set (Fin k → ℝ)} {v : (Fin k → ℝ) → Fin m → ℝ} (hA : M.Def k A)
    (hv : ∀ j, M.DefFunOn A fun x => v x j) {B : Set (Fin m → ℝ)} (hB : M.Def m B) :
    M.Def k {x | x ∈ A ∧ v x ∈ B} :=
  DefFunOn.preimage_os hA hv hB

/-- **The closure of a definable set is definable.** -/
theorem closure {A : Set (Fin k → ℝ)} (hA : M.Def k A) : M.Def k (closure A) := by
  -- the points `(x, δ, y)` with `y ∈ A` and `|x_i - y_i| < δ` for all `i`
  have hc := fun j => DefFunOn.coord (univ (M := M) (k + 1 + k)) j
  have hS := inter (comap (M := M) (Fin.natAdd (k + 1)) hA) (forall_fin_os fun i : Fin k => inter
    (DefFunOn.setOf_lt (hc (Fin.castAdd k i.castSucc))
      ((hc (Fin.natAdd (k + 1) i)).add (hc (Fin.castAdd k (Fin.last k)))))
    (DefFunOn.setOf_lt (hc (Fin.natAdd (k + 1) i))
      ((hc (Fin.castAdd k i.castSucc)).add (hc (Fin.castAdd k (Fin.last k))))))
  -- the points `(x, δ)` with `0 < δ`
  have hpos := DefFunOn.setOf_lt (DefFunOn.const (univ (M := M) (k + 1)) 0)
    (DefFunOn.coord (univ (M := M) (k + 1)) (Fin.last k))
  -- `x ∈ closure A` if for all `δ`: not `0 < δ`, or there is such a `y`
  convert forall_last (M.union (M.compl hpos) (image_comap (M := M) (Fin.castAdd k) hS)) using 1
  ext x
  rw [Metric.mem_closure_iff]
  constructor
  · intro h δ
    by_cases hδ : 0 < δ
    · right
      obtain ⟨y, hy, hxy⟩ := h δ hδ
      rw [dist_pi_lt_iff hδ] at hxy
      refine ⟨Fin.append (Fin.snoc (α := fun _ => ℝ) x δ) y, ⟨?_, fun i => ?_⟩, ?_⟩
      · simpa using hy
      · have hi := hxy i
        rw [Real.dist_eq, abs_sub_lt_iff] at hi
        refine ⟨⟨Set.mem_univ _, ?_⟩, ⟨Set.mem_univ _, ?_⟩⟩
        · simp only [Fin.append_left, Fin.append_right, Fin.snoc_castSucc, Fin.snoc_last]
          linarith [hi.1]
        · simp only [Fin.append_left, Fin.append_right, Fin.snoc_castSucc, Fin.snoc_last]
          linarith [hi.2]
      · ext i; simp
    · left
      rintro ⟨_, h'⟩
      exact hδ (by simpa using h')
  · intro h δ hδ
    rcases h δ with h' | ⟨z, ⟨hz, hz'⟩, e⟩
    · exact absurd ⟨Set.mem_univ _, by simpa using hδ⟩ h'
    · refine ⟨_, hz, (dist_pi_lt_iff hδ).2 fun i => ?_⟩
      have ex : z (Fin.castAdd k i.castSucc) = x i := by
        simpa using congrFun e i.castSucc
      have eδ : z (Fin.castAdd k (Fin.last k)) = δ := by
        simpa using congrFun e (Fin.last k)
      have h1 := (hz' i).1.2
      have h2 := (hz' i).2.2
      rw [ex, eδ] at h1 h2
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith, by linarith⟩

theorem interior {A : Set (Fin k → ℝ)} (hA : M.Def k A) : M.Def k (interior A) := by
  rw [interior_eq_compl_closure_compl]
  exact M.compl (closure (M.compl hA))

end OMinimalStructure

end Skips
