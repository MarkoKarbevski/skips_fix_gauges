import MoE.Core
import MoE.Pull
import LinearHybrid.Layers.Modules

/-!
# The symmetries of a mixture of experts with a fixed selection

Let the token `t` select the experts `σ t`, and let `𝒮` be the set of all selections `σ t`. The
layer has the experts `a(v c_j) (v e_j) ω_j`, with the gate function `a = SiLU` (SwiGLU) or the
sigmoid (GLU).

* `Used 𝒮 ex`: the units of the experts that occur in `𝒮`.
* `moeSym`: the number of its symmetries,

  `d dim(still 𝒮) + #(used units) + 3 d #(unused units)`:

  the motions of the router that no gate sees, one rescaling for every used unit, and all `3 d`
  parameters of a unit whose expert is never selected.
* `moe_hasSymmetries`, `moe_isolated`: the layer has these symmetries and no others.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {T X J d : Type} [Fintype T] [Fintype X] [Fintype J] [Fintype d]

/-- **The units of the experts that occur in the selections `𝒮`.** -/
def Used (𝒮 : Set (Finset X)) (ex : J → X) : Type := {j : J // ∃ S ∈ 𝒮, ex j ∈ S}

noncomputable instance (𝒮 : Set (Finset X)) (ex : J → X) : Fintype (Used 𝒮 ex) :=
  Fintype.ofInjective (fun j : Used 𝒮 ex => (j.1 : J)) Subtype.val_injective

noncomputable instance (𝒮 : Set (Finset X)) (ex : J → X) : DecidableEq (Used 𝒮 ex) :=
  Classical.decEq _

omit [Fintype X] in
theorem card_used_le (𝒮 : Set (Finset X)) (ex : J → X) :
    Fintype.card (Used 𝒮 ex) ≤ Fintype.card J :=
  Fintype.card_le_of_injective (fun j : Used 𝒮 ex => (j.1 : J)) Subtype.val_injective

/-- **The number of symmetries of a mixture of experts** (see the header), for hidden states of
width `d`. -/
noncomputable def moeSym (g : Gating X) (ex : J → X) (𝒮 : Set (Finset X)) (d : ℕ) : ℕ :=
  d * Module.finrank ℝ (g.still 𝒮) + Fintype.card (Used 𝒮 ex)
    + 3 * d * (Fintype.card J - Fintype.card (Used 𝒮 ex))

/-- If every unit belongs to a selected expert, there are `d dim(still 𝒮)` symmetries of the router
and one for every unit. -/
theorem moeSym_of_all (g : Gating X) {ex : J → X} {𝒮 : Set (Finset X)}
    (h : ∀ j, ∃ S ∈ 𝒮, ex j ∈ S) (d : ℕ) :
    moeSym g ex 𝒮 d = d * Module.finrank ℝ (g.still 𝒮) + Fintype.card J := by
  have h1 : Fintype.card (Used 𝒮 ex) = Fintype.card J :=
    Fintype.card_of_bijective (f := fun j : Used 𝒮 ex => (j.1 : J))
      ⟨Subtype.val_injective, fun j => ⟨⟨j, h j⟩, rfl⟩⟩
  rw [moeSym, h1, Nat.sub_self, mul_zero, add_zero]

/-- **A mixture of SwiGLU experts** (`a = SiLU`), or of GLU experts (`a` the sigmoid), with the
selection `σ`. -/
noncomputable abbrev gluMoE (d : Type) [Fintype d] (a : Act) (g : Gating X) (σ : T → Finset X)
    (ex : J → X) : LayerSpec T d := mixture (gatedLayer T d a.fn J) g σ ex

section Restrict

variable (d) in
/-- The layer with the used units only, as a layer with output gates. -/
noncomputable abbrev usedLayer (a : Act) (g : Gating X) (σ : T → Finset X) (ex : J → X) :
    LayerSpec T d :=
  gated (moeCore g σ fun j : Used (Set.range σ) ex => ex j.1) (Gate.full (Used (Set.range σ) ex)) a

variable (d) in
/-- The weights of the used units. -/
noncomputable def restrict (a : Act) (g : Gating X) (σ : T → Finset X) (ex : J → X) :
    (gluMoE d a g σ ex).Wt →ₗ[ℝ] (usedLayer d a g σ ex).Wt where
  toFun q := (((Matrix.of fun i => Sum.elim (q.1.1 i) fun j => q.1.2.2 i j.1, 0),
    (Matrix.of fun i j => q.1.2.1 i j.1, 0)), Matrix.of fun j i => q.2 j.1 i)
  map_add' q q' := by
    refine Prod.ext (Prod.ext (Prod.ext (Matrix.ext fun i c => ?_) (add_zero 0).symm)
      (Prod.ext rfl (add_zero 0).symm)) rfl
    rcases c with c | j <;> rfl
  map_smul' c q := by
    refine Prod.ext (Prod.ext (Prod.ext (Matrix.ext fun i c => ?_) (smul_zero _).symm)
      (Prod.ext rfl (smul_zero _).symm)) rfl
    rcases c with c | j <;> rfl

omit [Fintype T] in
theorem restrict_surjective (a : Act) (g : Gating X) (σ : T → Finset X) (ex : J → X) :
    Function.Surjective (restrict d a g σ ex) := by
  classical
  intro q
  refine ⟨((Matrix.of fun i x => q.1.1.1 i (.inl x),
    (Matrix.of fun i j => if h : ∃ S ∈ Set.range σ, ex j ∈ S then q.1.2.1 i ⟨j, h⟩ else 0,
      Matrix.of fun i j => if h : ∃ S ∈ Set.range σ, ex j ∈ S then q.1.1.1 i (.inr ⟨j, h⟩)
        else 0)),
    Matrix.of fun j i => if h : ∃ S ∈ Set.range σ, ex j ∈ S then q.2 ⟨j, h⟩ i else 0), ?_⟩
  refine Prod.ext (Prod.ext (Prod.ext (Matrix.ext fun i c => ?_)
    (Subsingleton.elim (α := Fin 0 → ℝ) _ _)) (Prod.ext (Matrix.ext fun i j => ?_)
      (Subsingleton.elim (α := Fin 0 → ℝ) _ _))) (Matrix.ext fun j i => ?_)
  · rcases c with c | j
    · rfl
    · exact dite_eq_left j.2
  · exact dite_eq_left j.2
  · exact dite_eq_left j.2

omit [Fintype T] in
/-- **Units of experts that no token selects do not matter.** -/
theorem out_restrict (a : Act) (g : Gating X) (σ : T → Finset X) (ex : J → X)
    (q : (gluMoE d a g σ ex).Wt) (v : Matrix T d ℝ) :
    (gluMoE d a g σ ex).out q v = (usedLayer d a g σ ex).out (restrict d a g σ ex q) v := by
  classical
  funext t i
  show ∑ j : J, g.p (σ t) ((v * q.1.1) t) (ex j)
      * (a.fn ((v * q.1.2.1) t j) * (v * q.1.2.2) t j) * q.2 j i
    = ∑ j : Used (Set.range σ) ex, a.fn ((v * ((Matrix.of fun i j => q.1.2.1 i j.1 :
        Matrix d (Used (Set.range σ) ex) ℝ)
          * (1 : Matrix (Used (Set.range σ) ex) (Used (Set.range σ) ex) ℝ))) t j)
      * (g.p (σ t) ((v * q.1.1) t) (ex j.1) * (v * q.1.2.2) t j.1) * q.2 j.1 i
  rw [Matrix.mul_one]
  have h1 : ∀ j : J, (¬ ∃ S ∈ Set.range σ, ex j ∈ S) → g.p (σ t) ((v * q.1.1) t) (ex j) = 0 :=
    fun j hj => g.zero_off _ _ _ fun h => hj ⟨σ t, ⟨t, rfl⟩, h⟩
  refine (Fintype.sum_of_injective (fun j : Used (Set.range σ) ex => (j.1 : J))
    Subtype.val_injective _ _ (fun j hj => ?_) fun j => ?_).symm
  · rw [h1 j fun h => hj ⟨⟨j, h⟩, rfl⟩, zero_mul, zero_mul]
  · show a.fn ((v * q.1.2.1) t j.1) * (g.p (σ t) ((v * q.1.1) t) (ex j.1) * (v * q.1.2.2) t j.1)
        * q.2 j.1 i
      = g.p (σ t) ((v * q.1.1) t) (ex j.1) * (a.fn ((v * q.1.2.1) t j.1) * (v * q.1.2.2) t j.1)
        * q.2 j.1 i
    ring

omit [Fintype T] in
theorem finrank_ker_restrict (a : Act) (g : Gating X) (σ : T → Finset X) (ex : J → X) :
    Module.finrank ℝ (LinearMap.ker (restrict d a g σ ex)) = 3 * Fintype.card d
      * (Fintype.card J - Fintype.card (Used (Set.range σ) ex)) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (restrict d a g σ ex)
  rw [LinearMap.range_eq_top.2 (restrict_surjective a g σ ex), finrank_top] at h1
  have h2 : Module.finrank ℝ (gluMoE d a g σ ex).Wt = Fintype.card d * Fintype.card X
      + 3 * Fintype.card d * Fintype.card J := by
    show Module.finrank ℝ ((Matrix d X ℝ × (Matrix d J ℝ × Matrix d J ℝ)) × Matrix J d ℝ) = _
    simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one]
    ring
  have h3 : Module.finrank ℝ (usedLayer d a g σ ex).Wt = Fintype.card d * Fintype.card X
      + 3 * Fintype.card d * Fintype.card (Used (Set.range σ) ex) := by
    show Module.finrank ℝ (((Matrix d (X ⊕ Used (Set.range σ) ex) ℝ × (Fin 0 → ℝ))
      × (Matrix d (Used (Set.range σ) ex) ℝ × (Fin 0 → ℝ))) × Matrix (Used (Set.range σ) ex) d ℝ)
        = _
    simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one,
      Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, add_zero]
    ring
  rw [h2, h3] at h1
  rw [Nat.mul_sub]
  omega

end Restrict

variable {a : Act} {g : Gating X} {σ : T → Finset X} {ex : J → X}

/-- **The symmetries of a mixture of experts with a fixed selection.** -/
theorem moe_hasSymmetries [Nonempty d] :
    (gluMoE d a g σ ex).HasSymmetries (moeSym g ex (Set.range σ) (Fintype.card d)) := by
  have h1 := gated_hasSymmetries (a := a) (moeCore_symmetric (d := d) (g := g) (σ := σ)
    (ex := fun j : Used (Set.range σ) ex => ex j.1)) (Gate.full_symmetric (d := d)
      (J := Used (Set.range σ) ex))
  exact hasSymmetries_of_surjective h1 (restrict d a g σ ex) (restrict_surjective a g σ ex)
    (out_restrict a g σ ex) (finrank_ker_restrict a g σ ex).ge

/-- **The layer has no other symmetries,** whatever stands beside it, if nothing else in the router
is invisible and every selected expert has a unit. -/
theorem moe_isolated [Nonempty d] (hg : g.Rigid (Set.range σ) d)
    (hex : ∀ t, ∀ x ∈ σ t, ∃ j, ex j = x) :
    Isolated (gluMoE d a g σ ex) (moeSym g ex (Set.range σ) (Fintype.card d)) := by
  have h1 : CoreRigid (moeCore g σ fun j : Used (Set.range σ) ex => ex j.1) d _ :=
    moeCore_rigid hg (fun j => by
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := j.2
      exact ⟨t, ht⟩) fun t x hx => by
        obtain ⟨j, rfl⟩ := hex t x hx
        exact ⟨⟨j, σ t, ⟨t, rfl⟩, hx⟩, rfl⟩
  have h2 := gated_isolated_of_const (a := a) moeCore_analytic (Gate.full_symmetric (d := d)
    (J := Used (Set.range σ) ex)).analytic h1 (Gate.full_rigid (Fintype.card_pos))
  have h3 := gated_analytic (d := d) (a := a) (moeCore_analytic (g := g) (σ := σ)
    (ex := fun j : Used (Set.range σ) ex => ex j.1)) (Gate.full_symmetric (d := d)
      (J := Used (Set.range σ) ex)).analytic
  exact isolated_of_surjective h2 h3 (restrict d a g σ ex) (restrict_surjective a g σ ex)
    (out_restrict a g σ ex) (finrank_ker_restrict a g σ ex).le

end MoE
