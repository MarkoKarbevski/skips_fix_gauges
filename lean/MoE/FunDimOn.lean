import HyperLatent.General.Families

/-!
# The functional dimension over a set of inputs

A network that selects the top-`k` experts is not continuous in its weights where two logits tie.
Its functional dimension at `p` is therefore taken over the inputs without ties, a set `D` that
depends on `p`: the largest rank of the Jacobian of `q ↦ (F_q(x_1), …, F_q(x_n))` at `p`, over the
finite batches of inputs `x_i ∈ D`.

* `funDimOn F D p`: this number. For `D = Set.univ` it is `Skips.funDimOf F p`.
* `flatOn F D p`: the directions along which no output at an input in `D` moves.
* `funDimOn_add_finrank`: `funDimOn F D p + dim flatOn F D p` is the number of parameters.
-/

namespace MoE

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {T dIn dOut : Type*} [Fintype T] [Fintype dIn] [Fintype dOut]

/-- **The functional dimension over the inputs in `D`** (see the header). -/
noncomputable def funDimOn (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) (D : Set (Matrix T dIn ℝ))
    (p : P) : ℕ :=
  sSup {r : ℕ | ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ D) ∧
    r = Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p).toLinearMap)}

omit [FiniteDimensional ℝ P] [Fintype T] [Fintype dIn] [Fintype dOut] in
theorem funDimOn_univ (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) (p : P) :
    funDimOn F Set.univ p = Skips.funDimOf F p := by
  simp only [funDimOn, Skips.funDimOf, Set.mem_univ, implies_true, true_and]

/-- **The directions along which no output at an input in `D` moves.** -/
noncomputable def flatOn (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ) (D : Set (Matrix T dIn ℝ))
    (p : P) : Submodule ℝ P :=
  ⨅ x : D, LinearMap.ker (fderiv ℝ (fun q => F q x) p).toLinearMap

omit [FiniteDimensional ℝ P] [Fintype T] [Fintype dIn] [Fintype dOut] in
theorem mem_flatOn {F : P → Matrix T dIn ℝ → Matrix T dOut ℝ} {D : Set (Matrix T dIn ℝ)}
    {p η : P} : η ∈ flatOn F D p ↔ ∀ x ∈ D, fderiv ℝ (fun q => F q x) p η = 0 := by
  rw [flatOn, Submodule.mem_iInf]
  exact ⟨fun h x hx => LinearMap.mem_ker.1 (h ⟨x, hx⟩), fun h x => LinearMap.mem_ker.2 (h x x.2)⟩

/-- Finitely many maps of a family of linear maps on a space of finite dimension already have the
common kernel of the family. -/
theorem exists_batch {X Q M : Type*} [AddCommGroup Q] [Module ℝ Q] [FiniteDimensional ℝ Q]
    [AddCommGroup M] [Module ℝ M] (J : X → Q →ₗ[ℝ] M) :
    ∃ (n : ℕ) (Y : Fin n → X), ∀ η, (∀ i, J (Y i) η = 0) → ∀ x, J x η = 0 := by
  -- among the common kernels of finitely many maps, take one of least dimension
  obtain ⟨n, Y, hY⟩ := Nat.sInf_mem (s := {k : ℕ | ∃ (n : ℕ) (Y : Fin n → X),
      k = Module.finrank ℝ (LinearMap.ker (LinearMap.pi fun i => J (Y i)))})
    ⟨_, 0, fun i => i.elim0, rfl⟩
  refine ⟨n, Y, fun η hη x => ?_⟩
  have hle : LinearMap.ker (LinearMap.pi fun i => J ((Fin.cons x Y : Fin (n + 1) → X) i))
      ≤ LinearMap.ker (LinearMap.pi fun i => J (Y i)) := by
    intro ξ hξ
    rw [LinearMap.mem_ker] at hξ ⊢
    funext i
    exact congrFun hξ i.succ
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [← hY]
    exact Nat.sInf_le ⟨n + 1, Fin.cons x Y, rfl⟩)
  have hmem : η ∈ LinearMap.ker (LinearMap.pi fun i => J (Y i)) :=
    LinearMap.mem_ker.2 (funext hη)
  rw [← heq, LinearMap.mem_ker] at hmem
  exact congrFun hmem 0

omit [FiniteDimensional ℝ P] [Fintype dIn] in
/-- The kernel of the Jacobian on a batch. -/
private theorem mem_ker_batch {F : P → Matrix T dIn ℝ → Matrix T dOut ℝ} {p : P} {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) (hF : ∀ i, DifferentiableAt ℝ (fun q => F q (X i)) p) (η : P) :
    η ∈ LinearMap.ker (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p).toLinearMap ↔
      ∀ i, fderiv ℝ (fun q => F q (X i)) p η = 0 := by
  have h : fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p =
      ContinuousLinearMap.pi fun i => fderiv ℝ (fun q => F q (X i)) p := fderiv_pi fun i => hF i
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, h]
  exact funext_iff

omit [Fintype dIn] in
/-- **The functional dimension and the flat directions** add up to the number of parameters, if the
outputs at the inputs in `D` are differentiable in the parameters at `p`. -/
theorem funDimOn_add_finrank (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ)
    (D : Set (Matrix T dIn ℝ)) (p : P) (hF : ∀ x ∈ D, DifferentiableAt ℝ (fun q => F q x) p) :
    funDimOn F D p + Module.finrank ℝ (flatOn F D p) = Module.finrank ℝ P := by
  set S : Set ℕ := {r : ℕ | ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ D) ∧
    r = Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p).toLinearMap)} with hS
  have hbdd : BddAbove S := by
    refine ⟨Module.finrank ℝ P, ?_⟩
    rintro _ ⟨n, X, -, rfl⟩
    exact LinearMap.finrank_range_le _
  have hne : S.Nonempty := ⟨_, 0, fun i => i.elim0, fun i => i.elim0, rfl⟩
  -- the largest rank is taken on a batch `X`
  obtain ⟨n, X, hXD, hX⟩ := Nat.sSup_mem hne hbdd
  -- a batch `X₀` whose kernel is the space of flat directions
  obtain ⟨n₀, X₀, hX₀⟩ :=
    exists_batch fun x : D => (fderiv ℝ (fun q => F q (x : Matrix T dIn ℝ)) p).toLinearMap
  have hrn : ∀ {n : ℕ} (X : Fin n → Matrix T dIn ℝ), Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p).toLinearMap) + Module.finrank ℝ
      (LinearMap.ker (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p).toLinearMap)
        = Module.finrank ℝ P := fun X => LinearMap.finrank_range_add_finrank_ker _
  have h1 : flatOn F D p ≤ LinearMap.ker
      (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p).toLinearMap := fun η hη =>
    (mem_ker_batch X (fun i => hF _ (hXD i)) η).2 fun i => mem_flatOn.1 hη _ (hXD i)
  have h2 : LinearMap.ker
      (fderiv ℝ (fun q : P => fun i : Fin n₀ => F q (X₀ i)) p).toLinearMap ≤ flatOn F D p :=
    fun η hη => mem_flatOn.2 fun x hx => hX₀ η
      ((mem_ker_batch (fun i => (X₀ i : Matrix T dIn ℝ)) (fun i => hF _ (X₀ i).2) η).1 hη) ⟨x, hx⟩
  have h3 : Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun q : P => fun i : Fin n₀ => F q (X₀ i)) p).toLinearMap) ≤ sSup S :=
    le_csSup hbdd ⟨n₀, fun i => X₀ i, fun i => (X₀ i).2, rfl⟩
  have h4 := hrn X
  have h5 := hrn fun i => (X₀ i : Matrix T dIn ℝ)
  have h6 := Submodule.finrank_mono h1
  have h7 := Submodule.finrank_mono h2
  have h8 : funDimOn F D p = sSup S := rfl
  rw [h8]
  omega

end MoE
