import LinearHybrid.General.Functions
import HyperLatent.General.Generic
import SkipsLean.Imports

/-!
# The forget gates

Paper, Appendix A. The forget gates of a head are numbers `α_t` in `(0, 1)`, one for every channel of
the keys, computed from the row `v_t`.

* Gated DeltaNet: `α_t = exp(-a softplus(v_t w^α + b))`, one number for the head (`Forget.perHead`).
* Kimi Delta Attention: `α_t = exp(-a softplus(v_t W↓ W↑ + b))` with a bias `b` for every channel, a
  matrix `W↓` with `r` columns that all heads share, and `W↑` (`Forget.perChannel`).
* Kimi K3: `α_t = exp(-5 σ(a (v_t W↓ W↑ + b)))` (`Forget.bounded`).

`Forget H K` is the general form: the gates `α z e h l` of the head `h` and the channel `l`, for the
products `z = v_t W` of the row with some columns, and for other parameters `e`.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

/-- **Forget gates** for the heads `H` and the channels `K` (see the header). -/
structure Forget (H K : Type) where
  C : Type
  E : Type
  [fintypeC : Fintype C]
  [normedE : NormedAddCommGroup E]
  [spaceE : NormedSpace ℝ E]
  [finiteE : FiniteDimensional ℝ E]
  α : (C → ℝ) → E → H → K → ℝ

attribute [instance] Forget.fintypeC Forget.normedE Forget.spaceE Forget.finiteE

namespace Forget

variable {H K : Type} [Fintype H] [Fintype K]

/-- **Gated DeltaNet:** `α = exp(-a softplus(v w^α + b))`, with one column `w^α` and numbers `a`, `b`
for every head. -/
noncomputable def perHead (H K : Type) [Fintype H] : Forget H K where
  C := H
  E := (H → ℝ) × (H → ℝ)
  α z e h _ := Real.exp (-(e.1 h * softplus (z h + e.2 h)))

/-- **Kimi Delta Attention:** `α = exp(-a softplus(v W↓ W↑ + b))`, with a number `a` for every head and
a bias for every channel. The parameters `e` are `(a, b, W↑)`. -/
noncomputable def perChannel (r : ℕ) (H K : Type) [Fintype H] [Fintype K] : Forget H K where
  C := Fin r
  E := (H → ℝ) × (H × K → ℝ) × Matrix (Fin r) (H × K) ℝ
  α z e h l := Real.exp (-(e.1 h * softplus ((z ᵥ* e.2.2) (h, l) + e.2.1 (h, l))))

/-- **Kimi K3:** `α = exp(-5 σ(a (v W↓ W↑ + b)))`. The parameters `e` are `(a, b, W↑)`. -/
noncomputable def bounded (r : ℕ) (H K : Type) [Fintype H] [Fintype K] : Forget H K where
  C := Fin r
  E := (H → ℝ) × (H × K → ℝ) × Matrix (Fin r) (H × K) ℝ
  α z e h l := Real.exp (-(5 * Real.sigmoid (e.1 h * ((z ᵥ* e.2.2) (h, l) + e.2.1 (h, l)))))

variable (F : Forget H K)

/-- The weights of the forget gates. -/
abbrev Wt (d : Type) : Type := Matrix d F.C ℝ × F.E

/-- The forget gates are analytic in the products `v W` and in the other parameters. -/
def Analytic : Prop := AnalyticOnNhd ℝ (fun x : (F.C → ℝ) × F.E => F.α x.1 x.2) Set.univ

variable {d : Type} [Fintype d]

/-- The gates at the weights `φ` for the row `x`. -/
def val (φ : F.Wt d) (x : d → ℝ) : H → K → ℝ := F.α (x ᵥ* φ.1) φ.2

/-- The motion of the gates along a direction of the weights, at a fixed row. -/
noncomputable def dot (φ : F.Wt d) (x : d → ℝ) : F.Wt d →L[ℝ] H → K → ℝ :=
  fderiv ℝ (fun φ' => F.val φ' x) φ

variable {F} in
/-- Analytic forget gates are analytic in their weights and in the row together. -/
theorem Analytic.val (h : F.Analytic) :
    AnalyticOnNhd ℝ (fun x : F.Wt d × (d → ℝ) => F.val x.1 x.2) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun x : F.Wt d × (d → ℝ) => ((x.2 ᵥ* x.1.1, x.1.2) :
      (F.C → ℝ) × F.E)) Set.univ := by
    refine AnalyticOnNhd.prod ?_ (analyticOnNhd_snd.comp analyticOnNhd_fst (Set.mapsTo_univ _ _))
    refine fun x _ => analyticAt_pi_iff.2 fun j => ?_
    simp only [vecMul, dotProduct]
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    have e1 : AnalyticAt ℝ (fun x : F.Wt d × (d → ℝ) => x.2 i) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) i).comp
        (ContinuousLinearMap.snd ℝ (F.Wt d) (d → ℝ))).analyticAt x
    have e2 : AnalyticAt ℝ (fun x : F.Wt d × (d → ℝ) => x.1.1 i j) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : F.C => ℝ) j).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => F.C → ℝ) i).comp
          ((ContinuousLinearMap.fst ℝ (Matrix d F.C ℝ) F.E).comp
            (ContinuousLinearMap.fst ℝ (F.Wt d) (d → ℝ))))).analyticAt x
    exact e1.fun_mul e2
  exact h.comp h1 (Set.mapsTo_univ _ _)

variable {F} in
/-- The motion of a gate is a derivative along a line of weights. -/
theorem Analytic.hasDerivAt_line (h : F.Analytic) (φ η : F.Wt d) (x : d → ℝ) (i : H) (l : K) :
    HasDerivAt (fun s : ℝ => F.val (φ + s • η) x i l) (F.dot φ x η i l) 0 := by
  have h1 : DifferentiableAt ℝ (fun φ' => F.val φ' x) φ := by
    exact ((h.val (φ, x) (Set.mem_univ _)).comp_of_eq (f := fun φ' : F.Wt d => (φ', x))
      (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
  have h2 : HasDerivAt (fun s : ℝ => φ + s • η) η 0 := by
    have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add φ
    rwa [one_smul] at h3
  have h3 := h1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by rw [zero_smul, add_zero])
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h3 i) l

/-- **The directions along which no forget gate moves,** for any row. -/
noncomputable def still (φ : F.Wt d) : Submodule ℝ (F.Wt d) where
  carrier := {η | ∀ x, F.dot φ x η = 0}
  zero_mem' := fun x => map_zero _
  add_mem' := fun h h' x => by rw [map_add, h x, h' x, add_zero]
  smul_mem' := fun c _ h x => by rw [map_smul, h x, smul_zero]

/-- The symmetries of the forget gates, for the upper bounds. -/
structure Symmetric (d : Type) [Fintype d] (sym : ℕ) : Prop where
  analytic : F.Analytic
  generic : Generically fun φ : F.Wt d => sym ≤ Module.finrank ℝ (F.still φ)

/-- **The forget gates have no other symmetries, for the lower bounds,** at some weights. -/
structure Rigid (d : Type) [Fintype d] (sym : ℕ) : Prop where
  analytic : F.Analytic
  exists_weights : ∃ φ : F.Wt d, Module.finrank ℝ (F.still φ) ≤ sym

end Forget

end LinearHybrid
