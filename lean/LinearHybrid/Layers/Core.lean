import LinearHybrid.General.Functions
import HyperLatent.Layers.Spec

/-!
# Layers with output gates

Paper, Appendix A: in all linear attention layers and in softmax attention with an output gate, "the
rows `f_t` of all heads, side by side, are multiplied by `W_O`", and

* `f_t = g_t ⊙ p_t` with the output gates `g_t`, a sigmoid or a SiLU of a linear map of `v_t`, and
  numbers `p_t` that the memory computes: `o_t`, or `γ ⊙ N(o_t)` with an output normalization;
* `f_t = γ ⊙ N(g_t ⊙ o_t)` in Mamba-2, where the normalization comes after the gate.

This file splits such a layer into its parts.

* `Core T J`: the part that computes the numbers `p` (or `o`), one for every token of `T` and every
  *output channel* of `J`. It sees the input `v` only through products `v W` with the matrices and
  columns that act on it. They are the columns of one matrix `W`, and `C` numbers them; the other
  parameters (taps, gains, biases, …) are a point of the space `E`.
* `Core.normed`: a core followed by an RMSNorm on groups of output channels and by gains, which
  groups may share.
* `Gate J`: the columns of the output gates, which are the columns of `W` itself or of a product
  `W E` of rank `r` (`Gate.full`, `Gate.lowRank`).
* `gated`, `gatedNorm`: the two forms of the layer.

For a direction `η` of the weights, `K.dot θ v η` is the motion of the numbers `K.val θ v` at fixed
input `v`.

* `Core.still`: the directions along which the numbers do not move, for any input.
* `Core.pairs`: the pairs of a direction and of numbers `ϑ_tj` with `ṗ_tj = ϑ_tj p_tj` for every
  input, equation (8) of the paper.
* `Gate.still`: the directions along which no column of the gates moves.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

/-- **The part of a layer that computes the numbers `p` before the output gate** (see the header):
`p Z e`, for the products `Z = v W` of the input with the columns `C`, and the other parameters `e`.
-/
structure Core (T J : Type) where
  C : Type
  E : Type
  [fintypeC : Fintype C]
  [normedE : NormedAddCommGroup E]
  [spaceE : NormedSpace ℝ E]
  [finiteE : FiniteDimensional ℝ E]
  p : Matrix T C ℝ → E → Matrix T J ℝ

attribute [instance] Core.fintypeC Core.normedE Core.spaceE Core.finiteE

namespace Core

variable {T J : Type} [Fintype T] [Fintype J] (K : Core T J)

/-- The weights of a core: the matrix `W` of all columns that act on the input, and the other
parameters. -/
abbrev Wt (d : Type) : Type := Matrix d K.C ℝ × K.E

/-- The core is analytic in the products `v W` and in the other parameters. -/
def Analytic : Prop :=
  AnalyticOnNhd ℝ (fun x : Matrix T K.C ℝ × K.E => K.p x.1 x.2) Set.univ

variable {d : Type} [Fintype d]

/-- The numbers of the core at the weights `θ` and the input `v`. -/
def val (θ : K.Wt d) (v : Matrix T d ℝ) : Matrix T J ℝ := K.p (v * θ.1) θ.2

/-- **The motion of the numbers** along a direction of the weights, at fixed input. -/
noncomputable def dot (θ : K.Wt d) (v : Matrix T d ℝ) : K.Wt d →L[ℝ] Matrix T J ℝ :=
  fderiv ℝ (fun θ' => K.val θ' v) θ

variable {K} in
/-- An analytic core is analytic in its weights and in the input together. -/
theorem Analytic.val (h : K.Analytic) :
    AnalyticOnNhd ℝ (fun x : K.Wt d × Matrix T d ℝ => K.val x.1 x.2) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun x : K.Wt d × Matrix T d ℝ => ((x.2 * x.1.1, x.1.2) :
      Matrix T K.C ℝ × K.E)) Set.univ := by
    refine AnalyticOnNhd.prod ?_ (analyticOnNhd_snd.comp analyticOnNhd_fst (Set.mapsTo_univ _ _))
    refine fun x _ => analyticAt_pi_iff.2 fun t => analyticAt_pi_iff.2 fun j => ?_
    simp only [Matrix.mul_apply]
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    have e1 : AnalyticAt ℝ (fun x : K.Wt d × Matrix T d ℝ => x.2 t i) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) i).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) t).comp
          (ContinuousLinearMap.snd ℝ (K.Wt d) (Matrix T d ℝ)))).analyticAt x
    have e2 : AnalyticAt ℝ (fun x : K.Wt d × Matrix T d ℝ => x.1.1 i j) x :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : K.C => ℝ) j).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => K.C → ℝ) i).comp
          ((ContinuousLinearMap.fst ℝ (Matrix d K.C ℝ) K.E).comp
            (ContinuousLinearMap.fst ℝ (K.Wt d) (Matrix T d ℝ))))).analyticAt x
    exact e1.fun_mul e2
  exact h.comp h1 (Set.mapsTo_univ _ _)

variable {K} in
/-- **The motion is a derivative along a line of weights,** for each number. -/
theorem Analytic.hasDerivAt_line (h : K.Analytic) (θ η : K.Wt d) (v : Matrix T d ℝ) (t : T)
    (j : J) :
    HasDerivAt (fun s : ℝ => K.val (θ + s • η) v t j) (K.dot θ v η t j) 0 := by
  have h1 : DifferentiableAt ℝ (fun θ' => K.val θ' v) θ := by
    exact ((h.val (θ, v) (Set.mem_univ _)).comp_of_eq (f := fun θ' : K.Wt d => (θ', v))
      (analyticAt_id.prod analyticAt_const) rfl).differentiableAt
  have h2 : HasDerivAt (fun s : ℝ => θ + s • η) η 0 := by
    have h3 := ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add θ
    rwa [one_smul] at h3
  have h3 := h1.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by rw [zero_smul, add_zero])
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h3 t) j

/-- **The directions along which no number of the core moves,** for any input. -/
noncomputable def still (θ : K.Wt d) : Submodule ℝ (K.Wt d) where
  carrier := {η | ∀ v, K.dot θ v η = 0}
  zero_mem' := fun v => map_zero _
  add_mem' := fun h h' v => by rw [map_add, h v, h' v, add_zero]
  smul_mem' := fun c _ h v => by rw [map_smul, h v, smul_zero]

/-- **The pairs `(η, ϑ)` with `ṗ_tj = ϑ_tj p_tj` for all inputs,** equation (8): along `η` every
number moves by a constant times itself. -/
noncomputable def pairs (θ : K.Wt d) : Submodule ℝ (K.Wt d × (T → J → ℝ)) where
  carrier := {x | ∀ v t j, K.dot θ v x.1 t j = x.2 t j * K.val θ v t j}
  zero_mem' := fun v t j => by
    show K.dot θ v 0 t j = 0 * _
    rw [map_zero, zero_mul]
    rfl
  add_mem' := fun {x y} h h' v t j => by
    show K.dot θ v (x.1 + y.1) t j = (x.2 t j + y.2 t j) * _
    rw [map_add, add_mul, ← h v t j, ← h' v t j]
    rfl
  smul_mem' := fun c x h v t j => by
    show K.dot θ v (c • x.1) t j = (c * x.2 t j) * _
    rw [map_smul, mul_assoc, ← h v t j]
    rfl

/-- The pairs whose numbers `ϑ_tj` do not depend on the token. -/
noncomputable def constPairs (θ : K.Wt d) : Submodule ℝ (K.Wt d × (J → ℝ)) where
  carrier := {x | ∀ v t j, K.dot θ v x.1 t j = x.2 j * K.val θ v t j}
  zero_mem' := fun v t j => by
    show K.dot θ v 0 t j = 0 * _
    rw [map_zero, zero_mul]
    rfl
  add_mem' := fun {x y} h h' v t j => by
    show K.dot θ v (x.1 + y.1) t j = (x.2 j + y.2 j) * _
    rw [map_add, add_mul, ← h v t j, ← h' v t j]
    rfl
  smul_mem' := fun c x h v t j => by
    show K.dot θ v (c • x.1) t j = (c * x.2 j) * _
    rw [map_smul, mul_assoc, ← h v t j]
    rfl

/-- **The symmetries of the core, for the upper bounds:** at generic weights there are at least
`sym` independent pairs with numbers `ϑ_j` that do not depend on the token. The core is analytic. -/
structure Symmetric (d : Type) [Fintype d] (sym : ℕ) : Prop where
  analytic : K.Analytic
  generic : Generically fun θ : K.Wt d => sym ≤ Module.finrank ℝ (K.constPairs θ)

/-- The same with directions along which the numbers do not move. -/
structure Fixed (d : Type) [Fintype d] (sym : ℕ) : Prop where
  analytic : K.Analytic
  generic : Generically fun θ : K.Wt d => sym ≤ Module.finrank ℝ (K.still θ)

/-- **The core has no other symmetries, for the lower bounds:** at some weights the pairs form a
space of dimension at most `sym`, and no number vanishes for all inputs. -/
def Rigid (d : Type) [Fintype d] (sym : ℕ) : Prop :=
  ∃ θ : K.Wt d, Module.finrank ℝ (K.pairs θ) ≤ sym ∧ ∀ t j, ∃ v, K.val θ v t j ≠ 0

/-- **What an output normalization needs of a core:** at some weights the directions along which no
number moves form a space of dimension at most `sym`, no number vanishes for all inputs, and the
equation (9) of the paper, `ȯ_j = (ϑ_j + c ∑_l ϑ_l o_l²) o_j`, with the sum over the group of `j`,
forces `ϑ = 0`. -/
def NormRigid (d : Type) [Fintype d] {B : Type} [DecidableEq B] (grp : J → B) (sym : ℕ) : Prop :=
  ∃ θ : K.Wt d, Module.finrank ℝ (K.still θ) ≤ sym ∧ (∀ t j, ∃ v, K.val θ v t j ≠ 0) ∧
    ∀ (η : K.Wt d) (ϑ : T → J → ℝ) (c : B → ℝ), (∀ b, 0 < c b) →
      (∀ v t j, K.dot θ v η t j
        = (ϑ t j + c (grp j) * ∑ l with grp l = grp j, ϑ t l * K.val θ v t l ^ 2) * K.val θ v t j) →
      ϑ = 0

/-- **A core with an output normalization and gains:** `γ ⊙ N(o)`, with an RMSNorm on every group of
output channels and gains `γ`, one for every element of `Γ`. The channel `j` has the gain `gi j`. -/
noncomputable def normed {B Γ : Type} [DecidableEq B] [Fintype Γ] (grp : J → B) (ε : B → ℝ)
    (gi : J → Γ) : Core T J where
  C := K.C
  E := K.E × (Γ → ℝ)
  p Z e := Matrix.of fun t j => e.2 (gi j) * rmsGroups grp ε (K.p Z e.1 t) j

end Core

/-! ### The output gates -/

/-- **The columns of the output gates:** the arguments of the gates are `v W (up e)`, with a matrix
`W` that acts on the input and another parameter `e`. -/
structure Gate (J : Type) where
  C : Type
  E : Type
  [fintypeC : Fintype C]
  [normedE : NormedAddCommGroup E]
  [spaceE : NormedSpace ℝ E]
  [finiteE : FiniteDimensional ℝ E]
  up : E → Matrix C J ℝ

attribute [instance] Gate.fintypeC Gate.normedE Gate.spaceE Gate.finiteE

namespace Gate

variable {J : Type} [Fintype J]

/-- **Gates with a matrix `W_G`** with one column for every output channel. -/
noncomputable def full (J : Type) [Fintype J] [DecidableEq J] : Gate J where
  C := J
  E := Fin 0 → ℝ
  up _ := 1

/-- **Gates with a product `W↓ W↑` of rank `r`.** -/
noncomputable def lowRank (r : ℕ) (J : Type) [Fintype J] : Gate J where
  C := Fin r
  E := Matrix (Fin r) J ℝ
  up := id

variable (G : Gate J)

/-- The weights of the gates. -/
abbrev Wt (d : Type) : Type := Matrix d G.C ℝ × G.E

variable {d : Type} [Fintype d]

/-- **The columns of the gates,** `W (up e)`. -/
def col (φ : G.Wt d) : Matrix d J ℝ := φ.1 * G.up φ.2

/-- The directions along which no column of the gates moves. -/
noncomputable def still (φ : G.Wt d) : Submodule ℝ (G.Wt d) :=
  LinearMap.ker (fderiv ℝ G.col φ).toLinearMap

/-- The symmetries of the gates, for the upper bounds. -/
structure Symmetric (d : Type) [Fintype d] (sym : ℕ) : Prop where
  analytic : AnalyticOnNhd ℝ G.up Set.univ
  generic : Generically fun φ : G.Wt d => sym ≤ Module.finrank ℝ (G.still φ)

/-- **The gates have no other symmetries, for the lower bounds,** at weights at which their
arguments grow at rates that tell them apart: for some input `y` they are positive and linearly
independent over the rational numbers. -/
def Rigid (d : Type) [Fintype d] (sym : ℕ) : Prop :=
  ∃ φ : G.Wt d, Module.finrank ℝ (G.still φ) ≤ sym ∧
    ∃ y : d → ℝ, (∀ j, 0 < (y ᵥ* G.col φ) j) ∧ LinearIndependent ℚ (y ᵥ* G.col φ)

end Gate

/-! ### The layers -/

variable {T J d : Type} [Fintype T] [Fintype J] [Fintype d]

/-- **A layer with output gates,** `f_t = g_t ⊙ p_t`, multiplied by `W_O`. -/
noncomputable def gated (K : Core T J) (G : Gate J) (a : Act) : LayerSpec T d where
  In := K.Wt d × G.Wt d
  w := J
  f q v := Matrix.of fun t j => a.fn ((v * G.col q.2) t j) * K.val q.1 v t j

/-- **A layer with a normalization after the output gates,** `f_t = γ ⊙ N(g_t ⊙ o_t)`, multiplied by
`W_O`, with an RMSNorm on every group of output channels and one gain for every channel. -/
noncomputable def gatedNorm {B : Type} [DecidableEq B] (K : Core T J) (G : Gate J) (a : Act)
    (grp : J → B) (ε : B → ℝ) : LayerSpec T d where
  In := (K.Wt d × G.Wt d) × (J → ℝ)
  w := J
  f q v := Matrix.of fun t j => q.2 j *
    rmsGroups grp ε (fun l => a.fn ((v * G.col q.1.2) t l) * K.val q.1.1 v t l) j

end LinearHybrid
