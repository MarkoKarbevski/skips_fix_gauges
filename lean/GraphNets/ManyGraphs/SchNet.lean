import GraphNets.General.Graphs
import GraphNets.General.Blocks
import GraphNets.General.FullRank
import GraphNets.General.Moves
import GraphNets.General.Volume
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Theorem 1 for SchNet

Paper, Appendix A: "An atom of element `z` starts with row `z` of a table `M`. The data have `E`
elements. Each of `T` interactions computes, with the shifted softplus `s`,
`c_v = ∑_{w ≠ v} (h_w W_t) ∘ φ_t(r_vw)`, `φ_t(r) = s(ψ(r) P_t + p_t) P'_t + p'_t`,
`h_v ← h_v + s(c_v B_t + b_t) B'_t + b'_t`. Here `ψ(r)` are functions of the distance `r_vw` between
two atoms, and all states have `d` numbers. The readout is `∑_v s(h_v R + ϱ) R' + ϱ'` with `d/2`
units."

The elements of the data are `ε`, and `ζ` are the other rows of the table. There are `m + 2`
interactions, and `ρ` are the units of the readout.

* `schnet`: this network.
* `ae_funDim_schnet`: for almost all weights at least `d² + (d - E) d + (d - ρ) d + (2 T + 2) d + ζ
  d` parameters are redundant. With `ρ = d/2` and `ζ = Z - E` this is `5/2 d² + (2 T + 2 + Z - 2 E)
  d`.
* `schnet_qm9`: the numbers for the trained models, `54,272` of `455,809`.
-/

-- the spaces of the parameters are products of many parts
set_option synthInstance.maxSize 2000

namespace GraphNets

open Matrix MeasureTheory

variable {ε ζ β d ρ : Type} {m : ℕ} [Fintype ε] [Fintype ζ] [Fintype β] [Fintype d] [Fintype ρ]

/-- **A molecule:** the elements of its atoms, and the functions `ψ` of the distance for every pair
of atoms. -/
structure Molecule (ε β : Type) where
  n : ℕ
  element : Fin n → ε
  ψ : Fin n → Fin n → β → ℝ

/-- The shifted softplus `log(1 + e^z) - log 2`. -/
noncomputable def ssp (z : ℝ) : ℝ := Real.log (1 + Real.exp z) - Real.log 2

/-- The parameters `(W, (P, p, P', p'), (B, b, B', b'))` of an interaction. -/
abbrev SchnetLayer (β d : Type) : Type :=
  (d → d → ℝ) × ((β → d → ℝ) × (d → ℝ) × (d → d → ℝ) × (d → ℝ)) ×
    ((d → d → ℝ) × (d → ℝ) × (d → d → ℝ) × (d → ℝ))

/-- The parameters of SchNet: the table, the interactions, and the readout `(R, ϱ, R', ϱ')`. -/
abbrev SchnetParams (ε ζ β d ρ : Type) (m : ℕ) : Type :=
  (ε ⊕ ζ → d → ℝ) × (Fin (m + 2) → SchnetLayer β d) ×
    ((d → ρ → ℝ) × (ρ → ℝ) × (ρ → ℝ) × ℝ)

/-- **An interaction of SchNet.** -/
noncomputable def schnetLayer (p : SchnetLayer β d) (G : Molecule ε β) (h : Fin G.n → d → ℝ) :
    Fin G.n → d → ℝ :=
  let (W, (P, p₁, P', p₁'), (B, b, B', b')) := p
  let φ : Fin G.n → Fin G.n → d → ℝ := fun v w =>
    (fun i => ssp ((G.ψ v w ᵥ* of P + p₁) i)) ᵥ* of P' + p₁'
  let c : Fin G.n → d → ℝ := fun v =>
    ∑ w ∈ Finset.univ.erase v, fun i => (h w ᵥ* of W) i * φ v w i
  fun v => h v + ((fun i => ssp ((c v ᵥ* of B + b) i)) ᵥ* of B' + b')

/-- The states of the atoms after all interactions. -/
noncomputable def schnetStates (θ : SchnetParams ε ζ β d ρ m) (G : Molecule ε β) :
    Fin G.n → d → ℝ :=
  Fin.foldl (m + 2) (fun h t => schnetLayer (θ.2.1 t) G h) fun v => θ.1 (Sum.inl (G.element v))

/-- **SchNet,** the energy of a molecule. -/
noncomputable def schnet (θ : SchnetParams ε ζ β d ρ m) (G : Molecule ε β) : ℝ :=
  let (R, r, R', r') := θ.2.2
  ∑ v, ((fun i => ssp ((schnetStates θ G v ᵥ* of R + r) i)) ⬝ᵥ R' + r')

/-! ### Helper lemmas: moves that keep the energy -/

section Moves

omit [Fintype ε] [Fintype ζ]

/-- If the numbers that the readout reads and the last two parts of the readout stay the same, the
energy does. -/
private theorem schnet_congr {θ θ' : SchnetParams ε ζ β d ρ m} {G : Molecule ε β}
    (h : ∀ v, schnetStates θ' G v ᵥ* of θ'.2.2.1 + θ'.2.2.2.1
      = schnetStates θ G v ᵥ* of θ.2.2.1 + θ.2.2.2.1) (h' : θ'.2.2.2.2 = θ.2.2.2.2) :
    schnet θ' G = schnet θ G := by
  change ∑ v, ((fun i => ssp ((schnetStates θ' G v ᵥ* of θ'.2.2.1 + θ'.2.2.2.1) i))
    ⬝ᵥ θ'.2.2.2.2.1 + θ'.2.2.2.2.2) = _
  simp only [h, h']
  rfl

omit [Fintype ρ] in
/-- If the states after the first interaction and all later interactions stay the same, the last
states do. -/
private theorem schnetStates_congr {θ θ' : SchnetParams ε ζ β d ρ m} {G : Molecule ε β}
    (h0 : schnetLayer (θ'.2.1 0) G (fun v => θ'.1 (Sum.inl (G.element v)))
      = schnetLayer (θ.2.1 0) G fun v => θ.1 (Sum.inl (G.element v)))
    (h : ∀ s : Fin (m + 1), schnetLayer (θ'.2.1 s.succ) G = schnetLayer (θ.2.1 s.succ) G) :
    schnetStates θ' G = schnetStates θ G :=
  congrArg₂ (fun f H => Fin.foldl (m + 1) f H) (funext₂ fun H s => congrFun (h s) H) h0

/-- The outputs `s(c_v B + b)` of an interaction, as a function of the rows `g w = h_w W`. -/
private noncomputable def schnetHidden (P : β → d → ℝ) (p : d → ℝ) (P' : d → d → ℝ)
    (p' : d → ℝ) (B : d → d → ℝ) (b : d → ℝ) (G : Molecule ε β) (g : Fin G.n → d → ℝ)
    (v : Fin G.n) : d → ℝ := fun i =>
  ssp (((∑ w ∈ Finset.univ.erase v, fun i => g w i
    * ((fun i => ssp ((G.ψ v w ᵥ* of P + p) i)) ᵥ* of P' + p' : d → ℝ) i) ᵥ* of B + b) i)

/-- The states after an interaction. -/
private theorem schnetLayer_apply (p : SchnetLayer β d) (G : Molecule ε β) (h : Fin G.n → d → ℝ)
    (v : Fin G.n) : schnetLayer p G h v = h v + (schnetHidden p.2.1.1 p.2.1.2.1 p.2.1.2.2.1
      p.2.1.2.2.2 p.2.2.1 p.2.2.2.1 G (fun w => h w ᵥ* of p.1) v ᵥ* of p.2.2.2.2.1
        + p.2.2.2.2.2) := rfl

/-- **Three factors:** the columns of `W` times `α`, those of `P'` and `p'` times `γ`, and the rows
of `B` times `δ` give the same hidden units, if `α γ δ = 1`. -/
private theorem schnetHidden_scale (P : β → d → ℝ) (p : d → ℝ) (P' : d → d → ℝ) (p' : d → ℝ)
    (B : d → d → ℝ) (b : d → ℝ) {α γ δ : d → ℝ} (h : ∀ i, α i * γ i * δ i = 1)
    {G : Molecule ε β} {g g' : Fin G.n → d → ℝ} (hg : ∀ w i, g' w i = g w i * α i) :
    schnetHidden P p (fun i j => P' i j * γ j) (fun j => p' j * γ j) (fun i j => δ i * B i j) b G g'
      = schnetHidden P p P' p' B b G g := by
  have h1 : ∀ (z : d → ℝ) (i : d), (z ᵥ* of (fun i j => P' i j * γ j) + fun j => p' j * γ j) i
      = (z ᵥ* of P' + p') i * γ i := fun z i => by
    simp only [Matrix.vecMul, dotProduct, of_apply, Pi.add_apply, add_mul, Finset.sum_mul,
      mul_assoc]
  have h2 : ∀ (c c' : d → ℝ), (∀ i, c' i * δ i = c i) →
      c' ᵥ* of (fun i j => δ i * B i j) = c ᵥ* of B := fun c c' hc => by
    funext j
    simp only [Matrix.vecMul, dotProduct, of_apply, ← mul_assoc, hc]
  funext v i
  simp only [schnetHidden]
  rw [h2]
  intro i
  simp only [Finset.sum_apply, Finset.sum_mul, h1, hg]
  refine Finset.sum_congr rfl fun w _ => ?_
  linear_combination (g w i * ((fun i => ssp ((G.ψ v w ᵥ* of P + p) i)) ᵥ* of P' + p') i) * h i

/-- **Another basis of the states** for an interaction. -/
private theorem schnetLayer_basis [DecidableEq d] (p : SchnetLayer β d) {A A' : Matrix d d ℝ}
    (h : A * A' = 1) (G : Molecule ε β) (H : Fin G.n → d → ℝ) :
    schnetLayer (A' * of p.1, p.2.1, (p.2.2.1, p.2.2.2.1, of p.2.2.2.2.1 * A, p.2.2.2.2.2 ᵥ* A))
      G (fun v => H v ᵥ* A) = fun v => schnetLayer p G H v ᵥ* A := by
  funext v
  have h1 : ∀ w, H w ᵥ* A ᵥ* of (A' * of p.1) = H w ᵥ* of p.1 := fun w => by
    change H w ᵥ* A ᵥ* (A' * of p.1) = _
    rw [vecMul_vecMul, ← Matrix.mul_assoc, h, Matrix.one_mul]
  simp only [schnetLayer_apply, h1, add_vecMul, vecMul_vecMul]
  rfl

/-- The parameters with other factors: `α` for the columns of `W`, `γ` for those of `P'` and `p'`,
and `δ` for the rows of `B`. -/
private def scaled (θ : SchnetParams ε ζ β d ρ m) (α γ δ : Fin (m + 2) → d → ℝ) :
    SchnetParams ε ζ β d ρ m :=
  (θ.1, fun s => (fun i j => (θ.2.1 s).1 i j * α s j,
    ((θ.2.1 s).2.1.1, (θ.2.1 s).2.1.2.1, fun i j => (θ.2.1 s).2.1.2.2.1 i j * γ s j,
      fun j => (θ.2.1 s).2.1.2.2.2 j * γ s j),
    (fun i j => δ s i * (θ.2.1 s).2.2.1 i j, (θ.2.1 s).2.2.2)), θ.2.2)

/-- If the product of the three factors is `1`, the energy stays the same. -/
private theorem schnet_scaled {θ : SchnetParams ε ζ β d ρ m} {α γ δ : Fin (m + 2) → d → ℝ}
    (h : ∀ s i, α s i * γ s i * δ s i = 1) (G : Molecule ε β) :
    schnet (scaled θ α γ δ) G = schnet θ G := by
  have h1 : ∀ s, schnetLayer ((scaled θ α γ δ).2.1 s) G = schnetLayer (θ.2.1 s) G := fun s => by
    funext H v
    have h2 := schnetHidden_scale (θ.2.1 s).2.1.1 (θ.2.1 s).2.1.2.1 (θ.2.1 s).2.1.2.2.1
      (θ.2.1 s).2.1.2.2.2 (θ.2.1 s).2.2.1 (θ.2.1 s).2.2.2.1 (h s) (G := G)
      (g := fun w => H w ᵥ* of (θ.2.1 s).1)
      (g' := fun w => H w ᵥ* of fun i j => (θ.2.1 s).1 i j * α s j) fun w i => by
        simp only [Matrix.vecMul, dotProduct, of_apply, Finset.sum_mul, mul_assoc]
    rw [schnetLayer_apply, schnetLayer_apply, ← h2]
    rfl
  refine schnet_congr (fun v => ?_) rfl
  rw [schnetStates_congr (θ := θ) (congrFun (h1 0) _) fun s => h1 s.succ]
  rfl

/-- The parameters in the basis `A` of the states, with the inverse `A'`. -/
private def inBasis (θ : SchnetParams ε ζ β d ρ m) (A A' : Matrix d d ℝ) :
    SchnetParams ε ζ β d ρ m :=
  (fun e => θ.1 e ᵥ* A, fun s => (fun i j => (A' * of (θ.2.1 s).1) i j, (θ.2.1 s).2.1,
    ((θ.2.1 s).2.2.1, (θ.2.1 s).2.2.2.1, fun i j => (of (θ.2.1 s).2.2.2.2.1 * A) i j,
      (θ.2.1 s).2.2.2.2.2 ᵥ* A)), (fun i j => (A' * of θ.2.2.1) i j, θ.2.2.2))

/-- The energy does not depend on the basis of the states. -/
private theorem schnet_inBasis {θ : SchnetParams ε ζ β d ρ m} [DecidableEq d]
    {A A' : Matrix d d ℝ} (h : A * A' = 1) (G : Molecule ε β) :
    schnet (inBasis θ A A') G = schnet θ G := by
  have h1 : schnetStates (inBasis θ A A') G = fun v => schnetStates θ G v ᵥ* A :=
    foldl_hom (fun (H : Fin G.n → d → ℝ) v => H v ᵥ* A)
      (fun H s => schnetLayer_basis (θ.2.1 s) h G H) _
  refine schnet_congr (fun v => ?_) rfl
  change _ ᵥ* (A' * of θ.2.2.1) + θ.2.2.2.1 = _
  rw [h1, vecMul_vecMul, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- The rows of the table for the elements of the data. -/
private def rows (θ : SchnetParams ε ζ β d ρ m) : Matrix ε d ℝ := of fun e => θ.1 (Sum.inl e)

/-- The parameters with the row `t c` added to the table and subtracted from the first `b'`. The
first `W` changes by `-r u c W`. -/
private def biased (θ : SchnetParams ε ζ β d ρ m) (u c : d → ℝ) (t r : ℝ) :
    SchnetParams ε ζ β d ρ m :=
  (fun e => θ.1 e + t • c, fun s => if s = 0 then
    (fun i j => (θ.2.1 0).1 i j + r * -(u i * (c ᵥ* of (θ.2.1 0).1) j), (θ.2.1 0).2.1,
      ((θ.2.1 0).2.2.1, (θ.2.1 0).2.2.2.1, (θ.2.1 0).2.2.2.2.1, (θ.2.1 0).2.2.2.2.2 + t • -c))
    else θ.2.1 s, θ.2.2)

/-- If `M u = 1` and `r` fits to `t`, the energy stays the same, because `(M + t 1 c) W` does. -/
private theorem schnet_biased {θ : SchnetParams ε ζ β d ρ m} {u c : d → ℝ} {t r : ℝ}
    (hu : rows θ *ᵥ u = 1) (hr : r * (1 + t * (c ⬝ᵥ u)) = t) (G : Molecule ε β) :
    schnet (biased θ u c t r) G = schnet θ G := by
  have h1 : ∀ e, (θ.1 (Sum.inl e) + t • c) ᵥ* of (fun i j => (θ.2.1 0).1 i j
      + r * -(u i * (c ᵥ* of (θ.2.1 0).1) j)) = θ.1 (Sum.inl e) ᵥ* of (θ.2.1 0).1 := fun e => by
    have h2 : θ.1 (Sum.inl e) ⬝ᵥ u = 1 := congrFun hu e
    have h3 : of (fun i j => (θ.2.1 0).1 i j + r * -(u i * (c ᵥ* of (θ.2.1 0).1) j))
        = of (θ.2.1 0).1 - r • vecMulVec u (c ᵥ* of (θ.2.1 0).1) := by
      ext; simp [vecMulVec_apply, sub_eq_add_neg]
    rw [h3, vecMul_sub, vecMul_smul, vecMul_vecMulVec, add_vecMul, add_dotProduct, h2,
      smul_vecMul, smul_dotProduct, smul_eq_mul, smul_smul, hr, add_sub_cancel_right]
  have h2 : schnetStates (biased θ u c t r) G = schnetStates θ G := by
    refine schnetStates_congr (funext fun v => ?_) fun s => by
      simp only [biased, Fin.succ_ne_zero, ite_false]
    simp only [biased, ite_true, schnetLayer_apply, h1, smul_neg]
    abel
  refine schnet_congr (fun v => ?_) rfl
  rw [h2]
  rfl

end Moves

/-! ### Helper lemmas: the velocities of the moves -/

section Velocities

variable (θ : SchnetParams ε ζ β d ρ m)

omit [Fintype ζ] [Fintype β] [Fintype ρ]

omit [Fintype ε] in
/-- **What no molecule reads at the start:** the rows `ζ` of the table change by `z`, and the first
`W` by a matrix `D` with `M D = 0`. -/
private def firstDir : (ζ → d → ℝ) × LinearMap.ker (mulLeftLinearMap d ℝ (rows θ)) →ₗ[ℝ]
    SchnetParams ε ζ β d ρ m where
  toFun x := (Sum.elim 0 x.1, fun s => if s = 0 then (fun i j => x.2.1 i j, 0, 0) else 0, 0)
  map_add' x y := by
    refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun s => ?_) (add_zero _).symm)
    · cases e <;> simp
    · by_cases hs : s = 0 <;> simp only [hs, ite_true, ite_false] <;> ext <;> simp [hs]
  map_smul' r x := by
    refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun s => ?_) (smul_zero _).symm)
    · cases e <;> simp
    · by_cases hs : s = 0 <;> simp only [hs, ite_true, ite_false] <;> ext <;> simp [hs]

omit [Fintype ε] [Fintype d] in
/-- **Three factors:** the velocities for the columns of `W`, those of `P'` and `p'`, and the rows
of `B`. -/
private def scaleDir : (Fin (m + 2) → d → ℝ) × (Fin (m + 2) → d → ℝ) →ₗ[ℝ]
    SchnetParams ε ζ β d ρ m where
  toFun x := (0, fun s => (fun i j => (θ.2.1 s).1 i j * x.1 s j,
    (0, 0, fun i j => (θ.2.1 s).2.1.2.2.1 i j * x.2 s j, fun j => (θ.2.1 s).2.1.2.2.2 j * x.2 s j),
    (fun i j => -(x.1 s i + x.2 s i) * (θ.2.1 s).2.2.1 i j, 0, 0, 0)), 0)
  map_add' x y := by
    ext <;> simp <;> ring
  map_smul' r x := by
    ext <;> simp <;> ring

omit [Fintype ε] in
/-- **Basis of the states:** the velocities for the basis `exp (t K)`. -/
private def basisDir : Matrix d d ℝ →ₗ[ℝ] SchnetParams ε ζ β d ρ m where
  toFun K := (fun e => θ.1 e ᵥ* K, fun s => (fun i j => (-K * of (θ.2.1 s).1) i j, 0,
    (0, 0, fun i j => (of (θ.2.1 s).2.2.2.2.1 * K) i j, (θ.2.1 s).2.2.2.2.2 ᵥ* K)),
    (fun i j => (-K * of θ.2.2.1) i j, 0, 0, 0))
  map_add' K K' := by
    ext <;> simp [vecMul_add, Matrix.mul_add, Matrix.add_mul] <;> ring
  map_smul' r K := by
    ext <;> simp [vecMul_smul]

omit [Fintype ε] in
/-- **The first bias** moves into the table, and the first `W` takes care of it. -/
private def biasDir (u : d → ℝ) : (d → ℝ) →ₗ[ℝ] SchnetParams ε ζ β d ρ m where
  toFun c := (fun _ => c, fun s => if s = 0 then (fun i j => -(u i * (c ᵥ* of (θ.2.1 0).1) j), 0,
    (0, 0, 0, -c)) else 0, 0)
  map_add' c c' := by
    refine Prod.ext (funext fun e => by simp) (Prod.ext (funext fun s => ?_) (add_zero _).symm)
    by_cases hs : s = 0 <;> simp only [hs, ite_true, ite_false] <;> ext <;>
      simp [add_vecMul, hs] <;> ring
  map_smul' r c := by
    refine Prod.ext (funext fun e => by simp) (Prod.ext (funext fun s => ?_) (smul_zero _).symm)
    by_cases hs : s = 0 <;> simp only [hs, ite_true, ite_false] <;> ext <;>
      simp [smul_vecMul, hs]; ring

omit [Fintype ε] in
/-- **Only `R` reads the last states:** the last `B'` changes by a matrix `D` with `D R = 0`, and
the last `b'` by `c`, which moves into the bias of the readout. -/
private def lastDir : LinearMap.ker (mulRightLinearMap d ℝ (of θ.2.2.1 : Matrix d ρ ℝ)) × (d → ℝ)
    →ₗ[ℝ] SchnetParams ε ζ β d ρ m where
  toFun x := (0, fun s => if s = Fin.last (m + 1) then (0, 0, (0, 0, fun i j => x.1.1 i j, x.2))
    else 0, (0, -(x.2 ᵥ* of θ.2.2.1), 0, 0))
  map_add' x y := by
    refine Prod.ext (add_zero _).symm (Prod.ext (funext fun s => ?_) ?_)
    · by_cases hs : s = Fin.last (m + 1) <;> simp only [hs, ite_true, ite_false] <;> ext <;>
        simp [hs]
    · simp [add_vecMul, add_comm]
  map_smul' r x := by
    refine Prod.ext (smul_zero _).symm (Prod.ext (funext fun s => ?_) ?_)
    · by_cases hs : s = Fin.last (m + 1) <;> simp only [hs, ite_true, ite_false] <;> ext <;>
        simp [hs]
    · simp [smul_vecMul]

end Velocities

/-! ### Helper lemmas: the velocities are invisible -/

section Invisible

open Filter Topology

variable {θ : SchnetParams ε ζ β d ρ m}

/-- What no molecule reads at the start is invisible. -/
private theorem firstDir_mem (x) : firstDir θ x ∈ invisible schnet θ := by
  refine mem_invisible_of_line fun t G => schnet_congr (fun v => ?_) ?_
  · have h : schnetStates (θ + t • firstDir θ x) G = schnetStates θ G := by
      refine schnetStates_congr ?_ fun s => ?_
      · funext v
        have h1 : ∀ e, ((θ + t • firstDir θ x).1 (Sum.inl e) : d → ℝ) = θ.1 (Sum.inl e) :=
          fun e => by simp [firstDir]
        have hx : rows θ * x.2.1 = 0 := LinearMap.mem_ker.1 x.2.2
        have h2 : ∀ e, θ.1 (Sum.inl e) ᵥ* of ((θ + t • firstDir θ x).2.1 0).1
            = θ.1 (Sum.inl e) ᵥ* of (θ.2.1 0).1 := fun e => by
          have h3 : θ.1 (Sum.inl e) ᵥ* x.2.1 = 0 := congrFun hx e
          have h4 : of ((θ + t • firstDir θ x).2.1 0).1 = of (θ.2.1 0).1 + t • x.2.1 := by
            ext; simp [firstDir]
          rw [h4, vecMul_add, vecMul_smul, h3, smul_zero, add_zero]
        simp only [schnetLayer_apply, h1, h2]
        simp [firstDir]
      · simp [firstDir]
    rw [h]
    simp [firstDir]
  · simp [firstDir]

/-- The velocities for the three factors `e^{t a}`, `e^{t c}` and `e^{-t (a + c)}` are invisible. -/
private theorem scaleDir_mem (x) : scaleDir θ x ∈ invisible schnet θ := by
  refine mem_invisible_of_curve (fun t => scaled θ (fun s j => Real.exp (t * x.1 s j))
    (fun s j => Real.exp (t * x.2 s j)) fun s i => Real.exp (t * -(x.1 s i + x.2 s i)))
    (by ext <;> simp [scaled]) ?_ (Eventually.of_forall fun t G => schnet_scaled (fun s i => ?_) G)
  · refine (hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk (hasDerivAt_pi.2 fun s => ?_)
      (hasDerivAt_const _ _))
    refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ((hasDerivAt_const _ _).prodMk
      ((hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk ?_ ?_)))
      (HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)))
    · exact hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => (hasDerivAt_exp_mul _).const_mul _
    · exact hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => (hasDerivAt_exp_mul _).const_mul _
    · exact hasDerivAt_pi.2 fun j => (hasDerivAt_exp_mul _).const_mul _
    · exact hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => (hasDerivAt_exp_mul _).mul_const _
  · rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add, add_neg_cancel, mul_zero,
      Real.exp_zero]

/-- The velocities for another basis of the states are invisible. -/
private theorem basisDir_mem (K) : basisDir θ K ∈ invisible schnet θ := by
  classical
  obtain ⟨A, A', h⟩ := exists_basisCurve K
  refine mem_invisible_of_curve (fun t => inBasis θ (A t) (A' t))
    (by ext <;> simp [inBasis, h.zero, h.zero']) ?_
    (Eventually.of_forall fun t => schnet_inBasis (h.mul_eq_one t))
  refine (hasDerivAt_pi.2 fun e => h.hasDerivAt_bias _).prodMk (HasDerivAt.prodMk
    (hasDerivAt_pi.2 fun s => ?_) ((h.hasDerivAt_read _).prodMk (hasDerivAt_const _ _)))
  exact (h.hasDerivAt_read _).prodMk ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
    ((hasDerivAt_const _ _).prodMk ((h.hasDerivAt_write _).prodMk (h.hasDerivAt_bias _)))))

/-- The velocities for the last interaction are invisible, because only `R` reads it. -/
private theorem lastDir_mem (x) : lastDir θ x ∈ invisible schnet θ := by
  refine mem_invisible_of_line fun t G => schnet_congr (fun v => ?_) (by simp [lastDir])
  have h : ∀ θ : SchnetParams ε ζ β d ρ m, schnetStates θ G
      = schnetLayer (θ.2.1 (Fin.last (m + 1))) G (Fin.foldl (m + 1)
        (fun H s => schnetLayer (θ.2.1 s.castSucc) G H) fun v => θ.1 (Sum.inl (G.element v))) :=
    fun θ => Fin.foldl_succ_last _ _
  have hx : x.1.1 * of θ.2.2.1 = 0 := LinearMap.mem_ker.1 x.1.2
  have h1 : ∀ z : d → ℝ, z ᵥ* of ((θ + t • lastDir θ x).2.1 (Fin.last (m + 1))).2.2.2.2.1
      + ((θ + t • lastDir θ x).2.1 (Fin.last (m + 1))).2.2.2.2.2
        = z ᵥ* of (θ.2.1 (Fin.last (m + 1))).2.2.2.2.1 + (θ.2.1 (Fin.last (m + 1))).2.2.2.2.2
          + t • (z ᵥ* x.1.1 + x.2) := fun z => by
    have h2 : of ((θ + t • lastDir θ x).2.1 (Fin.last (m + 1))).2.2.2.2.1
        = of (θ.2.1 (Fin.last (m + 1))).2.2.2.2.1 + t • x.1.1 := by
      ext; simp [lastDir]
    rw [h2, vecMul_add, vecMul_smul, smul_add]
    simp only [lastDir, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.fst_add, Pi.add_apply,
      Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, ite_true]
    abel
  rw [h, h]
  simp only [schnetLayer_apply, h1]
  simp [lastDir, Fin.castSucc_ne_last, add_vecMul, smul_vecMul, vecMul_vecMul, hx]
  abel

/-- The velocity for the first bias is invisible, if `M u = 1`. -/
private theorem biasDir_mem {u : d → ℝ} (hu : rows θ *ᵥ u = 1) (c) :
    biasDir θ u c ∈ invisible schnet θ := by
  have hf : HasDerivAt (fun t : ℝ => t / (1 + t * (c ⬝ᵥ u))) 1 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).fun_div
      (((hasDerivAt_id (0 : ℝ)).mul_const (c ⬝ᵥ u)).const_add 1) (by simp)
    exact h.congr_deriv (by simp)
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), 1 + t * (c ⬝ᵥ u) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp)
  refine mem_invisible_of_curve (fun t => biased θ u c t (t / (1 + t * (c ⬝ᵥ u)))) ?_ ?_
    (hne.mono fun t ht => schnet_biased hu (div_mul_cancel₀ _ ht))
  · refine Prod.ext (by simp [biased]) (Prod.ext (funext fun s => ?_) rfl)
    by_cases hs : s = 0 <;> simp [biased, hs]
  · have h1 : ∀ c a : d → ℝ, HasDerivAt (fun t : ℝ => a + t • c) c 0 := fun c a => by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const c).const_add a
    refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun e => h1 _ _) (HasDerivAt.prodMk
      (hasDerivAt_pi.2 fun s => ?_) (hasDerivAt_const _ _))
    by_cases hs : s = 0 <;> simp only [hs, ite_true, ite_false]
    · refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_)
        ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
          ((hasDerivAt_const _ _).prodMk (h1 _ _)))))
      simpa using (hf.mul_const (-(u i * (c ᵥ* of (θ.2.1 0).1) j))).const_add ((θ.2.1 0).1 i j)
    · exact hasDerivAt_const _ _

end Invisible

/-! ### Helper lemmas: the velocities are independent -/

section Independent

variable [DecidableEq d]

/-- The conditions on the weights: no entry of `p'` and no diagonal entry of `B` is zero, the second
`W` is invertible, and `M u = 1`. They hold for almost all weights. -/
private structure Generic (θ : SchnetParams ε ζ β d ρ m) (u : d → ℝ) : Prop where
  bias : ∀ s i, (θ.2.1 s).2.1.2.2.2 i ≠ 0
  read : ∀ s i, (θ.2.1 s).2.2.1 i i ≠ 0
  second : (of (θ.2.1 1).1).det ≠ 0
  first : rows θ *ᵥ u = 1

omit [Fintype ε] [Fintype ζ] [Fintype β] [Fintype ρ] in
/-- All velocities together are independent. -/
private theorem injective_moves {θ : SchnetParams ε ζ β d ρ m} {u : d → ℝ} (h : Generic θ u) :
    Function.Injective ((firstDir θ).coprod ((scaleDir θ).coprod ((basisDir θ).coprod
      ((biasDir θ u).coprod (lastDir θ))))) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨⟨z, D⟩, ⟨a, c⟩, K, e, ⟨D', e'⟩⟩ h0
  simp only [LinearMap.coprod_apply] at h0
  -- read off `p'`, then `B`, the second `W`, the first `b'`, and the rest
  have hc : ∀ s i, c s i = 0 := fun s i => by
    have h1 := congrFun (congrArg (fun q => (q.2.1 s).2.1.2.2.2) h0) i
    simp only [firstDir, scaleDir, basisDir, biasDir, lastDir, LinearMap.coe_mk,
      AddHom.coe_mk, Prod.snd_add, Prod.fst_add, Pi.add_apply] at h1
    split_ifs at h1 <;> simpa [h.bias s i] using h1
  have ha : ∀ s i, a s i = 0 := fun s i => by
    have h1 := congrFun₂ (congrArg (fun q => (q.2.1 s).2.2.1) h0) i i
    simp only [firstDir, scaleDir, basisDir, biasDir, lastDir, LinearMap.coe_mk,
      AddHom.coe_mk, Prod.snd_add, Prod.fst_add, Pi.add_apply, hc] at h1
    split_ifs at h1 <;> simpa [h.read s i] using h1
  have hK : K = 0 := eq_zero_of_mul_eq_zero h.second (by
    ext i j
    have h1 := congrFun₂ (congrArg (fun q => (q.2.1 1).1) h0) i j
    simpa [firstDir, scaleDir, basisDir, biasDir, lastDir, apply_ite, ha] using h1)
  have he : e = 0 := by
    have h1 := congrArg (fun q => (q.2.1 0).2.2.2.2.2) h0
    simpa [firstDir, scaleDir, basisDir, biasDir, lastDir, hK] using h1
  have hz : z = 0 := funext fun x => by
    have h1 := congrArg (fun q => q.1 (Sum.inr x)) h0
    simpa [firstDir, scaleDir, basisDir, biasDir, lastDir, hK, he] using h1
  have hD : D = 0 := Subtype.ext (funext₂ fun i j => by
    have h1 := congrFun₂ (congrArg (fun q => (q.2.1 0).1) h0) i j
    simpa [firstDir, scaleDir, basisDir, biasDir, lastDir, hK, he, ha] using h1)
  have hD' : D' = 0 := Subtype.ext (funext₂ fun i j => by
    have h1 := congrFun₂ (congrArg (fun q => (q.2.1 (Fin.last _)).2.2.2.2.1) h0) i j
    simpa [firstDir, scaleDir, basisDir, biasDir, lastDir, hK] using h1)
  have he' : e' = 0 := by
    have h1 := congrArg (fun q => (q.2.1 (Fin.last _)).2.2.2.2.2) h0
    simpa [firstDir, scaleDir, basisDir, biasDir, lastDir, hK] using h1
  have ha' : a = 0 := funext₂ ha
  have hc' : c = 0 := funext₂ hc
  rw [hz, hD, ha', hc', hK, he, hD', he']
  rfl

end Independent

/-- The conditions hold for almost all weights. -/
private theorem ae_generic [DecidableEq d] (hε : Fintype.card ε ≤ Fintype.card d) :
    ∀ᵐ θ : SchnetParams ε ζ β d ρ m, ∃ u, Generic θ u := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hε
  have h1 : ∀ᵐ θ : SchnetParams ε ζ β d ρ m, ∀ s i, (θ.2.1 s).2.1.2.2.2 i ≠ 0 :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun i => ae_volume_apply_ne_zero
      { toFun := fun θ : SchnetParams ε ζ β d ρ m => (θ.2.1 s).2.1.2.2.2 i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } (p₀ := (0, fun _ => (0, (0, 0, 0, 1), 0), 0)) (by simp)
  have h2 : ∀ᵐ θ : SchnetParams ε ζ β d ρ m, ∀ s i, (θ.2.1 s).2.2.1 i i ≠ 0 :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun i => ae_volume_apply_ne_zero
      { toFun := fun θ : SchnetParams ε ζ β d ρ m => (θ.2.1 s).2.2.1 i i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } (p₀ := (0, fun _ => (0, 0, (1, 0)), 0)) (by simp)
  have h3 : ∀ᵐ θ : SchnetParams ε ζ β d ρ m, (of (θ.2.1 1).1).det ≠ 0 :=
    ae_volume_det_ne_zero
      { toFun := fun θ : SchnetParams ε ζ β d ρ m => of (θ.2.1 1).1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } (p₀ := (0, fun _ => ((1 : Matrix d d ℝ), 0), 0))
      (by change (1 : Matrix d d ℝ).det ≠ 0; simp)
  have h4 : ∀ᵐ θ : SchnetParams ε ζ β d ρ m, ((rows θ).submatrix id f).det ≠ 0 :=
    ae_volume_det_ne_zero
      { toFun := fun θ : SchnetParams ε ζ β d ρ m => (rows θ).submatrix id f
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      (p₀ := (Sum.elim (fun e i => if f e = i then 1 else 0) 0, 0))
      (by
        have h : ((1 : Matrix ε ε ℝ)).det ≠ 0 := by simp
        convert h
        ext i j
        simp [rows, Matrix.one_apply])
  filter_upwards [h1, h2, h3, h4] with θ h1 h2 h3 h4
  obtain ⟨u, hu⟩ := exists_mulVec_eq f h4 1
  exact ⟨u, h1, h2, h3, hu⟩

/-- **Theorem 1 for SchNet:** a lower bound for the number of redundant parameters, for almost all
weights. -/
theorem ae_funDim_schnet [Nonempty β] [Nonempty d] (hε : Fintype.card ε ≤ Fintype.card d)
    (hρ : Fintype.card ρ ≤ Fintype.card d) :
    ∀ᵐ θ : SchnetParams ε ζ β d ρ m, funDim schnet θ + (Fintype.card d ^ 2
      + (Fintype.card d - Fintype.card ε) * Fintype.card d
      + (Fintype.card d - Fintype.card ρ) * Fintype.card d
      + (2 * (m + 2) + 2) * Fintype.card d + Fintype.card ζ * Fintype.card d)
        ≤ Module.finrank ℝ (SchnetParams ε ζ β d ρ m) := by
  classical
  filter_upwards [ae_generic hε] with θ ⟨u, hθ⟩
  have h := funDim_add_le_of_injective (F := schnet) _ (injective_moves hθ) fun v => by
    simp only [LinearMap.coprod_apply]
    exact add_mem (firstDir_mem _) (add_mem (scaleDir_mem _) (add_mem (basisDir_mem _)
      (add_mem (biasDir_mem hθ.first _) (lastDir_mem _))))
  refine le_trans (Nat.add_le_add_left ?_ _) h
  have h1 := le_finrank_ker (mulLeftLinearMap d ℝ (rows θ))
  have h2 := le_finrank_ker (mulRightLinearMap d ℝ (of θ.2.2.1 : Matrix d ρ ℝ))
  simp only [Module.finrank_prod, Module.finrank_matrix, Module.finrank_pi_fintype,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fin,
    mul_one] at h1 h2 ⊢
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hε
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hρ
  have e1 : Fintype.card d - Fintype.card ε = k := by omega
  have e2 : Fintype.card d - Fintype.card ρ = l := by omega
  have e3 : Fintype.card d * Fintype.card d = Fintype.card ε * Fintype.card d
    + k * Fintype.card d := by rw [← add_mul, ← hk]
  have e4 : Fintype.card d * Fintype.card d = l * Fintype.card d
    + Fintype.card d * Fintype.card ρ := by nlinarith
  rw [e1, e2]
  nlinarith

/-- The trained SchNet models for QM9 have `455,809` parameters, and at least `54,272` of them are
redundant: `5` elements of `100`, `50` functions of the distance, `d = 128` and `6` interactions. -/
theorem schnet_qm9 :
    Module.finrank ℝ (SchnetParams (Fin 5) (Fin 95) (Fin 50) (Fin 128) (Fin 64) 4) = 455809 ∧
      ∀ᵐ θ : SchnetParams (Fin 5) (Fin 95) (Fin 50) (Fin 128) (Fin 64) 4,
        54272 ≤ redundant schnet θ := by
  have h : Module.finrank ℝ (SchnetParams (Fin 5) (Fin 95) (Fin 50) (Fin 128) (Fin 64) 4)
      = 455809 := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype]
  refine ⟨h, ?_⟩
  filter_upwards [ae_funDim_schnet (ε := Fin 5) (ζ := Fin 95) (β := Fin 50) (d := Fin 128)
    (ρ := Fin 64) (m := 4) (by simp) (by simp)] with θ hθ
  rw [h] at hθ
  rw [redundant, h]
  simp only [Fintype.card_fin] at hθ
  omega

end GraphNets
