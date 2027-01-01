import GraphNets.General.AlmostAllParts
import GraphNets.General.Fold
import GraphNets.General.LayerNorm
import GraphNets.General.NormMoves
import GraphNets.General.Volume

/-!
# Theorem 1 and Proposition 5 for GraphCast

Paper, Appendix B: "GraphCast consists of `42` blocks
`x ↦ LN(SiLU(x W + b) W' + b') ∘ γ + β`. […] All blocks write `d = 512` numbers. Six blocks are in
the encoder. They embed the grid nodes, the mesh nodes and the edges from the grid to the mesh, and
then update each of them. One block embeds the edges of the mesh. Each of the `16` steps has a block
for the edges and one for the nodes. The decoder has three blocks. Two of them embed and update the
edges from the mesh to the grid, three for every grid node, and one updates the grid nodes. Two
dense layers then give the `227` outputs."

"These are `471 · 512 = 241,152` numbers for the zero inputs of the mesh nodes, `526,336` for one
more block that updates them in the decoder, and `379,107` for two dense layers that read this
block."

There are `m + 2` steps on the mesh. Every grid node gets three edges from the mesh, as in
GraphCast.

* `Globe`, `graphcast`: the inputs and the network, with the parameters that have no effect.
* `graphcastCount`, `ae_funDim_graphcast`: a lower bound for the number of redundant parameters, for
  almost all weights.
* `graphcast_numbers`: `1,849,362` of `36,727,238`.
-/

-- the spaces of the parameters are products of many parts
set_option synthInstance.maxSize 4000

namespace GraphNets

open Matrix MeasureTheory

variable {φ ζ σ ι a d κ : Type} {m : ℕ} [Fintype φ] [Fintype ζ] [Fintype σ] [Fintype ι] [Fintype a]
  [Fintype d] [Fintype κ]

/-- **An input of GraphCast:** the grid nodes with their features, the mesh nodes with theirs, and
the edges from the grid to the mesh (`k₁`), on the mesh (`k₂`), and the three edges from the mesh to
every grid node, with their features. The output is asked for at the grid node `node`. -/
structure Globe (φ σ ι : Type) where
  n : ℕ
  n' : ℕ
  grid : Fin n → φ → ℝ
  mesh : Fin n' → σ → ℝ
  k₁ : ℕ
  src₁ : Fin k₁ → Fin n
  dst₁ : Fin k₁ → Fin n'
  edge₁ : Fin k₁ → ι → ℝ
  k₂ : ℕ
  src₂ : Fin k₂ → Fin n'
  dst₂ : Fin k₂ → Fin n'
  edge₂ : Fin k₂ → ι → ℝ
  src₃ : Fin n → Fin 3 → Fin n'
  edge₃ : Fin n → Fin 3 → ι → ℝ
  node : Fin n

/-- The parameters `(W, b, W', b', γ, β)` of a block. -/
abbrev BlockParams (a d : Type) : Type :=
  ((a → d → ℝ) × (d → ℝ)) × ((d → d → ℝ) × (d → ℝ)) × ((d → ℝ) × (d → ℝ))

/-- The activation SiLU of a row. -/
noncomputable def siluRow (s : d → ℝ) : d → ℝ := fun i => s i * Real.sigmoid (s i)

/-- **A block of GraphCast:** `x ↦ LN(SiLU(x W + b) W' + b') ∘ γ + β`. -/
noncomputable def block (δ : ℝ) (θ : BlockParams a d) (x : a → ℝ) : d → ℝ :=
  let ((W, b), (W', b'), (γ, β)) := θ
  fun i => layerNorm δ (siluRow (x ᵥ* of W + b) ᵥ* of W' + b') i * γ i + β i

/-- The parameters of the blocks that read two states, and of those that read three. -/
abbrev Block₂ (d : Type) : Type := BlockParams (d ⊕ d) d
abbrev Block₃ (d : Type) : Type := BlockParams (d ⊕ d ⊕ d) d

/-- The parameters of two dense layers that turn a state into the numbers `κ`. -/
abbrev DenseParams (d κ : Type) : Type :=
  ((d → d → ℝ) × (d → ℝ)) × ((d → κ → ℝ) × (κ → ℝ))

/-- The parameters of GraphCast.
* Encoder: the blocks that embed the grid nodes, the mesh nodes and the edges, and those that update
  the edges, the mesh nodes and the grid nodes. The mesh nodes have the inputs `ζ`, which are zero,
  and `σ`.
* Mesh: the block that embeds its edges, and the blocks for the edges and the nodes in every step.
* Decoder: the blocks that embed and update the edges and update the grid nodes, and the output.
* The parts without effect: the block that updates the mesh nodes in the decoder, and its output. -/
abbrev GraphcastParams (φ ζ σ ι d κ : Type) (m : ℕ) : Type :=
  ((BlockParams φ d × BlockParams (ζ ⊕ σ) d × BlockParams ι d) ×
    (Block₃ d × Block₂ d × BlockParams d d)) ×
  (BlockParams ι d × (Fin (m + 2) → Block₃ d × Block₂ d)) ×
  ((BlockParams ι d × Block₃ d × Block₂ d) × DenseParams d κ) ×
  (BlockParams d d × DenseParams d κ)

/-- The sum of the states `s` of the edges that end at each node. -/
def sumInto {n k : ℕ} (dst : Fin k → Fin n) (s : Fin k → d → ℝ) : Fin n → d → ℝ :=
  fun v => ∑ i ∈ Finset.univ.filter fun i => dst i = v, s i

/-- The row `[x, y, z]`. -/
def row₃ (x y z : d → ℝ) : d ⊕ d ⊕ d → ℝ := Sum.elim x (Sum.elim y z)

/-- A step on the mesh: the messages `m`, then the nodes `v + block [v, ∑ m]` and the edges `e + m`.
-/
noncomputable def meshStep (δ : ℝ) (G : Globe φ σ ι) (θ : Block₃ d × Block₂ d)
    (s : (Fin G.n' → d → ℝ) × (Fin G.k₂ → d → ℝ)) : (Fin G.n' → d → ℝ) × (Fin G.k₂ → d → ℝ) :=
  let (M, e) := s
  let msg : Fin G.k₂ → d → ℝ := fun i => block δ θ.1 (row₃ (e i) (M (G.src₂ i)) (M (G.dst₂ i)))
  (fun v => M v + block δ θ.2 (Sum.elim (M v) (sumInto G.dst₂ msg v)), fun i => e i + msg i)

/-- **GraphCast,** the numbers of the forecast at a grid node. -/
noncomputable def graphcast (δ : ℝ) (θ : GraphcastParams φ ζ σ ι d κ m) (G : Globe φ σ ι) : κ → ℝ :=
  let (((g₀, m₀, a₀), (a₁, m₁, g₁)), (b₀, L), ((c₀, c₁, g₂), ((W, w), (R, r))), _) := θ
  let X : Fin G.n → d → ℝ := fun v => block δ g₀ (G.grid v)
  let M : Fin G.n' → d → ℝ := fun v => block δ m₀ (Sum.elim (fun _ => 0) (G.mesh v))
  let A : Fin G.k₁ → d → ℝ := fun i =>
    block δ a₁ (row₃ (block δ a₀ (G.edge₁ i)) (X (G.src₁ i)) (M (G.dst₁ i)))
  let M' : Fin G.n' → d → ℝ := fun v => M v + block δ m₁ (Sum.elim (M v) (sumInto G.dst₁ A v))
  let X' : Fin G.n → d → ℝ := fun v => X v + block δ g₁ (X v)
  let N := (Fin.foldl (m + 2) (fun s l => meshStep δ G (L l) s)
    (M', fun i => block δ b₀ (G.edge₂ i))).1
  let v := G.node
  let C : d → ℝ := ∑ j, block δ c₁ (row₃ (block δ c₀ (G.edge₃ v j)) (N (G.src₃ v j)) (X' v))
  let Y : d → ℝ := X' v + block δ g₂ (Sum.elim (X' v) C)
  siluRow (Y ᵥ* of W + w) ᵥ* of R + r

/-- The number of redundant parameters of GraphCast by the proof in the paper, for `z` inputs that
are zero, states with `d` numbers, `C` outputs and `s` steps on the mesh: first the parameters
without effect, then the steps 1 to 5. -/
def graphcastCount (z d C s : ℕ) : ℕ :=
  (z * d + (2 * d ^ 2 + 4 * d) + (d ^ 2 + d + d * C + C))
    + (8 * d + 5 * ((d - 1) * (d - 2) / 2) + (2 * s + 10) * (d + 1) + (2 * s + 10) * d + 8 * d)

/-! ### The moves of one block

A block is a matrix and a bias that read the parts of its input, and a `WriteParams`, the end of the
block. The moves of both parts are those of `GraphNets/General/NormMoves.lean`. -/

section Blocks

variable [DecidableEq d]

/-- The weights `(W, b)` that read the input of a block. -/
private abbrev ReadParams (a d : Type) : Type := (a → d → ℝ) × (d → ℝ)

/-- A matrix for one part of the input, and a row that it adds to what it reads. -/
private abbrev Part (d : Type) : Type := (d → d → ℝ) × (d → ℝ)

/-- The state `x` in the new basis is `x'`, and the matrix that reads it can change by the row of
the move `r`. -/
private def Moved (q : (d → ℝ) × (d → ℝ)) (r : PartMove d) (t : ℝ) (x x' : d → ℝ) : Prop :=
  x' = x ᵥ* frame q.1 r.1 t + t • r.2.1 ∧ (r.2.2 = 0 ∨ x ⬝ᵥ q.1⁻¹ = q.2 ⬝ᵥ q.1⁻¹)

/-- **The output of a block in the new basis,** if its first layer reads the same numbers. -/
private theorem block_writeMove (δ : ℝ) {p : BlockParams a d} (hγ : ∀ i, p.2.2.1 i ≠ 0)
    (w : WriteMove d) (t : ℝ) {r : ReadParams a d} {x x' : a → ℝ}
    (h : x' ᵥ* of r.1 + r.2 = x ᵥ* of p.1.1 + p.1.2) :
    block δ (r, writeMove p.2 w t) x' = block δ p x ᵥ* frame p.2.2.1 w.1 t + t • w.2.2 :=
  (congrArg (fun y => normOut δ (writeMove p.2 w t).2 (siluRow y ᵥ* of (writeMove p.2 w t).1.1
    + (writeMove p.2 w t).1.2)) h).trans (normOut_writeMove δ hγ w t _)

omit [DecidableEq d] in
/-- All outputs `x` of a block have the same number `x γ⁻¹`. -/
private theorem block_dotProduct_inv (δ : ℝ) {p : BlockParams a d} (hγ : ∀ i, p.2.2.1 i ≠ 0)
    (x : a → ℝ) : block δ p x ⬝ᵥ p.2.2.1⁻¹ = p.2.2.2 ⬝ᵥ p.2.2.1⁻¹ :=
  normOut_dotProduct_inv δ hγ _

/-- The matrix for an input with one part. The bias makes up for the row that it adds. -/
private def join₁ : Part d →ₗ[ℝ] ReadParams d d where
  toFun P := (P.1, -P.2)
  map_add' P Q := by simp [add_comm]
  map_smul' c P := by simp

/-- The matrix for an input with two parts. -/
private def join₂ : Part d × Part d →ₗ[ℝ] ReadParams (d ⊕ d) d where
  toFun P := (Sum.elim P.1.1 P.2.1, -(P.1.2 + P.2.2))
  map_add' P Q := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · rcases i with i | i <;> rfl
    · simp
      ring
  map_smul' c P := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · rcases i with i | i <;> rfl
    · simp

/-- The matrix for an input with three parts. -/
private def join₃ : Part d × Part d × Part d →ₗ[ℝ] ReadParams (d ⊕ d ⊕ d) d where
  toFun P := (Sum.elim P.1.1 (Sum.elim P.2.1.1 P.2.2.1), -(P.1.2 + P.2.1.2 + P.2.2.2))
  map_add' P Q := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · rcases i with i | i | i <;> rfl
    · simp
      ring
  map_smul' c P := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · rcases i with i | i | i <;> rfl
    · simp

omit [DecidableEq d] in
/-- What the first layer reads from one part. -/
private theorem vecMul_join₁ {r : ReadParams d d} {P : Part d} {x x' : d → ℝ}
    (h : x' ᵥ* of P.1 = x ᵥ* of r.1 + P.2) :
    x' ᵥ* of ((0, r.2) + join₁ P).1 + ((0, r.2) + join₁ P).2 = x ᵥ* of r.1 + r.2 := by
  have h1 : ((0, r.2) + join₁ P : ReadParams d d) = (P.1, r.2 - P.2) := by
    simp [join₁, sub_eq_add_neg]
  rw [h1, h, add_add_sub_cancel]

omit [DecidableEq d] in
/-- What the first layer reads from two parts. -/
private theorem vecMul_join₂ {r : ReadParams (d ⊕ d) d} {P : Part d × Part d}
    {x y x' y' : d → ℝ} (h₁ : x' ᵥ* of P.1.1 = x ᵥ* of (fun i => r.1 (.inl i)) + P.1.2)
    (h₂ : y' ᵥ* of P.2.1 = y ᵥ* of (fun i => r.1 (.inr i)) + P.2.2) :
    Sum.elim x' y' ᵥ* of ((0, r.2) + join₂ P).1 + ((0, r.2) + join₂ P).2
      = Sum.elim x y ᵥ* of r.1 + r.2 := by
  funext j
  have h₁ := congrFun h₁ j
  have h₂ := congrFun h₂ j
  simp only [vecMul, dotProduct, of_apply, Pi.add_apply] at h₁ h₂
  simp only [vecMul, dotProduct, of_apply, Pi.add_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, join₂, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
    Pi.neg_apply, zero_add, h₁, h₂]
  ring

omit [DecidableEq d] in
/-- What the first layer reads from three parts. -/
private theorem vecMul_join₃ {r : ReadParams (d ⊕ d ⊕ d) d} {P : Part d × Part d × Part d}
    {x y z x' y' z' : d → ℝ} (h₁ : x' ᵥ* of P.1.1 = x ᵥ* of (fun i => r.1 (.inl i)) + P.1.2)
    (h₂ : y' ᵥ* of P.2.1.1 = y ᵥ* of (fun i => r.1 (.inr (.inl i))) + P.2.1.2)
    (h₃ : z' ᵥ* of P.2.2.1 = z ᵥ* of (fun i => r.1 (.inr (.inr i))) + P.2.2.2) :
    row₃ x' y' z' ᵥ* of ((0, r.2) + join₃ P).1 + ((0, r.2) + join₃ P).2
      = row₃ x y z ᵥ* of r.1 + r.2 := by
  funext j
  have h₁ := congrFun h₁ j
  have h₂ := congrFun h₂ j
  have h₃ := congrFun h₃ j
  simp only [vecMul, dotProduct, of_apply, Pi.add_apply] at h₁ h₂ h₃
  simp only [vecMul, dotProduct, of_apply, Pi.add_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, join₃, row₃, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
    Pi.neg_apply, zero_add, h₁, h₂, h₃]
  ring

/-- **The moves of a first layer** that reads one state behind a block with the gains and offsets
`q`. -/
private noncomputable def read₁ (q : (d → ℝ) × (d → ℝ)) (r : ReadParams d d) (u : PartMove d)
    (t : ℝ) : ReadParams d d := (0, r.2) + join₁ (partMove q r.1 u t)

/-- The moves of a first layer that reads two states. -/
private noncomputable def read₂ (q q' : (d → ℝ) × (d → ℝ)) (r : ReadParams (d ⊕ d) d)
    (u : PartMove d × PartMove d) (t : ℝ) : ReadParams (d ⊕ d) d :=
  (0, r.2) + join₂ (partMove q (fun i => r.1 (.inl i)) u.1 t,
    partMove q' (fun i => r.1 (.inr i)) u.2 t)

/-- The moves of a first layer that reads a state and a sum of states. -/
private noncomputable def readSum (q q' : (d → ℝ) × (d → ℝ)) (r : ReadParams (d ⊕ d) d)
    (u : PartMove d × (StateMove d × (d → ℝ))) (t : ℝ) : ReadParams (d ⊕ d) d :=
  (0, r.2) + join₂ (partMove q (fun i => r.1 (.inl i)) u.1 t,
    sumMove q' (fun i => r.1 (.inr i)) u.2 t)

/-- The moves of a first layer that reads three states. -/
private noncomputable def read₃ (q q' q'' : (d → ℝ) × (d → ℝ)) (r : ReadParams (d ⊕ d ⊕ d) d)
    (u : PartMove d × PartMove d × PartMove d) (t : ℝ) : ReadParams (d ⊕ d ⊕ d) d :=
  (0, r.2) + join₃ (partMove q (fun i => r.1 (.inl i)) u.1 t,
    partMove q' (fun i => r.1 (.inr (.inl i))) u.2.1 t,
    partMove q'' (fun i => r.1 (.inr (.inr i))) u.2.2 t)

/-- The first layer reads the same numbers in the new basis of one state. -/
private theorem vecMul_read₁ {q : (d → ℝ) × (d → ℝ)} (hq : ∀ i, q.1 i ≠ 0) {r : ReadParams d d}
    {u : PartMove d} {t : ℝ} {x x' : d → ℝ} (h : Moved q u t x x') :
    x' ᵥ* of (read₁ q r u t).1 + (read₁ q r u t).2 = x ᵥ* of r.1 + r.2 := by
  have h1 := vecMul_partMove hq r.1 u t h.2
  rw [← h.1] at h1
  exact vecMul_join₁ h1

/-- The first layer reads the same numbers in the new bases of two states. -/
private theorem vecMul_read₂ {q q' : (d → ℝ) × (d → ℝ)} (hq : ∀ i, q.1 i ≠ 0)
    (hq' : ∀ i, q'.1 i ≠ 0) {r : ReadParams (d ⊕ d) d} {u : PartMove d × PartMove d} {t : ℝ}
    {x y x' y' : d → ℝ} (h : Moved q u.1 t x x') (h' : Moved q' u.2 t y y') :
    Sum.elim x' y' ᵥ* of (read₂ q q' r u t).1 + (read₂ q q' r u t).2
      = Sum.elim x y ᵥ* of r.1 + r.2 := by
  have h1 := vecMul_partMove hq (fun i => r.1 (.inl i)) u.1 t h.2
  have h2 := vecMul_partMove hq' (fun i => r.1 (.inr i)) u.2 t h'.2
  rw [← h.1] at h1
  rw [← h'.1] at h2
  exact vecMul_join₂ h1 h2

/-- The first layer reads the same numbers in the new bases of a state and of the summands `y i` of
a sum. -/
private theorem vecMul_readSum {q q' : (d → ℝ) × (d → ℝ)} (hq : ∀ i, q.1 i ≠ 0)
    (hq' : ∀ i, q'.1 i ≠ 0) {r : ReadParams (d ⊕ d) d}
    {u : PartMove d × (StateMove d × (d → ℝ))} {t : ℝ}
    (ht : (sumMove q' (fun i => r.1 (.inr i)) u.2 t).2 = 0) {x x' : d → ℝ} (h : Moved q u.1 t x x')
    {k : ℕ} (N : Finset (Fin k)) {y y' : Fin k → d → ℝ}
    (h' : ∀ i, y' i = y i ᵥ* frame q'.1 u.2.1 t + t • u.2.2)
    (hy : ∀ i, y i ⬝ᵥ q'.1⁻¹ = q'.2 ⬝ᵥ q'.1⁻¹) :
    Sum.elim x' (∑ i ∈ N, y' i) ᵥ* of (readSum q q' r u t).1 + (readSum q q' r u t).2
      = Sum.elim x (∑ i ∈ N, y i) ᵥ* of r.1 + r.2 := by
  have h1 := vecMul_partMove hq (fun i => r.1 (.inl i)) u.1 t h.2
  have h2 := sum_vecMul_sumMove hq' (fun i => r.1 (.inr i)) u.2 ht N hy
  rw [← h.1] at h1
  refine vecMul_join₂ h1 ?_
  rw [ht, add_zero, ← h2]
  simp only [h']

/-- The first layer reads the same numbers in the new bases of three states. -/
private theorem vecMul_read₃ {q q' q'' : (d → ℝ) × (d → ℝ)} (hq : ∀ i, q.1 i ≠ 0)
    (hq' : ∀ i, q'.1 i ≠ 0) (hq'' : ∀ i, q''.1 i ≠ 0) {r : ReadParams (d ⊕ d ⊕ d) d}
    {u : PartMove d × PartMove d × PartMove d} {t : ℝ} {x y z x' y' z' : d → ℝ}
    (h : Moved q u.1 t x x') (h' : Moved q' u.2.1 t y y') (h'' : Moved q'' u.2.2 t z z') :
    row₃ x' y' z' ᵥ* of (read₃ q q' q'' r u t).1 + (read₃ q q' q'' r u t).2
      = row₃ x y z ᵥ* of r.1 + r.2 := by
  have h1 := vecMul_partMove hq (fun i => r.1 (.inl i)) u.1 t h.2
  have h2 := vecMul_partMove hq' (fun i => r.1 (.inr (.inl i))) u.2.1 t h'.2
  have h3 := vecMul_partMove hq'' (fun i => r.1 (.inr (.inr i))) u.2.2 t h''.2
  rw [← h.1] at h1
  rw [← h'.1] at h2
  rw [← h''.1] at h3
  exact vecMul_join₃ h1 h2 h3

/-! ### The velocities of these moves -/

/-- The velocity of `read₁ q r`. -/
private noncomputable def readVel₁ (q : (d → ℝ) × (d → ℝ)) (r : ReadParams d d) :
    PartMove d →ₗ[ℝ] ReadParams d d := join₁ ∘ₗ partVel q r.1

/-- The velocity of `read₂ q q' r`. -/
private noncomputable def readVel₂ (q q' : (d → ℝ) × (d → ℝ)) (r : ReadParams (d ⊕ d) d) :
    PartMove d × PartMove d →ₗ[ℝ] ReadParams (d ⊕ d) d :=
  join₂ ∘ₗ (partVel q fun i => r.1 (.inl i)).prodMap (partVel q' fun i => r.1 (.inr i))

/-- The velocity of `readSum q q' r`. -/
private noncomputable def readSumVel (q q' : (d → ℝ) × (d → ℝ)) (r : ReadParams (d ⊕ d) d) :
    PartMove d × (StateMove d × (d → ℝ)) →ₗ[ℝ] ReadParams (d ⊕ d) d :=
  join₂ ∘ₗ (partVel q fun i => r.1 (.inl i)).prodMap (sumVel q' fun i => r.1 (.inr i))

/-- The velocity of `read₃ q q' q'' r`. -/
private noncomputable def readVel₃ (q q' q'' : (d → ℝ) × (d → ℝ)) (r : ReadParams (d ⊕ d ⊕ d) d) :
    PartMove d × PartMove d × PartMove d →ₗ[ℝ] ReadParams (d ⊕ d ⊕ d) d :=
  join₃ ∘ₗ (partVel q fun i => r.1 (.inl i)).prodMap
    ((partVel q' fun i => r.1 (.inr (.inl i))).prodMap (partVel q'' fun i => r.1 (.inr (.inr i))))

/-- The velocity after a linear map. -/
private theorem hasDerivAt_join {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (J : E →ₗ[ℝ] F) (b : F)
    {P : ℝ → E} {P' : E} (h : HasDerivAt P P' 0) : HasDerivAt (fun t => b + J (P t)) (J P') 0 :=
  ((LinearMap.toContinuousLinearMap J).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).const_add b

/-- The velocity of `partMove` for a fixed row `ρ`. -/
private theorem hasDerivAt_part {q : (d → ℝ) × (d → ℝ)} (hq : ∀ i, q.1 i ≠ 0) (R : d → d → ℝ)
    (u : PartMove d) : HasDerivAt (partMove q R u) (partVel q R u) 0 :=
  hasDerivAt_partMove hq R u.1 u.2.1 (ρ := fun _ => u.2.2) continuousAt_const

/-- The velocity of `read₁`. -/
private theorem hasDerivAt_read₁ {q : (d → ℝ) × (d → ℝ)} (hq : ∀ i, q.1 i ≠ 0) (r : ReadParams d d)
    (u : PartMove d) : HasDerivAt (read₁ q r u) (readVel₁ q r u) 0 :=
  hasDerivAt_join join₁ _ (hasDerivAt_part hq _ _)

/-- The velocity of `read₂`. -/
private theorem hasDerivAt_read₂ {q q' : (d → ℝ) × (d → ℝ)} (hq : ∀ i, q.1 i ≠ 0)
    (hq' : ∀ i, q'.1 i ≠ 0) (r : ReadParams (d ⊕ d) d) (u : PartMove d × PartMove d) :
    HasDerivAt (read₂ q q' r u) (readVel₂ q q' r u) 0 :=
  hasDerivAt_join join₂ _ ((hasDerivAt_part hq _ _).prodMk (hasDerivAt_part hq' _ _))

/-- The velocity of `readSum`. -/
private theorem hasDerivAt_readSum {q q' : (d → ℝ) × (d → ℝ)} (hq : ∀ i, q.1 i ≠ 0)
    (hq' : ∀ i, q'.1 i ≠ 0) (hq'' : q'.2 ⬝ᵥ q'.1⁻¹ ≠ 0) (r : ReadParams (d ⊕ d) d)
    (u : PartMove d × (StateMove d × (d → ℝ))) :
    HasDerivAt (readSum q q' r u) (readSumVel q q' r u) 0 :=
  hasDerivAt_join join₂ _ ((hasDerivAt_part hq _ _).prodMk (hasDerivAt_sumMove hq' hq'' _ _))

/-- The velocity of `read₃`. -/
private theorem hasDerivAt_read₃ {q q' q'' : (d → ℝ) × (d → ℝ)} (hq : ∀ i, q.1 i ≠ 0)
    (hq' : ∀ i, q'.1 i ≠ 0) (hq'' : ∀ i, q''.1 i ≠ 0) (r : ReadParams (d ⊕ d ⊕ d) d)
    (u : PartMove d × PartMove d × PartMove d) :
    HasDerivAt (read₃ q q' q'' r u) (readVel₃ q q' q'' r u) 0 :=
  hasDerivAt_join join₃ _ ((hasDerivAt_part hq _ _).prodMk
    ((hasDerivAt_part hq' _ _).prodMk (hasDerivAt_part hq'' _ _)))

/-- The moves of a first layer start at its weights. -/
private theorem read₁_zero {q : (d → ℝ) × (d → ℝ)} (hq : ∀ i, q.1 i ≠ 0) (r : ReadParams d d)
    (u : PartMove d) : read₁ q r u 0 = r := by
  simp [read₁, join₁, partMove_zero hq]

/-- The same for two states. -/
private theorem read₂_zero {q q' : (d → ℝ) × (d → ℝ)} (hq : ∀ i, q.1 i ≠ 0)
    (hq' : ∀ i, q'.1 i ≠ 0) (r : ReadParams (d ⊕ d) d) (u : PartMove d × PartMove d) :
    read₂ q q' r u 0 = r := by
  refine Prod.ext (funext fun i => ?_) ?_
  · rcases i with i | i <;> simp [read₂, join₂, partMove_zero hq, partMove_zero hq']
  · simp [read₂, join₂, partMove_zero hq, partMove_zero hq']

/-- The same for a state and a sum of states. -/
private theorem readSum_zero {q q' : (d → ℝ) × (d → ℝ)} (hq : ∀ i, q.1 i ≠ 0)
    (hq' : ∀ i, q'.1 i ≠ 0) (r : ReadParams (d ⊕ d) d)
    (u : PartMove d × (StateMove d × (d → ℝ))) : readSum q q' r u 0 = r := by
  refine Prod.ext (funext fun i => ?_) ?_
  · rcases i with i | i <;> simp [readSum, sumMove, join₂, partMove_zero hq, partMove_zero hq']
  · simp [readSum, sumMove, join₂, partMove_zero hq, partMove_zero hq']

/-- The same for three states. -/
private theorem read₃_zero {q q' q'' : (d → ℝ) × (d → ℝ)} (hq : ∀ i, q.1 i ≠ 0)
    (hq' : ∀ i, q'.1 i ≠ 0) (hq'' : ∀ i, q''.1 i ≠ 0) (r : ReadParams (d ⊕ d ⊕ d) d)
    (u : PartMove d × PartMove d × PartMove d) : read₃ q q' q'' r u 0 = r := by
  refine Prod.ext (funext fun i => ?_) ?_
  · rcases i with i | i | i <;>
      simp [read₃, join₃, partMove_zero hq, partMove_zero hq', partMove_zero hq'']
  · simp [read₃, join₃, partMove_zero hq, partMove_zero hq', partMove_zero hq'']

/-- If the basis and the offset of the state stay the same, the velocity of the matrix shows the
row `ρ`. -/
private theorem eq_zero_of_partVel [Nonempty d] {q : (d → ℝ) × (d → ℝ)} (hq : ∀ i, q.1 i ≠ 0)
    {R : d → d → ℝ} {ρ : d → ℝ} (h : (partVel q R (0, 0, ρ)).1 = 0) : ρ = 0 := by
  funext j
  have h1 := congrFun (congrFun h (Classical.arbitrary d)) j
  simpa [partVel, hq] using h1

end Blocks

/-! ### The moves of the network

One curve `gcMove` makes all moves of the steps 1 to 5 at the same time. Every state has a change of
basis and an offset, and every block takes up those of the states that it reads and writes. -/

section Network

open Filter Topology

/-- The states that several blocks write. -/
private inductive Shared | grid | mesh | edges
  deriving DecidableEq

private instance : Fintype Shared :=
  ⟨{.grid, .mesh, .edges}, fun i => by cases i <;> decide⟩

/-- The states that one block writes: the messages of the last step, and the edges in the encoder
and in the decoder after each of their two blocks. -/
private inductive Single | last | a₀ | a₁ | c₀ | c₁
  deriving DecidableEq

private instance : Fintype Single :=
  ⟨{.last, .a₀, .a₁, .c₀, .c₁}, fun i => by cases i <;> decide⟩

/-- The blocks outside the steps on the mesh. -/
private inductive Once | g₀ | m₀ | a₀ | a₁ | m₁ | g₁ | b₀ | c₀ | c₁ | g₂
  deriving DecidableEq

private instance : Fintype Once :=
  ⟨{.g₀, .m₀, .a₀, .a₁, .m₁, .g₁, .b₀, .c₀, .c₁, .g₂}, fun i => by cases i <;> decide⟩

/-- The matrices that read a state behind a single block. Three of them are in the block `a₁`. -/
private inductive First | a₁edge | a₁grid | a₁mesh | m₁ | g₁ | e₀ | c₁ | g₂
  deriving DecidableEq

private instance : Fintype First :=
  ⟨{.a₁edge, .a₁grid, .a₁mesh, .m₁, .g₁, .e₀, .c₁, .g₂}, fun i => by cases i <;> decide⟩

/-- The moves of one block alone: a number for every row of `W'` and one for `b'`, and the offset of
the state after this block, which is the sum of the offsets of the blocks so far. -/
private abbrev OwnMove (d : Type) : Type := ((d → ℝ) × ℝ) × (d → ℝ)

/-- **The moves of GraphCast:** the parameters without effect, the changes of basis of the eight
states, the moves of every block, and a row for every first reader. -/
private abbrev GcMoves (ζ d κ : Type) (m : ℕ) [Fintype d] : Type :=
  ((ζ → d → ℝ) × (BlockParams d d × DenseParams d κ)) ×
  ((Shared → d → ℝ) × (Single → StateMove d)) ×
  ((Once → OwnMove d) × (Fin (m + 2) → OwnMove d × OwnMove d)) × (First → d → ℝ)

/-- The number of these moves. -/
private theorem finrank_gcMoves : Module.finrank ℝ (GcMoves ζ d κ m)
    = (Fintype.card ζ * Fintype.card d + (2 * Fintype.card d ^ 2 + 4 * Fintype.card d)
        + (Fintype.card d ^ 2 + Fintype.card d + Fintype.card d * Fintype.card κ + Fintype.card κ))
      + (8 * Fintype.card d + 5 * Module.finrank ℝ (centeredSkew d)
        + (2 * (m + 2) + 10) * (Fintype.card d + 1) + (2 * (m + 2) + 10) * Fintype.card d
        + 8 * Fintype.card d) := by
  have h1 : Fintype.card Shared = 3 := rfl
  have h2 : Fintype.card Single = 5 := rfl
  have h3 : Fintype.card Once = 10 := rfl
  have h4 : Fintype.card First = 8 := rfl
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_fin, h1, h2, h3, h4]
  ring

/-! Every block gets its moves from these. The following functions of the moves are linear. -/

/-- The scales of a state that several blocks write. -/
private def shared (i : Shared) : GcMoves ζ d κ m →ₗ[ℝ] StateMove d :=
  .prod (.proj i ∘ₗ .fst ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _) 0

/-- The change of basis of a state that one block writes. -/
private def single (i : Single) : GcMoves ζ d κ m →ₗ[ℝ] StateMove d :=
  .proj i ∘ₗ .snd ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _

/-- The moves of one block alone, outside the steps on the mesh. -/
private def own (i : Once) : GcMoves ζ d κ m →ₗ[ℝ] OwnMove d :=
  .proj i ∘ₗ .fst ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _

/-- The moves of the two blocks of a step alone. -/
private def ownStep (l : Fin (m + 2)) : GcMoves ζ d κ m →ₗ[ℝ] OwnMove d × OwnMove d :=
  .proj l ∘ₗ .snd ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _

/-- The row `ρ` of a first reader. -/
private def first (i : First) : GcMoves ζ d κ m →ₗ[ℝ] d → ℝ :=
  .proj i ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _

/-- The offset of a state after a block outside the steps. -/
private def after (i : Once) : GcMoves ζ d κ m →ₗ[ℝ] d → ℝ := .snd ℝ _ _ ∘ₗ own i

/-- The offset of the mesh nodes after `l` steps. -/
private def meshAfter (l : Fin (m + 3)) : GcMoves ζ d κ m →ₗ[ℝ] d → ℝ :=
  Fin.cases (after .m₁) (fun l => .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ ownStep l) l

/-- The offset of the edges on the mesh after `l` steps. -/
private def edgesAfter (l : Fin (m + 3)) : GcMoves ζ d κ m →ₗ[ℝ] d → ℝ :=
  Fin.cases (after .b₀) (fun l => .snd ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ ownStep l) l

/-- The change of basis of the messages of a step. -/
private def message (l : Fin (m + 2)) : GcMoves ζ d κ m →ₗ[ℝ] StateMove d :=
  if l = Fin.last (m + 1) then single .last else shared .edges

/-- The moves of a block that writes a state with the change of basis `g`. Its own moves are `o`,
and `c` is the offset of the state before. -/
private def writes (g : GcMoves ζ d κ m →ₗ[ℝ] StateMove d) (o : GcMoves ζ d κ m →ₗ[ℝ] OwnMove d)
    (c : GcMoves ζ d κ m →ₗ[ℝ] d → ℝ) : GcMoves ζ d κ m →ₗ[ℝ] WriteMove d :=
  .prod g (.prod (.fst ℝ _ _ ∘ₗ o) (.snd ℝ _ _ ∘ₗ o - c))

/-- The moves of a matrix that reads a state with the change of basis `g` and the offset `c`. -/
private def reads (g : GcMoves ζ d κ m →ₗ[ℝ] StateMove d) (c ρ : GcMoves ζ d κ m →ₗ[ℝ] d → ℝ) :
    GcMoves ζ d κ m →ₗ[ℝ] PartMove d := .prod g (.prod c ρ)

/-- The moves of the two blocks of a step: what they read and what they write. -/
private abbrev StepParts (d : Type) [Fintype d] : Type :=
  ((PartMove d × PartMove d × PartMove d) × WriteMove d) ×
    ((PartMove d × (StateMove d × (d → ℝ))) × WriteMove d)

/-- The moves of step `l`. -/
private def stepParts (l : Fin (m + 2)) : GcMoves ζ d κ m →ₗ[ℝ] StepParts d :=
  .prod (.prod (.prod (reads (shared .edges) (edgesAfter l.castSucc)
          (if l = 0 then first .e₀ else 0)) <|
        .prod (reads (shared .mesh) (meshAfter l.castSucc) 0)
          (reads (shared .mesh) (meshAfter l.castSucc) 0))
      (writes (message l) (.fst ℝ _ _ ∘ₗ ownStep l) (edgesAfter l.castSucc)))
    (.prod (.prod (reads (shared .mesh) (meshAfter l.castSucc) 0)
        (.prod (message l) (edgesAfter l.succ - edgesAfter l.castSucc)))
      (writes (shared .mesh) (.snd ℝ _ _ ∘ₗ ownStep l) (meshAfter l.castSucc)))

/-- The moves of all parts of the network, in the order of its parameters. -/
private abbrev PartMoves (ζ d κ : Type) (m : ℕ) [Fintype d] : Type :=
  ((WriteMove d × ((ζ → d → ℝ) × WriteMove d) × WriteMove d) ×
    (((PartMove d × PartMove d × PartMove d) × WriteMove d) ×
      ((PartMove d × (StateMove d × (d → ℝ))) × WriteMove d) × (PartMove d × WriteMove d))) ×
  (WriteMove d × (Fin (m + 2) → StepParts d)) ×
  ((WriteMove d × ((PartMove d × PartMove d × PartMove d) × WriteMove d) ×
    ((PartMove d × PartMove d) × WriteMove d)) × PartMove d) ×
  (BlockParams d d × DenseParams d κ)

/-- **The moves of every part of the network.** -/
private def parts : GcMoves ζ d κ m →ₗ[ℝ] PartMoves ζ d κ m :=
  .prod (.prod (.prod (writes (shared .grid) (own .g₀) 0) <|
      .prod (.prod (.fst ℝ _ _ ∘ₗ .fst ℝ _ _) (writes (shared .mesh) (own .m₀) 0))
        (writes (single .a₀) (own .a₀) 0)) <|
    .prod (.prod (.prod (reads (single .a₀) (after .a₀) (first .a₁edge)) <|
        .prod (reads (shared .grid) (after .g₀) (first .a₁grid))
          (reads (shared .mesh) (after .m₀) (first .a₁mesh)))
        (writes (single .a₁) (own .a₁) 0)) <|
      .prod (.prod (.prod (reads (shared .mesh) (after .m₀) (first .m₁))
          (.prod (single .a₁) (after .a₁)))
        (writes (shared .mesh) (own .m₁) (after .m₀)))
      (.prod (reads (shared .grid) (after .g₀) (first .g₁))
        (writes (shared .grid) (own .g₁) (after .g₀)))) <|
  .prod (.prod (writes (shared .edges) (own .b₀) 0) (.pi stepParts)) <|
  .prod (.prod (.prod (writes (single .c₀) (own .c₀) 0) <|
      .prod (.prod (.prod (reads (single .c₀) (after .c₀) (first .c₁)) <|
          .prod (reads (shared .mesh) (meshAfter (Fin.last _)) 0)
            (reads (shared .grid) (after .g₁) 0))
        (writes (single .c₁) (own .c₁) 0))
      (.prod (.prod (reads (shared .grid) (after .g₁) 0)
          (reads (single .c₁) ((3 : ℝ) • after .c₁) (first .g₂)))
        (writes (shared .grid) (own .g₂) (after .g₁))))
    (reads (shared .grid) (after .g₂) 0))
  (.snd ℝ _ _ ∘ₗ .fst ℝ _ _)

/-- The zero inputs of the mesh nodes: their rows of `W` can change freely. -/
private def zeroRows : (ζ → d → ℝ) →ₗ[ℝ] ReadParams (ζ ⊕ σ) d where
  toFun z := (Sum.elim z 0, 0)
  map_add' z z' := by
    refine Prod.ext (funext fun i => ?_) (by simp)
    rcases i with i | i <;> simp
  map_smul' c z := by
    refine Prod.ext (funext fun i => ?_) (by simp)
    rcases i with i | i <;> simp

variable [DecidableEq d]

/-- The new parameters of a step. `M` and `B` are the gains and offsets of the first blocks that
write the mesh nodes and the edges. -/
private noncomputable def stepMove (M B : (d → ℝ) × (d → ℝ)) (p : Block₃ d × Block₂ d)
    (D : StepParts d) (t : ℝ) : Block₃ d × Block₂ d :=
  ((read₃ B M M p.1.1 D.1.1 t, writeMove p.1.2 D.1.2 t),
    (readSum M p.1.2.2 p.2.1 D.2.1 t, writeMove p.2.2 D.2.2 t))

/-- The velocity of the new parameters of a step. -/
private noncomputable def stepVel (M B : (d → ℝ) × (d → ℝ)) (p : Block₃ d × Block₂ d) :
    StepParts d →ₗ[ℝ] Block₃ d × Block₂ d :=
  .prodMap (.prodMap (readVel₃ B M M p.1.1) (writeVel p.1.2))
    (.prodMap (readSumVel M p.1.2.2 p.2.1) (writeVel p.2.2))

/-- **The new parameters of GraphCast** at the time `t`. -/
private noncomputable def gcMove (θ : GraphcastParams φ ζ σ ι d κ m) (D : PartMoves ζ d κ m)
    (t : ℝ) : GraphcastParams φ ζ σ ι d κ m :=
  let (((g₀, m₀, a₀), (a₁, m₁, g₁)), (b₀, L), ((c₀, c₁, g₂), (W, R)), u) := θ
  let (((Dg₀, (z, Dm₀), Da₀), (Da₁, Dm₁, Dg₁)), (Db₀, DL), ((Dc₀, Dc₁, Dg₂), DW), Du) := D
  let (G, M, B) := (g₀.2.2, m₀.2.2, b₀.2.2)
  ((((g₀.1, writeMove g₀.2 Dg₀ t), (m₀.1 + t • zeroRows z, writeMove m₀.2 Dm₀ t),
      (a₀.1, writeMove a₀.2 Da₀ t)),
    ((read₃ a₀.2.2 G M a₁.1 Da₁.1 t, writeMove a₁.2 Da₁.2 t),
      (readSum M a₁.2.2 m₁.1 Dm₁.1 t, writeMove m₁.2 Dm₁.2 t),
      (read₁ G g₁.1 Dg₁.1 t, writeMove g₁.2 Dg₁.2 t))),
  ((b₀.1, writeMove b₀.2 Db₀ t), fun l => stepMove M B (L l) (DL l) t),
  (((c₀.1, writeMove c₀.2 Dc₀ t),
      (read₃ c₀.2.2 M G c₁.1 Dc₁.1 t, writeMove c₁.2 Dc₁.2 t),
      (read₂ G (c₁.2.2.1, (3 : ℝ) • c₁.2.2.2) g₂.1 Dg₂.1 t, writeMove g₂.2 Dg₂.2 t)),
    (read₁ G W DW t, R)),
  u + t • Du)

/-- The velocity of the new parameters. -/
private noncomputable def gcVel (θ : GraphcastParams φ ζ σ ι d κ m) :
    PartMoves ζ d κ m →ₗ[ℝ] GraphcastParams φ ζ σ ι d κ m :=
  let (((g₀, m₀, a₀), (a₁, m₁, g₁)), (b₀, L), ((c₀, c₁, g₂), (W, _)), _) := θ
  let (G, M, B) := (g₀.2.2, m₀.2.2, b₀.2.2)
  .prodMap (.prodMap (.prodMap (.prod 0 (writeVel g₀.2)) <|
      .prodMap (.prodMap zeroRows (writeVel m₀.2)) (.prod 0 (writeVel a₀.2))) <|
    .prodMap (.prodMap (readVel₃ a₀.2.2 G M a₁.1) (writeVel a₁.2)) <|
      .prodMap (.prodMap (readSumVel M a₁.2.2 m₁.1) (writeVel m₁.2))
        (.prodMap (readVel₁ G g₁.1) (writeVel g₁.2))) <|
  .prodMap (.prodMap (.prod 0 (writeVel b₀.2)) (.pi fun l => stepVel M B (L l) ∘ₗ .proj l)) <|
  .prodMap (.prodMap (.prodMap (.prod 0 (writeVel c₀.2)) <|
      .prodMap (.prodMap (readVel₃ c₀.2.2 M G c₁.1) (writeVel c₁.2))
        (.prodMap (readVel₂ G (c₁.2.2.1, (3 : ℝ) • c₁.2.2.2) g₂.1) (writeVel g₂.2)))
    (.prod (readVel₁ G W) 0))
  .id

/-- The end of a block whose moves have different velocities: no gain is `0`, nor is `β γ⁻¹`, and
`W'` is invertible. -/
private structure Good (p : WriteParams d) : Prop where
  gain : ∀ i, p.2.1 i ≠ 0
  offset : p.2.2 ⬝ᵥ p.2.1⁻¹ ≠ 0
  det : (of p.1.1).det ≠ 0

/-- All blocks are of this kind. -/
private def Regular (θ : GraphcastParams φ ζ σ ι d κ m) : Prop :=
  let (((g₀, m₀, a₀), (a₁, m₁, g₁)), (b₀, L), ((c₀, c₁, g₂), _), _) := θ
  ((Good g₀.2 ∧ Good m₀.2 ∧ Good a₀.2) ∧ (Good a₁.2 ∧ Good m₁.2 ∧ Good g₁.2)) ∧
    (Good b₀.2 ∧ ∀ l, Good (L l).1.2 ∧ Good (L l).2.2) ∧ (Good c₀.2 ∧ Good c₁.2 ∧ Good g₂.2)

omit [Fintype φ] [Fintype ζ] [Fintype σ] [Fintype ι] [Fintype κ] in
/-- The moves start at the parameters. -/
private theorem gcMove_zero {θ : GraphcastParams φ ζ σ ι d κ m} (hθ : Regular θ)
    (D : PartMoves ζ d κ m) : gcMove θ D 0 = θ := by
  obtain ⟨⟨⟨g₀, m₀, a₀⟩, a₁, m₁, g₁⟩, ⟨b₀, L⟩, ⟨⟨c₀, c₁, g₂⟩, W, R⟩, u⟩ := θ
  obtain ⟨⟨⟨hg₀, hm₀, ha₀⟩, ha₁, hm₁, hg₁⟩, ⟨hb₀, hL⟩, hc₀, hc₁, hg₂⟩ := hθ
  simp only [gcMove, stepMove,
    writeMove_zero hg₀.gain, writeMove_zero hm₀.gain, writeMove_zero ha₀.gain,
    writeMove_zero ha₁.gain, writeMove_zero hm₁.gain, writeMove_zero hg₁.gain,
    writeMove_zero hb₀.gain, writeMove_zero hc₀.gain, writeMove_zero hc₁.gain,
    writeMove_zero hg₂.gain, writeMove_zero (hL _).1.gain, writeMove_zero (hL _).2.gain,
    read₁_zero hg₀.gain, read₂_zero hg₀.gain (q' := (c₁.2.2.1, (3 : ℝ) • c₁.2.2.2)) hc₁.gain,
    readSum_zero hm₀.gain ha₁.gain, readSum_zero hm₀.gain (hL _).1.gain,
    read₃_zero ha₀.gain hg₀.gain hm₀.gain, read₃_zero hb₀.gain hm₀.gain hm₀.gain,
    read₃_zero hc₀.gain hm₀.gain hg₀.gain, zero_smul, add_zero]

/-- The velocity of the moves. -/
private theorem hasDerivAt_gcMove {θ : GraphcastParams φ ζ σ ι d κ m} (hθ : Regular θ)
    (D : PartMoves ζ d κ m) : HasDerivAt (gcMove θ D) (gcVel θ D) 0 := by
  obtain ⟨⟨⟨g₀, m₀, a₀⟩, a₁, m₁, g₁⟩, ⟨b₀, L⟩, ⟨⟨c₀, c₁, g₂⟩, W, R⟩, u⟩ := θ
  obtain ⟨⟨⟨hg₀, hm₀, ha₀⟩, ha₁, hm₁, hg₁⟩, ⟨hb₀, hL⟩, hc₀, hc₁, hg₂⟩ := hθ
  have hl : ∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E),
      HasDerivAt (fun t : ℝ => x + t • y) y 0 := fun x y => by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add x
  have hw : ∀ {p : WriteParams d} (_ : Good p) (w : WriteMove d),
      HasDerivAt (writeMove p w) (writeVel p w) 0 := fun hp w => hasDerivAt_writeMove hp.gain w
  exact .prodMk
    (.prodMk (.prodMk (.prodMk (hasDerivAt_const _ _) (hw hg₀ _))
        (.prodMk (.prodMk (hl _ _) (hw hm₀ _)) (.prodMk (hasDerivAt_const _ _) (hw ha₀ _))))
      (.prodMk (.prodMk (hasDerivAt_read₃ ha₀.gain hg₀.gain hm₀.gain _ _) (hw ha₁ _))
        (.prodMk (.prodMk (hasDerivAt_readSum hm₀.gain ha₁.gain ha₁.offset _ _) (hw hm₁ _))
          (.prodMk (hasDerivAt_read₁ hg₀.gain _ _) (hw hg₁ _))))) <|
    .prodMk (.prodMk (.prodMk (hasDerivAt_const _ _) (hw hb₀ _)) (hasDerivAt_pi.2 fun l =>
      .prodMk (.prodMk (hasDerivAt_read₃ hb₀.gain hm₀.gain hm₀.gain _ _) (hw (hL l).1 _))
        (.prodMk (hasDerivAt_readSum hm₀.gain (hL l).1.gain (hL l).1.offset _ _)
          (hw (hL l).2 _)))) <|
    .prodMk (.prodMk (.prodMk (.prodMk (hasDerivAt_const _ _) (hw hc₀ _))
        (.prodMk (.prodMk (hasDerivAt_read₃ hc₀.gain hm₀.gain hg₀.gain _ _) (hw hc₁ _))
          (.prodMk (hasDerivAt_read₂ (q' := (c₁.2.2.1, (3 : ℝ) • c₁.2.2.2))
            hg₀.gain hc₁.gain _ _) (hw hg₂ _))))
      (.prodMk (hasDerivAt_read₁ hg₀.gain _ _) (hasDerivAt_const _ _))) (hl _ _)

omit [Fintype ζ] [Fintype κ] in
/-- The first block that writes a state. -/
private theorem block_first (δ : ℝ) {p : BlockParams a d} (hp : Good p.2)
    (g : GcMoves ζ d κ m →ₗ[ℝ] StateMove d) (i : Once) (v : GcMoves ζ d κ m) (t : ℝ)
    {r : ReadParams a d} {x x' : a → ℝ} (h : x' ᵥ* of r.1 + r.2 = x ᵥ* of p.1.1 + p.1.2) :
    block δ (r, writeMove p.2 (writes g (own i) 0 v) t) x'
      = block δ p x ᵥ* frame p.2.2.1 (g v) t + t • after i v := by
  have h1 : (writes g (own i) 0 v).2.2 = after i v := sub_zero _
  have h2 := block_writeMove δ hp.gain (writes g (own i) 0 v) t h
  rwa [h1] at h2

omit [Fintype ζ] [Fintype κ] in
/-- The next block that writes a state, which was `y` before. -/
private theorem block_next (δ : ℝ) {p : BlockParams a d} (hp : Good p.2)
    {q : (d → ℝ) × (d → ℝ)} (hq : ∀ i, q.1 i ≠ 0) (s : Shared)
    (o : GcMoves ζ d κ m →ₗ[ℝ] OwnMove d) (c : GcMoves ζ d κ m →ₗ[ℝ] d → ℝ) (v : GcMoves ζ d κ m)
    (t : ℝ) {r : ReadParams a d} {x x' : a → ℝ} {y y' : d → ℝ}
    (h : x' ᵥ* of r.1 + r.2 = x ᵥ* of p.1.1 + p.1.2)
    (hy : y' = y ᵥ* frame q.1 (shared s v) t + t • c v) :
    y' + block δ (r, writeMove p.2 (writes (shared s) o c v) t) x'
      = (y + block δ p x) ᵥ* frame q.1 (shared s v) t + t • (o v).2 := by
  have h1 : (writes (shared s) o c v).2.2 = (o v).2 - c v := rfl
  have h2 : frame p.2.2.1 (shared s v) t = frame q.1 (shared s v) t :=
    frame_congr hp.gain hq _ t
  have h3 := block_writeMove δ hp.gain (writes (shared s) o c v) t h
  rw [h3, hy, h1, add_vecMul, smul_sub]
  change _ + (_ ᵥ* frame p.2.2.1 (shared s v) t + _) = _
  rw [h2]
  abel

/-- How the states of the mesh nodes and of the edges on the mesh change, after `l` steps. The
change of the edges after the last step does not matter. -/
private def StepRel (M B : (d → ℝ) × (d → ℝ)) (v : GcMoves ζ d κ m) (t : ℝ) {n k : ℕ}
    (l : Fin (m + 3)) (s s' : (Fin n → d → ℝ) × (Fin k → d → ℝ)) : Prop :=
  (∀ i, s'.1 i = s.1 i ᵥ* frame M.1 (shared .mesh v) t + t • meshAfter l v) ∧
    (l ≠ Fin.last (m + 2) → ∀ i,
      s'.2 i = s.2 i ᵥ* frame B.1 (shared .edges v) t + t • edgesAfter l v ∧
        (l = 0 → s.2 i ⬝ᵥ B.1⁻¹ = B.2 ⬝ᵥ B.1⁻¹))

omit [Fintype φ] [Fintype ζ] [Fintype σ] [Fintype ι] [Fintype κ] in
/-- **A step on the mesh in the new bases.** -/
private theorem meshStep_stepMove (δ : ℝ) {M B : (d → ℝ) × (d → ℝ)} (hM : ∀ i, M.1 i ≠ 0)
    (hB : ∀ i, B.1 i ≠ 0) {p : Block₃ d × Block₂ d} (h₁ : Good p.1.2) (h₂ : Good p.2.2)
    (v : GcMoves ζ d κ m) (t : ℝ) (l : Fin (m + 2))
    (ht : (sumMove p.1.2.2 (fun i => p.2.1.1 (.inr i))
      (message l v, edgesAfter l.succ v - edgesAfter l.castSucc v) t).2 = 0) (G : Globe φ σ ι)
    {s s' : (Fin G.n' → d → ℝ) × (Fin G.k₂ → d → ℝ)} (h : StepRel M B v t l.castSucc s s') :
    StepRel M B v t l.succ (meshStep δ G p s)
      (meshStep δ G (stepMove M B p (stepParts l v) t) s') := by
  obtain ⟨hs, he⟩ := h
  have he := he (Fin.castSucc_lt_last l).ne
  -- the messages
  have hm : ∀ i, block δ (stepMove M B p (stepParts l v) t).1
      (row₃ (s'.2 i) (s'.1 (G.src₂ i)) (s'.1 (G.dst₂ i)))
        = block δ p.1 (row₃ (s.2 i) (s.1 (G.src₂ i)) (s.1 (G.dst₂ i)))
          ᵥ* frame p.1.2.2.1 (message l v) t
            + t • (edgesAfter l.succ v - edgesAfter l.castSucc v) := fun i => by
      refine block_writeMove δ h₁.gain (stepParts l v).1.2 t (vecMul_read₃ hB hM hM
        ⟨(he i).1, ?_⟩ ⟨hs _, .inl rfl⟩ ⟨hs _, .inl rfl⟩)
      by_cases hl : l = 0
      · exact .inr ((he i).2 (by rw [hl]; rfl))
      · left
        simp [stepParts, reads, hl]
  refine ⟨fun n => ?_, fun hl i => ⟨?_, fun h => absurd h (Fin.succ_ne_zero l)⟩⟩
  · have hr := vecMul_readSum (r := p.2.1) (u := (stepParts l v).2.1) hM h₁.gain ht
      ⟨hs n, .inl rfl⟩ (Finset.univ.filter fun i => G.dst₂ i = n) hm
      fun i => block_dotProduct_inv δ h₁.gain _
    exact block_next δ h₂ hM .mesh (.snd ℝ _ _ ∘ₗ ownStep l) (meshAfter l.castSucc) v t hr (hs n)
  · have hl' : l ≠ Fin.last (m + 1) := fun h => hl (by rw [h]; rfl)
    have h3 : message l v = shared .edges v := by rw [message, ite_eq_right hl']
    have h4 : frame p.1.2.2.1 (shared .edges v) t = frame B.1 (shared .edges v) t :=
      frame_congr h₁.gain hB _ t
    change s'.2 i + block δ _ _ = (s.2 i + block δ _ _) ᵥ* _ + _
    rw [hm, (he i).1, h3, h4, add_vecMul, smul_sub]
    abel

omit [Fintype κ] in
/-- **The moves keep all outputs,** for small `t`. -/
private theorem graphcast_gcMove (δ : ℝ) {θ : GraphcastParams φ ζ σ ι d κ m} (hθ : Regular θ)
    (v : GcMoves ζ d κ m) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ G : Globe φ σ ι,
      graphcast δ (gcMove θ (parts v) t) G = graphcast δ θ G := by
  obtain ⟨⟨⟨g₀, m₀, a₀⟩, a₁, m₁, g₁⟩, ⟨b₀, L⟩, ⟨⟨c₀, c₁, g₂⟩, W, R⟩, u⟩ := θ
  obtain ⟨⟨⟨hg₀, hm₀, ha₀⟩, ha₁, hm₁, hg₁⟩, ⟨hb₀, hL⟩, hc₀, hc₁, hg₂⟩ := hθ
  filter_upwards [partMove_sumRow ha₁.gain ha₁.offset (fun i => m₁.1.1 (.inr i))
    (single .a₁ v, after .a₁ v), Filter.eventually_all.2 fun l => partMove_sumRow (hL l).1.gain
      (hL l).1.offset (fun i => (L l).2.1.1 (.inr i))
        (message l v, edgesAfter l.succ v - edgesAfter l.castSucc v)] with t ht₁ ht₂ G
  -- names for the new parameters
  obtain ⟨θ', hθ'⟩ : ∃ θ', θ' = gcMove (((g₀, m₀, a₀), (a₁, m₁, g₁)), (b₀, L),
    ((c₀, c₁, g₂), (W, R)), u) (parts v) t := ⟨_, rfl⟩
  rw [← hθ']
  obtain ⟨⟨⟨g₀', m₀', a₀'⟩, a₁', m₁', g₁'⟩, ⟨b₀', L'⟩, ⟨⟨c₀', c₁', g₂'⟩, W', R'⟩, u'⟩ := θ'
  simp only [gcMove, Prod.mk.injEq] at hθ'
  obtain ⟨⟨⟨eg₀, em₀, ea₀⟩, ea₁, em₁, eg₁⟩, ⟨eb₀, eL⟩, ⟨⟨ec₀, ec₁, eg₂⟩, eW, eR⟩, -⟩ := hθ'
  -- the encoder
  have hX : ∀ x, block δ g₀' x = block δ g₀ x ᵥ* frame g₀.2.2.1 (shared .grid v) t
      + t • after .g₀ v := fun x => by
    rw [eg₀]
    exact block_first δ hg₀ (shared .grid) .g₀ v t rfl
  have hM : ∀ x : σ → ℝ, block δ m₀' (Sum.elim (fun _ => 0) x)
      = block δ m₀ (Sum.elim (fun _ => 0) x) ᵥ* frame m₀.2.2.1 (shared .mesh v) t
        + t • after .m₀ v := fun x => by
    rw [em₀]
    refine block_first δ hm₀ (shared .mesh) .m₀ v t ?_
    funext j
    simp [zeroRows, vecMul, dotProduct, Fintype.sum_sum_type]
  have hA₀ : ∀ x, block δ a₀' x = block δ a₀ x ᵥ* frame a₀.2.2.1 (single .a₀ v) t
      + t • after .a₀ v := fun x => by
    rw [ea₀]
    exact block_first δ ha₀ (single .a₀) .a₀ v t rfl
  have hA : ∀ x y z, block δ a₁' (row₃ (block δ a₀' x) (block δ g₀' y)
        (block δ m₀' (Sum.elim (fun _ => 0) z)))
      = block δ a₁ (row₃ (block δ a₀ x) (block δ g₀ y) (block δ m₀ (Sum.elim (fun _ => 0) z)))
        ᵥ* frame a₁.2.2.1 (single .a₁ v) t + t • after .a₁ v := fun x y z => by
    rw [ea₁]
    exact block_first δ ha₁ (single .a₁) .a₁ v t (vecMul_read₃ ha₀.gain hg₀.gain hm₀.gain
      ⟨hA₀ x, .inr (block_dotProduct_inv δ ha₀.gain x)⟩
      ⟨hX y, .inr (block_dotProduct_inv δ hg₀.gain y)⟩
      ⟨hM z, .inr (block_dotProduct_inv δ hm₀.gain _)⟩)
  have hX₁ : ∀ x, block δ g₀' x + block δ g₁' (block δ g₀' x)
      = (block δ g₀ x + block δ g₁ (block δ g₀ x)) ᵥ* frame g₀.2.2.1 (shared .grid v) t
        + t • after .g₁ v := fun x => by
    rw [eg₁]
    exact block_next δ hg₁ hg₀.gain .grid (own .g₁) (after .g₀) v t (vecMul_read₁ hg₀.gain
      ⟨hX x, .inr (block_dotProduct_inv δ hg₀.gain x)⟩) (hX x)
  have hM₁ : ∀ n, block δ m₀' (Sum.elim (fun _ => 0) (G.mesh n)) + block δ m₁' (Sum.elim
        (block δ m₀' (Sum.elim (fun _ => 0) (G.mesh n))) (sumInto G.dst₁ (fun i => block δ a₁'
          (row₃ (block δ a₀' (G.edge₁ i)) (block δ g₀' (G.grid (G.src₁ i)))
            (block δ m₀' (Sum.elim (fun _ => 0) (G.mesh (G.dst₁ i)))))) n))
      = (block δ m₀ (Sum.elim (fun _ => 0) (G.mesh n)) + block δ m₁ (Sum.elim
        (block δ m₀ (Sum.elim (fun _ => 0) (G.mesh n))) (sumInto G.dst₁ (fun i => block δ a₁
          (row₃ (block δ a₀ (G.edge₁ i)) (block δ g₀ (G.grid (G.src₁ i)))
            (block δ m₀ (Sum.elim (fun _ => 0) (G.mesh (G.dst₁ i)))))) n)))
        ᵥ* frame m₀.2.2.1 (shared .mesh v) t + t • meshAfter 0 v := fun n => by
    have hr := vecMul_readSum (r := m₁.1) (u := (parts v).1.2.2.1.1) hm₀.gain ha₁.gain ht₁
      ⟨hM (G.mesh n), .inr (block_dotProduct_inv δ hm₀.gain _)⟩
      (Finset.univ.filter fun i => G.dst₁ i = n)
      (fun i => hA (G.edge₁ i) (G.grid (G.src₁ i)) (G.mesh (G.dst₁ i)))
      fun i => block_dotProduct_inv δ ha₁.gain _
    rw [em₁]
    exact block_next δ hm₁ hm₀.gain .mesh (own .m₁) (after .m₀) v t hr (hM _)
  have hE₀ : ∀ x, block δ b₀' x = block δ b₀ x ᵥ* frame b₀.2.2.1 (shared .edges v) t
      + t • edgesAfter 0 v := fun x => by
    rw [eb₀]
    exact block_first δ hb₀ (shared .edges) .b₀ v t rfl
  -- the steps on the mesh
  have hN := foldl_rel (f := fun s l => meshStep δ G (L l) s)
    (g := fun s l => meshStep δ G (L' l) s) (StepRel m₀.2.2 b₀.2.2 v t)
    (x := (_, fun i => block δ b₀ (G.edge₂ i))) (y := (_, fun i => block δ b₀' (G.edge₂ i)))
    ⟨hM₁, fun _ i => ⟨hE₀ _, fun _ => block_dotProduct_inv δ hb₀.gain _⟩⟩ fun l s s' h => by
      rw [eL]
      exact meshStep_stepMove δ hm₀.gain hb₀.gain (hL l).1 (hL l).2 v t l (ht₂ l) G h
  -- the decoder
  have hC₀ : ∀ x, block δ c₀' x = block δ c₀ x ᵥ* frame c₀.2.2.1 (single .c₀ v) t
      + t • after .c₀ v := fun x => by
    rw [ec₀]
    exact block_first δ hc₀ (single .c₀) .c₀ v t rfl
  have hC₁ : ∀ x {y y' : d → ℝ} {z z' : d → ℝ},
      y' = y ᵥ* frame m₀.2.2.1 (shared .mesh v) t + t • meshAfter (Fin.last _) v →
      z' = z ᵥ* frame g₀.2.2.1 (shared .grid v) t + t • after .g₁ v →
      block δ c₁' (row₃ (block δ c₀' x) y' z') = block δ c₁ (row₃ (block δ c₀ x) y z)
        ᵥ* frame c₁.2.2.1 (single .c₁ v) t + t • after .c₁ v := fun x {y y' z z'} hy hz => by
    rw [ec₁]
    exact block_first δ hc₁ (single .c₁) .c₁ v t (vecMul_read₃ hc₀.gain hm₀.gain hg₀.gain
      ⟨hC₀ x, .inr (block_dotProduct_inv δ hc₀.gain x)⟩ ⟨hy, .inl rfl⟩ ⟨hz, .inl rfl⟩)
  have hG₂ : ∀ {z z' : d → ℝ} {y y' : Fin 3 → d → ℝ},
      z' = z ᵥ* frame g₀.2.2.1 (shared .grid v) t + t • after .g₁ v →
      (∀ j, y' j = y j ᵥ* frame c₁.2.2.1 (single .c₁ v) t + t • after .c₁ v) →
      (∀ j, y j ⬝ᵥ c₁.2.2.1⁻¹ = c₁.2.2.2 ⬝ᵥ c₁.2.2.1⁻¹) →
      z' + block δ g₂' (Sum.elim z' (∑ j, y' j)) = (z + block δ g₂ (Sum.elim z (∑ j, y j)))
        ᵥ* frame g₀.2.2.1 (shared .grid v) t + t • after .g₂ v := fun {z z' y y'} hz hy hy' => by
    rw [eg₂]
    refine block_next δ hg₂ hg₀.gain .grid (own .g₂) (after .g₁) v t (vecMul_read₂ hg₀.gain
      (q' := (c₁.2.2.1, (3 : ℝ) • c₁.2.2.2)) hc₁.gain ⟨hz, .inl rfl⟩ ⟨?_, .inr ?_⟩) hz
    · change _ = (∑ j, y j) ᵥ* frame c₁.2.2.1 (single .c₁ v) t + t • (3 : ℝ) • after .c₁ v
      simp only [hy, Fin.sum_univ_three, add_vecMul]
      module
    · simp only [Fin.sum_univ_three, add_dotProduct, hy', smul_dotProduct, smul_eq_mul]
      ring
  have hY := hG₂ (hX₁ (G.grid G.node)) (fun j => hC₁ (G.edge₃ G.node j) (hN.1 (G.src₃ G.node j))
    (hX₁ (G.grid G.node))) fun j => block_dotProduct_inv δ hc₁.gain _
  have hW := vecMul_read₁ (r := W) (u := (parts v).2.2.1.2) hg₀.gain ⟨hY, .inl rfl⟩
  rw [← eW] at hW
  rw [eR]
  exact congrArg (fun y => siluRow y ᵥ* of R.1 + R.2) hW

/-! ### Different moves have different velocities -/

omit [Fintype ζ] [Fintype κ] in
/-- The velocity of what a block writes shows the change of basis and the moves of this block. -/
private theorem eq_zero_of_writes [Nonempty d] {p : WriteParams d} (hp : Good p)
    {g : GcMoves ζ d κ m →ₗ[ℝ] StateMove d} {o : GcMoves ζ d κ m →ₗ[ℝ] OwnMove d}
    {c : GcMoves ζ d κ m →ₗ[ℝ] d → ℝ} {v : GcMoves ζ d κ m} (h : writeVel p (writes g o c v) = 0)
    (hc : c v = 0) : g v = 0 ∧ o v = 0 := by
  have h1 : (g v, (o v).1, (o v).2 - c v) = 0 := eq_zero_of_writeVel hp.gain hp.det h
  simp only [Prod.mk_eq_zero, hc, sub_zero] at h1
  exact ⟨h1.1, Prod.ext h1.2.1 h1.2.2⟩

omit [Fintype ζ] [Fintype κ] in
/-- The velocity of a first reader shows its row `ρ`. -/
private theorem eq_zero_of_reads [Nonempty d] {q : (d → ℝ) × (d → ℝ)} (hq : ∀ i, q.1 i ≠ 0)
    {R : d → d → ℝ} {g : GcMoves ζ d κ m →ₗ[ℝ] StateMove d} {c ρ : GcMoves ζ d κ m →ₗ[ℝ] d → ℝ}
    {v : GcMoves ζ d κ m} (hg : g v = 0) (hc : c v = 0)
    (h : (partVel q R (reads g c ρ v)).1 = 0) : ρ v = 0 := by
  have h1 : reads g c ρ v = (0, 0, ρ v) := Prod.ext hg (Prod.ext hc rfl)
  rw [h1] at h
  exact eq_zero_of_partVel hq h

omit [Fintype φ] [Fintype ζ] [Fintype σ] [Fintype ι] [Fintype κ] in
/-- **Different moves have different velocities.** -/
private theorem gcVel_parts_injective [Nonempty d] {θ : GraphcastParams φ ζ σ ι d κ m}
    (hθ : Regular θ) : Function.Injective (gcVel θ ∘ₗ parts) := by
  refine (injective_iff_map_eq_zero _).2 fun v h => ?_
  obtain ⟨⟨⟨g₀, m₀, a₀⟩, a₁, m₁, g₁⟩, ⟨b₀, L⟩, ⟨⟨c₀, c₁, g₂⟩, W, R⟩, u⟩ := θ
  obtain ⟨⟨⟨hg₀, hm₀, ha₀⟩, ha₁, hm₁, hg₁⟩, ⟨hb₀, hL⟩, hc₀, hc₁, hg₂⟩ := hθ
  -- what the blocks outside the steps write
  obtain ⟨sG, oG₀⟩ := eq_zero_of_writes hg₀ (congrArg (fun x => x.1.1.1.2) h) rfl
  obtain ⟨sM, oM₀⟩ := eq_zero_of_writes hm₀ (congrArg (fun x => x.1.1.2.1.2) h) rfl
  obtain ⟨sA₀, oA₀⟩ := eq_zero_of_writes ha₀ (congrArg (fun x => x.1.1.2.2.2) h) rfl
  obtain ⟨sA₁, oA₁⟩ := eq_zero_of_writes ha₁ (congrArg (fun x => x.1.2.1.2) h) rfl
  obtain ⟨-, oM₁⟩ := eq_zero_of_writes hm₁ (congrArg (fun x => x.1.2.2.1.2) h)
    (congrArg Prod.snd oM₀)
  obtain ⟨-, oG₁⟩ := eq_zero_of_writes hg₁ (congrArg (fun x => x.1.2.2.2.2) h)
    (congrArg Prod.snd oG₀)
  obtain ⟨sB, oB₀⟩ := eq_zero_of_writes hb₀ (congrArg (fun x => x.2.1.1.2) h) rfl
  obtain ⟨sC₀, oC₀⟩ := eq_zero_of_writes hc₀ (congrArg (fun x => x.2.2.1.1.1.2) h) rfl
  obtain ⟨sC₁, oC₁⟩ := eq_zero_of_writes hc₁ (congrArg (fun x => x.2.2.1.1.2.1.2) h) rfl
  obtain ⟨-, oG₂⟩ := eq_zero_of_writes hg₂ (congrArg (fun x => x.2.2.1.1.2.2.2) h)
    (congrArg Prod.snd oG₁)
  -- what the steps write
  have hS : ∀ l, (meshAfter l v = 0 ∧ edgesAfter l v = 0) := fun l => by
    induction l using Fin.induction with
    | zero => exact ⟨congrArg Prod.snd oM₁, congrArg Prod.snd oB₀⟩
    | succ l ih =>
      have h1 := eq_zero_of_writes (hL l).1 (congrArg (fun x => (x.2.1.2 l).1.2) h) ih.2
      have h2 := eq_zero_of_writes (hL l).2 (congrArg (fun x => (x.2.1.2 l).2.2) h) ih.1
      exact ⟨congrArg Prod.snd h2.2, congrArg Prod.snd h1.2⟩
  have hO : ∀ l, message l v = 0 ∧ ownStep l v = 0 := fun l => by
    have h1 := eq_zero_of_writes (hL l).1 (congrArg (fun x => (x.2.1.2 l).1.2) h) (hS _).2
    have h2 := eq_zero_of_writes (hL l).2 (congrArg (fun x => (x.2.1.2 l).2.2) h) (hS _).1
    exact ⟨h1.1, Prod.ext h1.2 h2.2⟩
  have sL : single .last v = 0 := by
    have h1 := (hO (Fin.last _)).1
    rwa [message, ite_eq_left rfl] at h1
  -- what the first readers read
  have f₁ := eq_zero_of_reads ha₀.gain sA₀ (congrArg Prod.snd oA₀)
    (congrArg (fun x i => x.1.2.1.1.1 (.inl i)) h)
  have f₂ := eq_zero_of_reads hg₀.gain sG (congrArg Prod.snd oG₀)
    (congrArg (fun x i => x.1.2.1.1.1 (.inr (.inl i))) h)
  have f₃ := eq_zero_of_reads hm₀.gain sM (congrArg Prod.snd oM₀)
    (congrArg (fun x i => x.1.2.1.1.1 (.inr (.inr i))) h)
  have f₄ := eq_zero_of_reads hm₀.gain sM (congrArg Prod.snd oM₀)
    (congrArg (fun x i => x.1.2.2.1.1.1 (.inl i)) h)
  have f₅ := eq_zero_of_reads hg₀.gain sG (congrArg Prod.snd oG₀)
    (congrArg (fun x => x.1.2.2.2.1.1) h)
  have f₆ := eq_zero_of_reads hb₀.gain sB (hS 0).2
    (congrArg (fun x i => (x.2.1.2 0).1.1.1 (.inl i)) h)
  rw [ite_eq_left rfl] at f₆
  have f₇ := eq_zero_of_reads hc₀.gain sC₀ (congrArg Prod.snd oC₀)
    (congrArg (fun x i => x.2.2.1.1.2.1.1.1 (.inl i)) h)
  have f₈ := eq_zero_of_reads (q := (c₁.2.2.1, (3 : ℝ) • c₁.2.2.2)) hc₁.gain sC₁
    (show ((3 : ℝ) • after .c₁) v = 0 by
      rw [LinearMap.smul_apply, show after .c₁ v = 0 from congrArg Prod.snd oC₁, smul_zero])
    (congrArg (fun x i => x.2.2.1.1.2.2.1.1 (.inr i)) h)
  have hz : v.1.1 = 0 := congrArg (fun x i => x.1.1.2.1.1.1 (.inl i)) h
  have hu : v.1.2 = 0 := congrArg (fun x => x.2.2.2) h
  refine Prod.ext (Prod.ext hz hu) (Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    (Prod.ext (Prod.ext (funext fun i => ?_) (funext fun l => (hO l).2)) (funext fun i => ?_)))
  · cases i
    exacts [congrArg Prod.fst sG, congrArg Prod.fst sM, congrArg Prod.fst sB]
  · cases i
    exacts [sL, sA₀, sA₁, sC₀, sC₁]
  · cases i
    exacts [oG₀, oM₀, oA₀, oA₁, oM₁, oG₁, oB₀, oC₀, oC₁, oG₂]
  · cases i
    exacts [f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈]

/-! ### Almost all weights -/

omit [DecidableEq d] in
/-- For almost all gains `γ` and offsets `β` the number `β γ⁻¹` is not `0`. -/
private theorem ae_offset [Nonempty d] : ∀ᵐ q : (d → ℝ) × (d → ℝ),
    (∀ i, q.1 i ≠ 0) → q.2 ⬝ᵥ q.1⁻¹ ≠ 0 := by
  classical
  -- a polynomial, which is `β γ⁻¹` times the product of all gains
  let f : (d → ℝ) × (d → ℝ) → ℝ := fun q => ∑ i, q.2 i * ∏ j ∈ Finset.univ.erase i, q.1 j
  have hl : ∀ l : (d → ℝ) × (d → ℝ) →ₗ[ℝ] ℝ, AnalyticOnNhd ℝ l Set.univ := fun l =>
    (LinearMap.toContinuousLinearMap l).analyticOnNhd _
  have hf : AnalyticOnNhd ℝ f Set.univ := Finset.analyticOnNhd_fun_sum _ fun i _ =>
    (hl (.proj i ∘ₗ .snd ℝ _ _)).mul <| Finset.analyticOnNhd_fun_prod _ fun j _ =>
      hl (.proj j ∘ₗ .fst ℝ _ _)
  have hP : HaarVolume ((d → ℝ) × (d → ℝ)) := inferInstance
  have := hP.borel
  have := hP.haar
  filter_upwards [ae_ne_zero volume hf (p₀ := (1, Pi.single (Classical.arbitrary d) 1))
    (by simp [f])] with q hq hγ h
  refine hq ?_
  have h1 : f q = (∏ j, q.1 j) * (q.2 ⬝ᵥ q.1⁻¹) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Pi.inv_apply]
    have := hγ i
    field_simp
  rw [h1, h, mul_zero]

/-- The end of a block is good at almost all weights. -/
private theorem ae_good [Nonempty d] : ∀ᵐ p : BlockParams a d, Good p.2 := by
  refine ae_snd ?_
  have h1 : ∀ᵐ p : WriteParams d, ∀ i, p.2.1 i ≠ 0 := ae_all_iff.2 fun i =>
    ae_volume_apply_ne_zero (P := WriteParams d) (.proj i ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _) (p₀ := 1)
      one_ne_zero
  have h3 : ∀ᵐ p : WriteParams d, (of p.1.1).det ≠ 0 :=
    ae_volume_det_ne_zero (P := WriteParams d)
      ((ofLinearEquiv ℝ).toLinearMap ∘ₗ .fst ℝ _ _ ∘ₗ .fst ℝ _ _)
      (p₀ := (((1 : Matrix d d ℝ), 0), 0)) (det_one.trans_ne one_ne_zero)
  filter_upwards [h1, ae_snd ae_offset, h3] with p h1 h2 h3
  exact ⟨h1, h2 h1, h3⟩

/-- All blocks are good at almost all weights. -/
private theorem ae_regular [Nonempty d] : ∀ᵐ θ : GraphcastParams φ ζ σ ι d κ m, Regular θ :=
  ae_prod (ae_prod (ae_prod ae_good (ae_prod ae_good ae_good))
      (ae_prod ae_good (ae_prod ae_good ae_good))) <|
    ae_prod (ae_prod ae_good (ae_pi (ae_prod ae_good ae_good))) <|
      ae_fst (ae_fst (ae_prod ae_good (ae_prod ae_good ae_good)))

end Network

/-- **Theorem 1 and Proposition 5 for GraphCast:** a lower bound for the number of redundant
parameters, for almost all weights. -/
theorem ae_funDim_graphcast [Nonempty φ] [Nonempty σ] [Nonempty ι] [Nonempty κ]
    (hd : 3 ≤ Fintype.card d) (δ : ℝ) :
    ∀ᵐ θ : GraphcastParams φ ζ σ ι d κ m, funDim (graphcast δ) θ
      + graphcastCount (Fintype.card ζ) (Fintype.card d) (Fintype.card κ) (m + 2)
        ≤ Module.finrank ℝ (GraphcastParams φ ζ σ ι d κ m) := by
  classical
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_regular] with θ hθ
  have h := funDim_add_le_of_injective (F := graphcast δ) _ (gcVel_parts_injective hθ) fun v =>
    mem_invisible_of_curve (gcMove θ (parts v)) (gcMove_zero hθ _) (hasDerivAt_gcMove hθ _)
      (graphcast_gcMove δ hθ v)
  rw [finrank_gcMoves] at h
  refine le_trans (Nat.add_le_add_left ?_ _) h
  have hk := le_finrank_centeredSkew (d := d)
  unfold graphcastCount
  gcongr

/-- GraphCast has `36,727,238` parameters, of which at least `1,849,362` are redundant. -/
theorem graphcast_numbers (δ : ℝ) :
    Module.finrank ℝ
      (GraphcastParams (Fin 474) (Fin 471) (Fin 3) (Fin 4) (Fin 512) (Fin 227) 14) = 36727238 ∧
    ∀ᵐ θ : GraphcastParams (Fin 474) (Fin 471) (Fin 3) (Fin 4) (Fin 512) (Fin 227) 14,
      1849362 ≤ redundant (graphcast δ) θ := by
  have h0 : Module.finrank ℝ
      (GraphcastParams (Fin 474) (Fin 471) (Fin 3) (Fin 4) (Fin 512) (Fin 227) 14) = 36727238 := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype]
  refine ⟨h0, (ae_funDim_graphcast (by simp) δ).mono fun θ h => ?_⟩
  simp only [Fintype.card_fin, graphcastCount, h0] at h
  rw [redundant, h0]
  omega

end GraphNets
