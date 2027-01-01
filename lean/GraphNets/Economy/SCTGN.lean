import GraphNets.ManyGraphs.GIN
import GraphNets.General.Heads
import GraphNets.General.LayerNorm

/-!
# Theorem 2 for SC-TGN

Paper, Appendix C: "Every node has a memory of `d = 500` numbers with trained starting values. For a
transaction, the three memories of supplier, buyer and product, `m = 1` amount and `T = 100`
functions `cos(ω_i t + φ_i)` of the time `t` form a row with `D = 3 d + m + T` numbers. Three
networks `z ↦ ReLU(LN(z W_k + b_k) ∘ γ_k + β_k)` turn it into messages to the three nodes. A gated
unit updates the memory of a node with the mean of all messages to it. Each of its two gates and its
candidate have a bias for the message and one for the memory, as in PyTorch. Two attention layers
with scaled dot products follow, each with two heads of `h = 250` numbers, together `q = 500`. The
queries, keys, values and a skip are affine functions of the states, each with its own matrix. The
amount and the `T` functions of the time of an edge form a row `e`, and both its key and its value
add `e E` with a matrix `E`. Between the layers are a batch normalization and a ReLU. Two networks
with `q` ReLU units and one output each read the states of supplier, buyer and product."

Here the nodes are `ν`, the amounts `μ`, the functions of the time `τ`, the heads `H` with the
numbers `c` each, and the units in front of the outputs `ω`.

* `sctgn`: this network.
* `sctgnCount`, `ae_funDim_sctgn`: a lower bound for the number of redundant parameters, for almost
  all weights.
* `sctgn_numbers`: `285,407` of `14,551,214` for the synthetic data with `169` nodes.
-/

-- the spaces of the parameters are products of many parts
set_option synthInstance.maxSize 4000

namespace GraphNets

open Matrix MeasureTheory

variable {ν d μ τ a η H c ω : Type} [Fintype ν] [Fintype d] [Fintype μ] [Fintype τ] [Fintype a]
  [Fintype η] [Fintype H] [Fintype c] [Fintype ω]

/-- **A batch of transactions** among the nodes `ν`, each with its amounts and its time. -/
structure Transactions (ν μ : Type) where
  k : ℕ
  supplier : Fin k → ν
  buyer : Fin k → ν
  product : Fin k → ν
  amount : Fin k → μ → ℝ
  time : Fin k → ℝ

/-- **An input of SC-TGN:** the batches that update the memories one after the other, a graph on the
nodes whose edges have amounts and a time, and the supplier, buyer and product that are asked for.
-/
structure TransactionHistory (ν μ : Type) where
  batches : List (Transactions ν μ)
  k : ℕ
  src : Fin k → ν
  dst : Fin k → ν
  amount : Fin k → μ → ℝ
  time : Fin k → ℝ
  supplier : ν
  buyer : ν
  product : ν

/-- The numbers in the row of a transaction: three memories, the amounts and the functions of the
time. -/
abbrev RowIndex (d μ τ : Type) : Type := d ⊕ d ⊕ d ⊕ μ ⊕ τ

/-- The parameters `(W, b, γ, β)` of a network for messages. -/
abbrev MessageNet (d μ τ : Type) : Type :=
  (RowIndex d μ τ → RowIndex d μ τ → ℝ) × (RowIndex d μ τ → ℝ) × (RowIndex d μ τ → ℝ) ×
    (RowIndex d μ τ → ℝ)

/-- The parameters `(I, i, J, j)` of a gate or of the candidate, `x I + i` for the message `x` and
`h J + j` for the memory `h`. -/
abbrev GatePart (d μ τ : Type) : Type :=
  (RowIndex d μ τ → d → ℝ) × (d → ℝ) × (d → d → ℝ) × (d → ℝ)

/-- The parameters `((Q, q), (K, k), (V, v), E, (S, s))` of an attention layer. -/
abbrev AttentionParams (a η H c : Type) : Type :=
  ((a → H × c → ℝ) × (H × c → ℝ)) × ((a → H × c → ℝ) × (H × c → ℝ)) ×
    ((a → H × c → ℝ) × (H × c → ℝ)) × (η → H × c → ℝ) × ((a → H × c → ℝ) × (H × c → ℝ))

/-- The parameters `(W, b, R, r)` of an output network. -/
abbrev ScoreParams (H c ω : Type) : Type :=
  ((H × c) ⊕ (H × c) ⊕ (H × c) → ω → ℝ) × (ω → ℝ) × (ω → ℝ) × ℝ

/-- The functions of the time. -/
noncomputable def timeRow (θ : (τ → ℝ) × (τ → ℝ)) (t : ℝ) : τ → ℝ :=
  fun i => Real.cos (θ.1 i * t + θ.2 i)

/-- A message for the row `z` of a transaction. -/
noncomputable def messageNet (δ : ℝ) (θ : MessageNet d μ τ) (z : RowIndex d μ τ → ℝ) :
    RowIndex d μ τ → ℝ :=
  reluRow fun i => layerNorm δ (z ᵥ* of θ.1 + θ.2.1) i * θ.2.2.1 i + θ.2.2.2 i

/-- The gated unit in the form of PyTorch, for the reset gate `r`, the update gate `z` and the
candidate `n`. -/
noncomputable def memoryUpdate (r z n : GatePart d μ τ) (x : RowIndex d μ τ → ℝ) (h : d → ℝ) :
    d → ℝ :=
  let part : GatePart d μ τ → (d → ℝ) × (d → ℝ) := fun p =>
    (x ᵥ* of p.1 + p.2.1, h ᵥ* of p.2.2.1 + p.2.2.2)
  fun i =>
    let reset := Real.sigmoid ((part r).1 i + (part r).2 i)
    let keep := Real.sigmoid ((part z).1 i + (part z).2 i)
    (1 - keep) * Real.tanh ((part n).1 i + reset * (part n).2 i) + keep * h i

/-- The memories after a batch: every node with at least one message updates its memory with the
mean of its messages. -/
noncomputable def batchUpdate [DecidableEq ν] (δ : ℝ) (t : (τ → ℝ) × (τ → ℝ))
    (W : MessageNet d μ τ × MessageNet d μ τ × MessageNet d μ τ)
    (g : GatePart d μ τ × GatePart d μ τ × GatePart d μ τ) (M : ν → d → ℝ)
    (B : Transactions ν μ) : ν → d → ℝ :=
  let z : Fin B.k → RowIndex d μ τ → ℝ := fun i =>
    Sum.elim (M (B.supplier i)) (Sum.elim (M (B.buyer i)) (Sum.elim (M (B.product i))
      (Sum.elim (B.amount i) (timeRow t (B.time i)))))
  let at' : (Fin B.k → ν) → ν → Finset (Fin B.k) := fun f v => Finset.univ.filter fun i => f i = v
  fun v =>
    let count := (at' B.supplier v).card + (at' B.buyer v).card + (at' B.product v).card
    let x := (count : ℝ)⁻¹ • (∑ i ∈ at' B.supplier v, messageNet δ W.1 (z i)
      + ∑ i ∈ at' B.buyer v, messageNet δ W.2.1 (z i)
      + ∑ i ∈ at' B.product v, messageNet δ W.2.2 (z i))
    if count = 0 then M v else memoryUpdate g.1 g.2.1 g.2.2 x (M v)

/-- **An attention layer** on the edges from `src` to `dst` with the rows `e`. -/
noncomputable def attentionLayer [DecidableEq ν] {k : ℕ} (θ : AttentionParams a η H c)
    (src dst : Fin k → ν) (e : Fin k → η → ℝ) (x : ν → a → ℝ) : ν → H × c → ℝ :=
  let ((Q, q), (K, k₀), (V, v₀), E, (S, s)) := θ
  let key : Fin k → H × c → ℝ := fun i => x (src i) ᵥ* of K + k₀ + e i ᵥ* of E
  let value : Fin k → H × c → ℝ := fun i => x (src i) ᵥ* of V + v₀ + e i ᵥ* of E
  let score : H → Fin k → ℝ := fun j i => Real.exp
    ((∑ l, (x (dst i) ᵥ* of Q + q) (j, l) * key i (j, l)) / Real.sqrt (Fintype.card c))
  let into : ν → Finset (Fin k) := fun v => Finset.univ.filter fun i => dst i = v
  fun v j => ∑ i ∈ into v, score j.1 i / (∑ i' ∈ into v, score j.1 i') * value i j
    + (x v ᵥ* of S + s) j

/-- The parameters of SC-TGN: the memories, the functions of the time, the networks for messages,
the gated unit, the two attention layers with the batch normalization `(γ, β)` between them, and the
two output networks. -/
abbrev SctgnParams (ν d μ τ H c ω : Type) : Type :=
  ((ν → d → ℝ) × ((τ → ℝ) × (τ → ℝ))) ×
    (MessageNet d μ τ × MessageNet d μ τ × MessageNet d μ τ) ×
    (GatePart d μ τ × GatePart d μ τ × GatePart d μ τ) ×
    (AttentionParams d (μ ⊕ τ) H c × ((H × c → ℝ) × (H × c → ℝ)) ×
      AttentionParams (H × c) (μ ⊕ τ) H c) ×
    (ScoreParams H c ω × ScoreParams H c ω)

/-- **SC-TGN,** the two outputs for a supplier, a buyer and a product. `N` has the stored means and
standard deviations of the batch normalization. -/
noncomputable def sctgn [DecidableEq ν] (δ : ℝ) (N : BnStats (H × c))
    (θ : SctgnParams ν d μ τ H c ω) (G : TransactionHistory ν μ) : ℝ × ℝ :=
  let ((M₀, t), W, g, (A₁, (γ, β), A₂), (L₁, L₂)) := θ
  let M := G.batches.foldl (batchUpdate δ t W g) M₀
  let e : Fin G.k → μ ⊕ τ → ℝ := fun i => Sum.elim (G.amount i) (timeRow t (G.time i))
  let x := attentionLayer A₁ G.src G.dst e M
  let y := attentionLayer A₂ G.src G.dst e fun v =>
    reluRow fun i => (x v i - N.mean i) / N.std i * γ i + β i
  let z := Sum.elim (y G.supplier) (Sum.elim (y G.buyer) (y G.product))
  let out : ScoreParams H c ω → ℝ := fun p => reluRow (z ᵥ* of p.1 + p.2.1) ⬝ᵥ p.2.2.1 + p.2.2.2
  (out L₁, out L₂)

/-- The number of redundant parameters of SC-TGN by the proof in the paper, for memories with `d`
numbers, `m` amounts, `T` functions of the time, `H` heads with `c` numbers, and `w` units in front
of each output. The summands belong to its steps 1 to 5. -/
def sctgnCount (d m T H c w : ℕ) : ℕ :=
  (3 * (3 * d + m + T + 1) + (3 * d + m + T)) + (2 * d + 2 * (H * c)) + 3 * (H * c)
    + (H * c ^ 2 + H * c + 2 * w) + 2 * H * (c * (c - m - T))

/-! ### Moves of the memories -/

/-- The velocity of `exp (t x) y`. -/
private theorem hasDerivAt_factor (x y : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (t * x) * y) (x * y) 0 :=
  (hasDerivAt_exp_mul x).mul_const y

/-- The velocity of `x + t y`. -/
private theorem hasDerivAt_shift (x y : ℝ) : HasDerivAt (fun t : ℝ => x + t * y) y 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x

/-- The moves of the memories: for each of the three networks for messages a number for every row of
`W` and one for `b`, then a factor for every number of the messages, and numbers that go from one
bias of a gate to the other, for both gates. -/
private abbrev MemoryMoves (d μ τ : Type) : Type :=
  (((RowIndex d μ τ → ℝ) × ℝ) × ((RowIndex d μ τ → ℝ) × ℝ) × ((RowIndex d μ τ → ℝ) × ℝ)) ×
    (RowIndex d μ τ → ℝ) × (d → ℝ) × (d → ℝ)

/-- The move of a network for messages at the time `t`. -/
private noncomputable def messageMove (p : MessageNet d μ τ) (v : (RowIndex d μ τ → ℝ) × ℝ)
    (a : RowIndex d μ τ → ℝ) (t : ℝ) : MessageNet d μ τ :=
  (fun i j => p.1 i j + t * v.1 i, fun j => p.2.1 j + t * v.2,
    fun j => Real.exp (t * a j) * p.2.2.1 j, fun j => Real.exp (t * a j) * p.2.2.2 j)

/-- The move multiplies the messages by `exp (t a)`. -/
private theorem messageNet_messageMove (δ : ℝ) (p : MessageNet d μ τ)
    (v : (RowIndex d μ τ → ℝ) × ℝ) (a : RowIndex d μ τ → ℝ) (t : ℝ) (z : RowIndex d μ τ → ℝ) :
    messageNet δ (messageMove p v a t) z = fun j => Real.exp (t * a j) * messageNet δ p z j := by
  have h : (z ᵥ* of (messageMove p v a t).1 + (messageMove p v a t).2.1)
      = fun j => (z ᵥ* of p.1 + p.2.1) j + (∑ i, z i * (t * v.1 i) + t * v.2) := by
    funext j
    simp only [messageMove, Pi.add_apply, vecMul_add_row]
    ring
  rw [messageNet, h, layerNorm_add_const, messageNet, ← reluRow_mul fun j => Real.exp_pos _]
  congr 1
  funext j
  simp only [messageMove]
  ring

/-- The move of a gate at the time `t`. -/
private noncomputable def gateMove (p : GatePart d μ τ) (a : RowIndex d μ τ → ℝ) (u : d → ℝ)
    (t : ℝ) : GatePart d μ τ :=
  (fun i j => Real.exp (t * -a i) * p.1 i j, fun i => p.2.1 i + t * u i, p.2.2.1,
    fun i => p.2.2.2 i - t * u i)

/-- The moves of the gates take up the factors of the messages. -/
private theorem memoryUpdate_gateMove (r z n : GatePart d μ τ) (a : RowIndex d μ τ → ℝ)
    (u u' : d → ℝ) (t : ℝ) (x : RowIndex d μ τ → ℝ) (h : d → ℝ) :
    memoryUpdate (gateMove r a u t) (gateMove z a u' t) (gateMove n a 0 t)
      (fun i => Real.exp (t * a i) * x i) h = memoryUpdate r z n x h := by
  have h1 : ∀ p : GatePart d μ τ, (fun i => Real.exp (t * a i) * x i)
      ᵥ* (of fun i j => Real.exp (t * -a i) * p.1 i j) = x ᵥ* of p.1 := fun p => by
    simp only [mul_neg, Real.exp_neg]
    exact vecMul_inv_mul_row (fun i => Real.exp_pos _) x p.1
  have h2 : ∀ x y x' y' s : ℝ, x + (y + s) + (x' + (y' - s)) = x + y + (x' + y') :=
    fun x y x' y' s => by ring
  simp only [memoryUpdate, gateMove, h1, Pi.add_apply, Pi.zero_apply, mul_zero, add_zero, sub_zero,
    h2]

omit [Fintype ν] in
/-- The moves of the memories keep the memories. -/
private theorem batchUpdate_move [DecidableEq ν] (δ : ℝ) (T : (τ → ℝ) × (τ → ℝ))
    (W : MessageNet d μ τ × MessageNet d μ τ × MessageNet d μ τ)
    (g : GatePart d μ τ × GatePart d μ τ × GatePart d μ τ) (v : MemoryMoves d μ τ) (t : ℝ) :
    batchUpdate (ν := ν) δ T (messageMove W.1 v.1.1 v.2.1 t, messageMove W.2.1 v.1.2.1 v.2.1 t,
        messageMove W.2.2 v.1.2.2 v.2.1 t)
      (gateMove g.1 v.2.1 v.2.2.1 t, gateMove g.2.1 v.2.1 v.2.2.2 t, gateMove g.2.2 v.2.1 0 t)
      = batchUpdate δ T W g := by
  funext M B w
  simp only [batchUpdate, messageNet_messageMove]
  split_ifs with h
  · rfl
  rw [← memoryUpdate_gateMove g.1 g.2.1 g.2.2 v.2.1 v.2.2.1 v.2.2.2 t]
  congr 1
  funext i
  simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- The velocities of the moves of a network for messages. -/
private def messageVel (p : MessageNet d μ τ) :
    ((RowIndex d μ τ → ℝ) × ℝ) × (RowIndex d μ τ → ℝ) →ₗ[ℝ] MessageNet d μ τ where
  toFun v := (fun i _ => v.1.1 i, fun _ => v.1.2, fun j => v.2 j * p.2.2.1 j,
    fun j => v.2 j * p.2.2.2 j)
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul]
    rfl
  map_smul' r v := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rfl

/-- The velocities of the moves of a gate. -/
private def gateVel (p : GatePart d μ τ) :
    (RowIndex d μ τ → ℝ) × (d → ℝ) →ₗ[ℝ] GatePart d μ τ where
  toFun v := (fun i j => -v.1 i * p.1 i j, v.2, 0, -v.2)
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, neg_add, add_mul, Prod.mk_add_mk, add_zero]
    rfl
  map_smul' r v := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, ← mul_neg, mul_assoc,
      Prod.smul_mk, smul_zero, smul_neg]
    rfl

/-- The velocity of the move of a network for messages. -/
private theorem hasDerivAt_messageMove (p : MessageNet d μ τ) (v : (RowIndex d μ τ → ℝ) × ℝ)
    (a : RowIndex d μ τ → ℝ) : HasDerivAt (messageMove p v a) (messageVel p (v, a)) 0 :=
  .prodMk (hasDerivAt_pi.2 fun _ => hasDerivAt_pi.2 fun _ => hasDerivAt_shift _ _) <|
    .prodMk (hasDerivAt_pi.2 fun _ => hasDerivAt_shift _ _) <|
    .prodMk (hasDerivAt_pi.2 fun _ => hasDerivAt_factor _ _)
      (hasDerivAt_pi.2 fun _ => hasDerivAt_factor _ _)

/-- The velocity of the move of a gate. -/
private theorem hasDerivAt_gateMove (p : GatePart d μ τ) (a : RowIndex d μ τ → ℝ) (u : d → ℝ) :
    HasDerivAt (gateMove p a u) (gateVel p (a, u)) 0 := by
  refine .prodMk (hasDerivAt_pi.2 fun _ => hasDerivAt_pi.2 fun _ => hasDerivAt_factor _ _) <|
    .prodMk (hasDerivAt_pi.2 fun _ => hasDerivAt_shift _ _) <|
    .prodMk (hasDerivAt_const _ _) (hasDerivAt_pi.2 fun i => ?_)
  have h := hasDerivAt_shift (p.2.2.2 i) (-u i)
  simp only [mul_neg, ← sub_eq_add_neg] at h
  exact h

/-! ### Moves of an attention layer -/

/-- Attention for given queries, keys, values and skips. -/
private noncomputable def attend [DecidableEq ν] {k : ℕ} (dst : Fin k → ν) (query : ν → H × c → ℝ)
    (key value : Fin k → H × c → ℝ) (skip : ν → H × c → ℝ) (v : ν) (j : H × c) : ℝ :=
  let score : H → Fin k → ℝ := fun j i => Real.exp
    ((∑ l, query (dst i) (j, l) * key i (j, l)) / Real.sqrt (Fintype.card c))
  let into : ν → Finset (Fin k) := fun v => Finset.univ.filter fun i => dst i = v
  ∑ i ∈ into v, score j.1 i / (∑ i' ∈ into v, score j.1 i') * value i j + skip v j

omit [Fintype H] [Fintype ν] in
/-- An attention layer in this form. -/
private theorem attentionLayer_eq [DecidableEq ν] {k : ℕ} (θ : AttentionParams a η H c)
    (src dst : Fin k → ν) (e : Fin k → η → ℝ) (x : ν → a → ℝ) :
    attentionLayer θ src dst e x = attend dst (fun v => x v ᵥ* of θ.1.1 + θ.1.2)
      (fun i => x (src i) ᵥ* of θ.2.1.1 + θ.2.1.2 + e i ᵥ* of θ.2.2.2.1)
      (fun i => x (src i) ᵥ* of θ.2.2.1.1 + θ.2.2.1.2 + e i ᵥ* of θ.2.2.2.1)
      (fun v => x v ᵥ* of θ.2.2.2.2.1 + θ.2.2.2.2.2) := rfl

section

variable [DecidableEq ν] [DecidableEq H] [DecidableEq c] {k : ℕ} {dst : Fin k → ν}
  {query : ν → H × c → ℝ} {key value : Fin k → H × c → ℝ} {skip : ν → H × c → ℝ}

omit [Fintype ν] in
/-- Queries and keys in dual bases have the same scores. -/
private theorem attend_scores {G G' : H → Matrix c c ℝ} (h : ∀ j, G j * G' j = 1) :
    attend dst (fun v => query v ᵥ* (heads G')ᵀ) (fun i => key i ᵥ* heads G) value skip
      = attend dst query key value skip := by
  funext v j
  simp only [attend, heads_dotProduct h]

omit [DecidableEq c] [Fintype ν] in
/-- A basis for the values and the skips of every head. -/
private theorem attend_values (G : H → Matrix c c ℝ) (v : ν) :
    attend dst query key (fun i => value i ᵥ* heads G) (fun v => skip v ᵥ* heads G) v
      = attend dst query key value skip v ᵥ* heads G := by
  funext ⟨j, l⟩
  simp only [attend, vecMul_heads]
  simp only [vecMul, dotProduct, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  rw [Finset.sum_comm]

omit [Fintype H] [DecidableEq H] [DecidableEq c] [Fintype ν] in
/-- The same row can be added to all keys: every node divides by the sum of its scores. -/
private theorem attend_keys (b : H × c → ℝ) :
    attend dst query (fun i => key i + b) value skip = attend dst query key value skip := by
  funext v j
  simp only [attend, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div, Real.exp_add]
  congr 1
  -- the row adds the same number to all scores that go into the node `v`
  have h : ∀ i ∈ Finset.univ.filter (fun i => dst i = v),
      Real.exp ((∑ l, query (dst i) (j.1, l) * b (j.1, l)) / Real.sqrt (Fintype.card c))
        = Real.exp ((∑ l, query v (j.1, l) * b (j.1, l)) / Real.sqrt (Fintype.card c)) :=
    fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_congr (s₂ := Finset.univ.filter fun i => dst i = v) rfl
    fun i hi => by rw [h i hi], ← Finset.sum_mul, h i hi,
    mul_div_mul_right _ _ (Real.exp_pos _).ne']

end

/-- A basis of the output: the values, the skip and the keys get `G`, the queries the dual basis. -/
private def writeMove (θ : AttentionParams a η H c) (G G' : Matrix (H × c) (H × c) ℝ) :
    AttentionParams a η H c :=
  ((fun i j => (of θ.1.1 * G'ᵀ) i j, θ.1.2 ᵥ* G'ᵀ), (fun i j => (of θ.2.1.1 * G) i j, θ.2.1.2 ᵥ* G),
    (fun i j => (of θ.2.2.1.1 * G) i j, θ.2.2.1.2 ᵥ* G), fun i j => (of θ.2.2.2.1 * G) i j,
    (fun i j => (of θ.2.2.2.2.1 * G) i j, θ.2.2.2.2.2 ᵥ* G))

/-- A basis of the keys alone. -/
private def keyMove (θ : AttentionParams a η H c) (G G' : Matrix (H × c) (H × c) ℝ) :
    AttentionParams a η H c :=
  ((fun i j => (of θ.1.1 * G'ᵀ) i j, θ.1.2 ᵥ* G'ᵀ), (fun i j => (of θ.2.1.1 * G) i j, θ.2.1.2 ᵥ* G),
    θ.2.2)

/-- A basis of the states that the layer reads. -/
private def readMove (θ : AttentionParams a η H c) (G' : Matrix a a ℝ) : AttentionParams a η H c :=
  ((fun i j => (G' * of θ.1.1) i j, θ.1.2), (fun i j => (G' * of θ.2.1.1) i j, θ.2.1.2),
    (fun i j => (G' * of θ.2.2.1.1) i j, θ.2.2.1.2), θ.2.2.2.1,
    (fun i j => (G' * of θ.2.2.2.2.1) i j, θ.2.2.2.2.2))

/-- Rows that are added to the biases of the keys and of the skip. -/
private def biasMove : (H × c → ℝ) × (H × c → ℝ) →ₗ[ℝ] AttentionParams a η H c where
  toFun u := (0, (0, u.1), 0, 0, (0, u.2))
  map_add' u u' := by simp
  map_smul' r u := by simp

/-- The velocities of a basis of the output. -/
private def writeVel (θ : AttentionParams a η H c) :
    Matrix (H × c) (H × c) ℝ →ₗ[ℝ] AttentionParams a η H c where
  toFun X := ((fun i j => (of θ.1.1 * -Xᵀ) i j, θ.1.2 ᵥ* -Xᵀ),
    (fun i j => (of θ.2.1.1 * X) i j, θ.2.1.2 ᵥ* X), (fun i j => (of θ.2.2.1.1 * X) i j,
      θ.2.2.1.2 ᵥ* X), fun i j => (of θ.2.2.2.1 * X) i j, (fun i j => (of θ.2.2.2.2.1 * X) i j,
        θ.2.2.2.2.2 ᵥ* X))
  map_add' X Y := by
    simp only [transpose_add, neg_add, Matrix.mul_add, vecMul_add]
    rfl
  map_smul' r X := by
    simp only [transpose_smul, ← smul_neg, Matrix.mul_smul, vecMul_smul]
    rfl

/-- The velocities of a basis of the keys. -/
private def keyVel (θ : AttentionParams a η H c) :
    Matrix (H × c) (H × c) ℝ →ₗ[ℝ] AttentionParams a η H c where
  toFun X := ((fun i j => (of θ.1.1 * -Xᵀ) i j, θ.1.2 ᵥ* -Xᵀ),
    (fun i j => (of θ.2.1.1 * X) i j, θ.2.1.2 ᵥ* X), 0)
  map_add' X Y := by
    simp only [transpose_add, neg_add, Matrix.mul_add, vecMul_add, Prod.mk_add_mk, add_zero]
    rfl
  map_smul' r X := by
    simp only [transpose_smul, ← smul_neg, Matrix.mul_smul, vecMul_smul, Prod.smul_mk, smul_zero]
    rfl

/-- The velocities of a basis of the states that the layer reads. -/
private def readVel (θ : AttentionParams a η H c) : Matrix a a ℝ →ₗ[ℝ] AttentionParams a η H c where
  toFun X := ((fun i j => (-X * of θ.1.1) i j, 0), (fun i j => (-X * of θ.2.1.1) i j, 0),
    (fun i j => (-X * of θ.2.2.1.1) i j, 0), 0, (fun i j => (-X * of θ.2.2.2.2.1) i j, 0))
  map_add' X Y := by
    simp only [neg_add, Matrix.add_mul, Prod.mk_add_mk, add_zero]
    rfl
  map_smul' r X := by
    simp only [← smul_neg, Matrix.smul_mul, Prod.smul_mk, smul_zero]
    rfl

section

variable {G G' : ℝ → Matrix (H × c) (H × c) ℝ} {X : Matrix (H × c) (H × c) ℝ}

/-- The velocity of a basis of the output. -/
private theorem hasDerivAt_writeMove [DecidableEq H] [DecidableEq c]
    (θ : AttentionParams a η H c) (h : BasisCurve G G' X) :
    HasDerivAt (fun t => writeMove θ (G t) (G' t)) (writeVel θ X) 0 :=
  .prodMk (.prodMk (h.dual.hasDerivAt_write _) (h.dual.hasDerivAt_bias _)) <|
    .prodMk (.prodMk (h.hasDerivAt_write _) (h.hasDerivAt_bias _)) <|
    .prodMk (.prodMk (h.hasDerivAt_write _) (h.hasDerivAt_bias _)) <|
    .prodMk (h.hasDerivAt_write _) (.prodMk (h.hasDerivAt_write _) (h.hasDerivAt_bias _))

/-- The velocity of a basis of the keys. -/
private theorem hasDerivAt_keyMove [DecidableEq H] [DecidableEq c]
    (θ : AttentionParams a η H c) (h : BasisCurve G G' X) :
    HasDerivAt (fun t => keyMove θ (G t) (G' t)) (keyVel θ X) 0 :=
  .prodMk (.prodMk (h.dual.hasDerivAt_write _) (h.dual.hasDerivAt_bias _)) <|
    .prodMk (.prodMk (h.hasDerivAt_write _) (h.hasDerivAt_bias _)) (hasDerivAt_const _ _)

/-- The velocity of a basis of the states that the layer reads. -/
private theorem hasDerivAt_readMove [DecidableEq a] (θ : AttentionParams a η H c)
    {G G' : ℝ → Matrix a a ℝ} {X : Matrix a a ℝ} (h : BasisCurve G G' X) :
    HasDerivAt (fun t => readMove θ (G' t)) (readVel θ X) 0 :=
  .prodMk (.prodMk (h.hasDerivAt_read _) (hasDerivAt_const _ _)) <|
    .prodMk (.prodMk (h.hasDerivAt_read _) (hasDerivAt_const _ _)) <|
    .prodMk (.prodMk (h.hasDerivAt_read _) (hasDerivAt_const _ _)) <|
    .prodMk (hasDerivAt_const _ _) (.prodMk (h.hasDerivAt_read _) (hasDerivAt_const _ _))

end

section

/-- Rows are multiplied by `G` if the matrices that write them are. -/
private theorem vecMul_mul {ι κ κ' : Type} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ)
    (G : Matrix κ κ' ℝ) (s : ι → ℝ) :
    s ᵥ* (of fun i j => (of A * G) i j) = (s ᵥ* of A) ᵥ* G :=
  (vecMul_vecMul s (of A) G).symm

variable [DecidableEq ν] [DecidableEq H] [DecidableEq c] {k : ℕ} {dst : Fin k → ν}
  (θ : AttentionParams a η H c) (src : Fin k → ν) (e : Fin k → η → ℝ) (x : ν → a → ℝ)

omit [Fintype ν] in
/-- The move gives the output in the new basis. -/
private theorem attentionLayer_writeMove {G G' : H → Matrix c c ℝ} (h : ∀ j, G j * G' j = 1)
    (v : ν) : attentionLayer (writeMove θ (heads G) (heads G')) src dst e x v
      = attentionLayer θ src dst e x v ᵥ* heads G := by
  simp only [attentionLayer_eq, writeMove, vecMul_mul, ← add_vecMul]
  rw [attend_values, attend_scores h]

omit [Fintype ν] in
/-- The move keeps the output if it keeps the matrix of the edges. -/
private theorem attentionLayer_keyMove {G G' : H → Matrix c c ℝ} (h : ∀ j, G j * G' j = 1)
    (hE : of θ.2.2.2.1 * heads G = of θ.2.2.2.1) :
    attentionLayer (keyMove θ (heads G) (heads G')) src dst e x = attentionLayer θ src dst e x := by
  have h1 : ∀ i, e i ᵥ* of θ.2.2.2.1 = (e i ᵥ* of θ.2.2.2.1) ᵥ* heads G := fun i => by
    rw [vecMul_vecMul, hE]
  rw [attentionLayer_eq θ, ← attend_scores h]
  simp only [add_vecMul, ← h1]
  simp only [attentionLayer_eq, keyMove, vecMul_mul]

omit [Fintype H] [DecidableEq H] [DecidableEq c] [Fintype ν] in
/-- The move takes up another basis of the states. -/
private theorem attentionLayer_readMove [DecidableEq a] {G G' : Matrix a a ℝ} (h : G * G' = 1) :
    attentionLayer (readMove θ G') src dst e (fun v => x v ᵥ* G)
      = attentionLayer θ src dst e x := by
  have h1 : ∀ (s : a → ℝ) (A : a → H × c → ℝ), (s ᵥ* G) ᵥ* (of fun i j => (G' * of A) i j)
      = s ᵥ* of A := fun s A => by
    change (s ᵥ* G) ᵥ* (G' * of A) = _
    rw [vecMul_vecMul, ← Matrix.mul_assoc, h, Matrix.one_mul]
  simp only [attentionLayer_eq, readMove, h1]

omit [Fintype H] [DecidableEq H] [DecidableEq c] [Fintype ν] in
/-- The row for the keys has no effect, and the row for the skip is added to the output. -/
private theorem attentionLayer_biasMove (u : (H × c → ℝ) × (H × c → ℝ)) (v : ν) :
    attentionLayer (θ + biasMove u) src dst e x v = attentionLayer θ src dst e x v + u.2 := by
  rw [attentionLayer_eq θ, ← attend_keys u.1, attentionLayer_eq]
  simp only [biasMove, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add, add_zero]
  funext j
  simp only [attend, Pi.add_apply, add_right_comm, ← add_assoc]

end

/-! ### Moves of the output networks -/

/-- An output network for the states of supplier, buyer and product. -/
private noncomputable def score (p : ScoreParams H c ω) (x y z : H × c → ℝ) : ℝ :=
  reluRow (Sum.elim x (Sum.elim y z) ᵥ* of p.1 + p.2.1) ⬝ᵥ p.2.2.1 + p.2.2.2

/-- The same matrix for the states of all three nodes. -/
private def threeBlocks (G : Matrix (H × c) (H × c) ℝ) :
    Matrix ((H × c) ⊕ (H × c) ⊕ (H × c)) ((H × c) ⊕ (H × c) ⊕ (H × c)) ℝ :=
  fromBlocks G 0 0 (fromBlocks G 0 0 G)

/-- An output network reads the states in another basis. -/
private theorem score_basis [DecidableEq H] [DecidableEq c] {G G' : Matrix (H × c) (H × c) ℝ}
    (h : G * G' = 1) (p : ScoreParams H c ω) (x y z : H × c → ℝ) :
    score (fun i k => (threeBlocks G' * of p.1) i k, p.2) (x ᵥ* G) (y ᵥ* G) (z ᵥ* G)
      = score p x y z := by
  have h1 : Sum.elim (x ᵥ* G) (Sum.elim (y ᵥ* G) (z ᵥ* G))
      = Sum.elim x (Sum.elim y z) ᵥ* threeBlocks G := by
    simp [threeBlocks, vecMul_fromBlocks]
  have h2 : threeBlocks G * threeBlocks G' = 1 := by
    simp [threeBlocks, fromBlocks_multiply, h]
  have h3 : Sum.elim (x ᵥ* G) (Sum.elim (y ᵥ* G) (z ᵥ* G))
      ᵥ* (of fun i k => (threeBlocks G' * of p.1) i k) = Sum.elim x (Sum.elim y z) ᵥ* of p.1 := by
    change _ ᵥ* (threeBlocks G' * of p.1) = _
    rw [h1, vecMul_vecMul, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  simp only [score, h3]

/-- The biases of an output network take up a row that is added to the states. -/
private theorem score_bias (p : ScoreParams H c ω) (w x y z : H × c → ℝ) :
    score (p + (0, -(Sum.elim w (Sum.elim w w) ᵥ* of p.1), 0)) (x + w) (y + w) (z + w)
      = score p x y z := by
  have h1 : Sum.elim (x + w) (Sum.elim (y + w) (z + w))
      = Sum.elim x (Sum.elim y z) + Sum.elim w (Sum.elim w w) := by
    funext i
    rcases i with i | i | i <;> rfl
  simp only [score, h1, Prod.fst_add, Prod.snd_add, add_zero, add_vecMul]
  rw [add_add_add_comm, add_neg_cancel, add_zero]

/-- Factors `exp (t a)` of the units of an output network. -/
private noncomputable def scoreMove (p : ScoreParams H c ω) (a : ω → ℝ) (t : ℝ) :
    ScoreParams H c ω :=
  (fun i k => Real.exp (t * a k) * p.1 i k, fun k => Real.exp (t * a k) * p.2.1 k,
    fun k => Real.exp (t * -a k) * p.2.2.1 k, p.2.2.2)

/-- The factors keep the output. -/
private theorem score_scoreMove (p : ScoreParams H c ω) (a : ω → ℝ) (t : ℝ) (x y z : H × c → ℝ) :
    score (scoreMove p a t) x y z = score p x y z := by
  have h : Sum.elim x (Sum.elim y z) ᵥ* (of fun i k => Real.exp (t * a k) * p.1 i k)
      + (fun k => Real.exp (t * a k) * p.2.1 k)
        = fun k => Real.exp (t * a k) * (Sum.elim x (Sum.elim y z) ᵥ* of p.1 + p.2.1) k := by
    rw [vecMul_mul_col]
    funext k
    simp only [Pi.add_apply, mul_add]
  simp only [score, scoreMove]
  rw [h, reluRow_mul fun k => Real.exp_pos _]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_neg, Real.exp_neg]
  field_simp

/-- The velocities of the factors. -/
private def scoreVel (p : ScoreParams H c ω) : (ω → ℝ) →ₗ[ℝ] ScoreParams H c ω where
  toFun a := (fun i k => a k * p.1 i k, fun k => a k * p.2.1 k, fun k => -a k * p.2.2.1 k, 0)
  map_add' a b := by ext <;> simp <;> ring
  map_smul' r a := by ext <;> simp <;> ring

/-- The velocity of the factors of the units. -/
private theorem hasDerivAt_scoreMove (p : ScoreParams H c ω) (a : ω → ℝ) :
    HasDerivAt (scoreMove p a) (scoreVel p a) 0 := by
  exact .prodMk (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun k => hasDerivAt_factor _ _) <|
    .prodMk (hasDerivAt_pi.2 fun k => hasDerivAt_factor _ _) <|
    .prodMk (hasDerivAt_pi.2 fun k => hasDerivAt_factor _ _) (hasDerivAt_const _ _)

/-! ### The network in parts -/

/-- The parameters of the two attention layers and of the batch normalization between them. -/
private abbrev LayerParams (d μ τ H c : Type) : Type :=
  AttentionParams d (μ ⊕ τ) H c × ((H × c → ℝ) × (H × c → ℝ)) × AttentionParams (H × c) (μ ⊕ τ) H c

/-- The states after both attention layers. -/
private noncomputable def lastStates [DecidableEq ν] (N : BnStats (H × c))
    (B : LayerParams d μ τ H c) {k : ℕ} (src dst : Fin k → ν) (e : Fin k → μ ⊕ τ → ℝ)
    (M : ν → d → ℝ) : ν → H × c → ℝ :=
  attentionLayer B.2.2 src dst e fun v => reluRow fun i =>
    (attentionLayer B.1 src dst e M v i - N.mean i) / N.std i * B.2.1.1 i + B.2.1.2 i

omit [Fintype ν] in
/-- SC-TGN in parts: the memories, the last states, and the two output networks. -/
private theorem sctgn_eq [DecidableEq ν] (δ : ℝ) (N : BnStats (H × c))
    (θ : SctgnParams ν d μ τ H c ω) (G : TransactionHistory ν μ) :
    sctgn δ N θ G =
      let s := lastStates N θ.2.2.2.1 G.src G.dst
        (fun i => Sum.elim (G.amount i) (timeRow θ.1.2 (G.time i)))
        (G.batches.foldl (batchUpdate δ θ.1.2 θ.2.1 θ.2.2.1) θ.1.1)
      (score θ.2.2.2.2.1 (s G.supplier) (s G.buyer) (s G.product),
        score θ.2.2.2.2.2 (s G.supplier) (s G.buyer) (s G.product)) := rfl

omit [Fintype ν] in
/-- Moves behind the memories: if the last states are changed by a map `f` and the output networks
take it up, the outputs stay the same. -/
private theorem sctgn_congr [DecidableEq ν] (δ : ℝ) (N : BnStats (H × c))
    (m : (ν → d → ℝ) × ((τ → ℝ) × (τ → ℝ)))
    (W : MessageNet d μ τ × MessageNet d μ τ × MessageNet d μ τ)
    (g : GatePart d μ τ × GatePart d μ τ × GatePart d μ τ) {B B' : LayerParams d μ τ H c}
    {L₁ L₂ L₁' L₂' : ScoreParams H c ω} (f : (H × c → ℝ) → H × c → ℝ)
    (hB : ∀ {k : ℕ} (src dst : Fin k → ν) e M v,
      lastStates N B' src dst e M v = f (lastStates N B src dst e M v))
    (h₁ : ∀ x y z, score L₁' (f x) (f y) (f z) = score L₁ x y z)
    (h₂ : ∀ x y z, score L₂' (f x) (f y) (f z) = score L₂ x y z) (G : TransactionHistory ν μ) :
    sctgn δ N (m, W, g, B', L₁', L₂') G = sctgn δ N (m, W, g, B, L₁, L₂) G := by
  rw [sctgn_eq, sctgn_eq]
  simp only [hB, h₁, h₂]

/-! ### Moves of the whole network -/

/-- The velocities of the moves of the memories. -/
private def memoryVel (θ : SctgnParams ν d μ τ H c ω) :
    MemoryMoves d μ τ →ₗ[ℝ] SctgnParams ν d μ τ H c ω where
  toFun v := (0, (messageVel θ.2.1.1 (v.1.1, v.2.1), messageVel θ.2.1.2.1 (v.1.2.1, v.2.1),
      messageVel θ.2.1.2.2 (v.1.2.2, v.2.1)),
    (gateVel θ.2.2.1.1 (v.2.1, v.2.2.1), gateVel θ.2.2.1.2.1 (v.2.1, v.2.2.2),
      gateVel θ.2.2.1.2.2 (v.2.1, 0)), 0)
  map_add' v w := by
    simp only [Prod.mk_add_mk, add_zero, ← map_add, Prod.fst_add, Prod.snd_add]
  map_smul' r v := by
    simp only [Prod.smul_mk, smul_zero, ← map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]

/-- The moves of the memories are invisible. -/
private theorem memoryVel_mem [DecidableEq ν] (δ : ℝ) (N : BnStats (H × c))
    (θ : SctgnParams ν d μ τ H c ω) (v : MemoryMoves d μ τ) :
    memoryVel θ v ∈ invisible (sctgn δ N) θ := by
  refine mem_invisible_of_curve (fun t => (θ.1, (messageMove θ.2.1.1 v.1.1 v.2.1 t,
      messageMove θ.2.1.2.1 v.1.2.1 v.2.1 t, messageMove θ.2.1.2.2 v.1.2.2 v.2.1 t),
    (gateMove θ.2.2.1.1 v.2.1 v.2.2.1 t, gateMove θ.2.2.1.2.1 v.2.1 v.2.2.2 t,
      gateMove θ.2.2.1.2.2 v.2.1 0 t), θ.2.2.2)) ?_ ?_ (.of_forall fun t G => ?_)
  · simp [messageMove, gateMove]
  · exact (hasDerivAt_const _ _).prodMk <| .prodMk
      (.prodMk (hasDerivAt_messageMove _ _ _)
        (.prodMk (hasDerivAt_messageMove _ _ _) (hasDerivAt_messageMove _ _ _))) <|
      .prodMk (.prodMk (hasDerivAt_gateMove _ _ _)
        (.prodMk (hasDerivAt_gateMove _ _ _) (hasDerivAt_gateMove _ _ _))) (hasDerivAt_const _ _)
  · simp only [sctgn_eq, batchUpdate_move]

/-- The velocities of the moves of biases: rows `u` for the keys of both layers, offsets `o` of the
batch normalization, and a row `w` for the skip of layer 2. -/
private noncomputable def biasVel (N : BnStats (H × c)) (θ : SctgnParams ν d μ τ H c ω) :
    (H × c → ℝ) × (H × c → ℝ) × (H × c → ℝ) × (H × c → ℝ) →ₗ[ℝ] SctgnParams ν d μ τ H c ω where
  toFun v := (0, 0, 0, (biasMove (v.1, v.2.1 * N.std), (0, -(v.2.1 * θ.2.2.2.1.2.1.1)),
    biasMove (v.2.2.1, v.2.2.2)),
      (0, -(Sum.elim v.2.2.2 (Sum.elim v.2.2.2 v.2.2.2) ᵥ* of θ.2.2.2.2.1.1), 0),
      (0, -(Sum.elim v.2.2.2 (Sum.elim v.2.2.2 v.2.2.2) ᵥ* of θ.2.2.2.2.2.1), 0))
  map_add' v w := by
    have h : ∀ x y : H × c → ℝ, Sum.elim (x + y) (Sum.elim (x + y) (x + y))
        = Sum.elim x (Sum.elim x x) + Sum.elim y (Sum.elim y y) := fun x y => by
      funext i
      rcases i with i | i | i <;> rfl
    simp only [Prod.mk_add_mk, add_zero, ← map_add, Prod.fst_add, Prod.snd_add, add_mul, neg_add, h,
      add_vecMul]
  map_smul' r v := by
    have h : ∀ x : H × c → ℝ, Sum.elim (r • x) (Sum.elim (r • x) (r • x))
        = r • Sum.elim x (Sum.elim x x) := fun x => by
      funext i
      rcases i with i | i | i <;> rfl
    simp only [Prod.smul_mk, smul_zero, ← map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
      smul_mul_assoc, smul_neg, h, smul_vecMul]

/-- The moves of biases are invisible. -/
private theorem biasVel_mem [DecidableEq ν] (δ : ℝ) (N : BnStats (H × c))
    (θ : SctgnParams ν d μ τ H c ω) (v : (H × c → ℝ) × (H × c → ℝ) × (H × c → ℝ) × (H × c → ℝ)) :
    biasVel N θ v ∈ invisible (sctgn δ N) θ := by
  obtain ⟨m, W, g, ⟨A₁, ⟨γ, β⟩, A₂⟩, L₁, L₂⟩ := θ
  have h : ∀ v G, sctgn δ N ((m, W, g, (A₁, (γ, β), A₂), L₁, L₂)
      + biasVel N (m, W, g, (A₁, (γ, β), A₂), L₁, L₂) v) G
        = sctgn δ N (m, W, g, (A₁, (γ, β), A₂), L₁, L₂) G := fun ⟨u, o, u', w⟩ G => by
    simp only [biasVel, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, add_zero]
    refine sctgn_congr δ N m W g (· + w) (fun src dst e M v => ?_)
      (fun x y z => ?_) (fun x y z => ?_) G
    · simp only [lastStates, attentionLayer_biasMove]
      congr 3
      funext v
      congr 1
      funext i
      have hN := (N.std_pos i).ne'
      simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply]
      field_simp
      ring
    · exact score_bias L₁ w x y z
    · exact score_bias L₂ w x y z
  refine mem_invisible_of_line fun t G => ?_
  rw [← map_smul]
  exact h _ G

/-- The velocities of the gains `v.1` and the units `v.2` of the batch normalization. Layer 1 writes
the gains, and layer 2 takes up the units. -/
private noncomputable def normVel [DecidableEq H] [DecidableEq c] (N : BnStats (H × c))
    (θ : SctgnParams ν d μ τ H c ω) :
    (H × c → ℝ) × (H × c → ℝ) →ₗ[ℝ] SctgnParams ν d μ τ H c ω where
  toFun v := (0, 0, 0, (writeVel θ.2.2.2.1.1 (diagonal v.1) + biasMove (0, -(v.1 * N.mean)),
    ((v.2 - v.1) * θ.2.2.2.1.2.1.1, v.2 * θ.2.2.2.1.2.1.2),
      readVel θ.2.2.2.1.2.2 (diagonal v.2)), 0)
  map_add' v w := by
    have h : ∀ x y : H × c → ℝ, diagonal (x + y) = diagonal x + diagonal y := fun x y =>
      (diagonal_add x y).symm
    have h2 : ∀ x y : H × c → ℝ, (biasMove (0, x + y) : AttentionParams d (μ ⊕ τ) H c)
        = biasMove (0, x) + biasMove (0, y) := fun x y => by
      rw [← map_add, Prod.mk_add_mk, add_zero]
    simp only [Prod.mk_add_mk, add_zero, map_add, Prod.fst_add, Prod.snd_add, add_mul, neg_add, h,
      h2, add_sub_add_comm]
    rw [add_add_add_comm]
  map_smul' r v := by
    have h : ∀ x : H × c → ℝ, diagonal (r • x) = r • diagonal x := fun x => diagonal_smul r x
    have h2 : ∀ x : H × c → ℝ, (biasMove (0, r • x) : AttentionParams d (μ ⊕ τ) H c)
        = r • biasMove (0, x) := fun x => by
      rw [← map_smul, Prod.smul_mk, smul_zero]
    simp only [Prod.smul_mk, smul_zero, map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply,
      smul_mul_assoc, ← smul_neg, h, h2, ← smul_sub, smul_add]

/-- The moves of gains `r` and units `u` at the time `t`. The bias of the skip in layer 1 keeps the
means. -/
private noncomputable def normMove [DecidableEq H] [DecidableEq c] (N : BnStats (H × c))
    (B : LayerParams d μ τ H c) (r u : H × c → ℝ) (t : ℝ) : LayerParams d μ τ H c :=
  (writeMove B.1 (diagonal fun i => Real.exp (t * r i)) (diagonal fun i => Real.exp (t * -r i))
      + biasMove (0, fun i => N.mean i * (1 - Real.exp (t * r i))),
    (fun i => Real.exp (t * (u i - r i)) * B.2.1.1 i, fun i => Real.exp (t * u i) * B.2.1.2 i),
    readMove B.2.2 (diagonal fun i => Real.exp (t * -u i)))

omit [Fintype ν] in
/-- Gains and units keep the last states. -/
private theorem lastStates_normMove [DecidableEq ν] [DecidableEq H] [DecidableEq c]
    (N : BnStats (H × c)) (B : LayerParams d μ τ H c) (r u : H × c → ℝ) (t : ℝ) {k : ℕ}
    (src dst : Fin k → ν) (e : Fin k → μ ⊕ τ → ℝ) (M : ν → d → ℝ) :
    lastStates N (normMove N B r u t) src dst e M = lastStates N B src dst e M := by
  -- the output of layer 1 minus the means is multiplied by `exp (t r)`
  have h1 : ∀ v, attentionLayer (writeMove B.1 (diagonal fun i => Real.exp (t * r i))
      (diagonal fun i => Real.exp (t * -r i))
        + biasMove (0, fun i => N.mean i * (1 - Real.exp (t * r i)))) src dst e M v
      = fun i => attentionLayer B.1 src dst e M v i * Real.exp (t * r i)
        + N.mean i * (1 - Real.exp (t * r i)) := fun v => by
    rw [attentionLayer_biasMove, ← heads_diagonal fun i => Real.exp (t * r i),
      ← heads_diagonal fun i => Real.exp (t * -r i), attentionLayer_writeMove _ _ _ _ (fun j => by
        simp [← Real.exp_add]), heads_diagonal fun i => Real.exp (t * r i)]
    funext i
    simp only [Pi.add_apply, vecMul_diagonal]
  -- the units are multiplied by `exp (t u)`, and layer 2 takes this up
  have h2 : ∀ v, (reluRow fun i => ((attentionLayer B.1 src dst e M v i * Real.exp (t * r i)
        + N.mean i * (1 - Real.exp (t * r i))) - N.mean i) / N.std i
          * (Real.exp (t * (u i - r i)) * B.2.1.1 i) + Real.exp (t * u i) * B.2.1.2 i)
      = (reluRow fun i => (attentionLayer B.1 src dst e M v i - N.mean i) / N.std i * B.2.1.1 i
          + B.2.1.2 i) ᵥ* diagonal fun i => Real.exp (t * u i) := fun v => by
    have h3 := reluRow_mul (fun i => Real.exp_pos (t * u i)) fun i =>
      (attentionLayer B.1 src dst e M v i - N.mean i) / N.std i * B.2.1.1 i + B.2.1.2 i
    funext i
    rw [vecMul_diagonal, mul_comm, ← congrFun h3 i]
    congr 1
    funext i
    have hN := (N.std_pos i).ne'
    rw [mul_sub t, Real.exp_sub]
    field_simp
    ring
  simp only [lastStates, normMove, h1, h2]
  rw [attentionLayer_readMove B.2.2 src e _ (by simp [← Real.exp_add])]

/-- The velocity of the biases. -/
private theorem hasDerivAt_biasMove {f : ℝ → (H × c → ℝ) × (H × c → ℝ)}
    {f' : (H × c → ℝ) × (H × c → ℝ)} (h : HasDerivAt f f' 0) :
    HasDerivAt (fun t => (biasMove (f t) : AttentionParams a η H c)) (biasMove f') 0 := by
  let L : (H × c → ℝ) × (H × c → ℝ) →L[ℝ] AttentionParams a η H c :=
    LinearMap.toContinuousLinearMap biasMove
  exact (L.hasFDerivAt (x := f 0)).comp_hasDerivAt (0 : ℝ) h

/-- Gains and units are invisible. -/
private theorem normVel_mem [DecidableEq ν] [DecidableEq H] [DecidableEq c] (δ : ℝ)
    (N : BnStats (H × c)) (θ : SctgnParams ν d μ τ H c ω) (v : (H × c → ℝ) × (H × c → ℝ)) :
    normVel N θ v ∈ invisible (sctgn δ N) θ := by
  obtain ⟨m, W, g, ⟨A₁, ⟨γ, β⟩, A₂⟩, L₁, L₂⟩ := θ
  obtain ⟨r, u⟩ := v
  refine mem_invisible_of_curve
    (fun t => (m, W, g, normMove N (A₁, (γ, β), A₂) r u t, L₁, L₂)) ?_ ?_
    (.of_forall fun t x => sctgn_congr δ N m W g id
      (fun src dst e M v => congrFun (lastStates_normMove N _ r u t src dst e M) v)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) x)
  · have h1 : writeMove A₁ 1 1 = A₁ := by simp [writeMove]
    have h2 : readMove A₂ 1 = A₂ := by simp [readMove]
    have h3 : (biasMove (0, fun _ => 0) : AttentionParams d (μ ⊕ τ) H c) = 0 := map_zero _
    simp [normMove, h1, h2, h3]
  · have h1 : HasDerivAt (fun t : ℝ => ((0 : H × c → ℝ),
        fun i => N.mean i * (1 - Real.exp (t * r i)))) (0, -(r * N.mean)) 0 := by
      refine (hasDerivAt_const _ _).prodMk (hasDerivAt_pi.2 fun i => ?_)
      exact (((hasDerivAt_exp_mul (r i)).const_sub 1).const_mul (N.mean i)).congr_deriv
        (by simp [mul_comm])
    refine (hasDerivAt_const _ _).prodMk <| (hasDerivAt_const _ _).prodMk <|
      (hasDerivAt_const _ _).prodMk <| .prodMk (.prodMk
        ((hasDerivAt_writeMove A₁ (.diagonal r)).add (hasDerivAt_biasMove h1)) <| .prodMk (.prodMk
          (hasDerivAt_pi.2 fun i => hasDerivAt_factor _ _)
          (hasDerivAt_pi.2 fun i => hasDerivAt_factor _ _))
        (hasDerivAt_readMove A₂ (.diagonal u))) (hasDerivAt_const _ _)

/-- The velocities of a basis for every head of the last states. The output networks take it up. -/
private def basisVel [DecidableEq H] (θ : SctgnParams ν d μ τ H c ω) :
    (H → Matrix c c ℝ) →ₗ[ℝ] SctgnParams ν d μ τ H c ω where
  toFun X := (0, 0, 0, (0, 0, writeVel θ.2.2.2.1.2.2 (heads X)),
    (fun i k => (-threeBlocks (heads X) * of θ.2.2.2.2.1.1) i k, 0),
    (fun i k => (-threeBlocks (heads X) * of θ.2.2.2.2.2.1) i k, 0))
  map_add' X Y := by
    have h : ∀ A B : Matrix (H × c) (H × c) ℝ,
        threeBlocks (A + B) = threeBlocks A + threeBlocks B := fun A B => by
      simp [threeBlocks, fromBlocks_add]
    simp only [Prod.mk_add_mk, add_zero, heads_add, map_add, h, neg_add, Matrix.add_mul]
    rfl
  map_smul' r X := by
    have h : ∀ A : Matrix (H × c) (H × c) ℝ, threeBlocks (r • A) = r • threeBlocks A :=
      fun A => by simp [threeBlocks, fromBlocks_smul]
    simp only [Prod.smul_mk, smul_zero, heads_smul, map_smul, h, ← smul_neg, Matrix.smul_mul]
    rfl

/-- A basis for every head of the last states is invisible. -/
private theorem basisVel_mem [DecidableEq ν] [DecidableEq H] [DecidableEq c] (δ : ℝ)
    (N : BnStats (H × c)) (θ : SctgnParams ν d μ τ H c ω) (X : H → Matrix c c ℝ) :
    basisVel θ X ∈ invisible (sctgn δ N) θ := by
  obtain ⟨m, W, g, ⟨A₁, bn, A₂⟩, L₁, L₂⟩ := θ
  obtain ⟨G, G', hG, h, -⟩ := exists_heads_curve (0 : Matrix (H × c) _ ℝ)
    (Matrix.zero_mul (heads X))
  have h3 := hG.blocks (hG.blocks hG)
  refine mem_invisible_of_curve (fun t => (m, W, g,
    (A₁, bn, writeMove A₂ (heads (G t)) (heads (G' t))),
      (fun i k => (threeBlocks (heads (G' t)) * of L₁.1) i k, L₁.2),
      (fun i k => (threeBlocks (heads (G' t)) * of L₂.1) i k, L₂.2))) ?_ ?_
      (.of_forall fun t x => ?_)
  · have h1 : writeMove A₂ 1 1 = A₂ := by simp [writeMove]
    have h2 : threeBlocks (1 : Matrix (H × c) (H × c) ℝ) = 1 := by simp [threeBlocks]
    simp [hG.zero, hG.zero', h1, h2]
  · exact (hasDerivAt_const _ _).prodMk <| (hasDerivAt_const _ _).prodMk <|
      (hasDerivAt_const _ _).prodMk <| .prodMk ((hasDerivAt_const _ _).prodMk <|
        (hasDerivAt_const _ _).prodMk (hasDerivAt_writeMove A₂ hG)) <|
      .prodMk ((h3.hasDerivAt_read _).prodMk (hasDerivAt_const _ _))
        ((h3.hasDerivAt_read _).prodMk (hasDerivAt_const _ _))
  · have h1 : heads (G t) * heads (G' t) = 1 := hG.mul_eq_one t
    refine sctgn_congr δ N m W g (· ᵥ* heads (G t)) (fun src dst e M v => ?_)
      (fun x y z => ?_) (fun x y z => ?_) x
    · exact attentionLayer_writeMove A₂ src e _ (h t) v
    · exact score_basis h1 L₁ x y z
    · exact score_basis h1 L₂ x y z

/-- The velocities of the factors of the units in both output networks. -/
private def unitsVel (θ : SctgnParams ν d μ τ H c ω) :
    (ω → ℝ) × (ω → ℝ) →ₗ[ℝ] SctgnParams ν d μ τ H c ω where
  toFun v := (0, 0, 0, 0, scoreVel θ.2.2.2.2.1 v.1, scoreVel θ.2.2.2.2.2 v.2)
  map_add' v w := by
    simp only [Prod.mk_add_mk, add_zero, map_add, Prod.fst_add, Prod.snd_add]
  map_smul' r v := by
    simp only [Prod.smul_mk, smul_zero, map_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]

/-- The factors of the units in both output networks are invisible. -/
private theorem unitsVel_mem [DecidableEq ν] (δ : ℝ) (N : BnStats (H × c))
    (θ : SctgnParams ν d μ τ H c ω) (v : (ω → ℝ) × (ω → ℝ)) :
    unitsVel θ v ∈ invisible (sctgn δ N) θ := by
  obtain ⟨m, W, g, B, L₁, L₂⟩ := θ
  refine mem_invisible_of_curve (fun t => (m, W, g, B, scoreMove L₁ v.1 t, scoreMove L₂ v.2 t))
    (by simp [scoreMove]) ?_ (.of_forall fun t x => ?_)
  · exact (hasDerivAt_const _ _).prodMk <| (hasDerivAt_const _ _).prodMk <|
      (hasDerivAt_const _ _).prodMk <| (hasDerivAt_const _ _).prodMk <|
      (hasDerivAt_scoreMove L₁ v.1).prodMk (hasDerivAt_scoreMove L₂ v.2)
  · exact sctgn_congr δ N m W g id (fun src dst e M v => rfl) (score_scoreMove L₁ v.1 t)
      (score_scoreMove L₂ v.2 t) x

/-- The blocks `X` for the heads with `E (heads X) = 0`, which keep the numbers of the edges. -/
private def edgeFix [DecidableEq H] (E : η → H × c → ℝ) : Submodule ℝ (H → Matrix c c ℝ) :=
  LinearMap.ker
    { toFun := fun X => of E * heads X
      map_add' := fun X Y => by rw [heads_add, Matrix.mul_add]
      map_smul' := fun r X => by rw [heads_smul, Matrix.mul_smul, RingHom.id_apply] }

/-- The velocities of the bases of the keys in both layers. -/
private def keysVel [DecidableEq H] (θ : SctgnParams ν d μ τ H c ω) :
    (H → Matrix c c ℝ) × (H → Matrix c c ℝ) →ₗ[ℝ] SctgnParams ν d μ τ H c ω where
  toFun X := (0, 0, 0, (keyVel θ.2.2.2.1.1 (heads X.1), 0, keyVel θ.2.2.2.1.2.2 (heads X.2)), 0)
  map_add' v w := by
    simp only [Prod.mk_add_mk, add_zero, heads_add, map_add, Prod.fst_add, Prod.snd_add]
  map_smul' r v := by
    simp only [Prod.smul_mk, smul_zero, heads_smul, map_smul, Prod.smul_fst, Prod.smul_snd,
      RingHom.id_apply]

/-- The bases of the keys that keep the numbers of the edges are invisible. -/
private theorem keysVel_mem [DecidableEq ν] [DecidableEq H] [DecidableEq c] (δ : ℝ)
    (N : BnStats (H × c)) (θ : SctgnParams ν d μ τ H c ω)
    {X : (H → Matrix c c ℝ) × (H → Matrix c c ℝ)}
    (h₁ : X.1 ∈ edgeFix θ.2.2.2.1.1.2.2.2.1) (h₂ : X.2 ∈ edgeFix θ.2.2.2.1.2.2.2.2.2.1) :
    keysVel θ X ∈ invisible (sctgn δ N) θ := by
  obtain ⟨m, W, g, ⟨A₁, bn, A₂⟩, L₁, L₂⟩ := θ
  obtain ⟨G, G', hG, h, hE⟩ := exists_heads_curve _ (LinearMap.mem_ker.1 h₁)
  obtain ⟨F, F', hF, h', hE'⟩ := exists_heads_curve _ (LinearMap.mem_ker.1 h₂)
  refine mem_invisible_of_curve (fun t => (m, W, g,
    (keyMove A₁ (heads (G t)) (heads (G' t)), bn, keyMove A₂ (heads (F t)) (heads (F' t))),
      L₁, L₂)) ?_ ?_ (.of_forall fun t x => ?_)
  · have h1 : ∀ {a : Type} [Fintype a] (A : AttentionParams a (μ ⊕ τ) H c), keyMove A 1 1 = A :=
      fun A => by simp [keyMove]
    simp [hG.zero, hG.zero', hF.zero, hF.zero', h1]
  · exact (hasDerivAt_const _ _).prodMk <| (hasDerivAt_const _ _).prodMk <|
      (hasDerivAt_const _ _).prodMk <| .prodMk ((hasDerivAt_keyMove A₁ hG).prodMk <|
        (hasDerivAt_const _ _).prodMk (hasDerivAt_keyMove A₂ hF)) (hasDerivAt_const _ _)
  · refine sctgn_congr δ N m W g id (fun src dst e M v => ?_) (fun _ _ _ => rfl)
      (fun _ _ _ => rfl) x
    simp only [lastStates, attentionLayer_keyMove A₁ src e _ (h t) (hE t),
      attentionLayer_keyMove A₂ src e _ (h' t) (hE' t), id]

/-! ### Different moves have different velocities -/

omit [Fintype d] [Fintype μ] [Fintype τ] in
/-- If a move of a network for messages has the velocity zero, it adds nothing to `W` and `b`. -/
private theorem eq_zero_of_messageVel [Nonempty d] {p : MessageNet d μ τ}
    {v : (RowIndex d μ τ → ℝ) × ℝ} {a : RowIndex d μ τ → ℝ} (h : messageVel p (v, a) = 0) :
    v = 0 := by
  let j : RowIndex d μ τ := .inl (Classical.arbitrary d)
  simp only [messageVel, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, funext_iff,
    Pi.zero_apply] at h
  exact Prod.ext (funext fun i => h.1 i j) (h.2.1 j)

omit [Fintype a] [Fintype η] in
/-- A layer whose matrices for the values and keys have an invertible block for every head: bases of
the output, bases of the keys and rows for the biases have different velocities. -/
private theorem eq_zero_of_layerVel [DecidableEq H] [DecidableEq c] {θ : AttentionParams a η H c}
    (e : H → c → a) (hV : ∀ j, ((of θ.2.2.1.1).submatrix (e j) (Prod.mk j)).det ≠ 0)
    (hK : ∀ j, ((of θ.2.1.1).submatrix (e j) (Prod.mk j)).det ≠ 0) {X Y : H → Matrix c c ℝ}
    {b : (H × c → ℝ) × (H × c → ℝ)}
    (h : writeVel θ (heads X) + biasMove b + keyVel θ (heads Y) = 0) : X = 0 ∧ Y = 0 ∧ b = 0 := by
  have h1 : of θ.2.2.1.1 * heads X = 0 := by
    have := congrArg (fun p => p.2.2.1.1) h
    simp only [writeVel, biasMove, keyVel, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add,
      Prod.snd_add, Prod.fst_zero, Prod.snd_zero, add_zero] at this
    exact this
  have hX := heads_eq_zero_of_mul e hV h1
  rw [hX, heads_zero, map_zero, zero_add] at h
  have h2 : of θ.2.1.1 * heads Y = 0 := by
    have := congrArg (fun p => p.2.1.1) h
    simp only [biasMove, keyVel, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.snd_add,
      Prod.fst_zero, Prod.snd_zero, zero_add] at this
    exact this
  have hY := heads_eq_zero_of_mul e hK h2
  rw [hY, heads_zero, map_zero, add_zero] at h
  refine ⟨hX, hY, Prod.ext ?_ ?_⟩
  · exact congrArg (fun p => p.2.1.2) h
  · exact congrArg (fun p => p.2.2.2.2.2) h

/-- **All moves of SC-TGN:** of the memories, of biases, gains and units, bases of the last states,
units in the output networks, and bases of the keys in both layers. -/
private abbrev SctgnMoves (θ : SctgnParams ν d μ τ H c ω) [DecidableEq H] : Type :=
  MemoryMoves d μ τ × ((H × c → ℝ) × (H × c → ℝ) × (H × c → ℝ) × (H × c → ℝ)) ×
    ((H × c → ℝ) × (H × c → ℝ)) × (H → Matrix c c ℝ) × ((ω → ℝ) × (ω → ℝ)) ×
    (edgeFix θ.2.2.2.1.1.2.2.2.1 × edgeFix θ.2.2.2.1.2.2.2.2.2.1)

/-- The velocities of all moves. -/
private noncomputable def sctgnVel [DecidableEq H] [DecidableEq c] (N : BnStats (H × c))
    (θ : SctgnParams ν d μ τ H c ω) : SctgnMoves θ →ₗ[ℝ] SctgnParams ν d μ τ H c ω :=
  (memoryVel θ).coprod <| (biasVel N θ).coprod <| (normVel N θ).coprod <| (basisVel θ).coprod <|
    (unitsVel θ).coprod (keysVel θ ∘ₗ (Submodule.subtype _).prodMap (Submodule.subtype _))

/-- All velocities are invisible. -/
private theorem sctgnVel_mem [DecidableEq ν] [DecidableEq H] [DecidableEq c] (δ : ℝ)
    (N : BnStats (H × c)) (θ : SctgnParams ν d μ τ H c ω) (v : SctgnMoves θ) :
    sctgnVel N θ v ∈ invisible (sctgn δ N) θ :=
  add_mem (memoryVel_mem δ N θ _) <| add_mem (biasVel_mem δ N θ _) <|
    add_mem (normVel_mem δ N θ _) <| add_mem (basisVel_mem δ N θ _) <|
    add_mem (unitsVel_mem δ N θ _) (keysVel_mem δ N θ v.2.2.2.2.2.1.2 v.2.2.2.2.2.2.2)

/-- Weights for which different moves have different velocities: some gains and output weights are
not zero, and the matrices for the values and the keys of both layers have invertible blocks. -/
private structure Generic [DecidableEq c] (e : c → d) (θ : SctgnParams ν d μ τ H c ω) : Prop where
  message : ∀ i, θ.2.1.1.2.2.1 i ≠ 0
  gain : ∀ i, θ.2.2.2.1.2.1.1 i ≠ 0
  value₁ : ∀ j, ((of θ.2.2.2.1.1.2.2.1.1).submatrix e (Prod.mk j)).det ≠ 0
  key₁ : ∀ j, ((of θ.2.2.2.1.1.2.1.1).submatrix e (Prod.mk j)).det ≠ 0
  value₂ : ∀ j, ((of θ.2.2.2.1.2.2.2.2.1.1).submatrix (Prod.mk j) (Prod.mk j)).det ≠ 0
  key₂ : ∀ j, ((of θ.2.2.2.1.2.2.2.1.1).submatrix (Prod.mk j) (Prod.mk j)).det ≠ 0
  out₁ : ∀ k, θ.2.2.2.2.1.2.2.1 k ≠ 0
  out₂ : ∀ k, θ.2.2.2.2.2.2.2.1 k ≠ 0

omit [Fintype ν] [Fintype d] [Fintype μ] [Fintype τ] [Fintype ω] in
/-- Different moves have different velocities. -/
private theorem sctgnVel_injective [Nonempty d] [DecidableEq H] [DecidableEq c]
    (N : BnStats (H × c)) {e : c → d} {θ : SctgnParams ν d μ τ H c ω} (hθ : Generic e θ) :
    Function.Injective (sctgnVel N θ) := by
  obtain ⟨m, ⟨W₁, W₂, W₃⟩, ⟨g₁, g₂, g₃⟩, ⟨A₁, ⟨γ, β⟩, A₂⟩, L₁, L₂⟩ := θ
  obtain ⟨hm, hg, hV₁, hK₁, hV₂, hK₂, hR₁, hR₂⟩ := hθ
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨⟨⟨p₁, p₂, p₃⟩, a, s, s'⟩, ⟨u, o, u', w⟩, ⟨r, t⟩, X, ⟨x₁, x₂⟩, ⟨Y₁, hY₁⟩, ⟨Y₂, hY₂⟩⟩ hv
  simp only [sctgnVel, LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.prodMap_apply,
    Submodule.subtype_apply, memoryVel, biasVel, normVel, basisVel, unitsVel, keysVel,
    LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, add_zero, zero_add, Prod.mk_eq_zero,
    true_and] at hv
  obtain ⟨⟨h₁, h₂, h₃⟩, ⟨hg₁, hg₂, -⟩, ⟨hA₁, ⟨hγ, -⟩, hA₂⟩, hL₁, hL₂⟩ := hv
  -- the moves of the memories
  obtain rfl : a = 0 := funext fun i =>
    (mul_eq_zero.1 (congrFun (congrArg (fun p => p.2.2.1) h₁) i)).resolve_right (hm i)
  obtain rfl := eq_zero_of_messageVel h₁
  obtain rfl := eq_zero_of_messageVel h₂
  obtain rfl := eq_zero_of_messageVel h₃
  obtain rfl : s = 0 := congrArg (fun p => p.2.1) hg₁
  obtain rfl : s' = 0 := congrArg (fun p => p.2.1) hg₂
  -- layer 1
  obtain ⟨hr, rfl, hb⟩ := eq_zero_of_layerVel (fun _ => e) hV₁ hK₁
    (X := fun j => diagonal fun l => r (j, l)) (Y := Y₁) (b := (u, o * N.std - r * N.mean)) (by
      rw [heads_diagonal, ← hA₁, show (u, o * N.std - r * N.mean)
        = (u, o * N.std) + (0, -(r * N.mean)) by simp [sub_eq_add_neg], map_add]
      abel)
  obtain rfl : r = 0 := funext fun ⟨j, l⟩ => by
    simpa using congrFun (congrFun (congrFun hr j) l) l
  obtain ⟨rfl, ho⟩ := Prod.mk_eq_zero.1 hb
  obtain rfl : o = 0 := funext fun i => by
    simpa [(N.std_pos i).ne'] using congrFun ho i
  obtain rfl : t = 0 := funext fun i => by simpa [hg i] using congrFun hγ i
  -- layer 2
  obtain ⟨rfl, rfl, hb⟩ := eq_zero_of_layerVel (fun j => Prod.mk j) hV₂ hK₂ (X := X) (Y := Y₂)
    (b := (u', w)) (by
      rw [show (diagonal (0 : H × c → ℝ)) = 0 from diagonal_zero, map_zero, zero_add] at hA₂
      rw [← hA₂]
      abel)
  obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 hb
  -- the output networks
  obtain rfl : x₁ = 0 := funext fun k => by
    have h := congrFun (congrArg (fun p => p.2.2.1) hL₁) k
    simpa [scoreVel, hR₁ k] using h
  obtain rfl : x₂ = 0 := funext fun k => by
    have h := congrFun (congrArg (fun p => p.2.2.1) hL₂) k
    simpa [scoreVel, hR₂ k] using h
  rfl

/-! ### The theorem -/

section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasureSpace P] [HaarVolume P]

/-- At almost all weights no entry of a given row of weights is zero. -/
private theorem ae_row_ne_zero {ι : Type} [Fintype ι] (L : P →ₗ[ℝ] ι → ℝ)
    (hL : Function.Surjective L) : ∀ᵐ θ : P, ∀ i, L θ i ≠ 0 := by
  obtain ⟨p, hp⟩ := hL 1
  exact ae_all_iff.2 fun i => ae_volume_apply_ne_zero (.proj i ∘ₗ L) (p₀ := p) (by simp [hp])

omit [Fintype a] in
/-- At almost all weights a given matrix has an invertible block for every head. -/
private theorem ae_block_ne_zero [DecidableEq c] (L : P →ₗ[ℝ] a → H × c → ℝ)
    (hL : Function.Surjective L) (e : H → c → a) (he : ∀ j, Function.Injective (e j)) :
    ∀ᵐ θ : P, ∀ j, ((of (L θ)).submatrix (e j) (Prod.mk j)).det ≠ 0 := by
  classical
  obtain ⟨p, hp⟩ := hL fun i q => if i = e q.1 q.2 then 1 else 0
  refine ae_all_iff.2 fun j => ae_volume_det_ne_zero (p₀ := p)
    { toFun := fun θ => (of (L θ)).submatrix (e j) (Prod.mk j)
      map_add' := fun x y => by rw [map_add]; rfl
      map_smul' := fun r x => by rw [map_smul]; rfl } ?_
  have h : (of (L p)).submatrix (e j) (Prod.mk j) = 1 := by
    ext l l'
    simp [hp, Matrix.one_apply, (he j).eq_iff]
  exact (congrArg det h).trans_ne (det_one.trans_ne one_ne_zero)

end

/-- Almost all weights are generic. -/
private theorem ae_generic [DecidableEq c] {e : c → d} (he : Function.Injective e) :
    ∀ᵐ θ : SctgnParams ν d μ τ H c ω, Generic e θ := by
  let P := SctgnParams ν d μ τ H c ω
  have hp : ∀ j : H, Function.Injective (Prod.mk j : c → H × c) := Prod.mk_right_injective
  -- the parts of the weights
  let L₁ : P →ₗ[ℝ] AttentionParams d (μ ⊕ τ) H c :=
    .fst ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _
  let L₂ : P →ₗ[ℝ] AttentionParams (H × c) (μ ⊕ τ) H c :=
    .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _
  let O : P →ₗ[ℝ] ScoreParams H c ω × ScoreParams H c ω :=
    .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _
  have h1 := ae_row_ne_zero (P := P) (.fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ
    .fst ℝ _ _ ∘ₗ .snd ℝ _ _) fun x => ⟨(0, ((0, 0, x, 0), 0), 0), rfl⟩
  have h2 := ae_row_ne_zero (P := P) (.fst ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ
    .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _) fun x => ⟨(0, 0, 0, (0, (x, 0), 0), 0), rfl⟩
  have h3 := ae_block_ne_zero (.fst ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ L₁)
    (fun x => ⟨(0, 0, 0, ((0, 0, (x, 0), 0), 0), 0), rfl⟩) (fun _ => e) fun _ => he
  have h4 := ae_block_ne_zero (.fst ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ L₁)
    (fun x => ⟨(0, 0, 0, ((0, (x, 0), 0), 0), 0), rfl⟩) (fun _ => e) fun _ => he
  have h5 := ae_block_ne_zero (.fst ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ L₂)
    (fun x => ⟨(0, 0, 0, (0, 0, (0, 0, (x, 0), 0)), 0), rfl⟩) Prod.mk hp
  have h6 := ae_block_ne_zero (.fst ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ L₂)
    (fun x => ⟨(0, 0, 0, (0, 0, (0, (x, 0), 0)), 0), rfl⟩) Prod.mk hp
  have h7 := ae_row_ne_zero (.fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ O)
    fun x => ⟨(0, 0, 0, 0, (0, 0, x, 0), 0), rfl⟩
  have h8 := ae_row_ne_zero (.fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ O)
    fun x => ⟨(0, 0, 0, 0, 0, (0, 0, x, 0)), rfl⟩
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8] with θ h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The dimension of the bases of the keys that keep the numbers of the edges. -/
private theorem le_finrank_edgeFix [DecidableEq H] (E : η → H × c → ℝ)
    (h : Fintype.card η ≤ Fintype.card c) :
    Fintype.card H * (Fintype.card c * (Fintype.card c - Fintype.card η))
      ≤ Module.finrank ℝ (edgeFix E) := by
  let T : (H → Matrix c c ℝ) →ₗ[ℝ] Matrix η (H × c) ℝ :=
    { toFun := fun X => of E * heads X
      map_add' := fun X Y => by rw [heads_add, Matrix.mul_add]
      map_smul' := fun r X => by rw [heads_smul, Matrix.mul_smul, RingHom.id_apply] }
  have h1 : Module.finrank ℝ (LinearMap.range T) + Module.finrank ℝ (edgeFix E) = _ :=
    T.finrank_range_add_finrank_ker
  have h2 := Submodule.finrank_le (LinearMap.range T)
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le h
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self, mul_one,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod] at h1 h2
  rw [hr, Nat.add_sub_cancel_left]
  rw [hr] at h1 h2
  nlinarith

/-- **Theorem 2 for SC-TGN:** a lower bound for the number of redundant parameters, for almost all
weights. -/
theorem ae_funDim_sctgn [DecidableEq ν] [Nonempty d] [Nonempty H] [Nonempty c]
    (hc : Fintype.card μ + Fintype.card τ ≤ Fintype.card c)
    (hd : Fintype.card c ≤ Fintype.card d) (δ : ℝ) (N : BnStats (H × c)) :
    ∀ᵐ θ : SctgnParams ν d μ τ H c ω, funDim (sctgn δ N) θ
      + sctgnCount (Fintype.card d) (Fintype.card μ) (Fintype.card τ) (Fintype.card H)
        (Fintype.card c) (Fintype.card ω)
        ≤ Module.finrank ℝ (SctgnParams ν d μ τ H c ω) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hd
  filter_upwards [ae_generic e.injective] with θ hθ
  refine le_trans (Nat.add_le_add_left ?_ _) (funDim_add_le_of_injective (sctgnVel N θ)
    (sctgnVel_injective N hθ) (sctgnVel_mem δ N θ))
  have h1 := le_finrank_edgeFix θ.2.2.2.1.1.2.2.2.1 (by rwa [Fintype.card_sum])
  have h2 := le_finrank_edgeFix θ.2.2.2.1.2.2.2.2.2.1 (by rwa [Fintype.card_sum])
  simp only [Fintype.card_sum, ← Nat.sub_sub] at h1 h2
  simp only [sctgnCount, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_matrix,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_sum,
    Fintype.card_prod]
  nlinarith

/-- For the synthetic data with `169` nodes, `14,551,214` parameters, of which at least `285,407`
are redundant. -/
theorem sctgn_numbers (δ : ℝ) (N : BnStats (Fin 2 × Fin 250)) :
    Module.finrank ℝ (SctgnParams (Fin 169) (Fin 500) (Fin 1) (Fin 100) (Fin 2) (Fin 250)
      (Fin 500)) = 14551214 ∧
    ∀ᵐ θ : SctgnParams (Fin 169) (Fin 500) (Fin 1) (Fin 100) (Fin 2) (Fin 250) (Fin 500),
      285407 ≤ redundant (sctgn δ N) θ := by
  have h0 : Module.finrank ℝ (SctgnParams (Fin 169) (Fin 500) (Fin 1) (Fin 100) (Fin 2) (Fin 250)
      (Fin 500)) = 14551214 := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype]
  refine ⟨h0, (ae_funDim_sctgn (by simp) (by simp) δ N).mono fun θ h => ?_⟩
  simp only [Fintype.card_fin, sctgnCount] at h
  rw [redundant]
  omega

end GraphNets
