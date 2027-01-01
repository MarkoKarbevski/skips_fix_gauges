import GraphNets.General.ColumnMoves
import GraphNets.General.Fold
import GraphNets.General.Graphs
import GraphNets.General.LayerNorm
import GraphNets.General.Moves
import GraphNets.General.Volume

/-!
# Theorem 2 for xFraud

Paper, Appendix C: "The graph has `T = 5` types of nodes and `E = 9` types of edges, among them the
edge from a node to itself. Each of `L = 6` layers has a table with a row `n_τ` for every type of
node and one with a row `m_ε` for every type of edge. A layer reads states `s_v ∈ ℝ^a`. Let
`z_v = s_v + n_{τ(v)}`, and `z_wv = z_w + m_{ε(w,v)}` for an edge from `w` to `v`. Head `j` of `H`
heads computes `∑_w α^j_wv z_wv V_j`, `α^j_wv ∝ exp(φ(z_v Q_j q_j + z_wv K_j k_j))`,
`∑_w α^j_wv = 1`. The next state is `ReLU(LN(y_v + b) ∘ γ + β)`, where `y_v` has the numbers of all
heads. The output for two classes is
`softmax(ReLU(LN([x_v + n_{τ(v)}, tanh s_v] U + u) ∘ γ' + β') R + r)` with the table `n` of the
first layer, because the code adds this row to `x_v` in place."

There are `m + 1` layers, the heads `H` with the numbers `c` each, so `d = H c`, and the units `ω`
in front of the output.

* `xfraud`: this network.
* `ae_funDim_xfraud`: a lower bound for the number of redundant parameters, for almost all weights.
* `xfraud_numbers`: `1,958,296` of `3,376,722` for the published sizes.
-/

-- the spaces of the parameters are products of many parts
set_option synthInstance.maxSize 2000

namespace GraphNets

open Matrix MeasureTheory Topology

variable {φ τ ε a b H c ω κ : Type} {m : ℕ} [Fintype φ] [Fintype τ] [Fintype ε] [Fintype a]
  [Fintype b] [Fintype H] [Fintype c] [Fintype ω] [Fintype κ]

/-- **A graph with types:** `k` edges, each with its start `src`, its end `dst` and its type `kind`,
the types of the nodes, their features, and the node whose class is asked for. Every node has an
edge to itself, so at least one edge ends at it. -/
structure TypedGraph (φ τ ε : Type) where
  n : ℕ
  k : ℕ
  src : Fin k → Fin n
  dst : Fin k → Fin n
  kind : Fin k → ε
  type : Fin n → τ
  x : Fin n → φ → ℝ
  node : Fin n
  exists_edge : ∀ v, ∃ e, dst e = v

/-- The parameters of a layer: the tables `n` and `m`, the matrices `V` of all heads, `(Q_j, q_j)`,
`(K_j, k_j)`, and `(b, γ, β)`. -/
abbrev XfraudLayer (τ ε a H c : Type) : Type :=
  ((τ → a → ℝ) × (ε → a → ℝ)) × (a → H × c → ℝ) × (H → (a → c → ℝ) × (c → ℝ)) ×
    (H → (a → c → ℝ) × (c → ℝ)) × ((H × c → ℝ) × (H × c → ℝ) × (H × c → ℝ))

/-- **A layer of xFraud.** -/
noncomputable def xfraudLayer (δ : ℝ) (θ : XfraudLayer τ ε a H c) (G : TypedGraph φ τ ε)
    (s : Fin G.n → a → ℝ) : Fin G.n → H × c → ℝ :=
  let ((n, m), V, Q, K, (b, γ, β)) := θ
  let z : Fin G.n → a → ℝ := fun v => s v + n (G.type v)
  let ze : Fin G.k → a → ℝ := fun e => z (G.src e) + m (G.kind e)
  let score : H → Fin G.k → ℝ := fun j e => Real.exp (leakyRelu (1 / 5)
    ((z (G.dst e) ᵥ* of (Q j).1) ⬝ᵥ (Q j).2 + (ze e ᵥ* of (K j).1) ⬝ᵥ (K j).2))
  let into : Fin G.n → Finset (Fin G.k) := fun v => Finset.univ.filter fun e => G.dst e = v
  let y : Fin G.n → H × c → ℝ := fun v i =>
    ∑ e ∈ into v, score i.1 e / (∑ e' ∈ into v, score i.1 e') * (ze e ᵥ* of V) i
  fun v => reluRow fun i => layerNorm δ (y v + b) i * γ i + β i

/-- The parameters of xFraud: the layers, `(U, u, γ', β')`, and `(R, r)`. -/
abbrev XfraudParams (φ τ ε H c ω κ : Type) (m : ℕ) : Type :=
  (XfraudLayer τ ε φ H c × (Fin m → XfraudLayer τ ε (H × c) H c)) ×
    ((φ ⊕ H × c → ω → ℝ) × (ω → ℝ) × (ω → ℝ) × (ω → ℝ)) × ((ω → κ → ℝ) × (κ → ℝ))

/-- **xFraud** with `m + 1` layers. -/
noncomputable def xfraud (δ : ℝ) (θ : XfraudParams φ τ ε H c ω κ m) (G : TypedGraph φ τ ε) :
    κ → ℝ :=
  let ((L₁, L), (U, u, γ, β), (R, r)) := θ
  let s := Fin.foldl m (fun s l => xfraudLayer δ (L l) G s) (xfraudLayer δ L₁ G G.x)
  let g : ω → ℝ :=
    Sum.elim (G.x G.node + L₁.1.1 (G.type G.node)) (fun i => Real.tanh (s G.node i)) ᵥ* of U + u
  softmaxRow ((reluRow fun i => layerNorm δ g i * γ i + β i) ᵥ* of R + r)

/-- The number of redundant parameters of xFraud by the proof in the paper, for `F` features, `E`
types of edges, `m + 1` layers, `H` heads with `c` numbers and `w` units in front of the output. The
summands belong to its steps 1 to 5. -/
def xfraudCount (F E m H c w : ℕ) : ℕ :=
  (2 * (F * (H * c - H) + H * c) + m * (2 * (H * c * (H * c - H) + H * c)))
    + ((2 * F - H) + m * (2 * (H * c) - H))
    + (E - 1) * (F - H * c - H)
    + ((m + 1) + (F + H * c + 1)) + (m * (H * c) + w + (w + 1))

/-! ### The free moves of a layer: steps 1 to 4 -/

/-- A table with the row `e` for the type `t₀`. The other rows are `e` plus elements of `X`. -/
private noncomputable def table {E : Type} [AddCommGroup E] [Module ℝ E] (X : Submodule ℝ E)
    (t₀ : τ) : E × ({t // t ≠ t₀} → X) →ₗ[ℝ] τ → E := by
  classical exact
  { toFun := fun v t => v.1 + if h : t ≠ t₀ then (v.2 ⟨t, h⟩ : E) else 0
    map_add' := fun v w => by
      funext t
      by_cases h : t = t₀ <;> simp [h, add_add_add_comm]
    map_smul' := fun x v => by
      funext t
      by_cases h : t = t₀ <;> simp [h] }

omit [Fintype τ] in
/-- The row for the type `t₀` is `e`. -/
private theorem table_self {E : Type} [AddCommGroup E] [Module ℝ E] (X : Submodule ℝ E) (t₀ : τ)
    (v : E × ({t // t ≠ t₀} → X)) : table X t₀ v t₀ = v.1 := by
  simp [table]

omit [Fintype τ] in
/-- All rows of the table are `e` plus an element of `X`. -/
private theorem exists_table {E : Type} [AddCommGroup E] [Module ℝ E] (X : Submodule ℝ E) (t₀ : τ)
    (v : E × ({t // t ≠ t₀} → X)) (t : τ) : ∃ x ∈ X, table X t₀ v t = v.1 + x := by
  by_cases h : t ≠ t₀
  · exact ⟨_, (v.2 ⟨t, h⟩).2, by simp [table, h]⟩
  · exact ⟨0, X.zero_mem, by simp [table, h]⟩

omit [Fintype τ] in
/-- The table determines the row `e` and the elements of `X`. -/
private theorem eq_zero_of_table {E : Type} [AddCommGroup E] [Module ℝ E] {X : Submodule ℝ E}
    {t₀ : τ} {v : E × ({t // t ≠ t₀} → X)} (h : table X t₀ v = 0) : v = 0 := by
  have h1 : v.1 = 0 := (table_self X t₀ v).symm.trans (congrFun h t₀)
  refine Prod.ext h1 (funext fun t => Subtype.ext ?_)
  simpa [table, h1, t.2] using congrFun h t

/-- The column `Q q` of a pair. A layer depends on `Q` and `q` only through it. -/
private def column (p : (a → c → ℝ) × (c → ℝ)) : a → ℝ := of p.1 *ᵥ p.2

/-- What the scores see if rows `r` and `g` are added to the two states of an edge. -/
private def scoreMap (θ : XfraudLayer τ ε a H c) : (a → ℝ) × (a → ℝ) →ₗ[ℝ] H → ℝ where
  toFun v j := v.1 ⬝ᵥ column (θ.2.2.1 j) + v.2 ⬝ᵥ column (θ.2.2.2.1 j)
  map_add' v w := by funext j; simp [add_dotProduct, add_add_add_comm]
  map_smul' x v := by funext j; simp [smul_dotProduct, mul_add]

/-- What a layer sees of a row that is added to the start of an edge: its products with the columns
of `V` and with all `K_j k_j`. -/
private def edgeMap (θ : XfraudLayer τ ε a H c) : (a → ℝ) →ₗ[ℝ] (H × c → ℝ) × (H → ℝ) where
  toFun x := (x ᵥ* of θ.2.1, fun j => x ⬝ᵥ column (θ.2.2.2.1 j))
  map_add' _ _ := Prod.ext (add_vecMul _ _ _) (funext fun _ => add_dotProduct _ _ _)
  map_smul' _ _ := Prod.ext (smul_vecMul _ _ _) (funext fun _ => smul_dotProduct _ _ _)

/-- **The free moves of a layer:** the rows `r` and `g` of step 2, the rows of step 3 for all types
of edges except `ε₀`, the number of step 4, and the changes of `(Q_j, q_j)` and `(K_j, k_j)` of
step 1. -/
private abbrev LayerFree (ε₀ : ε) (θ : XfraudLayer τ ε a H c) : Type :=
  (LinearMap.ker (scoreMap θ) × ({e // e ≠ ε₀} → LinearMap.ker (edgeMap θ)) × ℝ) ×
  (∀ j, columnMoves (θ.2.2.1 j)) × (∀ j, columnMoves (θ.2.2.2.1 j))

/-- The velocities of the free moves. -/
private noncomputable def layerFree (ε₀ : ε) (θ : XfraudLayer τ ε a H c) :
    LayerFree ε₀ θ →ₗ[ℝ] XfraudLayer τ ε a H c where
  toFun v := ((fun _ => v.1.1.1.1, table _ ε₀ (v.1.1.1.2 - v.1.1.1.1, v.1.2.1)), 0,
    fun j => v.2.1 j, fun j => v.2.2 j, (fun i => v.1.2.2 - (v.1.1.1.2 ᵥ* of θ.2.1) i, 0, 0))
  map_add' v w := by
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (add_zero 0).symm
      (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (add_zero 0).symm))))
    · refine Eq.trans ?_ (map_add (table _ ε₀) (_, _) (_, _))
      simp [add_sub_add_comm]
    · funext i
      simp [add_vecMul]
      ring
  map_smul' x v := by
    refine Prod.ext (Prod.ext rfl ?_) (Prod.ext (smul_zero x).symm
      (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (smul_zero x).symm))))
    · refine Eq.trans ?_ (map_smul (table _ ε₀) x (_, _))
      simp [smul_sub]
    · funext i
      simp [smul_vecMul, mul_sub]

/-- **What makes a velocity `η` free:** no score of an edge changes, the sums `y + b` change by the
same number everywhere, and `V`, `γ`, `β` stay. -/
private structure IsFree (θ η : XfraudLayer τ ε a H c) : Prop where
  V : η.2.1 = 0
  γβ : η.2.2.2.2.2 = 0
  Q : ∀ j, η.2.2.1 j ∈ columnMoves (θ.2.2.1 j)
  K : ∀ j, η.2.2.2.1 j ∈ columnMoves (θ.2.2.2.1 j)
  score : ∀ t t' e j, η.1.1 t ⬝ᵥ column (θ.2.2.1 j)
    + (η.1.1 t' + η.1.2 e) ⬝ᵥ column (θ.2.2.2.1 j) = 0
  value : ∃ x, ∀ t e i, ((η.1.1 t + η.1.2 e) ᵥ* of θ.2.1) i + η.2.2.2.2.1 i = x

omit [Fintype τ] [Fintype ε] [Fintype H] in
/-- The velocities of the free moves are free. -/
private theorem isFree_layerFree (ε₀ : ε) (θ : XfraudLayer τ ε a H c) (v : LayerFree ε₀ θ) :
    IsFree θ (layerFree ε₀ θ v) := by
  obtain ⟨⟨⟨⟨r, g⟩, hrg⟩, y, z⟩, p, q⟩ := v
  have hrg : ∀ j, r ⬝ᵥ column (θ.2.2.1 j) + g ⬝ᵥ column (θ.2.2.2.1 j) = 0 := congrFun hrg
  refine ⟨rfl, rfl, fun j => (p j).2, fun j => (q j).2, fun t t' e j => ?_, z, fun t e i => ?_⟩
  · obtain ⟨x, h, h'⟩ := exists_table _ ε₀ (g - r, y) e
    have h : x ⬝ᵥ column (θ.2.2.2.1 j) = 0 := congrFun (congrArg Prod.snd h) j
    simp only [layerFree, LinearMap.coe_mk, AddHom.coe_mk, h', add_dotProduct, sub_dotProduct, h]
    linarith [hrg j]
  · obtain ⟨x, h, h'⟩ := exists_table _ ε₀ (g - r, y) e
    have h : (x ᵥ* of θ.2.1) i = 0 := congrFun (congrArg Prod.fst h) i
    simp only [layerFree, LinearMap.coe_mk, AddHom.coe_mk, h', add_vecMul, sub_vecMul,
      Pi.add_apply, Pi.sub_apply, h]
    ring

omit [Fintype τ] [Fintype ε] [Fintype H] in
/-- Different free moves have different velocities. -/
private theorem eq_zero_of_layerFree [Nonempty τ] [Nonempty H] [Nonempty c] {ε₀ : ε}
    {θ : XfraudLayer τ ε a H c} {v : LayerFree ε₀ θ} (h : layerFree ε₀ θ v = 0) : v = 0 := by
  obtain ⟨⟨⟨⟨r, g⟩, hrg⟩, y, z⟩, p, q⟩ := v
  simp only [layerFree, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, funext_iff,
    Pi.zero_apply] at h
  obtain ⟨⟨h1, h2⟩, -, h3, h4, h5, -⟩ := h
  obtain rfl : r = 0 := funext (h1 (Classical.arbitrary τ))
  obtain ⟨h6, rfl⟩ := Prod.mk.inj (eq_zero_of_table (funext fun e => funext (h2 e)))
  obtain rfl : g = 0 := by simpa using h6
  obtain rfl : z = 0 := by simpa using h5 (Classical.arbitrary _)
  obtain rfl : p = 0 := funext fun j => Subtype.ext (h3 j)
  obtain rfl : q = 0 := funext fun j => Subtype.ext (h4 j)
  rfl

/-- The number of free moves of a layer that reads `a` numbers: steps 1 to 4. -/
private def layerCount (a E H c : ℕ) : ℕ :=
  2 * (a * (H * c - H) + H * c) + (2 * a - H) + (E - 1) * (a - H * c - H) + 1

/-- The kernel of a linear map has at least the dimension of the domain minus that of the target. -/
private theorem sub_le_finrank_ker {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] (f : E →ₗ[ℝ] F) :
    Module.finrank ℝ E - Module.finrank ℝ F ≤ Module.finrank ℝ (LinearMap.ker f) := by
  have h := f.finrank_range_add_finrank_ker
  have h1 := Submodule.finrank_le (LinearMap.range f)
  omega

omit [Fintype τ] in
/-- **The dimension of the space of free moves,** for all weights. -/
private theorem layerCount_le [Nonempty c] (ε₀ : ε) (θ : XfraudLayer τ ε a H c) :
    layerCount (Fintype.card a) (Fintype.card ε) (Fintype.card H) (Fintype.card c)
      ≤ Module.finrank ℝ (LayerFree ε₀ θ) := by
  classical
  have h1 := sub_le_finrank_ker (scoreMap θ)
  have h3 := sub_le_finrank_ker (edgeMap θ)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := c))
  have h4 (p : H → (a → c → ℝ) × (c → ℝ)) :
      Fintype.card H * (Fintype.card a * n + n + 1)
        ≤ ∑ j, Module.finrank ℝ (columnMoves (p j)) := by
    rw [← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine Finset.sum_le_sum fun j _ => ?_
    have := le_finrank_columnMoves (p j)
    rw [hn, Nat.succ_eq_add_one, mul_add] at this
    omega
  have h5 := h4 θ.2.2.1
  have h6 := h4 θ.2.2.2.1
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_prod, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq] at h1 h3 ⊢
  have h8 := Nat.mul_le_mul_left (Fintype.card ε - 1) h3
  have h9 : Fintype.card H * (n + 1) - Fintype.card H = Fintype.card H * n := by
    rw [mul_add, mul_one, Nat.add_sub_cancel]
  have h10 : Fintype.card H * (Fintype.card a * n + n + 1)
    = Fintype.card a * (Fintype.card H * n) + Fintype.card H * (n + 1) := by ring
  rw [hn, Nat.succ_eq_add_one, ← Nat.sub_sub] at h8
  rw [h10] at h5 h6
  rw [hn, Nat.succ_eq_add_one, layerCount, h9]
  omega

/-! ### All moves of a layer -/

/-- **All moves of a layer** at the time `t`: a free velocity `η`, factors `exp (t rᵢ)` for the
numbers of the state that the layer reads, and factors `exp (t uᵢ)` for the numbers that it writes
(step 5). -/
private noncomputable def layerMove (θ η : XfraudLayer τ ε a H c) (r : a → ℝ) (u : H × c → ℝ)
    (t : ℝ) : XfraudLayer τ ε a H c :=
  ((fun i j => Real.exp (t * r j) * (θ.1.1 i j + t * η.1.1 i j),
      fun i j => Real.exp (t * r j) * (θ.1.2 i j + t * η.1.2 i j)),
    fun i j => Real.exp (t * -r i) * (θ.2.1 i j + t * η.2.1 i j),
    fun j => columnMove (θ.2.2.1 j) (η.2.2.1 j) r t,
    fun j => columnMove (θ.2.2.2.1 j) (η.2.2.2.1 j) r t,
    (fun i => θ.2.2.2.2.1 i + t * η.2.2.2.2.1 i,
      fun i => Real.exp (t * u i) * (θ.2.2.2.2.2.1 i + t * η.2.2.2.2.2.1 i),
      fun i => Real.exp (t * u i) * (θ.2.2.2.2.2.2 i + t * η.2.2.2.2.2.2 i)))

/-- The velocities of the factors. -/
private def layerScale (θ : XfraudLayer τ ε a H c) :
    (a → ℝ) × (H × c → ℝ) →ₗ[ℝ] XfraudLayer τ ε a H c where
  toFun v := ((fun i j => v.1 j * θ.1.1 i j, fun i j => v.1 j * θ.1.2 i j),
    fun i j => -v.1 i * θ.2.1 i j, fun q => (fun i j => -v.1 i * (θ.2.2.1 q).1 i j, 0),
    fun q => (fun i j => -v.1 i * (θ.2.2.2.1 q).1 i j, 0),
    (0, fun i => v.2 i * θ.2.2.2.2.2.1 i, fun i => v.2 i * θ.2.2.2.2.2.2 i))
  map_add' v w := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext (funext fun q => Prod.ext ?_ ?_)
      (Prod.ext (funext fun q => Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)))))
        <;> funext <;> simp <;> ring
  map_smul' x v := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext (funext fun q => Prod.ext ?_ ?_)
      (Prod.ext (funext fun q => Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_)))))
        <;> funext <;> simp <;> ring

omit [Fintype τ] [Fintype ε] [Fintype a] [Fintype H] in
/-- The moves start at the weights of the layer. -/
private theorem layerMove_zero (θ η : XfraudLayer τ ε a H c) (r : a → ℝ) (u : H × c → ℝ) :
    layerMove θ η r u 0 = θ := by
  simp [layerMove, columnMove_zero]

/-- **Regular weights of a layer:** the columns `q_j`, `k_j` and the entries of `γ` are not zero. -/
private structure Regular (θ : XfraudLayer τ ε a H c) : Prop where
  q : ∀ j, (θ.2.2.1 j).2 ≠ 0
  k : ∀ j, (θ.2.2.2.1 j).2 ≠ 0
  γ : ∀ i, θ.2.2.2.2.2.1 i ≠ 0

/-- The velocity of one entry. -/
private theorem hasDerivAt_entry (c x y : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (t * c) * (x + t * y)) (y + c * x) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t * y) y 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  exact ((hasDerivAt_exp_mul c).mul h).congr_deriv (by simp [add_comm])

/-- The velocity of the moves of a layer. -/
private theorem hasDerivAt_layerMove {θ : XfraudLayer τ ε a H c} (hθ : Regular θ)
    (η : XfraudLayer τ ε a H c) (r : a → ℝ) (u : H × c → ℝ) :
    HasDerivAt (layerMove θ η r u) (η + layerScale θ (r, u)) 0 := by
  refine .prodMk (.prodMk ?_ ?_) (.prodMk ?_ (.prodMk ?_ (.prodMk ?_ (.prodMk ?_ (.prodMk ?_ ?_)))))
  · exact hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hasDerivAt_entry _ _ _
  · exact hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hasDerivAt_entry _ _ _
  · exact hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hasDerivAt_entry _ _ _
  · exact hasDerivAt_pi.2 fun j => hasDerivAt_columnMove (hθ.q j)
  · exact hasDerivAt_pi.2 fun j => hasDerivAt_columnMove (hθ.k j)
  · exact hasDerivAt_pi.2 fun i => by
      simpa [layerScale] using hasDerivAt_entry 0 (θ.2.2.2.2.1 i) (η.2.2.2.2.1 i)
  · exact hasDerivAt_pi.2 fun i => hasDerivAt_entry _ _ _
  · exact hasDerivAt_pi.2 fun i => hasDerivAt_entry _ _ _

/-- The factors of a state cancel those of the weights that read it. -/
private theorem dotProduct_scale (r x y : a → ℝ) (t : ℝ) :
    (fun i => Real.exp (t * r i) * x i) ⬝ᵥ (fun i => Real.exp (t * -r i) * y i) = x ⬝ᵥ y := by
  simp only [dotProduct, mul_neg, Real.exp_neg]
  exact Finset.sum_congr rfl fun i _ => by field_simp

/-- If a number is added to all rows, it is added to their weighted mean. -/
private theorem sum_div_mul_add {ι : Type} {N : Finset ι} (hN : N.Nonempty) {s : ι → ℝ}
    (hs : ∀ e, 0 < s e) (x : ι → ℝ) (y : ℝ) :
    ∑ e ∈ N, s e / (∑ e' ∈ N, s e') * (x e + y) = ∑ e ∈ N, s e / (∑ e' ∈ N, s e') * x e + y := by
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div]
  rw [div_self (Finset.sum_pos (fun e _ => hs e) hN).ne', one_mul]

/-- The state `z_v` of a node, with its row of the table. -/
private def nodeState (θ : XfraudLayer τ ε a H c) (G : TypedGraph φ τ ε) (s : Fin G.n → a → ℝ)
    (v : Fin G.n) : a → ℝ := s v + θ.1.1 (G.type v)

/-- The state `z_wv` of an edge, with the rows of both tables. -/
private def edgeState (θ : XfraudLayer τ ε a H c) (G : TypedGraph φ τ ε) (s : Fin G.n → a → ℝ)
    (e : Fin G.k) : a → ℝ := nodeState θ G s (G.src e) + θ.1.2 (G.kind e)

/-- The score of an edge in head `j`. -/
private def score (θ : XfraudLayer τ ε a H c) (G : TypedGraph φ τ ε) (s : Fin G.n → a → ℝ) (j : H)
    (e : Fin G.k) : ℝ :=
  nodeState θ G s (G.dst e) ⬝ᵥ column (θ.2.2.1 j) + edgeState θ G s e ⬝ᵥ column (θ.2.2.2.1 j)

/-- The sums `y_v` of all heads for the scores `A` and the values `B` of the edges. -/
private noncomputable def headSums (G : TypedGraph φ τ ε) (A : H → Fin G.k → ℝ)
    (B : Fin G.k → H × c → ℝ) (v : Fin G.n) (i : H × c) : ℝ :=
  ∑ e ∈ Finset.univ.filter fun e => G.dst e = v, Real.exp (leakyRelu (1 / 5) (A i.1 e))
    / (∑ e' ∈ Finset.univ.filter fun e => G.dst e = v, Real.exp (leakyRelu (1 / 5) (A i.1 e')))
    * B e i

omit [Fintype φ] [Fintype τ] [Fintype ε] in
/-- A layer in these terms. -/
private theorem xfraudLayer_eq (δ : ℝ) (θ : XfraudLayer τ ε a H c) (G : TypedGraph φ τ ε)
    (s : Fin G.n → a → ℝ) (v : Fin G.n) (i : H × c) : xfraudLayer δ θ G s v i
      = max (layerNorm δ (headSums G (score θ G s) (fun e => edgeState θ G s e ᵥ* of θ.2.1) v
        + θ.2.2.2.2.1) i * θ.2.2.2.2.2.1 i + θ.2.2.2.2.2.2 i) 0 := by
  have h : score θ G s = fun j e =>
      (nodeState θ G s (G.dst e) ᵥ* of (θ.2.2.1 j).1) ⬝ᵥ (θ.2.2.1 j).2
        + (edgeState θ G s e ᵥ* of (θ.2.2.2.1 j).1) ⬝ᵥ (θ.2.2.2.1 j).2 := by
    funext j e
    rw [score, column, column, dotProduct_mulVec, dotProduct_mulVec]
  rw [h]
  rfl

omit [Fintype φ] [Fintype τ] [Fintype ε] [Fintype H] [Fintype c] in
/-- If a number is added to all values, it is added to the sums of all heads. -/
private theorem headSums_add (G : TypedGraph φ τ ε) (A : H → Fin G.k → ℝ)
    (B : Fin G.k → H × c → ℝ) (x : H × c → ℝ) (v : Fin G.n) :
    headSums G A (fun e i => B e i + x i) v = fun i => headSums G A B v i + x i := by
  have hN : (Finset.univ.filter fun e => G.dst e = v).Nonempty :=
    (G.exists_edge v).imp fun e he => by simp [he]
  exact funext fun i => sum_div_mul_add hN (fun e => Real.exp_pos (leakyRelu (1 / 5) (A i.1 e))) _ _

section

variable (θ η : XfraudLayer τ ε a H c) (r : a → ℝ) (u : H × c → ℝ) (t : ℝ) (G : TypedGraph φ τ ε)
  (s : Fin G.n → a → ℝ)

omit [Fintype φ] [Fintype τ] [Fintype ε] [Fintype a] [Fintype H] in
/-- The move adds rows to the states of the nodes, and multiplies them by the factors. -/
private theorem nodeState_layerMove (v : Fin G.n) :
    nodeState (layerMove θ η r u t) G (fun v i => Real.exp (t * r i) * s v i) v
      = fun i => Real.exp (t * r i) * (nodeState θ G s v + t • η.1.1 (G.type v)) i := by
  funext i
  simp only [nodeState, layerMove, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [Fintype φ] [Fintype τ] [Fintype ε] [Fintype a] [Fintype H] in
/-- The same for the states of the edges. -/
private theorem edgeState_layerMove (e : Fin G.k) :
    edgeState (layerMove θ η r u t) G (fun v i => Real.exp (t * r i) * s v i) e
      = fun i => Real.exp (t * r i) * (edgeState θ G s e
        + t • (η.1.1 (G.type (G.src e)) + η.1.2 (G.kind e))) i := by
  rw [edgeState, nodeState_layerMove]
  funext i
  simp only [edgeState, layerMove, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end

omit [Fintype φ] [Fintype τ] [Fintype ε] in
/-- **The moves of a layer** multiply the state that it writes by the factors `exp (t uᵢ)`, if the
state that it reads has the factors `exp (t rᵢ)`. -/
private theorem xfraudLayer_layerMove {θ η : XfraudLayer τ ε a H c} (hθ : Regular θ)
    (h : IsFree θ η) (r : a → ℝ) (u : H × c → ℝ) (δ : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ (G : TypedGraph φ τ ε) (s : Fin G.n → a → ℝ),
      xfraudLayer δ (layerMove θ η r u t) G (fun v i => Real.exp (t * r i) * s v i)
        = fun v i => Real.exp (t * u i) * xfraudLayer δ θ G s v i := by
  filter_upwards [Filter.eventually_all.2 fun j => columnMove_mulVec (hθ.q j) (h.Q j) r,
    Filter.eventually_all.2 fun j => columnMove_mulVec (hθ.k j) (h.K j) r] with t hQ hK G s
  obtain ⟨x, hx⟩ := h.value
  -- the scores stay
  have hs : score (layerMove θ η r u t) G (fun v i => Real.exp (t * r i) * s v i)
      = score θ G s := by
    funext j e
    have h1 := h.score (G.type (G.dst e)) (G.type (G.src e)) (G.kind e) j
    have hQ' : column ((layerMove θ η r u t).2.2.1 j)
      = fun i => Real.exp (t * -r i) * column (θ.2.2.1 j) i := hQ j
    have hK' : column ((layerMove θ η r u t).2.2.2.1 j)
      = fun i => Real.exp (t * -r i) * column (θ.2.2.2.1 j) i := hK j
    rw [score, nodeState_layerMove, edgeState_layerMove, hQ', hK', dotProduct_scale,
      dotProduct_scale, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, score]
    linear_combination t * h1
  -- the values change by the same numbers at all edges
  have hV : (fun e => edgeState (layerMove θ η r u t) G (fun v i => Real.exp (t * r i) * s v i) e
      ᵥ* of (layerMove θ η r u t).2.1)
      = fun e i => (edgeState θ G s e ᵥ* of θ.2.1) i + t * (x - η.2.2.2.2.1 i) := by
    funext e i
    have h1 := hx (G.type (G.src e)) (G.kind e) i
    have h2 : (layerMove θ η r u t).2.1 = fun i j => Real.exp (t * -r i) * θ.2.1 i j := by
      simp [layerMove, h.V]
    rw [edgeState_layerMove, h2]
    refine (dotProduct_scale r _ (fun l => θ.2.1 l i) t).trans ?_
    change ((_ + t • _) ᵥ* of θ.2.1) i = _
    rw [add_vecMul, smul_vecMul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination t * h1
  funext v i
  have hy : headSums G (score θ G s) (fun e i => (edgeState θ G s e ᵥ* of θ.2.1) i
      + t * (x - η.2.2.2.2.1 i)) v + (layerMove θ η r u t).2.2.2.2.1
      = fun i => (headSums G (score θ G s) (fun e => edgeState θ G s e ᵥ* of θ.2.1) v
        + θ.2.2.2.2.1) i + t * x := by
    rw [headSums_add]
    funext i
    simp only [layerMove, Pi.add_apply]
    ring
  rw [xfraudLayer_eq, xfraudLayer_eq, hs, hV, hy, layerNorm_add_const,
    mul_max_of_nonneg _ _ (Real.exp_pos _).le, mul_zero]
  simp only [layerMove, h.γβ, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero, add_zero]
  congr 1
  ring

/-! ### The moves of the network -/

/-- The factors of the states after the layers, for given factors `u` of all but the last. In the
last layer `tanh` reads the state, so there is none. -/
private def scales {E : Type} [AddCommGroup E] [Module ℝ E] :
    (Fin m → E) →ₗ[ℝ] (Fin (m + 1) → E) where
  toFun u := Fin.snoc (α := fun _ => E) u 0
  map_add' u v := by
    funext l
    induction l using Fin.lastCases <;> simp
  map_smul' x u := by
    funext l
    induction l using Fin.lastCases <;> simp

/-- **The moves of xFraud:** the free moves of all layers, the factors of step 5 for the states, a
number for every row of `U` and one for `u`, factors for `γ'`, a number for every row of `R`, and
one for `r`. The bias `u` also takes up the row `r` of step 2 in the first layer, because the output
reads the features with their rows of the table. -/
private abbrev NetMoves (ε₀ : ε) (θ : XfraudParams φ τ ε H c ω κ m) : Type :=
  (LayerFree ε₀ θ.1.1 × ∀ l, LayerFree ε₀ (θ.1.2 l)) × (Fin m → H × c → ℝ) ×
    ((φ ⊕ H × c → ℝ) × ℝ × (ω → ℝ)) × ((ω → ℝ) × ℝ)

/-- The velocities of the moves. -/
private noncomputable def netVel (ε₀ : ε) (θ : XfraudParams φ τ ε H c ω κ m) :
    NetMoves ε₀ θ →ₗ[ℝ] XfraudParams φ τ ε H c ω κ m where
  toFun v := ((layerFree ε₀ θ.1.1 v.1.1 + layerScale θ.1.1 (0, scales v.2.1 0),
      fun l => layerFree ε₀ (θ.1.2 l) (v.1.2 l)
        + layerScale (θ.1.2 l) (scales v.2.1 l.castSucc, scales v.2.1 l.succ)),
    (fun i _ => v.2.2.1.1 i,
      fun j => v.2.2.1.2.1 - (v.1.1.1.1.1.1 ᵥ* of fun i => θ.2.1.1 (.inl i)) j,
      fun i => v.2.2.1.2.2 i * θ.2.1.2.2.1 i, fun i => v.2.2.1.2.2 i * θ.2.1.2.2.2 i),
    (fun i k => v.2.2.2.1 i + -v.2.2.1.2.2 i * θ.2.2.1 i k, fun _ => v.2.2.2.2))
  map_add' v w := by
    have h (a : Type) [Fintype a] (θ : XfraudLayer τ ε a H c) (x y : LayerFree ε₀ θ)
        (r r' : a → ℝ) (u u' : H × c → ℝ) :
        layerFree ε₀ θ (x + y) + layerScale θ (r + r', u + u')
          = (layerFree ε₀ θ x + layerScale θ (r, u))
            + (layerFree ε₀ θ y + layerScale θ (r', u')) := by
      rw [map_add, ← Prod.mk_add_mk, map_add, add_add_add_comm]
    refine Prod.ext (Prod.ext ?_ (funext fun l => ?_)) (Prod.ext (Prod.ext rfl (Prod.ext ?_
      (Prod.ext ?_ ?_))) (Prod.ext ?_ rfl))
    · simpa using h φ θ.1.1 v.1.1 w.1.1 0 0 (scales v.2.1 0) (scales w.2.1 0)
    · simpa using h _ (θ.1.2 l) (v.1.2 l) (w.1.2 l) (scales v.2.1 l.castSucc)
        (scales w.2.1 l.castSucc) (scales v.2.1 l.succ) (scales w.2.1 l.succ)
    all_goals funext; simp [add_vecMul]; ring
  map_smul' x v := by
    have h (a : Type) [Fintype a] (θ : XfraudLayer τ ε a H c) (y : LayerFree ε₀ θ)
        (r : a → ℝ) (u : H × c → ℝ) : layerFree ε₀ θ (x • y) + layerScale θ (x • r, x • u)
          = x • (layerFree ε₀ θ y + layerScale θ (r, u)) := by
      rw [map_smul, ← Prod.smul_mk, map_smul, smul_add]
    refine Prod.ext (Prod.ext ?_ (funext fun l => ?_)) (Prod.ext (Prod.ext rfl (Prod.ext ?_
      (Prod.ext ?_ ?_))) (Prod.ext ?_ rfl))
    · simpa using h φ θ.1.1 v.1.1 0 (scales v.2.1 0)
    · simpa using h _ (θ.1.2 l) (v.1.2 l) (scales v.2.1 l.castSucc) (scales v.2.1 l.succ)
    all_goals funext; simp [smul_vecMul]; ring

/-- **The moves** at the time `t`. -/
private noncomputable def netMove (ε₀ : ε) (θ : XfraudParams φ τ ε H c ω κ m)
    (v : NetMoves ε₀ θ) (t : ℝ) : XfraudParams φ τ ε H c ω κ m :=
  ((layerMove θ.1.1 (layerFree ε₀ θ.1.1 v.1.1) 0 (scales v.2.1 0) t,
      fun l => layerMove (θ.1.2 l) (layerFree ε₀ (θ.1.2 l) (v.1.2 l)) (scales v.2.1 l.castSucc)
        (scales v.2.1 l.succ) t),
    (fun i j => θ.2.1.1 i j + t * v.2.2.1.1 i,
      fun j => θ.2.1.2.1 j
        + t * (v.2.2.1.2.1 - (v.1.1.1.1.1.1 ᵥ* of fun i => θ.2.1.1 (.inl i)) j),
      fun i => Real.exp (t * v.2.2.1.2.2 i) * θ.2.1.2.2.1 i,
      fun i => Real.exp (t * v.2.2.1.2.2 i) * θ.2.1.2.2.2 i),
    (fun i k => Real.exp (t * -v.2.2.1.2.2 i) * (θ.2.2.1 i k + t * v.2.2.2.1 i),
      fun k => θ.2.2.2 k + t * v.2.2.2.2))

/-- **Regular weights:** all layers are regular, and no entry of `γ'` is zero. -/
private structure NetRegular (θ : XfraudParams φ τ ε H c ω κ m) : Prop where
  first : Regular θ.1.1
  layers : ∀ l, Regular (θ.1.2 l)
  γ : ∀ i, θ.2.1.2.2.1 i ≠ 0

/-- The velocity of the moves. -/
private theorem hasDerivAt_netMove (ε₀ : ε) {θ : XfraudParams φ τ ε H c ω κ m}
    (hθ : NetRegular θ) (v : NetMoves ε₀ θ) :
    HasDerivAt (netMove ε₀ θ v) (netVel ε₀ θ v) 0 := by
  have hl (x y : ℝ) : HasDerivAt (fun t : ℝ => x + t * y) y 0 := by
    simpa using hasDerivAt_entry 0 x y
  have he (x y : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (t * x) * y) (x * y) 0 :=
    (hasDerivAt_exp_mul x).mul_const y
  refine .prodMk (.prodMk (hasDerivAt_layerMove hθ.first _ _ _)
    (hasDerivAt_pi.2 fun l => hasDerivAt_layerMove (hθ.layers l) _ _ _))
    (.prodMk (.prodMk ?_ (.prodMk ?_ (.prodMk ?_ ?_))) (.prodMk ?_ ?_))
  · exact hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hl _ _
  · exact hasDerivAt_pi.2 fun j => hl _ _
  · exact hasDerivAt_pi.2 fun i => he _ _
  · exact hasDerivAt_pi.2 fun i => he _ _
  · exact hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun k => hasDerivAt_entry _ _ _
  · exact hasDerivAt_pi.2 fun k => hl _ _

/-- The part of the network after the layers, for the row `x` of features and states. -/
private noncomputable def readout (δ : ℝ) (p : (φ ⊕ H × c → ω → ℝ) × (ω → ℝ) × (ω → ℝ) × (ω → ℝ))
    (q : (ω → κ → ℝ) × (κ → ℝ)) (x : φ ⊕ H × c → ℝ) : κ → ℝ :=
  softmaxRow ((reluRow fun i => layerNorm δ (x ᵥ* of p.1 + p.2.1) i * p.2.2.1 i + p.2.2.2 i)
    ᵥ* of q.1 + q.2)

/-- The states of the nodes after all layers. -/
private noncomputable def states (δ : ℝ)
    (θ : XfraudLayer τ ε φ H c × (Fin m → XfraudLayer τ ε (H × c) H c)) (G : TypedGraph φ τ ε) :
    Fin G.n → H × c → ℝ :=
  Fin.foldl m (fun s l => xfraudLayer δ (θ.2 l) G s) (xfraudLayer δ θ.1 G G.x)

omit [Fintype τ] [Fintype ε] in
/-- The network is this part after the layers. -/
private theorem xfraud_eq (δ : ℝ) (θ : XfraudParams φ τ ε H c ω κ m) (G : TypedGraph φ τ ε) :
    xfraud δ θ G = readout δ θ.2.1 θ.2.2
      (Sum.elim (G.x G.node + θ.1.1.1.1 (G.type G.node)) fun i =>
        Real.tanh (states δ θ.1 G G.node i)) := rfl

omit [Fintype τ] [Fintype ε] in
/-- The moves keep what the part after the layers computes, if the row `r` of step 2 is added to the
features `x`. -/
private theorem readout_netMove (δ : ℝ) (ε₀ : ε) (θ : XfraudParams φ τ ε H c ω κ m)
    (v : NetMoves ε₀ θ) (t : ℝ) (x : φ → ℝ) (y : H × c → ℝ) :
    readout δ (netMove ε₀ θ v t).2.1 (netMove ε₀ θ v t).2.2
      (Sum.elim (x + t • v.1.1.1.1.1.1) y) = readout δ θ.2.1 θ.2.2 (Sum.elim x y) := by
  have h0 (j : ω) : (Sum.elim (x + t • v.1.1.1.1.1.1) y ᵥ* of θ.2.1.1) j
      = (Sum.elim x y ᵥ* of θ.2.1.1) j
        + t * (v.1.1.1.1.1.1 ᵥ* of fun i => θ.2.1.1 (.inl i)) j := by
    simp only [vecMul, dotProduct, of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc]
    ring
  have h1 : Sum.elim (x + t • v.1.1.1.1.1.1) y ᵥ* of (netMove ε₀ θ v t).2.1.1
      + (netMove ε₀ θ v t).2.1.2.1 = fun j => (Sum.elim x y ᵥ* of θ.2.1.1 + θ.2.1.2.1) j
        + (∑ i, Sum.elim (x + t • v.1.1.1.1.1.1) y i * (t * v.2.2.1.1 i) + t * v.2.2.1.2.1) := by
    funext j
    simp only [netMove, Pi.add_apply, vecMul_add_row _ θ.2.1.1 fun i => t * v.2.2.1.1 i, h0]
    ring
  rw [readout, readout, h1, layerNorm_add_const]
  generalize layerNorm δ (Sum.elim x y ᵥ* of θ.2.1.1 + θ.2.1.2.1) = y
  have h2 : (reluRow fun i => y i * (netMove ε₀ θ v t).2.1.2.2.1 i
      + (netMove ε₀ θ v t).2.1.2.2.2 i) = fun i => Real.exp (t * v.2.2.1.2.2 i)
        * reluRow (fun i => y i * θ.2.1.2.2.1 i + θ.2.1.2.2.2 i) i := by
    rw [← reluRow_mul fun i => Real.exp_pos (t * v.2.2.1.2.2 i)]
    congr 1
    funext i
    simp only [netMove]
    ring
  rw [h2]
  generalize reluRow (fun i => y i * θ.2.1.2.2.1 i + θ.2.1.2.2.2 i) = z
  refine Eq.trans (congrArg softmaxRow (funext fun k => ?_)) (softmaxRow_add_const _
    (∑ i, z i * (t * v.2.2.2.1 i) + t * v.2.2.2.2))
  have h3 := dotProduct_scale v.2.2.1.2.2 z (fun i => θ.2.2.1 i k + t * v.2.2.2.1 i) t
  have h4 := vecMul_add_row z θ.2.2.1 (fun i => t * v.2.2.2.1 i) k
  simp only [netMove, Pi.add_apply]
  refine (congrArg₂ (· + ·) (h3.trans h4) rfl).trans ?_
  ring

omit [Fintype τ] [Fintype ε] in
/-- **The moves keep all outputs,** for small `t`. -/
private theorem xfraud_netMove (δ : ℝ) (ε₀ : ε) {θ : XfraudParams φ τ ε H c ω κ m}
    (hθ : NetRegular θ) (v : NetMoves ε₀ θ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ G, xfraud δ (netMove ε₀ θ v t) G = xfraud δ θ G := by
  filter_upwards [xfraudLayer_layerMove (φ := φ) hθ.first (isFree_layerFree ε₀ θ.1.1 v.1.1) 0
      (scales v.2.1 0) δ, Filter.eventually_all.2 fun l => xfraudLayer_layerMove (φ := φ)
      (hθ.layers l) (isFree_layerFree ε₀ (θ.1.2 l) (v.1.2 l)) (scales v.2.1 l.castSucc)
      (scales v.2.1 l.succ) δ] with t h₀ h₁ G
  have h₀ := h₀ G G.x
  simp only [Pi.zero_apply, mul_zero, Real.exp_zero, one_mul] at h₀
  have h : states δ (netMove ε₀ θ v t).1 G
      = fun v' i => Real.exp (t * scales v.2.1 (Fin.last m) i) * states δ θ.1 G v' i :=
    foldl_rel (fun l (s s' : Fin G.n → H × c → ℝ) =>
      s = fun v' i => Real.exp (t * scales v.2.1 l i) * s' v' i) h₀
      fun l s s' h => by subst h; exact h₁ l G s'
  have h2 : scales v.2.1 (Fin.last m) = 0 := by simp [scales]
  simp only [h2, Pi.zero_apply, mul_zero, Real.exp_zero, one_mul] at h
  have h3 : G.x G.node + (netMove ε₀ θ v t).1.1.1.1 (G.type G.node)
      = G.x G.node + θ.1.1.1.1 (G.type G.node) + t • v.1.1.1.1.1.1 := by
    funext i
    simp [netMove, layerMove, layerFree, add_assoc]
  rw [xfraud_eq, xfraud_eq, h3, readout_netMove, h]

omit [Fintype τ] [Fintype ε] [Fintype ω] [Fintype κ] in
/-- At regular weights different moves have different velocities. -/
private theorem netVel_injective [Nonempty τ] [Nonempty H] [Nonempty c] [Nonempty ω]
    [Nonempty κ] (ε₀ : ε) {θ : XfraudParams φ τ ε H c ω κ m} (hθ : NetRegular θ) :
    Function.Injective (netVel ε₀ θ) := by
  -- a layer whose input has no factors
  have h (a : Type) [Fintype a] (θ : XfraudLayer τ ε a H c) (hθ : Regular θ)
      (x : LayerFree ε₀ θ) (u : H × c → ℝ) (h : layerFree ε₀ θ x + layerScale θ (0, u) = 0) :
      x = 0 ∧ u = 0 := by
    have hu : u = 0 := funext fun i => by
      have h1 : 0 + u i * θ.2.2.2.2.2.1 i = 0 := congrFun (congrArg (fun p => p.2.2.2.2.2.1) h) i
      simpa [hθ.γ i] using h1
    refine ⟨eq_zero_of_layerFree ?_, hu⟩
    rwa [hu, ← Prod.zero_eq_mk, map_zero, add_zero] at h
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨⟨x, y⟩, u, ⟨p, q, w⟩, ρ, σ⟩ := v
  have h1 := h _ _ hθ.first x _ (congrArg (·.1.1) hv)
  have h2 (l : Fin m) : layerFree ε₀ (θ.1.2 l) (y l)
      + layerScale (θ.1.2 l) (scales u l.castSucc, scales u l.succ) = 0 :=
    congrFun (congrArg (·.1.2) hv) l
  have hs : ∀ l, scales u l = 0 := fun l => by
    induction l using Fin.induction with
    | zero => exact h1.2
    | succ l ih =>
      have h3 := h2 l
      rw [ih] at h3
      exact (h _ _ (hθ.layers l) _ _ h3).2
  obtain rfl : x = 0 := h1.1
  obtain rfl : y = 0 := funext fun l => by
    have h3 := h2 l
    rw [hs] at h3
    exact (h _ _ (hθ.layers l) _ _ h3).1
  obtain rfl : u = 0 := funext fun l => by simpa [scales] using hs l.castSucc
  let j : ω := Classical.arbitrary ω
  let k : κ := Classical.arbitrary κ
  obtain rfl : p = 0 := funext fun i => congrFun (congrFun (congrArg (·.2.1.1) hv) i) j
  obtain rfl : q = 0 := by
    have h3 : q - ((0 : φ → ℝ) ᵥ* of fun i => θ.2.1.1 (.inl i)) j = 0 :=
      congrFun (congrArg (·.2.1.2.1) hv) j
    simpa using h3
  obtain rfl : w = 0 := funext fun i =>
    (mul_eq_zero.1 (congrFun (congrArg (·.2.1.2.2.1) hv) i)).resolve_right (hθ.γ i)
  obtain rfl : ρ = 0 := funext fun i => by
    have h3 : ρ i + -0 * θ.2.2.1 i k = 0 := congrFun (congrFun (congrArg (·.2.2.1) hv) i) k
    simpa using h3
  obtain rfl : σ = 0 := congrFun (congrArg (·.2.2.2) hv) k
  rfl

/-- The dimension of a space of moves, where the first layer has `A` and the others `B l`. -/
private theorem finrank_moves (A : Type) (B : Fin m → Type) [AddCommGroup A] [Module ℝ A]
    [FiniteDimensional ℝ A] [∀ l, AddCommGroup (B l)] [∀ l, Module ℝ (B l)]
    [∀ l, FiniteDimensional ℝ (B l)] :
    Module.finrank ℝ ((A × ∀ l, B l) × (Fin m → H × c → ℝ) × ((φ ⊕ H × c → ℝ) × ℝ × (ω → ℝ)) ×
      ((ω → ℝ) × ℝ)) = Module.finrank ℝ A + ∑ l, Module.finrank ℝ (B l)
        + (m * (Fintype.card H * Fintype.card c) + (Fintype.card φ
          + Fintype.card H * Fintype.card c + 1 + Fintype.card ω) + (Fintype.card ω + 1)) := by
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring

omit [Fintype τ] [Fintype κ] in
/-- The number of moves is at least the number of the paper. -/
private theorem xfraudCount_le [Nonempty c] (ε₀ : ε) (θ : XfraudParams φ τ ε H c ω κ m) :
    xfraudCount (Fintype.card φ) (Fintype.card ε) m (Fintype.card H) (Fintype.card c)
      (Fintype.card ω) ≤ Module.finrank ℝ (NetMoves ε₀ θ) := by
  have h1 := layerCount_le ε₀ θ.1.1
  have h2 : m * layerCount (Fintype.card (H × c)) (Fintype.card ε) (Fintype.card H) (Fintype.card c)
      ≤ ∑ l, Module.finrank ℝ (LayerFree ε₀ (θ.1.2 l)) := by
    have := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => layerCount_le ε₀ (θ.1.2 l)
    simpa using this
  have h3 (x : ℕ) : x - x - Fintype.card H = 0 := by omega
  rw [finrank_moves]
  simp only [layerCount, Fintype.card_prod, h3, mul_zero, add_zero] at h1 h2
  generalize ∑ l, Module.finrank ℝ (LayerFree ε₀ (θ.1.2 l)) = d₂ at h2 ⊢
  generalize Module.finrank ℝ (LayerFree ε₀ θ.1.1) = d₁ at h1 ⊢
  refine le_trans (le_of_eq ?_) (Nat.add_le_add_right (Nat.add_le_add h1 h2) _)
  rw [xfraudCount]
  ring

omit [Fintype τ] [Fintype ε] [Fintype a] in
/-- A layer that is a part of the weights is regular at almost all weights. -/
private theorem ae_regular [Nonempty c] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasureSpace P] [HaarVolume P] (L : P →ₗ[ℝ] XfraudLayer τ ε a H c)
    (hL : ∃ θ, L θ = 1) : ∀ᵐ θ : P, Regular (L θ) := by
  obtain ⟨θ₁, h₁⟩ := hL
  let i : c := Classical.arbitrary c
  have h (l : XfraudLayer τ ε a H c →ₗ[ℝ] ℝ) (hl : l 1 = 1) : ∀ᵐ θ : P, l (L θ) ≠ 0 :=
    ae_volume_apply_ne_zero (l ∘ₗ L) (p₀ := θ₁) (by simp [h₁, hl])
  have h2 : ∀ᵐ θ : P, ∀ j, ((L θ).2.2.1 j).2 i ≠ 0 := ae_all_iff.2 fun j =>
    h (.proj i ∘ₗ .snd ℝ _ _ ∘ₗ .proj j ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _) rfl
  have h3 : ∀ᵐ θ : P, ∀ j, ((L θ).2.2.2.1 j).2 i ≠ 0 := ae_all_iff.2 fun j =>
    h (.proj i ∘ₗ .snd ℝ _ _ ∘ₗ .proj j ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _) rfl
  have h4 : ∀ᵐ θ : P, ∀ j, (L θ).2.2.2.2.2.1 j ≠ 0 := ae_all_iff.2 fun j =>
    h (.proj j ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ
      .snd ℝ _ _) rfl
  filter_upwards [h2, h3, h4] with θ h2 h3 h4
  exact ⟨fun j h => h2 j (congrFun h i), fun j h => h3 j (congrFun h i), h4⟩

/-! ### The theorem -/

/-- **Theorem 2 for xFraud:** a lower bound for the number of redundant parameters, for almost all
weights. -/
theorem ae_funDim_xfraud [Nonempty τ] [Nonempty ε] [Nonempty H] [Nonempty c] [Nonempty ω]
    [Nonempty κ] (δ : ℝ) :
    ∀ᵐ θ : XfraudParams φ τ ε H c ω κ m, funDim (xfraud δ) θ
      + xfraudCount (Fintype.card φ) (Fintype.card ε) m (Fintype.card H) (Fintype.card c)
        (Fintype.card ω)
        ≤ Module.finrank ℝ (XfraudParams φ τ ε H c ω κ m) := by
  let P := XfraudParams φ τ ε H c ω κ m
  have h₀ : ∀ᵐ θ : P, Regular θ.1.1 := ae_regular (P := P) (.fst ℝ _ _ ∘ₗ .fst ℝ _ _) ⟨1, rfl⟩
  have h₁ : ∀ᵐ θ : P, ∀ l, Regular (θ.1.2 l) := ae_all_iff.2 fun l =>
    ae_regular (P := P) (.proj l ∘ₗ .snd ℝ _ _ ∘ₗ .fst ℝ _ _) ⟨1, rfl⟩
  have h₂ : ∀ᵐ θ : P, ∀ i, θ.2.1.2.2.1 i ≠ 0 := ae_all_iff.2 fun i =>
    ae_volume_apply_ne_zero (P := P) (.proj i ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ
      .fst ℝ _ _ ∘ₗ .snd ℝ _ _) (p₀ := 1) one_ne_zero
  let ε₀ : ε := Classical.arbitrary ε
  filter_upwards [h₀, h₁, h₂] with θ h₀ h₁ h₂
  have hθ : NetRegular θ := ⟨h₀, h₁, h₂⟩
  refine (Nat.add_le_add_left (xfraudCount_le ε₀ θ) _).trans ?_
  exact funDim_add_le_of_injective (netVel ε₀ θ) (netVel_injective ε₀ hθ) fun v =>
    mem_invisible_of_curve (netMove ε₀ θ v) (by simp [netMove, layerMove_zero])
      (hasDerivAt_netMove ε₀ hθ v) (xfraud_netMove δ ε₀ hθ v)

/-- xFraud with the published sizes has `3,376,722` parameters, of which at least `1,958,296` are
redundant. -/
theorem xfraud_numbers (δ : ℝ) :
    Module.finrank ℝ
      (XfraudParams (Fin 480) (Fin 5) (Fin 9) (Fin 8) (Fin 50) (Fin 400) (Fin 2) 5) = 3376722 ∧
    ∀ᵐ θ : XfraudParams (Fin 480) (Fin 5) (Fin 9) (Fin 8) (Fin 50) (Fin 400) (Fin 2) 5,
      1958296 ≤ redundant (xfraud δ) θ := by
  have h0 : Module.finrank ℝ
      (XfraudParams (Fin 480) (Fin 5) (Fin 9) (Fin 8) (Fin 50) (Fin 400) (Fin 2) 5) = 3376722 := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype]
  refine ⟨h0, (ae_funDim_xfraud δ).mono fun θ h => ?_⟩
  simp only [Fintype.card_fin, xfraudCount] at h
  rw [redundant]
  omega

end GraphNets
