import GraphNets.General.Graphs
import GraphNets.General.Blocks
import GraphNets.General.Fold
import GraphNets.General.Moves
import GraphNets.General.Volume

/-!
# Theorem 1 for MPNN

Paper, Appendix A: "Two networks with `L` layers of `e` ReLU units turn the type and the length of
an edge into matrices `A_vw, B_vw`. A node receives `m_v = ∑_w [h_w A_vw, h_w B_vw] + b`, and a
gated unit updates its state, `z = σ(m_v W_z + h_v V_z)`, `r = σ(m_v W_r + h_v V_r)`,
`h_v ← (1 - z) ∘ h_v + z ∘ tanh(m_v W_h + (r ∘ h_v) V_h)`. Only `W_z`, `W_r` and `W_h` read `m_v`."

Here `L = m + 1`. The public code computes the input of its last two layers from the final states
with an attention network. These parameters `Q` are not reduced, so this part is an arbitrary
function `readout` of them, and the theorem holds for each.

* `mpnn`: this network.
* `ae_funDim_mpnn`: for almost all weights at least `2 d² + 2 L e + h` parameters are redundant.
* `mpnn_molecules`: the numbers for the sizes of the public code, `5,600` of `359,106`.
-/

-- the spaces of the parameters are products of many parts
set_option synthInstance.maxSize 2000

namespace GraphNets

open Matrix MeasureTheory

variable {ε e d ρ r κ Q : Type} {m : ℕ} [Fintype ε] [Fintype e] [Fintype d] [Fintype ρ] [Fintype r]
  [Fintype κ]

/-- **A molecule as a graph with features at its edges.** The code pads the features of an atom with
zeros, which gives its first state. The two networks get the features `inEdge` and `outEdge` of an
edge in the two directions. -/
structure EdgeGraph (ε d : Type) where
  n : ℕ
  neighbors : Fin n → Finset (Fin n)
  inEdge : Fin n → Fin n → ε → ℝ
  outEdge : Fin n → Fin n → ε → ℝ
  start : Fin n → d → ℝ

/-- The parameters of a network that turns the features of an edge into a matrix. -/
abbrev EdgeNetParams (ε e d : Type) (m : ℕ) : Type :=
  ((ε → e → ℝ) × (e → ℝ)) × (Fin m → (e → e → ℝ) × (e → ℝ)) × ((e → d × d → ℝ) × (d × d → ℝ))

/-- The matrix of an edge: `m + 1` layers of ReLU units, and a last matrix. -/
noncomputable def edgeNet (θ : EdgeNetParams ε e d m) (x : ε → ℝ) : Matrix d d ℝ :=
  let s := Fin.foldl m (fun s l => reluRow (s ᵥ* of (θ.2.1 l).1 + (θ.2.1 l).2))
    (reluRow (x ᵥ* of θ.1.1 + θ.1.2))
  of fun i j => (s ᵥ* of θ.2.2.1 + θ.2.2.2) (i, j)

/-- The parameters `(W_z, W_r, W_h, V_z, V_r, V_h)` of the gated unit. -/
abbrev GruParams (d : Type) : Type :=
  (d ⊕ d → d → ℝ) × (d ⊕ d → d → ℝ) × (d ⊕ d → d → ℝ) ×
    (d → d → ℝ) × (d → d → ℝ) × (d → d → ℝ)

/-- **The gated unit** that updates the state `h` with the message `a`. -/
noncomputable def gru : GruParams d → (d ⊕ d → ℝ) → (d → ℝ) → d → ℝ
  | (Wz, Wr, Wh, Vz, Vr, Vh), a, h =>
    let z : d → ℝ := fun i => Real.sigmoid ((a ᵥ* of Wz + h ᵥ* of Vz) i)
    let r : d → ℝ := fun i => Real.sigmoid ((a ᵥ* of Wr + h ᵥ* of Vr) i)
    fun i => (1 - z i) * h i + z i * Real.tanh ((a ᵥ* of Wh + (fun j => r j * h j) ᵥ* of Vh) i)

/-- The parameters of MPNN: the two networks for the edges, the bias `b`, the gated unit, those of
the readout that are not reduced, and the last two layers. -/
abbrev MpnnParams (ε e d ρ r κ Q : Type) (m : ℕ) : Type :=
  (EdgeNetParams ε e d m × EdgeNetParams ε e d m) × (d ⊕ d → ℝ) × GruParams d × Q ×
    ((ρ → r → ℝ) × (r → ℝ) × (r → κ → ℝ) × (κ → ℝ))

/-- The states after `T` rounds of messages with the same weights. -/
noncomputable def mpnnStates (θ : MpnnParams ε e d ρ r κ Q m) (G : EdgeGraph ε d) :
    ℕ → Fin G.n → d → ℝ
  | 0 => G.start
  | T + 1 => fun v =>
    let h := mpnnStates θ G T
    gru θ.2.2.1 (∑ w ∈ G.neighbors v, Sum.elim (h w ᵥ* edgeNet θ.1.1 (G.inEdge v w))
      (h w ᵥ* edgeNet θ.1.2 (G.outEdge v w)) + θ.2.1) (h v)

/-- **MPNN** with `T` rounds of messages. -/
noncomputable def mpnn (readout : Q → (G : EdgeGraph ε d) → (Fin G.n → d → ℝ) → ρ → ℝ) (T : ℕ)
    (θ : MpnnParams ε e d ρ r κ Q m) (G : EdgeGraph ε d) : κ → ℝ :=
  let (q, (R, c, R', c')) := θ.2.2.2
  reluRow (readout q G (mpnnStates θ G T) ᵥ* of R + c) ᵥ* of R' + c'

/-! ### The units of one layer -/

section

variable {a b : Type} [Fintype a] [Fintype b]

/-- The units `u` of a layer are multiplied by `exp (t u)`. The states that it reads are multiplied
by `exp (t r)`, and its matrix takes this up. -/
private noncomputable def unitMove (p : (a → b → ℝ) × (b → ℝ)) (r : a → ℝ) (u : b → ℝ) (t : ℝ) :
    (a → b → ℝ) × (b → ℝ) :=
  (fun i j => Real.exp (t * (u j - r i)) * p.1 i j, fun j => Real.exp (t * u j) * p.2 j)

/-- The velocity of this move. -/
private def unitVel (p : (a → b → ℝ) × (b → ℝ)) :
    (a → ℝ) × (b → ℝ) →ₗ[ℝ] (a → b → ℝ) × (b → ℝ) where
  toFun v := (fun i j => (v.2 j - v.1 i) * p.1 i j, fun j => v.2 j * p.2 j)
  map_add' v w := by ext <;> simp <;> ring
  map_smul' c v := by ext <;> simp <;> ring

/-- This is the velocity of the units. -/
private theorem hasDerivAt_unitMove (p : (a → b → ℝ) × (b → ℝ)) (r : a → ℝ) (u : b → ℝ) :
    HasDerivAt (unitMove p r u) (unitVel p (r, u)) 0 :=
  .prodMk (hasDerivAt_pi.2 fun _ => hasDerivAt_pi.2 fun _ => (hasDerivAt_exp_mul _).mul_const _)
    (hasDerivAt_pi.2 fun _ => (hasDerivAt_exp_mul _).mul_const _)

omit [Fintype b] in
/-- The move multiplies the units by `exp (t u)`. -/
private theorem reluRow_unitMove (p : (a → b → ℝ) × (b → ℝ)) (r : a → ℝ) (u : b → ℝ) (t : ℝ)
    (s : a → ℝ) : reluRow ((fun i => Real.exp (t * r i) * s i) ᵥ* of (unitMove p r u t).1
      + (unitMove p r u t).2) = fun j => Real.exp (t * u j) * reluRow (s ᵥ* of p.1 + p.2) j := by
  rw [← reluRow_mul fun j => Real.exp_pos _]
  congr 1
  funext j
  simp only [unitMove, Pi.add_apply, vecMul, dotProduct, of_apply, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_sub, Real.exp_sub]
  field_simp

omit [Fintype a] [Fintype b] in
/-- If the states that a layer reads keep their scale, and no unit has the weight zero for the
input `i`, different moves have different velocities. -/
private theorem eq_zero_of_unitVel {p : (a → b → ℝ) × (b → ℝ)} {i : a} (hp : ∀ j, p.1 i j ≠ 0)
    {u : b → ℝ} (h : unitVel p (0, u) = 0) : u = 0 := funext fun j => by
  simpa [unitVel, hp j] using congrFun (congrFun (congrArg Prod.fst h) i) j

end

/-! ### The moves of one network for the edges -/

/-- A row with `d × d` numbers is a matrix. This is its product with `G`. -/
private def act (G : Matrix d d ℝ) (w : d × d → ℝ) (p : d × d) : ℝ := ∑ c, w (p.1, c) * G c p.2

/-- The moves of a network for the edges: a scale for every unit of its layers, and a matrix for the
basis of the messages. -/
private abbrev EdgeMoves (e d : Type) (m : ℕ) : Type := (Fin (m + 1) → e → ℝ) × Matrix d d ℝ

/-- The network at the time `t`, where `G` is the change of basis. -/
private noncomputable def edgeMove (θ : EdgeNetParams ε e d m) (u : Fin (m + 1) → e → ℝ)
    (G : ℝ → Matrix d d ℝ) (t : ℝ) : EdgeNetParams ε e d m :=
  (unitMove θ.1 0 (u 0) t, fun l => unitMove (θ.2.1 l) (u l.castSucc) (u l.succ) t,
    (fun i p => Real.exp (t * -u (Fin.last m) i) * act (G t) (θ.2.2.1 i) p,
      act (G t) θ.2.2.2))

/-- The velocity of these moves. -/
private noncomputable def edgeVel (θ : EdgeNetParams ε e d m) :
    EdgeMoves e d m →ₗ[ℝ] EdgeNetParams ε e d m where
  toFun v := (unitVel θ.1 (0, v.1 0), fun l => unitVel (θ.2.1 l) (v.1 l.castSucc, v.1 l.succ),
    (fun i p => -v.1 (Fin.last m) i * θ.2.2.1 i p + act v.2 (θ.2.2.1 i) p, act v.2 θ.2.2.2))
  map_add' v w := by
    refine Prod.ext ?_ (Prod.ext (funext fun l => map_add (unitVel _) (_, _) (_, _)) ?_)
    · simpa using map_add (unitVel θ.1) (0, v.1 0) (0, w.1 0)
    · ext <;> simp [act, mul_add, Finset.sum_add_distrib]; ring
  map_smul' c v := by
    refine Prod.ext ?_ (Prod.ext (funext fun l => map_smul (unitVel _) _ (_, _)) ?_)
    · simpa using map_smul (unitVel θ.1) c (0, v.1 0)
    · ext <;> simp [act, mul_add, Finset.mul_sum, mul_left_comm, mul_assoc]

/-- The moves of a network for the edges change the basis of the matrices that it writes. -/
private theorem edgeNet_edgeMove (θ : EdgeNetParams ε e d m) (u : Fin (m + 1) → e → ℝ)
    (G : ℝ → Matrix d d ℝ) (t : ℝ) (x : ε → ℝ) :
    edgeNet (edgeMove θ u G t) x = edgeNet θ x * G t := by
  have h := foldl_rel (fun l (s s' : e → ℝ) => s = fun i => Real.exp (t * u l i) * s' i)
    (f := fun s l => reluRow (s ᵥ* of ((edgeMove θ u G t).2.1 l).1 + ((edgeMove θ u G t).2.1 l).2))
    (g := fun s l => reluRow (s ᵥ* of (θ.2.1 l).1 + (θ.2.1 l).2))
    (x := reluRow (x ᵥ* of (edgeMove θ u G t).1.1 + (edgeMove θ u G t).1.2))
    (y := reluRow (x ᵥ* of θ.1.1 + θ.1.2)) ?_ ?_
  · ext i j
    simp only [edgeNet, h, Matrix.mul_apply, of_apply]
    generalize Fin.foldl m _ _ = s
    simp only [edgeMove, act, Pi.add_apply, vecMul, dotProduct, of_apply, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_neg, Real.exp_neg]
    field_simp
  · have h0 := reluRow_unitMove θ.1 0 (u 0) t x
    simp only [Pi.zero_apply, mul_zero, Real.exp_zero, one_mul] at h0
    exact h0
  · rintro l _ s rfl
    exact reluRow_unitMove (θ.2.1 l) (u l.castSucc) (u l.succ) t s

/-- The velocity of the moves of a network for the edges. -/
private theorem hasDerivAt_edgeMove [DecidableEq d] (θ : EdgeNetParams ε e d m)
    (u : Fin (m + 1) → e → ℝ) {G G' : ℝ → Matrix d d ℝ} {K : Matrix d d ℝ}
    (hG : BasisCurve G G' K) : HasDerivAt (edgeMove θ u G) (edgeVel θ (u, K)) 0 := by
  have h : ∀ (w : d × d → ℝ) p, HasDerivAt (fun t => act (G t) w p) (act K w p) 0 := fun w p =>
    HasDerivAt.fun_sum fun c _ => (hG.hasDerivAt c p.2).const_mul _
  refine (hasDerivAt_unitMove _ _ _).prodMk (.prodMk
    (hasDerivAt_pi.2 fun l => hasDerivAt_unitMove _ _ _) (.prodMk ?_ (hasDerivAt_pi.2 (h _))))
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun p => ?_
  have h0 : act (G 0) (θ.2.2.1 i) p = θ.2.2.1 i p := by simp [act, hG.zero, Matrix.one_apply]
  simpa [h0] using (hasDerivAt_exp_mul (-u (Fin.last m) i)).fun_mul (h (θ.2.2.1 i) p)

omit [Fintype ε] [Fintype e] in
/-- The moves start at the weights of the network. -/
private theorem edgeMove_zero [DecidableEq d] (θ : EdgeNetParams ε e d m) (u : Fin (m + 1) → e → ℝ)
    {G : ℝ → Matrix d d ℝ} (hG : G 0 = 1) : edgeMove θ u G 0 = θ := by
  have h : ∀ w : d × d → ℝ, act 1 w = w := fun w => funext fun p => by
    simp [act, Matrix.one_apply]
  simp [edgeMove, unitMove, hG, h]

omit [Fintype ε] [Fintype e] in
/-- Different moves of the units have different velocities, if no unit has the weight zero for the
inputs `i` and `i'` of the layers. -/
private theorem eq_zero_of_edgeVel {θ : EdgeNetParams ε e d m} {i : ε} {i' : e}
    (h₀ : ∀ j, θ.1.1 i j ≠ 0) (h₁ : ∀ l j, (θ.2.1 l).1 i' j ≠ 0) {v : EdgeMoves e d m}
    (hv : edgeVel θ v = 0) : v.1 = 0 := funext fun l => by
  induction l using Fin.induction with
  | zero => exact eq_zero_of_unitVel h₀ (congrArg Prod.fst hv)
  | succ l ih =>
    have h : unitVel (θ.2.1 l) (v.1 l.castSucc, v.1 l.succ) = 0 :=
      congrFun (congrArg (fun q => q.2.1) hv) l
    rw [ih] at h
    exact eq_zero_of_unitVel (h₁ l) h

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-! ### The moves of the last two layers -/

/-- The parameters `(R, c, R', c')` of the last two layers. -/
private abbrev OutParams (ρ r κ : Type) : Type := (ρ → r → ℝ) × (r → ℝ) × (r → κ → ℝ) × (κ → ℝ)

/-- The units in front of the output are multiplied by `exp (t u)`. -/
private noncomputable def outMove (p : OutParams ρ r κ) (u : r → ℝ) (t : ℝ) : OutParams ρ r κ :=
  ((unitMove (p.1, p.2.1) 0 u t).1, (unitMove (p.1, p.2.1) 0 u t).2,
    fun i k => Real.exp (t * -u i) * p.2.2.1 i k, p.2.2.2)

/-- The velocity of this move. -/
private def outVel (p : OutParams ρ r κ) : (r → ℝ) →ₗ[ℝ] OutParams ρ r κ where
  toFun u := ((unitVel (p.1, p.2.1) (0, u)).1, (unitVel (p.1, p.2.1) (0, u)).2,
    fun i k => -u i * p.2.2.1 i k, 0)
  map_add' v w := by ext <;> simp [unitVel] <;> ring
  map_smul' c v := by ext <;> simp [unitVel] <;> ring

/-- This is the velocity of the last two layers. -/
private theorem hasDerivAt_outMove (p : OutParams ρ r κ) (u : r → ℝ) :
    HasDerivAt (outMove p u) (outVel p u) 0 :=
  .prodMk (hasDerivAt_pi.2 fun _ => hasDerivAt_pi.2 fun _ => (hasDerivAt_exp_mul _).mul_const _)
    (.prodMk (hasDerivAt_pi.2 fun _ => (hasDerivAt_exp_mul _).mul_const _)
      (.prodMk (hasDerivAt_pi.2 fun _ => hasDerivAt_pi.2 fun _ =>
        (hasDerivAt_exp_mul _).mul_const _) (hasDerivAt_const _ _)))

/-- The last two layers. -/
private noncomputable def outMap (p : OutParams ρ r κ) (s : ρ → ℝ) : κ → ℝ :=
  reluRow (s ᵥ* of p.1 + p.2.1) ᵥ* of p.2.2.1 + p.2.2.2

omit [Fintype κ] in
/-- The last two layers keep their outputs. -/
private theorem outMap_outMove (p : OutParams ρ r κ) (u : r → ℝ) (t : ℝ) (s : ρ → ℝ) :
    outMap (outMove p u t) s = outMap p s := by
  have h := reluRow_unitMove (p.1, p.2.1) 0 u t s
  simp only [Pi.zero_apply, mul_zero, Real.exp_zero, one_mul] at h
  rw [outMap, outMap,
    ← vecMul_inv_mul_row (fun i => Real.exp_pos (t * u i)) (reluRow (s ᵥ* of p.1 + p.2.1))]
  refine congrArg (· + p.2.2.2) (congrArg₂ _ h ?_)
  simp only [outMove, mul_neg, Real.exp_neg]

/-! ### The moves of MPNN -/

/-- **The moves of MPNN:** those of the two networks for the edges, and a scale for every unit in
front of the output. -/
private abbrev MpnnMoves (e d r : Type) (m : ℕ) : Type :=
  (EdgeMoves e d m × EdgeMoves e d m) × (r → ℝ)

/-- The gated unit, if the matrices that read the message are multiplied by `H` from the left. -/
private def gruMove (p : GruParams d) (H : Matrix (d ⊕ d) (d ⊕ d) ℝ) : GruParams d :=
  (fun i j => (H * of p.1) i j, fun i j => (H * of p.2.1) i j, fun i j => (H * of p.2.2.1) i j,
    p.2.2.2)

/-- The gated unit does not change, if the message changes accordingly. -/
private theorem gru_gruMove (p : GruParams d) {D H : Matrix (d ⊕ d) (d ⊕ d) ℝ}
    (h : ∀ (s : d ⊕ d → ℝ) (A : Matrix (d ⊕ d) d ℝ), (s ᵥ* D) ᵥ* (H * A) = s ᵥ* A)
    (s : d ⊕ d → ℝ) (x : d → ℝ) : gru (gruMove p H) (s ᵥ* D) x = gru p s x := by
  have h' : ∀ A : d ⊕ d → d → ℝ, (s ᵥ* D) ᵥ* of (fun i j => (H * of A) i j) = s ᵥ* of A :=
    fun A => h s (of A)
  simp only [gruMove, gru, h']

/-- The velocity of the gated unit, if `K` is the velocity of the message. -/
private def gruVel (p : GruParams d) (K : Matrix (d ⊕ d) (d ⊕ d) ℝ) : GruParams d :=
  (fun i j => (-K * of p.1) i j, fun i j => (-K * of p.2.1) i j,
    fun i j => (-K * of p.2.2.1) i j, 0)

/-- This is the velocity of the gated unit. -/
private theorem hasDerivAt_gruMove [DecidableEq d] (p : GruParams d)
    {D H : ℝ → Matrix (d ⊕ d) (d ⊕ d) ℝ} {K : Matrix (d ⊕ d) (d ⊕ d) ℝ} (h : BasisCurve D H K) :
    HasDerivAt (fun t => gruMove p (H t)) (gruVel p K) 0 :=
  (h.hasDerivAt_read _).prodMk ((h.hasDerivAt_read _).prodMk
    ((h.hasDerivAt_read _).prodMk (hasDerivAt_const _ _)))

/-- MPNN at the time `t`. The messages get the change of basis `G₁, G₂`, and the matrices `W_z`,
`W_r` and `W_h`, which read them, get its inverse `H`. -/
private noncomputable def mpnnMove (θ : MpnnParams ε e d ρ r κ Q m) (v : MpnnMoves e d r m)
    (G₁ G₂ : ℝ → Matrix d d ℝ) (H : ℝ → Matrix (d ⊕ d) (d ⊕ d) ℝ) (t : ℝ) :
    MpnnParams ε e d ρ r κ Q m :=
  ((edgeMove θ.1.1 v.1.1.1 G₁ t, edgeMove θ.1.2 v.1.2.1 G₂ t),
    θ.2.1 ᵥ* fromBlocks (G₁ t) 0 0 (G₂ t),
    gruMove θ.2.2.1 (H t), θ.2.2.2.1, outMove θ.2.2.2.2 v.2 t)

/-- The velocity of the messages. -/
private def messageVel (v : MpnnMoves e d r m) : Matrix (d ⊕ d) (d ⊕ d) ℝ :=
  fromBlocks v.1.1.2 0 0 v.1.2.2

/-- The velocity of these moves. -/
private noncomputable def mpnnVel (θ : MpnnParams ε e d ρ r κ Q m) :
    MpnnMoves e d r m →ₗ[ℝ] MpnnParams ε e d ρ r κ Q m where
  toFun v := ((edgeVel θ.1.1 v.1.1, edgeVel θ.1.2 v.1.2), θ.2.1 ᵥ* messageVel v,
    gruVel θ.2.2.1 (messageVel v), 0, outVel θ.2.2.2.2 v.2)
  map_add' v w := by
    have h : messageVel (v + w) = messageVel v + messageVel w := by
      simp [messageVel, fromBlocks_add]
    refine Prod.ext (Prod.ext (map_add _ _ _) (map_add _ _ _)) (Prod.ext ?_ (Prod.ext ?_
      (Prod.ext (add_zero 0).symm (map_add _ _ _))))
    · rw [h, vecMul_add]
      rfl
    · simp only [gruVel, h, neg_add, Matrix.add_mul]
      ext <;> simp
  map_smul' c v := by
    have h : messageVel (c • v) = c • messageVel v := by
      simp [messageVel, fromBlocks_smul]
    refine Prod.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _)) (Prod.ext ?_ (Prod.ext ?_
      (Prod.ext (smul_zero c).symm (map_smul _ _ _))))
    · rw [h, vecMul_smul]
      rfl
    · simp only [gruVel, h, ← smul_neg, Matrix.smul_mul]
      ext <;> simp

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [Fintype ρ] [Fintype r]
  [Fintype κ] in
/-- The moves keep the states of all nodes after every round of messages. -/
private theorem mpnnStates_mpnnMove (θ : MpnnParams ε e d ρ r κ Q m) (v : MpnnMoves e d r m)
    (G₁ G₂ : ℝ → Matrix d d ℝ) (H : ℝ → Matrix (d ⊕ d) (d ⊕ d) ℝ) (t : ℝ)
    (hH : ∀ (s : d ⊕ d → ℝ) (A : Matrix (d ⊕ d) d ℝ),
      (s ᵥ* fromBlocks (G₁ t) 0 0 (G₂ t)) ᵥ* (H t * A) = s ᵥ* A) (G : EdgeGraph ε d) (T : ℕ) :
    mpnnStates (mpnnMove θ v G₁ G₂ H t) G T = mpnnStates θ G T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    funext w
    simp only [mpnnStates, ih]
    rw [← gru_gruMove θ.2.2.1 hH, add_vecMul, sum_vecMul]
    simp [vecMul_fromBlocks, mpnnMove, edgeNet_edgeMove]

omit [FiniteDimensional ℝ Q] in
/-- The velocity of the moves of MPNN. -/
private theorem hasDerivAt_mpnnMove [DecidableEq d] (θ : MpnnParams ε e d ρ r κ Q m)
    (v : MpnnMoves e d r m) {G₁ H₁ G₂ H₂ : ℝ → Matrix d d ℝ} (h₁ : BasisCurve G₁ H₁ v.1.1.2)
    (h₂ : BasisCurve G₂ H₂ v.1.2.2) :
    HasDerivAt (mpnnMove θ v G₁ G₂ fun t => fromBlocks (H₁ t) 0 0 (H₂ t)) (mpnnVel θ v) 0 := by
  have h := h₁.blocks h₂
  have he := (hasDerivAt_edgeMove θ.1.1 v.1.1.1 h₁).prodMk (hasDerivAt_edgeMove θ.1.2 v.1.2.1 h₂)
  have hg := (h.hasDerivAt_bias θ.2.1).prodMk ((hasDerivAt_gruMove θ.2.2.1 h).prodMk
    ((hasDerivAt_const (0 : ℝ) θ.2.2.2.1).prodMk (hasDerivAt_outMove θ.2.2.2.2 v.2)))
  exact he.prodMk hg

omit [FiniteDimensional ℝ Q] in
/-- **The velocities of the moves are invisible.** -/
private theorem mpnnVel_mem [DecidableEq d]
    (readout : Q → (G : EdgeGraph ε d) → (Fin G.n → d → ℝ) → ρ → ℝ) (T : ℕ)
    (θ : MpnnParams ε e d ρ r κ Q m) (v : MpnnMoves e d r m) :
    mpnnVel θ v ∈ invisible (mpnn readout T) θ := by
  obtain ⟨G₁, H₁, h₁⟩ := exists_basisCurve v.1.1.2
  obtain ⟨G₂, H₂, h₂⟩ := exists_basisCurve v.1.2.2
  refine mem_invisible_of_curve _ ?_ (hasDerivAt_mpnnMove θ v h₁ h₂) (.of_forall fun t G => ?_)
  · simp [mpnnMove, edgeMove_zero, gruMove, outMove, unitMove, h₁.zero, h₁.zero', h₂.zero,
      h₂.zero']
  · have h : ∀ θ : MpnnParams ε e d ρ r κ Q m, mpnn readout T θ G
        = outMap θ.2.2.2.2 (readout θ.2.2.2.1 G (mpnnStates θ G T)) := fun _ => rfl
    have h' := mpnnStates_mpnnMove θ v G₁ G₂ (fun t => fromBlocks (H₁ t) 0 0 (H₂ t)) t
      (fun s A => (h₁.blocks h₂).vecMul_vecMul t s A) G T
    rw [h, h, h']
    exact outMap_outMove θ.2.2.2.2 v.2 t _

omit [FiniteDimensional ℝ Q] [Fintype ε] [Fintype e] [Fintype ρ] [Fintype r] [Fintype κ] in
/-- Different moves have different velocities, if the two blocks of `W_z` are invertible, and no
unit has the weight zero for one of its inputs. -/
private theorem mpnnVel_injective [DecidableEq d] {θ : MpnnParams ε e d ρ r κ Q m} {i : ε} {i' : e}
    {i'' : ρ} (h₁ : det (of fun i j => θ.2.2.1.1 (.inl i) j) ≠ 0)
    (h₂ : det (of fun i j => θ.2.2.1.1 (.inr i) j) ≠ 0) (h₃ : ∀ j, θ.1.1.1.1 i j ≠ 0)
    (h₄ : ∀ l j, (θ.1.1.2.1 l).1 i' j ≠ 0) (h₅ : ∀ j, θ.1.2.1.1 i j ≠ 0)
    (h₆ : ∀ l j, (θ.1.2.2.1 l).1 i' j ≠ 0) (h₇ : ∀ j, θ.2.2.2.2.1 i'' j ≠ 0) :
    Function.Injective (mpnnVel θ) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hz : ∀ i j, (-messageVel v * of θ.2.2.1.1) i j = 0 := fun i j =>
    congrFun (congrFun (congrArg (fun q => q.2.2.1.1) hv) i) j
  have hK₁ : v.1.1.2 = 0 := eq_zero_of_mul_eq_zero h₁ <| by
    ext i j
    simpa [messageVel, Matrix.mul_apply] using hz (.inl i) j
  have hK₂ : v.1.2.2 = 0 := eq_zero_of_mul_eq_zero h₂ <| by
    ext i j
    simpa [messageVel, Matrix.mul_apply] using hz (.inr i) j
  refine Prod.ext (Prod.ext (Prod.ext ?_ hK₁) (Prod.ext ?_ hK₂)) ?_
  · exact eq_zero_of_edgeVel h₃ h₄ (congrArg (fun q => q.1.1) hv)
  · exact eq_zero_of_edgeVel h₅ h₆ (congrArg (fun q => q.1.2) hv)
  · exact eq_zero_of_unitVel (p := (θ.2.2.2.2.1, θ.2.2.2.2.2.1)) h₇
      (congrArg (fun q => (q.2.2.2.2.1, q.2.2.2.2.2.1)) hv)

/-- **Theorem 1 for MPNN:** for almost all weights at least `2 d² + 2 L e + h` parameters are
redundant, where `L = m + 1` and `h` is the number of units in front of the output. -/
theorem ae_funDim_mpnn [MeasureSpace Q] [BorelSpace Q] [(volume : Measure Q).IsAddHaarMeasure]
    [Nonempty ε] [Nonempty e] [Nonempty ρ]
    (readout : Q → (G : EdgeGraph ε d) → (Fin G.n → d → ℝ) → ρ → ℝ) (T : ℕ) :
    ∀ᵐ θ : MpnnParams ε e d ρ r κ Q m, funDim (mpnn readout T) θ
      + (2 * Fintype.card d ^ 2 + 2 * (m + 1) * Fintype.card e + Fintype.card r)
        ≤ Module.finrank ℝ (MpnnParams ε e d ρ r κ Q m) := by
  classical
  have hQ : HaarVolume Q := by
    have := FiniteDimensional.proper_real Q
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨i⟩ := ‹Nonempty ε›
  obtain ⟨i'⟩ := ‹Nonempty e›
  obtain ⟨i''⟩ := ‹Nonempty ρ›
  let P := MpnnParams ε e d ρ r κ Q m
  -- the two blocks of `W_z`
  let L (f : d → d ⊕ d) : P →ₗ[ℝ] Matrix d d ℝ :=
    { toFun := fun θ => of fun i j => θ.2.2.1.1 (f i) j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h₁ : ∀ᵐ θ : P, (L .inl θ).det ≠ 0 := ae_volume_det_ne_zero (L .inl)
    (p₀ := (0, 0, (Sum.elim (1 : Matrix d d ℝ) 0, 0), 0)) (by
      rw [show L .inl _ = (1 : Matrix d d ℝ) from rfl, det_one]
      exact one_ne_zero)
  have h₂ : ∀ᵐ θ : P, (L .inr θ).det ≠ 0 := ae_volume_det_ne_zero (L .inr)
    (p₀ := (0, 0, (Sum.elim 0 (1 : Matrix d d ℝ), 0), 0)) (by
      rw [show L .inr _ = (1 : Matrix d d ℝ) from rfl, det_one]
      exact one_ne_zero)
  -- the weights that the units get from one input
  have h₃ : ∀ᵐ θ : P, ∀ j, θ.1.1.1.1 i j ≠ 0 := ae_all_iff.2 fun j => ae_volume_apply_ne_zero
    (P := P) (.proj j ∘ₗ .proj i ∘ₗ .fst ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .fst ℝ _ _)
    (p₀ := (1, 0)) one_ne_zero
  have h₄ : ∀ᵐ θ : P, ∀ l j, (θ.1.1.2.1 l).1 i' j ≠ 0 := ae_all_iff.2 fun l => ae_all_iff.2
    fun j => ae_volume_apply_ne_zero (P := P) (.proj j ∘ₗ .proj i' ∘ₗ .fst ℝ _ _ ∘ₗ .proj l ∘ₗ
      .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .fst ℝ _ _) (p₀ := (1, 0)) one_ne_zero
  have h₅ : ∀ᵐ θ : P, ∀ j, θ.1.2.1.1 i j ≠ 0 := ae_all_iff.2 fun j => ae_volume_apply_ne_zero
    (P := P) (.proj j ∘ₗ .proj i ∘ₗ .fst ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .fst ℝ _ _)
    (p₀ := (1, 0)) one_ne_zero
  have h₆ : ∀ᵐ θ : P, ∀ l j, (θ.1.2.2.1 l).1 i' j ≠ 0 := ae_all_iff.2 fun l => ae_all_iff.2
    fun j => ae_volume_apply_ne_zero (P := P) (.proj j ∘ₗ .proj i' ∘ₗ .fst ℝ _ _ ∘ₗ .proj l ∘ₗ
      .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .fst ℝ _ _) (p₀ := (1, 0)) one_ne_zero
  have h₇ : ∀ᵐ θ : P, ∀ j, θ.2.2.2.2.1 i'' j ≠ 0 := ae_all_iff.2 fun j => ae_volume_apply_ne_zero
    (P := P) (.proj j ∘ₗ .proj i'' ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ
      .snd ℝ _ _) (p₀ := (0, 0, 0, 0, 1)) one_ne_zero
  filter_upwards [h₁, h₂, h₃, h₄, h₅, h₆, h₇] with θ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  have h := funDim_add_le_of_injective (F := mpnn readout T) (mpnnVel θ)
    (mpnnVel_injective h₁ h₂ h₃ h₄ h₅ h₆ h₇) (mpnnVel_mem readout T θ)
  refine le_trans (le_of_eq ?_) h
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_matrix]
  ring

/-- MPNN with the sizes of the public code has `359,106` parameters, and at least `5,600` of them
are redundant: `5` features of an edge, `L = 4` layers of `e = 50` units, `d = 50`, `200` units in
front of the output, and `40,005` parameters in the part that is not reduced. -/
theorem mpnn_molecules [MeasureSpace Q] [BorelSpace Q] [(volume : Measure Q).IsAddHaarMeasure]
    (hQ : Module.finrank ℝ Q = 40005)
    (readout : Q → (G : EdgeGraph (Fin 5) (Fin 50)) → (Fin G.n → Fin 50 → ℝ) → Fin 126 → ℝ)
    (T : ℕ) :
    Module.finrank ℝ
      (MpnnParams (Fin 5) (Fin 50) (Fin 50) (Fin 126) (Fin 200) (Fin 1) Q 3) = 359106 ∧
    ∀ᵐ θ : MpnnParams (Fin 5) (Fin 50) (Fin 50) (Fin 126) (Fin 200) (Fin 1) Q 3,
      5600 ≤ redundant (mpnn readout T) θ := by
  have h0 : Module.finrank ℝ
      (MpnnParams (Fin 5) (Fin 50) (Fin 50) (Fin 126) (Fin 200) (Fin 1) Q 3) = 359106 := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype, hQ]
  refine ⟨h0, (ae_funDim_mpnn readout T).mono fun θ h => ?_⟩
  simp only [Fintype.card_fin] at h
  rw [redundant]
  omega

end GraphNets
