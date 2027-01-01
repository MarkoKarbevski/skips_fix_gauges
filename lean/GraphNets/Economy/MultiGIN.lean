import GraphNets.General.Affine
import GraphNets.General.Fold
import GraphNets.General.Heads
import GraphNets.ManyGraphs.GIN

/-!
# Theorem 2 for Multi-GIN

Paper, Appendix C: "A payment has `e = 6` features. The payment states `p⁺` and `p⁻`, for messages
along and against the payments, start as affine functions of them with `h = 66` numbers. The account
states start with `μ_v n₁ + n₀`, where `μ_v ∈ {0, 1}` marks the accounts of the payments that the
network has to classify. The code has a row for one more feature, which it normalizes to `0`. In
each of `L = 2` layers both directions compute
`g_v^± = ReLU((s_v + ∑ ReLU(s_w + p^± P^± + π^±)) A^± + a^±) B^± + b^±`,
`s_v ← ½ (s_v + ReLU(BN(½ (g_v⁺ + g_v⁻))))`,
`p^± ← p^± + ½ (ReLU([s_w, s_v, p^±] C^± + c^±) D^± + d^±)`, with a batch normalization `BN` as in
GIN. For `+` a payment goes from `w` to `v`, and for `-` from `v` to `w`. The sum runs over these
payments, and the third line uses the new account states. An output network with `m₁ = 50` and `m₂ =
25` ReLU units and a softmax for two classes reads `[ReLU(s_w), ReLU(s_v), p^±]` for each direction,
and only the one for `p⁺` is used."

Here there are `l + 2` layers, and the units in front of the output are `ω₁` and `ω₂`.

* `multiGin`: this network.
* `multiGinCount`, `ae_funDim_multiGin`: a lower bound for the number of redundant
  parameters, for almost all weights.
* `multiGin_numbers`: `55,862` of `147,228` for the settings of the public code.
-/

-- the spaces of the parameters are products of many parts
set_option synthInstance.maxSize 4000

namespace GraphNets

open Matrix MeasureTheory

variable {e h ω₁ ω₂ κ : Type} {l : ℕ} [Fintype e] [Fintype h] [Fintype ω₁] [Fintype ω₂] [Fintype κ]

/-- **Accounts and payments:** every payment goes from the account `src` to the account `dst` and
has features `x`. The number `marked v` is `1` for the accounts of the payments that the network has
to classify, and `payment` is the one whose output is asked for. -/
structure PaymentGraph (e : Type) where
  n : ℕ
  k : ℕ
  src : Fin k → Fin n
  dst : Fin k → Fin n
  x : Fin k → e → ℝ
  marked : Fin n → ℝ
  payment : Fin k

/-- The parameters `((P, π), (A, a), (B, b), (C, c), (D, d))` of one direction in a layer. -/
abbrev DirectionParams (h : Type) : Type :=
  ((h → h → ℝ) × (h → ℝ)) × ((h → h → ℝ) × (h → ℝ)) × ((h → h → ℝ) × (h → ℝ)) ×
    ((h ⊕ h ⊕ h → h → ℝ) × (h → ℝ)) × ((h → h → ℝ) × (h → ℝ))

/-- The parameters of a layer: both directions, and the gains and offsets `(γ, β)`. -/
abbrev MultiGinLayer (h : Type) : Type :=
  (DirectionParams h × DirectionParams h) × ((h → ℝ) × (h → ℝ))

/-- The parameters of an output network: `(U, u)`, `(V, v)`, `(R, r)`. -/
abbrev OutputParams (h ω₁ ω₂ κ : Type) : Type :=
  ((h ⊕ h ⊕ h → ω₁ → ℝ) × (ω₁ → ℝ)) × ((ω₁ → ω₂ → ℝ) × (ω₂ → ℝ)) × ((ω₂ → κ → ℝ) × (κ → ℝ))

/-- The states `g^±` of the accounts from the payments that go from `a` to `b`. -/
noncomputable def accountMessages {n k : ℕ} (θ : DirectionParams h) (a b : Fin k → Fin n)
    (s : Fin n → h → ℝ) (p : Fin k → h → ℝ) : Fin n → h → ℝ :=
  let ((P, π), (A, a₀), (B, b₀), _, _) := θ
  fun v => reluRow ((s v + ∑ i ∈ Finset.univ.filter fun i => b i = v,
    reluRow (s (a i) + (p i ᵥ* of P + π))) ᵥ* of A + a₀) ᵥ* of B + b₀

/-- The new states of the payments that go from `a` to `b`. -/
noncomputable def paymentUpdate {n k : ℕ} (θ : DirectionParams h) (a b : Fin k → Fin n)
    (s : Fin n → h → ℝ) (p : Fin k → h → ℝ) : Fin k → h → ℝ :=
  let (_, _, _, (C, c), (D, d)) := θ
  fun i => p i + (2 : ℝ)⁻¹ •
    (reluRow (Sum.elim (s (a i)) (Sum.elim (s (b i)) (p i)) ᵥ* of C + c) ᵥ* of D + d)

/-- **A layer of Multi-GIN** on the states of the accounts and of the payments in both directions.
-/
noncomputable def multiGinLayer (N : BnStats h) (θ : MultiGinLayer h) (G : PaymentGraph e)
    (s : (Fin G.n → h → ℝ) × (Fin G.k → h → ℝ) × (Fin G.k → h → ℝ)) :
    (Fin G.n → h → ℝ) × (Fin G.k → h → ℝ) × (Fin G.k → h → ℝ) :=
  let (x, p, q) := s
  let g := fun v => (2 : ℝ)⁻¹ • (accountMessages θ.1.1 G.src G.dst x p v
    + accountMessages θ.1.2 G.dst G.src x q v)
  let x' : Fin G.n → h → ℝ := fun v => (2 : ℝ)⁻¹ • (x v
    + reluRow fun i => (g v i - N.mean i) / N.std i * θ.2.1 i + θ.2.2 i)
  (x', paymentUpdate θ.1.1 G.src G.dst x' p, paymentUpdate θ.1.2 G.dst G.src x' q)

/-- The parameters of Multi-GIN: the rows `(n₋, n₁, n₀)` of the accounts, where `n₋` is multiplied
by `0`, the two affine maps of the features of a payment, the layers, and the two output networks.
-/
abbrev MultiGinParams (e h ω₁ ω₂ κ : Type) (l : ℕ) : Type :=
  ((h → ℝ) × (h → ℝ) × (h → ℝ)) × (((e → h → ℝ) × (h → ℝ)) × ((e → h → ℝ) × (h → ℝ))) ×
    (Fin (l + 2) → MultiGinLayer h) × (OutputParams h ω₁ ω₂ κ × OutputParams h ω₁ ω₂ κ)

/-- **Multi-GIN,** the probabilities of the classes of a payment. `N` has the stored means and
standard deviations of the batch normalizations. -/
noncomputable def multiGin (N : Fin (l + 2) → BnStats h) (θ : MultiGinParams e h ω₁ ω₂ κ l)
    (G : PaymentGraph e) : κ → ℝ :=
  let ((nz, n₁, n₀), ((E, ε), (E', ε')), L, (((U, u), (V, v), (R, r)), _)) := θ
  let s := Fin.foldl (l + 2) (fun s t => multiGinLayer (N t) (L t) G s)
    (fun v => (0 : ℝ) • nz + G.marked v • n₁ + n₀, fun i => G.x i ᵥ* of E + ε,
      fun i => G.x i ᵥ* of E' + ε')
  let z : h ⊕ h ⊕ h → ℝ := Sum.elim (reluRow (s.1 (G.src G.payment)))
    (Sum.elim (reluRow (s.1 (G.dst G.payment))) (s.2.1 G.payment))
  softmaxRow (reluRow (reluRow (z ᵥ* of U + u) ᵥ* of V + v) ᵥ* of R + r)

/-- The number of redundant parameters of Multi-GIN by the proof in the paper, for `e` features of a
payment, states with `h` numbers, `L` layers, `m₁` and `m₂` units in front of the output, and `C`
classes. The summands belong to its steps 1 to 7. -/
def multiGinCount (e h L m₁ m₂ C : ℕ) : ℕ :=
  (h + (4 * h + 2) * h + (3 * h + 1) * m₁ + (m₁ + 1) * m₂ + (m₂ + 1) * C) + 3 * h * L + h
    + ((L + 1) * h + L * h) + (2 * h ^ 2 + 4 * h * (h - e)) + h * (h - m₁)
    + (2 * h * L + h * (2 * L - 1) + (m₁ + m₂) + (m₂ + 1))

/-! ### The states and the output network

The proof has two parts. Most moves are changes of the states between the affine maps: factors for
the accounts and for all units, and a basis and shifts for the payments. They are one curve
`multiGinMove`. The others are lines, `lineVel`: weights without effect, the softmax, and changes
that nothing reads. All velocities together are linearly independent, `vel_injective`. -/

/-- The states after all layers. -/
private noncomputable def finalStates (N : Fin (l + 2) → BnStats h)
    (θ : MultiGinParams e h ω₁ ω₂ κ l) (Γ : PaymentGraph e) :
    (Fin Γ.n → h → ℝ) × (Fin Γ.k → h → ℝ) × (Fin Γ.k → h → ℝ) :=
  Fin.foldl (l + 2) (fun s j => multiGinLayer (N j) (θ.2.2.1 j) Γ s)
    (fun v => (0 : ℝ) • θ.1.1 + Γ.marked v • θ.1.2.1 + θ.1.2.2,
      fun i => Γ.x i ᵥ* of θ.2.1.1.1 + θ.2.1.1.2, fun i => Γ.x i ᵥ* of θ.2.1.2.1 + θ.2.1.2.2)

/-- The output network. -/
private noncomputable def output (θ : OutputParams h ω₁ ω₂ κ) (s s' p : h → ℝ) : κ → ℝ :=
  softmaxRow (reluRow (reluRow (Sum.elim (reluRow s) (Sum.elim (reluRow s') p) ᵥ* of θ.1.1 + θ.1.2)
    ᵥ* of θ.2.1.1 + θ.2.1.2) ᵥ* of θ.2.2.1 + θ.2.2.2)

/-- Multi-GIN is the output network after all layers. -/
private theorem multiGin_eq (N : Fin (l + 2) → BnStats h) (θ : MultiGinParams e h ω₁ ω₂ κ l)
    (Γ : PaymentGraph e) : multiGin N θ Γ = output θ.2.2.2.1
      ((finalStates N θ Γ).1 (Γ.src Γ.payment)) ((finalStates N θ Γ).1 (Γ.dst Γ.payment))
      ((finalStates N θ Γ).2.1 Γ.payment) := rfl

/-! ### The moves of one direction -/

section Moves

variable [DecidableEq h]

/-- The factors `exp (t aᵢ)` of the numbers of a state. -/
private noncomputable def factors {d : Type} [DecidableEq d] (a : d → ℝ) (t : ℝ) : Matrix d d ℝ :=
  diagonal fun i => Real.exp (t * a i)

/-- The factors are a curve of changes of basis. -/
private theorem basisCurve_factors {d : Type} [Fintype d] [DecidableEq d] (a : d → ℝ) :
    BasisCurve (factors a) (factors (-a)) (diagonal a) := BasisCurve.diagonal a

/-- The factors pass through ReLU. -/
private theorem reluRow_vecMul_factors {d : Type} [Fintype d] [DecidableEq d] (a z : d → ℝ)
    (t : ℝ) : reluRow (z ᵥ* factors a t) = reluRow z ᵥ* factors a t :=
  reluRow_vecMul_diagonal (fun _ => Real.exp_pos _) z

/-- The change of basis of a row `[s, s', p]` with the factors `A` of `s` and `s'`. -/
private def blocks (A G : Matrix h h ℝ) : Matrix (h ⊕ h ⊕ h) (h ⊕ h ⊕ h) ℝ :=
  fromBlocks A 0 0 (fromBlocks A 0 0 G)

/-- A change of the last part of a row `[s, s', p]`, or of its rows of weights. -/
private def lastPart (E : Type) [AddCommGroup E] [Module ℝ E] : (h → E) →ₗ[ℝ] (h ⊕ h ⊕ h → E) where
  toFun x := Sum.elim 0 (Sum.elim 0 x)
  map_add' x y := by
    funext i
    rcases i with i | i | i <;> simp
  map_smul' c x := by
    funext i
    rcases i with i | i | i <;> simp

omit [DecidableEq h] in
/-- The three parts of a row change by themselves. -/
private theorem elim_vecMul_blocks (A G : Matrix h h ℝ) (s s' p x : h → ℝ) (t : ℝ) :
    Sum.elim (s ᵥ* A) (Sum.elim (s' ᵥ* A) ((p + t • x) ᵥ* G))
      = (Sum.elim s (Sum.elim s' p) + t • lastPart ℝ x) ᵥ* blocks A G := by
  have e : Sum.elim s (Sum.elim s' p) + t • lastPart ℝ x
      = Sum.elim s (Sum.elim s' (p + t • x)) := by
    funext i
    rcases i with i | i | i <;> simp [lastPart]
  rw [e, blocks, vecMul_fromBlocks, vecMul_fromBlocks]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, vecMul_zero, add_zero, zero_add]

/-- **The moves of one direction.** The account states have the factors `exp (t a)`, and their units
the factors `exp (t u)`. The messages have the factors `exp (t g)` and the shift `y`. The payment
states `p` become `(p + t σ) G` before the layer and `(p + t τ) G` after it, and the units in front
of them have the factors `exp (t w)`. -/
private noncomputable def directionMove (θ : DirectionParams h) (G G' : Matrix h h ℝ)
    (a u g w σ τ y : h → ℝ) (t : ℝ) : DirectionParams h :=
  (affineMove θ.1 G' (t • σ) (factors a t) 0,
    affineMove θ.2.1 (factors (-a) t) 0 (factors u t) 0,
    affineMove θ.2.2.1 (factors (-u) t) 0 (factors g t) y,
    affineMove θ.2.2.2.1 (blocks (factors (-a) t) G') (t • lastPart ℝ σ) (factors w t) 0,
    affineMove θ.2.2.2.2 (factors (-w) t) 0 G ((t • (2 : ℝ) • (τ - σ)) ᵥ* G))

variable {n k : ℕ} (θ : DirectionParams h) {G G' : Matrix h h ℝ} (hG : G * G' = 1)
  (a u g w σ τ y : h → ℝ) (t : ℝ) (A B : Fin k → Fin n) (s : Fin n → h → ℝ) (p : Fin k → h → ℝ)
include hG

/-- The messages have the factors `exp (t g)` and the shift `y`. -/
private theorem accountMessages_directionMove (v : Fin n) :
    accountMessages (directionMove θ G G' a u g w σ τ y t) A B (fun v => s v ᵥ* factors a t)
      (fun i => (p i + t • σ) ᵥ* G) v = accountMessages θ A B s p v ᵥ* factors g t + y := by
  change reluRow ((s v ᵥ* factors a t + ∑ i ∈ Finset.univ.filter fun i => B i = v,
    reluRow (s (A i) ᵥ* factors a t + (((p i + t • σ) ᵥ* G)
      ᵥ* of (affineMove θ.1 G' (t • σ) (factors a t) 0).1
        + (affineMove θ.1 G' (t • σ) (factors a t) 0).2)))
    ᵥ* of (affineMove θ.2.1 (factors (-a) t) 0 (factors u t) 0).1
      + (affineMove θ.2.1 (factors (-a) t) 0 (factors u t) 0).2)
    ᵥ* of (affineMove θ.2.2.1 (factors (-u) t) 0 (factors g t) y).1
      + (affineMove θ.2.2.1 (factors (-u) t) 0 (factors g t) y).2 = _
  simp only [affineMove_apply _ hG, add_zero, ← add_vecMul, reluRow_vecMul_factors,
    ← sum_vecMul, affineMove_apply_zero _ ((basisCurve_factors _).mul_eq_one t)]
  rfl

/-- The new payment states have the shift `t τ` and the basis `G`. -/
private theorem paymentUpdate_directionMove (i : Fin k) :
    paymentUpdate (directionMove θ G G' a u g w σ τ y t) A B (fun v => s v ᵥ* factors a t)
      (fun i => (p i + t • σ) ᵥ* G) i = (paymentUpdate θ A B s p i + t • τ) ᵥ* G := by
  have hb : blocks (factors a t) G * blocks (factors (-a) t) G' = 1 := by
    simp [blocks, fromBlocks_multiply, hG, (basisCurve_factors a).mul_eq_one]
  change (p i + t • σ) ᵥ* G + (2 : ℝ)⁻¹ • (reluRow (Sum.elim (s (A i) ᵥ* factors a t)
    (Sum.elim (s (B i) ᵥ* factors a t) ((p i + t • σ) ᵥ* G))
      ᵥ* of (affineMove θ.2.2.2.1 (blocks (factors (-a) t) G') (t • lastPart ℝ σ) (factors w t) 0).1
        + (affineMove θ.2.2.2.1 (blocks (factors (-a) t) G') (t • lastPart ℝ σ) (factors w t) 0).2)
    ᵥ* of (affineMove θ.2.2.2.2 (factors (-w) t) 0 G ((t • (2 : ℝ) • (τ - σ)) ᵥ* G)).1
      + (affineMove θ.2.2.2.2 (factors (-w) t) 0 G ((t • (2 : ℝ) • (τ - σ)) ᵥ* G)).2) = _
  rw [elim_vecMul_blocks, affineMove_apply _ hb, add_zero, reluRow_vecMul_factors,
    affineMove_apply_zero _ ((basisCurve_factors _).mul_eq_one t), ← add_vecMul, ← smul_vecMul,
    ← add_vecMul]
  congr 1
  funext j
  simp [paymentUpdate]
  ring

omit hG

/-! ### The moves of a layer -/

/-- The shift of the messages, such that the normalization has the factors `exp (t g)` and the
offsets `t e`, for the sum of both directions. -/
private noncomputable def messageShift (N : BnStats h) (g e : h → ℝ) (t : ℝ) : h → ℝ :=
  fun i => N.mean i + Real.exp (t * g i) * (t * e i - N.mean i)

/-- **The moves of a layer.** The normalization takes up the factors `exp (t g)` and the offsets
`t o`, and the number `t c` goes from one direction to the other. -/
private noncomputable def layerMove (N : BnStats h) (θ : MultiGinLayer h) (G G' Q Q' : Matrix h h ℝ)
    (a g o c u u' w w' σ τ σ' τ' : h → ℝ) (t : ℝ) : MultiGinLayer h :=
  ((directionMove θ.1.1 G G' a u g w σ τ (messageShift N g (N.std * o + c) t) t,
      directionMove θ.1.2 Q Q' a u' g w' σ' τ' (messageShift N g (N.std * o - c) t) t),
    (θ.2.1 ᵥ* factors (a - g) t, (θ.2.2 - t • (θ.2.1 * o)) ᵥ* factors a t))

/-- The changed states: factors for the accounts, and a basis and a shift for the payments in each
direction. -/
private noncomputable def moveStates {n k k' : ℕ} (G Q : Matrix h h ℝ) (a σ σ' : h → ℝ) (t : ℝ)
    (s : (Fin n → h → ℝ) × (Fin k → h → ℝ) × (Fin k' → h → ℝ)) :
    (Fin n → h → ℝ) × (Fin k → h → ℝ) × (Fin k' → h → ℝ) :=
  (fun v => s.1 v ᵥ* factors a t, fun i => (s.2.1 i + t • σ) ᵥ* G, fun i => (s.2.2 i + t • σ') ᵥ* Q)

/-- The normalization takes up the factors and the offsets. -/
private theorem normalization_move (N : BnStats h) (γ β a g o c m m' : h → ℝ) (t : ℝ) (i : h) :
    (((2 : ℝ)⁻¹ • ((m ᵥ* factors g t + messageShift N g (N.std * o + c) t)
      + (m' ᵥ* factors g t + messageShift N g (N.std * o - c) t))) i - N.mean i) / N.std i
        * (γ ᵥ* factors (a - g) t) i + ((β - t • (γ * o)) ᵥ* factors a t) i
      = ((((2 : ℝ)⁻¹ • (m + m')) i - N.mean i) / N.std i * γ i + β i) * Real.exp (t * a i) := by
  have hN := (N.std_pos i).ne'
  simp only [factors, messageShift, vecMul_diagonal, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.mul_apply, smul_eq_mul, mul_sub, Real.exp_sub]
  field_simp
  ring

omit [Fintype e] [DecidableEq h] in
/-- The new states of the payments come from the new states of the accounts. -/
private theorem multiGinLayer_payments (N : BnStats h) (θ : MultiGinLayer h) (Γ : PaymentGraph e)
    (s : (Fin Γ.n → h → ℝ) × (Fin Γ.k → h → ℝ) × (Fin Γ.k → h → ℝ)) : (multiGinLayer N θ Γ s).2.1
      = paymentUpdate θ.1.1 Γ.src Γ.dst (multiGinLayer N θ Γ s).1 s.2.1 := rfl

omit [Fintype e] [DecidableEq h] in
/-- The same for the other direction. -/
private theorem multiGinLayer_payments' (N : BnStats h) (θ : MultiGinLayer h) (Γ : PaymentGraph e)
    (s : (Fin Γ.n → h → ℝ) × (Fin Γ.k → h → ℝ) × (Fin Γ.k → h → ℝ)) : (multiGinLayer N θ Γ s).2.2
      = paymentUpdate θ.1.2 Γ.dst Γ.src (multiGinLayer N θ Γ s).1 s.2.2 := rfl

omit [Fintype e] in
/-- **The moves of a layer change the new states like the old ones.** -/
private theorem multiGinLayer_layerMove (N : BnStats h) (θ : MultiGinLayer h)
    {G G' Q Q' : Matrix h h ℝ} (hG : G * G' = 1) (hQ : Q * Q' = 1)
    (a g o c u u' w w' σ τ σ' τ' : h → ℝ) (t : ℝ) (Γ : PaymentGraph e)
    (s : (Fin Γ.n → h → ℝ) × (Fin Γ.k → h → ℝ) × (Fin Γ.k → h → ℝ)) :
    multiGinLayer N (layerMove N θ G G' Q Q' a g o c u u' w w' σ τ σ' τ' t) Γ
        (moveStates G Q a σ σ' t s)
      = moveStates G Q a τ τ' t (multiGinLayer N θ Γ s) := by
  obtain ⟨x, p, q⟩ := s
  let x₁ := (multiGinLayer N θ Γ (x, p, q)).1
  have hx : (multiGinLayer N (layerMove N θ G G' Q Q' a g o c u u' w w' σ τ σ' τ' t) Γ
      (moveStates G Q a σ σ' t (x, p, q))).1 = fun v => x₁ v ᵥ* factors a t := by
    funext v i
    simp only [multiGinLayer, moveStates, layerMove, accountMessages_directionMove _ hG,
      accountMessages_directionMove _ hQ, x₁, normalization_move]
    simp only [factors, vecMul_diagonal, reluRow, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [mul_assoc, add_mul (x v i), max_mul_of_nonneg _ _ (Real.exp_pos _).le, zero_mul, add_mul]
  refine Prod.ext hx (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · rw [multiGinLayer_payments, hx]
    exact paymentUpdate_directionMove θ.1.1 hG a u g w σ τ _ t Γ.src Γ.dst x₁ p i
  · rw [multiGinLayer_payments', hx]
    exact paymentUpdate_directionMove θ.1.2 hQ a u' g w' σ' τ' _ t Γ.dst Γ.src x₁ q i

end Moves

/-! ### The velocities of the moves of a layer

The numbers of the moves are linear functions of the vectors of one space `M`. So the velocities are
linear as well. -/

section Velocities

variable [DecidableEq h] {M : Type} [AddCommGroup M] [Module ℝ M]

/-- The velocity of the change of basis of a row `[s, s', p]`. -/
private def blocksVel (a : M →ₗ[ℝ] h → ℝ) (K : M →ₗ[ℝ] Matrix h h ℝ) :
    M →ₗ[ℝ] Matrix (h ⊕ h ⊕ h) (h ⊕ h ⊕ h) ℝ where
  toFun v := blocks (diagonal (a v)) (K v)
  map_add' v w := by
    have h : diagonal (a v + a w) = diagonal (a v) + diagonal (a w) := (diagonal_add _ _).symm
    simp [blocks, fromBlocks_add, h]
  map_smul' r v := by simp [blocks, fromBlocks_smul, ← diagonal_smul]

/-- The velocities of the moves of one direction. -/
private def directionVel (θ : DirectionParams h) (K : M →ₗ[ℝ] Matrix h h ℝ)
    (a u g w σ τ y : M →ₗ[ℝ] h → ℝ) : M →ₗ[ℝ] DirectionParams h :=
  let D := diagonalLinearMap h ℝ ℝ
  .prod (affineVel θ.1 ∘ₗ .prod K (.prod σ (.prod (D ∘ₗ a) 0))) <|
  .prod (affineVel θ.2.1 ∘ₗ .prod (D ∘ₗ a) (.prod 0 (.prod (D ∘ₗ u) 0))) <|
  .prod (affineVel θ.2.2.1 ∘ₗ .prod (D ∘ₗ u) (.prod 0 (.prod (D ∘ₗ g) y))) <|
  .prod (affineVel θ.2.2.2.1 ∘ₗ .prod (blocksVel a K)
    (.prod (lastPart ℝ ∘ₗ σ) (.prod (D ∘ₗ w) 0))) <|
  affineVel θ.2.2.2.2 ∘ₗ .prod (D ∘ₗ w) (.prod 0 (.prod K ((2 : ℝ) • (τ - σ))))

/-- These are the velocities. -/
private theorem hasDerivAt_directionMove (θ : DirectionParams h) {G G' : ℝ → Matrix h h ℝ}
    {K : M →ₗ[ℝ] Matrix h h ℝ} {v : M} (hG : BasisCurve G G' (K v))
    (a u g w σ τ y' : M →ₗ[ℝ] h → ℝ) {y : ℝ → h → ℝ} (hy : HasDerivAt y (y' v) 0) :
    HasDerivAt (fun t => directionMove θ (G t) (G' t) (a v) (u v) (g v) (w v) (σ v) (τ v) (y t) t)
      (directionVel θ K a u g w σ τ y' v) 0 := by
  have hc : HasDerivAt (fun _ : ℝ => (0 : h → ℝ)) 0 0 := hasDerivAt_const _ _
  have hb : BasisCurve (fun t => blocks (factors (a v) t) (G t))
      (fun t => blocks (factors (-a v) t) (G' t)) (blocks (diagonal (a v)) (K v)) :=
    (basisCurve_factors _).blocks ((basisCurve_factors _).blocks hG)
  exact (hasDerivAt_affineMove _ hG (basisCurve_factors _) _ hc).prodMk <|
    (hasDerivAt_affineMove_zero _ (basisCurve_factors _) (basisCurve_factors _) hc).prodMk <|
    (hasDerivAt_affineMove_zero _ (basisCurve_factors _) (basisCurve_factors _) hy).prodMk <|
    (hasDerivAt_affineMove _ hb (basisCurve_factors _) _ hc).prodMk <|
    hasDerivAt_affineMove_zero _ (basisCurve_factors _) hG (hG.hasDerivAt_smul_vecMul _)

/-- The velocities of the moves of a layer. -/
private noncomputable def layerVel (N : BnStats h) (θ : MultiGinLayer h)
    (K K' : M →ₗ[ℝ] Matrix h h ℝ) (a g o c u u' w w' σ τ σ' τ' : M →ₗ[ℝ] h → ℝ) :
    M →ₗ[ℝ] MultiGinLayer h :=
  let mul := LinearMap.mulLeft ℝ (A := h → ℝ)
  .prod (.prod
    (directionVel θ.1.1 K a u g w σ τ (mul N.std ∘ₗ o + c - mul N.mean ∘ₗ g))
    (directionVel θ.1.2 K' a u' g w' σ' τ' (mul N.std ∘ₗ o - c - mul N.mean ∘ₗ g)))
  (.prod (mul θ.2.1 ∘ₗ (a - g)) (mul θ.2.2 ∘ₗ a - mul θ.2.1 ∘ₗ o))

/-- These are the velocities. -/
private theorem hasDerivAt_layerMove (N : BnStats h) (θ : MultiGinLayer h)
    {G G' Q Q' : ℝ → Matrix h h ℝ} {K K' : M →ₗ[ℝ] Matrix h h ℝ} {v : M}
    (hG : BasisCurve G G' (K v)) (hQ : BasisCurve Q Q' (K' v))
    (a g o c u u' w w' σ τ σ' τ' : M →ₗ[ℝ] h → ℝ) :
    HasDerivAt (fun t => layerMove N θ (G t) (G' t) (Q t) (Q' t) (a v) (g v) (o v) (c v) (u v)
      (u' v) (w v) (w' v) (σ v) (τ v) (σ' v) (τ' v) t)
      (layerVel N θ K K' a g o c u u' w w' σ τ σ' τ' v) 0 := by
  have he : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp (t * x)) x 0 := hasDerivAt_exp_mul
  have hs : ∀ e : h → ℝ,
      HasDerivAt (messageShift N (g v) e) (e - N.mean * g v) 0 := fun e => by
    refine hasDerivAt_pi.2 fun i => ?_
    have h1 := ((he (g v i)).fun_mul
      (((hasDerivAt_id (0 : ℝ)).mul_const (e i)).sub_const (N.mean i))).const_add (N.mean i)
    refine h1.congr_deriv ?_
    simp
    ring
  refine .prodMk (.prodMk ?_ ?_) (.prodMk ?_ ?_)
  · exact hasDerivAt_directionMove _ hG _ _ _ _ _ _ _ (hs _)
  · exact hasDerivAt_directionMove _ hQ _ _ _ _ _ _ _ (hs _)
  · refine hasDerivAt_pi.2 fun i => ?_
    simpa [factors, vecMul_diagonal] using (he (a v i - g v i)).const_mul (θ.2.1 i)
  · refine hasDerivAt_pi.2 fun i => ?_
    have h1 := (((hasDerivAt_id (0 : ℝ)).mul_const (θ.2.1 i * o v i)).const_sub (θ.2.2 i)).fun_mul
      (he (a v i))
    simp only [factors, vecMul_diagonal]
    refine h1.congr_deriv ?_
    simp
    ring

end Velocities

/-! ### The moves of the network -/

section Network

variable [DecidableEq e] [DecidableEq h] [DecidableEq ω₁] [DecidableEq ω₂] [DecidableEq κ]
  {M : Type} [AddCommGroup M] [Module ℝ M]

/-- **The numbers of the moves** as linear functions of a vector of `M`: the factors `a` of the
account states, the bases `K` and `K'` and the shifts `σ` and `σ'` of the payment states, in every
layer the gains `g`, the offsets `o`, the numbers `c` that go from one direction to the other, and
the factors `u`, `u'`, `w`, `w'` of its units, and the factors `y` and `z` of the units in front of
the output. -/
private structure Numbers (M h ω₁ ω₂ : Type) (l : ℕ) [AddCommGroup M] [Module ℝ M] where
  a : M →ₗ[ℝ] h → ℝ
  K : M →ₗ[ℝ] Matrix h h ℝ
  K' : M →ₗ[ℝ] Matrix h h ℝ
  g : Fin (l + 2) → M →ₗ[ℝ] h → ℝ
  o : Fin (l + 2) → M →ₗ[ℝ] h → ℝ
  c : Fin (l + 2) → M →ₗ[ℝ] h → ℝ
  u : Fin (l + 2) → M →ₗ[ℝ] h → ℝ
  u' : Fin (l + 2) → M →ₗ[ℝ] h → ℝ
  w : Fin (l + 2) → M →ₗ[ℝ] h → ℝ
  w' : Fin (l + 2) → M →ₗ[ℝ] h → ℝ
  σ : Fin (l + 3) → M →ₗ[ℝ] h → ℝ
  σ' : Fin (l + 3) → M →ₗ[ℝ] h → ℝ
  y : M →ₗ[ℝ] ω₁ → ℝ
  z : M →ₗ[ℝ] ω₂ → ℝ

/-- The moves of the output network for `p⁺`. -/
private noncomputable def outputMove (θ : OutputParams h ω₁ ω₂ κ) (G' : Matrix h h ℝ)
    (a σ : h → ℝ) (y : ω₁ → ℝ) (z : ω₂ → ℝ) (t : ℝ) : OutputParams h ω₁ ω₂ κ :=
  (affineMove θ.1 (blocks (factors (-a) t) G') (t • lastPart ℝ σ) (factors y t) 0,
    affineMove θ.2.1 (factors (-y) t) 0 (factors z t) 0, affineMove θ.2.2 (factors (-z) t) 0 1 0)

/-- **The moves of the network.** -/
private noncomputable def multiGinMove (N : Fin (l + 2) → BnStats h)
    (θ : MultiGinParams e h ω₁ ω₂ κ l) (m : Numbers M h ω₁ ω₂ l) (v : M) (G G' Q Q' : Matrix h h ℝ)
    (t : ℝ) : MultiGinParams e h ω₁ ω₂ κ l :=
  ((θ.1.1, θ.1.2.1 ᵥ* factors (m.a v) t, θ.1.2.2 ᵥ* factors (m.a v) t),
    (affineMove θ.2.1.1 1 0 G ((t • m.σ 0 v) ᵥ* G), affineMove θ.2.1.2 1 0 Q ((t • m.σ' 0 v) ᵥ* Q)),
    fun j => layerMove (N j) (θ.2.2.1 j) G G' Q Q' (m.a v) (m.g j v) (m.o j v) (m.c j v) (m.u j v)
      (m.u' j v) (m.w j v) (m.w' j v) (m.σ j.castSucc v) (m.σ j.succ v) (m.σ' j.castSucc v)
      (m.σ' j.succ v) t,
    (outputMove θ.2.2.2.1 G' (m.a v) (m.σ (Fin.last _) v) (m.y v) (m.z v) t, θ.2.2.2.2))

/-- The moves start at the weights. -/
private theorem multiGinMove_zero (N : Fin (l + 2) → BnStats h)
    (θ : MultiGinParams e h ω₁ ω₂ κ l) (m : Numbers M h ω₁ ω₂ l) (v : M) :
    multiGinMove N θ m v 1 1 1 1 0 = θ := by
  have h1 : ∀ {d : Type} [DecidableEq d] (a : d → ℝ), factors a 0 = 1 := by simp [factors]
  have h2 : blocks (1 : Matrix h h ℝ) 1 = 1 := by simp [blocks]
  have h3 : ∀ N : BnStats h, ∀ g c : h → ℝ, messageShift N g c 0 = 0 := fun N g c => by
    funext i
    simp [messageShift]
  simp only [multiGinMove, layerMove, directionMove, outputMove, h1, h2, h3, zero_smul, sub_zero,
    vecMul_one, affineMove_one]

/-- The velocities of these moves. -/
private noncomputable def multiGinVel (N : Fin (l + 2) → BnStats h)
    (θ : MultiGinParams e h ω₁ ω₂ κ l) (m : Numbers M h ω₁ ω₂ l) :
    M →ₗ[ℝ] MultiGinParams e h ω₁ ω₂ κ l :=
  let mul := LinearMap.mulLeft ℝ (A := h → ℝ)
  .prod (.prod 0 (.prod (mul θ.1.2.1 ∘ₗ m.a) (mul θ.1.2.2 ∘ₗ m.a))) <|
  .prod (.prod (affineVel θ.2.1.1 ∘ₗ .prod 0 (.prod 0 (.prod m.K (m.σ 0))))
    (affineVel θ.2.1.2 ∘ₗ .prod 0 (.prod 0 (.prod m.K' (m.σ' 0))))) <|
  .prod (.pi fun j => layerVel (N j) (θ.2.2.1 j) m.K m.K' m.a (m.g j) (m.o j) (m.c j) (m.u j)
    (m.u' j) (m.w j) (m.w' j) (m.σ j.castSucc) (m.σ j.succ) (m.σ' j.castSucc) (m.σ' j.succ)) <|
  .prod (.prod (affineVel θ.2.2.2.1.1 ∘ₗ .prod (blocksVel m.a m.K)
      (.prod (lastPart ℝ ∘ₗ m.σ (Fin.last _)) (.prod (diagonalLinearMap ω₁ ℝ ℝ ∘ₗ m.y) 0)))
    (.prod (affineVel θ.2.2.2.1.2.1 ∘ₗ .prod (diagonalLinearMap ω₁ ℝ ℝ ∘ₗ m.y)
        (.prod 0 (.prod (diagonalLinearMap ω₂ ℝ ℝ ∘ₗ m.z) 0)))
      (affineVel θ.2.2.2.1.2.2 ∘ₗ .prod (diagonalLinearMap ω₂ ℝ ℝ ∘ₗ m.z) 0))) 0

/-- These are the velocities. -/
private theorem hasDerivAt_multiGinMove (N : Fin (l + 2) → BnStats h)
    (θ : MultiGinParams e h ω₁ ω₂ κ l) (m : Numbers M h ω₁ ω₂ l) (v : M)
    {G G' Q Q' : ℝ → Matrix h h ℝ} (hG : BasisCurve G G' (m.K v)) (hQ : BasisCurve Q Q' (m.K' v)) :
    HasDerivAt (fun t => multiGinMove N θ m v (G t) (G' t) (Q t) (Q' t) t) (multiGinVel N θ m v)
      0 := by
  have hc : ∀ {d : Type} [Fintype d], HasDerivAt (fun _ : ℝ => (0 : d → ℝ)) 0 0 :=
    hasDerivAt_const _ _
  have hf : ∀ n : h → ℝ, HasDerivAt (fun t => n ᵥ* factors (m.a v) t) (n * m.a v) 0 := fun n =>
    ((basisCurve_factors (m.a v)).hasDerivAt_bias n).congr_deriv
      (funext fun i => vecMul_diagonal _ _ _)
  have hb : BasisCurve (fun t => blocks (factors (m.a v) t) (G t))
      (fun t => blocks (factors (-m.a v) t) (G' t)) (blocks (diagonal (m.a v)) (m.K v)) :=
    (basisCurve_factors _).blocks ((basisCurve_factors _).blocks hG)
  refine .prodMk ((hasDerivAt_const _ _).prodMk ((hf _).prodMk (hf _)))
    (.prodMk (.prodMk ?_ ?_) (.prodMk (hasDerivAt_pi.2 fun j => ?_) (.prodMk ?_
      (hasDerivAt_const _ _))))
  · exact hasDerivAt_affineMove_zero _ .one hG (hG.hasDerivAt_smul_vecMul _)
  · exact hasDerivAt_affineMove_zero _ .one hQ (hQ.hasDerivAt_smul_vecMul _)
  · exact hasDerivAt_layerMove _ _ hG hQ _ _ _ _ _ _ _ _ _ _ _ _
  · exact (hasDerivAt_affineMove _ hb (basisCurve_factors _) _ hc).prodMk <|
      (hasDerivAt_affineMove_zero _ (basisCurve_factors _) (basisCurve_factors _) hc).prodMk <|
      hasDerivAt_affineMove_zero _ (basisCurve_factors _) .one hc

/-- **The moves keep all outputs.** -/
private theorem multiGin_multiGinMove (N : Fin (l + 2) → BnStats h)
    (θ : MultiGinParams e h ω₁ ω₂ κ l) (m : Numbers M h ω₁ ω₂ l) (v : M) {G G' Q Q' : Matrix h h ℝ}
    (hG : G * G' = 1) (hQ : Q * Q' = 1) (t : ℝ) (Γ : PaymentGraph e) :
    multiGin N (multiGinMove N θ m v G G' Q Q' t) Γ = multiGin N θ Γ := by
  have hs : finalStates N (multiGinMove N θ m v G G' Q Q' t) Γ
      = moveStates G Q (m.a v) (m.σ (Fin.last _) v) (m.σ' (Fin.last _) v) t
        (finalStates N θ Γ) := by
    refine foldl_rel (fun j s' s => s' = moveStates G Q (m.a v) (m.σ j v) (m.σ' j v) t s) ?_ ?_
    · refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      · simp [moveStates, multiGinMove, add_vecMul, smul_vecMul]
      · have h1 := affineMove_apply_zero θ.2.1.1 (Matrix.mul_one (1 : Matrix e e ℝ)) G
          ((t • m.σ 0 v) ᵥ* G) (Γ.x i)
        rwa [Matrix.vecMul_one, ← add_vecMul] at h1
      · have h1 := affineMove_apply_zero θ.2.1.2 (Matrix.mul_one (1 : Matrix e e ℝ)) Q
          ((t • m.σ' 0 v) ᵥ* Q) (Γ.x i)
        rwa [Matrix.vecMul_one, ← add_vecMul] at h1
    · rintro j _ s rfl
      exact multiGinLayer_layerMove (N j) (θ.2.2.1 j) hG hQ _ _ _ _ _ _ _ _ _ _ _ _ t Γ s
  have hb : blocks (factors (m.a v) t) G * blocks (factors (-m.a v) t) G' = 1 := by
    simp [blocks, fromBlocks_multiply, hG, (basisCurve_factors (m.a v)).mul_eq_one]
  rw [multiGin_eq, multiGin_eq, hs]
  simp only [moveStates, multiGinMove, outputMove, output, reluRow_vecMul_factors,
    elim_vecMul_blocks, affineMove_apply _ hb, add_zero,
    affineMove_apply_zero _ ((basisCurve_factors _).mul_eq_one t), vecMul_one]

end Network

/-! ### Weights without effect, and changes that nothing reads -/

section Lines

/-- The weights without effect: the row `n₋`, the last `C⁻`, `c⁻`, `D⁻`, `d⁻`, and the output
network for `p⁻`. -/
private abbrev UnusedWeights (h ω₁ ω₂ κ : Type) : Type :=
  (h → ℝ) × (((h ⊕ h ⊕ h → h → ℝ) × (h → ℝ)) × ((h → h → ℝ) × (h → ℝ))) × OutputParams h ω₁ ω₂ κ

/-- A change of one layer. -/
private def layerChange (e h ω₁ ω₂ κ : Type) {l : ℕ} (j : Fin (l + 2)) :
    MultiGinLayer h →ₗ[ℝ] MultiGinParams e h ω₁ ω₂ κ l :=
  .prod 0 (.prod 0 (.prod (.single ℝ (fun _ => MultiGinLayer h) j) 0))

/-- The changes of the weights without effect. -/
private def unusedVel (e h ω₁ ω₂ κ : Type) (l : ℕ) :
    UnusedWeights h ω₁ ω₂ κ →ₗ[ℝ] MultiGinParams e h ω₁ ω₂ κ l :=
  layerChange e h ω₁ ω₂ κ (Fin.last (l + 1)) ∘ₗ
      .prod (.prod 0 (.prod 0 (.prod 0 (.prod 0 (.fst ℝ _ _ ∘ₗ .snd ℝ _ _))))) 0
    + .prod (.prod (.fst ℝ _ _) 0) (.prod 0 (.prod 0 (.prod 0 (.snd ℝ _ _ ∘ₗ .snd ℝ _ _))))

/-- Adding numbers to the rows of `R` and a number to all entries of `r`. -/
private def softmaxVel (e h ω₁ ω₂ κ : Type) (l : ℕ) :
    (ω₂ → ℝ) × ℝ →ₗ[ℝ] MultiGinParams e h ω₁ ω₂ κ l where
  toFun b := (0, 0, 0, ((0, 0, (fun i _ => b.1 i, fun _ => b.2)), 0))
  map_add' b b' := by simp; exact ⟨rfl, rfl⟩
  map_smul' r b := by simp; exact ⟨rfl, rfl⟩

/-- Changes `(n, ν)` of the weights that read the rows `x E + ε` with `(x E + ε) n + ν = 0`. -/
private def kernelVel {ι : Type} (p : (ι → h → ℝ) × (h → ℝ)) :
    (h → LinearMap.ker (of p.1).mulVecLin) →ₗ[ℝ] (h → h → ℝ) × (h → ℝ) where
  toFun n := (fun i j => (n j).1 i, fun j => -(p.2 ⬝ᵥ (n j).1))
  map_add' n n' := by
    refine Prod.ext rfl (funext fun j => ?_)
    simp [dotProduct_add]
    ring
  map_smul' r n := by
    refine Prod.ext rfl (funext fun j => ?_)
    simp [dotProduct_smul]

/-- On the rows `x E + ε` such a change is zero. -/
private theorem vecMul_kernelVel {ι : Type} [Fintype ι] (p : (ι → h → ℝ) × (h → ℝ))
    (n : h → LinearMap.ker (of p.1).mulVecLin) (x : ι → ℝ) :
    (x ᵥ* of p.1 + p.2) ᵥ* of (kernelVel p n).1 + (kernelVel p n).2 = 0 := by
  funext j
  have h1 : of p.1 *ᵥ (n j).1 = 0 := (n j).2
  change (x ᵥ* of p.1 + p.2) ⬝ᵥ (n j).1 + -(p.2 ⬝ᵥ (n j).1) = 0
  rw [add_dotProduct, ← dotProduct_mulVec, h1, dotProduct_zero]
  ring

/-- A change `n` of `P`, `π` and of the last rows of `C`, `c` in one direction. -/
private def readerChange (h : Type) :
    ((h → h → ℝ) × (h → ℝ)) × ((h → h → ℝ) × (h → ℝ)) →ₗ[ℝ] DirectionParams h where
  toFun n := (n.1, 0, 0, (lastPart (h → ℝ) n.2.1, n.2.2), 0)
  map_add' n n' := by simp
  map_smul' r n := by simp

/-- The changes of `P`, `π` and of the last rows of `C`, `c` in the first layer, for both
directions. -/
private def firstVel (ω₁ ω₂ κ : Type) (l : ℕ)
    (θ : ((e → h → ℝ) × (h → ℝ)) × ((e → h → ℝ) × (h → ℝ))) :
    ((h → LinearMap.ker (of θ.1.1).mulVecLin) × (h → LinearMap.ker (of θ.1.1).mulVecLin)) ×
      ((h → LinearMap.ker (of θ.2.1).mulVecLin) × (h → LinearMap.ker (of θ.2.1).mulVecLin)) →ₗ[ℝ]
    MultiGinParams e h ω₁ ω₂ κ l :=
  layerChange e h ω₁ ω₂ κ 0 ∘ₗ .prod
    (.prodMap (readerChange h ∘ₗ .prodMap (kernelVel θ.1) (kernelVel θ.1))
      (readerChange h ∘ₗ .prodMap (kernelVel θ.2) (kernelVel θ.2))) 0

/-- The changes of the last `D⁺` that the output network does not read. -/
private def unreadVel (e κ : Type) (l : ℕ) (U : h ⊕ h ⊕ h → ω₁ → ℝ) :
    (h → LinearMap.ker (of fun j i => U (.inr (.inr i)) j).mulVecLin) →ₗ[ℝ]
      MultiGinParams e h ω₁ ω₂ κ l :=
  layerChange e h ω₁ ω₂ κ (Fin.last (l + 1)) ∘ₗ .prod (.prod (.prod 0 (.prod 0 (.prod 0 (.prod 0
    (.prod (.pi fun i => Submodule.subtype _ ∘ₗ .proj i) 0))))) 0) 0

/-! These changes keep all outputs. -/

/-- The last part of a row reads the last rows of weights. -/
private theorem vecMul_lastPart (s s' p : h → ℝ) (n : h → h → ℝ) :
    Sum.elim s (Sum.elim s' p) ᵥ* of (lastPart (h → ℝ) n) = p ᵥ* of n := by
  funext j
  simp [vecMul, dotProduct, lastPart]

/-- A change that is zero on the payment states keeps the messages. -/
private theorem accountMessages_add {n k : ℕ} (θ : DirectionParams h) (A B : Fin k → Fin n)
    (s : Fin n → h → ℝ) (p : Fin k → h → ℝ) (N : ((h → h → ℝ) × (h → ℝ)) × ((h → h → ℝ) × (h → ℝ)))
    (hN : ∀ i, p i ᵥ* of N.1.1 + N.1.2 = 0) :
    accountMessages (θ + readerChange h N) A B s p = accountMessages θ A B s p := by
  have h1 : ∀ i, p i ᵥ* of (θ.1.1 + N.1.1) + (θ.1.2 + N.1.2)
      = p i ᵥ* of θ.1.1 + θ.1.2 := fun i => by
    rw [← of_add_of, vecMul_add, add_add_add_comm, hN, add_zero]
  funext v
  change reluRow ((s v + ∑ i ∈ Finset.univ.filter fun i => B i = v,
    reluRow (s (A i) + (p i ᵥ* of (θ.1.1 + N.1.1) + (θ.1.2 + N.1.2))))
      ᵥ* of (θ.2.1.1 + 0) + (θ.2.1.2 + 0)) ᵥ* of (θ.2.2.1.1 + 0) + (θ.2.2.1.2 + 0) = _
  simp only [h1, add_zero]
  rfl

/-- A change that is zero on the payment states keeps their new states. -/
private theorem paymentUpdate_add {n k : ℕ} (θ : DirectionParams h) (A B : Fin k → Fin n)
    (s : Fin n → h → ℝ) (p : Fin k → h → ℝ) (N : ((h → h → ℝ) × (h → ℝ)) × ((h → h → ℝ) × (h → ℝ)))
    (hN : ∀ i, p i ᵥ* of N.2.1 + N.2.2 = 0) :
    paymentUpdate (θ + readerChange h N) A B s p = paymentUpdate θ A B s p := by
  funext i
  change p i + (2 : ℝ)⁻¹ • (reluRow (Sum.elim (s (A i)) (Sum.elim (s (B i)) (p i))
    ᵥ* of (θ.2.2.2.1.1 + lastPart (h → ℝ) N.2.1) + (θ.2.2.2.1.2 + N.2.2))
      ᵥ* of (θ.2.2.2.2.1 + 0) + (θ.2.2.2.2.2 + 0)) = _
  rw [← of_add_of θ.2.2.2.1.1, vecMul_add, vecMul_lastPart, add_add_add_comm, hN, add_zero,
    add_zero, add_zero]
  rfl

/-- The messages do not read `C`, `c`, `D` and `d`. -/
private theorem accountMessages_add_zero {n k : ℕ} (θ : DirectionParams h) (A B : Fin k → Fin n)
    (s : Fin n → h → ℝ) (p : Fin k → h → ℝ) (X) :
    accountMessages (θ + (0, 0, 0, X)) A B s p = accountMessages θ A B s p := by
  funext v
  change reluRow ((s v + ∑ i ∈ Finset.univ.filter fun i => B i = v,
    reluRow (s (A i) + (p i ᵥ* of (θ.1.1 + 0) + (θ.1.2 + 0))))
      ᵥ* of (θ.2.1.1 + 0) + (θ.2.1.2 + 0)) ᵥ* of (θ.2.2.1.1 + 0) + (θ.2.2.1.2 + 0) = _
  simp only [add_zero]
  rfl

omit [Fintype e] in
/-- If the messages stay the same, so do the new states of the accounts. -/
private theorem multiGinLayer_accounts_add (N : BnStats h) (θ : MultiGinLayer h) (X X')
    (Γ : PaymentGraph e) (s : (Fin Γ.n → h → ℝ) × (Fin Γ.k → h → ℝ) × (Fin Γ.k → h → ℝ))
    (h₁ : accountMessages (θ.1.1 + X) Γ.src Γ.dst s.1 s.2.1
      = accountMessages θ.1.1 Γ.src Γ.dst s.1 s.2.1)
    (h₂ : accountMessages (θ.1.2 + X') Γ.dst Γ.src s.1 s.2.2
      = accountMessages θ.1.2 Γ.dst Γ.src s.1 s.2.2) :
    (multiGinLayer N (θ + ((X, X'), 0)) Γ s).1 = (multiGinLayer N θ Γ s).1 := by
  funext v
  change (2 : ℝ)⁻¹ • (s.1 v + reluRow fun i =>
    (((2 : ℝ)⁻¹ • (accountMessages (θ.1.1 + X) Γ.src Γ.dst s.1 s.2.1 v
      + accountMessages (θ.1.2 + X') Γ.dst Γ.src s.1 s.2.2 v)) i - N.mean i) / N.std i
        * (θ.2.1 + 0) i + (θ.2.2 + 0) i) = _
  rw [h₁, h₂, add_zero, add_zero]
  rfl

omit [Fintype e] [Fintype h] [Fintype ω₁] [Fintype ω₂] [Fintype κ] in
/-- The weights after a change of one layer. -/
private theorem add_layerChange (θ : MultiGinParams e h ω₁ ω₂ κ l) (j : Fin (l + 2))
    (X : MultiGinLayer h) : θ + layerChange e h ω₁ ω₂ κ j X
      = (θ.1, θ.2.1, θ.2.2.1 + Pi.single j X, θ.2.2.2) :=
  Prod.ext (add_zero _) (Prod.ext (add_zero _) (Prod.ext rfl (add_zero _)))

omit [Fintype ω₁] [Fintype ω₂] [Fintype κ] in
/-- A change of the last layer changes its step alone. -/
private theorem finalStates_last (N : Fin (l + 2) → BnStats h)
    (θ : MultiGinParams e h ω₁ ω₂ κ l) (X : MultiGinLayer h) (Γ : PaymentGraph e) :
    ∃ s, finalStates N θ Γ = multiGinLayer (N (Fin.last _)) (θ.2.2.1 (Fin.last _)) Γ s ∧
      finalStates N (θ + layerChange e h ω₁ ω₂ κ (Fin.last _) X) Γ
        = multiGinLayer (N (Fin.last _)) (θ.2.2.1 (Fin.last _) + X) Γ s := by
  refine ⟨_, Fin.foldl_succ_last _ _, ?_⟩
  rw [add_layerChange]
  simp only [finalStates, Fin.foldl_succ_last (n := l + 1), Pi.add_apply, Pi.single_eq_same,
    Pi.single_eq_of_ne (Fin.castSucc_ne_last _), add_zero]

/-- The changes of the readers in the first layer keep all outputs. -/
private theorem multiGin_firstVel (N : Fin (l + 2) → BnStats h) (θ : MultiGinParams e h ω₁ ω₂ κ l)
    (n) (Γ : PaymentGraph e) :
    multiGin N (θ + firstVel ω₁ ω₂ κ l θ.2.1 n) Γ = multiGin N θ Γ := by
  let X : MultiGinLayer h := ((readerChange h (kernelVel θ.2.1.1 n.1.1, kernelVel θ.2.1.1 n.1.2),
    readerChange h (kernelVel θ.2.1.2 n.2.1, kernelVel θ.2.1.2 n.2.2)), 0)
  let p : Fin Γ.k → h → ℝ := fun i => Γ.x i ᵥ* of θ.2.1.1.1 + θ.2.1.1.2
  let q : Fin Γ.k → h → ℝ := fun i => Γ.x i ᵥ* of θ.2.1.2.1 + θ.2.1.2.2
  have h0 : ∀ s, multiGinLayer (N 0) (θ.2.2.1 0 + X) Γ (s, p, q)
      = multiGinLayer (N 0) (θ.2.2.1 0) Γ (s, p, q) := fun s => by
    have h1 := multiGinLayer_accounts_add (N 0) (θ.2.2.1 0) X.1.1 X.1.2 Γ (s, p, q)
      (accountMessages_add _ _ _ _ _ _ fun i => vecMul_kernelVel _ _ _)
      (accountMessages_add _ _ _ _ _ _ fun i => vecMul_kernelVel _ _ _)
    refine Prod.ext h1 (Prod.ext ?_ ?_)
    · rw [multiGinLayer_payments, multiGinLayer_payments, ← h1]
      exact paymentUpdate_add _ _ _ _ _ _ fun i => vecMul_kernelVel _ _ _
    · rw [multiGinLayer_payments', multiGinLayer_payments', ← h1]
      exact paymentUpdate_add _ _ _ _ _ _ fun i => vecMul_kernelVel _ _ _
  have h1 : finalStates N (θ + layerChange e h ω₁ ω₂ κ 0 X) Γ = finalStates N θ Γ := by
    rw [add_layerChange]
    simp only [finalStates, Fin.foldl_succ (n := l + 1), Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.succ_ne_zero _), add_zero]
    exact congrArg _ (h0 _)
  change multiGin N (θ + layerChange e h ω₁ ω₂ κ 0 X) Γ = _
  rw [multiGin_eq, multiGin_eq, h1, add_layerChange]

/-- The output network reads the payment state only with the last rows of `U`. -/
private theorem output_congr (θ : OutputParams h ω₁ ω₂ κ) (s s' : h → ℝ) {p p' : h → ℝ}
    (hp : p ᵥ* of (fun i j => θ.1.1 (.inr (.inr i)) j)
      = p' ᵥ* of fun i j => θ.1.1 (.inr (.inr i)) j) : output θ s s' p = output θ s s' p' := by
  have h1 : ∀ p, Sum.elim (reluRow s) (Sum.elim (reluRow s') p) ᵥ* of θ.1.1
      = reluRow s ᵥ* of (fun i j => θ.1.1 (.inl i) j)
        + (reluRow s' ᵥ* of (fun i j => θ.1.1 (.inr (.inl i)) j)
          + p ᵥ* of fun i j => θ.1.1 (.inr (.inr i)) j) := fun p => by
    funext j
    simp [vecMul, dotProduct]
  rw [output, output, h1, h1, hp]

/-- The changes of the last `D⁺` that nothing reads keep all outputs. -/
private theorem multiGin_unreadVel (N : Fin (l + 2) → BnStats h)
    (θ : MultiGinParams e h ω₁ ω₂ κ l) (n) (Γ : PaymentGraph e) :
    multiGin N (θ + unreadVel e κ l θ.2.2.2.1.1.1 n) Γ = multiGin N θ Γ := by
  let D : h → h → ℝ := fun i => (n i).1
  let X : MultiGinLayer h := (((0, 0, 0, 0, (D, 0)), 0), 0)
  obtain ⟨s, h1, h2⟩ := finalStates_last N θ X Γ
  have h3 := multiGinLayer_accounts_add (N (Fin.last _)) (θ.2.2.1 (Fin.last _)) X.1.1 0 Γ s
    (accountMessages_add_zero _ _ _ _ _ _) (accountMessages_add_zero _ _ _ _ _ 0)
  change multiGin N (θ + layerChange e h ω₁ ω₂ κ (Fin.last _) X) Γ = _
  rw [multiGin_eq, multiGin_eq, h1, h2, h3, multiGinLayer_payments, h3, multiGinLayer_payments,
    add_layerChange]
  refine output_congr _ _ _ ?_
  generalize (multiGinLayer (N (Fin.last _)) (θ.2.2.1 (Fin.last _)) Γ s).1 = x
  generalize θ.2.2.1 (Fin.last _) = L
  -- the new last state is the old one and a combination of the rows of `D`
  let r := reluRow (Sum.elim (x (Γ.src Γ.payment)) (Sum.elim (x (Γ.dst Γ.payment))
    (s.2.1 Γ.payment)) ᵥ* of L.1.1.2.2.2.1.1 + L.1.1.2.2.2.1.2)
  have hr : paymentUpdate (L + X).1.1 Γ.src Γ.dst x s.2.1 Γ.payment
      = paymentUpdate L.1.1 Γ.src Γ.dst x s.2.1 Γ.payment + (2 : ℝ)⁻¹ • (r ᵥ* of D) := by
    change s.2.1 Γ.payment + (2 : ℝ)⁻¹ • (reluRow (Sum.elim (x (Γ.src Γ.payment))
      (Sum.elim (x (Γ.dst Γ.payment)) (s.2.1 Γ.payment)) ᵥ* of (L.1.1.2.2.2.1.1 + 0)
        + (L.1.1.2.2.2.1.2 + 0)) ᵥ* of (L.1.1.2.2.2.2.1 + D) + (L.1.1.2.2.2.2.2 + 0)) = _
    rw [add_zero, add_zero, add_zero, ← of_add_of, vecMul_add, add_right_comm, smul_add,
      ← add_assoc]
    rfl
  have hD : of D * of (fun i j => θ.2.2.2.1.1.1 (.inr (.inr i)) j) = 0 := by
    ext i j
    have h4 : (of fun j i => θ.2.2.2.1.1.1 (.inr (.inr i)) j) *ᵥ (n i).1 = 0 := (n i).2
    exact (Finset.sum_congr rfl fun k _ => mul_comm _ _).trans (congrFun h4 j)
  rw [hr, add_vecMul, smul_vecMul, vecMul_vecMul, hD, vecMul_zero, smul_zero, add_zero]

/-- The changes of the weights without effect keep all outputs. -/
private theorem multiGin_unusedVel (N : Fin (l + 2) → BnStats h)
    (θ : MultiGinParams e h ω₁ ω₂ κ l) (f : UnusedWeights h ω₁ ω₂ κ) (Γ : PaymentGraph e) :
    multiGin N (θ + unusedVel e h ω₁ ω₂ κ l f) Γ = multiGin N θ Γ := by
  let X : MultiGinLayer h := ((0, (0, 0, 0, f.2.1)), 0)
  have h0 : ∀ θ : MultiGinParams e h ω₁ ω₂ κ l,
      multiGin N (θ + layerChange e h ω₁ ω₂ κ (Fin.last _) X) Γ = multiGin N θ Γ := fun θ => by
    obtain ⟨s, h1, h2⟩ := finalStates_last N θ X Γ
    have h3 := multiGinLayer_accounts_add (N (Fin.last _)) (θ.2.2.1 (Fin.last _)) 0 X.1.2 Γ s
      (accountMessages_add_zero _ _ _ _ _ 0) (accountMessages_add_zero _ _ _ _ _ _)
    rw [multiGin_eq, multiGin_eq, h1, h2, h3, multiGinLayer_payments, h3, multiGinLayer_payments,
      add_layerChange]
    have h4 : (θ.2.2.1 (Fin.last _) + X).1.1 = (θ.2.2.1 (Fin.last _)).1.1 := add_zero _
    rw [h4]
  have h1 : θ + unusedVel e h ω₁ ω₂ κ l f = ((θ.1.1 + f.1, θ.1.2), θ.2.1, θ.2.2.1,
      (θ.2.2.2.1, θ.2.2.2.2 + f.2.2)) + layerChange e h ω₁ ω₂ κ (Fin.last _) X := by
    have h2 : unusedVel e h ω₁ ω₂ κ l f
        = layerChange e h ω₁ ω₂ κ (Fin.last _) X + ((f.1, 0), 0, 0, (0, f.2.2)) := rfl
    rw [h2, ← add_assoc, add_right_comm]
    refine congrArg (· + _)
      (Prod.ext (Prod.ext rfl ?_) (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))))
    all_goals exact add_zero _
  rw [h1, h0]
  simp only [multiGin, zero_smul]

/-- The move *Softmax* keeps all outputs. -/
private theorem multiGin_softmaxVel (N : Fin (l + 2) → BnStats h)
    (θ : MultiGinParams e h ω₁ ω₂ κ l) (b : (ω₂ → ℝ) × ℝ) (Γ : PaymentGraph e) :
    multiGin N (θ + softmaxVel e h ω₁ ω₂ κ l b) Γ = multiGin N θ Γ := by
  have h1 : θ + softmaxVel e h ω₁ ω₂ κ l b = (θ.1, θ.2.1, θ.2.2.1, ((θ.2.2.2.1.1, θ.2.2.2.1.2.1,
      (fun i k => θ.2.2.2.1.2.2.1 i k + b.1 i, fun k => θ.2.2.2.1.2.2.2 k + b.2)),
      θ.2.2.2.2)) :=
    Prod.ext (add_zero _) (Prod.ext (add_zero _) (Prod.ext (add_zero _) (Prod.ext
      (Prod.ext (add_zero _) (Prod.ext (add_zero _) rfl)) (add_zero _))))
  have h2 : ∀ r : ω₂ → ℝ, softmaxRow (r ᵥ* of (fun i k => θ.2.2.2.1.2.2.1 i k + b.1 i)
      + fun k => θ.2.2.2.1.2.2.2 k + b.2)
        = softmaxRow (r ᵥ* of θ.2.2.2.1.2.2.1 + θ.2.2.2.1.2.2.2) := fun r => by
    refine Eq.trans (congrArg softmaxRow (funext fun k => ?_))
      (softmaxRow_add_const _ (∑ i, r i * b.1 i + b.2))
    rw [Pi.add_apply, vecMul_add_row, Pi.add_apply]
    ring
  rw [h1, multiGin_eq, multiGin_eq]
  exact h2 _

end Lines

/-! ### Different moves have different velocities -/

section Injective

/-- A change of layer `j` that keeps the entries from which the numbers of the moves follow. -/
private structure KeepsLayer (j : Fin (l + 2)) (X : MultiGinLayer h) : Prop where
  norm : X.2 = 0
  A : X.1.1.2.1 = 0
  A' : X.1.2.2.1 = 0
  B : X.1.1.2.2.1 = 0
  C : ∀ i, X.1.1.2.2.2.1.1 (.inl i) = 0
  d : X.1.1.2.2.2.2.2 = 0
  C' : j ≠ Fin.last _ → ∀ i, X.1.2.2.2.2.1.1 (.inl i) = 0
  d' : j ≠ Fin.last _ → X.1.2.2.2.2.2.2 = 0
  P : j = 1 → X.1.1.1 = 0
  P' : j = 1 → X.1.2.1 = 0

omit [Fintype h] in
/-- No change keeps them. -/
private theorem KeepsLayer.zero (j : Fin (l + 2)) : KeepsLayer j (0 : MultiGinLayer h) :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

omit [Fintype h] in
/-- Two such changes add up to one. -/
private theorem KeepsLayer.add {j : Fin (l + 2)} {X Y : MultiGinLayer h} (hX : KeepsLayer j X)
    (hY : KeepsLayer j Y) : KeepsLayer j (X + Y) := by
  have e : ∀ {E : Type} [AddGroup E] {x y : E}, x = 0 → y = 0 → x + y = 0 := by
    rintro E _ x y rfl rfl
    exact add_zero 0
  exact ⟨e hX.norm hY.norm, e hX.A hY.A, e hX.A' hY.A', e hX.B hY.B, fun i => e (hX.C i) (hY.C i),
    e hX.d hY.d, fun h i => e (hX.C' h i) (hY.C' h i), fun h => e (hX.d' h) (hY.d' h),
    fun h => e (hX.P h) (hY.P h), fun h => e (hX.P' h) (hY.P' h)⟩

omit [Fintype h] in
/-- A change of one layer does not touch the others. -/
private theorem KeepsLayer.single {j : Fin (l + 2)} {X : MultiGinLayer h} (hX : KeepsLayer j X)
    (i : Fin (l + 2)) : KeepsLayer i (Pi.single (M := fun _ => MultiGinLayer h) j X i) := by
  by_cases h : i = j
  · subst h
    rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]
    exact .zero i

/-- If a factor for every column makes a matrix without zero columns zero, it is zero. -/
private theorem eq_zero_of_col {ι ω : Type} {W : ι → ω → ℝ} (hW : ∀ k, ∃ i, W i k ≠ 0) {u : ω → ℝ}
    (h : ∀ i k, W i k * u k = 0) : u = 0 := by
  funext k
  obtain ⟨i, hi⟩ := hW k
  exact (mul_eq_zero.1 (h i k)).resolve_left hi

variable [DecidableEq h] [DecidableEq ω₁] [DecidableEq ω₂]

/-- The weights that are not zero, or have no zero determinant, at almost all weights. -/
private structure Regular (θ : MultiGinParams e h ω₁ ω₂ κ l) : Prop where
  n : ∀ i, θ.1.2.2 i ≠ 0
  γ : ∀ j i, (θ.2.2.1 j).2.1 i ≠ 0
  P : (of (θ.2.2.1 1).1.1.1.1).det ≠ 0
  P' : (of (θ.2.2.1 1).1.2.1.1).det ≠ 0
  A : ∀ j k, ∃ i, (θ.2.2.1 j).1.1.2.1.1 i k ≠ 0
  A' : ∀ j k, ∃ i, (θ.2.2.1 j).1.2.2.1.1 i k ≠ 0
  C : ∀ j k, ∃ i, (θ.2.2.1 j).1.1.2.2.2.1.1 (.inl i) k ≠ 0
  C' : ∀ j k, ∃ i, (θ.2.2.1 j).1.2.2.2.2.1.1 (.inl i) k ≠ 0
  U : ∀ k, ∃ i, θ.2.2.2.1.1.1 (.inl i) k ≠ 0
  V : ∀ k, ∃ i, θ.2.2.2.1.2.1.1 i k ≠ 0

/-- **The numbers of the moves follow from the velocity,** also if a change `W` is added that keeps
the entries from which they follow. -/
private theorem numbers_eq_zero {M : Type} [AddCommGroup M] [Module ℝ M]
    (N : Fin (l + 2) → BnStats h) {θ : MultiGinParams e h ω₁ ω₂ κ l} (hθ : Regular θ)
    (m : Numbers M h ω₁ ω₂ l) {v : M} (hw' : m.w' (Fin.last _) v = 0)
    (hσ' : m.σ' (Fin.last _) v = 0) {W : MultiGinParams e h ω₁ ω₂ κ l} (h₁ : W.1.2 = 0)
    (h₂ : W.2.1 = 0) (h₃ : ∀ j, KeepsLayer j (W.2.2.1 j)) (h₄ : W.2.2.2.1.1 = 0)
    (h₅ : W.2.2.2.1.2.1 = 0) (hv : multiGinVel N θ m v + W = 0) :
    (m.a v = 0 ∧ m.K v = 0 ∧ m.K' v = 0) ∧ (∀ j, m.g j v = 0 ∧ m.o j v = 0 ∧ m.c j v = 0 ∧
      m.u j v = 0 ∧ m.u' j v = 0 ∧ m.w j v = 0 ∧ m.w' j v = 0) ∧
      (∀ j, m.σ j v = 0 ∧ m.σ' j v = 0) ∧ m.y v = 0 ∧ m.z v = 0 := by
  have hL : ∀ j, layerVel (N j) (θ.2.2.1 j) m.K m.K' m.a (m.g j) (m.o j) (m.c j) (m.u j) (m.u' j)
      (m.w j) (m.w' j) (m.σ j.castSucc) (m.σ j.succ) (m.σ' j.castSucc) (m.σ' j.succ) v
        + W.2.2.1 j = 0 := fun j => congrFun (congrArg (fun q => q.2.2.1) hv) j
  have ha : m.a v = 0 := funext fun i => by
    have h1 : θ.1.2.2 i * m.a v i + W.1.2.2 i = 0 :=
      congrFun (congrArg (fun q => q.1.2.2) hv) i
    rw [h₁] at h1
    simpa [hθ.n i] using h1
  have hg : ∀ j, m.g j v = 0 := fun j => funext fun i => by
    have h1 : (θ.2.2.1 j).2.1 i * (m.a v i - m.g j v i) + (W.2.2.1 j).2.1 i = 0 :=
      congrFun (congrArg (fun q => q.2.1) (hL j)) i
    rw [(h₃ j).norm] at h1
    simpa [hθ.γ j i, ha] using h1
  have ho : ∀ j, m.o j v = 0 := fun j => funext fun i => by
    have h1 : (θ.2.2.1 j).2.2 i * m.a v i - (θ.2.2.1 j).2.1 i * m.o j v i + (W.2.2.1 j).2.2 i = 0 :=
      congrFun (congrArg (fun q => q.2.2) (hL j)) i
    rw [(h₃ j).norm] at h1
    simpa [hθ.γ j i, ha] using h1
  have hK : m.K v = 0 := eq_zero_of_mul_eq_zero hθ.P <| by
    have h1 : of (θ.2.2.1 1).1.1.1.1 * diagonal (m.a v) - m.K v * of (θ.2.2.1 1).1.1.1.1
        + of (W.2.2.1 1).1.1.1.1 = 0 := congrArg (fun q => of q.1.1.1.1) (hL 1)
    rw [(h₃ 1).P rfl, ha] at h1
    simpa using h1
  have hK' : m.K' v = 0 := eq_zero_of_mul_eq_zero hθ.P' <| by
    have h1 : of (θ.2.2.1 1).1.2.1.1 * diagonal (m.a v) - m.K' v * of (θ.2.2.1 1).1.2.1.1
        + of (W.2.2.1 1).1.2.1.1 = 0 := congrArg (fun q => of q.1.2.1.1) (hL 1)
    rw [(h₃ 1).P' rfl, ha] at h1
    simpa using h1
  have hu : ∀ j, m.u j v = 0 := fun j => eq_zero_of_col (hθ.A j) fun i k => by
    have h1 : (of (θ.2.2.1 j).1.1.2.1.1 * diagonal (m.u j v)
        - diagonal (m.a v) * of (θ.2.2.1 j).1.1.2.1.1) i k + (W.2.2.1 j).1.1.2.1.1 i k = 0 :=
      congrFun (congrFun (congrArg (fun q => q.1.1.2.1.1) (hL j)) i) k
    rw [(h₃ j).A, ha] at h1
    simpa using h1
  have hu' : ∀ j, m.u' j v = 0 := fun j => eq_zero_of_col (hθ.A' j) fun i k => by
    have h1 : (of (θ.2.2.1 j).1.2.2.1.1 * diagonal (m.u' j v)
        - diagonal (m.a v) * of (θ.2.2.1 j).1.2.2.1.1) i k + (W.2.2.1 j).1.2.2.1.1 i k = 0 :=
      congrFun (congrFun (congrArg (fun q => q.1.2.2.1.1) (hL j)) i) k
    rw [(h₃ j).A', ha] at h1
    simpa using h1
  have hb : blocks (diagonal (m.a v)) (m.K v) = 0 := by simp [blocks, ha, hK]
  have hb' : blocks (diagonal (m.a v)) (m.K' v) = 0 := by simp [blocks, ha, hK']
  have hw : ∀ j, m.w j v = 0 := fun j => eq_zero_of_col (hθ.C j) fun i k => by
    have h1 : (of (θ.2.2.1 j).1.1.2.2.2.1.1 * diagonal (m.w j v) - blocks (diagonal (m.a v)) (m.K v)
        * of (θ.2.2.1 j).1.1.2.2.2.1.1) (.inl i) k + (W.2.2.1 j).1.1.2.2.2.1.1 (.inl i) k = 0 :=
      congrFun (congrFun (congrArg (fun q => q.1.1.2.2.2.1.1) (hL j)) (.inl i)) k
    rw [(h₃ j).C, hb] at h1
    simpa using h1
  have hw₂ : ∀ j, m.w' j v = 0 := fun j => by
    by_cases hj : j = Fin.last _
    · rw [hj, hw']
    refine eq_zero_of_col (hθ.C' j) fun i k => ?_
    have h1 : (of (θ.2.2.1 j).1.2.2.2.2.1.1 * diagonal (m.w' j v) - blocks (diagonal (m.a v))
        (m.K' v) * of (θ.2.2.1 j).1.2.2.2.2.1.1) (.inl i) k
          + (W.2.2.1 j).1.2.2.2.2.1.1 (.inl i) k = 0 :=
      congrFun (congrFun (congrArg (fun q => q.1.2.2.2.2.1.1) (hL j)) (.inl i)) k
    rw [(h₃ j).C' hj, hb'] at h1
    simpa using h1
  have hc : ∀ j, m.c j v = 0 := fun j => by
    have h1 : (θ.2.2.1 j).1.1.2.2.1.2 ᵥ* diagonal (m.g j v) - 0 ᵥ* of (θ.2.2.1 j).1.1.2.2.1.1
        + ((N j).std * m.o j v + m.c j v - (N j).mean * m.g j v) + (W.2.2.1 j).1.1.2.2.1.2 = 0 :=
      congrArg (fun q => q.1.1.2.2.1.2) (hL j)
    rw [(h₃ j).B, hg, ho] at h1
    simpa using h1
  have hσ₀ : m.σ 0 v = 0 := by
    have h1 : θ.2.1.1.2 ᵥ* m.K v - 0 ᵥ* of θ.2.1.1.1 + m.σ 0 v + W.2.1.1.2 = 0 :=
      congrArg (fun q => q.2.1.1.2) hv
    rw [h₂, hK] at h1
    simpa using h1
  have hσ₀' : m.σ' 0 v = 0 := by
    have h1 : θ.2.1.2.2 ᵥ* m.K' v - 0 ᵥ* of θ.2.1.2.1 + m.σ' 0 v + W.2.1.2.2 = 0 :=
      congrArg (fun q => q.2.1.2.2) hv
    rw [h₂, hK'] at h1
    simpa using h1
  have hσ : ∀ j, m.σ j v = 0 := fun j => by
    induction j using Fin.induction with
    | zero => exact hσ₀
    | succ j ih =>
      have h1 : (θ.2.2.1 j).1.1.2.2.2.2.2 ᵥ* m.K v - 0 ᵥ* of (θ.2.2.1 j).1.1.2.2.2.2.1
          + (2 : ℝ) • (m.σ j.succ v - m.σ j.castSucc v) + (W.2.2.1 j).1.1.2.2.2.2.2 = 0 :=
        congrArg (fun q => q.1.1.2.2.2.2.2) (hL j)
      rw [(h₃ j).d, hK, ih] at h1
      simpa using h1
  have hσ₂ : ∀ j, m.σ' j v = 0 := fun j => by
    induction j using Fin.induction with
    | zero => exact hσ₀'
    | succ j ih =>
      by_cases hj : j = Fin.last _
      · rw [hj, Fin.succ_last, hσ']
      have h1 : (θ.2.2.1 j).1.2.2.2.2.2.2 ᵥ* m.K' v - 0 ᵥ* of (θ.2.2.1 j).1.2.2.2.2.2.1
          + (2 : ℝ) • (m.σ' j.succ v - m.σ' j.castSucc v) + (W.2.2.1 j).1.2.2.2.2.2.2 = 0 :=
        congrArg (fun q => q.1.2.2.2.2.2.2) (hL j)
      rw [(h₃ j).d' hj, hK', ih] at h1
      simpa using h1
  have hy : m.y v = 0 := eq_zero_of_col hθ.U fun i k => by
    have h1 : (of θ.2.2.2.1.1.1 * diagonal (m.y v) - blocks (diagonal (m.a v)) (m.K v)
        * of θ.2.2.2.1.1.1) (.inl i) k + W.2.2.2.1.1.1 (.inl i) k = 0 :=
      congrFun (congrFun (congrArg (fun q => q.2.2.2.1.1.1) hv) (.inl i)) k
    rw [h₄, hb] at h1
    simpa using h1
  have hz : m.z v = 0 := eq_zero_of_col hθ.V fun i k => by
    have h1 : (of θ.2.2.2.1.2.1.1 * diagonal (m.z v) - diagonal (m.y v) * of θ.2.2.2.1.2.1.1) i k
        + W.2.2.2.1.2.1.1 i k = 0 :=
      congrFun (congrFun (congrArg (fun q => q.2.2.2.1.2.1.1) hv) i) k
    rw [h₅, hy] at h1
    simpa using h1
  exact ⟨⟨ha, hK, hK'⟩, fun j => ⟨hg j, ho j, hc j, hu j, hu' j, hw j, hw₂ j⟩,
    fun j => ⟨hσ j, hσ₂ j⟩, hy, hz⟩

/-- The vectors of the moves: the factors of the account states, the two bases, six rows for every
layer, the factors behind `C⁻` in all layers but the last, the shifts of the payment states, and the
factors of the units in front of the output. -/
private abbrev MoveVectors (h ω₁ ω₂ : Type) (l : ℕ) : Type :=
  ((h → ℝ) × Matrix h h ℝ × Matrix h h ℝ) × (Fin (l + 2) → Fin 6 → h → ℝ) ×
    (Fin (l + 1) → h → ℝ) × ((Fin (l + 3) → h → ℝ) × (Fin (l + 2) → h → ℝ)) × (ω₁ → ℝ) × (ω₂ → ℝ)

/-- A family of rows with one more row, which is zero. -/
private def extend (h : Type) (n : ℕ) : (Fin n → h → ℝ) →ₗ[ℝ] (Fin (n + 1) → h → ℝ) where
  toFun f := Fin.snoc (α := fun _ => h → ℝ) f 0
  map_add' f f' := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
  map_smul' c f := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

/-- The numbers of the moves for these vectors. The last factors behind `C⁻` and the last shift of
`p⁻` are zero, because nothing reads the last states `p⁻`. -/
private def numbers (h ω₁ ω₂ : Type) (l : ℕ) : Numbers (MoveVectors h ω₁ ω₂ l) h ω₁ ω₂ l :=
  let r (j : Fin (l + 2)) (k : Fin 6) : MoveVectors h ω₁ ω₂ l →ₗ[ℝ] h → ℝ :=
    { toFun := fun v => v.2.1 j k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  { a := .fst ℝ _ _ ∘ₗ .fst ℝ _ _
    K := .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .fst ℝ _ _
    K' := .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .fst ℝ _ _
    g := fun j => r j 0
    o := fun j => r j 1
    c := fun j => r j 2
    u := fun j => r j 3
    u' := fun j => r j 4
    w := fun j => r j 5
    w' := fun j => .proj j ∘ₗ extend h (l + 1) ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _
    σ := fun j => .proj j ∘ₗ .fst ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _
    σ' := fun j => .proj j ∘ₗ extend h (l + 2) ∘ₗ .snd ℝ _ _ ∘ₗ .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ
      .snd ℝ _ _ ∘ₗ .snd ℝ _ _
    y := .fst ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _
    z := .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ ∘ₗ .snd ℝ _ _ }

/-- The changes that no output sees along a line: the weights without effect, the move *Softmax*,
the readers in the first layer, and the last `D⁺`. -/
private abbrev LineVectors (θ : MultiGinParams e h ω₁ ω₂ κ l) : Type :=
  UnusedWeights h ω₁ ω₂ κ × ((ω₂ → ℝ) × ℝ) ×
    (((h → LinearMap.ker (of θ.2.1.1.1).mulVecLin) × (h → LinearMap.ker (of θ.2.1.1.1).mulVecLin)) ×
      ((h → LinearMap.ker (of θ.2.1.2.1).mulVecLin) ×
        (h → LinearMap.ker (of θ.2.1.2.1).mulVecLin))) ×
    (h → LinearMap.ker (of fun j i => θ.2.2.2.1.1.1 (.inr (.inr i)) j).mulVecLin)

/-- The sum of these changes. -/
private def lineVel (θ : MultiGinParams e h ω₁ ω₂ κ l) :
    LineVectors θ →ₗ[ℝ] MultiGinParams e h ω₁ ω₂ κ l :=
  (unusedVel e h ω₁ ω₂ κ l).coprod <| (softmaxVel e h ω₁ ω₂ κ l).coprod <|
    (firstVel ω₁ ω₂ κ l θ.2.1).coprod (unreadVel e κ l θ.2.2.2.1.1.1)

omit [Fintype e] [Fintype ω₁] [Fintype ω₂] [Fintype κ] [DecidableEq h] [DecidableEq ω₁]
  [DecidableEq ω₂] in
/-- These changes keep the entries from which the numbers of the moves follow. -/
private theorem keepsLayer_lineVel (θ : MultiGinParams e h ω₁ ω₂ κ l) (x : LineVectors θ)
    (j : Fin (l + 2)) : KeepsLayer j ((lineVel θ x).2.2.1 j) := by
  have h1 : KeepsLayer (Fin.last (l + 1)) (((0, (0, 0, 0, x.1.2.1)), 0) : MultiGinLayer h) :=
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun h => absurd rfl h, fun h => absurd rfl h,
      fun _ => rfl, fun _ => rfl⟩
  have h2 : ∀ n n', KeepsLayer (0 : Fin (l + 2)) ((readerChange h n, readerChange h n'), 0) :=
    fun n n' => ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun _ _ => rfl, fun _ => rfl,
      fun h => absurd h Fin.zero_ne_one, fun h => absurd h Fin.zero_ne_one⟩
  have h3 : ∀ D : h → h → ℝ,
      KeepsLayer (Fin.last (l + 1)) ((((0, 0, 0, 0, (D, 0)), 0), 0) : MultiGinLayer h) := fun D =>
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, fun h => absurd rfl h, fun h => absurd rfl h,
      fun _ => rfl, fun _ => rfl⟩
  exact ((h1.single j).add (.zero j)).add ((KeepsLayer.zero j).add (((h2 _ _).single j).add
    ((h3 _).single j)))

omit [Fintype h] [DecidableEq h] in
/-- Different changes of the readers are different. -/
private theorem kernelVel_eq_zero {ι : Type} [Fintype h] {p : (ι → h → ℝ) × (h → ℝ)}
    {n : h → LinearMap.ker (of p.1).mulVecLin} (hn : kernelVel p n = 0) : n = 0 :=
  funext fun j => Subtype.ext <| funext fun i => congrFun (congrFun (congrArg Prod.fst hn) i) j

omit [Fintype e] [Fintype ω₁] [Fintype ω₂] [Fintype κ] [DecidableEq h] [DecidableEq ω₁]
  [DecidableEq ω₂] in
/-- Different changes along lines are different. -/
private theorem eq_zero_of_lineVel [Nonempty κ] (θ : MultiGinParams e h ω₁ ω₂ κ l)
    {x : LineVectors θ} (hx : lineVel θ x = 0) : x = 0 := by
  obtain ⟨⟨f, F, O⟩, ⟨b, c⟩, ⟨⟨n₁, n₂⟩, n₃, n₄⟩, d⟩ := x
  let X : MultiGinLayer h := ((0, (0, 0, 0, F)), 0)
  let Y : MultiGinLayer h := ((readerChange h (kernelVel θ.2.1.1 n₁, kernelVel θ.2.1.1 n₂),
    readerChange h (kernelVel θ.2.1.2 n₃, kernelVel θ.2.1.2 n₄)), 0)
  let Z : MultiGinLayer h := (((0, 0, 0, 0, (fun i => (d i).1, 0)), 0), 0)
  let s (j : Fin (l + 2)) (X : MultiGinLayer h) : Fin (l + 2) → MultiGinLayer h := Pi.single j X
  have hL : ∀ j, s (Fin.last _) X j + 0 + (0 + (s 0 Y j + s (Fin.last _) Z j)) = 0 := fun j =>
    congrFun (congrArg (fun q => q.2.2.1) hx) j
  have h0 : Y = 0 := by
    simpa [s, Pi.single_eq_of_ne (Fin.last_pos (n := l)).ne] using hL 0
  have h1 : X + Z = 0 := by
    simpa [s, Pi.single_eq_of_ne (Fin.last_pos (n := l)).ne'] using hL (Fin.last _)
  have hF : F = 0 := by simpa [X, Z] using congrArg (fun q => q.1.2.2.2.2) h1
  have hd : d = 0 := funext fun i => Subtype.ext <| by
    simpa [X, Z] using congrFun (congrArg (fun q => q.1.1.2.2.2.2.1) h1) i
  have hf : 0 + f + (0 + (0 + 0)) = 0 := congrArg (fun q => q.1.1) hx
  have hO : 0 + O + (0 + (0 + 0)) = 0 := congrArg (fun q => q.2.2.2.2) hx
  have hb : 0 + 0 + ((fun i _ => b i) + (0 + 0)) = (0 : ω₂ → κ → ℝ) :=
    congrArg (fun q => q.2.2.2.1.2.2.1) hx
  have hc : 0 + 0 + ((fun _ => c) + (0 + 0)) = (0 : κ → ℝ) :=
    congrArg (fun q => q.2.2.2.1.2.2.2) hx
  simp only [zero_add, add_zero] at hf hO hb hc
  have hb : b = 0 := funext fun i => congrFun (congrFun hb i) (Classical.arbitrary κ)
  have hc : c = 0 := congrFun hc (Classical.arbitrary κ)
  have hn₁ : n₁ = 0 := kernelVel_eq_zero (congrArg (fun q => q.1.1.1) h0)
  have hn₃ : n₃ = 0 := kernelVel_eq_zero (congrArg (fun q => q.1.2.1) h0)
  have hn₂ : n₂ = 0 := kernelVel_eq_zero <| Prod.ext
    (funext fun i => congrFun (congrArg (fun q => q.1.1.2.2.2.1.1) h0) (.inr (.inr i)))
    (congrArg (fun q => q.1.1.2.2.2.1.2) h0)
  have hn₄ : n₄ = 0 := kernelVel_eq_zero <| Prod.ext
    (funext fun i => congrFun (congrArg (fun q => q.1.2.2.2.2.1.1) h0) (.inr (.inr i)))
    (congrArg (fun q => q.1.2.2.2.2.1.2) h0)
  rw [hf, hF, hO, hb, hc, hn₁, hn₂, hn₃, hn₄, hd]
  rfl

/-- **Different moves have different velocities.** -/
private theorem vel_injective [Nonempty κ] (N : Fin (l + 2) → BnStats h)
    {θ : MultiGinParams e h ω₁ ω₂ κ l} (hθ : Regular θ) :
    Function.Injective ((multiGinVel N θ (numbers h ω₁ ω₂ l)).coprod (lineVel θ)) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨⟨⟨a, K, K'⟩, r, w, ⟨σ, σ'⟩, y, z⟩, x⟩ hv
  have h0 : ∀ {E : Type} [AddGroup E], (0 + 0 + (0 + (0 + 0)) : E) = 0 := by simp
  obtain ⟨⟨ha, hK, hK'⟩, hr, hσ, hy, hz⟩ := numbers_eq_zero N hθ (numbers h ω₁ ω₂ l)
    (Fin.snoc_last (α := fun _ => h → ℝ) _ _) (Fin.snoc_last (α := fun _ => h → ℝ) _ _)
    (W := lineVel θ x) h0 h0 (keepsLayer_lineVel θ x) h0 h0 hv
  have hr' : r = 0 := funext fun j => funext fun k => by
    obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hr j
    fin_cases k
    exacts [h1, h2, h3, h4, h5, h6]
  have hw : w = 0 := funext fun j =>
    (Fin.snoc_castSucc (α := fun _ => h → ℝ) _ _ j).symm.trans (hr j.castSucc).2.2.2.2.2.2
  have hσ₂ : σ' = 0 := funext fun j =>
    (Fin.snoc_castSucc (α := fun _ => h → ℝ) _ _ j).symm.trans (hσ j.castSucc).2
  have hv0 : (((a, K, K'), r, w, (σ, σ'), y, z) : MoveVectors h ω₁ ω₂ l) = 0 := by
    rw [hr', hw, hσ₂, show a = 0 from ha, show K = 0 from hK, show K' = 0 from hK',
      show σ = 0 from funext fun j => (hσ j).1, show y = 0 from hy, show z = 0 from hz]
    rfl
  rw [hv0] at hv ⊢
  rw [LinearMap.coprod_apply, map_zero, zero_add] at hv
  have hx : x = 0 := eq_zero_of_lineVel θ hv
  rw [hx]
  rfl

end Injective

/-! ### Almost all weights, and the theorem -/

/-- An entry of the weights is not zero at almost all weights. -/
private theorem ae_entry {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasureSpace P] [HaarVolume P] (f : P → ℝ)
    (h₁ : ∀ x y, f (x + y) = f x + f y) (h₂ : ∀ (c : ℝ) x, f (c • x) = c * f x) {p₀ : P}
    (hp : f p₀ ≠ 0) : ∀ᵐ θ : P, f θ ≠ 0 :=
  ae_volume_apply_ne_zero { toFun := f, map_add' := h₁, map_smul' := h₂ } hp

/-- Almost all weights are regular. -/
private theorem ae_regular [DecidableEq h] [Nonempty h] [Nonempty ω₁] :
    ∀ᵐ θ : MultiGinParams e h ω₁ ω₂ κ l, Regular θ := by
  let P := MultiGinParams e h ω₁ ω₂ κ l
  let i : h := Classical.arbitrary h
  have e (f : P → ℝ) (h₁ : ∀ x y, f (x + y) = f x + f y) (h₂ : ∀ (c : ℝ) x, f (c • x) = c * f x)
      (hf : f 1 ≠ 0) : ∀ᵐ θ : P, f θ ≠ 0 := ae_entry f h₁ h₂ hf
  have h1 : ∀ᵐ θ : P, ∀ i, θ.1.2.2 i ≠ 0 := ae_all_iff.2 fun i =>
    e (fun θ => θ.1.2.2 i) (fun _ _ => rfl) (fun _ _ => rfl) one_ne_zero
  have h2 : ∀ᵐ θ : P, ∀ j i, (θ.2.2.1 j).2.1 i ≠ 0 := ae_all_iff.2 fun j => ae_all_iff.2 fun i =>
    e (fun θ => (θ.2.2.1 j).2.1 i) (fun _ _ => rfl) (fun _ _ => rfl) one_ne_zero
  have h3 : ∀ᵐ θ : P, ∀ j k, (θ.2.2.1 j).1.1.2.1.1 i k ≠ 0 :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun k =>
      e (fun θ => (θ.2.2.1 j).1.1.2.1.1 i k) (fun _ _ => rfl) (fun _ _ => rfl) one_ne_zero
  have h4 : ∀ᵐ θ : P, ∀ j k, (θ.2.2.1 j).1.2.2.1.1 i k ≠ 0 :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun k =>
      e (fun θ => (θ.2.2.1 j).1.2.2.1.1 i k) (fun _ _ => rfl) (fun _ _ => rfl) one_ne_zero
  have h5 : ∀ᵐ θ : P, ∀ j k, (θ.2.2.1 j).1.1.2.2.2.1.1 (.inl i) k ≠ 0 :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun k =>
      e (fun θ => (θ.2.2.1 j).1.1.2.2.2.1.1 (.inl i) k) (fun _ _ => rfl) (fun _ _ => rfl)
        one_ne_zero
  have h6 : ∀ᵐ θ : P, ∀ j k, (θ.2.2.1 j).1.2.2.2.2.1.1 (.inl i) k ≠ 0 :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun k =>
      e (fun θ => (θ.2.2.1 j).1.2.2.2.2.1.1 (.inl i) k) (fun _ _ => rfl) (fun _ _ => rfl)
        one_ne_zero
  have h7 : ∀ᵐ θ : P, ∀ k, θ.2.2.2.1.1.1 (.inl i) k ≠ 0 := ae_all_iff.2 fun k =>
    e (fun θ => θ.2.2.2.1.1.1 (.inl i) k) (fun _ _ => rfl) (fun _ _ => rfl) one_ne_zero
  have h8 : ∀ᵐ θ : P, ∀ k, θ.2.2.2.1.2.1.1 (Classical.arbitrary ω₁) k ≠ 0 :=
    ae_all_iff.2 fun k => e (fun θ => θ.2.2.2.1.2.1.1 (Classical.arbitrary ω₁) k)
      (fun _ _ => rfl) (fun _ _ => rfl) one_ne_zero
  -- the two matrices `P` of the second layer are `1` for some weights
  let D : DirectionParams h := ((fun i j => (1 : Matrix h h ℝ) i j, 0), 0, 0, 0, 0)
  let p₀ : P := (0, 0, fun _ => ((D, D), 0), 0)
  have hD : ((1 : Matrix h h ℝ)).det ≠ 0 := by simp
  have h9 : ∀ᵐ θ : P, (of (θ.2.2.1 1).1.1.1.1).det ≠ 0 := ae_volume_det_ne_zero (p₀ := p₀)
    { toFun := fun θ => of (θ.2.2.1 1).1.1.1.1, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl } hD
  have h10 : ∀ᵐ θ : P, (of (θ.2.2.1 1).1.2.1.1).det ≠ 0 := ae_volume_det_ne_zero (p₀ := p₀)
    { toFun := fun θ => of (θ.2.2.1 1).1.2.1.1, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl } hD
  filter_upwards [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10] with θ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨h1, h2, h9, h10, fun j k => ⟨_, h3 j k⟩, fun j k => ⟨_, h4 j k⟩, fun j k => ⟨_, h5 j k⟩,
    fun j k => ⟨_, h6 j k⟩, fun k => ⟨_, h7 k⟩, fun k => ⟨_, h8 k⟩⟩

/-- A matrix with `m` rows is zero on a space that has at least `n - m` dimensions. -/
private theorem le_finrank_ker {ι : Type} [Fintype ι] (A : Matrix ι h ℝ) :
    Fintype.card h - Fintype.card ι ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 := Submodule.finrank_le (LinearMap.range A.mulVecLin)
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  omega

/-- The number of moves is at least the number of the paper. -/
private theorem le_finrank_moves (θ : MultiGinParams e h ω₁ ω₂ κ l) :
    multiGinCount (Fintype.card e) (Fintype.card h) (l + 2) (Fintype.card ω₁) (Fintype.card ω₂)
      (Fintype.card κ) ≤ Module.finrank ℝ (MoveVectors h ω₁ ω₂ l × LineVectors θ) := by
  have h1 := Nat.mul_le_mul_left (Fintype.card h) (le_finrank_ker (of θ.2.1.1.1))
  have h2 := Nat.mul_le_mul_left (Fintype.card h) (le_finrank_ker (of θ.2.1.2.1))
  have h3 := Nat.mul_le_mul_left (Fintype.card h)
    (le_finrank_ker (of fun j i => θ.2.2.2.1.1.1 (.inr (.inr i)) j))
  have h4 : 2 * (l + 2) - 1 = 2 * l + 3 := by omega
  rw [multiGinCount, h4]
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_matrix,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    smul_eq_mul, mul_one]
  nlinarith

/-- **Theorem 2 for Multi-GIN:** a lower bound for the number of redundant parameters, for almost
all weights. -/
theorem ae_funDim_multiGin [Nonempty e] [Nonempty h] [Nonempty ω₁] [Nonempty ω₂] [Nonempty κ]
    (N : Fin (l + 2) → BnStats h) :
    ∀ᵐ θ : MultiGinParams e h ω₁ ω₂ κ l, funDim (multiGin N) θ
      + multiGinCount (Fintype.card e) (Fintype.card h) (l + 2) (Fintype.card ω₁) (Fintype.card ω₂)
        (Fintype.card κ)
        ≤ Module.finrank ℝ (MultiGinParams e h ω₁ ω₂ κ l) := by
  classical
  filter_upwards [ae_regular] with θ hθ
  refine le_trans (Nat.add_le_add_left (le_finrank_moves θ) _)
    (funDim_add_le_of_injective _ (vel_injective N hθ) fun ⟨v, x⟩ => Submodule.add_mem _ ?_ ?_)
  · obtain ⟨G, G', hG⟩ := exists_basisCurve ((numbers h ω₁ ω₂ l).K v)
    obtain ⟨Q, Q', hQ⟩ := exists_basisCurve ((numbers h ω₁ ω₂ l).K' v)
    refine mem_invisible_of_curve _ ?_ (hasDerivAt_multiGinMove N θ _ v hG hQ)
      (.of_forall fun t => multiGin_multiGinMove N θ _ v (hG.mul_eq_one t) (hQ.mul_eq_one t) t)
    rw [hG.zero, hG.zero', hQ.zero, hQ.zero', multiGinMove_zero]
  · refine Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ ?_))
    · exact mem_invisible_of_line fun t Γ => by rw [← map_smul]; exact multiGin_unusedVel N θ _ Γ
    · exact mem_invisible_of_line fun t Γ => by rw [← map_smul]; exact multiGin_softmaxVel N θ _ Γ
    · exact mem_invisible_of_line fun t Γ => by rw [← map_smul]; exact multiGin_firstVel N θ _ Γ
    · exact mem_invisible_of_line fun t Γ => by rw [← map_smul]; exact multiGin_unreadVel N θ _ Γ

/-- With the settings of the public code, `147,228` parameters, of which at least `55,862` are
redundant. -/
theorem multiGin_numbers (N : Fin 2 → BnStats (Fin 66)) :
    Module.finrank ℝ (MultiGinParams (Fin 6) (Fin 66) (Fin 50) (Fin 25) (Fin 2) 0) = 147228 ∧
      ∀ᵐ θ : MultiGinParams (Fin 6) (Fin 66) (Fin 50) (Fin 25) (Fin 2) 0,
        55862 ≤ redundant (multiGin N) θ := by
  have h0 : Module.finrank ℝ (MultiGinParams (Fin 6) (Fin 66) (Fin 50) (Fin 25) (Fin 2) 0)
      = 147228 := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype]
  refine ⟨h0, (ae_funDim_multiGin N).mono fun θ h => ?_⟩
  simp only [Fintype.card_fin, multiGinCount] at h
  rw [redundant]
  omega

end GraphNets
