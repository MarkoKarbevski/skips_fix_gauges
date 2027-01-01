import GraphNets.General.Graphs
import GraphNets.General.Moves
import GraphNets.General.Scale
import GraphNets.General.Volume

/-!
# Theorem 2 for Morpheus

Paper, Appendix C: "A payment `p` has `f = 111` features `x_p`, one client and one shop. The `861`
clients and `482` shops start with one trained number each. A layer computes
`c' = x̄_c A₁ + c A₂ + a`, `m' = x̄_m B₁ + m B₂ + b`,
`x_p' = (c_p C₁ + x_p C₂ + c₀) + (m_p D₁ + x_p D₂ + d₀)`, where `c_p` and `m_p` belong to the client
and the shop of `p`, and `x̄_c` and `x̄_m` are means over their payments. Two layers with `h`
numbers and a leaky ReLU between them compute `x''`, and the outputs are `x''` and `x'' R + r`."

* `morpheus`: this network.
* `ae_funDim_morpheus`: for almost all weights at least
  `4 h² + 2 h + (f + 1) h + (h + 1) h + 4 + 3 h` parameters are redundant.
* `morpheus_numbers`: `28,036` of `63,425` for the released network.
-/

-- the spaces of the parameters are products of many parts
set_option synthInstance.maxSize 2000

namespace GraphNets

open Matrix MeasureTheory

variable {φ h α σ κ : Type} [Fintype φ] [Fintype h] [Fintype α] [Fintype σ] [Fintype κ]

/-- **Payments** with their features, their clients among `α` and their shops among `σ`, and the
payment whose output is asked for. -/
structure Payments (φ α σ : Type) where
  n : ℕ
  x : Fin n → φ → ℝ
  client : Fin n → α
  shop : Fin n → σ
  payment : Fin n

/-- The parameters `((A₁, A₂, a), (B₁, B₂, b), (C₁, C₂, c₀), (D₁, D₂, d₀))` of a layer that reads
payments with `p` numbers, clients and shops with `q` numbers, and writes `h` numbers for each. -/
abbrev MorpheusLayer (p q h : Type) : Type :=
  ((p → h → ℝ) × (q → h → ℝ) × (h → ℝ)) × ((p → h → ℝ) × (q → h → ℝ) × (h → ℝ)) ×
    ((q → h → ℝ) × (p → h → ℝ) × (h → ℝ)) × ((q → h → ℝ) × (p → h → ℝ) × (h → ℝ))

/-- The states of payments, clients and shops. -/
abbrev MorpheusStates (n : ℕ) (α σ p q : Type) : Type :=
  (Fin n → p → ℝ) × (α → q → ℝ) × (σ → q → ℝ)

/-- **A layer of Morpheus.** -/
noncomputable def morpheusLayer [DecidableEq α] [DecidableEq σ] {p q : Type} [Fintype p] [Fintype q]
    (θ : MorpheusLayer p q h) (G : Payments φ α σ) (s : MorpheusStates G.n α σ p q) :
    MorpheusStates G.n α σ h h :=
  let ((A₁, A₂, a), (B₁, B₂, b), (C₁, C₂, c₀), (D₁, D₂, d₀)) := θ
  let (x, c, m) := s
  (fun i => (c (G.client i) ᵥ* of C₁ + x i ᵥ* of C₂ + c₀)
      + (m (G.shop i) ᵥ* of D₁ + x i ᵥ* of D₂ + d₀),
    fun k => average (Finset.univ.filter fun i => G.client i = k) x ᵥ* of A₁ + c k ᵥ* of A₂ + a,
    fun k => average (Finset.univ.filter fun i => G.shop i = k) x ᵥ* of B₁ + m k ᵥ* of B₂ + b)

/-- Leaky ReLU of all states. -/
noncomputable def leakyStates {n : ℕ} (s : MorpheusStates n α σ h h) : MorpheusStates n α σ h h :=
  (fun i k => leakyRelu (1 / 100) (s.1 i k), fun i k => leakyRelu (1 / 100) (s.2.1 i k),
    fun i k => leakyRelu (1 / 100) (s.2.2 i k))

/-- The parameters: the numbers of the clients and of the shops, the two layers, and `(R, r)`. -/
abbrev MorpheusParams (φ h α σ κ : Type) : Type :=
  ((α → ℝ) × (σ → ℝ)) × (MorpheusLayer φ Unit h × MorpheusLayer h h h) × ((h → κ → ℝ) × (κ → ℝ))

/-- **The fraud network of Morpheus:** the state `x''` of a payment, and `x'' R + r`. -/
noncomputable def morpheus [DecidableEq α] [DecidableEq σ] (θ : MorpheusParams φ h α σ κ)
    (G : Payments φ α σ) : h ⊕ κ → ℝ :=
  let s₀ : MorpheusStates G.n α σ φ Unit := (G.x, fun k _ => θ.1.1 k, fun k _ => θ.1.2 k)
  let x := (morpheusLayer θ.2.1.2 G (leakyStates (morpheusLayer θ.2.1.1 G s₀))).1 G.payment
  Sum.elim x (x ᵥ* of θ.2.2.1 + θ.2.2.2)

/-! ### The moves -/

/-- **The moves:** new `A₁, A₂, a, B₁, B₂, b` of layer 2; the parts `N, n` that go from `D₂, d₀` to
`C₂, c₀` in each layer; a shift and a factor for the numbers of the clients and for those of the
shops; and the factors of the units of clients, shops and payments behind layer 1. -/
private abbrev Moves (φ h : Type) : Type :=
  (((h → h → ℝ) × (h → h → ℝ) × (h → ℝ)) × ((h → h → ℝ) × (h → h → ℝ) × (h → ℝ))) ×
    (((φ → h → ℝ) × (h → ℝ)) × ((h → h → ℝ) × (h → ℝ))) × ((ℝ × ℝ) × (ℝ × ℝ)) ×
      ((h → ℝ) × (h → ℝ) × (h → ℝ))

/-- The rates of the factors that the moves give to the weights. -/
private def rates : Moves φ h → MorpheusParams φ h α σ κ
  | (_, _, ((_, e), (_, e')), (p, q, r)) =>
    ((fun _ => e, fun _ => e'),
      (((fun _ k => p k, fun _ k => p k - e, p), (fun _ k => q k, fun _ k => q k - e', q),
        (fun _ k => r k - e, fun _ k => r k, r), (fun _ k => r k - e', fun _ k => r k, r)),
       (0, 0, (fun i _ => -p i, fun i _ => -r i, 0), (fun i _ => -q i, fun i _ => -r i, 0))), 0)

/-- The numbers that the moves add to the weights. -/
private def shifts (θ : MorpheusParams φ h α σ κ) : Moves φ h → MorpheusParams φ h α σ κ
  | ((M, M'), ((N, n), (N', n')), ((s, _), (s', _)), _) =>
    ((fun _ => s, fun _ => s'),
      (((0, 0, fun k => -(s * θ.2.1.1.1.2.1 () k)), (0, 0, fun k => -(s' * θ.2.1.1.2.1.2.1 () k)),
        (0, N, fun k => n k - s * θ.2.1.1.2.2.1.1 () k),
        (0, -N, fun k => -n k - s' * θ.2.1.1.2.2.2.1 () k)),
       (M, M', (0, N', n'), (0, -N', -n'))), 0)

/-- The sum of the velocities of the moves. -/
private def velocity (θ : MorpheusParams φ h α σ κ) : Moves φ h →ₗ[ℝ] MorpheusParams φ h α σ κ where
  toFun v := rates v * θ + shifts θ v
  map_add' v w := by
    have h1 : rates (α := α) (σ := σ) (κ := κ) (v + w) = rates v + rates w := by
      simp only [rates, Prod.mk_add_mk, Pi.add_apply, Prod.mk.injEq, funext_iff, neg_add,
        add_sub_add_comm, add_zero, and_true, implies_true]
    have h2 : shifts θ (v + w) = shifts θ v + shifts θ w := by
      simp only [shifts, Prod.mk_add_mk, Pi.add_apply, Prod.mk.injEq, funext_iff, neg_add,
        add_mul, add_sub_add_comm, add_zero, and_true, implies_true]
    rw [h1, h2, add_mul, add_add_add_comm]
  map_smul' c v := by
    have h1 : rates (α := α) (σ := σ) (κ := κ) (c • v) = c • rates v := by
      simp only [rates, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Prod.mk.injEq,
        funext_iff, smul_neg, smul_sub, smul_zero, and_true, implies_true]
    have h2 : shifts θ (c • v) = c • shifts θ v := by
      simp only [shifts, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Prod.mk.injEq,
        funext_iff, smul_neg, smul_sub, smul_zero, smul_mul_assoc, and_true, implies_true]
    rw [h1, h2, RingHom.id_apply, smul_add, smul_mul_assoc]

/-- **The moves in layer 1.** Here `f` and `f'` are the factors of the numbers of the clients and of
the shops, `s` and `s'` their shifts, and `p, q, r` the factors of the units. -/
private noncomputable def move₁ (p q r : h → ℝ) (f f' s s' : ℝ) (N : φ → h → ℝ) (n : h → ℝ) :
    MorpheusLayer φ Unit h → MorpheusLayer φ Unit h
  | ((A₁, A₂, a), (B₁, B₂, b), (C₁, C₂, c₀), (D₁, D₂, d₀)) =>
    ((fun i k => p k * A₁ i k, fun i k => p k * (f⁻¹ * A₂ i k), fun k => p k * (a k - s * A₂ () k)),
      (fun i k => q k * B₁ i k, fun i k => q k * (f'⁻¹ * B₂ i k),
        fun k => q k * (b k - s' * B₂ () k)),
      (fun i k => r k * (f⁻¹ * C₁ i k), fun i k => r k * (C₂ i k + N i k),
        fun k => r k * (c₀ k + n k - s * C₁ () k)),
      (fun i k => r k * (f'⁻¹ * D₁ i k), fun i k => r k * (D₂ i k - N i k),
        fun k => r k * (d₀ k - n k - s' * D₁ () k)))

/-- **The moves in layer 2,** with any new weights `M` and `M'` for the clients and the shops. -/
private noncomputable def move₂ (p q r : h → ℝ) (N : h → h → ℝ) (n : h → ℝ)
    (M M' : (h → h → ℝ) × (h → h → ℝ) × (h → ℝ)) : MorpheusLayer h h h → MorpheusLayer h h h
  | (_, _, (C₁, C₂, c₀), (D₁, D₂, d₀)) =>
    (M, M', (fun i k => (p i)⁻¹ * C₁ i k, fun i k => (r i)⁻¹ * (C₂ i k + N i k),
        fun k => c₀ k + n k),
      (fun i k => (q i)⁻¹ * D₁ i k, fun i k => (r i)⁻¹ * (D₂ i k - N i k), fun k => d₀ k - n k))

omit [Fintype h] [Fintype α] [Fintype σ] in
/-- After the moves in layer 1 the states are the old ones times the factors of the units. -/
private theorem layer_move₁ [DecidableEq α] [DecidableEq σ] (G : Payments φ α σ) (c : α → ℝ)
    (m : σ → ℝ) (p q r : h → ℝ) {f f' : ℝ} (hf : f ≠ 0) (hf' : f' ≠ 0) (s s' : ℝ)
    (N : φ → h → ℝ) (n : h → ℝ) (θ : MorpheusLayer φ Unit h) :
    morpheusLayer (move₁ p q r f f' s s' N n θ) G
        (G.x, fun k _ => f * (c k + s), fun k _ => f' * (m k + s'))
      = let S := morpheusLayer θ G (G.x, fun k _ => c k, fun k _ => m k)
        (fun i k => r k * S.1 i k, fun i k => p k * S.2.1 i k, fun i k => q k * S.2.2 i k) := by
  have e : ∀ (x : φ → ℝ) (M N : φ → h → ℝ) (k : h),
      (x ᵥ* of fun i k => M i k + N i k) k = (x ᵥ* of M) k + (x ᵥ* of N) k :=
    fun x M N k => congrFun (vecMul_add (of M) (of N) x) k
  have e' : ∀ (x : φ → ℝ) (M N : φ → h → ℝ) (k : h),
      (x ᵥ* of fun i k => M i k - N i k) k = (x ᵥ* of M) k - (x ᵥ* of N) k :=
    fun x M N k => congrFun (vecMul_sub (of M) (of N) x) k
  have e1 : ∀ (z : ℝ) (M : Unit → h → ℝ) (k : h), ((fun _ => z) ᵥ* of M) k = z * M () k := by
    intro z M k
    simp [vecMul, dotProduct]
  simp only [move₁, morpheusLayer, Prod.mk.injEq, funext_iff, Pi.add_apply, e, e', e1,
    vecMul_mul_col]
  refine ⟨fun i k => ?_, fun i k => ?_, fun i k => ?_⟩ <;> field_simp <;> ring

omit [Fintype φ] [Fintype α] [Fintype σ] in
/-- After the moves in layer 2 it computes the same states of the payments from the states with the
factors as before from the states without them. -/
private theorem layer_move₂ [DecidableEq α] [DecidableEq σ] (G : Payments φ α σ)
    (S : MorpheusStates G.n α σ h h) {p q r : h → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hr : ∀ i, 0 < r i) (N : h → h → ℝ) (n : h → ℝ) (M M' : (h → h → ℝ) × (h → h → ℝ) × (h → ℝ))
    (θ : MorpheusLayer h h h) :
    (morpheusLayer (move₂ p q r N n M M' θ) G (leakyStates (fun i k => r k * S.1 i k,
      fun i k => p k * S.2.1 i k, fun i k => q k * S.2.2 i k))).1
        = (morpheusLayer θ G (leakyStates S)).1 := by
  simp only [move₂, morpheusLayer, leakyStates, leakyRelu_mul, hp, hq, hr, vecMul_inv_mul_row hp,
    vecMul_inv_mul_row hq, vecMul_inv_mul_row hr]
  funext i k
  simp only [Pi.add_apply, vecMul, dotProduct, of_apply, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

/-- **The moves keep all outputs.** -/
private theorem morpheus_move [DecidableEq α] [DecidableEq σ] (θ : MorpheusParams φ h α σ κ)
    (v : Moves φ h) (t : ℝ) (G : Payments φ α σ) :
    morpheus (Entries.expo (t • rates v) * (θ + t • shifts θ v)) G = morpheus θ G := by
  obtain ⟨⟨M, M'⟩, ⟨⟨N, n⟩, N', n'⟩, ⟨⟨s, e⟩, s', e'⟩, p, q, r⟩ := v
  obtain ⟨⟨c, m⟩, ⟨θ₁, θ₂⟩, R⟩ := θ
  let g : (h → ℝ) → h → ℝ := fun p k => Real.exp (t * p k)
  have hg : ∀ p k, 0 < g p k := fun p k => Real.exp_pos _
  have h1 : Entries.expo (t • rates ((M, M'), ((N, n), (N', n')), ((s, e), (s', e')), (p, q, r)))
      * (((c, m), (θ₁, θ₂), R) + t • shifts ((c, m), (θ₁, θ₂), R)
        ((M, M'), ((N, n), (N', n')), ((s, e), (s', e')), (p, q, r)))
      = (((fun k => Real.exp (t * e) * (c k + t * s), fun k => Real.exp (t * e') * (m k + t * s')),
        (move₁ (g p) (g q) (g r) (Real.exp (t * e)) (Real.exp (t * e')) (t * s) (t * s') (t • N)
          (t • n) θ₁,
        move₂ (g p) (g q) (g r) (t • N') (t • n') (θ₂.1 + t • M) (θ₂.2.1 + t • M') θ₂), R) :
          MorpheusParams φ h α σ κ) := by
    obtain ⟨⟨A₁, A₂, a⟩, ⟨B₁, B₂, b⟩, ⟨C₁, C₂, c₀⟩, D₁, D₂, d₀⟩ := θ₁
    obtain ⟨M₁, M₂, ⟨C₁', C₂', c₀'⟩, D₁', D₂', d₀'⟩ := θ₂
    simp only [rates, shifts, move₁, move₂, g, Entries.expo, Prod.ext_iff, funext_iff,
      Prod.fst_mul, Prod.snd_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_zero, Prod.snd_zero, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      Pi.zero_apply, smul_eq_mul, mul_zero, add_zero, Real.exp_zero, one_mul, mul_neg, Real.exp_add,
      Real.exp_neg, mul_add, mul_assoc, sub_eq_add_neg, add_assoc, implies_true, and_true]
  rw [h1]
  simp only [morpheus, layer_move₁ G c m _ _ _ (Real.exp_ne_zero _) (Real.exp_ne_zero _),
    layer_move₂ G _ (hg p) (hg q) (hg r)]

omit [Fintype φ] [Fintype h] [Fintype α] [Fintype σ] [Fintype κ] in
/-- The velocities of different moves are different, if the numbers of two clients and of two shops
are different, and some weights of layer 1 are not zero. -/
private theorem velocity_injective (θ : MorpheusParams φ h α σ κ) (i : φ) {k₁ k₂ : α} {j₁ j₂ : σ}
    (hc : θ.1.1 k₁ - θ.1.1 k₂ ≠ 0) (hm : θ.1.2 j₁ - θ.1.2 j₂ ≠ 0)
    (hA : ∀ k, θ.2.1.1.1.1 i k ≠ 0) (hB : ∀ k, θ.2.1.1.2.1.1 i k ≠ 0)
    (hC : ∀ k, θ.2.1.1.2.2.1.1 () k ≠ 0) : Function.Injective (velocity θ) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨⟨M, M'⟩, ⟨⟨N, n⟩, N', n'⟩, ⟨⟨s, e⟩, s', e'⟩, p, q, r⟩ h
  -- the numbers of the clients and of the shops
  have c₁ : ∀ k, e * θ.1.1 k + s = 0 := congrFun (congrArg (fun P => P.1.1) h)
  have m₁ : ∀ k, e' * θ.1.2 k + s' = 0 := congrFun (congrArg (fun P => P.1.2) h)
  have he : e = 0 := (mul_eq_zero.1 (by linear_combination c₁ k₁ - c₁ k₂)).resolve_right hc
  have he' : e' = 0 := (mul_eq_zero.1 (by linear_combination m₁ j₁ - m₁ j₂)).resolve_right hm
  subst he he'
  obtain rfl : s = 0 := by simpa using c₁ k₁
  obtain rfl : s' = 0 := by simpa using m₁ j₁
  -- the units
  obtain rfl : p = 0 := funext fun k => by
    have : p k * θ.2.1.1.1.1 i k + 0 = 0 :=
      congrFun (congrFun (congrArg (fun P => P.2.1.1.1.1) h) i) k
    simpa [hA k] using this
  obtain rfl : q = 0 := funext fun k => by
    have : q k * θ.2.1.1.2.1.1 i k + 0 = 0 :=
      congrFun (congrFun (congrArg (fun P => P.2.1.1.2.1.1) h) i) k
    simpa [hB k] using this
  obtain rfl : r = 0 := funext fun k => by
    have : (r k - 0) * θ.2.1.1.2.2.1.1 () k + 0 = 0 :=
      congrFun (congrFun (congrArg (fun P => P.2.1.1.2.2.1.1) h) ()) k
    simpa [hC k] using this
  -- the other weights
  have h1 : shifts θ ((M, M'), ((N, n), (N', n')), ((0, 0), (0, 0)), (0, 0, 0)) = 0 := by
    have h2 : rates (α := α) (σ := σ) (κ := κ)
        ((M, M'), ((N, n), (N', n')), ((0, 0), (0, 0)), (0, 0, 0)) = 0 := by
      simp only [rates, Pi.zero_apply, sub_zero, neg_zero]
      rfl
    simpa [velocity, h2] using h
  have h3 : M = 0 := congrArg (fun P => P.2.1.2.1) h1
  have h4 : M' = 0 := congrArg (fun P => P.2.1.2.2.1) h1
  have h5 : N = 0 := congrArg (fun P => P.2.1.1.2.2.1.2.1) h1
  have h6 : n = 0 := by simpa [shifts] using congrArg (fun P => P.2.1.1.2.2.1.2.2) h1
  have h7 : N' = 0 := congrArg (fun P => P.2.1.2.2.2.1.2.1) h1
  have h8 : n' = 0 := congrArg (fun P => P.2.1.2.2.2.1.2.2) h1
  simp only [h3, h4, h5, h6, h7, h8]
  rfl

/-- **Theorem 2 for Morpheus:** a lower bound for the number of redundant parameters, for almost all
weights. -/
theorem ae_funDim_morpheus [DecidableEq α] [DecidableEq σ] [Nonempty φ]
    (hα : 2 ≤ Fintype.card α) (hσ : 2 ≤ Fintype.card σ) :
    ∀ᵐ θ : MorpheusParams φ h α σ κ, funDim morpheus θ
      + (4 * Fintype.card h ^ 2 + 2 * Fintype.card h + (Fintype.card φ + 1) * Fintype.card h
        + (Fintype.card h + 1) * Fintype.card h + 4 + 3 * Fintype.card h)
        ≤ Module.finrank ℝ (MorpheusParams φ h α σ κ) := by
  obtain ⟨i⟩ := ‹Nonempty φ›
  obtain ⟨k₁, k₂, hk⟩ := Fintype.exists_pair_of_one_lt_card hα
  obtain ⟨j₁, j₂, hj⟩ := Fintype.exists_pair_of_one_lt_card hσ
  let P := MorpheusParams φ h α σ κ
  have hc := ae_volume_apply_ne_zero (P := P) (p₀ := ((Pi.single k₁ 1, 0), 0))
    { toFun := fun θ => θ.1.1 k₁ - θ.1.1 k₂
      map_add' := fun _ _ => add_sub_add_comm _ _ _ _
      map_smul' := fun _ _ => (mul_sub _ _ _).symm } (by simp [hk.symm])
  have hm := ae_volume_apply_ne_zero (P := P) (p₀ := ((0, Pi.single j₁ 1), 0))
    { toFun := fun θ => θ.1.2 j₁ - θ.1.2 j₂
      map_add' := fun _ _ => add_sub_add_comm _ _ _ _
      map_smul' := fun _ _ => (mul_sub _ _ _).symm } (by simp [hj.symm])
  have hA := ae_all_iff.2 fun k : h => ae_volume_apply_ne_zero (P := P) (p₀ := 1)
    ⟨⟨fun θ => θ.2.1.1.1.1 i k, fun _ _ => rfl⟩, fun _ _ => rfl⟩ one_ne_zero
  have hB := ae_all_iff.2 fun k : h => ae_volume_apply_ne_zero (P := P) (p₀ := 1)
    ⟨⟨fun θ => θ.2.1.1.2.1.1 i k, fun _ _ => rfl⟩, fun _ _ => rfl⟩ one_ne_zero
  have hC := ae_all_iff.2 fun k : h => ae_volume_apply_ne_zero (P := P) (p₀ := 1)
    ⟨⟨fun θ => θ.2.1.1.2.2.1.1 () k, fun _ _ => rfl⟩, fun _ _ => rfl⟩ one_ne_zero
  filter_upwards [hc, hm, hA, hB, hC] with θ hc hm hA hB hC
  have h1 := funDim_add_le_of_injective (F := morpheus) (velocity θ)
    (velocity_injective θ i hc hm hA hB hC) fun v =>
      mem_invisible_of_scale (rates v) (shifts θ v) (morpheus_move θ v)
  refine le_trans (Nat.add_le_add_left (le_of_eq ?_) _) h1
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one]
  ring

/-- The released network has `63,425` parameters, of which at least `28,036` are redundant. -/
theorem morpheus_numbers :
    Module.finrank ℝ (MorpheusParams (Fin 111) (Fin 64) (Fin 861) (Fin 482) (Fin 2)) = 63425 ∧
      ∀ᵐ θ : MorpheusParams (Fin 111) (Fin 64) (Fin 861) (Fin 482) (Fin 2),
        28036 ≤ redundant morpheus θ := by
  have h1 : Module.finrank ℝ (MorpheusParams (Fin 111) (Fin 64) (Fin 861) (Fin 482) (Fin 2))
      = 63425 := by
    simp [Module.finrank_prod, Module.finrank_pi_fintype]
  refine ⟨h1, ?_⟩
  filter_upwards [ae_funDim_morpheus (φ := Fin 111) (h := Fin 64) (α := Fin 861) (σ := Fin 482)
    (κ := Fin 2) (by simp) (by simp)] with θ h
  rw [h1] at h
  simp only [Fintype.card_fin] at h
  rw [redundant, h1]
  omega

end GraphNets
