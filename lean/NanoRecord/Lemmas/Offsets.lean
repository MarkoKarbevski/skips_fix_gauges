import SkipsLean.Imports

/-!
# A coefficient and its offsets

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix C, Lemma
"A coefficient and its offsets".

"Let `m, n ≥ 1`. For a column `β ∈ ℝᵐ`, a number `b` and a matrix `Δ ∈ ℝ^{m×n}` with the columns
`Δ_1, …, Δ_n`, let `κ_g(h) = h β + b + h Δ_g` for rows `h ∈ ℝᵐ` and `g = 1, …, n`. Two triples
`(β, b, Δ)` and `(β', b', Δ')` give the same `n` functions on an open set of `h` if and only if
there is a column `t ∈ ℝᵐ` with `β' = β + t`, `b' = b`, `Δ'_g = Δ_g − t` for all `g`. So exactly
`m` of the `m(n+1) + 1` parameters are redundant."

The columns `Δ_g` are a family `Δ : g → m → ℝ`, and "an open set" is a nonempty open set, as the
appendix says at its start.

* `coeff`: the function `κ_g`.
* `offsets_iff`: the equivalence.
* `offsetsMap`, `finrank_ker_offsetsMap`, `finrank_range_offsetsMap`: the count. The map from a
  triple to its functions is linear, its kernel has dimension `m` and its range has dimension
  `m n + 1`; the two add up to the `m(n+1) + 1` parameters of a triple.
-/

namespace NanoRecord

open Matrix

variable {m g : Type*} [Fintype m] [Fintype g]

/-- `κ_k(h) = h β + b + h Δ_k`. -/
def coeff (β : m → ℝ) (b : ℝ) (Δ : g → m → ℝ) (k : g) (h : m → ℝ) : ℝ :=
  h ⬝ᵥ β + b + h ⬝ᵥ Δ k

/-- An affine function that vanishes on a nonempty open set is zero. -/
private lemma affine_eq_zero {m : Type*} [Fintype m] (a : m → ℝ) (a₀ : ℝ) {U : Set (m → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ x ∈ U, a₀ + x ⬝ᵥ a = 0) : a = 0 ∧ a₀ = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hc : Continuous fun s : ℝ => x₀ + s • a := by fun_prop
  have hmem : (fun s : ℝ => x₀ + s • a) ⁻¹' U ∈ nhds (0 : ℝ) :=
    (hU.preimage hc).mem_nhds (by simpa using hx₀)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have hs : x₀ + (ε / 2) • a ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have h1 := h _ hs
  have h0 := h _ hx₀
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at h1
  have h2 : ε / 2 * (a ⬝ᵥ a) = 0 := by linarith
  have ha : a = 0 :=
    dotProduct_self_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (half_pos hε).ne')
  subst ha
  exact ⟨rfl, by simpa using h0⟩

omit [Fintype g] in
/-- **A coefficient and its offsets.** Two triples give the same functions on a nonempty open set
of rows `h` if and only if they differ by a shift `t` between `β` and all columns of `Δ`. -/
theorem offsets_iff [Nonempty g] (β β' : m → ℝ) (b b' : ℝ) (Δ Δ' : g → m → ℝ)
    {U : Set (m → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    (∀ h ∈ U, ∀ k, coeff β' b' Δ' k h = coeff β b Δ k h) ↔
      ∃ t : m → ℝ, β' = β + t ∧ b' = b ∧ ∀ k, Δ' k = Δ k - t := by
  constructor
  · intro h
    have key : ∀ k, (β' + Δ' k) - (β + Δ k) = 0 ∧ b' - b = 0 := fun k =>
      affine_eq_zero _ _ hU hne fun x hx => by
        have := h x hx k
        simp only [coeff] at this
        rw [dotProduct_sub, dotProduct_add, dotProduct_add]
        linarith
    obtain ⟨k₀⟩ := ‹Nonempty g›
    refine ⟨β' - β, by abel, sub_eq_zero.1 (key k₀).2, fun k => ?_⟩
    have hk := sub_eq_zero.1 (key k).1
    rw [← sub_eq_zero] at hk ⊢
    rw [← hk]
    abel
  · rintro ⟨t, rfl, rfl, ht⟩ x _ k
    simp only [coeff, ht k, dotProduct_add, dotProduct_sub]
    ring

/-- The linear map that sends a triple `(β, b, Δ)` to its functions `(k, h) ↦ κ_k(h)`. -/
def offsetsMap (m g : Type*) [Fintype m] :
    ((m → ℝ) × ℝ × (g → m → ℝ)) →ₗ[ℝ] (g → (m → ℝ) → ℝ) where
  toFun p := fun k h => coeff p.1 p.2.1 p.2.2 k h
  map_add' p q := by
    funext k h
    simp only [coeff, Prod.fst_add, Prod.snd_add, Pi.add_apply, dotProduct_add]
    ring
  map_smul' c p := by
    funext k h
    simp only [coeff, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, dotProduct_smul, smul_eq_mul,
      RingHom.id_apply]
    ring

omit [Fintype g] in
/-- **The count, kernel.** Exactly `m` parameters are redundant: the triples whose functions
vanish form a space of dimension `m`. -/
theorem finrank_ker_offsetsMap [Nonempty g] :
    Module.finrank ℝ (LinearMap.ker (offsetsMap m g)) = Fintype.card m := by
  let φ : (m → ℝ) →ₗ[ℝ] ((m → ℝ) × ℝ × (g → m → ℝ)) :=
    { toFun := fun t => (t, 0, fun _ => -t)
      map_add' := fun s t => by
        ext <;> simp [add_comm]
      map_smul' := fun a t => by
        ext <;> simp }
  have hφ : Function.Injective φ := fun s t h => congrArg Prod.fst h
  have hker : LinearMap.ker (offsetsMap m g) = LinearMap.range φ := by
    ext ⟨β, b, Δ⟩
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    have hiff := offsets_iff (g := g) 0 β 0 b (fun _ => 0) Δ isOpen_univ Set.univ_nonempty
    constructor
    · intro h
      obtain ⟨t, h1, h2, h3⟩ := hiff.1 fun x _ k => by
        have := congrFun (congrFun h k) x
        simpa [offsetsMap, coeff] using this
      refine ⟨t, ?_⟩
      have h3' : Δ = fun _ => -t := funext fun k => by rw [h3 k, zero_sub]
      rw [h1, h2, h3', zero_add]
      rfl
    · rintro ⟨t, ht⟩
      have h1 : t = β := congrArg Prod.fst ht
      have h2 : (0 : ℝ) = b := congrArg (fun p => p.2.1) ht
      have h3 : (fun _ => -t) = Δ := congrArg (fun p => p.2.2) ht
      subst h1 h2 h3
      funext k x
      simp [offsetsMap, coeff]
  rw [hker, LinearMap.finrank_range_of_inj hφ, Module.finrank_fintype_fun_eq_card]

/-- **The count, range.** The functions of all triples form a space of dimension `m n + 1`. -/
theorem finrank_range_offsetsMap [Nonempty g] :
    Module.finrank ℝ (LinearMap.range (offsetsMap m g)) = Fintype.card m * Fintype.card g + 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (offsetsMap m g)
  rw [finrank_ker_offsetsMap, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi_fintype ℝ (M := fun _ : g => m → ℝ), Module.finrank_self] at h
  simp only [Module.finrank_fintype_fun_eq_card, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at h
  rw [mul_comm (Fintype.card g)] at h
  omega

end NanoRecord
