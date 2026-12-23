import SkipsLean.PositionDepth.Defs

/-!
# Generic queries and keys with a position kernel

For a kernel with `K(t, s) ≠ 0` for any two different tokens, almost all query and key matrices make
the matrices `Γ_i(t, s) = W_{Q,i} K(t, s) W_{K,i}^⊤ / √d_h` and `Γ_i(s, t)^⊤` linearly independent
over `ℚ`. The rotations of rotary embeddings and the kernel `1` are such kernels, when the
heads have positive width.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d : Type*} [Fintype T] [Fintype d] [DecidableEq d]

/-- Helper: the queries and keys of the heads as one vector. -/
private abbrev QKVec_gw (H dh d : Type*) := (Fin 2 × H × dh × d) → ℝ

omit [DecidableEq d] in
private theorem analytic_entry_gw {H dh : Type} [Fintype H] [Fintype dh]
    (p : Fin 2 × H × dh × d) : AnalyticOnNhd ℝ (fun x : QKVec_gw H dh d => x p) Set.univ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × H × dh × d => ℝ) p).analyticOnNhd _

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: an entry of `Γ(t, s)` as a polynomial in the entries of the queries and keys. -/
private theorem kernelProd_apply_gw {dh : Type} [Fintype dh] (K : T → T → Matrix dh dh ℝ)
    (WQ WK : Matrix d dh ℝ) (t s : T) (a b : d) :
    kernelProd K WQ WK t s a b
      = (Real.sqrt (Fintype.card dh))⁻¹ * ∑ j, (∑ l, WQ a l * K t s l j) * WK b j := by
  simp only [kernelProd, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]

omit [Fintype T] in
/-- Helper: the statement for two tokens, with `A = K(t, s) ≠ 0` and `B = K(s, t) ≠ 0`. -/
private theorem ae_linearIndependent_pair_gw {H dh : Type} [Fintype H] [Fintype dh] [Nonempty dh]
    (hd : 2 ≤ Fintype.card d) (K : T → T → Matrix dh dh ℝ) (t s : T) (hA : K t s ≠ 0)
    (hB : K s t ≠ 0) :
    ∀ᵐ x : QKVec_gw H dh d, LinearIndependent ℚ
      (Sum.elim
        (fun i => kernelProd K (Matrix.of fun a k => x (0, i, k, a))
          (Matrix.of fun a k => x (1, i, k, a)) t s)
        fun i => (kernelProd K (Matrix.of fun a k => x (0, i, k, a))
          (Matrix.of fun a k => x (1, i, k, a)) s t)ᵀ) := by
  classical
  obtain ⟨p, q, hpq⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card d)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (Real.sqrt (Fintype.card dh))⁻¹ := ⟨_, rfl⟩
  have hc : c ≠ 0 := by
    rw [hcdef]
    exact inv_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  let G : QKVec_gw H dh d → H ⊕ H → Matrix d d ℝ := fun x => Sum.elim
    (fun i => kernelProd K (Matrix.of fun a k => x (0, i, k, a))
      (Matrix.of fun a k => x (1, i, k, a)) t s)
    fun i => (kernelProd K (Matrix.of fun a k => x (0, i, k, a))
      (Matrix.of fun a k => x (1, i, k, a)) s t)ᵀ
  -- the entry `(a, b)` of a rational relation
  let E : (H ⊕ H → ℚ) → d → d → QKVec_gw H dh d → ℝ := fun g a b x =>
    ∑ i, ((g (Sum.inl i) : ℝ) * (c * ∑ j, (∑ l, x (0, i, l, a) * K t s l j) * x (1, i, j, b))
      + (g (Sum.inr i) : ℝ) * (c * ∑ j, (∑ l, x (0, i, l, b) * K s t l j) * x (1, i, j, a)))
  have hentry : ∀ g x a b, (∑ r, g r • G x r) a b = E g a b x := by
    intro g x a b
    rw [Matrix.sum_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [G, Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, Matrix.transpose_apply,
      kernelProd_apply_gw, Matrix.of_apply, Rat.smul_def, hcdef]
  have hana : ∀ g a b, AnalyticOnNhd ℝ (E g a b) Set.univ := by
    intro g a b
    have h1 : ∀ (M : Matrix dh dh ℝ) (i : H) (a b : d), AnalyticOnNhd ℝ
        (fun x : QKVec_gw H dh d => ∑ j, (∑ l, x (0, i, l, a) * M l j) * x (1, i, j, b))
        Set.univ := fun M i a b => Finset.analyticOnNhd_fun_sum _ fun j _ =>
      (Finset.analyticOnNhd_fun_sum _ fun l _ =>
        (analytic_entry_gw _).mul analyticOnNhd_const).mul (analytic_entry_gw _)
    exact Finset.analyticOnNhd_fun_sum _ fun i _ =>
      (analyticOnNhd_const.mul (analyticOnNhd_const.mul (h1 _ i a b))).add
        (analyticOnNhd_const.mul (analyticOnNhd_const.mul (h1 _ i b a)))
  -- the witness: one nonzero query entry in row `p`, one nonzero key entry in row `q`
  let wit : H → dh → dh → QKVec_gw H dh d := fun i₀ k₀ k₁ r =>
    if r = (0, i₀, k₀, p) ∨ r = (1, i₀, k₁, q) then 1 else 0
  have w0 : ∀ i₀ k₀ k₁ i k a, wit i₀ k₀ k₁ (0, i, k, a)
      = if i = i₀ ∧ k = k₀ ∧ a = p then 1 else 0 := by
    intro i₀ k₀ k₁ i k a
    simp [wit, Prod.ext_iff]
  have w1 : ∀ i₀ k₀ k₁ i k a, wit i₀ k₀ k₁ (1, i, k, a)
      = if i = i₀ ∧ k = k₁ ∧ a = q then 1 else 0 := by
    intro i₀ k₀ k₁ i k a
    simp [wit, Prod.ext_iff]
  have hs : ∀ (M : Matrix dh dh ℝ) i₀ k₀ k₁ i a b,
      ∑ j, (∑ l, wit i₀ k₀ k₁ (0, i, l, a) * M l j) * wit i₀ k₀ k₁ (1, i, j, b)
        = if i = i₀ ∧ a = p ∧ b = q then M k₀ k₁ else 0 := by
    intro M i₀ k₀ k₁ i a b
    simp only [w0, w1]
    rw [Finset.sum_eq_single k₁]
    · rw [Finset.sum_eq_single k₀]
      · by_cases h1 : i = i₀ <;> by_cases h2 : a = p <;> by_cases h3 : b = q <;> simp [h1, h2, h3]
      · intro l _ hl
        simp [hl]
      · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hqp : q ≠ p := hpq.symm
  -- one rational relation at a time
  have hrel : ∀ g : H ⊕ H → ℚ, g ≠ 0 → ∀ᵐ x : QKVec_gw H dh d, ∑ r, g r • G x r ≠ 0 := by
    intro g hg
    -- a head with a nonzero coefficient
    obtain ⟨i₀, hi₀⟩ : ∃ i, g (Sum.inl i) ≠ 0 ∨ g (Sum.inr i) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hg (funext fun r => by rcases r with i | i; exacts [(hcon i).1, (hcon i).2])
    have hex : ∀ M : Matrix dh dh ℝ, M ≠ 0 → ∃ k₀ k₁, M k₀ k₁ ≠ 0 := by
      intro M hM
      by_contra hcon
      push Not at hcon
      exact hM (Matrix.ext hcon)
    rcases hi₀ with h | h
    · obtain ⟨k₀, k₁, hk⟩ := hex _ hA
      have := ae_ne_zero_of_analytic volume (hana g p q) ⟨wit i₀ k₀ k₁, by
        simp only [E, hs, hpq, hqp, and_false, ite_false, mul_zero, add_zero, and_self,
          and_true, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact mul_ne_zero (Rat.cast_ne_zero.2 h) (mul_ne_zero hc hk)⟩
      filter_upwards [this] with x hx h0
      exact hx (by rw [← hentry g x p q, h0]; rfl)
    · obtain ⟨k₀, k₁, hk⟩ := hex _ hB
      have := ae_ne_zero_of_analytic volume (hana g q p) ⟨wit i₀ k₀ k₁, by
        simp only [E, hs, hpq, hqp, and_false, ite_false, mul_zero, zero_add, and_self,
          and_true, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        exact mul_ne_zero (Rat.cast_ne_zero.2 h) (mul_ne_zero hc hk)⟩
      filter_upwards [this] with x hx h0
      exact hx (by rw [← hentry g x q p, h0]; rfl)
  -- all rational relations together
  have hall : ∀ᵐ x : QKVec_gw H dh d, ∀ g : H ⊕ H → ℚ, g ≠ 0 → ∑ r, g r • G x r ≠ 0 := by
    rw [ae_all_iff]
    intro g
    by_cases hg : g = 0
    · exact Filter.Eventually.of_forall fun x h => absurd hg h
    · filter_upwards [hrel g hg] with x hx _
      exact hx
  filter_upwards [hall] with x hx
  rw [Fintype.linearIndependent_iff]
  intro g h0
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr⟩ := hcon
  exact hx g (fun e => hr (congrFun e r)) h0

/-- **Generic queries and keys.** Let `d ≥ 2`, and let the kernel not vanish at any two different
tokens. Then at almost all query and key matrices, written as one vector `x` with `x (0, i, k, a)`
the entry `(a, k)` of the query matrix of head `i` and `x (1, i, k, a)` that of its key matrix, the
matrices `Γ_i(t, s)` and `Γ_i(s, t)^⊤` of any two different tokens are linearly independent over
`ℚ`. -/
theorem ae_linearIndependent_kernelProd {H dh : Type} [Fintype H] [Fintype dh] [Nonempty dh]
    (hd : 2 ≤ Fintype.card d) (K : T → T → Matrix dh dh ℝ) (hK : ∀ t s, t ≠ s → K t s ≠ 0) :
    ∀ᵐ x : (Fin 2 × H × dh × d) → ℝ, ∀ t s : T, t ≠ s → LinearIndependent ℚ
      (Sum.elim
        (fun i => kernelProd K (Matrix.of fun a k => x (0, i, k, a))
          (Matrix.of fun a k => x (1, i, k, a)) t s)
        fun i => (kernelProd K (Matrix.of fun a k => x (0, i, k, a))
          (Matrix.of fun a k => x (1, i, k, a)) s t)ᵀ) := by
  -- finitely many pairs of tokens
  refine ae_all_iff.2 fun t => ae_all_iff.2 fun s => ?_
  by_cases hts : t = s
  · exact Filter.Eventually.of_forall fun x h => absurd hts h
  · filter_upwards [ae_linearIndependent_pair_gw (H := H) hd K t s (hK t s hts)
      (hK s t (Ne.symm hts))] with x hx _
    exact hx

end Skips
