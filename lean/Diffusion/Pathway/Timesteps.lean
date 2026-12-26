import Diffusion.Pathway.Defs
import Diffusion.General.Generic
import Mathlib.Algebra.Module.Submodule.Union

/-!
# The pathway at finitely many timesteps

Paper, Lemma 9 (iv): "Let `τ` take pairwise different values at `t_1, …, t_S`, `S ≤ d_c`. For almost
all `A`, `a`, `B` and `b`, and also without biases, the rows `φ(t_1), …, φ(t_S)` are linearly
independent."

"The minors of the matrix with the rows `φ(t_j)` are analytic in the weights, so one choice
suffices": `exists_linearIndependent_pathway`.
-/

namespace Diffusion

open Matrix

variable {ι m c : Type*} [Fintype ι] [Fintype m] [Fintype c]

open Skips (silu)
open Filter Topology

/-- `ψ(y s) = s max(y, 0) - s |y| / (1 + e^{s |y|})`. -/
private lemma silu_mul_eq (y s : ℝ) :
    silu (y * s) = s * (max y 0 - |y| / (1 + Real.exp (s * |y|))) := by
  have hx := Real.exp_pos (s * y)
  rcases le_total 0 y with hy | hy
  · rw [max_eq_left hy, abs_of_nonneg hy, silu, mul_comm y s, Real.exp_neg]
    field_simp
    ring
  · rw [max_eq_right hy, abs_of_nonpos hy, silu, mul_comm y s, mul_neg]
    ring

/-- For `0 < a` the term `a / (1 + e^{s a})` tends to `0` as `s → ∞`. -/
private lemma tendsto_term {a : ℝ} (ha : 0 < a) :
    Tendsto (fun s : ℝ => a / (1 + Real.exp (s * a))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
    (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const ha)))

/-- The term `e^{s b} a / (1 + e^{s a})` tends to `0` if `b < a` and to `a` if `b = a`. -/
private lemma tendsto_term_mul {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    Tendsto (fun s : ℝ => Real.exp (s * b) * (a / (1 + Real.exp (s * a)))) atTop
      (𝓝 (if a = b then a else 0)) := by
  -- divide the numerator and the denominator by `e^{s b}`
  have h0 : (fun s : ℝ => Real.exp (s * b) * (a / (1 + Real.exp (s * a))))
      = fun s => a / (Real.exp (-(s * b)) + Real.exp (s * (a - b))) := by
    funext s
    have h1 : Real.exp (s * a) = Real.exp (s * b) * Real.exp (s * (a - b)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [h1, Real.exp_neg]
    have := Real.exp_pos (s * b)
    have := Real.exp_pos (s * (a - b))
    field_simp
  have h2 : Tendsto (fun s : ℝ => Real.exp (-(s * b))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hb)
  rw [h0]
  split_ifs with h
  · subst h
    have h3 : Tendsto (fun s : ℝ => a / (Real.exp (-(s * a)) + 1)) atTop (𝓝 (a / (0 + 1))) :=
      tendsto_const_nhds.div (h2.add_const 1) (by norm_num)
    simpa using h3
  · have h4 : 0 < a - b := sub_pos.2 (lt_of_le_of_ne hab (Ne.symm h))
    exact tendsto_const_nhds.div_atTop (h2.add_atTop
      (Real.tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const h4)))

/-- **Step 1:** the functions `s ↦ ψ(y_j s)` are linearly independent if the numbers `|y_j|` are
pairwise different and not zero. -/
private lemma silu_mul_independent {S : ℕ} {y : Fin S → ℝ} (hy : ∀ j, y j ≠ 0)
    (hinj : Function.Injective fun j => |y j|) {l : Fin S → ℝ}
    (h : ∀ s : ℝ, ∑ j, l j * silu (y j * s) = 0) : l = 0 := by
  have hpos : ∀ j, 0 < |y j| := fun j => abs_pos.2 (hy j)
  -- divide by `s > 0`
  have h1 : ∀ s : ℝ, 0 < s → ∑ j, l j * max (y j) 0
      = ∑ j, l j * (|y j| / (1 + Real.exp (s * |y j|))) := by
    intro s hs
    have h2 := h s
    simp only [silu_mul_eq] at h2
    have h3 : s * ∑ j, (l j * max (y j) 0 - l j * (|y j| / (1 + Real.exp (s * |y j|)))) = 0 := by
      refine Eq.trans ?_ h2
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h4 := (mul_eq_zero.1 h3).resolve_left hs.ne'
    rw [Finset.sum_sub_distrib] at h4
    linarith
  -- the left side is a constant and the right side tends to `0`
  have h2 : ∑ j, l j * max (y j) 0 = 0 := by
    have h3 : Tendsto (fun s : ℝ => ∑ j, l j * (|y j| / (1 + Real.exp (s * |y j|)))) atTop
        (𝓝 (∑ j, l j * 0)) :=
      tendsto_finsetSum _ fun j _ => (tendsto_term (hpos j)).const_mul _
    have h4 := h3.congr' ((eventually_gt_atTop 0).mono fun s hs => (h1 s hs).symm)
    simpa using tendsto_nhds_unique tendsto_const_nhds h4
  -- among the `j` with `l j ≠ 0` take the one with the smallest `|y j|`
  by_contra hl
  obtain ⟨j₁, hj₁⟩ := Function.ne_iff.1 hl
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => l j ≠ 0)
    (fun j => |y j|) ⟨j₁, by simpa using hj₁⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmin
  -- multiply by `e^{s |y i|}` and let `s → ∞`
  have h3 : Tendsto (fun s : ℝ => ∑ j, l j * (Real.exp (s * |y i|)
      * (|y j| / (1 + Real.exp (s * |y j|))))) atTop
      (𝓝 (∑ j, l j * if |y j| = |y i| then |y j| else 0)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    by_cases hj : l j = 0
    · simp [hj]
    · exact (tendsto_term_mul (hpos i) (hmin j hj)).const_mul _
  have h4 : Tendsto (fun s : ℝ => ∑ j, l j * (Real.exp (s * |y i|)
      * (|y j| / (1 + Real.exp (s * |y j|))))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun s hs => ?_)
    have h5 := h1 s hs
    rw [h2] at h5
    have h6 : ∑ j, l j * (Real.exp (s * |y i|) * (|y j| / (1 + Real.exp (s * |y j|))))
        = Real.exp (s * |y i|) * ∑ j, l j * (|y j| / (1 + Real.exp (s * |y j|))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    beta_reduce
    rw [h6, ← h5, mul_zero]
  have h5 := tendsto_nhds_unique h3 h4
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right (hinj.ne hj), mul_zero])
    (by simp), ite_eq_left rfl] at h5
  exact mul_ne_zero hi (hpos i).ne' h5

/-- **Step 2:** if only the zero combination of `S` functions vanishes everywhere, then at most `S`
points suffice to see this. -/
private lemma exists_points {X : Type*} {S : ℕ} (F : Fin S → X → ℝ)
    (hF : ∀ l : Fin S → ℝ, (∀ s, ∑ j, l j * F j s = 0) → l = 0) :
    ∃ (n : ℕ) (p : Fin n → X), n ≤ S ∧
      ∀ l : Fin S → ℝ, (∀ i, ∑ j, l j * F j (p i) = 0) → l = 0 := by
  -- a basis of the span of the vectors `(F j s)_j` among them
  obtain ⟨f, hf, hspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
    (Set.range fun s : X => fun j => F j s)
  choose p hp using hf
  refine ⟨_, p, ?_, fun l hl => hF l fun s => ?_⟩
  · simpa using Submodule.finrank_le (Submodule.span ℝ (Set.range fun s : X => fun j => F j s))
  -- the linear form with the coefficients `l` vanishes on the basis, so on the span
  have h1 : Submodule.span ℝ (Set.range f) ≤ LinearMap.ker (dotProductBilin ℝ ℝ l) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h2 := hl i
    rw [← hp i]
    exact h2
  rw [hspan] at h1
  exact h1 (Submodule.subset_span ⟨s, rfl⟩)

/-- `|ψ(-v)| = v / (1 + e^v)` for `v > 0`. -/
private lemma abs_silu_neg {v : ℝ} (hv : 0 < v) : |silu (-v)| = v / (1 + Real.exp v) := by
  rw [silu, neg_neg, neg_div, abs_neg, abs_of_pos]
  positivity

/-- **Step 3, one pair:** for `u' < u`, both not zero, `|ψ(r u)| ≠ |ψ(r u')|` for all large `r`. -/
private lemma eventually_abs_silu_ne {u u' : ℝ} (hu : u ≠ 0) (hu' : u' ≠ 0) (h : u' < u) :
    ∀ᶠ r : ℝ in atTop, |silu (r * u)| ≠ |silu (r * u')| := by
  rcases lt_or_gt_of_ne hu with h1 | h1
  · -- both are negative: `v / (1 + e^v)` decreases for large `v`
    obtain ⟨a, rfl⟩ : ∃ a, u = -a := ⟨-u, by ring⟩
    obtain ⟨b, rfl⟩ : ∃ b, u' = -b := ⟨-u', by ring⟩
    have ha : 0 < a := by linarith
    have hab : 0 < b - a := by linarith
    filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 * b / (a * (b - a)))]
      with r hr hr2
    rw [mul_neg, mul_neg, abs_silu_neg (by positivity), abs_silu_neg (by nlinarith)]
    apply ne_of_gt
    rw [div_le_iff₀ (by positivity)] at hr2
    -- `e^{r b} ≥ e^{r a} (1 + r (b - a))`
    have h2 : Real.exp (r * b) = Real.exp (r * a) * Real.exp (r * (b - a)) := by
      rw [← Real.exp_add]
      ring_nf
    have h3 := Real.add_one_le_exp (r * (b - a))
    have h4 : 1 ≤ Real.exp (r * a) := Real.one_le_exp (by positivity)
    have h5 : b * (1 + Real.exp (r * a)) < a * (1 + Real.exp (r * b)) := by
      rw [h2]
      have h6 : Real.exp (r * a) * (2 * b) ≤ Real.exp (r * a) * (a * Real.exp (r * (b - a))) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      nlinarith
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rcases lt_or_gt_of_ne hu' with h2 | h2
    · -- one is positive and one is negative: the first value is large, the second is less than `1`
      obtain ⟨b, rfl⟩ : ∃ b, u' = -b := ⟨-u', by ring⟩
      have hb : 0 < b := by linarith
      filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (2 / u)] with r hr hr2
      rw [div_le_iff₀ h1] at hr2
      rw [mul_neg, abs_silu_neg (by positivity)]
      apply ne_of_gt
      have h3 : r * b / (1 + Real.exp (r * b)) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith [Real.add_one_le_exp (r * b)]
      refine h3.trans_le (le_trans ?_ (le_abs_self _))
      have h4 : Real.exp (-(r * u)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [silu, le_div_iff₀ (by positivity)]
      linarith
    · -- both are positive: `ψ` increases
      filter_upwards [eventually_gt_atTop 0] with r hr
      apply ne_of_gt
      have h3 : r * u' < r * u := mul_lt_mul_of_pos_left h hr
      have h4 : Real.exp (-(r * u)) < Real.exp (-(r * u')) := Real.exp_lt_exp.2 (by linarith)
      rw [silu, silu, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      exact div_lt_div₀ h3 (by linarith) (by positivity) (by positivity)

/-- `ψ(z) = 0` only at `z = 0`. -/
private lemma silu_ne_zero {z : ℝ} (hz : z ≠ 0) : silu z ≠ 0 :=
  div_ne_zero hz (by positivity)

/-- **Step 3:** pairwise different numbers `u_j ≠ 0` have a multiple `r` for which the numbers
`|ψ(r u_j)|` are pairwise different and not zero. -/
private lemma exists_scale {S : ℕ} {u : Fin S → ℝ} (hu : ∀ j, u j ≠ 0)
    (hinj : Function.Injective u) :
    ∃ r : ℝ, (∀ j, silu (r * u j) ≠ 0) ∧ Function.Injective fun j => |silu (r * u j)| := by
  have h1 : ∀ᶠ r : ℝ in atTop, ∀ i j, i ≠ j → |silu (r * u i)| ≠ |silu (r * u j)| := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i = j
    · simp [hij]
    rcases lt_or_gt_of_ne (hinj.ne hij) with h | h
    · exact (eventually_abs_silu_ne (hu j) (hu i) h).mono fun r hr _ => hr.symm
    · exact (eventually_abs_silu_ne (hu i) (hu j) h).mono fun r hr _ => hr
  obtain ⟨r, hr, hr0⟩ := (h1.and (eventually_gt_atTop 0)).exists
  exact ⟨r, fun j => silu_ne_zero (mul_ne_zero hr0.ne' (hu j)),
    fun i j hij => by_contra fun hne => hr i j hne hij⟩

/-- Finitely many pairwise different vectors, all not zero, have pairwise different products, all
not zero, with some column `α`. -/
private lemma exists_column {κ : Type*} [Fintype κ] {S : ℕ} {v : Fin S → κ → ℝ}
    (hv : ∀ j, v j ≠ 0) (hinj : Function.Injective v) :
    ∃ α : κ → ℝ, (∀ j, v j ⬝ᵥ α ≠ 0) ∧ Function.Injective fun j => v j ⬝ᵥ α := by
  classical
  -- a linear form that is not zero at the vectors and at their differences
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ)
    (Sum.elim v fun p : {p : Fin S × Fin S // p.1 ≠ p.2} => v p.1.1 - v p.1.2) (by
      rintro (j | ⟨p, hp⟩)
      · exact hv j
      · exact sub_ne_zero.2 (hinj.ne hp))
  have h1 : ∀ w : κ → ℝ, w ⬝ᵥ (fun i => f (Pi.single i 1)) = f w := by
    intro w
    conv_rhs => rw [pi_eq_sum_univ' w]
    simp [dotProduct]
  refine ⟨fun i => f (Pi.single i 1), fun j => ?_, fun i j hij => ?_⟩
  · rw [h1]
    exact hf (Sum.inl j)
  · by_contra hne
    refine hf (Sum.inr ⟨(i, j), hne⟩) ?_
    simp only [h1] at hij
    simp [hij]

/-- The same for the numbers `|ψ(v_j α)|`: a large multiple of the column of `exists_column`. -/
private lemma exists_column_silu {κ : Type*} [Fintype κ] {S : ℕ} {v : Fin S → κ → ℝ}
    (hv : ∀ j, v j ≠ 0) (hinj : Function.Injective v) :
    ∃ α : κ → ℝ, (∀ j, silu (v j ⬝ᵥ α) ≠ 0) ∧ Function.Injective fun j => |silu (v j ⬝ᵥ α)| := by
  obtain ⟨α, hα, hαinj⟩ := exists_column hv hinj
  obtain ⟨r, hr, hrinj⟩ := exists_scale hα hαinj
  refine ⟨r • α, fun j => ?_, ?_⟩
  · rw [dotProduct_smul, smul_eq_mul]
    exact hr j
  · simpa only [dotProduct_smul, smul_eq_mul] using hrinj

omit [Fintype ι] in
/-- The time embedding is not zero, because `cos² + sin² = 1`. -/
private lemma timeEmb_ne_zero [Nonempty ι] (ω : ι → ℝ) (t : ℝ) : timeEmb ω t ≠ 0 := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 : Real.cos (ω i * t) = 0 := congrFun h (Sum.inl i)
  have h2 : Real.sin (ω i * t) = 0 := congrFun h (Sum.inr i)
  have h3 := Real.sin_sq_add_cos_sq (ω i * t)
  rw [h1, h2] at h3
  norm_num at h3

omit [Fintype c] in
/-- The pathway with one active hidden number `j₀`: `φ_k(t) = ψ(ψ(τ(t) α) β_k)`. -/
private lemma pathway_single [DecidableEq m] (ω : ι → ℝ) (j₀ : m) (α : ι ⊕ ι → ℝ) (β : c → ℝ)
    (t : ℝ) (k : c) :
    pathway ω ((Matrix.of fun i j => if j = j₀ then α i else 0, 0),
      (Matrix.of fun j k => if j = j₀ then β k else 0, 0)) t k
      = silu (silu (timeEmb ω t ⬝ᵥ α) * β k) := by
  simp [pathway, pathMid, pathIn, Matrix.vecMul, dotProduct]

/-- **One choice of the weights, without biases, at which the rows `φ(t_1), …, φ(t_S)` are linearly
independent.** -/
theorem exists_linearIndependent_pathway [Nonempty ι] [Nonempty m] (ω : ι → ℝ) {S : ℕ}
    (hS : S ≤ Fintype.card c) {t : Fin S → ℝ}
    (ht : Function.Injective fun j => timeEmb ω (t j)) :
    ∃ (A : Matrix (ι ⊕ ι) m ℝ) (B : Matrix m c ℝ),
      LinearIndependent ℝ fun j => pathway ω ((A, 0), (B, 0)) (t j) := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty m›
  -- the column `α` and the points for the row `β`
  obtain ⟨α, hα, hαinj⟩ := exists_column_silu (fun j => timeEmb_ne_zero ω (t j)) ht
  obtain ⟨n, p, hn, hp⟩ := exists_points
    (fun (j : Fin S) (s : ℝ) => silu (silu (timeEmb ω (t j) ⬝ᵥ α) * s))
    (fun l hl => silu_mul_independent hα hαinj hl)
  -- the points stand in `n` of the columns, the other entries of `β` are zero
  have hcard : Fintype.card (Fin n) ≤ Fintype.card c := by
    rw [Fintype.card_fin]
    exact hn.trans hS
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨Matrix.of fun i j => if j = j₀ then α i else 0,
    Matrix.of fun j k => if j = j₀ then Function.extend e p 0 k else 0, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro l hl
  refine congrFun (hp l fun i => ?_)
  -- the relation in the column `e i`
  have h1 := congrFun hl (e i)
  rw [Finset.sum_apply] at h1
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h1
  rw [Pi.smul_apply, smul_eq_mul, pathway_single, e.injective.extend_apply]

end Diffusion
