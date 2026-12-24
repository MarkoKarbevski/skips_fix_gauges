import SkipsLean.Tame.Fibers
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# A bound on the nondegenerate zeros of a square polynomial system

For given numbers of variables and degree, one number bounds the nondegenerate real zeros of all
square systems of polynomials. (Bézout's theorem gives the product of the degrees; the bound here
is larger and its proof elementary.)

The proof: let `P_1, …, P_n` have degree at most `d`. The monomials in `n + 1` variables with every
exponent at most `M` are more than the monomials in `n` variables with every exponent at most
`(n d + 1) M`, once `M` is large, and `M` depends only on `n` and `d`. So for every `j` there is a
polynomial `A_j ≠ 0`, with every exponent at most `M`, with `A_j(P_1(x), …, P_n(x), x_j) = 0`. For
`v` outside the zero set of a nonzero polynomial, `A_j(v, ·)` is not zero, so it has at most `M`
roots, and `P = v` has at most `M^n` solutions. Nondegenerate zeros of `P = 0` move to solutions of
`P = v` for every small `v`.
-/

namespace Skips

/-- **The dimension count.** The products `∏ P_i^{e_i} · X_j^k` with exponents at most `M` are more
than the monomials that occur in them, so they are linearly dependent. The coefficients of the
relation, sorted by the power of `X_j`, are the polynomials `B k`. -/
private theorem exists_relation_pf {ι : Type*} [Fintype ι] (d : ℕ) :
    ∃ M : ℕ, ∀ P : ι → MvPolynomial ι ℝ, (∀ i, (P i).totalDegree ≤ d) → ∀ j : ι,
      ∃ B : Fin (M + 1) → MvPolynomial ι ℝ, (∃ k, B k ≠ 0) ∧ ∀ x : ι → ℝ,
        ∑ k, MvPolynomial.eval (fun i => MvPolynomial.eval x (P i)) (B k) * x j ^ (k : ℕ) = 0 := by
  classical
  let c := Fintype.card ι * d + 1
  refine ⟨c ^ Fintype.card ι, fun P hP j => ?_⟩
  set M := c ^ Fintype.card ι with hM
  let K := c * M
  -- the exponent with the entries `b i`
  let ex : ∀ {m : ℕ}, (ι → Fin m) → ι →₀ ℕ :=
    fun b => Finsupp.equivFunOnFinite.symm fun i => (b i : ℕ)
  let mono : (ι → Fin (M + 1)) × Fin (M + 1) → MvPolynomial ι ℝ :=
    fun e => (∏ i, P i ^ (e.1 i : ℕ)) * MvPolynomial.X j ^ (e.2 : ℕ)
  -- the products have total degree at most `K`
  have hdeg : ∀ e, (mono e).totalDegree ≤ K := fun e => by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (∏ i, P i ^ (e.1 i : ℕ)).totalDegree ≤ Fintype.card ι * (M * d) := by
      refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (M * d) fun i _ => ?_).trans (by simp)
      exact (MvPolynomial.totalDegree_pow _ _).trans
        (Nat.mul_le_mul (Nat.lt_succ_iff.1 (e.1 i).2) (hP i))
    have h2 : (MvPolynomial.X j ^ (e.2 : ℕ) : MvPolynomial ι ℝ).totalDegree ≤ M := by
      rw [MvPolynomial.totalDegree_X_pow]
      exact Nat.lt_succ_iff.1 e.2.2
    calc _ ≤ Fintype.card ι * (M * d) + M := add_le_add h1 h2
      _ = K := by simp only [K, c]; ring
  -- the vectors of the coefficients are linearly dependent
  let w : (ι → Fin (M + 1)) × Fin (M + 1) → (ι → Fin (K + 1)) → ℝ :=
    fun e b => (mono e).coeff (ex b)
  have hdep : ¬ LinearIndependent ℝ w := fun h => by
    have h1 := h.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin] at h1
    have h2 : (K + 1) ^ Fintype.card ι ≤ (c * (M + 1)) ^ Fintype.card ι :=
      Nat.pow_le_pow_left (by simp only [K, c]; nlinarith) _
    rw [mul_pow, ← hM] at h2
    have h3 : 0 < (M + 1) ^ Fintype.card ι := by positivity
    nlinarith
  obtain ⟨a, ha, e₀, he₀⟩ := Fintype.not_linearIndependent_iff.1 hdep
  -- the relation between the polynomials
  have hrel : ∑ e, MvPolynomial.C (a e) * mono e = 0 := by
    ext m
    rw [show (0 : MvPolynomial ι ℝ).coeff m = 0 from rfl]
    by_cases hm : ∀ i, m i ≤ K
    · have h1 := congrFun ha fun i => ⟨m i, Nat.lt_succ_iff.2 (hm i)⟩
      have h2 : ex (fun i => (⟨m i, Nat.lt_succ_iff.2 (hm i)⟩ : Fin (K + 1))) = m := by
        ext i; rfl
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_C_mul]
      simpa [w, h2, Finset.sum_apply] using h1
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      refine MvPolynomial.coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt ?_ (lt_of_lt_of_le hi
        (Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _)
          (Finsupp.mem_support_iff.2 (Nat.ne_of_gt (Nat.zero_lt_of_lt hi))))))
      refine MvPolynomial.totalDegree_finsetSum_le fun e _ => ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact hdeg e
  refine ⟨fun k => ∑ e, MvPolynomial.monomial (ex e) (a (e, k)), ⟨e₀.2, fun h => he₀ ?_⟩,
    fun x => ?_⟩
  · -- the coefficient of `B k` at the exponent `e` is `a (e, k)`
    have h1 : (∑ e, MvPolynomial.monomial (ex e) (a (e, e₀.2))).coeff (ex e₀.1) = 0 := by
      rw [show (∑ e, MvPolynomial.monomial (ex e) (a (e, e₀.2))) = 0 from h]
      rfl
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e₀.1] at h1
    · simpa using h1
    · intro e _ he
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro h2
      refine he (funext fun i => Fin.ext ?_)
      exact DFunLike.congr_fun h2 i
    · simp
  · have h1 := congrArg (MvPolynomial.eval x) hrel
    rw [map_sum, map_zero, Fintype.sum_prod_type_right] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _]
    simp [mono, ex, mul_assoc]

/-- The values `v` outside the zero set of a nonzero polynomial have few preimages. -/
private theorem encard_fiber_le_pf {ι : Type*} [Fintype ι] {M : ℕ} {P : ι → MvPolynomial ι ℝ}
    {B : ι → Fin (M + 1) → MvPolynomial ι ℝ}
    (hB : ∀ j (x : ι → ℝ),
      ∑ k, MvPolynomial.eval (fun i => MvPolynomial.eval x (P i)) (B j k) * x j ^ (k : ℕ) = 0)
    {v : ι → ℝ} (hv : ∀ j, ∃ k, MvPolynomial.eval v (B j k) ≠ 0) :
    {x : ι → ℝ | (fun i => MvPolynomial.eval x (P i)) = v}.encard ≤ (M ^ Fintype.card ι : ℕ) := by
  classical
  -- the polynomial with the root `x j`
  let Q : ι → Polynomial ℝ := fun j =>
    ∑ k : Fin (M + 1), Polynomial.monomial (k : ℕ) (MvPolynomial.eval v (B j k))
  have hQ : ∀ j, Q j ≠ 0 := fun j h => by
    obtain ⟨k, hk⟩ := hv j
    refine hk ?_
    have h1 : (Q j).coeff (k : ℕ) = 0 := by rw [h]; rfl
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply] at h1
    rwa [Finset.sum_eq_single k (fun l _ hl => ite_eq_right fun h2 => hl (Fin.ext h2))
      (by simp), ite_eq_left rfl] at h1
  have hdeg : ∀ j, (Q j).natDegree ≤ M := fun j =>
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 k.2)
  have hsub : {x : ι → ℝ | (fun i => MvPolynomial.eval x (P i)) = v}
      ⊆ (Fintype.piFinset fun j => (Q j).roots.toFinset : Finset (ι → ℝ)) := by
    intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hQ j), Polynomial.IsRoot.def]
    have h1 := hB j x
    have hx' : (fun i => MvPolynomial.eval x (P i)) = v := hx
    rw [hx'] at h1
    simpa [Q, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using h1
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset]
  refine Nat.cast_le.2 ((Finset.prod_le_pow_card _ _ M fun j _ => ?_).trans (by simp))
  exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hdeg j))

/-- A nonzero polynomial is not zero on a neighbourhood. -/
private theorem exists_eval_ne_zero_pf {ι : Type*} [Fintype ι] {g : MvPolynomial ι ℝ} (hg : g ≠ 0)
    {U : Set (ι → ℝ)} {v : ι → ℝ} (hU : U ∈ nhds v) : ∃ u ∈ U, MvPolynomial.eval u g ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hU
  refine hg (MvPolynomial.funext_set (fun i => Metric.ball (v i) ε) (fun i => ?_) fun x hx => ?_)
  · rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  · rw [map_zero]
    refine h x (hb ?_)
    rw [ball_pi _ hε]
    exact hx

/-- A polynomial map is analytic. -/
private theorem analyticAt_eval_pf2 {ι : Type*} [Fintype ι] (P : ι → MvPolynomial ι ℝ)
    (x : ι → ℝ) : AnalyticAt ℝ (fun x i => MvPolynomial.eval x (P i)) x := by
  refine analyticAt_pi_iff.2 fun i => ?_
  induction P i using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p s hp =>
    simpa using hp.fun_mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) s).analyticAt x)

/-- **One number bounds the nondegenerate zeros of every square system of polynomials of degree at
most `d`.** -/
theorem exists_bound_nondegZeros_mvPolynomial (ι : Type*) [Fintype ι] (d : ℕ) :
    ∃ N : ℕ, ∀ P : ι → MvPolynomial ι ℝ, (∀ i, (P i).totalDegree ≤ d) →
      (nondegZeros (fun x i => MvPolynomial.eval x (P i)) 0).encard ≤ N := by
  classical
  obtain ⟨M, hM⟩ := exists_relation_pf (ι := ι) d
  refine ⟨M ^ Fintype.card ι, fun P hP => ?_⟩
  choose B hB0 hB using hM P hP
  choose k hk using hB0
  set f : (ι → ℝ) → ι → ℝ := fun x i => MvPolynomial.eval x (P i) with hf
  by_contra hlt
  rw [not_le] at hlt
  -- a finite set `T` of nondegenerate zeros with more points than the bound
  obtain ⟨T, hT, hTc⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt hlt)
  have hTf : T.Finite := by
    rw [← Set.encard_lt_top_iff, hTc]
    exact_mod_cast ENat.natCast_lt_top _
  obtain ⟨U, hU, hdisj⟩ := hTf.t2_separation
  -- the images of disjoint neighbourhoods of the points contain a neighbourhood of `0`
  have hW : (⋂ t ∈ T, f '' U t) ∈ nhds (0 : ι → ℝ) := by
    refine (Filter.biInter_mem hTf).2 fun t ht => ?_
    have h1 : HasStrictFDerivAt f (fderiv ℝ f t) t := (analyticAt_eval_pf2 P t).hasStrictFDerivAt
    have h2 := h1.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 (hT ht).2.2)
    rw [(hT ht).1] at h2
    rw [← h2]
    exact Filter.image_mem_map ((hU t).2.mem_nhds (hU t).1)
  -- a value `v` in it with few preimages
  have hg : ∏ j, B j (k j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hk j
  obtain ⟨v, hv, hgv⟩ := exists_eval_ne_zero_pf hg hW
  rw [map_prod, Finset.prod_ne_zero_iff] at hgv
  have hfib := encard_fiber_le_pf hB (v := v) fun j => ⟨k j, hgv j (Finset.mem_univ j)⟩
  -- but every point of `T` gives a preimage
  have hs : ∀ t : T, ∃ x ∈ U t, f x = v := fun t => Set.mem_iInter₂.1 hv t t.2
  choose s hsU hsv using hs
  have hinj : Function.Injective s := fun t t' h => by
    by_contra hne
    have h1 := hdisj t.2 t'.2 fun h2 => hne (Subtype.ext h2)
    exact Set.disjoint_left.1 h1 (hsU t) (h ▸ hsU t')
  have h1 : T.encard ≤ {x : ι → ℝ | f x = v}.encard := by
    rw [← ENat.card_coe_set_eq, ← hinj.encard_range]
    exact Set.encard_le_encard (by rintro _ ⟨t, rfl⟩; exact hsv t)
  have h2 := h1.trans hfib
  rw [hTc] at h2
  exact absurd h2 (not_le.2 (by exact_mod_cast Nat.lt_succ_self _))

end Skips
