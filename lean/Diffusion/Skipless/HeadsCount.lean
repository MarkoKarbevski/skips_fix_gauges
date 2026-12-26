import SkipsLean.EqualRows.CountAttention
import SkipsLean.EqualRows.StepRMS

/-!
# Layers of heads in a network without skips: the count

Paper, Appendix B.2, the case without skips, for a layer of heads with the output `∑_i π_i n C_i`.
Here `n` is the input, `C_i` is the matrix of the values of the head `i`, and `π_i` are its
attention weights, written with the free numbers `y` off the diagonal (`Skips.offWeights`). The
scores are any functions `sc_i(r, r')(q, a, b)` of the weights `q` and of the rows `a` and `b` of
the two tokens, analytic, and `0` if `a = 0` or `b = 0`.

* `headDotVal`, `headDotSc`: the two parts of the derivative of the output in the input and in the
  weights, from the values and from the scores.
* `analyticOnNhd_headsOut`, `analyticOnNhd_headDotVal`, `analyticOnNhd_headDotSc`: the output and
  these two parts are analytic in the input and in the free numbers.
* `exists_headCount`: the count, the property `Diffusion.FreeCount` for these outputs.

The proof. If all weight stays with the tokens themselves the output is `n S`, with the invertible
matrix `S = ∑_i C_i`, so every output `o` is the output at `n = o S⁻¹` with these weights, and a
derivative that depends on the output alone is given by its values there (`transport_hd`). This is
an identity between analytic functions of `n` and of the free numbers. Its part of first order in
`n` says that `Z C_i + Ċ_i = C_i Z'` for every head (`dotVal_eq_hd`, `values_hd`). A token `t` with
the row `n_t = 0` has scores that do not move, and gives `⟨b Z, b⟩ = 0` for every row `b`, so `Z` is
antisymmetric (`quad_eq_zero_hd`). What is left says that no score moves along `(n Z, η)`
(`scores_hd`).
-/

namespace Diffusion

open Matrix Skips Filter
open scoped Matrix.Norms.Elementwise Topology

variable {T d : Type} [Fintype T] [Fintype d]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The derivative of the output of the heads -/

section Dot

/-- **The derivative of the scores of a head** at the weights `q` and the input `n`, along the
direction `η` of the weights and `u` of the input: the matrix of the numbers
`D sc(r, r')(q, n_r, n_{r'})[η, u_r, u_{r'}]`. -/
noncomputable def headScDot (sc : T → T → E × (d → ℝ) × (d → ℝ) → ℝ) (q : E)
    (n u : Matrix T d ℝ) (η : E) : Matrix T T ℝ :=
  Matrix.of fun r r' => fderiv ℝ (sc r r') (q, n r, n r') (η, u r, u r')

omit [Fintype T] [Fintype d] in
/-- Helper: `ż` is additive in the direction. -/
private theorem headScDot_add_hd (sc : T → T → E × (d → ℝ) × (d → ℝ) → ℝ) (q : E)
    (n u u' : Matrix T d ℝ) (η η' : E) :
    headScDot sc q n (u + u') (η + η') = headScDot sc q n u η + headScDot sc q n u' η' := by
  ext r r'
  exact map_add (fderiv ℝ (sc r r') (q, n r, n r')) (η, u r, u r') (η', u' r, u' r')

omit [Fintype T] [Fintype d] in
/-- Helper: `ż` is homogeneous in the direction. -/
private theorem headScDot_smul_hd (sc : T → T → E × (d → ℝ) × (d → ℝ) → ℝ) (q : E)
    (n u : Matrix T d ℝ) (c : ℝ) (η : E) :
    headScDot sc q n (c • u) (c • η) = c • headScDot sc q n u η := by
  ext r r'
  exact map_smul (fderiv ℝ (sc r r') (q, n r, n r')) c (η, u r, u r')

/-- Helper: the derivative of the weights is additive in that of the scores. -/
private theorem weightDot_add_hd (P Q Q' : Matrix T T ℝ) :
    weightDot P (Q + Q') = weightDot P Q + weightDot P Q' := by
  ext t s
  show P t s * (Q t s + Q' t s - ∑ r, P t r * (Q t r + Q' t r))
    = P t s * (Q t s - ∑ r, P t r * Q t r) + P t s * (Q' t s - ∑ r, P t r * Q' t r)
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- The derivative of the attention weights is homogeneous in that of the scores. -/
theorem weightDot_smul (c : ℝ) (P Q : Matrix T T ℝ) :
    weightDot P (c • Q) = c • weightDot P Q := by
  ext t s
  show P t s * (c * Q t s - ∑ r, P t r * (c * Q t r)) = c * (P t s * (Q t s - ∑ r, P t r * Q t r))
  have h : ∑ r, P t r * (c * Q t r) = c * ∑ r, P t r * Q t r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [h]
  ring

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] {H : Type} [Fintype H]

/-- **The part of the derivative of the output that comes from the values:**
`∑_i (π_i u C_i + π_i n Ċ_i(η))`. -/
noncomputable def headDotVal (C : H → Matrix d d ℝ) (Cd : H → E →ₗ[ℝ] Matrix d d ℝ)
    (x : Matrix T d ℝ × (H → OffDiag sees → ℝ)) : (Matrix T d ℝ × E) →ₗ[ℝ] Matrix T d ℝ where
  toFun z := ∑ i, (offWeights sees x.2 i * z.1 * C i + offWeights sees x.2 i * x.1 * Cd i z.2)
  map_add' z z' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Prod.fst_add, Prod.snd_add, map_add, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c z := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, RingHom.id_apply]

/-- **The part of the derivative of the output that comes from the scores:**
`∑_i weightDot π_i (ż_i) n C_i`. -/
noncomputable def headDotSc (sc : H → T → T → E × (d → ℝ) × (d → ℝ) → ℝ) (C : H → Matrix d d ℝ)
    (q : E) (x : Matrix T d ℝ × (H → OffDiag sees → ℝ)) :
    (Matrix T d ℝ × E) →ₗ[ℝ] Matrix T d ℝ where
  toFun z := ∑ i, weightDot (offWeights sees x.2 i) (headScDot (sc i) q x.1 z.1 z.2) * x.1 * C i
  map_add' z z' := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Prod.fst_add, Prod.snd_add, headScDot_add_hd, weightDot_add_hd, Matrix.add_mul,
      Matrix.add_mul]
  map_smul' c z := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Prod.smul_fst, Prod.smul_snd, headScDot_smul_hd, weightDot_smul, Matrix.smul_mul,
      Matrix.smul_mul, RingHom.id_apply]

theorem headDotVal_apply (C : H → Matrix d d ℝ) (Cd : H → E →ₗ[ℝ] Matrix d d ℝ)
    (n : Matrix T d ℝ) (y : H → OffDiag sees → ℝ) (u : Matrix T d ℝ) (η : E) :
    headDotVal C Cd (n, y) (u, η)
      = ∑ i, (offWeights sees y i * u * C i + offWeights sees y i * n * Cd i η) := rfl

theorem headDotSc_apply (sc : H → T → T → E × (d → ℝ) × (d → ℝ) → ℝ) (C : H → Matrix d d ℝ)
    (q : E) (n : Matrix T d ℝ) (y : H → OffDiag sees → ℝ) (u : Matrix T d ℝ) (η : E) :
    headDotSc sc C q (n, y) (u, η)
      = ∑ i, weightDot (offWeights sees y i) (headScDot (sc i) q n u η) * n * C i := rfl

end Dot

/-! ### The attention weights, written with their entries off the diagonal -/

section Weights

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] {H : Type}

/-- Helper: the rows of `offWeights` sum to `1`. -/
private theorem offWeights_row_sum_hd (y : H → OffDiag sees → ℝ) (i : H) (t : T) :
    ∑ s, offWeights sees y i t s = 1 := by
  -- the entries off the diagonal in row `t`, as a sum over all pairs
  have h1 : ∑ p : OffDiag sees, (if p.1.1 = t then y i p else 0)
      = ∑ s, if h : t ≠ s ∧ sees t s then y i ⟨(t, s), h⟩ else 0 := by
    let G : T × T → ℝ := fun q =>
      if h : q.1 ≠ q.2 ∧ sees q.1 q.2 then (if q.1 = t then y i ⟨q, h⟩ else 0) else 0
    have e1 : ∑ p : OffDiag sees, (if p.1.1 = t then y i p else 0) = ∑ p : OffDiag sees, G p.1 :=
      Finset.sum_congr rfl fun p _ => by
        show _ = dite _ _ _
        rw [dite_eq_left p.2]
    have e2 : ∑ p : OffDiag sees, G p.1
        = ∑ q ∈ Finset.univ.filter fun q : T × T => q.1 ≠ q.2 ∧ sees q.1 q.2, G q :=
      (Finset.sum_subtype _ (fun q => by simp) G).symm
    have e3 : ∑ q ∈ Finset.univ.filter fun q : T × T => q.1 ≠ q.2 ∧ sees q.1 q.2, G q
        = ∑ q, G q := by
      refine Finset.sum_filter_of_ne fun q _ hq => ?_
      by_contra h
      exact hq (dite_eq_right h)
    rw [e1, e2, e3, Fintype.sum_prod_type, Finset.sum_eq_single t]
    · refine Finset.sum_congr rfl fun s _ => ?_
      simp only [G, ite_true]
    · intro r _ hr
      refine Finset.sum_eq_zero fun s _ => ?_
      simp only [G, hr, ite_false, dite_eq_ite, ite_self]
    · exact fun h => absurd (Finset.mem_univ t) h
  have h2 : ∀ s, offWeights sees y i t s
      = (if h : t ≠ s ∧ sees t s then y i ⟨(t, s), h⟩ else 0)
        + if s = t then 1 - ∑ p : OffDiag sees, (if p.1.1 = t then y i p else 0) else 0 := by
    intro s
    unfold offWeights
    rw [Matrix.of_apply]
    by_cases h : t = s
    · subst h
      simp
    · by_cases h' : sees t s
      · simp [h, h', Ne.symm h]
      · simp [h, h', Ne.symm h]
  simp only [h2]
  rw [Finset.sum_add_distrib, ← h1, Finset.sum_ite_eq' Finset.univ t]
  simp

/-- A matrix with row sums `1` that is `0` at the pairs that the mask excludes is `offWeights` of
its entries off the diagonal. -/
theorem offWeights_eq_of_row_sum (P : H → Matrix T T ℝ) (h1 : ∀ i t, ∑ s, P i t s = 1)
    (h0 : ∀ i t s, ¬ sees t s → P i t s = 0) (i : H) :
    offWeights sees (fun i p => P i p.1.1 p.1.2) i = P i := by
  have hoff : ∀ t s, t ≠ s → offWeights sees (fun i p => P i p.1.1 p.1.2) i t s = P i t s := by
    intro t s h
    unfold offWeights
    rw [Matrix.of_apply]
    by_cases h' : sees t s
    · simp [h, h']
    · simp [h, h', h0 i t s h']
  ext t s
  by_cases h : t = s
  · subst h
    -- both rows sum to `1`, and they agree off the diagonal
    have e1 := offWeights_row_sum_hd (sees := sees) (fun i p => P i p.1.1 p.1.2) i t
    have e2 := h1 i t
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at e1 e2
    rw [Finset.sum_congr rfl fun s hs => hoff t s (Finset.ne_of_mem_erase hs).symm] at e1
    linarith
  · exact hoff t s h

/-- Helper: at `y = 0` every token puts all its weight on itself. -/
private theorem offWeights_zero_hd (i : H) :
    offWeights sees (0 : H → OffDiag sees → ℝ) i = 1 := by
  ext t s
  unfold offWeights
  rw [Matrix.of_apply]
  by_cases h : t = s
  · subst h
    simp
  · by_cases h' : sees t s
    · simp [h, h', Matrix.one_apply_ne h]
    · simp [h, h', Matrix.one_apply_ne h]

/-- Helper: the weights with which token `t` gives half of its weight to token `s`, and every other
token puts all its weight on itself. -/
private noncomputable def halfMat_hd (t s : T) : Matrix T T ℝ :=
  (1 : Matrix T T ℝ).updateRow t ((1 / 2 : ℝ) • (Pi.single t 1 + Pi.single s 1))

omit [Fintype d] in
/-- Helper: row `t` of `π n` is the mean of `n_t` and `n_s`. -/
private theorem halfMat_mul_row_hd {d : Type*} (t s : T) (n : Matrix T d ℝ) :
    (halfMat_hd t s * n) t = (1 / 2 : ℝ) • (n t + n s) := by
  rw [halfMat_hd, Matrix.updateRow_mul, Matrix.updateRow_self, Matrix.smul_vecMul,
    Matrix.add_vecMul, single_one_vecMul, single_one_vecMul]
  rfl

/-- Helper: `∑_r π_{tr} f_r` is the mean of `f_t` and `f_s`. -/
private theorem sum_halfMat_hd (t s : T) (f : T → ℝ) :
    ∑ r, halfMat_hd t s t r * f r = (1 / 2 : ℝ) * (f t + f s) := by
  have h := congrFun (halfMat_mul_row_hd t s (Matrix.of fun r (_ : Unit) => f r)) ()
  rw [Matrix.mul_apply] at h
  exact h

/-- Helper: **the token `t` gives half of its weight to `s` in the heads `J`,** and all other
weights stay with the tokens themselves; this is a choice of the free numbers, if `t` sees `s`. -/
private theorem exists_half_hd (hrefl : ∀ t, sees t t) {t s : T} (hts : sees t s) (J : H → Prop)
    [DecidablePred J] : ∃ y : H → OffDiag sees → ℝ,
      ∀ i, offWeights sees y i = if J i then halfMat_hd t s else 1 := by
  refine ⟨_, offWeights_eq_of_row_sum (fun i => if J i then halfMat_hd t s else 1)
    (fun i r => ?_) fun i r q hrq => ?_⟩
  · -- the rows sum to `1`
    have h0 : ∑ q, (1 : Matrix T T ℝ) r q = 1 := by simp [Matrix.one_apply]
    by_cases hi : J i
    · simp only [hi, ite_true]
      by_cases h : r = t
      · subst h
        have h1 := sum_halfMat_hd r s fun _ => 1
        simp only [mul_one] at h1
        rw [h1]
        norm_num
      · simp only [halfMat_hd, Matrix.updateRow_ne h]
        exact h0
    · simp only [hi, ite_false]
      exact h0
  · have h1 : r ≠ q := fun h0 => hrq (h0 ▸ hrefl r)
    by_cases hi : J i
    · simp only [hi, ite_true]
      by_cases h : r = t
      · subst h
        have h2 : q ≠ s := fun h0 => hrq (h0 ▸ hts)
        rw [halfMat_hd, Matrix.updateRow_self]
        simp [h1.symm, h2]
      · rw [halfMat_hd, Matrix.updateRow_ne h, Matrix.one_apply_ne h1]
    · simp only [hi, ite_false]
      exact Matrix.one_apply_ne h1

/-- Helper: with all weights on the token itself the weights do not move. -/
private theorem weightDot_one_hd (Q : Matrix T T ℝ) : weightDot 1 Q = 0 := by
  ext t s
  show (1 : Matrix T T ℝ) t s * (Q t s - ∑ r, (1 : Matrix T T ℝ) t r * Q t r) = 0
  by_cases h : t = s
  · subst h
    have e : ∑ r, (1 : Matrix T T ℝ) t r * Q t r = Q t t := by
      rw [Finset.sum_eq_single t, Matrix.one_apply_eq, one_mul]
      · intro r _ hr
        rw [Matrix.one_apply_ne (Ne.symm hr), zero_mul]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [e, sub_self, mul_zero]
  · rw [Matrix.one_apply_ne h, zero_mul]

omit [Fintype d] in
/-- Helper: **the covariance of two tokens:** row `t` of `weightDot π Q n` is
`(Q_{ts} - Q_{tt}) (n_s - n_t) / 4`, if `t` gives the weight `1/2` to `s` and to itself. -/
private theorem weightDot_half_row_hd (t s : T) (Q : Matrix T T ℝ) (n : Matrix T d ℝ) :
    (weightDot (halfMat_hd t s) Q * n) t = (1 / 4 * (Q t s - Q t t)) • (n s - n t) := by
  funext j
  have h : (weightDot (halfMat_hd t s) Q * n) t j
      = ∑ r, halfMat_hd t s t r * ((Q t r - ∑ r', halfMat_hd t s t r' * Q t r') * n r j) := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun r _ => mul_assoc _ _ _
  rw [h, sum_halfMat_hd t s fun r => (Q t r - ∑ r', halfMat_hd t s t r' * Q t r') * n r j,
    sum_halfMat_hd t s fun r => Q t r]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

end Weights

/-! ### Analyticity -/

section Analytic

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P}

/-- Helper: an entry of an analytic matrix-valued function is analytic. -/
private theorem anEntry_hd {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (h : AnalyticAt ℝ M p) (i : m) (j : n) : AnalyticAt ℝ (fun q => M q i j) p :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h i) j

/-- Helper: a matrix-valued function with analytic entries is analytic. -/
private theorem anMk_hd {m n : Type*} [Fintype m] [Fintype n] {M : P → Matrix m n ℝ}
    (h : ∀ i j, AnalyticAt ℝ (fun q => M q i j) p) : AnalyticAt ℝ M p :=
  analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j

/-- Helper: a product of analytic matrices is analytic. -/
private theorem anMul_hd {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]
    {M : P → Matrix m n ℝ} {N : P → Matrix n o ℝ} (hM : AnalyticAt ℝ M p)
    (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => M q * N q) p :=
  anMk_hd fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => (anEntry_hd hM i k).fun_mul (anEntry_hd hN k j)

/-- Helper: a sum of two analytic matrices is analytic. -/
private theorem anAdd_hd {m n : Type*} [Fintype m] [Fintype n] {M N : P → Matrix m n ℝ}
    (hM : AnalyticAt ℝ M p) (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => M q + N q) p :=
  anMk_hd fun i j => (anEntry_hd hM i j).fun_add (anEntry_hd hN i j)

/-- Helper: an analytic number times an analytic matrix is analytic. -/
private theorem anSmul_hd {m n : Type*} [Fintype m] [Fintype n] {c : P → ℝ} {M : P → Matrix m n ℝ}
    (hc : AnalyticAt ℝ c p) (hM : AnalyticAt ℝ M p) : AnalyticAt ℝ (fun q => c q • M q) p :=
  anMk_hd fun i j => hc.fun_mul (anEntry_hd hM i j)

/-- Helper: a finite sum of analytic matrices is analytic. -/
private theorem anSum_hd {H m n : Type*} [Fintype H] [Fintype m] [Fintype n]
    {M : H → P → Matrix m n ℝ} (hM : ∀ i, AnalyticAt ℝ (M i) p) :
    AnalyticAt ℝ (fun q => ∑ i, M i q) p :=
  anMk_hd fun i j => by
    simp only [Matrix.sum_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => anEntry_hd (hM k) i j

/-- Helper: the derivative of the weights is analytic, if the weights and that of the scores are. -/
private theorem anWeightDot_hd {M N : P → Matrix T T ℝ} (hM : AnalyticAt ℝ M p)
    (hN : AnalyticAt ℝ N p) : AnalyticAt ℝ (fun q => weightDot (M q) (N q)) p :=
  anMk_hd fun t s => (anEntry_hd hM t s).fun_mul ((anEntry_hd hN t s).fun_sub
    (Finset.analyticAt_fun_sum _ fun r _ => (anEntry_hd hM t r).fun_mul (anEntry_hd hN t r)))

/-- Helper: the derivative of the scores is analytic, if the input and its direction are. -/
private theorem anScDot_hd {sc : T → T → E × (d → ℝ) × (d → ℝ) → ℝ}
    (hsc : ∀ r r', AnalyticOnNhd ℝ (sc r r') Set.univ) (q η : E) {n u : P → Matrix T d ℝ}
    (hn : AnalyticAt ℝ n p) (hu : AnalyticAt ℝ u p) :
    AnalyticAt ℝ (fun x => headScDot sc q (n x) (u x) η) p := by
  have hr : ∀ {m : P → Matrix T d ℝ}, AnalyticAt ℝ m p → ∀ r, AnalyticAt ℝ (fun x => m x r) p :=
    fun h r => analyticAt_pi_iff.1 h r
  refine anMk_hd fun r r' => ?_
  have h1 : AnalyticAt ℝ (fun x => fderiv ℝ (sc r r') (q, n x r, n x r')) p :=
    (hsc r r' (q, n p r, n p r') trivial).fderiv.comp_of_eq
      (analyticAt_const.prod ((hr hn r).prod (hr hn r'))) rfl
  exact ((ContinuousLinearMap.id ℝ (E × (d → ℝ) × (d → ℝ) →L[ℝ] ℝ)).analyticAt_bilinear
    (_, _)).comp₂ h1 (analyticAt_const.prod ((hr hu r).prod (hr hu r')))

/-- Helper: the derivative `ñ` of `N_ε`, written with `n = N_ε(h)`, is analytic in `n`. -/
private theorem anTangentRMS_hd (Z : Matrix d d ℝ) {n : P → Matrix T d ℝ}
    (hn : AnalyticAt ℝ n p) : AnalyticAt ℝ (fun x => tangentRMS Z (n x)) p := by
  have h1 : AnalyticAt ℝ (fun x => n x * Z) p := anMul_hd hn analyticAt_const
  refine anMk_hd fun t j => ?_
  show AnalyticAt ℝ (fun x => (n x * Z) t j
    - ((∑ k, (n x * Z) t k * n x t k) / (Fintype.card d : ℝ)) * n x t j) p
  have h2 : AnalyticAt ℝ (fun x => ∑ k, (n x * Z) t k * n x t k) p :=
    Finset.analyticAt_fun_sum _ fun k _ => (anEntry_hd h1 t k).fun_mul (anEntry_hd hn t k)
  exact (anEntry_hd h1 t j).fun_sub ((h2.div_const).fun_mul (anEntry_hd hn t j))

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] {H : Type} [Fintype H]

/-- Helper: `offWeights` is analytic (affine) in `y`. -/
private theorem anOffWeights_hd {y : P → H → OffDiag sees → ℝ} (hy : AnalyticAt ℝ y p) (i : H) :
    AnalyticAt ℝ (fun q => offWeights sees (y q) i) p := by
  have h1 : ∀ r, AnalyticAt ℝ (fun q => y q i r) p := fun r =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hy i) r
  refine anMk_hd fun t s => ?_
  simp only [offWeights, Matrix.of_apply]
  by_cases h : t ≠ s ∧ sees t s
  · simp only [dite_eq_left h]
    exact h1 _
  · simp only [dite_eq_right h]
    by_cases h' : t = s
    · simp only [ite_eq_left h']
      refine analyticAt_const.fun_sub (Finset.analyticAt_fun_sum _ fun r _ => ?_)
      by_cases h2 : r.1.1 = t
      · simp only [ite_eq_left h2]
        exact h1 r
      · simp only [ite_eq_right h2]
        exact analyticAt_const
    · simp only [ite_eq_right h']
      exact analyticAt_const

/-- Helper: the output is analytic in a parameter, if the input and the weights are. -/
private theorem anHeadsOut_hd (C : H → Matrix d d ℝ) {n : P → Matrix T d ℝ}
    {y : P → H → OffDiag sees → ℝ} (hn : AnalyticAt ℝ n p) (hy : AnalyticAt ℝ y p) :
    AnalyticAt ℝ (fun x => headsOut C (offWeights sees (y x)) (n x)) p :=
  anSum_hd fun i => anMul_hd (anMul_hd (anOffWeights_hd hy i) hn) analyticAt_const

/-- Helper: the part of the derivative from the values is analytic in a parameter, if the input, its
direction and the weights are. -/
private theorem anDotVal_hd (C : H → Matrix d d ℝ) (Cd : H → E →ₗ[ℝ] Matrix d d ℝ) (η : E)
    {n u : P → Matrix T d ℝ} {y : P → H → OffDiag sees → ℝ} (hn : AnalyticAt ℝ n p)
    (hu : AnalyticAt ℝ u p) (hy : AnalyticAt ℝ y p) :
    AnalyticAt ℝ (fun x => headDotVal C Cd (n x, y x) (u x, η)) p :=
  anSum_hd fun i => anAdd_hd (anMul_hd (anMul_hd (anOffWeights_hd hy i) hu) analyticAt_const)
    (anMul_hd (anMul_hd (anOffWeights_hd hy i) hn) (analyticAt_const (v := Cd i η)))

/-- Helper: the part of the derivative from the scores is analytic in a parameter, if the input, its
direction and the weights are. -/
private theorem anDotSc_hd {sc : H → T → T → E × (d → ℝ) × (d → ℝ) → ℝ}
    (hsc : ∀ i r r', AnalyticOnNhd ℝ (sc i r r') Set.univ) (C : H → Matrix d d ℝ) (q η : E)
    {n u : P → Matrix T d ℝ} {y : P → H → OffDiag sees → ℝ} (hn : AnalyticAt ℝ n p)
    (hu : AnalyticAt ℝ u p) (hy : AnalyticAt ℝ y p) :
    AnalyticAt ℝ (fun x => headDotSc sc C q (n x, y x) (u x, η)) p :=
  anSum_hd fun i => anMul_hd (anMul_hd (anWeightDot_hd (anOffWeights_hd hy i)
    (anScDot_hd (hsc i) q η hn hu)) hn) analyticAt_const

/-- The output of the heads is analytic in the input and the free numbers. -/
theorem analyticOnNhd_headsOut (C : H → Matrix d d ℝ) :
    AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
      headsOut C (offWeights sees x.2) x.1) Set.univ :=
  fun _ _ => anHeadsOut_hd C analyticAt_fst analyticAt_snd

/-- The part of the derivative from the values is analytic in the input and the free numbers. -/
theorem analyticOnNhd_headDotVal (C : H → Matrix d d ℝ) (Cd : H → E →ₗ[ℝ] Matrix d d ℝ)
    (z : Matrix T d ℝ × E) :
    AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => headDotVal C Cd x z)
      Set.univ :=
  fun _ _ => anDotVal_hd C Cd z.2 analyticAt_fst analyticAt_const analyticAt_snd

/-- The part of the derivative from the scores is analytic in the input and the free numbers. -/
theorem analyticOnNhd_headDotSc {sc : H → T → T → E × (d → ℝ) × (d → ℝ) → ℝ}
    (hsc : ∀ i r r', AnalyticOnNhd ℝ (sc i r r') Set.univ) (C : H → Matrix d d ℝ) (q : E)
    (z : Matrix T d ℝ × E) :
    AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => headDotSc sc C q x z)
      Set.univ :=
  fun _ _ => anDotSc_hd hsc C q z.2 analyticAt_fst analyticAt_const analyticAt_snd

end Analytic

/-! ### Two functions that agree near a point, or off a point -/

section Agree

/-- Helper: a function that vanishes on a line has the derivative `0` along it. -/
private theorem fderiv_eq_zero_of_line_hd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {x v : V} (hf : DifferentiableAt ℝ f x) (h : ∀ τ : ℝ, f (x + τ • v) = 0) :
    fderiv ℝ f x v = 0 := by
  have h1 : HasDerivAt (fun τ : ℝ => x + τ • v) v 0 := by
    have h2 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    rwa [one_smul] at h2
  have h3 : HasDerivAt (fun τ : ℝ => f (x + τ • v)) (fderiv ℝ f x v) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by rw [zero_smul, add_zero])
  simp only [h] at h3
  exact h3.unique (hasDerivAt_const _ _)

/-- Helper: two continuous functions of a real number `c` that agree for `c ≠ 0` agree at `0`. -/
private theorem eq_at_zero_hd {V : Type*} [TopologicalSpace V] [T2Space V] {f g : ℝ → V}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ c, c ≠ 0 → f c = g c) : f 0 = g 0 :=
  congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hf hg h) 0

/-- Helper: a function that is analytic everywhere and vanishes on a nonempty open set vanishes
everywhere. -/
private theorem eq_zero_of_isOpen_hd {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : P → V} (hf : ∀ x, AnalyticAt ℝ f x) {G : Set P}
    (hG : IsOpen G) {x₀ : P} (hx₀ : x₀ ∈ G) (h : ∀ x ∈ G, f x = 0) (x : P) : f x = 0 := by
  have h1 : AnalyticOnNhd ℝ f Set.univ := fun x _ => hf x
  have h2 : f =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [hG.mem_nhds hx₀] with x hx
    exact h x hx
  exact h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ x₀) h2
    (Set.mem_univ x)

end Agree

/-! ### The count -/

section Count

variable [DecidableEq d] [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees] {H : Type}
  [Fintype H] {sc : H → T → T → E × (d → ℝ) × (d → ℝ) → ℝ} {C : H → Matrix d d ℝ}
  {Cd : H → E →ₗ[ℝ] Matrix d d ℝ} {q : E} {S' : Matrix d d ℝ}

omit [DecidableEq d] in
/-- With all weights on the token itself, the output is `n S`. -/
theorem headsOut_offWeights_zero (C : H → Matrix d d ℝ) (n : Matrix T d ℝ) :
    headsOut C (offWeights sees (0 : H → OffDiag sees → ℝ)) n = n * ∑ i, C i := by
  unfold headsOut
  simp only [offWeights_zero_hd, Matrix.one_mul, Matrix.mul_sum]

omit [DecidableEq d] in
/-- With all weights on the token itself, the derivative is `u S + n Ṡ`. -/
theorem headDotVal_zero (n u : Matrix T d ℝ) (η : E) :
    headDotVal C Cd (n, (0 : H → OffDiag sees → ℝ)) (u, η)
      = u * (∑ i, C i) + n * ∑ i, Cd i η := by
  rw [headDotVal_apply]
  simp only [offWeights_zero_hd, Matrix.one_mul, Matrix.mul_sum, Finset.sum_add_distrib]

omit [DecidableEq d] in
/-- With all weights on the token itself, the weights do not move. -/
theorem headDotSc_zero (n u : Matrix T d ℝ) (η : E) :
    headDotSc sc C q (n, (0 : H → OffDiag sees → ℝ)) (u, η) = 0 := by
  rw [headDotSc_apply]
  simp only [offWeights_zero_hd, weightDot_one_hd, Matrix.zero_mul, Finset.sum_const_zero]

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- Helper: a row of `ñ`. -/
private theorem tangentRMS_row_hd (Z : Matrix d d ℝ) (n : Matrix T d ℝ) (t : T) :
    tangentRMS Z n t = n t ᵥ* Z - ((n t ᵥ* Z) ⬝ᵥ n t / (Fintype.card d : ℝ)) • n t := rfl

variable (sees sc C Cd q) in
/-- Helper: **the derivative of the output** at the input `n` and the free numbers `y`, when the
input moves along `ñ = tangentRMS Z n` and the weights along `η`. -/
private noncomputable def dotRMS_hd (Z : Matrix d d ℝ) (η : E) (n : Matrix T d ℝ)
    (y : H → OffDiag sees → ℝ) : Matrix T d ℝ :=
  headDotVal C Cd (n, y) (tangentRMS Z n, η) + headDotSc sc C q (n, y) (tangentRMS Z n, η)

/-- Helper: **the derivative is given by its values at `y = 0`:** if it is a function `F'` of the
output, where the output lies in an open and dense set `U`, then its value at `(n, y)` is the one at
`(out S⁻¹, 0)`, for all `n` and `y`: the output is the same at the two points, and both sides are
analytic. -/
private theorem transport_hd {ε : ℝ} (hε : 0 < ε)
    (hsc : ∀ i r r', AnalyticOnNhd ℝ (sc i r r') Set.univ) (hS : (∑ i, C i) * S' = 1)
    {Z : Matrix d d ℝ} {η : E} {U : Set (Matrix T d ℝ)} (hUo : IsOpen U) (hUd : Dense U)
    {F' : Matrix T d ℝ → Matrix T d ℝ}
    (hF : ∀ h y, headsOut C (offWeights sees y) (rmsNorm ε h) ∈ U →
      dotRMS_hd sees sc C Cd q Z η (rmsNorm ε h) y
        = F' (headsOut C (offWeights sees y) (rmsNorm ε h)))
    (n : Matrix T d ℝ) (y : H → OffDiag sees → ℝ) :
    dotRMS_hd sees sc C Cd q Z η n y
      = dotRMS_hd sees sc C Cd q Z η (headsOut C (offWeights sees y) n * S') 0 := by
  have hS2 : S' * ∑ i, C i = 1 := mul_eq_one_comm.1 hS
  have hRo : IsOpen (Set.range (rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ)) :=
    (isOpenMap_rmsNorm hε).isOpen_range
  -- the output, and the input with the same output at `y = 0`
  have ho : ∀ x : Matrix T d ℝ × (H → OffDiag sees → ℝ),
      AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
        headsOut C (offWeights sees x.2) x.1) x := fun x => analyticOnNhd_headsOut C x trivial
  have hm : ∀ x : Matrix T d ℝ × (H → OffDiag sees → ℝ),
      AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
        headsOut C (offWeights sees x.2) x.1 * S') x := fun x => anMul_hd (ho x) analyticAt_const
  -- the difference of the two sides is analytic
  have hf : ∀ x : Matrix T d ℝ × (H → OffDiag sees → ℝ),
      AnalyticAt ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) =>
        dotRMS_hd sees sc C Cd q Z η x.1 x.2
          - dotRMS_hd sees sc C Cd q Z η (headsOut C (offWeights sees x.2) x.1 * S') 0) x := by
    intro x
    have h1 := anDotVal_hd C Cd η (analyticAt_fst (p := x)) (anTangentRMS_hd Z analyticAt_fst)
      analyticAt_snd
    have h2 := anDotSc_hd hsc C q η (analyticAt_fst (p := x)) (anTangentRMS_hd Z analyticAt_fst)
      analyticAt_snd
    have h3 := anDotVal_hd (sees := sees) C Cd η (hm x) (anTangentRMS_hd Z (hm x))
      (analyticAt_const (v := 0))
    have h4 := anDotSc_hd (sees := sees) hsc C q η (hm x) (anTangentRMS_hd Z (hm x))
      (analyticAt_const (v := 0))
    exact (anAdd_hd h1 h2).fun_sub (anAdd_hd h3 h4)
  -- the open set on which both sides are values of `F'`
  have hoc := continuous_iff_continuousAt.2 fun x => (ho x).continuousAt
  have hmc := continuous_iff_continuousAt.2 fun x => (hm x).continuousAt
  have hG := ((hRo.preimage continuous_fst).inter (hRo.preimage hmc)).inter (hUo.preimage hoc)
  -- it is not empty
  have hV : IsOpen {m : Matrix T d ℝ | m * S' ∈ Set.range (rmsNorm ε)} :=
    hRo.preimage (Continuous.matrix_mul continuous_id continuous_const)
  obtain ⟨m, hmU, hmV⟩ := hUd.inter_open_nonempty _ hV ⟨rmsNorm ε 0 * ∑ i, C i, 0, by
    rw [Matrix.mul_assoc, hS, Matrix.mul_one]⟩
  have hout : headsOut C (offWeights sees (0 : H → OffDiag sees → ℝ)) (m * S') = m := by
    rw [headsOut_offWeights_zero, Matrix.mul_assoc, hS2, Matrix.mul_one]
  refine sub_eq_zero.1 (eq_zero_of_isOpen_hd hf hG (x₀ := (m * S', 0)) ⟨⟨hmU, ?_⟩, ?_⟩ ?_ (n, y))
  · show headsOut C (offWeights sees (0 : H → OffDiag sees → ℝ)) (m * S') * S'
      ∈ Set.range (rmsNorm ε)
    rw [hout]
    exact hmU
  · show headsOut C (offWeights sees (0 : H → OffDiag sees → ℝ)) (m * S') ∈ U
    rw [hout]
    exact hmV
  · rintro ⟨n, y⟩ ⟨⟨⟨h, hh⟩, ⟨h', hh'⟩⟩, hU⟩
    have e1 : rmsNorm ε h = n := hh
    have e2 : rmsNorm ε h' = headsOut C (offWeights sees y) n * S' := hh'
    have hU' : headsOut C (offWeights sees y) n ∈ U := hU
    have e3 : headsOut C (offWeights sees (0 : H → OffDiag sees → ℝ))
        (headsOut C (offWeights sees y) n * S') = headsOut C (offWeights sees y) n := by
      rw [headsOut_offWeights_zero, Matrix.mul_assoc, hS2, Matrix.mul_one]
    have h1 := hF h y
    have h2 := hF h' 0
    rw [e1] at h1
    rw [e2, e3] at h2
    exact sub_eq_zero.2 ((h1 hU').trans (h2 hU').symm)

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- Helper: the scores do not move at the input `0`, for a direction `0` of the input. -/
private theorem scDot_zero_hd {sc : T → T → E × (d → ℝ) × (d → ℝ) → ℝ}
    (hsc : ∀ r r', AnalyticOnNhd ℝ (sc r r') Set.univ) (h0 : ∀ r r' q b, sc r r' (q, 0, b) = 0)
    (n u : Matrix T d ℝ) (η : E) {t : T} (hn : n t = 0) (hu : u t = 0) (r : T) :
    headScDot sc q n u η t r = 0 := by
  show fderiv ℝ (sc t r) (q, n t, n r) (η, u t, u r) = 0
  rw [hn, hu]
  refine fderiv_eq_zero_of_line_hd (hsc t r _ trivial).differentiableAt fun τ => ?_
  have h1 : ((q, 0, n r) + τ • (η, 0, u r) : E × (d → ℝ) × (d → ℝ))
      = (q + τ • η, 0, n r + τ • u r) :=
    Prod.ext rfl (Prod.ext (by simp) rfl)
  rw [h1, h0]

omit [DecidableEq d] in
/-- Helper: **the part of the derivative of first order in the input:** at the input `c n` the
derivative is `c L(c)` with a continuous function `L`, and `L(0) = ∑_i (π_i n Z C_i + π_i n Ċ_i)`,
since the scores do not move at the input `0`. -/
private theorem firstOrder_hd (hsc : ∀ i r r', AnalyticOnNhd ℝ (sc i r r') Set.univ)
    (h0 : ∀ i r r' q b, sc i r r' (q, 0, b) = 0) (Z : Matrix d d ℝ) (η : E) (n : Matrix T d ℝ)
    (y : H → OffDiag sees → ℝ) : ∃ L : ℝ → Matrix T d ℝ, Continuous L
      ∧ L 0 = headDotVal C Cd (n, y) (n * Z, η)
      ∧ ∀ c : ℝ, dotRMS_hd sees sc C Cd q Z η (c • n) y = c • L c := by
  -- `ñ` at `c n` is `c (n Z - c² w)`
  obtain ⟨w, hw⟩ : ∃ w, w = n * Z - tangentRMS Z n := ⟨_, rfl⟩
  have hu : ∀ c : ℝ, tangentRMS Z (c • n) = c • (n * Z - c ^ 2 • w) := fun c => by
    funext r
    have h1 : w r = ((n r ᵥ* Z) ⬝ᵥ n r / (Fintype.card d : ℝ)) • n r := by
      rw [hw]
      exact sub_sub_cancel _ _
    show (c • n r) ᵥ* Z - (((c • n r) ᵥ* Z) ⬝ᵥ (c • n r) / (Fintype.card d : ℝ)) • (c • n r)
      = c • (n r ᵥ* Z - c ^ 2 • w r)
    rw [h1, Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul]
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨fun c => headDotVal C Cd (n, y) (n * Z - c ^ 2 • w, η)
    + ∑ i, weightDot (offWeights sees y i)
      (headScDot (sc i) q (c • n) (c • (n * Z - c ^ 2 • w)) η) * n * C i, ?_, ?_, fun c => ?_⟩
  · -- `L` is analytic
    refine continuous_iff_continuousAt.2 fun c => AnalyticAt.continuousAt (𝕜 := ℝ) ?_
    have h1 : AnalyticAt ℝ (fun c : ℝ => n * Z - c ^ 2 • w) c :=
      analyticAt_const.fun_sub (anSmul_hd (analyticAt_id.pow 2) analyticAt_const)
    have h2 : AnalyticAt ℝ (fun c : ℝ => c • n) c := anSmul_hd analyticAt_id analyticAt_const
    exact anAdd_hd (anDotVal_hd C Cd η analyticAt_const h1 analyticAt_const)
      (anSum_hd fun i => anMul_hd (anMul_hd (anWeightDot_hd analyticAt_const
        (anScDot_hd (hsc i) q η h2 (anSmul_hd analyticAt_id h1))) analyticAt_const)
        analyticAt_const)
  · -- at `c = 0` the scores do not move
    have h1 : ∀ i, headScDot (sc i) q ((0 : ℝ) • n) ((0 : ℝ) • (n * Z - (0 : ℝ) ^ 2 • w)) η = 0 :=
      fun i => by
        ext t r
        exact scDot_zero_hd (hsc i) (h0 i) _ _ η (zero_smul ℝ (n t)) (zero_smul ℝ _) r
    have h2 : ∀ P : Matrix T T ℝ, weightDot P 0 = 0 := fun P => by
      have h3 := weightDot_smul 0 P 0
      rwa [zero_smul, zero_smul] at h3
    simp only [h1, h2, Matrix.zero_mul, Finset.sum_const_zero, add_zero]
    rw [zero_pow two_ne_zero, zero_smul, sub_zero]
  · rw [dotRMS_hd, hu, smul_add, headDotVal_apply, headDotVal_apply, headDotSc_apply,
      Finset.smul_sum, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mul_smul, Matrix.smul_mul]

variable (sees sc C Cd q S') in
/-- Helper: **what the derivative says of `(Z, η)`,** once it is given by its values at `y = 0`. -/
private def Transported_hd (Z : Matrix d d ℝ) (η : E) : Prop :=
  ∀ (n : Matrix T d ℝ) (y : H → OffDiag sees → ℝ), dotRMS_hd sees sc C Cd q Z η n y
    = dotRMS_hd sees sc C Cd q Z η (headsOut C (offWeights sees y) n * S') 0

variable (C Cd S') in
/-- Helper: the matrix `Z' = S⁻¹ (Z S + ∑_i Ċ_i(η))`, linear in `(Z, η)`. -/
private noncomputable def outMat_hd : (Matrix d d ℝ × E) →ₗ[ℝ] Matrix d d ℝ where
  toFun p := S' * (p.1 * (∑ i, C i) + ∑ i, Cd i p.2)
  map_add' p p' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Finset.sum_add_distrib, ← Matrix.mul_add,
      Matrix.add_mul]
    congr 1
    abel
  map_smul' c p := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, ← Finset.smul_sum, Matrix.smul_mul,
      ← smul_add, Matrix.mul_smul, RingHom.id_apply]

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- Helper: `n S⁻¹ Z S + n S⁻¹ ∑_i Ċ_i(η) = n Z'`. -/
private theorem mul_outMat_hd (n : Matrix T d ℝ) (Z : Matrix d d ℝ) (η : E) :
    n * S' * Z * (∑ i, C i) + n * S' * ∑ i, Cd i η = n * outMat_hd C Cd S' (Z, η) := by
  have h : outMat_hd C Cd S' (Z, η) = S' * (Z * (∑ i, C i) + ∑ i, Cd i η) := rfl
  rw [h]
  simp only [Matrix.mul_add, Matrix.mul_assoc]

omit [DecidableEq d] in
/-- Helper: **the first order in the input:** `∑_i (π_i n Z C_i + π_i n Ċ_i) = out(n, y) Z'`. -/
private theorem dotVal_eq_hd (hsc : ∀ i r r', AnalyticOnNhd ℝ (sc i r r') Set.univ)
    (h0 : ∀ i r r' q b, sc i r r' (q, 0, b) = 0) {Z : Matrix d d ℝ} {η : E}
    (htr : Transported_hd sees sc C Cd q S' Z η) (n : Matrix T d ℝ) (y : H → OffDiag sees → ℝ) :
    headDotVal C Cd (n, y) (n * Z, η)
      = headsOut C (offWeights sees y) n * outMat_hd C Cd S' (Z, η) := by
  obtain ⟨L, hL, hL0, hLc⟩ := firstOrder_hd (sees := sees) (C := C) (Cd := Cd) (q := q) hsc h0 Z η
    n y
  obtain ⟨M, hM, hM0, hMc⟩ := firstOrder_hd (sees := sees) (C := C) (Cd := Cd) (q := q) hsc h0 Z η
    (headsOut C (offWeights sees y) n * S') 0
  have h1 : L 0 = M 0 := eq_at_zero_hd hL hM fun c hc => by
    have h2 := htr (c • n) y
    have h3 : headsOut C (offWeights sees y) (c • n) = c • headsOut C (offWeights sees y) n := by
      unfold headsOut
      simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    rw [h3, Matrix.smul_mul, hLc, hMc] at h2
    exact smul_right_injective _ hc h2
  rw [← hL0, h1, hM0, headDotVal_zero, mul_outMat_hd]

omit [DecidableEq d] in
/-- Helper: `∑_i (π_i n Z C_i + π_i n Ċ_i) = ∑_i π_i n (Z C_i + Ċ_i)`. -/
private theorem dotVal_mul_hd (n : Matrix T d ℝ) (y : H → OffDiag sees → ℝ) (Z : Matrix d d ℝ)
    (η : E) : headDotVal C Cd (n, y) (n * Z, η)
      = headsOut (fun i => Z * C i + Cd i η) (offWeights sees y) n := by
  rw [headDotVal_apply]
  unfold headsOut
  simp only [Matrix.mul_add, Matrix.mul_assoc]

omit [DecidableEq d] [Fintype H] in
/-- Helper: with `n_t = 0` and the weight `1/2` for `s` in the heads `J`, row `t` of `π_i n D` is
`n_s D / 2` for `i ∈ J`, and `0` for the other heads. -/
private theorem half_row_hd {J : H → Prop} [DecidablePred J] {y : H → OffDiag sees → ℝ} {t s : T}
    (hy : ∀ i, offWeights sees y i = if J i then halfMat_hd t s else 1) {n : Matrix T d ℝ}
    (hn : n t = 0) (i : H) (D : Matrix d d ℝ) :
    (offWeights sees y i * n * D) t = if J i then ((1 / 2 : ℝ) • n s) ᵥ* D else 0 := by
  rw [Matrix.mul_apply_eq_vecMul, hy]
  by_cases hi : J i
  · simp only [hi, ite_true]
    rw [halfMat_mul_row_hd, hn, zero_add]
  · simp only [hi, ite_false]
    rw [Matrix.one_mul, hn, Matrix.zero_vecMul]

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: a hidden state with `n_t = 0` and `n_s = b`. -/
private theorem exists_input_hd {t s : T} (hst : s ≠ t) (b : d → ℝ) :
    ∃ n : Matrix T d ℝ, n t = 0 ∧ n s = b :=
  ⟨fun r => if r = s then b else 0, ite_eq_right hst.symm, ite_eq_left rfl⟩

omit [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d] in
/-- Helper: a row of a sum of matrices. -/
private theorem sum_row_hd (g : H → Matrix T d ℝ) (t : T) : (∑ i, g i) t = ∑ i, g i t :=
  Finset.sum_apply _ _ _

/-- Helper: **the values of every head:** `Z C_i + Ċ_i = C_i Z'`. -/
private theorem values_hd (hsc : ∀ i r r', AnalyticOnNhd ℝ (sc i r r') Set.univ)
    (h0 : ∀ i r r' q b, sc i r r' (q, 0, b) = 0) (hrefl : ∀ r, sees r r) {t s : T} (hst : s ≠ t)
    (hts : sees t s) {Z : Matrix d d ℝ} {η : E} (htr : Transported_hd sees sc C Cd q S' Z η)
    (i : H) : Z * C i + Cd i η = C i * outMat_hd C Cd S' (Z, η) := by
  classical
  refine Matrix.ext_of_single_vecMul fun a => ?_
  obtain ⟨n, hnt, hns⟩ := exists_input_hd hst (Pi.single a (1 : ℝ) : d → ℝ)
  -- only the head `i` moves a weight, and row `t` is half of the row `n_s`
  obtain ⟨y, hy⟩ := exists_half_hd hrefl hts fun j => j = i
  have h1 := congrFun (dotVal_eq_hd hsc h0 htr n y) t
  have h2 : ∀ D : H → Matrix d d ℝ, headsOut D (offWeights sees y) n t
      = ((1 / 2 : ℝ) • Pi.single a (1 : ℝ)) ᵥ* D i := fun D => by
    unfold headsOut
    rw [sum_row_hd]
    simp only [half_row_hd hy hnt, hns, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [dotVal_mul_hd, h2, Matrix.mul_apply_eq_vecMul, h2, Matrix.vecMul_vecMul, Matrix.smul_vecMul,
    Matrix.smul_vecMul] at h1
  exact smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h1

/-- Helper: **`⟨b Z, b⟩ = 0` for every row `b`,** so `Z` is antisymmetric. In all heads the token
`t` gives the weight `1/2` to `s`, where `n_t = 0` and `n_s = b`. In row `t` no score moves, and
with `k = ⟨b Z, b⟩ / d` the two sides are `(b Z - k b) S / 2 + b Ṡ / 2` and
`(b Z / 2 - k b / 8) S + b Ṡ / 2`. -/
private theorem quad_eq_zero_hd (hsc : ∀ i r r', AnalyticOnNhd ℝ (sc i r r') Set.univ)
    (h0 : ∀ i r r' q b, sc i r r' (q, 0, b) = 0) (hS : (∑ i, C i) * S' = 1)
    (hrefl : ∀ r, sees r r) {t s : T} (hst : s ≠ t) (hts : sees t s) {Z : Matrix d d ℝ} {η : E}
    (htr : Transported_hd sees sc C Cd q S' Z η) (b : d → ℝ) : (b ᵥ* Z) ⬝ᵥ b = 0 := by
  classical
  obtain ⟨n, hnt, hns⟩ := exists_input_hd hst b
  obtain ⟨y, hy⟩ := exists_half_hd (H := H) hrefl hts fun _ => True
  simp only [ite_true] at hy
  -- the output is `π n S`
  have hout : headsOut C (offWeights sees y) n * S' = halfMat_hd t s * n := by
    unfold headsOut
    simp only [hy]
    rw [← Matrix.mul_sum, Matrix.mul_assoc, hS, Matrix.mul_one]
  have hut : tangentRMS Z n t = 0 := by
    rw [tangentRMS_row_hd, hnt, smul_zero, Matrix.zero_vecMul, sub_zero]
  have hus : tangentRMS Z n s = b ᵥ* Z - ((b ᵥ* Z) ⬝ᵥ b / (Fintype.card d : ℝ)) • b := by
    rw [tangentRMS_row_hd, hns]
  -- the left side: no weight of the token `t` moves
  have h1 : dotRMS_hd sees sc C Cd q Z η n y t
      = (halfMat_hd t s * tangentRMS Z n * (∑ i, C i) + halfMat_hd t s * n * ∑ i, Cd i η) t := by
    have h2 : headDotSc sc C q (n, y) (tangentRMS Z n, η) t = 0 := by
      rw [headDotSc_apply, sum_row_hd]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.mul_apply_eq_vecMul, hy, weightDot_half_row_hd,
        scDot_zero_hd (hsc i) (h0 i) _ _ η hnt hut, scDot_zero_hd (hsc i) (h0 i) _ _ η hnt hut,
        sub_zero, mul_zero, zero_smul, Matrix.zero_vecMul]
    have h3 : headDotVal C Cd (n, y) (tangentRMS Z n, η)
        = halfMat_hd t s * tangentRMS Z n * (∑ i, C i) + halfMat_hd t s * n * ∑ i, Cd i η := by
      rw [headDotVal_apply]
      simp only [hy, Matrix.mul_sum, Finset.sum_add_distrib]
    show headDotVal C Cd (n, y) (tangentRMS Z n, η) t + headDotSc sc C q (n, y) _ t = _
    rw [h2, h3, add_zero]
  -- the right side
  have h4 := congrFun (htr n y) t
  rw [h1, hout, dotRMS_hd, headDotVal_zero, headDotSc_zero, add_zero] at h4
  have h5 : (halfMat_hd t s * tangentRMS Z n) t = tangentRMS Z (halfMat_hd t s * n) t := by
    have h6 : (halfMat_hd t s * tangentRMS Z n * (∑ i, C i)) t
        = (tangentRMS Z (halfMat_hd t s * n) * ∑ i, C i) t := add_right_cancel h4
    have h7 := congrArg (· ᵥ* S') h6
    simpa only [Matrix.mul_apply_eq_vecMul _ (∑ i, C i), Matrix.vecMul_vecMul, hS,
      Matrix.vecMul_one] using h7
  rw [halfMat_mul_row_hd, tangentRMS_row_hd Z (halfMat_hd t s * n), halfMat_mul_row_hd, hut, hus,
    hnt, hns, zero_add, zero_add] at h5
  -- compare the entries
  by_cases hb0 : b = 0
  · rw [hb0, dotProduct_zero]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hb0
  have hd0 : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨j⟩).ne'
  have h6 := congrFun h5 j
  simp only [Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul] at h6
  have h7 : (b ᵥ* Z) ⬝ᵥ b / (Fintype.card d : ℝ) * b j = 0 := by linear_combination (-8 / 3) * h6
  exact (div_eq_zero_iff.1 ((mul_eq_zero.1 h7).resolve_right hj)).resolve_right hd0

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- Helper: for such a `Z` the derivative of RMSNorm along `h Z` is `n Z`. -/
private theorem tangentRMS_eq_hd {Z : Matrix d d ℝ} (hZ : ∀ b : d → ℝ, (b ᵥ* Z) ⬝ᵥ b = 0)
    (n : Matrix T d ℝ) : tangentRMS Z n = n * Z := by
  funext t
  rw [tangentRMS_row_hd, hZ, zero_div, zero_smul, sub_zero]
  rfl

omit [DecidableEq d] in
/-- Helper: **no weight moves,** and the derivative is `out(n, y) Z'`. -/
private theorem dotRMS_eq_hd (hsc : ∀ i r r', AnalyticOnNhd ℝ (sc i r r') Set.univ)
    (h0 : ∀ i r r' q b, sc i r r' (q, 0, b) = 0) {Z : Matrix d d ℝ} {η : E}
    (hZ : ∀ b : d → ℝ, (b ᵥ* Z) ⬝ᵥ b = 0) (htr : Transported_hd sees sc C Cd q S' Z η)
    (n : Matrix T d ℝ) (y : H → OffDiag sees → ℝ) :
    dotRMS_hd sees sc C Cd q Z η n y
        = headsOut C (offWeights sees y) n * outMat_hd C Cd S' (Z, η)
      ∧ headDotSc sc C q (n, y) (n * Z, η) = 0 := by
  have h1 : dotRMS_hd sees sc C Cd q Z η n y
      = headsOut C (offWeights sees y) n * outMat_hd C Cd S' (Z, η) := by
    rw [htr n y, dotRMS_hd, headDotVal_zero, headDotSc_zero, tangentRMS_eq_hd hZ, add_zero,
      mul_outMat_hd]
  refine ⟨h1, ?_⟩
  rw [dotRMS_hd, tangentRMS_eq_hd hZ, dotVal_eq_hd hsc h0 htr] at h1
  exact add_eq_left.1 h1

omit [DecidableEq d] in
/-- Helper: **no score of `s` for `t` moves** along `(η, n Z)`, for any rows `a`, `b`. -/
private theorem scores_hd (hsc : ∀ i r r', AnalyticOnNhd ℝ (sc i r r') Set.univ)
    (h0r : ∀ i r r' q a, sc i r r' (q, a, 0) = 0) (hrefl : ∀ r, sees r r) {t s : T} (hst : s ≠ t)
    (hts : sees t s) {Z : Matrix d d ℝ} {η : E} (hC : ∀ i, ∃ b, b ᵥ* C i ≠ 0)
    (h : ∀ (n : Matrix T d ℝ) (y : H → OffDiag sees → ℝ), headDotSc sc C q (n, y) (n * Z, η) = 0)
    (i : H) (a b : d → ℝ) : fderiv ℝ (sc i t s) (q, a, b) (η, a ᵥ* Z, b ᵥ* Z) = 0 := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : (d → ℝ) → ℝ, f = fun b => fderiv ℝ (sc i t s) (q, a, b)
    (η, a ᵥ* Z, b ᵥ* Z) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = fderiv ℝ (sc i t t) (q, a, a) (η, a ᵥ* Z, a ᵥ* Z) := ⟨_, rfl⟩
  -- row `t` of the identity, when only the head `i` moves a weight
  have key : ∀ b, (b - a) ᵥ* C i ≠ 0 → f b = g := by
    intro b hb
    obtain ⟨n, hnt, hns⟩ : ∃ n : Matrix T d ℝ, n t = a ∧ n s = b :=
      ⟨fun r => if r = s then b else a, ite_eq_right hst.symm, ite_eq_left rfl⟩
    obtain ⟨y, hy⟩ := exists_half_hd hrefl hts fun j => j = i
    have h1 := congrFun (h n y) t
    rw [headDotSc_apply, sum_row_hd, Finset.sum_eq_single i] at h1
    · rw [hy, ite_eq_left rfl, Matrix.mul_apply_eq_vecMul, weightDot_half_row_hd,
        Matrix.smul_vecMul, hnt, hns] at h1
      have h2 := (smul_eq_zero.1 h1).resolve_right hb
      have h3 : headScDot (sc i) q n (n * Z) η t s = f b := by
        rw [hf]
        show fderiv ℝ (sc i t s) (q, n t, n s) (η, n t ᵥ* Z, n s ᵥ* Z) = _
        rw [hnt, hns]
      have h4 : headScDot (sc i) q n (n * Z) η t t = g := by
        rw [hg]
        show fderiv ℝ (sc i t t) (q, n t, n t) (η, n t ᵥ* Z, n t ᵥ* Z) = _
        rw [hnt]
      rw [h3, h4] at h2
      linarith
    · intro j _ hj
      rw [hy, ite_eq_right hj, weightDot_one_hd, Matrix.zero_mul, Matrix.zero_mul]
      rfl
    · exact fun h => absurd (Finset.mem_univ i) h
  -- the rows `b` with `(b - a) C_i ≠ 0` are dense
  have hfan : ∀ b, AnalyticAt ℝ f b := fun b => by
    have h1 : AnalyticAt ℝ (fun b : d → ℝ => b ᵥ* Z) b :=
      ((Matrix.vecMulLinear Z).toContinuousLinearMap).analyticAt b
    have h2 : AnalyticAt ℝ (fun b : d → ℝ => fderiv ℝ (sc i t s) (q, a, b)) b :=
      (hsc i t s (q, a, b) trivial).fderiv.comp_of_eq
        (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)) rfl
    rw [hf]
    exact ((ContinuousLinearMap.id ℝ (E × (d → ℝ) × (d → ℝ) →L[ℝ] ℝ)).analyticAt_bilinear
      (_, _)).comp₂ h2 (analyticAt_const.prod (analyticAt_const.prod h1))
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun b => (hfan b).continuousAt
  have hall : ∀ b, f b = g := fun b => by
    by_cases hb : (b - a) ᵥ* C i = 0
    · obtain ⟨b₀, hb₀⟩ := hC i
      have h1 := eq_at_zero_hd (f := fun c : ℝ => f (b + c • b₀)) (g := fun _ => g)
        (hfc.comp (by fun_prop)) continuous_const fun c hc => key _ (by
          rw [add_sub_right_comm, Matrix.add_vecMul, hb, zero_add, Matrix.smul_vecMul]
          exact smul_ne_zero hc hb₀)
      simpa only [zero_smul, add_zero] using h1
    · exact key b hb
  -- at `b = 0` the score does not move
  have hf0 : f 0 = 0 := by
    rw [hf]
    show fderiv ℝ (sc i t s) (q, a, 0) (η, a ᵥ* Z, 0 ᵥ* Z) = 0
    rw [Matrix.zero_vecMul]
    refine fderiv_eq_zero_of_line_hd (hsc i t s _ trivial).differentiableAt fun τ => ?_
    have h1 : ((q, a, 0) + τ • (η, a ᵥ* Z, 0) : E × (d → ℝ) × (d → ℝ))
        = (q + τ • η, a + τ • (a ᵥ* Z), 0) :=
      Prod.ext rfl (Prod.ext rfl (by simp))
    rw [h1, h0r]
  have h1 : f b = 0 := by rw [hall b, ← hall 0, hf0]
  rwa [hf] at h1

omit [Fintype T] in
/-- Helper: a matrix `Z` with `⟨ξ Z, ξ⟩ = 0` for every row `ξ` is antisymmetric. -/
private theorem mem_antisymmetric_hd {Z : Matrix d d ℝ} (hq : ∀ ξ : d → ℝ, (ξ ᵥ* Z) ⬝ᵥ ξ = 0) :
    Z ∈ antisymmetric d := by
  have hd : ∀ i, Z i i = 0 := fun i => by
    simpa only [single_one_vecMul, dotProduct_single, Matrix.row_apply, mul_one] using
      hq (Pi.single i 1)
  show Zᵀ = -Z
  ext i j
  have e := hq (Pi.single j 1 + Pi.single i 1)
  simp only [add_vecMul, dotProduct_add, single_one_vecMul, dotProduct_single, mul_one,
    Pi.add_apply, Matrix.row_apply, hd, zero_add, add_zero] at e
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  linarith

variable (sc C Cd q) in
/-- Helper: **the symmetries of the layer with a change of basis `Z`:** the pairs `(Z, η)` with `Z`
antisymmetric such that `Ċ_i(η) = -Z C_i` and no score of `s₁` and `s₂` for `t` moves along
`(η, n Z)`. -/
private noncomputable def symSpace_hd (t s₁ s₂ : T) : Submodule ℝ (Matrix d d ℝ × E) where
  carrier := {p | p.1 ∈ antisymmetric d ∧ (∀ i, p.1 * C i + Cd i p.2 = 0) ∧ ∀ i a b,
    fderiv ℝ (sc i t s₁) (q, a, b) (p.2, a ᵥ* p.1, b ᵥ* p.1) = 0
      ∧ fderiv ℝ (sc i t s₂) (q, a, b) (p.2, a ᵥ* p.1, b ᵥ* p.1) = 0}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, fun i => ?_, fun i a b => ?_⟩
    · rw [Prod.fst_zero, Prod.snd_zero, Matrix.zero_mul, map_zero, add_zero]
    · rw [Prod.fst_zero, Prod.snd_zero, Matrix.vecMul_zero, Matrix.vecMul_zero]
      exact ⟨map_zero _, map_zero _⟩
  add_mem' := by
    rintro ⟨Z, η⟩ ⟨Z', η'⟩ ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨Submodule.add_mem _ h1 h1', fun i => ?_, fun i a b => ?_⟩
    · show (Z + Z') * C i + Cd i (η + η') = 0
      rw [Matrix.add_mul, map_add, add_add_add_comm]
      exact (congrArg₂ (· + ·) (h2 i) (h2' i)).trans (add_zero 0)
    · have e : ((η + η', a ᵥ* (Z + Z'), b ᵥ* (Z + Z')) : E × (d → ℝ) × (d → ℝ))
          = (η, a ᵥ* Z, b ᵥ* Z) + (η', a ᵥ* Z', b ᵥ* Z') := by
        rw [Matrix.vecMul_add, Matrix.vecMul_add]
        rfl
      show fderiv ℝ (sc i t s₁) (q, a, b) (η + η', a ᵥ* (Z + Z'), b ᵥ* (Z + Z')) = 0
        ∧ fderiv ℝ (sc i t s₂) (q, a, b) (η + η', a ᵥ* (Z + Z'), b ᵥ* (Z + Z')) = 0
      rw [e, map_add, map_add]
      exact ⟨(congrArg₂ (· + ·) (h3 i a b).1 (h3' i a b).1).trans (add_zero 0),
        (congrArg₂ (· + ·) (h3 i a b).2 (h3' i a b).2).trans (add_zero 0)⟩
  smul_mem' := by
    rintro c ⟨Z, η⟩ ⟨h1, h2, h3⟩
    refine ⟨Submodule.smul_mem _ c h1, fun i => ?_, fun i a b => ?_⟩
    · show (c • Z) * C i + Cd i (c • η) = 0
      rw [Matrix.smul_mul, map_smul, ← smul_add]
      exact (congrArg (c • ·) (h2 i)).trans (smul_zero c)
    · have e : ((c • η, a ᵥ* (c • Z), b ᵥ* (c • Z)) : E × (d → ℝ) × (d → ℝ))
          = c • (η, a ᵥ* Z, b ᵥ* Z) := by
        rw [Matrix.vecMul_smul, Matrix.vecMul_smul]
        rfl
      show fderiv ℝ (sc i t s₁) (q, a, b) (c • η, a ᵥ* (c • Z), b ᵥ* (c • Z)) = 0
        ∧ fderiv ℝ (sc i t s₂) (q, a, b) (c • η, a ᵥ* (c • Z), b ᵥ* (c • Z)) = 0
      rw [e, map_smul, map_smul]
      exact ⟨(congrArg (c • ·) (h3 i a b).1).trans (smul_zero c),
        (congrArg (c • ·) (h3 i a b).2).trans (smul_zero c)⟩

omit [Fintype T] [DecidableEq T] [Fintype H] in
/-- Helper: **the dimension of these pairs:** the matrices `Z` give `d (d - 1) / 2`, and the pairs
with `Z = 0` are directions of the weights that move neither the values nor these scores. -/
private theorem finrank_symSpace_le_hd [FiniteDimensional ℝ E] {t s₁ s₂ : T} {sym : ℕ}
    (hflat : ∀ V : Submodule ℝ E, (∀ η ∈ V, (∀ i, Cd i η = 0) ∧ ∀ i a b,
      fderiv ℝ (sc i t s₁) (q, a, b) (η, 0, 0) = 0
        ∧ fderiv ℝ (sc i t s₂) (q, a, b) (η, 0, 0) = 0) → Module.finrank ℝ V ≤ sym) :
    Module.finrank ℝ (symSpace_hd sc C Cd q t s₁ s₂)
      ≤ Fintype.card d * (Fintype.card d - 1) / 2 + sym := by
  let φ : symSpace_hd sc C Cd q t s₁ s₂ →ₗ[ℝ] antisymmetric d :=
    (LinearMap.fst ℝ (Matrix d d ℝ) E ∘ₗ Submodule.subtype _).codRestrict _ fun x => x.2.1
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 : Module.finrank ℝ (LinearMap.range φ) ≤ Module.finrank ℝ (antisymmetric d) :=
    Submodule.finrank_le _
  -- the pairs `(0, η)`
  let V : Submodule ℝ E :=
    (symSpace_hd sc C Cd q t s₁ s₂).comap (LinearMap.inr ℝ (Matrix d d ℝ) E)
  have h3 : Module.finrank ℝ V ≤ sym := by
    refine hflat V fun η hη => ?_
    obtain ⟨-, h4, h5⟩ : ((0 : Matrix d d ℝ), η) ∈ symSpace_hd sc C Cd q t s₁ s₂ := hη
    refine ⟨fun i => ?_, fun i a b => ?_⟩
    · have h6 := h4 i
      rwa [Matrix.zero_mul, zero_add] at h6
    · have h6 := h5 i a b
      rwa [Matrix.vecMul_zero, Matrix.vecMul_zero] at h6
  have h4 : ∀ x : LinearMap.ker φ, ((x : symSpace_hd sc C Cd q t s₁ s₂) : Matrix d d ℝ × E)
      = (0, ((x : symSpace_hd sc C Cd q t s₁ s₂) : Matrix d d ℝ × E).2) := fun x =>
    Prod.ext (congrArg Subtype.val x.2) rfl
  have h5 : Module.finrank ℝ (LinearMap.ker φ) ≤ Module.finrank ℝ V := by
    let j : LinearMap.ker φ →ₗ[ℝ] V :=
      ((LinearMap.snd ℝ (Matrix d d ℝ) E ∘ₗ Submodule.subtype _) ∘ₗ
        (LinearMap.ker φ).subtype).codRestrict V fun x => by
          show ((0 : Matrix d d ℝ), ((x : symSpace_hd sc C Cd q t s₁ s₂) : Matrix d d ℝ × E).2)
            ∈ symSpace_hd sc C Cd q t s₁ s₂
          rw [← h4 x]
          exact x.1.2
    refine LinearMap.finrank_le_finrank_of_injective (f := j) fun x y hxy => ?_
    refine Subtype.ext (Subtype.ext ?_)
    rw [h4 x, h4 y]
    exact congrArg (Prod.mk 0) (congrArg Subtype.val hxy)
  rw [finrank_antisymmetric] at h2
  omega

/-- **The count of a layer of heads.** The output at the input `n` and the free numbers `y` is
`∑_i π_i n C_i`, where `S = ∑_i C_i` is invertible, and its derivative is `headDotVal + headDotSc`,
for scores that vanish if one of the two rows is `0`. If the derivative along `(tangentRMS Z n, η)`
is a function of the output, on an open and dense set of outputs, then it is the output times a
matrix `Z' = Zp (Z, η)`, and the `(Z, η)` with `Z' = 0` lie in a space of dimension at most
`d (d - 1) / 2 + sym`, where `sym` bounds the dimension of the directions of the weights that move
neither the values nor the scores of `s₁` and `s₂` for `t`. -/
theorem exists_headCount [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε)
    (hsc : ∀ i r r', AnalyticOnNhd ℝ (sc i r r') Set.univ)
    (h0l : ∀ i r r' q b, sc i r r' (q, 0, b) = 0) (h0r : ∀ i r r' q a, sc i r r' (q, a, 0) = 0)
    (hC : ∀ i, ∃ b, b ᵥ* C i ≠ 0) (hS : IsUnit (∑ i, C i)) (hrefl : ∀ r, sees r r) {t s₁ s₂ : T}
    (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (hs1 : sees t s₁) (hs2 : sees t s₂) {sym : ℕ}
    (hflat : ∀ V : Submodule ℝ E, (∀ η ∈ V, (∀ i, Cd i η = 0) ∧ ∀ i a b,
      fderiv ℝ (sc i t s₁) (q, a, b) (η, 0, 0) = 0
        ∧ fderiv ℝ (sc i t s₂) (q, a, b) (η, 0, 0) = 0) → Module.finrank ℝ V ≤ sym) :
    ∃ (Zp : (Matrix d d ℝ × E) →ₗ[ℝ] Matrix d d ℝ) (K : Submodule ℝ (Matrix d d ℝ × E)),
      Module.finrank ℝ K ≤ Fintype.card d * (Fintype.card d - 1) / 2 + sym ∧
      ∀ (p : Matrix d d ℝ × E) (U : Set (Matrix T d ℝ)) (F' : Matrix T d ℝ → Matrix T d ℝ),
        IsOpen U → Dense U →
        (∀ (h : Matrix T d ℝ) (y : H → OffDiag sees → ℝ),
          headsOut C (offWeights sees y) (rmsNorm ε h) ∈ U →
          headDotVal C Cd (rmsNorm ε h, y) (tangentRMS p.1 (rmsNorm ε h), p.2)
              + headDotSc sc C q (rmsNorm ε h, y) (tangentRMS p.1 (rmsNorm ε h), p.2)
            = F' (headsOut C (offWeights sees y) (rmsNorm ε h))) →
        (∀ (n : Matrix T d ℝ) (y : H → OffDiag sees → ℝ),
          headDotVal C Cd (n, y) (tangentRMS p.1 n, p.2)
              + headDotSc sc C q (n, y) (tangentRMS p.1 n, p.2)
            = headsOut C (offWeights sees y) n * Zp p) ∧
        (Zp p = 0 → p ∈ K) := by
  obtain ⟨S', hS1, -⟩ := isUnit_iff_exists.1 hS
  refine ⟨outMat_hd C Cd S', symSpace_hd sc C Cd q t s₁ s₂, finrank_symSpace_le_hd hflat, ?_⟩
  rintro ⟨Z, η⟩ U F' hUo hUd hF
  have htr : Transported_hd sees sc C Cd q S' Z η := transport_hd hε hsc hS1 hUo hUd hF
  have hZ := quad_eq_zero_hd hsc h0l hS1 hrefl h1 hs1 htr
  have hall := dotRMS_eq_hd hsc h0l hZ htr
  refine ⟨fun n y => (hall n y).1, fun h0 => ⟨mem_antisymmetric_hd hZ, fun i => ?_,
    fun i a b => ⟨?_, ?_⟩⟩⟩
  · exact (values_hd hsc h0l hrefl h1 hs1 htr i).trans (by rw [h0, Matrix.mul_zero])
  · exact scores_hd hsc h0r hrefl h1 hs1 hC (fun n y => (hall n y).2) i a b
  · exact scores_hd hsc h0r hrefl h2 hs2 hC (fun n y => (hall n y).2) i a b

end Count

end Diffusion
