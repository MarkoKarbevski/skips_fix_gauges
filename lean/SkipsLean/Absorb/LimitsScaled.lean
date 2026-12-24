import SkipsLean.Absorb.Limits

/-!
# Skipless pre-RMSNorm networks are limits of residual networks with trainable scales

Paper (extended abstract): Section 5, the proposition "Skipless networks are limits of residual
networks", part (ii): "Under pre-RMSNorm, the same holds when the normalization that reads `h_ℓ` in
these residual networks computes `N(μ_ℓ h_ℓ)` with a trainable scale `μ_ℓ > 0`." The same is "a
limit of residual networks with layers of the same kinds and widths, uniformly on bounded sets of
inputs". Proof: Appendix C, "Skipless networks as limits of residual networks", part (ii), with the
rate `1/t`.

Here `ε > 0`. For `t ≥ 1` the residual network `F_t` has the embedding, the reads and the readout of
the skipless network `F`, the writes `t^ℓ W_write^ℓ` (`Params.writeScale` of `Absorb/Limits.lean`),
and the scale `μ_ℓ = t^{-ℓ}` at the normalization that reads `h_ℓ`, for `0 ≤ ℓ ≤ L`.
-/

namespace Skips

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable (A : Arch T d L)

/-- The hidden states of a network with a scale `μ k` at the fixed map `χ` that reads `h_k`:
`h_0 = x E` and `h_ℓ = h_{ℓ-1} M_ℓ + f_ℓ (χ (μ_{ℓ-1} h_{ℓ-1}) W_read^ℓ) W_write^ℓ`. -/
def hiddenScaled (M : Fin L → Matrix d d ℝ) (μ : Fin (L + 1) → ℝ) (θ : Params A dIn dOut)
    (x : Matrix T dIn ℝ) : Fin (L + 1) → Matrix T d ℝ :=
  Fin.induction (motive := fun _ => Matrix T d ℝ) (x * θ.E)
    (fun ℓ h => h * M ℓ + A.f ℓ (A.χ (μ ℓ.castSucc • h) * θ.read ℓ) * θ.write ℓ)

/-- The function of a network with scales: `y = χ (μ_L h_L) D`. -/
def evalScaled (M : Fin L → Matrix d d ℝ) (μ : Fin (L + 1) → ℝ) (θ : Params A dIn dOut)
    (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  A.χ (μ (Fin.last L) • hiddenScaled A M μ θ x (Fin.last L)) * θ.D

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- The first hidden state of a network with scales. -/
private theorem hiddenScaled_zero_ls (M : Fin L → Matrix d d ℝ) (μ : Fin (L + 1) → ℝ)
    (θ : Params A dIn dOut) (x : Matrix T dIn ℝ) : hiddenScaled A M μ θ x 0 = x * θ.E := rfl

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- The step of a network with scales. -/
private theorem hiddenScaled_succ_ls (M : Fin L → Matrix d d ℝ) (μ : Fin (L + 1) → ℝ)
    (θ : Params A dIn dOut) (x : Matrix T dIn ℝ) (k : Fin L) :
    hiddenScaled A M μ θ x k.succ = hiddenScaled A M μ θ x k.castSucc * M k
      + A.f k (A.χ (μ k.castSucc • hiddenScaled A M μ θ x k.castSucc) * θ.read k) * θ.write k :=
  rfl

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- With all scales `1` the hidden states are those of the network without scales. -/
private theorem hiddenScaled_one_ls (M : Fin L → Matrix d d ℝ) (θ : Params A dIn dOut)
    (x : Matrix T dIn ℝ) (k : Fin (L + 1)) : hiddenScaled A M 1 θ x k = hidden A M θ x k := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k ih =>
    rw [hiddenScaled_succ_ls, Pi.one_apply, one_smul, ih, hidden_succ]

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- With all scales `1` this is the network without scales. -/
theorem evalScaled_one (M : Fin L → Matrix d d ℝ) (θ : Params A dIn dOut)
    (x : Matrix T dIn ℝ) : evalScaled A M 1 θ x = eval A M θ x := by
  simp only [evalScaled, eval, hiddenScaled_one_ls, Pi.one_apply, one_smul]

omit [DecidableEq d] in
/-- The sup norm of a row is at most its Euclidean norm. -/
private theorem norm_le_norm_toLp_ls (v : d → ℝ) :
    ‖v‖ ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ d)‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    PiLp.norm_apply_le (WithLp.toLp 2 v : EuclideanSpace ℝ d) i

omit [DecidableEq d] in
/-- The Euclidean norm of a row is at most `√d` times its sup norm. -/
private theorem norm_toLp_le_ls (v : d → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ d)‖ ≤ Real.sqrt (Fintype.card d) * ‖v‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.sqrt_le_sqrt
  calc ∑ i, ‖(WithLp.toLp 2 v : EuclideanSpace ℝ d) i‖ ^ 2 ≤ ∑ _i : d, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = (Fintype.card d : ℝ) * ‖v‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The scalar estimate behind the Lipschitz bound of `N_ε`: with `a = √(p² + ε)` and
`b = √(q² + ε)`, `|1/b - 1/a| q ≤ |p - q| / √ε`. -/
private theorem abs_inv_sqrt_sub_mul_le_ls {ε : ℝ} (hε : 0 < ε) {p q : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) : |(Real.sqrt (q ^ 2 + ε))⁻¹ - (Real.sqrt (p ^ 2 + ε))⁻¹| * q
      ≤ (Real.sqrt ε)⁻¹ * |p - q| := by
  have he : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have ha2 : Real.sqrt (p ^ 2 + ε) ^ 2 = p ^ 2 + ε := Real.sq_sqrt (by positivity)
  have hb2 : Real.sqrt (q ^ 2 + ε) ^ 2 = q ^ 2 + ε := Real.sq_sqrt (by positivity)
  have hpa : p ≤ Real.sqrt (p ^ 2 + ε) := Real.le_sqrt_of_sq_le (by linarith)
  have hqb : q ≤ Real.sqrt (q ^ 2 + ε) := Real.le_sqrt_of_sq_le (by linarith)
  have hea : Real.sqrt ε ≤ Real.sqrt (p ^ 2 + ε) := Real.sqrt_le_sqrt (by nlinarith)
  have hb : 0 < Real.sqrt (q ^ 2 + ε) := Real.sqrt_pos.2 (by positivity)
  generalize Real.sqrt (p ^ 2 + ε) = a at *
  generalize Real.sqrt (q ^ 2 + ε) = b at *
  have ha : 0 < a := he.trans_le hea
  -- `|a - b| ≤ |p - q|`, from `(a - b)(a + b) = (p - q)(p + q)` and `p + q ≤ a + b`
  have hab : |a - b| ≤ |p - q| := by
    have h1 : |a - b| * (a + b) = |p - q| * (p + q) := by
      have h0 := congrArg abs (show (a - b) * (a + b) = (p - q) * (p + q) by
        linear_combination ha2 - hb2)
      rwa [abs_mul, abs_mul, abs_of_pos (add_pos ha hb), abs_of_nonneg (add_nonneg hp hq)] at h0
    refine le_of_mul_le_mul_right ?_ (add_pos ha hb)
    rw [h1]
    exact mul_le_mul_of_nonneg_left (add_le_add hpa hqb) (abs_nonneg _)
  -- `|1/b - 1/a| q = (1/a) |a - b| (q/b)`, with `q/b ≤ 1` and `1/a ≤ 1/√ε`
  have h2 : |b⁻¹ - a⁻¹| = a⁻¹ * |a - b| * b⁻¹ := by
    rw [show b⁻¹ - a⁻¹ = a⁻¹ * (a - b) * b⁻¹ by field_simp, abs_mul, abs_mul,
      abs_of_pos (inv_pos.2 ha), abs_of_pos (inv_pos.2 hb)]
  have h3 : b⁻¹ * q ≤ 1 := by rw [inv_mul_le_iff₀ hb]; linarith
  have h4 : a⁻¹ ≤ (Real.sqrt ε)⁻¹ := inv_anti₀ he hea
  calc |b⁻¹ - a⁻¹| * q = a⁻¹ * |a - b| * (b⁻¹ * q) := by rw [h2]; ring
    _ ≤ a⁻¹ * |a - b| * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ (Real.sqrt ε)⁻¹ * |p - q| := by rw [mul_one]; gcongr

omit [DecidableEq d] in
/-- `N_ε(v) = v / √(p² + ε)` with `p = ‖v‖₂ / √d`. -/
private theorem rmsRow_eq_ls (ε : ℝ) (v : d → ℝ) :
    rmsRow ε v = (Real.sqrt ((‖(WithLp.toLp 2 v : EuclideanSpace ℝ d)‖
      / Real.sqrt (Fintype.card d)) ^ 2 + ε))⁻¹ • v := by
  have hdot : v ⬝ᵥ v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ d)‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, sq]
  unfold rmsRow
  rw [hdot, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

omit [DecidableEq d] in
/-- `N_ε` is Lipschitz on one row: `‖N_ε(w) - N_ε(v)‖ ≤ ((1 + √d) / √ε) ‖w - v‖` (sup norms). -/
private theorem norm_rmsRow_sub_le_ls {ε : ℝ} (hε : 0 < ε) (v w : d → ℝ) :
    ‖rmsRow ε w - rmsRow ε v‖
      ≤ (Real.sqrt ε)⁻¹ * (1 + Real.sqrt (Fintype.card d)) * ‖w - v‖ := by
  rcases isEmpty_or_nonempty d with hd | hd
  · rw [Subsingleton.elim (rmsRow ε w - rmsRow ε v) 0, norm_zero]; positivity
  have hn : 0 < Real.sqrt (Fintype.card d) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have he : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  -- the Euclidean norms `P = ‖v‖₂` and `Q = ‖w‖₂` satisfy `|P - Q| ≤ √d ‖w - v‖`
  have htri : |‖(WithLp.toLp 2 v : EuclideanSpace ℝ d)‖
      - ‖(WithLp.toLp 2 w : EuclideanSpace ℝ d)‖| ≤ Real.sqrt (Fintype.card d) * ‖w - v‖ := by
    rw [abs_sub_comm]
    exact (abs_norm_sub_norm_le _ _).trans (norm_toLp_le_ls (w - v))
  have hw := norm_le_norm_toLp_ls w
  have hP : 0 ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℝ d)‖ := norm_nonneg _
  have hQ : 0 ≤ ‖(WithLp.toLp 2 w : EuclideanSpace ℝ d)‖ := norm_nonneg _
  rw [rmsRow_eq_ls, rmsRow_eq_ls]
  generalize ‖(WithLp.toLp 2 v : EuclideanSpace ℝ d)‖ = P at *
  generalize ‖(WithLp.toLp 2 w : EuclideanSpace ℝ d)‖ = Q at *
  generalize Real.sqrt (Fintype.card d) = r at *
  have h1 := abs_inv_sqrt_sub_mul_le_ls hε (div_nonneg hP hn.le) (div_nonneg hQ hn.le)
  have hα : (Real.sqrt ((P / r) ^ 2 + ε))⁻¹ ≤ (Real.sqrt ε)⁻¹ :=
    inv_anti₀ he (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (P / r)]))
  have hα0 : 0 ≤ (Real.sqrt ((P / r) ^ 2 + ε))⁻¹ := by positivity
  generalize (Real.sqrt ((P / r) ^ 2 + ε))⁻¹ = α at *
  generalize (Real.sqrt ((Q / r) ^ 2 + ε))⁻¹ = β at *
  -- multiply the scalar estimate by `r = √d`
  have h2 : |β - α| * Q ≤ (Real.sqrt ε)⁻¹ * |P - Q| := by
    rw [← sub_div, abs_div, abs_of_pos hn, ← mul_div_assoc, ← mul_div_assoc] at h1
    exact (div_le_div_iff_of_pos_right hn).1 h1
  -- `β w - α v = α (w - v) + (β - α) w`
  calc ‖β • w - α • v‖ = ‖α • (w - v) + (β - α) • w‖ := by
        congr 1; rw [smul_sub, sub_smul]; abel
    _ ≤ α * ‖w - v‖ + |β - α| * ‖w‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hα0]
    _ ≤ (Real.sqrt ε)⁻¹ * ‖w - v‖ + (Real.sqrt ε)⁻¹ * (r * ‖w - v‖) := by
        refine add_le_add (mul_le_mul_of_nonneg_right hα (norm_nonneg _)) ?_
        exact ((mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans h2).trans
          (mul_le_mul_of_nonneg_left htri (by positivity))
    _ = _ := by ring

omit [DecidableEq d] in
/-- The entries of `N_ε(v)` are at most `√d` in absolute value. -/
private theorem norm_rmsRow_le_ls {ε : ℝ} (hε : 0 < ε) (v : d → ℝ) :
    ‖rmsRow ε v‖ ≤ Real.sqrt (Fintype.card d) := by
  rcases isEmpty_or_nonempty d with hd | hd
  · rw [Subsingleton.elim (rmsRow ε v) 0, norm_zero]; positivity
  have hn : 0 < Real.sqrt (Fintype.card d) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hv := norm_le_norm_toLp_ls v
  rw [rmsRow_eq_ls]
  generalize ‖(WithLp.toLp 2 v : EuclideanSpace ℝ d)‖ = P at *
  generalize Real.sqrt (Fintype.card d) = r at *
  -- `‖v‖ ≤ P = (P/r) r ≤ √((P/r)² + ε) r`
  have ha : 0 < Real.sqrt ((P / r) ^ 2 + ε) := Real.sqrt_pos.2 (by positivity)
  have hPa : P / r ≤ Real.sqrt ((P / r) ^ 2 + ε) := Real.le_sqrt_of_sq_le (by linarith)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ha), inv_mul_le_iff₀ ha]
  exact hv.trans ((div_le_iff₀ hn).1 hPa)

omit [DecidableEq d] in
/-- **`N_ε` is Lipschitz for `ε > 0`,** in the elementwise norm. -/
theorem exists_lipschitz_rmsNorm {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ y z : Matrix T d ℝ, ‖rmsNorm ε y - rmsNorm ε z‖ ≤ K * ‖y - z‖ := by
  refine ⟨(Real.sqrt ε)⁻¹ * (1 + Real.sqrt (Fintype.card d)), fun y z => ?_⟩
  rw [Matrix.norm_def, pi_norm_le_iff_of_nonneg (by positivity)]
  intro t
  exact (norm_rmsRow_sub_le_ls hε (z t) (y t)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - z) t) (by positivity))

omit [DecidableEq d] in
/-- The image of `N_ε` is bounded: every entry is at most `√d` in absolute value. -/
theorem norm_rmsNorm_le {ε : ℝ} (hε : 0 < ε) (y : Matrix T d ℝ) :
    ‖rmsNorm ε y‖ ≤ Real.sqrt (Fintype.card d) := by
  rw [Matrix.norm_def, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro t
  exact norm_rmsRow_le_ls hε (y t)

variable (θ : Params A dIn dOut)

/-- `t^{-(n+1)} (h + t^{n+1} Y) = t^{-1} (t^{-n} h) + Y`: the rescaled step of `F_t`. -/
private theorem inv_pow_succ_smul_add_ls {M : Type*} [AddCommGroup M] [Module ℝ M] {t : ℝ}
    (ht : t ≠ 0) (n : ℕ) (h Y : M) :
    (t ^ (n + 1))⁻¹ • (h + t ^ (n + 1) • Y) = t⁻¹ • ((t ^ n)⁻¹ • h) + Y := by
  rw [smul_add, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht), one_smul, smul_smul, ← mul_inv,
    ← pow_succ']

/-- A bound `C / t` for large `t` gives uniform convergence as `t → ∞`. -/
private theorem tendstoUniformlyOn_of_le_div_ls {α β : Type*} [NormedAddCommGroup β]
    {F : ℝ → α → β} {f : α → β} {s : Set α} {C t₀ : ℝ}
    (h : ∀ x ∈ s, ∀ t, t₀ ≤ t → ‖F t x - f x‖ ≤ C / t) : TendstoUniformlyOn F f atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop t₀, eventually_gt_atTop (|C| / ε),
    eventually_gt_atTop 0] with t ht₀ htC ht0 x hx
  rw [dist_eq_norm, norm_sub_rev]
  rw [div_lt_iff₀ hε] at htC
  calc ‖F t x - f x‖ ≤ C / t := h x hx t ht₀
    _ ≤ |C| / t := div_le_div_of_nonneg_right (le_abs_self C) ht0.le
    _ < ε := (div_lt_iff₀ ht0).2 (by linarith)

/-- **The induction of Proposition 5.1, in abstract form.** Let `s_{k+1} = G_k(s_k)` (the hidden
states of `F`) and `u_{k+1} = t⁻¹ u_k + G_k(u_k)`, `u_0 = s_0` (the hidden states of `F_t`, divided
by `t^k`). If the `s_k` are bounded on `𝒳` and each `G_k` is Lipschitz at the points `s_k(x)` on
bounded neighbourhoods, then `‖u_k - s_k‖ ≤ C_k / t` on `𝒳` for `t ≥ 1`. -/
private theorem exists_bound_of_step_ls {M ι : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {L : ℕ} (𝒳 : Set ι) (G : Fin L → M → M) (s : Fin (L + 1) → ι → M)
    (u : ℝ → Fin (L + 1) → ι → M)
    (hs : ∀ k x, s k.succ x = G k (s k.castSucc x)) (hu0 : ∀ t x, u t 0 x = s 0 x)
    (hu : ∀ t, 1 ≤ t → ∀ k x, u t k.succ x = t⁻¹ • u t k.castSucc x + G k (u t k.castSucc x))
    (hS : ∀ k : Fin L, ∃ S, ∀ x ∈ 𝒳, ‖s k.castSucc x‖ ≤ S)
    (hG : ∀ k C, 0 ≤ C → ∃ K, ∀ x ∈ 𝒳, ∀ y, ‖y - s k.castSucc x‖ ≤ C →
      ‖G k y - G k (s k.castSucc x)‖ ≤ K * ‖y - s k.castSucc x‖) :
    ∀ k, ∃ C, 0 ≤ C ∧ ∀ x ∈ 𝒳, ∀ t, 1 ≤ t → ‖u t k x - s k x‖ ≤ C / t := by
  intro k
  induction k using Fin.induction with
  | zero => exact ⟨0, le_rfl, fun x _ t _ => by rw [hu0, sub_self, norm_zero, zero_div]⟩
  | succ k ih =>
    -- `‖u_k - s_k‖ ≤ C/t`, `‖s_k‖ ≤ S`, and `G_k` is `K`-Lipschitz at `s_k` on the `C`-ball
    obtain ⟨C, hC, h⟩ := ih
    obtain ⟨S, hS⟩ := hS k
    obtain ⟨K, hK⟩ := hG k C hC
    refine ⟨max S 0 + C + max K 0 * C, by positivity, fun x hx t ht => ?_⟩
    have htpos : 0 < t := lt_of_lt_of_le one_pos ht
    have hd := h x hx t ht
    have hdC : ‖u t k.castSucc x - s k.castSucc x‖ ≤ C := hd.trans (div_le_self hC ht)
    have hGd := hK x hx _ hdC
    have hy : ‖u t k.castSucc x‖ ≤ max S 0 + C := by
      calc ‖u t k.castSucc x‖ = ‖s k.castSucc x + (u t k.castSucc x - s k.castSucc x)‖ := by
            rw [add_sub_cancel]
        _ ≤ ‖s k.castSucc x‖ + ‖u t k.castSucc x - s k.castSucc x‖ := norm_add_le _ _
        _ ≤ max S 0 + C := add_le_add ((hS x hx).trans (le_max_left _ _)) hdC
    -- `u_{k+1} - s_{k+1} = t⁻¹ u_k + (G_k(u_k) - G_k(s_k))`
    rw [hu t ht, hs]
    calc ‖t⁻¹ • u t k.castSucc x + G k (u t k.castSucc x) - G k (s k.castSucc x)‖
        = ‖t⁻¹ • u t k.castSucc x + (G k (u t k.castSucc x) - G k (s k.castSucc x))‖ := by
          rw [add_sub_assoc]
      _ ≤ ‖t⁻¹ • u t k.castSucc x‖ + ‖G k (u t k.castSucc x) - G k (s k.castSucc x)‖ :=
          norm_add_le _ _
      _ ≤ (max S 0 + C) / t + max K 0 * (C / t) := by
          gcongr ?_ + ?_
          · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos htpos, inv_mul_eq_div]
            exact div_le_div_of_nonneg_right hy htpos.le
          · exact hGd.trans (mul_le_mul (le_max_left _ _) hd (norm_nonneg _) (le_max_right _ _))
      _ = (max S 0 + C + max K 0 * C) / t := by ring

/-- The block `n ↦ f_ℓ(n W_read^ℓ) W_write^ℓ` of `F`, as a map of its input. -/
private def blockMap_ls (k : Fin L) (n : Matrix T d ℝ) : Matrix T d ℝ :=
  A.f k (n * θ.read k) * θ.write k

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- A block is locally Lipschitz when its map `f_ℓ` is. -/
private theorem locallyLipschitz_blockMap_ls (hf : ∀ ℓ, LocallyLipschitz (A.f ℓ)) (k : Fin L) :
    LocallyLipschitz (blockMap_ls A θ k) :=
  (lipschitzWith_mul_right (θ.write k)).locallyLipschitz.comp
    ((hf k).comp (lipschitzWith_mul_right (θ.read k)).locallyLipschitz)

/-- **The proposition, part (ii), with the rate of its proof:** under pre-RMSNorm with `ε > 0`, if
the maps `f_ℓ` are locally Lipschitz, then on every bounded set of inputs there is `C` such that the
residual network with the writes `t^ℓ W_write^ℓ` and the scales `μ_ℓ = t^{-ℓ}` is within `C/t` of
the skipless network, for all `t ≥ 1`. -/
theorem exists_bound_evalScaled_writeScale {ε : ℝ} (hε : 0 < ε) (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, LocallyLipschitz (A.f ℓ)) (𝒳 : Set (Matrix T dIn ℝ))
    (h𝒳 : Bornology.IsBounded 𝒳) :
    ∃ C : ℝ, ∀ X ∈ 𝒳, ∀ t : ℝ, 1 ≤ t →
      ‖evalScaled A 1 (fun k => (t ^ (k : ℕ))⁻¹) (θ.writeScale t) X - eval A 0 θ X‖ ≤ C / t := by
  -- `s k X`: the hidden states of `F`; `u t k X = t^{-k} h_k`: those of `F_t`, rescaled;
  -- `G_k = B_k ∘ N_ε`: the block of `F` with its normalization
  let s : Fin (L + 1) → Matrix T dIn ℝ → Matrix T d ℝ := fun k X => hidden A 0 θ X k
  let u : ℝ → Fin (L + 1) → Matrix T dIn ℝ → Matrix T d ℝ := fun t k X =>
    (t ^ (k : ℕ))⁻¹ • hiddenScaled A 1 (fun k => (t ^ (k : ℕ))⁻¹) (θ.writeScale t) X k
  let G : Fin L → Matrix T d ℝ → Matrix T d ℝ := fun k y => blockMap_ls A θ k (rmsNorm ε y)
  have hs : ∀ (k : Fin L) X, s k.succ X = G k (s k.castSucc X) := by
    intro k X
    simp only [s, G, hidden_succ, hχ, Pi.zero_apply, Matrix.mul_zero, zero_add, blockMap_ls]
  have hs0 : ∀ X, s 0 X = X * θ.E := fun X => hidden_zero A 0 θ X
  have hu0 : ∀ t X, u t 0 X = s 0 X := by
    intro t X
    rw [hs0]
    simp only [u, hiddenScaled_zero_ls, Fin.val_zero, pow_zero, inv_one, one_smul,
      Params.writeScale]
  -- the scale `μ_k = t^{-k}` turns `h_k` into `u_k`; the write `t^{k+1} W_write` cancels
  -- `t^{-(k+1)}`
  have hu : ∀ t : ℝ, 1 ≤ t → ∀ (k : Fin L) X,
      u t k.succ X = t⁻¹ • u t k.castSucc X + G k (u t k.castSucc X) := by
    intro t ht k X
    have ht0 : t ≠ 0 := (lt_of_lt_of_le one_pos ht).ne'
    simp only [u, G, hiddenScaled_succ_ls, hχ, Fin.val_succ, Fin.val_castSucc, Pi.one_apply,
      Matrix.mul_one, blockMap_ls, Params.writeScale, Matrix.mul_smul]
    exact inv_pow_succ_smul_add_ls ht0 _ _ _
  -- the hidden states of `F` are bounded on `𝒳`: `s_0 = X E`, and `s_{k+1} = B_k(N_ε(s_k))` with
  -- `N_ε(s_k)` in the ball of radius `√d`
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 h𝒳
  have hS : ∀ k, ∃ S, ∀ X ∈ 𝒳, ‖s k X‖ ≤ S := by
    intro k
    induction k using Fin.cases with
    | zero =>
      refine ⟨Fintype.card dIn * R * ‖θ.E‖, fun X hX => ?_⟩
      rw [hs0]
      exact (norm_mul_le_card X θ.E).trans (by gcongr; exact hR X hX)
    | succ k =>
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Matrix T d ℝ)
        (Real.sqrt (Fintype.card d))).exists_bound_of_continuousOn
        (locallyLipschitz_blockMap_ls A θ hf k).continuous.continuousOn
      exact ⟨M, fun X _ => by
        rw [hs]; exact hM _ (mem_closedBall_zero_iff.2 (norm_rmsNorm_le hε _))⟩
  -- `G_k` is Lipschitz: `N_ε` is, and `B_k` is on the ball that contains the image of `N_ε`
  obtain ⟨N, hN⟩ := exists_lipschitz_rmsNorm (T := T) (d := d) hε
  have hG : ∀ (k : Fin L) C, 0 ≤ C → ∃ K, ∀ X ∈ 𝒳, ∀ y, ‖y - s k.castSucc X‖ ≤ C →
      ‖G k y - G k (s k.castSucc X)‖ ≤ K * ‖y - s k.castSucc X‖ := by
    intro k C _
    obtain ⟨K, hK⟩ := (locallyLipschitz_blockMap_ls A θ hf k).locallyLipschitzOn
      |>.exists_lipschitzOnWith_of_compact
        (isCompact_closedBall (0 : Matrix T d ℝ) (Real.sqrt (Fintype.card d)))
    refine ⟨K * N, fun X _ y _ => ?_⟩
    have h1 := hK.dist_le_mul (rmsNorm ε y) (mem_closedBall_zero_iff.2 (norm_rmsNorm_le hε y))
      (rmsNorm ε (s k.castSucc X)) (mem_closedBall_zero_iff.2 (norm_rmsNorm_le hε _))
    rw [dist_eq_norm, dist_eq_norm] at h1
    calc ‖G k y - G k (s k.castSucc X)‖ ≤ K * ‖rmsNorm ε y - rmsNorm ε (s k.castSucc X)‖ := h1
      _ ≤ K * (N * ‖y - s k.castSucc X‖) := mul_le_mul_of_nonneg_left (hN _ _) K.coe_nonneg
      _ = _ := by ring
  -- the induction gives `‖u_L - s_L‖ ≤ C/t`, and `F_t(X) - F(X) = (N_ε(u_L) - N_ε(s_L)) D`
  obtain ⟨C, -, h⟩ := exists_bound_of_step_ls 𝒳 G s u hs hu0 hu (fun k => hS k.castSucc) hG
    (Fin.last L)
  refine ⟨Fintype.card d * (max N 0 * C) * ‖θ.D‖, fun X hX t ht => ?_⟩
  have he : evalScaled A 1 (fun k => (t ^ (k : ℕ))⁻¹) (θ.writeScale t) X - eval A 0 θ X
      = (rmsNorm ε (u t (Fin.last L) X) - rmsNorm ε (s (Fin.last L) X)) * θ.D := by
    simp only [evalScaled, eval, hχ, u, s, Params.writeScale, Matrix.sub_mul]
  have h3 : ‖rmsNorm ε (u t (Fin.last L) X) - rmsNorm ε (s (Fin.last L) X)‖
      ≤ max N 0 * (C / t) :=
    (hN _ _).trans (mul_le_mul (le_max_left _ _) (h X hX t ht) (norm_nonneg _) (le_max_right _ _))
  rw [he]
  calc ‖(rmsNorm ε (u t (Fin.last L) X) - rmsNorm ε (s (Fin.last L) X)) * θ.D‖
      ≤ Fintype.card d * ‖rmsNorm ε (u t (Fin.last L) X) - rmsNorm ε (s (Fin.last L) X)‖
          * ‖θ.D‖ := norm_mul_le_card _ _
    _ ≤ Fintype.card d * (max N 0 * (C / t)) * ‖θ.D‖ := by gcongr
    _ = Fintype.card d * (max N 0 * C) * ‖θ.D‖ / t := by ring

/-- **The proposition, part (ii):** under pre-RMSNorm with `ε > 0`, a skipless network whose layers
are locally Lipschitz is the limit, uniformly on bounded sets of inputs, of residual networks with
layers of the same kinds and widths and positive scales at the normalizations. -/
theorem tendstoUniformlyOn_evalScaled_writeScale {ε : ℝ} (hε : 0 < ε) (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, LocallyLipschitz (A.f ℓ)) (𝒳 : Set (Matrix T dIn ℝ))
    (h𝒳 : Bornology.IsBounded 𝒳) :
    TendstoUniformlyOn (fun (t : ℝ) (X : Matrix T dIn ℝ) =>
        evalScaled A 1 (fun k => (t ^ (k : ℕ))⁻¹) (θ.writeScale t) X)
      (fun X => eval A 0 θ X) atTop 𝒳 := by
  obtain ⟨C, hC⟩ := exists_bound_evalScaled_writeScale A θ hε hχ hf 𝒳 h𝒳
  exact tendstoUniformlyOn_of_le_div_ls hC

end Skips
