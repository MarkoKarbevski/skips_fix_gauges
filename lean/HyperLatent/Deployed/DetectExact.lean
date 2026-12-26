import HyperLatent.Deployed.MixMap
import HyperLatent.Manifold.Kernel
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The doubly stochastic mixing sees all logits but `𝒦`

Paper, Appendix D.2, proof of Theorem 14, the step "The logits for `𝒮`". With gates at the end the
last hidden state is read through all rows `c`. For the map `𝒮` take `φ̄^res_ℓ = f ⊗ Φ` in every
layer, with the matrix `Φ_rm = η_r η'_m` of Lemma 13 and different `η_r`. For `z ≠ 0` the matrix
`e^{z Φ}` is a Vandermonde matrix in the numbers `e^{z η_r}` times a diagonal matrix, so `𝒮(z Φ)` is
invertible, and the rows `c A_L ⋯ A_{ℓ+1}` are all rows. The kernel of `D𝒮(Ω)` is `𝒦`, and Lemma 13
treats the quadratic equation.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

/-- There are columns `η`, `η'` that satisfy the conditions of Lemma 13, with different entries
`η_r` and with the entries `η'_m = m - (n - 1)/2`, `m = 0, …, n - 1`. -/
theorem exists_eta_injective (n : ℕ) : ∃ η η' : Fin n → ℝ, ∑ r, η r = 0 ∧ ∑ m, η' m = 0
    ∧ Function.Injective η ∧ (∀ m, η' m = (m : ℝ) - ((n : ℝ) - 1) / 2)
    ∧ (3 ≤ n → (∀ r, η r ≠ 0) ∧ ∑ r, (η r)⁻¹ ≠ 0 ∧ Function.Injective η') := by
  rcases n with _ | k
  · exact ⟨0, fun m => (m : ℝ) - (((0 : ℕ) : ℝ) - 1) / 2, Finset.sum_of_isEmpty _,
      Finset.sum_of_isEmpty _, fun a => a.elim0, fun _ => rfl, fun h => absurd h (by omega)⟩
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  -- the sum of the numbers `0, …, k`
  have hsum : (∑ m : Fin (k + 1), (m : ℝ)) * 2 = (k + 1) * k := by
    rw [Fin.sum_univ_eq_sum_range (fun m => (m : ℝ)) (k + 1), ← Nat.cast_sum]
    exact_mod_cast Finset.sum_range_id_mul_two (k + 1)
  -- `η = (1, …, k, -k (k + 1) / 2)` and `η'_m = m - k / 2`
  refine ⟨Fin.lastCases (-((k : ℝ) * (k + 1) / 2)) fun r => (r : ℝ) + 1,
    fun m => (m : ℝ) - (((k + 1 : ℕ) : ℝ) - 1) / 2, ?_, ?_, ?_, fun _ => rfl,
    fun hn => ⟨?_, ?_, ?_⟩⟩
  · simp only [Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    rw [Fin.sum_univ_castSucc] at hsum
    simp only [Fin.val_castSucc, Fin.val_last] at hsum
    linarith
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    linarith
  · -- the entries `1, …, k` are different and positive, and the last one is not positive
    have hlast : -((k : ℝ) * (k + 1) / 2) ≤ 0 := neg_nonpos.2 (by positivity)
    intro a b
    refine Fin.lastCases (Fin.lastCases (fun _ => rfl) (fun b h => ?_) b)
      (fun a => Fin.lastCases (fun h => ?_) (fun b h => ?_) b) a
    · simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at h
      linarith [Nat.cast_nonneg (α := ℝ) (b : ℕ)]
    · simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at h
      linarith [Nat.cast_nonneg (α := ℝ) (a : ℕ)]
    · simp only [Fin.lastCases_castSucc, add_left_inj] at h
      exact congrArg Fin.castSucc (Fin.ext (by exact_mod_cast h))
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    intro r
    refine Fin.lastCases ?_ (fun r => ?_) r
    · simp only [Fin.lastCases_last]
      exact neg_ne_zero.2 (by positivity)
    · simp only [Fin.lastCases_castSucc]
      positivity
  · -- the first term is `1`, and the last one is at least `-1/3`
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    simp only [Fin.sum_univ_castSucc, Fin.lastCases_castSucc, Fin.lastCases_last, inv_neg]
    have h1 : (1 : ℝ) ≤ ∑ r : Fin k, ((r : ℝ) + 1)⁻¹ := by
      have h2 := Finset.single_le_sum (f := fun r : Fin k => ((r : ℝ) + 1)⁻¹)
        (fun r _ => by positivity) (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
      simpa only [Nat.cast_zero, zero_add, inv_one] using h2
    have h3 : ((k : ℝ) * (k + 1) / 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
    exact ne_of_gt (by linarith)
  · intro a b h
    have h1 : (a : ℝ) = b := by simpa only [sub_left_inj] using h
    exact Fin.ext (by exact_mod_cast h1)

/-- **`𝒮(z η η'^⊤)` is invertible for `z ≠ 0`,** if the numbers `η_r` are different and the `η'_m`
are the numbers `m` plus a constant. -/
theorem isUnit_det_sinkhorn {n : ℕ} {η η' : Fin n → ℝ} (hη : Function.Injective η) {c : ℝ}
    (hη' : ∀ m, η' m = (m : ℝ) + c) {z : ℝ} (hz : z ≠ 0) :
    IsUnit (sinkhorn (z • Matrix.vecMulVec η η')).det := by
  obtain ⟨r, s, hr, hs, h⟩ := (isScaling_sinkhorn (z • Matrix.vecMulVec η η')).exists_scale
  -- `e^{z η_r (m + c)} = e^{z η_r c} (e^{z η_r})^m`
  have h1 : sinkhorn (z • Matrix.vecMulVec η η')
      = Matrix.diagonal (fun i => r i * Real.exp (z * η i * c))
        * Matrix.vandermonde (fun i => Real.exp (z * η i)) * Matrix.diagonal s := by
    ext i m
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.vandermonde_apply, h, ← Real.exp_nat_mul,
      mul_assoc (r i) (Real.exp (z * η i * c)), ← Real.exp_add, Matrix.smul_apply,
      Matrix.vecMulVec_apply, hη' m, smul_eq_mul]
    congr 3
    ring
  -- the nodes `e^{z η_r}` are different
  have hinj : Function.Injective fun i => Real.exp (z * η i) := fun a b hab =>
    hη (mul_left_cancel₀ hz (Real.exp_injective hab))
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  exact isUnit_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun i _ => (mul_pos (hr i) (Real.exp_pos _)).ne')
    (Matrix.det_vandermonde_ne_zero_iff.2 hinj)) (Finset.prod_ne_zero_iff.2 fun i _ => (hs i).ne'))

/-- The derivative of an analytic map is continuous along a line through `0`. -/
private theorem continuousAt_fderiv_line_de {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {F : E → E'}
    (hF : AnalyticOnNhd ℝ F Set.univ) (Φ X : E) :
    ContinuousAt (fun z : ℝ => fderiv ℝ F (z • Φ) X) 0 := by
  have h1 : ContinuousAt (fderiv ℝ F) ((0 : ℝ) • Φ) := (hF.fderiv _ (Set.mem_univ _)).continuousAt
  have h2 : ContinuousAt (fun z : ℝ => z • Φ) 0 := continuousAt_id.smul continuousAt_const
  have h3 : ContinuousAt (fun z : ℝ => fderiv ℝ F (z • Φ)) 0 :=
    ContinuousAt.comp (f := fun z : ℝ => z • Φ) (x := (0 : ℝ)) h1 h2
  exact h3.clm_apply continuousAt_const

/-- If all mixing matrices are invertible, then the rows `c A_L ⋯ A_{p+1}` are all rows. -/
private theorem exists_tailRow_eq_de {n L : ℕ} {A : Fin L → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ k, IsUnit (A k).det) (p : Fin (L + 1)) (s : Fin n → ℝ) : ∃ c, tailRow A c p = s := by
  induction p using Fin.reverseInduction generalizing s with
  | last => exact ⟨s, tailRow_last A s⟩
  | cast k ih =>
    -- solve `s' A_k = s` first
    obtain ⟨c, hc⟩ := ih (s ᵥ* (A k)⁻¹)
    exact ⟨c, by rw [tailRow_castSucc, hc, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (hA k),
      Matrix.vecMul_one]⟩

/-- The logits before the normalization: `mat(r φ)`, as a linear map of the row `r`. -/
private def rowMat_de {d : Type} [Fintype d] {n : ℕ} (φ : Matrix d (Fin n × Fin n) ℝ) :
    (d → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun r := Matrix.of fun i m => (r ᵥ* φ) (i, m)
  map_add' r r' := by
    ext i m
    simp only [Matrix.add_vecMul, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
  map_smul' a r := by
    ext i m
    simp only [Matrix.smul_vecMul, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply,
      RingHom.id_apply]

variable {d : Type} [Fintype d]

/-- The logits are a positive multiple of `mat(r φ)`, and the factor is the same for `r` and `-r`.
-/
private theorem rowLogits_eq_smul_de {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (φ : Matrix d (Fin n × Fin n) ℝ) (r : d → ℝ) : ∃ a : ℝ, 0 < a
      ∧ rowLogits ε φ r = a • rowMat_de φ r ∧ rowLogits ε φ (-r) = -(a • rowMat_de φ r) := by
  have h0 : (0 : ℝ) ≤ r ⬝ᵥ r := Finset.sum_nonneg fun i _ => mul_self_nonneg (r i)
  refine ⟨(Real.sqrt ((r ⬝ᵥ r) / (Fintype.card d : ℝ) + ε))⁻¹,
    inv_pos.2 (Real.sqrt_pos.2 (by positivity)), ?_, ?_⟩
  · rw [← map_smul]
    rfl
  · have h1 : rowLogits ε φ (-r)
        = rowMat_de φ ((Real.sqrt ((-r ⬝ᵥ -r) / (Fintype.card d : ℝ) + ε))⁻¹ • -r) := rfl
    rw [h1, neg_dotProduct_neg, smul_neg, map_neg, map_smul]

/-- The row of `mat(r φ)` for a unit row `r` is the row of `φ`. -/
private theorem rowMat_single_de [DecidableEq d] {n : ℕ} (φ : Matrix d (Fin n × Fin n) ℝ) (j : d) :
    rowMat_de φ (Pi.single j 1) = logitRow φ j := by
  ext i m
  show (Pi.single j 1 ᵥ* φ) (i, m) = φ j (i, m)
  rw [Matrix.single_one_vecMul]
  rfl

/-- **The linear equation separates:** if `mat(r̂ φ') + X₀` lies in `𝒦` for all rows `r` with
`r_{i₀} ≠ 0`, then all rows of `φ'` and `X₀` lie in `𝒦`. -/
private theorem center_eq_zero_of_rows_de [DecidableEq d] {n : ℕ} {ε : ℝ} (hε : 0 < ε) (i₀ : d)
    (φ' : Matrix d (Fin n × Fin n) ℝ) (X₀ : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ r : d → ℝ, r i₀ ≠ 0 → centerLogits n (rowLogits ε φ' r + X₀) = 0) :
    (∀ j, centerLogits n (logitRow φ' j) = 0) ∧ centerLogits n X₀ = 0 := by
  -- the rows `r` and `-r` together
  have h1 : ∀ r : d → ℝ, r i₀ ≠ 0 →
      centerLogits n (rowMat_de φ' r) = 0 ∧ centerLogits n X₀ = 0 := fun r hr => by
    obtain ⟨a, ha, hp, hm⟩ := rowLogits_eq_smul_de hε φ' r
    have h2 := h r hr
    have h3 := h (-r) (neg_ne_zero.2 hr)
    rw [hp, map_add, map_smul] at h2
    rw [hm, map_add, map_neg, map_smul] at h3
    have h4 : (2 : ℝ) • centerLogits n X₀ = 0 := by
      rw [two_smul]
      calc _ = (a • centerLogits n (rowMat_de φ' r) + centerLogits n X₀)
            + (-(a • centerLogits n (rowMat_de φ' r)) + centerLogits n X₀) := by abel
        _ = 0 := by rw [h2, h3, add_zero]
    have h5 := (smul_eq_zero.1 h4).resolve_left two_ne_zero
    rw [h5, add_zero] at h2
    exact ⟨(smul_eq_zero.1 h2).resolve_left ha.ne', h5⟩
  have hi := h1 (Pi.single i₀ 1) (by rw [Pi.single_eq_same]; exact one_ne_zero)
  refine ⟨fun j => ?_, hi.2⟩
  rw [← rowMat_single_de]
  rcases eq_or_ne j i₀ with rfl | hj
  · exact hi.1
  · -- the unit row `j` is the difference of two rows with the coordinate `1` at `i₀`
    have h2 := (h1 (Pi.single j 1 + Pi.single i₀ 1) (by
      rw [Pi.add_apply, Pi.single_eq_of_ne hj.symm, Pi.single_eq_same, zero_add]
      exact one_ne_zero)).1
    rwa [map_add, map_add, hi.1, add_zero] at h2

/-- The equation of Lemma 13 at `z = 0` follows from the one for `z ≠ 0`, by continuity. -/
private theorem eventually_quadratic_de {n : ℕ} (Φ : Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ᶠ z in 𝓝[≠] (0 : ℝ), ∀ b : Fin n → ℝ,
      fderiv ℝ sinkhorn (z • Φ) (∑ i, b i • X i) *ᵥ b = 0) :
    ∀ᶠ z in 𝓝 (0 : ℝ), ∀ b : Fin n → ℝ,
      fderiv ℝ sinkhorn (z • Φ) (∑ i, b i • X i) *ᵥ b = 0 := by
  have h0 : ∀ b : Fin n → ℝ, fderiv ℝ sinkhorn ((0 : ℝ) • Φ) (∑ i, b i • X i) *ᵥ b = 0 := by
    intro b
    set Z := ∑ i, b i • X i
    have h1 : ContinuousAt (fun z : ℝ => fderiv ℝ sinkhorn (z • Φ) Z) 0 :=
      continuousAt_fderiv_line_de analyticOnNhd_sinkhorn Φ Z
    ext i
    have h2 : ContinuousAt (fun z : ℝ => ∑ j, fderiv ℝ sinkhorn (z • Φ) Z i j * b j) 0 :=
      tendsto_finsetSum _ fun j _ =>
        (continuousAt_pi.1 (continuousAt_pi.1 h1 i) j).mul continuousAt_const
    refine tendsto_nhds_unique (h2.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [h] with z hz
    exact (congrFun (hz b) i).symm
  filter_upwards [eventually_nhdsWithin_iff.1 h] with z hz
  rcases eq_or_ne z 0 with rfl | hne
  · exact h0
  · exact hz hne

/-- **For the map `𝒮` there are matrices `φ̄^res_ℓ` at which the mixing sees all logits but `𝒦`,**
through all rows `c` at the end. -/
theorem exists_detects_exact (n : ℕ) {L : ℕ} (hd : 1 ≤ Fintype.card d) {εg : Fin L → ℝ}
    (hεg : ∀ ℓ, 0 < εg ℓ) :
    ∃ φ : Fin L → Matrix d (Fin n × Fin n) ℝ, (exactMix n).Detects Set.univ εg φ := by
  classical
  obtain ⟨i₀⟩ : Nonempty d := Fintype.card_pos_iff.1 hd
  obtain ⟨η, η', hη0, hη'0, hinj, hη', h3⟩ := exists_eta_injective n
  have hη'c : ∀ m, η' m = (m : ℝ) + -(((n : ℝ) - 1) / 2) := fun m => by rw [hη' m, sub_eq_add_neg]
  -- in every layer the logits are `z Φ`, where `z` is the coordinate `i₀` of the normalized row
  have hlog : ∀ (ε : ℝ) (r : d → ℝ), rowLogits ε (resPoint (Pi.single i₀ 1) η η') r
      = (Skips.rmsRow ε r i₀) • Matrix.vecMulVec η η' := fun ε r => by
    have h1 := mixLogits_resPoint_mk (εg := ε) (f := Pi.single i₀ 1) (η := η) (η' := η')
      (Matrix.of fun _ : Unit => r) ()
    rw [dotProduct_single_one] at h1
    exact h1
  have hz : ∀ {ε : ℝ}, 0 < ε → ∀ r : d → ℝ, r i₀ ≠ 0 → Skips.rmsRow ε r i₀ ≠ 0 := by
    intro ε hε r hr
    have h0 : (0 : ℝ) ≤ r ⬝ᵥ r := Finset.sum_nonneg fun i _ => mul_self_nonneg (r i)
    exact mul_ne_zero (inv_pos.2 (Real.sqrt_pos.2 (by positivity))).ne' hr
  -- so the rows `c A_L ⋯ A_{ℓ+1}` are all rows, where `r_{i₀} ≠ 0`
  have hall : ∀ r : d → ℝ, r i₀ ≠ 0 → ∀ (p : Fin (L + 1)) (s : Fin n → ℝ), ∃ c,
      tailRow (fun j => (exactMix n).S (rowLogits (εg j) (resPoint (Pi.single i₀ 1) η η') r)) c p
        = s := fun r hr => exists_tailRow_eq_de fun k => by
    show IsUnit (sinkhorn (rowLogits (εg k) (resPoint (Pi.single i₀ 1) η η') r)).det
    rw [hlog]
    exact isUnit_det_sinkhorn hinj hη'c (hz (hεg k) r hr)
  refine ⟨fun _ => resPoint (Pi.single i₀ 1) η η', fun ℓ _ φ' X₀ h => ?_, fun ℓ _ X h i => ?_⟩
  · -- the kernel of `D𝒮(Ω)` is `𝒦`
    refine center_eq_zero_of_rows_de (hεg ℓ) i₀ φ' X₀ fun r hr => ?_
    rw [centerLogits_eq_zero_iff, ← ker_fderiv_sinkhorn
      (rowLogits (εg ℓ) (resPoint (Pi.single i₀ 1) η η') r), LinearMap.mem_ker]
    ext i j
    obtain ⟨c, hc⟩ := hall r hr ℓ.succ (Pi.single i 1)
    have h1 := congrFun (h r c (Set.mem_univ c)) j
    rw [hc, Matrix.single_one_vecMul] at h1
    exact h1
  · -- Lemma 13: the numbers `z` take all values near `0`
    refine centerLogits_eq_zero_iff.2 (mem_trivialLogits_of_fderiv_sinkhorn η η' hη0 hη'0 h3 X
      (eventually_quadratic_de _ X ?_) i)
    have hf : (Pi.single i₀ 1 : d → ℝ) ≠ 0 := fun h0 => by
      have h1 := congrFun h0 i₀
      rw [Pi.single_eq_same] at h1
      exact one_ne_zero h1
    filter_upwards [nhdsWithin_le_nhds (exists_state_mk (T := Unit) (hεg ℓ) hf ()),
      self_mem_nhdsWithin] with z hzu hz0 b
    obtain ⟨u, hu⟩ := hzu
    rw [dotProduct_single_one] at hu
    have hu' : Skips.rmsRow (εg ℓ) (u ()) i₀ = z := hu
    have hr : u () i₀ ≠ 0 := fun h0 => hz0 (by
      rw [Set.mem_singleton_iff, ← hu']
      exact mul_eq_zero_of_right _ h0)
    ext j
    obtain ⟨c, hc⟩ := hall (u ()) hr ℓ.succ (Pi.single j 1)
    have h1 := h (u ()) c (Set.mem_univ c) b
    rw [hc, single_one_dotProduct, hlog, hu'] at h1
    exact h1

end HyperLatent
