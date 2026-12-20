import SkipsLean.Depth.FrozenFarMlp
import SkipsLean.Depth.StepTanh
import SkipsLean.Activations.MillsAtInfinity
import SkipsLean.Activations.OneSmallFactor

/-!
# The step for GELU blocks without normalization

Note of 21 December 2026 ("GELU networks: the two cases left open"), Lemma 2.2 (The step at
`θ‡`): "At `θ‡`, for `k < L`, Claim `(D_{k+1})` implies Claim `(D_k)`." Its proof uses `θ‡` only
through the following: `θ‡` is good for the cones (the positive orthants, with the active units
`1, …, d_model`), and there is a nonempty open set `𝒪` of rows `ξ` of the cone of `h_k` with
"(a) the numbers `r_j = (ξ c_j)²`, `j = 1, …, q`, are pairwise distinct; (b) every hidden unit
after `h_{k+1}` has a larger squared slope on the frozen ray than every hidden unit of block
`k+1`". The proof expands the identity for one block on the ray `n = t ξ`; the network after the
block, with its units frozen, is linear, so the expansion has only the levels `0` and
`r_1, …, r_q`, and the remainder from the later blocks decays faster than all of them
(Lemma 2.1, `Depth/FrozenFarMlp.lean`). The levels are removed one by one with Lemma D.9 of the
dimension paper (in the form `one_small_factor_gelu` of `Activations/OneSmallFactor.lean`). The
last part takes a shorter route than the note's Step 3 of Lemma D.12: once `Z W + η_W = 0` and
`η_V = V Z'` are known, the identity (22) says that
`𝐃𝓑_{>k+1}(x)(x Z') + 𝐃_θ𝓑_{>k+1}(x) η` vanishes at the values of block `k`, so by (R3) and
analyticity everywhere, which is (16) for `k+1` with `Z'`; the converse of the claim is not
needed.

Stated here in this form, for every `θ` that is good for the cones: if some matrix `Ξ` with its
rows in `C_k` has (a) for all its rows and hidden units together and (b) between all its rows,
then `(D_{k+1})` implies `(D_k)`. Both conditions are open, so they hold on a neighbourhood of
`Ξ`, which is the open set `𝒪` of the note. Hidden states have the rows `T`; the rows of a
hidden state that block `k` reads are those of `Ξ`, and those that block `ℓ > k` reads along the
frozen ray are `frozenFrom θ A k.succ (g°_k(Ξ_t)) ℓ`.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise Topology

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)]

/-! ### The levels of the expansion on a ray -/

section Levels

open Filter

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
/-- Helper: a finite sum of maps that tend to `0` faster than every power does so too. -/
private theorem ftp_sum_sn {ι : Type*} (s : Finset ι) (f : ι → ℝ → F)
    (h : ∀ i ∈ s, FasterThanPowers (f i)) : FasterThanPowers fun t => ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (fasterThanPowers_iff _).2 fun m => by
      simp only [norm_zero, mul_zero]
      exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [NormedSpace ℝ F] in
/-- Helper: a constant that tends to `0` faster than every power is `0`. -/
private theorem eq_zero_of_ftp_const_sn {c : F} (h : FasterThanPowers fun _ : ℝ => c) : c = 0 := by
  have h0 := (fasterThanPowers_iff _).1 h 0
  simp only [pow_zero, one_mul] at h0
  exact norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h0)

omit [NormedSpace ℝ F] in
/-- Helper: the negative of a map that tends to `0` faster than every power. -/
private theorem ftp_neg_sn {f : ℝ → F} (h : FasterThanPowers f) :
    FasterThanPowers fun t => -f t :=
  h.mono (Eventually.of_forall fun t => by rw [norm_neg])

/-- Helper: equation (25) for GELU on the ray, for one unit with `|ξ c_j| = u`: for `s u ≥ 2`,
with `δ = s u − gelu(s u)` and `e = e^{-(u²/2) s²}`: `δ > 0`, `e ≤ 6 δ`, `δ ≤ s u e`,
`|δ'(s u)| ≤ 4 s u δ`. -/
private theorem gap_sn {u s : ℝ} (h2 : 2 ≤ s * u) :
    0 < s * u - gelu (s * u) ∧
      Real.exp (-(u ^ 2 / 2 * s ^ 2)) ≤ 6 * (s * u - gelu (s * u)) ∧
      s * u - gelu (s * u) ≤ s * u * Real.exp (-(u ^ 2 / 2 * s ^ 2)) ∧
      |1 - geluDeriv (s * u)| ≤ 4 * (s * u) * (s * u - gelu (s * u)) := by
  obtain ⟨h1, h2', h3⟩ := gateFar_gelu.gap (s * u) h2
  have he : (s * u) ^ 2 / ((2 : ℕ) : ℝ) = u ^ 2 / 2 * s ^ 2 := by push_cast; ring
  rw [he] at h1 h2'
  exact ⟨lt_of_lt_of_le (by positivity) h1, by linarith, h2', h3⟩

/-- Helper: one term `δ(s u) N + s δ'(s u) G` tends to `0` faster than every power. -/
private theorem term_ftp0_sn {u : ℝ} (hu : 0 < u) (N G : F) :
    FasterThanPowers fun s : ℝ =>
      (s * u - gelu (s * u)) • N + (s * (1 - geluDeriv (s * u))) • G := by
  refine fasterThanPowers_of_le_pow_mul_exp (A := u * ‖N‖ + 4 * u ^ 2 * ‖G‖) (N := 3) (p := 2)
    (by positivity : 0 < u ^ 2 / 2) (by norm_num) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 / u)] with s hs1 hs2
  have h2 : 2 ≤ s * u := by rwa [div_le_iff₀ hu] at hs2
  obtain ⟨hδ, -, hδe, hδ'⟩ := gap_sn h2
  have hs0 : 0 ≤ s := by linarith
  have he := (Real.exp_pos (-(u ^ 2 / 2 * s ^ 2))).le
  generalize s * u - gelu (s * u) = δ at *
  generalize 1 - geluDeriv (s * u) = δ' at *
  generalize Real.exp (-(u ^ 2 / 2 * s ^ 2)) = e at *
  have hs3 : s ≤ s ^ 3 := le_self_pow₀ hs1 (by norm_num)
  calc ‖δ • N + (s * δ') • G‖ ≤ ‖δ • N‖ + ‖(s * δ') • G‖ := norm_add_le _ _
    _ = δ * ‖N‖ + s * |δ'| * ‖G‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ, abs_mul,
          abs_of_nonneg hs0]
    _ ≤ (s * u * e) * ‖N‖ + s * (4 * (s * u) * (s * u * e)) * ‖G‖ := by
        gcongr
        exact hδ'.trans (by gcongr)
    _ = (u * ‖N‖) * s * e + (4 * u ^ 2 * ‖G‖) * s ^ 3 * e := by ring
    _ ≤ (u * ‖N‖) * s ^ 3 * e + (4 * u ^ 2 * ‖G‖) * s ^ 3 * e := by gcongr
    _ = (u * ‖N‖ + 4 * u ^ 2 * ‖G‖) * s ^ 3 * e := by ring

/-- Helper: `1 / δ(s u₀) ≤ 6 e^{(u₀²/2) s²}` for `s u₀ ≥ 2`. -/
private theorem inv_gap_le_sn {u₀ s : ℝ} (h2 : 2 ≤ s * u₀) :
    (s * u₀ - gelu (s * u₀))⁻¹ ≤ 6 * Real.exp (u₀ ^ 2 / 2 * s ^ 2) := by
  obtain ⟨hδ, he, -, -⟩ := gap_sn h2
  rw [inv_le_iff_one_le_mul₀ hδ]
  have hx : Real.exp (-(u₀ ^ 2 / 2 * s ^ 2)) * Real.exp (u₀ ^ 2 / 2 * s ^ 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hp := (Real.exp_pos (u₀ ^ 2 / 2 * s ^ 2)).le
  calc (1 : ℝ) = Real.exp (-(u₀ ^ 2 / 2 * s ^ 2)) * Real.exp (u₀ ^ 2 / 2 * s ^ 2) := hx.symm
    _ ≤ 6 * (s * u₀ - gelu (s * u₀)) * Real.exp (u₀ ^ 2 / 2 * s ^ 2) := by gcongr
    _ = _ := by ring

/-- Helper: a term of a larger level, divided by `δ(s u₀)`, tends to `0` faster than every
power. -/
private theorem term_ftp_sn {u₀ u : ℝ} (hu₀ : 0 < u₀) (hlt : u₀ < u) (N G : F) :
    FasterThanPowers fun s : ℝ => (s * u₀ - gelu (s * u₀))⁻¹ •
      ((s * u - gelu (s * u)) • N + (s * (1 - geluDeriv (s * u))) • G) := by
  have hu : 0 < u := hu₀.trans hlt
  have hk : 0 < (u ^ 2 - u₀ ^ 2) / 2 := by nlinarith
  refine fasterThanPowers_of_le_pow_mul_exp (A := 6 * (u * ‖N‖ + 4 * u ^ 2 * ‖G‖)) (N := 3)
    (p := 2) hk (by norm_num) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (2 / u₀)] with s hs1 hs2
  have h2₀ : 2 ≤ s * u₀ := by rwa [div_le_iff₀ hu₀] at hs2
  have h2 : 2 ≤ s * u := le_trans h2₀ (by nlinarith)
  have hinv := inv_gap_le_sn h2₀
  obtain ⟨hδ₀, -, -, -⟩ := gap_sn h2₀
  obtain ⟨hδ, -, hδe, hδ'⟩ := gap_sn h2
  have hs0 : 0 ≤ s := by linarith
  have hs3 : s ≤ s ^ 3 := le_self_pow₀ hs1 (by norm_num)
  have hexp : Real.exp (u₀ ^ 2 / 2 * s ^ 2) * Real.exp (-(u ^ 2 / 2 * s ^ 2))
      = Real.exp (-((u ^ 2 - u₀ ^ 2) / 2 * s ^ 2)) := by
    rw [← Real.exp_add]; ring_nf
  have he := (Real.exp_pos (-(u ^ 2 / 2 * s ^ 2))).le
  have hE := (Real.exp_pos (u₀ ^ 2 / 2 * s ^ 2)).le
  -- the term is at most `s³ e^{-(u²/2) s²}` times a constant
  have hterm : ‖(s * u - gelu (s * u)) • N + (s * (1 - geluDeriv (s * u))) • G‖
      ≤ (u * ‖N‖ + 4 * u ^ 2 * ‖G‖) * s ^ 3 * Real.exp (-(u ^ 2 / 2 * s ^ 2)) := by
    generalize s * u - gelu (s * u) = δ at *
    generalize 1 - geluDeriv (s * u) = δ' at *
    generalize Real.exp (-(u ^ 2 / 2 * s ^ 2)) = e at *
    calc ‖δ • N + (s * δ') • G‖ ≤ ‖δ • N‖ + ‖(s * δ') • G‖ := norm_add_le _ _
      _ = δ * ‖N‖ + s * |δ'| * ‖G‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ, abs_mul,
            abs_of_nonneg hs0]
      _ ≤ (s * u * e) * ‖N‖ + s * (4 * (s * u) * (s * u * e)) * ‖G‖ := by
          gcongr
          exact hδ'.trans (by gcongr)
      _ = (u * ‖N‖) * s * e + (4 * u ^ 2 * ‖G‖) * s ^ 3 * e := by ring
      _ ≤ (u * ‖N‖) * s ^ 3 * e + (4 * u ^ 2 * ‖G‖) * s ^ 3 * e := by gcongr
      _ = (u * ‖N‖ + 4 * u ^ 2 * ‖G‖) * s ^ 3 * e := by ring
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ₀)]
  calc _ ≤ (6 * Real.exp (u₀ ^ 2 / 2 * s ^ 2))
        * ((u * ‖N‖ + 4 * u ^ 2 * ‖G‖) * s ^ 3 * Real.exp (-(u ^ 2 / 2 * s ^ 2))) :=
        mul_le_mul hinv hterm (norm_nonneg _) (by positivity)
    _ = 6 * (u * ‖N‖ + 4 * u ^ 2 * ‖G‖) * s ^ 3
        * (Real.exp (u₀ ^ 2 / 2 * s ^ 2) * Real.exp (-(u ^ 2 / 2 * s ^ 2))) := by ring
    _ = _ := by rw [hexp]

/-- Helper: the remainder, divided by `δ(s u₀)`, tends to `0` faster than every power when
`u₀² < 2 κ`. -/
private theorem rem_ftp_sn {u₀ κ B : ℝ} (hu₀ : 0 < u₀) (hκ : u₀ ^ 2 < 2 * κ) {E : ℝ → F}
    (hE : ∀ᶠ s in atTop, ‖E s‖ ≤ B * s * Real.exp (-(κ * s ^ 2))) :
    FasterThanPowers fun s : ℝ => (s * u₀ - gelu (s * u₀))⁻¹ • E s := by
  have hk : 0 < κ - u₀ ^ 2 / 2 := by linarith
  refine fasterThanPowers_of_le_pow_mul_exp (A := 6 * B) (N := 1) (p := 2) hk (by norm_num) ?_
  filter_upwards [hE, eventually_ge_atTop (2 / u₀)] with s hEs hs2
  have h2₀ : 2 ≤ s * u₀ := by rwa [div_le_iff₀ hu₀] at hs2
  have hinv := inv_gap_le_sn h2₀
  obtain ⟨hδ₀, -, -, -⟩ := gap_sn h2₀
  have hexp : Real.exp (u₀ ^ 2 / 2 * s ^ 2) * Real.exp (-(κ * s ^ 2))
      = Real.exp (-((κ - u₀ ^ 2 / 2) * s ^ 2)) := by
    rw [← Real.exp_add]; ring_nf
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ₀)]
  calc _ ≤ (6 * Real.exp (u₀ ^ 2 / 2 * s ^ 2)) * (B * s * Real.exp (-(κ * s ^ 2))) :=
        mul_le_mul hinv hEs (norm_nonneg _) (by positivity)
    _ = 6 * B * s ^ 1 * (Real.exp (u₀ ^ 2 / 2 * s ^ 2) * Real.exp (-(κ * s ^ 2))) := by ring
    _ = _ := by rw [hexp]

/-- **The levels, removed in increasing order** (proof of Lemma 2.2 of the note, "Level `0`" and
"Level `r_j`"). Let `u_i > 0` be distinct, `u_i² < 2 κ`, and let
`s P₀ − ∑_i (δ(s u_i) N_i + s δ'(s u_i) G_i)` be at most `B s e^{-κ s²}` for large `s`. Then
`P₀ = 0` and all `N_i`, `G_i` vanish. -/
private theorem levels_sn {ι : Type*} [Fintype ι] (u : ι → ℝ) (hu : ∀ i, 0 < u i)
    (hinj : Function.Injective u) {κ : ℝ} (hκ0 : 0 < κ) (hκ : ∀ i, u i ^ 2 < 2 * κ)
    (P₀ : F) (N G : ι → F) (B : ℝ)
    (h : ∀ᶠ s in atTop, ‖s • P₀ - ∑ i, ((s * u i - gelu (s * u i)) • N i
      + (s * (1 - geluDeriv (s * u i))) • G i)‖ ≤ B * s * Real.exp (-(κ * s ^ 2))) :
    P₀ = 0 ∧ ∀ i, N i = 0 ∧ G i = 0 := by
  classical
  -- the terms of the levels `u_i²`
  set Tm : ι → ℝ → F := fun i s =>
    (s * u i - gelu (s * u i)) • N i + (s * (1 - geluDeriv (s * u i))) • G i with hTm
  -- level `0`: `s P₀` is the remainder plus the other terms, all faster than every power
  have hR : FasterThanPowers fun s : ℝ => s • P₀ - ∑ i, Tm i s :=
    fasterThanPowers_of_le_pow_mul_exp (A := B) (N := 1) (p := 2) hκ0 (by norm_num)
      (h.mono fun s hs => by rw [pow_one]; exact hs)
  have hT : FasterThanPowers fun s : ℝ => ∑ i, Tm i s :=
    ftp_sum_sn _ _ fun i _ => term_ftp0_sn (hu i) (N i) (G i)
  have hsP : FasterThanPowers fun s : ℝ => s • P₀ :=
    (hR.add hT).congr (Eventually.of_forall fun s => sub_add_cancel _ _)
  have hP₀ : P₀ = 0 := by
    have h1 : FasterThanPowers fun s : ℝ => s⁻¹ • (s • P₀) :=
      hsP.smul_of_le_pow (A := 1) (N := 0) (by
        filter_upwards [eventually_ge_atTop 1] with s hs
        rw [pow_zero, mul_one, abs_inv, abs_of_pos (by linarith)]
        exact inv_le_one_of_one_le₀ hs)
    refine eq_zero_of_ftp_const_sn (h1.congr ?_)
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  refine ⟨hP₀, ?_⟩
  have hE : ∀ᶠ s in atTop, ‖∑ i, Tm i s‖ ≤ B * s * Real.exp (-(κ * s ^ 2)) :=
    h.mono fun s hs => by rwa [hP₀, smul_zero, zero_sub, norm_neg] at hs
  -- the levels `u_i²`: the smallest one with a nonzero coefficient gives a contradiction
  by_contra hne
  push Not at hne
  obtain ⟨i₁, hi₁⟩ := hne
  set S := Finset.univ.filter fun i => ¬ (N i = 0 ∧ G i = 0) with hS
  have hSne : S.Nonempty := by
    refine ⟨i₁, ?_⟩
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h => hi₁ h.1 h.2
  obtain ⟨i₀, hi₀S, hmin⟩ := S.exists_min_image u hSne
  set u₀ := u i₀ with hu₀def
  have hu₀ : 0 < u₀ := hu i₀
  -- every other term is of a larger level, or vanishes
  have hother : ∀ i ∈ Finset.univ.erase i₀,
      FasterThanPowers fun s : ℝ => (s * u₀ - gelu (s * u₀))⁻¹ • Tm i s := by
    intro i hi
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    by_cases hiS : i ∈ S
    · have hle := hmin i hiS
      have hlt : u₀ < u i := lt_of_le_of_ne hle fun e => hne (hinj e.symm)
      exact term_ftp_sn hu₀ hlt (N i) (G i)
    · simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hiS
      simp only [hTm, hiS.1, hiS.2, smul_zero, add_zero]
      exact (fasterThanPowers_iff _).2 fun m => by
        simp only [norm_zero, mul_zero]
        exact tendsto_const_nhds
  -- so `N_{i₀} + ν(s) G_{i₀}` tends to `0` faster than every power
  have hkey : FasterThanPowers fun s : ℝ =>
      N i₀ + (s * (1 - geluDeriv (s * u₀)) / (s * u₀ - gelu (s * u₀))) • G i₀ := by
    have h1 := (rem_ftp_sn hu₀ (hκ i₀) hE).add (ftp_neg_sn (ftp_sum_sn _ _ hother))
    refine h1.congr ?_
    filter_upwards [eventually_ge_atTop (2 / u₀)] with s hs2
    have h2₀ : 2 ≤ s * u₀ := by rwa [div_le_iff₀ hu₀] at hs2
    obtain ⟨hδ₀, -, -, -⟩ := gap_sn h2₀
    rw [Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), add_neg_cancel_right]
    simp only [hTm, smul_add, smul_smul]
    congr 2
    · rw [← hu₀def, inv_mul_cancel₀ hδ₀.ne', one_smul]
    · rw [← hu₀def]; ring
  -- Lemma D.9 ("one small factor"): `G_{i₀} = 0`, and then `N_{i₀} = 0`
  have hG : G i₀ = 0 := (one_small_factor_gelu hu₀ (a := fun _ => N i₀) (b := fun _ => G i₀)
    analyticAt_const analyticAt_const hkey).self_of_nhds
  have hN : N i₀ = 0 := eq_zero_of_ftp_const_sn (hkey.congr (Eventually.of_forall fun s => by
    rw [hG, smul_zero, add_zero]))
  simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hi₀S
  exact hi₀S ⟨hN, hG⟩

end Levels

/-! ### The expansion of the frozen identity on a ray -/

/-- Helper: a linear map of matrices is the sum of its values at the matrix units, weighted by
the entries. -/
private theorem lin_sum_sn [DecidableEq T] {q F : Type*} [Fintype q] [DecidableEq q]
    [AddCommGroup F] [Module ℝ F] (Ψ : Matrix T q ℝ →ₗ[ℝ] F) (X : Matrix T q ℝ) :
    Ψ X = ∑ p : T × q, X p.1 p.2 • Ψ (Matrix.single p.1 p.2 (1 : ℝ)) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  rw [Fintype.sum_prod_type, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- **The expansion (equation (2) of Lemma 2.2 of the note)**, for linear maps `Lh` (the
derivative of the frozen network in the hidden state) and `Lθ` (its derivative in the weights):
with `w̃ = gelu(s P)`, `w̃' = gelu'(s P)` and `ż = s Q`, where the entries of `P` are positive at
the active units `A` and negative at the others, the frozen left side is a level-`0` term plus one
term `δ(s u_p) N_p + s δ'(s u_p) G_p` per entry `p`, with `u = |P|`. -/
private theorem expand_sn [DecidableEq T] {q F : Type*} [Fintype q] [DecidableEq q] [AddCommGroup F]
    [Module ℝ F] {d : Type*} [Fintype d] (Lh Lθ : Matrix T d ℝ →ₗ[ℝ] F) (V ηV : Matrix q d ℝ)
    (P Q : Matrix T q ℝ) (A : Finset q) (hpos : ∀ t, ∀ j ∈ A, 0 < P t j)
    (hneg : ∀ t, ∀ j ∉ A, P t j < 0) (s : ℝ) :
    Lh ((Matrix.of fun t j => ((s • P).map geluDeriv) t j * (s • Q) t j) * V
        + (s • P).map gelu * ηV) + Lθ ((s • P).map gelu * V)
      = s • (Lh ((Matrix.of fun t j => if j ∈ A then Q t j else 0) * V
            + (Matrix.of fun t j => if j ∈ A then P t j else 0) * ηV)
          + Lθ ((Matrix.of fun t j => if j ∈ A then P t j else 0) * V))
        - ∑ p : T × q, ((s * |P p.1 p.2| - gelu (s * |P p.1 p.2|))
            • (Lh (Matrix.single p.1 p.2 (1 : ℝ) * ηV) + Lθ (Matrix.single p.1 p.2 (1 : ℝ) * V))
          + (s * (1 - geluDeriv (s * |P p.1 p.2|)))
            • (((if p.2 ∈ A then (1 : ℝ) else -1) * Q p.1 p.2)
              • Lh (Matrix.single p.1 p.2 (1 : ℝ) * V))) := by
  -- the small terms `δ(s u)` and `δ'(s u)`, and the signs
  set Δ : Matrix T q ℝ := Matrix.of fun t j => s * |P t j| - gelu (s * |P t j|) with hΔ
  set Δ' : Matrix T q ℝ := Matrix.of fun t j => 1 - geluDeriv (s * |P t j|) with hΔ'
  set PA : Matrix T q ℝ := Matrix.of fun t j => if j ∈ A then P t j else 0 with hPA
  set QA : Matrix T q ℝ := Matrix.of fun t j => if j ∈ A then Q t j else 0 with hQA
  set Y : Matrix T q ℝ := Matrix.of fun t j => Δ' t j * ((if j ∈ A then (1 : ℝ) else -1) * Q t j)
    with hY
  -- (24): `gelu(s P) = s P 1_A − δ` and `gelu'(s P) ⊙ s Q = s Q 1_A − s s_j δ' Q`
  have hw : (s • P).map gelu = s • PA - Δ := by
    ext t j
    simp only [hPA, hΔ, Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
      smul_eq_mul]
    by_cases hj : j ∈ A
    · rw [ite_eq_left hj, abs_of_pos (hpos t j hj)]
      ring
    · rw [ite_eq_right hj, abs_of_neg (hneg t j hj)]
      have e := (gateFar_gelu.neg (s * -P t j)).1
      rw [show -(s * -P t j) = s * P t j by ring] at e
      rw [e]
      ring
  have hw' : (Matrix.of fun t j => ((s • P).map geluDeriv) t j * (s • Q) t j) = s • QA - s • Y := by
    ext t j
    simp only [hQA, hY, hΔ', Matrix.map_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.of_apply, smul_eq_mul]
    by_cases hj : j ∈ A
    · rw [ite_eq_left hj, ite_eq_left hj, abs_of_pos (hpos t j hj)]
      ring
    · rw [ite_eq_right hj, ite_eq_right hj, abs_of_neg (hneg t j hj)]
      have e := (gateFar_gelu.neg (s * -P t j)).2
      rw [show -(s * -P t j) = s * P t j by ring] at e
      rw [e]
      ring
  -- the two linear maps of the outputs of the hidden units
  let Nm : Matrix T q ℝ →ₗ[ℝ] F :=
    { toFun := fun w => Lh (w * ηV) + Lθ (w * V)
      map_add' := fun a b => by simp only [Matrix.add_mul, map_add]; abel
      map_smul' := fun c a => by simp only [Matrix.smul_mul, map_smul, RingHom.id_apply, smul_add] }
  let Gm : Matrix T q ℝ →ₗ[ℝ] F :=
    { toFun := fun w => Lh (w * V)
      map_add' := fun a b => by simp only [Matrix.add_mul, map_add]
      map_smul' := fun c a => by simp only [Matrix.smul_mul, map_smul, RingHom.id_apply] }
  have hN := lin_sum_sn Nm Δ
  have hG := lin_sum_sn Gm Y
  change Lh (Δ * ηV) + Lθ (Δ * V) = _ at hN
  change Lh (Y * V) = _ at hG
  rw [hw', hw]
  -- collect the level `0` and the small terms
  have e1 : Lh ((s • QA - s • Y) * V + (s • PA - Δ) * ηV) + Lθ ((s • PA - Δ) * V)
      = s • (Lh (QA * V + PA * ηV) + Lθ (PA * V)) - s • Lh (Y * V)
        - (Lh (Δ * ηV) + Lθ (Δ * V)) := by
    simp only [Matrix.sub_mul, Matrix.smul_mul, map_sub, map_add, map_smul,
      smul_add]
    abel
  rw [e1, hN, hG, Finset.smul_sum, sub_sub, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [hY, hΔ, hΔ', Matrix.of_apply, smul_smul, Nm, Gm, LinearMap.coe_mk, AddHom.coe_mk]
  rw [add_comm]
  congr 2
  ring

/-! ### The frozen network after the block is linear -/

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the fixed map of a frozen block (keep the active pre-activations, drop the others) is
linear. -/
private noncomputable def frozenFLin_sn (A : ∀ ℓ, Finset (hid ℓ)) (ℓ : Fin L) :
    Matrix T (hid ℓ) ℝ →ₗ[ℝ] Matrix T (hid ℓ) ℝ where
  toFun := (Arch.frozenMlp (T := T) (d := d) A).f ℓ
  map_add' a b := by
    ext t i
    change Set.indicator (↑(A ℓ) : Set (hid ℓ)) (fun i => (a + b) t i) i
      = Set.indicator (↑(A ℓ) : Set (hid ℓ)) (fun i => a t i) i
        + Set.indicator (↑(A ℓ) : Set (hid ℓ)) (fun i => b t i) i
    by_cases hi : i ∈ A ℓ
    · simp only [Set.indicator_of_mem (Finset.mem_coe.2 hi), Matrix.add_apply]
    · simp only [Set.indicator_of_notMem (Finset.mem_coe.not.2 hi), add_zero]
  map_smul' c a := by
    ext t i
    change Set.indicator (↑(A ℓ) : Set (hid ℓ)) (fun i => (c • a) t i) i
      = c * Set.indicator (↑(A ℓ) : Set (hid ℓ)) (fun i => a t i) i
    by_cases hi : i ∈ A ℓ
    · simp only [Set.indicator_of_mem (Finset.mem_coe.2 hi), Matrix.smul_apply, smul_eq_mul]
    · simp only [Set.indicator_of_notMem (Finset.mem_coe.not.2 hi), mul_zero]

/-- Helper: the frozen network after `h_m` is linear in the hidden state, for all weights. -/
private theorem suffix_frozen_lin_sn (A : ∀ ℓ, Finset (hid ℓ))
    (θ' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut) (m : Fin (L + 1)) :
    (∀ a b : Matrix T d ℝ, suffix (Arch.frozenMlp A) 0 θ' m (a + b)
        = suffix (Arch.frozenMlp A) 0 θ' m a + suffix (Arch.frozenMlp A) 0 θ' m b) ∧
      ∀ (c : ℝ) (a : Matrix T d ℝ),
        suffix (Arch.frozenMlp A) 0 θ' m (c • a) = c • suffix (Arch.frozenMlp A) 0 θ' m a := by
  induction m using Fin.reverseInduction with
  | last =>
    -- `h ↦ h D`
    refine ⟨fun a b => ?_, fun c a => ?_⟩
    · simp only [suffix_last, id_eq, Matrix.add_mul]
    · simp only [suffix_last, id_eq, Matrix.smul_mul]
  | cast ℓ ih =>
    -- `h ↦ 𝓑°_{>ℓ}(f°(h W) V)`, a composition of linear maps
    have hc : ∀ h : Matrix T d ℝ, suffix (Arch.frozenMlp A) 0 θ' ℓ.castSucc h
        = suffix (Arch.frozenMlp A) 0 θ' ℓ.succ
          (frozenFLin_sn (T := T) (d := d) A ℓ (h * θ'.read ℓ) * θ'.write ℓ) := fun h => by
      rw [suffix_castSucc]
      simp only [Pi.zero_apply, Matrix.mul_zero, zero_add]
      rfl
    refine ⟨fun a b => ?_, fun c a => ?_⟩
    · rw [hc, hc, hc, Matrix.add_mul, map_add, Matrix.add_mul, ih.1]
    · rw [hc, hc, Matrix.smul_mul, map_smul, Matrix.smul_mul, ih.2]

omit [Fintype d] [DecidableEq d] [Fintype dIn] in
/-- Helper: the frozen blocks are differentiable (they are linear). -/
private theorem differentiable_frozen_f_sn (A : ∀ ℓ, Finset (hid ℓ)) (ℓ : Fin L) :
    Differentiable ℝ ((Arch.frozenMlp (T := T) (d := d) A).f ℓ) :=
  (LinearMap.toContinuousLinearMap (frozenFLin_sn (T := T) (d := d) A ℓ)).differentiable

/-- Helper: the frozen network after `h_m`, as a continuous linear map of the hidden state. -/
private noncomputable def suffixCLM_sn (A : ∀ ℓ, Finset (hid ℓ))
    (θ' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut) (m : Fin (L + 1)) :
    Matrix T d ℝ →L[ℝ] Matrix T dOut ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := suffix (Arch.frozenMlp A) 0 θ' m
      map_add' := (suffix_frozen_lin_sn A θ' m).1
      map_smul' := (suffix_frozen_lin_sn A θ' m).2 }

private theorem suffixCLM_sn_apply (A : ∀ ℓ, Finset (hid ℓ))
    (θ' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut) (m : Fin (L + 1))
    (h : Matrix T d ℝ) : suffixCLM_sn A θ' m h = suffix (Arch.frozenMlp A) 0 θ' m h := rfl

/-- Helper: the derivative of the frozen network in the hidden state is the network itself. -/
private theorem fderiv_suffix_frozen_sn (A : ∀ ℓ, Finset (hid ℓ))
    (θ' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut) (m : Fin (L + 1))
    (x v : Matrix T d ℝ) :
    fderiv ℝ (fun h' : Matrix T d ℝ => suffix (Arch.frozenMlp A) 0 θ' m h') x v
      = suffix (Arch.frozenMlp A) 0 θ' m v := by
  have h := (suffixCLM_sn A θ' m).fderiv (x := x)
  have e : fderiv ℝ (fun h' : Matrix T d ℝ => suffix (Arch.frozenMlp A) 0 θ' m h') x
      = suffixCLM_sn A θ' m := h
  rw [e]
  rfl

/-- Helper: the derivative of the frozen network in the weights is linear in the hidden state. -/
private theorem fderiv_params_frozen_lin_sn (A : ∀ ℓ, Finset (hid ℓ))
    (θ' η' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut) (m : Fin (L + 1)) :
    (∀ a b : Matrix T d ℝ,
      fderiv ℝ (fun θ'' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
          suffix (Arch.frozenMlp A) 0 θ'' m (a + b)) θ' η'
        = fderiv ℝ (fun θ'' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
            suffix (Arch.frozenMlp A) 0 θ'' m a) θ' η'
          + fderiv ℝ (fun θ'' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
            suffix (Arch.frozenMlp A) 0 θ'' m b) θ' η') ∧
      ∀ (c : ℝ) (a : Matrix T d ℝ),
        fderiv ℝ (fun θ'' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
            suffix (Arch.frozenMlp A) 0 θ'' m (c • a)) θ' η'
          = c • fderiv ℝ (fun θ'' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
            suffix (Arch.frozenMlp A) 0 θ'' m a) θ' η' := by
  have hd : ∀ a : Matrix T d ℝ, DifferentiableAt ℝ
      (fun θ'' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
        suffix (Arch.frozenMlp A) 0 θ'' m a) θ' := fun a =>
    (differentiable_params_suffix (Arch.frozenMlp (T := T) (d := d) A) (dIn := dIn)
      (dOut := dOut) rfl (differentiable_frozen_f_sn A) m a) θ'
  refine ⟨fun a b => ?_, fun c a => ?_⟩
  · have e : (fun θ'' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
        suffix (Arch.frozenMlp A) 0 θ'' m (a + b))
        = fun θ'' => suffix (Arch.frozenMlp A) 0 θ'' m a + suffix (Arch.frozenMlp A) 0 θ'' m b :=
      funext fun θ'' => (suffix_frozen_lin_sn A θ'' m).1 a b
    rw [e]
    exact DFunLike.congr_fun (fderiv_fun_add (hd a) (hd b)) η'
  · have e : (fun θ'' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
        suffix (Arch.frozenMlp A) 0 θ'' m (c • a))
        = fun θ'' => c • suffix (Arch.frozenMlp A) 0 θ'' m a :=
      funext fun θ'' => (suffix_frozen_lin_sn A θ'' m).2 c a
    rw [e]
    exact DFunLike.congr_fun (fderiv_fun_const_smul (hd a) c) η'

/-- Helper: at a parameter that is good for the cones, the frozen network after `h_m` is
injective: every frozen block is an injective linear map (K2), and `D` has rank `d` (R1). -/
private theorem injective_suffix_frozen_sn {C : Fin (L + 1) → Set (d → ℝ)}
    {A : ∀ ℓ, Finset (hid ℓ)} {θ : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut}
    (hθ : GoodForConesMlp C A θ) (m : Fin (L + 1)) :
    Function.Injective (suffix (Arch.frozenMlp A) 0 (θ.toFrozenMlp A) m) := by
  classical
  induction m using Fin.reverseInduction with
  | last =>
    -- `D` has rank `d`, so `D R = 1` for some `R`
    obtain ⟨R, hR⟩ : ∃ R : Matrix dOut d ℝ, θ.D * R = 1 :=
      Matrix.mulVec_surjective_iff_exists_right_inverse.1
        (Matrix.mulVec_surjective_iff_rank_eq_card.2 hθ.rank_D)
    intro a b hab
    simp only [suffix_last, id_eq] at hab
    have e : a * θ.D * R = b * θ.D * R := by
      rw [show a * θ.D = b * θ.D from hab]
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, hR, Matrix.mul_one, Matrix.mul_one] at e
  | cast ℓ ih =>
    -- the frozen block `ℓ` is `g°_ℓ` on every row, an injective linear map (K2)
    let gl : (d → ℝ) →ₗ[ℝ] (d → ℝ) :=
      { toFun := frozenMlp θ ℓ (A ℓ)
        map_add' := fun x y => by
          simp only [frozenMlp, add_dotProduct, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          simp only [frozenMlp, smul_dotProduct, smul_eq_mul, mul_smul, Finset.smul_sum,
            RingHom.id_apply] }
    have hgl : Function.Injective (frozenMlp θ ℓ (A ℓ)) := by
      obtain ⟨n, hn⟩ := hθ.frozen_deriv ℓ
      have h := (LinearMap.toContinuousLinearMap gl).fderiv (x := n)
      have e : fderiv ℝ (frozenMlp θ ℓ (A ℓ)) n = LinearMap.toContinuousLinearMap gl := h
      rw [e] at hn
      exact hn
    have hc : ∀ h : Matrix T d ℝ, suffix (Arch.frozenMlp A) 0 (θ.toFrozenMlp A) ℓ.castSucc h
        = suffix (Arch.frozenMlp A) 0 (θ.toFrozenMlp A) ℓ.succ
          ((Arch.frozenMlp (T := T) (d := d) A).f ℓ (h * θ.read ℓ) * θ.write ℓ) := fun h => by
      rw [suffix_castSucc]
      simp only [Pi.zero_apply, Matrix.mul_zero, zero_add]
      rfl
    intro a b hab
    rw [hc, hc] at hab
    have h1 := ih hab
    funext t
    apply hgl
    have e1 := congrFun h1 t
    rw [frozenMlp_block_apply, frozenMlp_block_apply] at e1
    exact e1

/-! ### The identity for one block on one ray -/

section Core

open Filter

/-- Helper: a map that tends to `0` faster than every power tends to `0`. -/
private theorem tendsto_of_ftp_sn {f : ℝ → ℝ} (h : FasterThanPowers f) :
    Tendsto f atTop (𝓝 0) := by
  have h0 := (fasterThanPowers_iff _).1 h 0
  simp only [pow_zero, one_mul] at h0
  exact tendsto_zero_iff_norm_tendsto_zero.2 h0

/-- Helper: `δ(s u) → 0` and `δ'(s u) → 0` as `s → ∞`, for `u > 0`. -/
private theorem tendsto_gap_sn {u : ℝ} (hu : 0 < u) :
    Tendsto (fun s : ℝ => s * u - gelu (s * u)) atTop (𝓝 0) ∧
      Tendsto (fun s : ℝ => 1 - geluDeriv (s * u)) atTop (𝓝 0) := by
  constructor
  · refine tendsto_of_ftp_sn ((term_ftp0_sn hu (1 : ℝ) 0).congr (Eventually.of_forall fun s => ?_))
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero]
  · have h1 := (term_ftp0_sn hu (0 : ℝ) 1).smul_of_le_pow (c := fun s : ℝ => s⁻¹) (A := 1)
      (N := 0) (by
        filter_upwards [eventually_ge_atTop 1] with s hs
        rw [pow_zero, mul_one, abs_inv, abs_of_pos (by linarith)]
        exact inv_le_one_of_one_le₀ hs)
    refine tendsto_of_ftp_sn (h1.congr ?_)
    filter_upwards [eventually_gt_atTop 0] with s hs
    simp only [smul_eq_mul, mul_one, mul_zero, zero_add]
    field_simp

/-- Helper: `‖b + e‖ ≤ ‖a − b‖ + ‖c − e‖` when `a + c = 0`. -/
private theorem norm_add_le_of_add_eq_zero_sn {G : Type*} [NormedAddCommGroup G] {a b c e : G}
    (h : a + c = 0) : ‖b + e‖ ≤ ‖a - b‖ + ‖c - e‖ := by
  have : b + e = (a + c) - ((a - b) + (c - e)) := by abel
  rw [this, h, zero_sub, norm_neg]
  exact norm_add_le _ _

/-- Helper: finitely many numbers below finitely many others leave room for a number between. -/
private theorem exists_between_sn {I J : Type*} [Finite I] [Nonempty I] [Finite J] (a : I → ℝ)
    (b : J → ℝ) (p : J → Prop) (h : ∀ i j, p j → a i < b j) :
    ∃ x, (∀ i, a i < x) ∧ ∀ j, p j → x < b j := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max a
  by_cases hJ : ∃ j, p j
  · obtain ⟨j₀, hj₀, hmin⟩ := Set.exists_min_image {j | p j} b (Set.toFinite _) hJ
    have h0 := h i₀ j₀ hj₀
    refine ⟨(a i₀ + b j₀) / 2, fun i => ?_, fun j hj => ?_⟩
    · have := hi₀ i
      linarith
    · have := hmin j hj
      linarith
  · push Not at hJ
    exact ⟨a i₀ + 1, fun i => by have := hi₀ i; linarith, fun j hj => absurd hj (hJ j)⟩

/-- Helper: entrywise limits of the outputs and the derivatives of the hidden units on the ray
`s P`, where `P` is positive at the active units and negative at the others: `gelu(s P)/s → P 1_A`
and `gelu'(s P) → 1_A`. -/
private theorem tendsto_units_sn {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun s : ℝ => s⁻¹ * gelu (s * x)) atTop (𝓝 (if 0 < x then x else 0)) ∧
      Tendsto (fun s : ℝ => geluDeriv (s * x)) atTop (𝓝 (if 0 < x then 1 else 0)) := by
  have hu : 0 < |x| := abs_pos.2 hx
  obtain ⟨hδ, hδ'⟩ := tendsto_gap_sn hu
  have hinv : Tendsto (fun s : ℝ => s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · -- an inactive unit: `gelu(s x) = −δ(s |x|)`, `gelu'(s x) = δ'(s |x|)`
    rw [ite_eq_right (not_lt.2 hneg.le), ite_eq_right (not_lt.2 hneg.le)]
    have e : ∀ s : ℝ, s * x = -(s * |x|) := fun s => by rw [abs_of_neg hneg]; ring
    constructor
    · have h := (hinv.mul hδ).neg
      rw [mul_zero, neg_zero] at h
      refine h.congr fun s => ?_
      rw [e s, (gateFar_gelu.neg (s * |x|)).1]
      ring
    · refine hδ'.congr fun s => ?_
      rw [e s, (gateFar_gelu.neg (s * |x|)).2]
  · -- an active unit: `gelu(s x) = s x − δ(s x)`, `gelu'(s x) = 1 − δ'(s x)`
    rw [ite_eq_left hpos, ite_eq_left hpos]
    rw [abs_of_pos hpos] at hδ hδ'
    constructor
    · have h := tendsto_const_nhds (x := x) |>.sub (hinv.mul hδ)
      rw [mul_zero, sub_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with s hs
      field_simp
      ring
    · have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hδ'
      rw [sub_zero] at h
      exact h.congr fun s => by ring

/-- Helper, **the core of Lemma 2.2: one ray.** Let the identity for one block (22) hold for `Z`
and `η`, and let `Ξ` have its rows in `C_k`, distinct squared slopes (a) and the rates (b). Then
`ż(Ξ) = Ξ (Z W + η_W) = 0`, and the frozen network after the block satisfies
`𝐃𝓑°(w̃ η_V) + 𝐃_θ 𝓑°(w̃ V) η = 0` for every row `w̃` (that is, `b_j = 0` for every `j`). -/
private theorem core_sn [Nonempty T] {C : Fin (L + 1) → Set (d → ℝ)}
    {A : ∀ ℓ, Finset (hid ℓ)} {θ : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut}
    (hθ : GoodForConesMlp C A θ) (k : Fin L) (Z : Matrix d d ℝ)
    (η : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut)
    (h22 : ∀ n : Matrix T d ℝ, blockLHS θ k η ((n * θ.read k).map gelu)
      ((n * θ.read k).map geluDeriv) (n * (Z * θ.read k + η.read k)) = 0)
    (Ξ : Matrix T d ℝ) (hΞ : ∀ t, Ξ t ∈ C k.castSucc)
    (hinj : Function.Injective (fun i : T × hid k => (Ξ i.1 ⬝ᵥ (θ.read k)ᵀ i.2) ^ 2))
    (hrate : ∀ (t t' : T) (j : hid k) (ℓ : Fin L), k.succ ≤ ℓ.castSucc → ∀ j' : hid ℓ,
      (Ξ t ⬝ᵥ (θ.read k)ᵀ j) ^ 2
        < (frozenFrom θ A k.succ (frozenMlp θ k (A k) (Ξ t')) ℓ.castSucc
            ⬝ᵥ (θ.read ℓ)ᵀ j') ^ 2) :
    Ξ * (Z * θ.read k + η.read k) = 0 ∧ ∀ w : Matrix T (hid k) ℝ,
      suffix (Arch.frozenMlp A) 0 (θ.toFrozenMlp A) k.succ (w * η.write k)
        + fderiv ℝ (fun θ' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
            suffix (Arch.frozenMlp A) 0 θ' k.succ (w * θ.write k)) (θ.toFrozenMlp A)
            (η.toFrozenMlp A) = 0 := by
  classical
  -- the pre-activations `P = Ξ W` and the derivatives `Q = Ξ (Z W + η_W)` of what the units read
  obtain ⟨P, hP⟩ : ∃ P : Matrix T (hid k) ℝ, P = Ξ * θ.read k := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix T (hid k) ℝ, Q = Ξ * (Z * θ.read k + η.read k) := ⟨_, rfl⟩
  have hPe : ∀ t j, P t j = Ξ t ⬝ᵥ (θ.read k)ᵀ j := fun t j => by rw [hP]; rfl
  -- (K1): the active units have positive pre-activations, the others negative ones
  have hpos : ∀ t, ∀ j ∈ A k, 0 < P t j := fun t j hj => by
    rw [hPe]; exact hθ.gate_pos k (Ξ t) (hΞ t) j hj
  have hneg : ∀ t, ∀ j ∉ A k, P t j < 0 := fun t j hj => by
    rw [hPe]; exact hθ.gate_neg k (Ξ t) (hΞ t) j hj
  have hP0 : ∀ t j, P t j ≠ 0 := fun t j => by
    by_cases hj : j ∈ A k
    · exact (hpos t j hj).ne'
    · exact (hneg t j hj).ne
  -- the frozen network after the block: `Lh` in the hidden state, `Lθ` in the weights
  set θf := θ.toFrozenMlp A with hθf
  set ηf := η.toFrozenMlp A with hηf
  let Lh : Matrix T d ℝ →ₗ[ℝ] Matrix T dOut ℝ := (suffixCLM_sn A θf k.succ).toLinearMap
  have hLh : ∀ x, Lh x = suffix (Arch.frozenMlp A) 0 θf k.succ x := fun x => rfl
  let Lθ : Matrix T d ℝ →ₗ[ℝ] Matrix T dOut ℝ :=
    { toFun := fun x => fderiv ℝ (fun θ' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
        suffix (Arch.frozenMlp A) 0 θ' k.succ x) θf ηf
      map_add' := (fderiv_params_frozen_lin_sn A θf ηf k.succ).1
      map_smul' := (fderiv_params_frozen_lin_sn A θf ηf k.succ).2 }
  have hLθ : ∀ x, Lθ x = fderiv ℝ (fun θ' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
      suffix (Arch.frozenMlp A) 0 θ' k.succ x) θf ηf := fun x => rfl
  have hLinj : Function.Injective Lh := injective_suffix_frozen_sn hθ k.succ
  -- the case without hidden units is trivial
  by_cases hq : IsEmpty (hid k)
  · refine ⟨Matrix.ext fun i j => isEmptyElim j, fun w => ?_⟩
    have hw0 : ∀ M : Matrix (hid k) d ℝ, w * M = 0 := fun M => by
      ext t c
      simp only [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply]
    rw [hw0, hw0, ← hLh, ← hLθ, map_zero, map_zero, add_zero]
  rw [not_isEmpty_iff] at hq
  obtain ⟨t₀⟩ := ‹Nonempty T›
  obtain ⟨j₀⟩ := id hq
  have := hq
  -- a rate `κ`: `max (Ξ_t c_j)² < 2κ < ` the squared slopes of all later units
  obtain ⟨x, hxa, hxb⟩ := exists_between_sn (I := T × hid k) (J := Σ ℓ : Fin L, T × hid ℓ)
    (fun i => (Ξ i.1 ⬝ᵥ (θ.read k)ᵀ i.2) ^ 2)
    (fun q => (frozenFrom θ A k.succ (frozenMlp θ k (A k) (Ξ q.2.1)) q.1.castSucc
      ⬝ᵥ (θ.read q.1)ᵀ q.2.2) ^ 2)
    (fun q => k.succ ≤ q.1.castSucc) (fun i q hq => hrate i.1 q.2.1 i.2 q.1 hq q.2.2)
  set κ := x / 2 with hκdef
  have hκ0 : 0 < κ := by
    have h1 := hxa (t₀, j₀)
    have h2 : 0 < (Ξ t₀ ⬝ᵥ (θ.read k)ᵀ j₀) ^ 2 := by
      rw [← hPe]; exact pow_pos (abs_pos.2 (hP0 t₀ j₀)) 2 |>.trans_eq (sq_abs _)
    simp only at h1
    linarith
  -- the row `H = g°_k(Ξ)` after the block, in `C_{k+1}` (K2), and Lemma 2.1 there
  set H : Matrix T d ℝ := Matrix.of fun t => frozenMlp θ k (A k) (Ξ t) with hH
  have hHC : ∀ t, H t ∈ C k.succ := fun t => hθ.frozen_mem k (Ξ t) (hΞ t)
  obtain ⟨ϱ, hϱ, s₀, hb⟩ := exists_far_frozenMlp_gelu_rate hθ k.succ H hHC η κ
    (fun ℓ hℓ t j => by
      have h := hxb ⟨ℓ, t, j⟩ hℓ
      rw [show 2 * κ = x by rw [hκdef]; ring]
      exact h)
  -- the active part `P 1_A` of the pre-activations, and `H = (P 1_A) V`
  set PA : Matrix T (hid k) ℝ := Matrix.of fun t j => if j ∈ A k then P t j else 0 with hPA
  have hPAV : PA * θ.write k = H := by
    ext t c
    simp only [hPA, hH, Matrix.mul_apply, Matrix.of_apply, frozenMlp, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun j _ => by rw [hPe]
  -- the outputs `w̃(s) = gelu(s P)`, their derivatives `w̃'(s)`, and the direction `dir(s)`
  set w : ℝ → Matrix T (hid k) ℝ := fun s => (s • P).map gelu with hw
  set w' : ℝ → Matrix T (hid k) ℝ := fun s => (s • P).map geluDeriv with hw'
  set dir : ℝ → Matrix T d ℝ := fun s =>
    (Matrix.of fun t j => w' s t j * (s • Q) t j) * θ.write k + w s * η.write k with hdir
  -- `w̃(s)/s → P 1_A` and `w̃'(s) → 1_A`
  have hlim : Tendsto (fun s : ℝ => s⁻¹ • w s) atTop (𝓝 PA) ∧
      Tendsto w' atTop (𝓝 (Matrix.of fun t j => if j ∈ A k then (1 : ℝ) else 0)) := by
    constructor
    · refine tendsto_pi_nhds.2 fun t => tendsto_pi_nhds.2 fun j => ?_
      have h := (tendsto_units_sn (hP0 t j)).1
      have e : (if 0 < P t j then P t j else 0) = PA t j := by
        by_cases hj : j ∈ A k
        · rw [ite_eq_left (hpos t j hj)]; simp only [hPA, Matrix.of_apply, hj, ↓reduceIte]
        · rw [ite_eq_right (not_lt.2 (hneg t j hj).le)]
          simp only [hPA, Matrix.of_apply, hj, ↓reduceIte]
      rw [e] at h
      exact h
    · refine tendsto_pi_nhds.2 fun t => tendsto_pi_nhds.2 fun j => ?_
      have h := (tendsto_units_sn (hP0 t j)).2
      have e : (if 0 < P t j then (1 : ℝ) else 0)
          = (Matrix.of fun t j => if j ∈ A k then (1 : ℝ) else 0) t j := by
        by_cases hj : j ∈ A k
        · rw [ite_eq_left (hpos t j hj)]; simp only [Matrix.of_apply, hj, ↓reduceIte]
        · rw [ite_eq_right (not_lt.2 (hneg t j hj).le)]
          simp only [Matrix.of_apply, hj, ↓reduceIte]
      rw [e] at h
      exact h
  -- so `U(s) = w̃(s) V / s − H → 0` and `dir(s)/s` converges
  have hU : Tendsto (fun s : ℝ => s⁻¹ • w s * θ.write k - H) atTop (𝓝 0) := by
    have hc : Continuous fun M : Matrix T (hid k) ℝ => M * θ.write k - H :=
      (continuous_id.matrix_mul continuous_const).sub continuous_const
    have h := (hc.tendsto PA).comp hlim.1
    rw [hPAV, sub_self] at h
    exact h
  set Dinf : Matrix T d ℝ := (Matrix.of fun t j => (if j ∈ A k then (1 : ℝ) else 0) * Q t j)
    * θ.write k + PA * η.write k with hDinf
  have hD : Tendsto (fun s : ℝ => (Matrix.of fun t j => w' s t j * Q t j) * θ.write k
      + s⁻¹ • w s * η.write k) atTop (𝓝 Dinf) := by
    have h1 : Tendsto (fun s : ℝ => Matrix.of fun t j => w' s t j * Q t j) atTop
        (𝓝 (Matrix.of fun t j => (if j ∈ A k then (1 : ℝ) else 0) * Q t j)) :=
      tendsto_pi_nhds.2 fun t => tendsto_pi_nhds.2 fun j =>
        (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim.2 t) j).mul_const (Q t j)
    exact (((continuous_id.matrix_mul continuous_const).tendsto _).comp h1).add
      (((continuous_id.matrix_mul continuous_const).tendsto _).comp hlim.1)
  -- for large `s`: `‖U(s)‖ ≤ ϱ` and `‖dir(s)/s‖ ≤ ‖D∞‖ + 1`
  have e1 := hU.norm.eventually_lt_const (show ‖(0 : Matrix T d ℝ)‖ < ϱ by rwa [norm_zero])
  have e2 := hD.norm.eventually_lt_const (lt_add_one ‖Dinf‖)
  -- **the remainder**: by Lemma 2.1, the frozen left side is at most `B s e^{-κ s²}`
  have hbound : ∀ᶠ s in atTop, ‖Lh (dir s) + Lθ (w s * θ.write k)‖
      ≤ (‖Dinf‖ + 2) * s * Real.exp (-(κ * s ^ 2)) := by
    filter_upwards [e1, e2, eventually_ge_atTop s₀, eventually_ge_atTop 1] with s hUs hDs hs0 hs1
    have hsne : s ≠ 0 := by positivity
    obtain ⟨-, h2, h3⟩ := hb s hs0 _ hUs.le
    -- the point `s (H + U(s))` is `w̃(s) V`
    have hpt : s • (H + (s⁻¹ • w s * θ.write k - H)) = w s * θ.write k := by
      rw [add_sub_cancel, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hsne, one_smul]
    rw [hpt] at h2 h3
    -- the identity (22) at `n = s Ξ`
    have hz : fderiv ℝ (fun h' : Matrix T d ℝ => suffix (Arch.mlp gelu id hid) 0 θ k.succ h')
          (w s * θ.write k) (dir s)
        + fderiv ℝ (fun θ' : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut =>
          suffix (Arch.mlp gelu id hid) 0 θ' k.succ (w s * θ.write k)) θ η = 0 := by
      have hz := h22 (s • Ξ)
      rw [Matrix.smul_mul, ← hP, Matrix.smul_mul, ← hQ] at hz
      exact hz
    -- the frozen left side, as derivatives of the frozen network
    have hfro : Lh (dir s) + Lθ (w s * θ.write k)
        = fderiv ℝ (fun h' : Matrix T d ℝ =>
            suffix (Arch.frozenMlp A) 0 (θ.toFrozenMlp A) k.succ h') (w s * θ.write k) (dir s)
          + fderiv ℝ (fun θ' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
            suffix (Arch.frozenMlp A) 0 θ' k.succ (w s * θ.write k)) (θ.toFrozenMlp A)
            (η.toFrozenMlp A) := by
      rw [fderiv_suffix_frozen_sn]
      rfl
    -- `‖dir(s)‖ ≤ s (‖D∞‖ + 1)`
    have hdirs : ‖dir s‖ ≤ s * (‖Dinf‖ + 1) := by
      have e : (Matrix.of fun t j => w' s t j * (s • Q) t j)
          = s • Matrix.of fun t j => w' s t j * Q t j := by
        ext t j
        simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have e' : dir s = s • ((Matrix.of fun t j => w' s t j * Q t j) * θ.write k
          + s⁻¹ • w s * η.write k) := by
        simp only [hdir]
        rw [e, smul_add, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
          mul_inv_cancel₀ hsne, one_smul]
      rw [e', norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_left hDs.le (by linarith)
    rw [hfro]
    refine (norm_add_le_of_add_eq_zero_sn hz).trans ?_
    have hex := (Real.exp_pos (-(κ * s ^ 2))).le
    calc _ ≤ Real.exp (-(κ * s ^ 2)) * ‖dir s‖ + Real.exp (-(κ * s ^ 2)) :=
          add_le_add (h2 _) h3
      _ ≤ Real.exp (-(κ * s ^ 2)) * (s * (‖Dinf‖ + 1)) + Real.exp (-(κ * s ^ 2)) := by gcongr
      _ ≤ (‖Dinf‖ + 2) * s * Real.exp (-(κ * s ^ 2)) := by nlinarith
  -- **the expansion** and **the levels**: every coefficient vanishes
  have hexp : ∀ s : ℝ, Lh (dir s) + Lθ (w s * θ.write k) = _ := fun s =>
    expand_sn Lh Lθ (θ.write k) (η.write k) P Q (A k) hpos hneg s
  obtain ⟨-, hres⟩ := levels_sn (ι := T × hid k) (fun p => |P p.1 p.2|)
    (fun p => abs_pos.2 (hP0 p.1 p.2))
    (fun p p' e => hinj (show (Ξ p.1 ⬝ᵥ (θ.read k)ᵀ p.2) ^ 2 = (Ξ p'.1 ⬝ᵥ (θ.read k)ᵀ p'.2) ^ 2 by
      rw [← hPe, ← hPe, ← sq_abs, show |P p.1 p.2| = |P p'.1 p'.2| from e, sq_abs]))
    hκ0 (fun p => by
      have h := hxa p
      rw [sq_abs, hPe, show 2 * κ = x by rw [hκdef]; ring]
      exact h) _ _ _ _ (hbound.mono fun s hs => by rwa [hexp s] at hs)
  refine ⟨?_, fun v => ?_⟩
  · -- **the gates**: `ż_{tj} (a_j M) = 0` with `a_j M ≠ 0` (K3, `𝓑°` injective)
    rw [← hQ]
    ext t j
    have hG := (hres (t, j)).2
    simp only at hG
    rw [smul_eq_zero] at hG
    rcases hG with hG | hG
    · rcases mul_eq_zero.1 hG with h | h
      · exfalso
        by_cases hj : j ∈ A k
        · rw [ite_eq_left hj] at h; exact one_ne_zero h
        · rw [ite_eq_right hj] at h; exact neg_ne_zero.2 one_ne_zero h
      · exact h
    · exfalso
      obtain ⟨c, hc⟩ : ∃ c, θ.write k j c ≠ 0 := by
        by_contra hne
        push Not at hne
        exact hθ.write_ne_zero k j (funext hne)
      have h0 : Matrix.single t j (1 : ℝ) * θ.write k = 0 :=
        hLinj (by rw [hG, map_zero])
      have := congrFun (congrFun h0 t) c
      rw [Matrix.single_mul_apply_same, one_mul, Matrix.zero_apply] at this
      exact hc this
  · -- **the write**: `b_j = 0` for every `j`, so the frozen identity at the write holds for
    -- every `w̃`
    let Nm : Matrix T (hid k) ℝ →ₗ[ℝ] Matrix T dOut ℝ :=
      { toFun := fun w => Lh (w * η.write k) + Lθ (w * θ.write k)
        map_add' := fun a b => by simp only [Matrix.add_mul, map_add]; abel
        map_smul' := fun c a => by
          simp only [Matrix.smul_mul, map_smul, RingHom.id_apply, smul_add] }
    show Nm v = 0
    rw [lin_sum_sn Nm v]
    exact Finset.sum_eq_zero fun p _ => by
      rw [show Nm (Matrix.single p.1 p.2 (1 : ℝ)) = 0 from (hres p).1, smul_zero]

end Core

/-! ### From the ray to the claim -/

/-- Helper: for `Φ` differentiable at `(x, y)`, the derivatives of its two partial maps, along `b`
and `a`, add up to its derivative along `(a, b)` (as in `Depth/StepTanh.lean`). -/
private theorem fderiv_partial_add_sn {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Φ : E₁ → E₂ → F} {x : E₁} {y : E₂}
    (hΦ : DifferentiableAt ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y)) (a : E₁) (b : E₂) :
    fderiv ℝ (fun y' => Φ x y') y b + fderiv ℝ (fun x' => Φ x' y) x a
      = fderiv ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y) (a, b) := by
  have h1 : HasFDerivAt (fun x' => Φ x' y)
      ((fderiv ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y)).comp
        (ContinuousLinearMap.inl ℝ E₁ E₂)) x := by
    have hc := hΦ.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
    exact hc
  have h2 : HasFDerivAt (fun y' => Φ x y')
      ((fderiv ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y)).comp
        (ContinuousLinearMap.inr ℝ E₁ E₂)) y := by
    have hc := hΦ.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
    exact hc
  rw [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
    zero_add, add_zero]

/-- Helper: an analytic family of continuous linear maps, applied to an analytic family of vectors,
is analytic (as in `Depth/StepTanh.lean`). -/
private theorem analyticOnNhd_clm_apply_sn {X E F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {J : X → E →L[ℝ] F} {v : X → E} {s : Set X} (hJ : AnalyticOnNhd ℝ J s)
    (hv : AnalyticOnNhd ℝ v s) : AnalyticOnNhd ℝ (fun x => J x (v x)) s :=
  fun x hx => ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear (J x, v x)).comp₂
    (hJ x hx) (hv x hx)

omit [Fintype T] in
/-- Helper: a matrix `M` with `Ξ' M = 0` for all `Ξ'` near some `Ξ` is `0` (move `Ξ` along the
matrix unit at `(t₀, i)` by a small `ε ≠ 0`). -/
private theorem eq_zero_of_eventually_mul_sn [Nonempty T] {q : Type*} {Ξ : Matrix T d ℝ}
    {M : Matrix d q ℝ} (h : ∀ᶠ Ξ' : Matrix T d ℝ in 𝓝 Ξ, Ξ' * M = (0 : Matrix T q ℝ)) :
    M = 0 := by
  classical
  obtain ⟨t₀⟩ := ‹Nonempty T›
  ext i j
  have hcont : Continuous fun ε : ℝ => Ξ + ε • Matrix.single t₀ i (1 : ℝ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Filter.Tendsto (fun ε : ℝ => Ξ + ε • Matrix.single t₀ i (1 : ℝ)) (𝓝 0) (𝓝 Ξ) := by
    simpa using hcont.tendsto 0
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), (Ξ + ε • Matrix.single t₀ i (1 : ℝ)) * M = 0 := ht.eventually h
  obtain ⟨ε, ⟨hεM, hε⟩⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have h0 : Ξ * M = 0 := h.self_of_nhds
  rw [Matrix.add_mul, h0, zero_add, Matrix.smul_mul] at hεM
  have e := congrFun (congrFun hεM t₀) j
  rw [Matrix.smul_apply, Matrix.single_mul_apply_same, one_mul, Matrix.zero_apply,
    smul_eq_mul] at e
  exact (mul_eq_zero.1 e).resolve_left hε

omit [Fintype T] in
/-- Helper (the argument of Lemma D.3): if `w η_V = 0` whenever `w V = 0`, and `V⁺ V = 1`, then
`η_V = V (V⁺ η_V)`. -/
private theorem eq_mul_of_ker_sn [Nonempty T] {q : Type*} [Fintype q] [DecidableEq q]
    (V ηV : Matrix q d ℝ) (Vp : Matrix d q ℝ) (hVp : Vp * V = 1)
    (hker : ∀ w : Matrix T q ℝ, w * V = 0 → w * ηV = 0) : ηV = V * (Vp * ηV) := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hP : (1 - V * Vp) * V = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hVp, Matrix.mul_one, sub_self]
  have hPη : (1 - V * Vp) * ηV = 0 := by
    ext i c
    have hwM : (Matrix.of fun (_ : T) j => (1 - V * Vp : Matrix q q ℝ) i j) * V = 0 := by
      ext t c'
      simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply] using
        congrFun (congrFun hP i) c'
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply] using
      congrFun (congrFun (hker _ hwM) t₀) c
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hPη
  rw [← Matrix.mul_assoc]
  exact hPη

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the frozen ray depends continuously on the row it starts from. -/
private theorem continuous_frozenFrom_sn
    (θ : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut) (A : ∀ ℓ, Finset (hid ℓ))
    (k : Fin (L + 1)) (j : Fin (L + 1)) : Continuous fun ξ : d → ℝ => frozenFrom θ A k ξ j := by
  induction j using Fin.induction with
  | zero => simp only [frozenFrom_zero]; exact continuous_id
  | succ ℓ ih =>
    simp only [frozenFrom_succ]
    by_cases h : k ≤ ℓ.castSucc
    · simp only [h, ↓reduceIte]
      -- the frozen block is linear on a finite-dimensional space
      let gl : (d → ℝ) →ₗ[ℝ] (d → ℝ) :=
        { toFun := frozenMlp θ ℓ (A ℓ)
          map_add' := fun x y => by
            simp only [frozenMlp, add_dotProduct, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c x => by
            simp only [frozenMlp, smul_dotProduct, smul_eq_mul, mul_smul, Finset.smul_sum,
              RingHom.id_apply] }
      exact (LinearMap.toContinuousLinearMap gl).continuous.comp ih
    · simp only [h, ↓reduceIte]
      exact continuous_id

omit [DecidableEq d] [Fintype dIn] in
/-- Helper: the conditions (a) and (b) on `Ξ`, and the rows in `C_k`, hold near `Ξ`. -/
private theorem eventually_good_sn {C : Fin (L + 1) → Set (d → ℝ)}
    {A : ∀ ℓ, Finset (hid ℓ)} {θ : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut}
    (hθ : GoodForConesMlp C A θ) (k : Fin L) (Ξ : Matrix T d ℝ) (hΞ : ∀ t, Ξ t ∈ C k.castSucc)
    (hinj : Function.Injective (fun i : T × hid k => (Ξ i.1 ⬝ᵥ (θ.read k)ᵀ i.2) ^ 2))
    (hrate : ∀ (t t' : T) (j : hid k) (ℓ : Fin L), k.succ ≤ ℓ.castSucc → ∀ j' : hid ℓ,
      (Ξ t ⬝ᵥ (θ.read k)ᵀ j) ^ 2
        < (frozenFrom θ A k.succ (frozenMlp θ k (A k) (Ξ t')) ℓ.castSucc
            ⬝ᵥ (θ.read ℓ)ᵀ j') ^ 2) :
    ∀ᶠ Ξ' in 𝓝 Ξ, (∀ t, Ξ' t ∈ C k.castSucc) ∧
      Function.Injective (fun i : T × hid k => (Ξ' i.1 ⬝ᵥ (θ.read k)ᵀ i.2) ^ 2) ∧
      ∀ (t t' : T) (j : hid k) (ℓ : Fin L), k.succ ≤ ℓ.castSucc → ∀ j' : hid ℓ,
        (Ξ' t ⬝ᵥ (θ.read k)ᵀ j) ^ 2
          < (frozenFrom θ A k.succ (frozenMlp θ k (A k) (Ξ' t')) ℓ.castSucc
              ⬝ᵥ (θ.read ℓ)ᵀ j') ^ 2 := by
  classical
  -- the squared slopes are continuous in `Ξ'`
  have hsl : ∀ (t : T) (c : d → ℝ), Continuous fun Ξ' : Matrix T d ℝ => (Ξ' t ⬝ᵥ c) ^ 2 :=
    fun t c => (((continuous_apply t).dotProduct continuous_const).pow 2)
  have hgl : ∀ ℓ : Fin L, Continuous (frozenMlp θ ℓ (A ℓ)) := fun ℓ => by
    let gl : (d → ℝ) →ₗ[ℝ] (d → ℝ) :=
      { toFun := frozenMlp θ ℓ (A ℓ)
        map_add' := fun x y => by
          simp only [frozenMlp, add_dotProduct, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          simp only [frozenMlp, smul_dotProduct, smul_eq_mul, mul_smul, Finset.smul_sum,
            RingHom.id_apply] }
    exact (LinearMap.toContinuousLinearMap gl).continuous
  have hfr : ∀ (t' : T) (ℓ : Fin L) (c : d → ℝ), Continuous fun Ξ' : Matrix T d ℝ =>
      (frozenFrom θ A k.succ (frozenMlp θ k (A k) (Ξ' t')) ℓ.castSucc ⬝ᵥ c) ^ 2 :=
    fun t' ℓ c => ((((continuous_frozenFrom_sn θ A k.succ ℓ.castSucc).comp
      ((hgl k).comp (continuous_apply t'))).dotProduct continuous_const).pow 2)
  -- rows in the open cone
  have h1 : ∀ᶠ Ξ' : Matrix T d ℝ in 𝓝 Ξ, ∀ t, Ξ' t ∈ C k.castSucc :=
    Filter.eventually_all.2 fun t : T => (continuous_apply t).continuousAt.preimage_mem_nhds
      ((hθ.cone k.castSucc).isOpen.mem_nhds (hΞ t))
  -- (a): distinct slopes, pair by pair
  have h2 : ∀ᶠ Ξ' : Matrix T d ℝ in 𝓝 Ξ, ∀ p p' : T × hid k, p ≠ p' →
      (Ξ' p.1 ⬝ᵥ (θ.read k)ᵀ p.2) ^ 2 ≠ (Ξ' p'.1 ⬝ᵥ (θ.read k)ᵀ p'.2) ^ 2 := by
    refine Filter.eventually_all.2 fun p : T × hid k => Filter.eventually_all.2 fun p' => ?_
    by_cases hp : p = p'
    · exact Filter.Eventually.of_forall fun _ h => absurd hp h
    · have hne : (Ξ p.1 ⬝ᵥ (θ.read k)ᵀ p.2) ^ 2 ≠ (Ξ p'.1 ⬝ᵥ (θ.read k)ᵀ p'.2) ^ 2 :=
        fun e => hp (hinj e)
      have hev : ∀ᶠ Ξ' : Matrix T d ℝ in 𝓝 Ξ,
          (Ξ' p.1 ⬝ᵥ (θ.read k)ᵀ p.2) ^ 2 ≠ (Ξ' p'.1 ⬝ᵥ (θ.read k)ᵀ p'.2) ^ 2 :=
        (isOpen_ne_fun (hsl p.1 _) (hsl p'.1 _)).mem_nhds hne
      exact hev.mono fun _ h _ => h
  -- (b): finitely many strict inequalities between continuous functions
  have h3 : ∀ᶠ Ξ' : Matrix T d ℝ in 𝓝 Ξ, ∀ (t t' : T) (j : hid k) (ℓ : Fin L),
      k.succ ≤ ℓ.castSucc → ∀ j' : hid ℓ,
        (Ξ' t ⬝ᵥ (θ.read k)ᵀ j) ^ 2
          < (frozenFrom θ A k.succ (frozenMlp θ k (A k) (Ξ' t')) ℓ.castSucc
              ⬝ᵥ (θ.read ℓ)ᵀ j') ^ 2 := by
    refine Filter.eventually_all.2 fun t : T => Filter.eventually_all.2 fun t' : T =>
      Filter.eventually_all.2 fun j : hid k => Filter.eventually_all.2 fun ℓ : Fin L => ?_
    by_cases hℓ : k.succ ≤ ℓ.castSucc
    · refine (Filter.eventually_all.2 fun j' : hid ℓ => ?_).mono fun Ξ' h _ => h
      exact (isOpen_lt (hsl t _) (hfr t' ℓ _)).mem_nhds (hrate t t' j ℓ hℓ j')
    · exact Filter.Eventually.of_forall fun _ h => absurd h hℓ
  filter_upwards [h1, h2, h3] with Ξ' e1 e2 e3
  refine ⟨e1, fun p p' e => ?_, e3⟩
  by_contra hp
  exact e2 p p' hp e

/-- Helper: no hidden units leave the derivative of the frozen network in the weights at `0`. -/
private theorem fderiv_params_frozen_zero_sn (A : ∀ ℓ, Finset (hid ℓ))
    (θ' η' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut) (m : Fin (L + 1)) :
    fderiv ℝ (fun θ'' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut =>
      suffix (Arch.frozenMlp A) 0 θ'' m 0) θ' η' = 0 := by
  have h := (fderiv_params_frozen_lin_sn A θ' η' m).2 0 0
  rw [zero_smul, zero_smul] at h
  exact h

/-- Helper: the frozen network sends `0` to `0`. -/
private theorem suffix_frozen_zero_sn (A : ∀ ℓ, Finset (hid ℓ))
    (θ' : Params (Arch.frozenMlp (T := T) (d := d) A) dIn dOut) (m : Fin (L + 1)) :
    suffix (Arch.frozenMlp A) 0 θ' m 0 = 0 := by
  have h := (suffix_frozen_lin_sn A θ' m).2 0 0
  rw [zero_smul, zero_smul] at h
  exact h

/-- **Lemma 2.2 of the note of 21 December 2026 (the step for GELU blocks without
normalization).** Let `θ` be good for the cones `C` with the active sets `A`, and let `k < L`.
Suppose that some `Ξ` with its rows in `C_k` has (a) pairwise distinct squared slopes
`(Ξ_t c_j)²` over its rows `t` and the hidden units `j` of block `k`, and (b) each of them
smaller than the squared slope of every hidden unit of every block `ℓ > k` at the row that block
`ℓ` reads along the frozen ray from `g°_k(Ξ_{t'})`, for every row `t'`. Then Claim `(D_{k+1})`
implies Claim `(D_k)`. -/
theorem claim_castSucc_gelu_of_rates [Nonempty T] {C : Fin (L + 1) → Set (d → ℝ)}
    {A : ∀ ℓ, Finset (hid ℓ)} {θ : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut}
    (hθ : GoodForConesMlp C A θ) (k : Fin L)
    (hΞ : ∃ Ξ : Matrix T d ℝ, (∀ t, Ξ t ∈ C k.castSucc) ∧
      Function.Injective (fun i : T × hid k => (Ξ i.1 ⬝ᵥ (θ.read k)ᵀ i.2) ^ 2) ∧
      ∀ (t t' : T) (j : hid k) (ℓ : Fin L), k.succ ≤ ℓ.castSucc → ∀ j' : hid ℓ,
        (Ξ t ⬝ᵥ (θ.read k)ᵀ j) ^ 2
          < (frozenFrom θ A k.succ (frozenMlp θ k (A k) (Ξ t')) ℓ.castSucc
              ⬝ᵥ (θ.read ℓ)ᵀ j') ^ 2)
    (ih : Claim (Arch.mlp gelu id hid) θ k.succ) :
    Claim (Arch.mlp gelu id hid) θ k.castSucc := by
  classical
  intro Z η hZη
  have hf : ∀ ℓ, AnalyticOnNhd ℝ ((Arch.mlp (T := T) (d := d) gelu id hid).f ℓ) Set.univ :=
    fun ℓ => analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ
  have hreg : Regular (Arch.mlp gelu id hid) θ := regular_of_goodForConesMlp_gelu hθ
  -- the identity for one block (22): `𝓛(gelu(n W), gelu'(n W); n) = 0` for every row `n`
  have h22 := (suffixFlat_castSucc_iff_mlp gateFar_gelu.hasDerivAt θ k Z η).1 hZη
  obtain ⟨Ξ, hΞC, hΞinj, hΞrate⟩ := hΞ
  -- **the gates**: `ż(Ξ') = Ξ' (Z W + η_W) = 0` for all `Ξ'` near `Ξ` (both conditions are open),
  -- so `η_W = −Z W`
  have hCz : Z * θ.read k + η.read k = 0 := by
    refine eq_zero_of_eventually_mul_sn (Ξ := Ξ) ?_
    filter_upwards [eventually_good_sn hθ k Ξ hΞC hΞinj hΞrate] with Ξ' h
    exact (core_sn hθ k Z η h22 Ξ' h.1 h.2.1 h.2.2).1
  have hread : η.read k = -(Z * θ.read k) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact hCz
  -- **the write**: `b_j = 0` for every `j`; as the frozen network is injective, `w̃ V = 0` forces
  -- `w̃ η_V = 0`, so `η_V = V Z'` with `Z' = V⁺ η_V`
  have hwr := (core_sn hθ k Z η h22 Ξ hΞC hΞinj hΞrate).2
  obtain ⟨Vp, hVp⟩ : ∃ Vp : Matrix d (hid k) ℝ, Vp * θ.write k = 1 :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.1
      (Matrix.vecMul_surjective_iff_rank_eq_card.2 (hθ.rank_write k))
  have hker : ∀ w : Matrix T (hid k) ℝ, w * θ.write k = 0 → w * η.write k = 0 := by
    intro w hw
    have e := hwr w
    rw [hw, fderiv_params_frozen_zero_sn, add_zero] at e
    exact injective_suffix_frozen_sn hθ k.succ (e.trans (suffix_frozen_zero_sn A _ k.succ).symm)
  obtain ⟨Z', hZ'⟩ : ∃ Z' : Matrix d d ℝ, Z' = Vp * η.write k := ⟨_, rfl⟩
  have hV : η.write k = θ.write k * Z' := by
    rw [hZ']
    exact eq_mul_of_ker_sn _ _ Vp hVp hker
  -- **the rest**: with `ż = 0` and `η_V = V Z'`, (22) says that
  -- `G(x) = 𝐃𝓑_{>k+1}(x)(x Z') + 𝐃_θ 𝓑_{>k+1}(x) η` vanishes at the values `x = g_k(n)` of the
  -- block; by (R3) they contain an open set, and `G` is analytic, so (16) holds for `k + 1`, `Z'`
  have hflat : SuffixFlat (Arch.mlp gelu id hid) θ k.succ Z' η := by
    let G : Matrix T d ℝ → Matrix T dOut ℝ := fun x =>
      fderiv ℝ (fun h' : Matrix T d ℝ => suffix (Arch.mlp gelu id hid) 0 θ k.succ h') x (x * Z')
        + fderiv ℝ (fun θ' : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut =>
          suffix (Arch.mlp gelu id hid) 0 θ' k.succ x) θ η
    have hGg : ∀ n : Matrix T d ℝ,
        G ((Arch.mlp (T := T) (d := d) gelu id hid).f k (n * θ.read k) * θ.write k) = 0 := by
      intro n
      have e := h22 n
      rw [hCz, Matrix.mul_zero] at e
      unfold blockLHS at e
      have e0 : (Matrix.of fun t j =>
          ((n * θ.read k).map geluDeriv) t j * (0 : Matrix T (hid k) ℝ) t j) = 0 := by
        ext t j
        simp only [Matrix.of_apply, Matrix.zero_apply, mul_zero]
      rw [e0, Matrix.zero_mul, zero_add, hV, ← Matrix.mul_assoc] at e
      exact e
    -- `G` is analytic: it is the derivative of `(θ', x) ↦ 𝓑_{>k+1}(x)` along `(η, x Z')`
    have hΦ := analyticOnNhd_suffix_prod (Arch.mlp (T := T) (d := d) gelu id hid) (dIn := dIn)
      (dOut := dOut) rfl hf k.succ
    have hGeq : G = fun x => fderiv ℝ
        (fun p : Params (Arch.mlp (T := T) (d := d) gelu id hid) dIn dOut × Matrix T d ℝ =>
          suffix (Arch.mlp gelu id hid) 0 p.1 k.succ p.2) (θ, x) (η, x * Z') := by
      funext x
      exact fderiv_partial_add_sn
        (Φ := fun θ' h' => suffix (Arch.mlp (T := T) (d := d) gelu id hid) 0 θ' k.succ h')
        (hΦ (θ, x) (Set.mem_univ _)).differentiableAt η (x * Z')
    have hG : AnalyticOnNhd ℝ G Set.univ := by
      rw [hGeq]
      exact analyticOnNhd_clm_apply_sn (hΦ.fderiv.comp (analyticOnNhd_const.prod analyticOnNhd_id)
        (Set.mapsTo_univ _ _))
        (analyticOnNhd_const.prod (analyticOnNhd_matrix_mul analyticOnNhd_id analyticOnNhd_const))
    -- (R3): `𝐃g(n₀)` is injective, hence invertible; by the inverse function theorem the values
    -- of `g` form a neighbourhood of `g(n₀)`
    obtain ⟨n₀, hn₀⟩ := hreg.deriv_block k
    have hg := analyticOnNhd_block (Arch.mlp (T := T) (d := d) gelu id hid) θ hf k
    let e := (LinearEquiv.ofInjectiveEndo
      (fderiv ℝ (fun n : Matrix T d ℝ =>
        (Arch.mlp (T := T) (d := d) gelu id hid).f k (n * θ.read k) * θ.write k) n₀ :
        Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ) hn₀).toContinuousLinearEquiv
    have hs : HasStrictFDerivAt (fun n : Matrix T d ℝ =>
        (Arch.mlp (T := T) (d := d) gelu id hid).f k (n * θ.read k) * θ.write k)
        (e : Matrix T d ℝ →L[ℝ] Matrix T d ℝ) n₀ := by
      have he : (e : Matrix T d ℝ →L[ℝ] Matrix T d ℝ)
          = fderiv ℝ (fun n : Matrix T d ℝ =>
            (Arch.mlp (T := T) (d := d) gelu id hid).f k (n * θ.read k) * θ.write k) n₀ :=
        ContinuousLinearMap.ext fun v => rfl
      rw [he]
      exact (hg n₀ (Set.mem_univ _)).hasStrictFDerivAt
    have hrange : Set.range (fun n : Matrix T d ℝ =>
        (Arch.mlp (T := T) (d := d) gelu id hid).f k (n * θ.read k) * θ.write k)
        ∈ 𝓝 ((Arch.mlp (T := T) (d := d) gelu id hid).f k (n₀ * θ.read k) * θ.write k) :=
      (hs.map_nhds_eq_of_equiv).ge Filter.range_mem_map
    -- so `G` vanishes near `g(n₀)`, hence everywhere (identity theorem)
    have hzero : G =ᶠ[𝓝 ((Arch.mlp (T := T) (d := d) gelu id hid).f k (n₀ * θ.read k)
        * θ.write k)] 0 :=
      Filter.eventually_of_mem hrange fun x hx => by
        obtain ⟨n, rfl⟩ := hx
        exact hGg n
    intro h
    exact hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ _) hzero (Set.mem_univ h)
  -- `(D_{k+1})` gives the changes of basis after the block
  obtain ⟨X, hXk, hX, hXD⟩ := ih Z' η hflat
  -- put `Z` at the hidden state before the block
  refine ⟨Function.update X k.castSucc Z, Function.update_self _ _ _, fun ℓ hℓ => ?_, ?_⟩
  · rcases eq_or_ne ℓ k with rfl | hne
    · -- the block itself: the gates and the write
      rw [Function.update_self, Function.update_of_ne (Fin.castSucc_lt_succ).ne', hXk]
      exact ⟨hread, hV⟩
    · -- a later block: `(D_{k+1})`
      have hlt : k < ℓ := lt_of_le_of_ne (Fin.castSucc_le_castSucc_iff.1 hℓ) (Ne.symm hne)
      have hle : k.succ ≤ ℓ.castSucc := by
        rw [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
        exact hlt
      have h1 : ℓ.castSucc ≠ k.castSucc := fun h => hne (Fin.castSucc_injective _ h)
      have h2 : ℓ.succ ≠ k.castSucc := by
        intro h
        have := congrArg Fin.val h
        rw [Fin.val_succ, Fin.val_castSucc] at this
        have := Fin.lt_def.1 hlt
        omega
      rw [Function.update_of_ne h1, Function.update_of_ne h2]
      exact hX ℓ hle
  · -- the readout
    rw [Function.update_of_ne (Fin.castSucc_lt_last k).ne']
    exact hXD

end Skips
