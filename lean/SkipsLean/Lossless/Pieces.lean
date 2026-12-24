import SkipsLean.Lossless.Statement

/-!
# No lossless reduction goes further: families that jump, and families with no condition

Paper (extended abstract): two sentences of the paragraph "What it leaves out" on the proposition
"No lossless reduction goes further", part (ii), and their proofs in the appendix.

`F θ` is a network and `G β` any other family of functions, with `q < r` numbers `β`, where `r` is
the functional dimension of the network at almost all weights.

* The numbers `β` may be divided, for every input `x`, into countably many sets `V x k` of any
  shape, with `G β x` locally Lipschitz in `β` on each of them. From one set to another `G β x`
  may jump. For almost every `θ` no `β` has `G β = F θ` (`ae_forall_ne_of_locallyLipschitz_pieces`).
* With no condition on `G`: for almost every `θ`, at every `β` with `G β = F θ` the quotient
  `‖G β' x - G β x‖ / ‖β' - β‖` is unbounded as `β'` tends to `β`, for some input `x`
  (`ae_forall_eq_imp_not_isBigO`). For `q = 0` this says that no `β` has `G β = F θ`.

Both follow from one lemma on images, `volume_image_eq_zero_of_isLittleO`: on each set it is enough
that `g β' - g β = o(‖β' - β‖ ^ (q / m))`, at every point and with no uniformity.

`misses_models` and the theorems after it state the two for the networks of the paper.
-/

namespace Skips

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped NNReal ENNReal Matrix.Norms.Elementwise

/-- **The image of a set in a space of dimension `q < m` under a map to `ℝ^m` is null** if at every
point `β` of the set `g β' - g β = o(‖β' - β‖ ^ (q / m))` as `β'` tends to `β` inside the set. The
set is arbitrary, and the condition is not uniform in `β`. -/
theorem volume_image_eq_zero_of_isLittleO {B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B] {m : ℕ} (hm : Module.finrank ℝ B < m)
    {g : B → Fin m → ℝ} {V : Set B}
    (hg : ∀ β ∈ V, (fun β' => g β' - g β) =o[𝓝[V] β]
      fun β' => ‖β' - β‖ ^ ((Module.finrank ℝ B : ℝ) / m)) : volume (g '' V) = 0 := by
  borelize B
  have hm0 : 0 < m := by omega
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ B) with hq | hq
  · -- a space of dimension `0` is a point
    have : Subsingleton B := Module.finrank_zero_iff.1 hq
    have h1 : (g '' V).Subsingleton := (Set.subsingleton_of_subsingleton (s := V)).image g
    have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
    exact h1.measure_zero volume
  set q := Module.finrank ℝ B with hqdef
  let r : ℝ≥0 := (q : ℝ≥0) / m
  have hr : 0 < r := div_pos (by exact_mod_cast hq) (by exact_mod_cast hm0)
  have hrm : (r : ℝ) * m = q := by
    simp only [r, NNReal.coe_div, NNReal.coe_natCast]
    field_simp
  have hvol : (volume : Measure (Fin m → ℝ)) = μH[(m : ℝ)] := by
    have h3 := hausdorffMeasure_pi_real (ι := Fin m)
    rw [Fintype.card_fin] at h3
    exact h3.symm
  -- it is enough to treat the part of `V` in a ball
  have hball : ∀ R : ℕ, volume (g '' (V ∩ Metric.ball 0 R)) = 0 := by
    intro R
    -- the Hausdorff measure of dimension `q` of the ball is finite
    have hfin : μH[(q : ℝ)] (Metric.ball (0 : B) R) < ⊤ := Metric.isBounded_ball.measure_lt_top
    -- for every `ε` the image has measure at most `ε ^ m * μH[q] (ball)`
    have key : ∀ ε : ℝ≥0, 0 < ε →
        volume (g '' (V ∩ Metric.ball 0 R))
          ≤ (ε : ℝ≥0∞) ^ (m : ℝ) * μH[(q : ℝ)] (Metric.ball (0 : B) R) := by
      intro ε hε
      -- the points at which the constant `ε` serves up to the distance `1 / (j + 1)`
      let W : ℕ → Set B := fun j => {β | β ∈ V ∩ Metric.ball 0 R ∧ ∀ β' ∈ V,
        dist β' β < 1 / ((j : ℝ) + 1) → ‖g β' - g β‖ ≤ ε * ‖β' - β‖ ^ (r : ℝ)}
      have hW : Monotone W := by
        intro i j hij β hβ
        refine ⟨hβ.1, fun β' h1 h2 => hβ.2 β' h1 (h2.trans_le ?_)⟩
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
      have hU : V ∩ Metric.ball 0 R = ⋃ j, W j := by
        refine Set.Subset.antisymm (fun β hβ => ?_) (Set.iUnion_subset fun j β hβ => hβ.1)
        have h1 := (hg β hβ.1).def (show (0 : ℝ) < ε by exact_mod_cast hε)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
        obtain ⟨δ, hδ, h1⟩ := h1
        obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
        refine Set.mem_iUnion.2 ⟨j, hβ, fun β' h2 h3 => ?_⟩
        have h4 := h1 (h3.trans hj) h2
        rwa [Real.norm_of_nonneg (by positivity)] at h4
      rw [hU, Set.image_iUnion, (show Monotone fun j => g '' W j from
        fun i j hij => Set.image_mono (hW hij)).measure_iUnion]
      refine iSup_le fun j => ?_
      -- a countable measurable partition of `B` into sets of diameter less than `1 / (j + 1)`
      obtain ⟨P, hPm, hPd, hPU, hPdisj⟩ : ∃ P : ℕ → Set B, (∀ i, MeasurableSet (P i)) ∧
          (∀ i, ∀ x ∈ P i, ∀ y ∈ P i, dist x y < 1 / ((j : ℝ) + 1)) ∧ (⋃ i, P i) = Set.univ ∧
          Pairwise (Function.onFun Disjoint P) := by
        let c := TopologicalSpace.denseSeq B
        have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) / 2 := by positivity
        refine ⟨disjointed fun i => Metric.ball (c i) (1 / ((j : ℝ) + 1) / 2),
          fun i => MeasurableSet.disjointed (fun i => Metric.isOpen_ball.measurableSet) i, ?_, ?_,
          disjoint_disjointed _⟩
        · intro i x hx y hy
          have h1 := Metric.mem_ball.1 (disjointed_subset _ i hx)
          have h2 := Metric.mem_ball.1 (disjointed_subset _ i hy)
          have h3 := dist_triangle_right x y (c i)
          linarith
        · rw [iUnion_disjointed, Set.eq_univ_iff_forall]
          intro x
          obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq B).exists_dist_lt x hpos
          exact Set.mem_iUnion.2 ⟨i, Metric.mem_ball.2 hi⟩
      have hsplit : g '' W j ⊆ ⋃ i, g '' (W j ∩ P i) := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hPU.symm ▸ Set.mem_univ x : x ∈ ⋃ i, P i)
        exact Set.mem_iUnion.2 ⟨i, x, ⟨hx, hi⟩, rfl⟩
      calc volume (g '' W j) ≤ ∑' i, volume (g '' (W j ∩ P i)) :=
            (measure_mono hsplit).trans (measure_iUnion_le _)
        _ ≤ ∑' i, (ε : ℝ≥0∞) ^ (m : ℝ) * μH[(q : ℝ)] (Metric.ball (0 : B) R ∩ P i) := by
            refine Summable.tsum_le_tsum (fun i => ?_) CompleteLattice.summable
              CompleteLattice.summable
            have hH : HolderOnWith ε r g (W j ∩ P i) := by
              intro x hx y hy
              rw [edist_comm x y, edist_comm (g x)]
              have h1 := hx.1.2 y hy.1.1.1 (hPd i y hy.2 x hx.2)
              rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm,
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) r.coe_nonneg,
                ← ENNReal.ofReal_coe_nnreal,
                ← ENNReal.ofReal_mul ε.coe_nonneg]
              exact ENNReal.ofReal_le_ofReal h1
            have h2 := hH.hausdorffMeasure_image_le hr (d := (m : ℝ)) (by positivity)
            rw [hrm] at h2
            rw [hvol]
            refine h2.trans ?_
            exact mul_le_mul_right (measure_mono (show W j ∩ P i ⊆ Metric.ball (0 : B) R ∩ P i from
              fun x hx => ⟨hx.1.1.2, hx.2⟩)) _
        _ = (ε : ℝ≥0∞) ^ (m : ℝ) * μH[(q : ℝ)] (Metric.ball (0 : B) R) := by
            rw [ENNReal.tsum_mul_left, ← measure_iUnion
              (fun a b hab => (hPdisj hab).mono Set.inter_subset_right Set.inter_subset_right)
              (fun i => Metric.isOpen_ball.measurableSet.inter (hPm i)),
              ← Set.inter_iUnion, hPU, Set.inter_univ]
    -- `ε` tends to `0`
    have hlim : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞) ^ (m : ℝ) * μH[(q : ℝ)] (Metric.ball (0 : B) R))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ≥0 => (ε : ℝ≥0∞) ^ (m : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have h2 := ((ENNReal.continuous_rpow_const (y := (m : ℝ))).comp
          ENNReal.continuous_coe).tendsto (0 : ℝ≥0)
        have h3 : ((fun a : ℝ≥0∞ => a ^ (m : ℝ)) ∘ ((↑) : ℝ≥0 → ℝ≥0∞)) 0 = 0 := by
          simp only [Function.comp, ENNReal.coe_zero]
          exact ENNReal.zero_rpow_of_pos (by exact_mod_cast hm0)
        rw [h3] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      have h4 := ENNReal.Tendsto.mul_const h1 (Or.inr hfin.ne)
      rwa [zero_mul] at h4
    refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact key ε hε
  have hV : g '' V = ⋃ R : ℕ, g '' (V ∩ Metric.ball 0 R) := by
    rw [← Set.image_iUnion, ← Set.inter_iUnion, Metric.iUnion_ball_nat, Set.inter_univ]
  rw [hV]
  exact measure_iUnion_null hball

/-- The same for a countable union of such sets: nothing is asked of `g` from one set to another. -/
theorem volume_image_iUnion_eq_zero_of_isLittleO {B ι : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B] [Countable ι] {m : ℕ} (hm : Module.finrank ℝ B < m)
    {g : B → Fin m → ℝ} {V : ι → Set B}
    (hg : ∀ k, ∀ β ∈ V k, (fun β' => g β' - g β) =o[𝓝[V k] β]
      fun β' => ‖β' - β‖ ^ ((Module.finrank ℝ B : ℝ) / m)) : volume (g '' ⋃ k, V k) = 0 := by
  rw [Set.image_iUnion]
  exact measure_iUnion_null fun k => volume_image_eq_zero_of_isLittleO hm (hg k)

/-- `‖β' - β‖ = o(‖β' - β‖ ^ (q / m))` as `β'` tends to `β`, since `q / m < 1`. -/
private theorem isLittleO_norm_rpow_div_ll {B : Type*} [NormedAddCommGroup B] {q m : ℕ} (β : B)
    (hm : q < m) : (fun β' => ‖β' - β‖) =o[𝓝 β] fun β' => ‖β' - β‖ ^ ((q : ℝ) / m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_le _).trans_lt hm
  have hs : 0 < 1 - (q : ℝ) / m := by
    rw [sub_pos, div_lt_one hm0]
    exact_mod_cast hm
  have ht : Tendsto (fun β' : B => ‖β' - β‖ ^ (1 - (q : ℝ) / m)) (𝓝 β) (𝓝 0) := by
    have h3 : Continuous fun β' : B => ‖β' - β‖ ^ (1 - (q : ℝ) / m) :=
      (continuous_norm.comp (continuous_id.sub continuous_const)).rpow_const fun _ => Or.inr hs.le
    have h4 := h3.tendsto β
    simpa [Real.zero_rpow hs.ne'] using h4
  have h5 := ((isLittleO_one_iff ℝ).2 ht).mul_isBigO
    (isBigO_refl (fun β' : B => ‖β' - β‖ ^ ((q : ℝ) / m)) (𝓝 β))
  refine h5.congr' (Eventually.of_forall fun β' => ?_) (Eventually.of_forall fun β' => ?_)
  · show ‖β' - β‖ ^ (1 - (q : ℝ) / m) * ‖β' - β‖ ^ ((q : ℝ) / m) = ‖β' - β‖
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) hs.le (by positivity), sub_add_cancel,
      Real.rpow_one]
  · exact one_mul _

/-- **Families that jump, in the general form.** At almost every `θ` the outputs of `F` on some
finite batch are `C¹` near `θ` with a Jacobian of rank at least `r`. `D θ` is the set of the inputs
at which `F θ` is defined. For every input `x` the numbers `β` for which `G β` is defined at `x`
are divided into countably many sets `V x k` of any shape, and at every point `β` of a set
`G β' x - G β x = o(‖β' - β‖ ^ (q / r))` as `β'` tends to `β` inside this set, where `q < r` is the
dimension of the space of the `β`. Then for almost every `θ` every `G β` differs from `F θ`. -/
theorem ae_forall_exists_ne_of_pieces {P B 𝒳 𝒴 ι : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup 𝒴]
    [NormedSpace ℝ 𝒴] [FiniteDimensional ℝ 𝒴] [Countable ι] (μ : Measure P) [μ.IsAddHaarMeasure]
    (F : P → 𝒳 → 𝒴) (D : P → Set 𝒳) (G : B → 𝒳 → 𝒴) (V : 𝒳 → ι → Set B)
    {r : ℕ} (hr : Module.finrank ℝ B < r)
    (hG : ∀ x k, ∀ β ∈ V x k, (fun β' => G β' x - G β x) =o[𝓝[V x k] β]
      fun β' => ‖β' - β‖ ^ ((Module.finrank ℝ B : ℝ) / r))
    (hF : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → 𝒳), (∀ᶠ θ' in 𝓝 θ, ∀ i, X i ∈ D θ') ∧
      ContDiffAt ℝ 1 (fun θ' => fun i => F θ' (X i)) θ ∧
      r ≤ Module.finrank ℝ
        (LinearMap.range (fderiv ℝ (fun θ' => fun i => F θ' (X i)) θ).toLinearMap)) :
    ∀ᵐ θ ∂μ, ∀ β, ∃ x ∈ D θ, β ∈ ⋃ k, V x k → G β x ≠ F θ x := by
  refine ae_forall_exists_ne_of_null_images μ F D G (fun x => ⋃ k, V x k) r
    (fun n X m π hm => ?_) hF
  -- the sets for the batch: one set for every input of the batch
  let W : (Fin n → ι) → Set B := fun k => ⋂ i, V (X i) (k i)
  have hW : (⋂ i, ⋃ k, V (X i) k) = ⋃ k, W k := by
    ext β
    simp only [W, Set.mem_iInter, Set.mem_iUnion]
    exact Classical.skolem
  rw [hW]
  refine volume_image_iUnion_eq_zero_of_isLittleO (hr.trans_le hm) fun k β hβ => ?_
  have h1 : (fun β' => (fun i => G β' (X i)) - fun i => G β (X i)) =o[𝓝[W k] β]
      fun β' => ‖β' - β‖ ^ ((Module.finrank ℝ B : ℝ) / r) := by
    refine isLittleO_pi.2 fun i => ?_
    exact (hG (X i) (k i) β (Set.mem_iInter.1 hβ i)).mono
      (nhdsWithin_mono _ (Set.iInter_subset _ i))
  have h2 : (fun β' => ‖β' - β‖ ^ ((Module.finrank ℝ B : ℝ) / r)) =O[𝓝[W k] β]
      fun β' => ‖β' - β‖ ^ ((Module.finrank ℝ B : ℝ) / m) := by
    refine IsBigO.of_bound 1 ?_
    have h3 : ∀ᶠ β' in 𝓝[W k] β, dist β' β < 1 :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds β one_pos)
    filter_upwards [h3] with β' hβ'
    rw [dist_eq_norm] at hβ'
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
    refine Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hβ'.le (by positivity) ?_
    have h4 : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_le _).trans_lt hr
    exact div_le_div_of_nonneg_left (by positivity) h4 (by exact_mod_cast hm)
  refine IsBigO.trans_isLittleO ?_ (h1.trans_isBigO h2)
  simp only [← map_sub]
  exact π.isBigO_comp _ _

/-- **Families that jump.** At almost every `θ` the outputs of `F` on some finite batch are `C¹`
near `θ` with a Jacobian of rank at least `r`. For every input `x` the numbers `β` are divided into
countably many sets `V x k` of any shape, with `G β x` locally Lipschitz in `β` on each of them. If
the space of the `β` has dimension less than `r`, then for almost every `θ` no `β` has `G β = F θ`.
-/
theorem ae_forall_ne_of_locallyLipschitz_pieces {P B 𝒳 𝒴 ι : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup 𝒴]
    [NormedSpace ℝ 𝒴] [FiniteDimensional ℝ 𝒴] [Countable ι] (μ : Measure P) [μ.IsAddHaarMeasure]
    (F : P → 𝒳 → 𝒴) (G : B → 𝒳 → 𝒴) (V : 𝒳 → ι → Set B) (hV : ∀ x, ⋃ k, V x k = Set.univ)
    {r : ℕ} (hr : Module.finrank ℝ B < r)
    (hG : ∀ x k, LocallyLipschitzOn (V x k) fun β => G β x)
    (hF : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → 𝒳),
      ContDiffAt ℝ 1 (fun θ' => fun i => F θ' (X i)) θ ∧
      r ≤ Module.finrank ℝ
        (LinearMap.range (fderiv ℝ (fun θ' => fun i => F θ' (X i)) θ).toLinearMap)) :
    ∀ᵐ θ ∂μ, ∀ β, G β ≠ F θ := by
  have h := ae_forall_exists_ne_of_pieces μ F (fun _ => Set.univ) G V hr (fun x k β hβ => ?_)
    (hF.mono fun θ ⟨n, X, h1, h2⟩ => ⟨n, X, by simp, h1, h2⟩)
  · filter_upwards [h] with θ hθ β heq
    obtain ⟨x, -, hx⟩ := hθ β
    exact hx (hV x ▸ Set.mem_univ β) (congrFun heq x)
  · -- a Lipschitz bound near `β` gives `O(‖β' - β‖)`
    obtain ⟨K, t, ht, hK⟩ := hG x k hβ
    have h1 : (fun β' => G β' x - G β x) =O[𝓝[V x k] β] fun β' => ‖β' - β‖ := by
      refine IsBigO.of_bound K ?_
      filter_upwards [ht] with β' hβ'
      rw [norm_norm, ← dist_eq_norm, ← dist_eq_norm]
      exact hK.dist_le_mul β' hβ' β (mem_of_mem_nhdsWithin hβ ht)
    exact h1.trans_isLittleO ((isLittleO_norm_rpow_div_ll β hr).mono nhdsWithin_le_nhds)

/-- **No condition on the family.** At almost every `θ` the outputs of `F` on some finite batch are
`C¹` near `θ` with a Jacobian of rank at least `r`. Let `G β` be any functions that depend on
`q < r` numbers `β`. For almost every `θ`, every `β` with `G β = F θ` has an input `x` at which
`G β' x - G β x` is not `O(‖β' - β‖)` as `β'` tends to `β`: the quotient
`‖G β' x - G β x‖ / ‖β' - β‖` is unbounded near `β`. (For `q = 0` this says that no `β` has
`G β = F θ`.) -/
theorem ae_forall_eq_imp_not_isBigO {P B 𝒳 𝒴 : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup 𝒴]
    [NormedSpace ℝ 𝒴] [FiniteDimensional ℝ 𝒴] (μ : Measure P) [μ.IsAddHaarMeasure]
    (F : P → 𝒳 → 𝒴) (G : B → 𝒳 → 𝒴) {r : ℕ} (hr : Module.finrank ℝ B < r)
    (hF : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → 𝒳),
      ContDiffAt ℝ 1 (fun θ' => fun i => F θ' (X i)) θ ∧
      r ≤ Module.finrank ℝ
        (LinearMap.range (fderiv ℝ (fun θ' => fun i => F θ' (X i)) θ).toLinearMap)) :
    ∀ᵐ θ ∂μ, ∀ β, G β = F θ →
      ∃ x, ¬ (fun β' => G β' x - G β x) =O[𝓝 β] fun β' => β' - β := by
  have h := ae_forall_exists_ne_of_null_images μ F (fun _ => Set.univ) G
    (fun x => {β | (fun β' => G β' x - G β x) =O[𝓝 β] fun β' => β' - β}) r
    (fun n X m π hm => ?_) (hF.mono fun θ ⟨n, X, h1, h2⟩ => ⟨n, X, by simp, h1, h2⟩)
  · filter_upwards [h] with θ hθ β heq
    obtain ⟨x, -, hx⟩ := hθ β
    exact ⟨x, fun hO => hx hO (congrFun heq x)⟩
  · refine volume_image_eq_zero_of_isLittleO (hr.trans_le hm) fun β hβ => ?_
    have h1 : (fun β' => (fun i => G β' (X i)) - fun i => G β (X i)) =O[𝓝 β]
        fun β' => ‖β' - β‖ :=
      isBigO_pi.2 fun i => (Set.mem_iInter.1 hβ i : _ =O[𝓝 β] _).norm_right
    refine (IsBigO.trans_isLittleO ?_ (h1.trans_isLittleO
      (isLittleO_norm_rpow_div_ll β (hr.trans_le hm)))).mono nhdsWithin_le_nhds
    simp only [← map_sub]
    exact π.isBigO_comp _ _

/-! ### The networks of the paper -/

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

/-- **The two sentences for one network,** where `r` is a number, in the applications its functional
dimension at almost all weights, and `G β`, `β ∈ ℝ^q` with `q < r`, are functions of the same
inputs.
(1) If `ℝ^q` is, for every input `x`, a union of countably many sets of any shape on each of which
`G β x` is locally Lipschitz in `β`, then for almost all weights `θ` no `β` has `G β = F_θ`.
(2) With no condition on `G`: for almost all weights `θ`, at every `β` with `G β = F_θ` the quotient
`‖G β' x - G β x‖ / ‖β' - β‖` is unbounded as `β'` tends to `β`, for some input `x`
(for `q = 0`: no `β` has `G β = F_θ`). -/
def MissesModels (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (μ : Measure (Params A dIn dOut))
    (r : ℕ) : Prop :=
  (∀ q < r, ∀ (G : (Fin q → ℝ) → Matrix T dIn ℝ → Matrix T dOut ℝ)
    (V : Matrix T dIn ℝ → ℕ → Set (Fin q → ℝ)), (∀ x, ⋃ k, V x k = Set.univ) →
    (∀ x k, LocallyLipschitzOn (V x k) fun β => G β x) →
    ∀ᵐ θ ∂μ, ∀ β, G β ≠ eval A S θ) ∧
  ∀ q < r, ∀ G : (Fin q → ℝ) → Matrix T dIn ℝ → Matrix T dOut ℝ,
    ∀ᵐ θ ∂μ, ∀ β, G β = eval A S θ →
      ∃ x, ¬ (fun β' => G β' x - G β x) =O[𝓝 β] fun β' => β' - β

/-- **The two sentences for any real-analytic blocks,** with `r` the functional dimension at almost
all weights. -/
theorem misses_models (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    ∃ r, (∀ᵐ θ ∂μ, funDim A S θ = r) ∧ MissesModels A S μ r := by
  obtain ⟨r, hr⟩ := exists_ae_funDim_eq A S hf hχ μ
  -- a batch on which the rank of the Jacobian is the functional dimension
  have hF : ∀ᵐ θ ∂μ, ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      ContDiffAt ℝ 1 (fun θ' => fun i => eval A S θ' (X i)) θ ∧
      r ≤ Module.finrank ℝ
        (LinearMap.range (fderiv ℝ (fun θ' => fun i => eval A S θ' (X i)) θ).toLinearMap) := by
    filter_upwards [hr] with θ hθ
    obtain ⟨n, X, hX⟩ := exists_jacobianRank_eq_funDim (S := S) θ
    refine ⟨n, X, ?_, (hθ.symm.trans hX.symm).le⟩
    exact (AnalyticAt.pi fun i =>
      analyticOnNhd_eval_params A S hf hχ (X i) θ (Set.mem_univ θ)).contDiffAt
  refine ⟨r, hr, fun q hq G V hV hG => ?_, fun q hq G => ?_⟩
  · exact ae_forall_ne_of_locallyLipschitz_pieces μ (eval A S) G V hV
      (by rwa [Module.finrank_fin_fun]) hG hF
  · exact ae_forall_eq_imp_not_isBigO μ (eval A S) G (by rwa [Module.finrank_fin_fun]) hF

variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, Fintype (hid ℓ)] {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ}
  {χ : Matrix T d ℝ → Matrix T d ℝ}

/-- **The two sentences for networks of attention blocks and `tanh` or GELU blocks,
in any order,** without normalization or under pre-RMSNorm with
`ε > 0`, with any matrices `S ℓ` on the stream. -/
theorem misses_models_attentionMlp (hσ : σ = Real.tanh ∨ σ = gelu)
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε)
    (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params (Arch.attentionMlp (T := T) (d := d) sees σ χ H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∃ r, (∀ᵐ θ ∂μ, funDim (Arch.attentionMlp sees σ χ H dh hid) S θ = r) ∧
      MissesModels (Arch.attentionMlp sees σ χ H dh hid) S μ r := by
  refine misses_models _ S (fun ℓ => analyticOnNhd_f_sum
    (analyticOnNhd_f_attention sees χ H dh ℓ) ?_) ?_ μ
  · rcases hσ with rfl | rfl
    · exact analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ
    · exact analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ
  · rcases hχ with rfl | ⟨ε, hε, rfl⟩
    · exact analyticOnNhd_id
    · exact analyticOnNhd_rmsNorm hε

/-- **The two sentences for networks of attention blocks and SwiGLU or GeGLU blocks,
in any order,** without normalization or under pre-RMSNorm with
`ε > 0`, with any matrices `S ℓ` on the stream. -/
theorem misses_models_attentionGated (hσ : σ = silu ∨ σ = gelu)
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε)
    (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params (Arch.attentionGated (T := T) (d := d) sees σ χ H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∃ r, (∀ᵐ θ ∂μ, funDim (Arch.attentionGated sees σ χ H dh hid) S θ = r) ∧
      MissesModels (Arch.attentionGated sees σ χ H dh hid) S μ r := by
  refine misses_models _ S (fun ℓ => analyticOnNhd_f_sum
    (analyticOnNhd_f_attention sees χ H dh ℓ) ?_) ?_ μ
  · rcases hσ with rfl | rfl
    · exact analyticOnNhd_f_gated analyticOnNhd_silu ℓ
    · exact analyticOnNhd_f_gated analyticOnNhd_gelu ℓ
  · rcases hχ with rfl | ⟨ε, hε, rfl⟩
    · exact analyticOnNhd_id
    · exact analyticOnNhd_rmsNorm hε

/-- **The two sentences for networks of attention blocks with a position kernel (rotary embeddings)
and a bias on the scores, and `tanh` or GELU blocks,
in any order,** without normalization or under pre-RMSNorm with
`ε > 0`, with any matrices `S ℓ` on the stream. -/
theorem misses_models_attentionPosMlp (hσ : σ = Real.tanh ∨ σ = gelu)
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε)
    (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∃ r, (∀ᵐ θ ∂μ, funDim (Arch.attentionPosMlp sees σ χ H dh hid K b) S θ = r) ∧
      MissesModels (Arch.attentionPosMlp sees σ χ H dh hid K b) S μ r := by
  refine misses_models _ S (fun ℓ => analyticOnNhd_f_sum
    (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ) ?_) ?_ μ
  · rcases hσ with rfl | rfl
    · exact analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ
    · exact analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ
  · rcases hχ with rfl | ⟨ε, hε, rfl⟩
    · exact analyticOnNhd_id
    · exact analyticOnNhd_rmsNorm hε

/-- **The two sentences for networks of attention blocks with a position kernel (rotary embeddings)
and a bias on the scores, and SwiGLU or GeGLU blocks,
in any order,** without normalization or under pre-RMSNorm with
`ε > 0`, with any matrices `S ℓ` on the stream. -/
theorem misses_models_attentionPosGated (hσ : σ = silu ∨ σ = gelu)
    (hχ : χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ χ = rmsNorm ε)
    (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (S : Fin L → Matrix d d ℝ)
    (μ : Measure (Params (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∃ r, (∀ᵐ θ ∂μ, funDim (Arch.attentionPosGated sees σ χ H dh hid K b) S θ = r) ∧
      MissesModels (Arch.attentionPosGated sees σ χ H dh hid K b) S μ r := by
  refine misses_models _ S (fun ℓ => analyticOnNhd_f_sum
    (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ) ?_) ?_ μ
  · rcases hσ with rfl | rfl
    · exact analyticOnNhd_f_gated analyticOnNhd_silu ℓ
    · exact analyticOnNhd_f_gated analyticOnNhd_gelu ℓ
  · rcases hχ with rfl | ⟨ε, hε, rfl⟩
    · exact analyticOnNhd_id
    · exact analyticOnNhd_rmsNorm hε

end Skips
