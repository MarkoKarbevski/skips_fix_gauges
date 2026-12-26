import HyperLatent.Basic.Normalization
import SkipsLean.EqualRows.FreeFamily

/-!
# Free variables (Lemma 6), the general part

Paper, Appendix B.2: "When the reads of a layer grow, its attention weights and the outputs of its
hidden units approach their limits at rates that tell them apart. An identity that holds for all
inputs then holds with independent numbers in their place." **Lemma 6** (Free variables): "Let
`w_λ(u)` be the numbers of one of the groups at the scale `λ`. Let `𝓣_λ(u, w)` be linear maps on a
space of finite dimension that are polynomial in `λ` and `1/λ`, with coefficients that are analytic
in `u`, in `w` and in further variables, on which `w_λ(u)` does not depend. […] For almost all such
weights and for arbitrarily large rational numbers `λ`, the common kernel of the maps
`𝓣_λ(u, w_λ(u))`, for all `u` and all further variables, has at most the dimension of the common
kernel of all maps `𝓣_1(u, w)`, where `u`, `w` and the further variables are independent."

**The form of the lemma here** is the one that the proofs of Theorems 2, 4 and 5 use. The property
of the weights is a hypothesis (`FreeOn`, below), and it is proved at some weights of every layer
and of the gates. The scales `λ` are real numbers: arbitrarily large ones for one group, and
positive ones for several groups together. The lemma as the paper states it, for almost all weights
and with rational scales, is in `HyperLatent/Layers/FreeVariables.lean`.

The property of the numbers that the proof uses is `FreeOn N wf`: a relation
`∑_a λ^a ψ_a(h_1, …, h_m, w_λ(h_1), …, w_λ(h_m)) = 0` that holds for all states `h_i` in an open
set, all of them in `N`, and all large `λ`, holds with arbitrary numbers in the place of the
`w_λ(h_i)`. It is the property `Skips.FreeFamily` of the authors' library for all open sets of
`m`-tuples instead of the sets `B^m`, and with numbers that range over the whole space `Y`. In this
form it passes to further variables and through the maps `u ↦ χ(α u)` (`FreeOn.comp`).

* `FreeOn`, `freeOn_of_freeFamily`: the property, from the one of the library.
* `FreeOn.comp`, `FreeOn.comp_normalization`: changes of the states with further variables.
* `FreeOn.exists_finrank_le`: Lemma 6 for one group of numbers.
* `exists_scales`: the numbers of several layers, "one layer after the other".
* `FreeOn.exists_finrank_le_linearMap`, `exists_scales_linearMap`: the last two theorems for linear
  maps that are analytic at every direction. The versions for continuous linear maps follow.
-/

namespace HyperLatent

open Filter Topology Matrix
open scoped Matrix.Norms.Elementwise

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y]

/-- **The numbers `w_λ(h)` are free at the states in `N`:** a Laurent polynomial in `λ` whose
coefficients are analytic in `m` states and their numbers, and that vanishes at the numbers
`w_λ(h_i)` for all large `λ`, for all tuples of states of an open set in `N^m`, has coefficients
that vanish for these states and all numbers. -/
def FreeOn (N : Set X) (wf : ℝ → X → Y) : Prop :=
  ∀ (m : ℕ) (O : Set (Fin m → X)), IsOpen O → (∀ h ∈ O, ∀ i, h i ∈ N) →
    ∀ (S : Finset ℤ) (ψ : ℤ → (Fin m → X) × (Fin m → Y) → ℝ),
      (∀ a ∈ S, AnalyticOnNhd ℝ (ψ a) (O ×ˢ Set.univ)) →
      (∀ h ∈ O, ∀ᶠ lam : ℝ in atTop, ∑ a ∈ S, lam ^ a * ψ a (h, fun i => wf lam (h i)) = 0) →
      ∀ a ∈ S, ∀ p ∈ O ×ˢ (Set.univ : Set (Fin m → Y)), ψ a p = 0

/-- Fewer states. -/
theorem FreeOn.mono {N N' : Set X} {wf : ℝ → X → Y} (h : FreeOn N wf) (hN : N' ⊆ N) :
    FreeOn N' wf :=
  fun m O hO hON => h m O hO fun x hx i => hN (hON x hx i)

/-- Helper: near every tuple of states there are tuples with different entries: along
`h + t (0, x, 2x, …)`, with `x ≠ 0`, two entries agree for at most one `t`. -/
private theorem eventually_injective_free {m : ℕ} (h : Fin m → X) {x : X} (hx : x ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, Function.Injective fun i : Fin m => h i + (t * (i : ℝ)) • x := by
  have h1 : ∀ i j : Fin m, i ≠ j →
      ∀ᶠ t : ℝ in 𝓝[≠] 0, h i + (t * (i : ℝ)) • x ≠ h j + (t * (j : ℝ)) • x := by
    intro i j hij
    refine nhdsNE_le_cofinite (0 : ℝ) (Set.Subsingleton.finite fun t ht s hs => ?_)
    have e1 : h i + (t * (i : ℝ)) • x = h j + (t * (j : ℝ)) • x := not_not.1 ht
    have e2 : h i + (s * (i : ℝ)) • x = h j + (s * (j : ℝ)) • x := not_not.1 hs
    -- the difference of the two relations is `(t - s) (i - j) x = 0`
    have e3 : ((t - s) * ((i : ℝ) - (j : ℝ))) • x = 0 := by
      have e4 : ((t - s) * ((i : ℝ) - (j : ℝ))) • x
          = (h i + (t * (i : ℝ)) • x - (h j + (t * (j : ℝ)) • x))
            - (h i + (s * (i : ℝ)) • x - (h j + (s * (j : ℝ)) • x)) := by
        module
      rw [e4, e1, e2, sub_self, sub_self, sub_self]
    have e5 : (i : ℝ) - (j : ℝ) ≠ 0 :=
      sub_ne_zero.2 fun e => hij (Fin.ext (Nat.cast_injective e))
    have e6 := (smul_eq_zero.1 e3).resolve_right hx
    exact sub_eq_zero.1 ((mul_eq_zero.1 e6).resolve_right e5)
  have h2 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i j : Fin m, i ≠ j →
      h i + (t * (i : ℝ)) • x ≠ h j + (t * (j : ℝ)) • x :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_imp_distrib_left.2 (h1 i j)
  exact h2.mono fun t ht i j e => by_contra fun hij => ht i j hij e

omit [NormedSpace ℝ X] in
/-- Helper: different states of an open set of tuples have disjoint open neighbourhoods whose
product lies in the set. -/
private theorem exists_disjoint_nhds_free {m : ℕ} {O : Set (Fin m → X)} (hO : IsOpen O)
    {h : Fin m → X} (hh : h ∈ O) (hinj : Function.Injective h) :
    ∃ B : Fin m → Set X, (∀ i, IsOpen (B i)) ∧ (∀ i, h i ∈ B i) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ ∀ k : Fin m → X, (∀ i, k i ∈ B i) → k ∈ O := by
  obtain ⟨V, hV, hdis⟩ := (Set.finite_range h).t2_separation
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO h hh
  refine ⟨fun i => V (h i) ∩ Metric.ball (h i) ε, fun i => (hV _).2.inter Metric.isOpen_ball,
    fun i => ⟨(hV _).1, Metric.mem_ball_self hε⟩, fun i j hij => ?_, fun k hk => hball ?_⟩
  · exact (hdis (Set.mem_range_self i) (Set.mem_range_self j) fun e => hij (hinj e)).mono
      Set.inter_subset_left Set.inter_subset_left
  · exact (dist_pi_lt_iff hε).2 fun i => (hk i).2

/-- Helper: the conclusion of `freeOn_of_freeFamily` at a tuple of different states. -/
private theorem eq_zero_of_injective_free {N : Set X} {W : Set Y} {wf : ℝ → X → Y}
    (hW : IsOpen W) (hWne : W.Nonempty)
    (h : ∀ B : Set X, IsOpen B → B ⊆ N → Skips.FreeFamily B W wf) {m : ℕ}
    {O : Set (Fin m → X)} (hO : IsOpen O) (hON : ∀ h ∈ O, ∀ i, h i ∈ N) {S : Finset ℤ}
    {ψ : ℤ → (Fin m → X) × (Fin m → Y) → ℝ}
    (hψ : ∀ a ∈ S, AnalyticOnNhd ℝ (ψ a) (O ×ˢ Set.univ))
    (hz : ∀ h ∈ O, ∀ᶠ lam : ℝ in atTop,
      ∑ a ∈ S, lam ^ a * ψ a (h, fun i => wf lam (h i)) = 0) {a : ℤ} (ha : a ∈ S)
    {x : Fin m → X} (hx : x ∈ O) (hinj : Function.Injective x) (y : Fin m → Y) :
    ψ a (x, y) = 0 := by
  classical
  obtain ⟨B, hBo, hxB, hdis, hBO⟩ := exists_disjoint_nhds_free hO hx hinj
  have hBN : (⋃ i, B i) ⊆ N := Set.iUnion_subset fun i z hz' => by
    have h1 := hON _ (hBO (Function.update x i z) fun j => by
      by_cases hj : j = i
      · subst hj; rwa [Function.update_self]
      · rw [Function.update_of_ne hj]; exact hxB j) i
    rwa [Function.update_self] at h1
  have hF := h _ (isOpen_iUnion hBo) hBN
  -- `ψ̃ = ψ` where the state `i` lies in `B i` for all `i`, and `0` elsewhere
  let ψ' : ℤ → (Fin m → X × Y) → ℝ := fun b p =>
    if ∀ i, (p i).1 ∈ B i then ψ b (fun i => (p i).1, fun i => (p i).2) else 0
  have hst : ∀ i, Continuous fun p : Fin m → X × Y => (p i).1 :=
    fun i => continuous_fst.comp (continuous_apply i)
  let l : (Fin m → X × Y) →L[ℝ] (Fin m → X) × (Fin m → Y) :=
    (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.fst ℝ X Y).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => X × Y) i)).prod
    (ContinuousLinearMap.pi fun i => (ContinuousLinearMap.snd ℝ X Y).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => X × Y) i))
  have hψ' : ∀ b ∈ S, AnalyticOnNhd ℝ (ψ' b) {p | ∀ i, p i ∈ (⋃ i, B i) ×ˢ W} := by
    intro b hb p hp
    by_cases hpB : ∀ i, (p i).1 ∈ B i
    · -- near `p` every state `i` lies in `B i`
      have h1 : AnalyticAt ℝ (fun q => ψ b (l q)) p :=
        (hψ b hb (l p) ⟨hBO _ hpB, trivial⟩).comp_of_eq (l.analyticAt p) rfl
      refine h1.congr ?_
      have h2 : ∀ᶠ q in 𝓝 p, ∀ i, (q i).1 ∈ B i := eventually_all.2 fun i =>
        (hst i).continuousAt.eventually_mem ((hBo i).mem_nhds (hpB i))
      filter_upwards [h2] with q hq
      show _ = if ∀ i, (q i).1 ∈ B i then _ else _
      rw [ite_eq_left hq]
      rfl
    · -- near `p` some state `i` lies in another set `B j`
      obtain ⟨i, hi⟩ := not_forall.1 hpB
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hp i).1
      have hij : i ≠ j := fun e => hi (e ▸ hj)
      refine (analyticAt_const (v := (0 : ℝ))).congr ?_
      filter_upwards [(hst i).continuousAt.eventually_mem ((hBo j).mem_nhds hj)] with q hq
      show _ = if ∀ i, (q i).1 ∈ B i then _ else _
      rw [ite_eq_right fun hall => Set.disjoint_left.1 (hdis i j hij) (hall i) hq]
  have hz' : ∀ k : Fin m → X, (∀ i, k i ∈ ⋃ i, B i) → ∀ᶠ lam : ℝ in atTop,
      ∑ b ∈ S, lam ^ b * ψ' b (fun i => (k i, wf lam (k i))) = 0 := by
    intro k _
    by_cases hkB : ∀ i, k i ∈ B i
    · filter_upwards [hz k (hBO k hkB)] with lam hl
      refine (Finset.sum_congr rfl fun b _ => ?_).trans hl
      show lam ^ b * (if ∀ i, k i ∈ B i then _ else _) = _
      rw [ite_eq_left hkB]
    · refine Eventually.of_forall fun lam => Finset.sum_eq_zero fun b _ => ?_
      show lam ^ b * (if ∀ i, k i ∈ B i then _ else _) = _
      rw [ite_eq_right hkB, mul_zero]
  -- so `ψ a (x, w) = 0` for `w ∈ W^m`
  have h3 : ∀ w : Fin m → Y, (∀ i, w i ∈ W) → ψ a (x, w) = 0 := by
    intro w hw
    have h4 := hF.free m S ψ' hψ' hz' a ha (fun i => (x i, w i))
      fun i => ⟨Set.mem_iUnion.2 ⟨i, hxB i⟩, hw i⟩
    have h5 : ψ' a (fun i => (x i, w i)) = ψ a (x, w) := ite_eq_left hxB
    rw [← h5, h4]
  -- and by analyticity for all numbers
  have h6 : AnalyticOnNhd ℝ (fun w : Fin m → Y => ψ a (x, w)) Set.univ := fun w _ =>
    (hψ a ha (x, w) ⟨hx, trivial⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨w₀, hw₀⟩ := hWne
  have h7 : (fun w : Fin m → Y => ψ a (x, w)) =ᶠ[𝓝 fun _ => w₀] 0 := by
    have h8 : ∀ᶠ w : Fin m → Y in 𝓝 fun _ => w₀, ∀ i, w i ∈ W := eventually_all.2 fun i =>
      (continuous_apply i).continuousAt.eventually_mem (hW.mem_nhds hw₀)
    filter_upwards [h8] with w hw using h3 w hw
  exact h6.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) h7 (Set.mem_univ y)

/-- **From the authors' library:** if the numbers are a free family on `B × W` for every open set
`B` of states in `N` and one nonempty open set `W` of numbers, they are free at the states in `N`.
The states of a tuple are different for a dense set of tuples and then have disjoint neighbourhoods,
and the numbers range over the whole space by analyticity. -/
theorem freeOn_of_freeFamily [Nontrivial X] {N : Set X} {W : Set Y} {wf : ℝ → X → Y}
    (hW : IsOpen W) (hWne : W.Nonempty)
    (h : ∀ B : Set X, IsOpen B → B ⊆ N → Skips.FreeFamily B W wf) : FreeOn N wf := by
  rintro m O hO hON S ψ hψ hz a ha ⟨x, y⟩ hp
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  -- the tuples `x + t (0, v, 2v, …)` have different entries for small `t ≠ 0`
  let c : ℝ → Fin m → X := fun t i => x i + (t * (i : ℝ)) • v
  have hc : Continuous c := by fun_prop
  have hc0 : c 0 = x := funext fun i => by simp only [c, zero_mul, zero_smul, add_zero]
  have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ψ a (c t, y) = 0 := by
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, c t ∈ O :=
      hc.continuousAt.eventually_mem (hO.mem_nhds (hc0.symm ▸ hp.1))
    filter_upwards [eventually_injective_free x hv, h2.filter_mono nhdsWithin_le_nhds]
      with t ht1 ht2
    exact eq_zero_of_injective_free hW hWne h hO hON hψ hz ha ht2 ht1 y
  -- and `ψ a` is continuous
  have h3 : Tendsto (fun t => ψ a (c t, y)) (𝓝[≠] 0) (𝓝 (ψ a (x, y))) := by
    have h4 : Tendsto (fun t => (c t, y)) (𝓝 0) (𝓝 (x, y)) := by
      have h5 : Continuous fun t => (c t, y) := hc.prodMk continuous_const
      have h6 := h5.tendsto 0
      rwa [hc0] at h6
    exact ((hψ a ha _ hp).continuousAt.tendsto.comp h4).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (h3.congr' h1) tendsto_const_nhds

section Completion

open UniformSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Helper: the map that extends a continuous linear map from `F` to the completion of `F`. -/
private theorem exists_extend_free (F K : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K] :
    ∃ R : (F →L[ℝ] K) →L[ℝ] (Completion F →L[ℝ] K),
      (∀ f, ‖R f‖ ≤ ‖f‖) ∧ ∀ f (v : F), R f v = f v := by
  let e : F →L[ℝ] Completion F := Completion.toComplL
  have hd : DenseRange e := Completion.denseRange_coe
  have he : IsUniformInducing e := Completion.isUniformInducing_coe F
  have hnorm : ∀ f : F →L[ℝ] K, ‖f.extend e‖ ≤ 1 * ‖f‖ := fun f => by
    have h := ContinuousLinearMap.opNorm_extend_le f (e := e) (N := 1) hd fun x => by
      rw [NNReal.coe_one, one_mul]
      exact (Completion.norm_coe x).ge
    rwa [NNReal.coe_one] at h
  let R₀ : (F →L[ℝ] K) →ₗ[ℝ] (Completion F →L[ℝ] K) :=
    { toFun := fun f => f.extend e
      map_add' := fun f g => ContinuousLinearMap.extend_unique _ hd he _
        (ContinuousLinearMap.ext fun v => by
          show f.extend e (e v) + g.extend e (e v) = f v + g v
          rw [f.extend_eq hd he, g.extend_eq hd he])
      map_smul' := fun c f => ContinuousLinearMap.extend_unique _ hd he _
        (ContinuousLinearMap.ext fun v => by
          show c • f.extend e (e v) = c • f v
          rw [f.extend_eq hd he]) }
  exact ⟨R₀.mkContinuous 1 hnorm, fun f => (hnorm f).trans (one_mul _).le,
    fun f v => f.extend_eq hd he v⟩

/-- Helper: a continuous multilinear map on `F` extends to the completion of `F`, and its norm does
not grow. -/
private theorem exists_extend_multilinear_free (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (n : ℕ) :
    ∃ R : (F [×n]→L[ℝ] ℝ) →L[ℝ] (Completion F [×n]→L[ℝ] ℝ),
      (∀ q, ‖R q‖ ≤ ‖q‖) ∧ ∀ q (v : Fin n → F), R q (fun i => (v i : Completion F)) = q v := by
  induction n with
  | zero =>
    refine ⟨((continuousMultilinearCurryFin0 ℝ F ℝ).trans
      (continuousMultilinearCurryFin0 ℝ (Completion F) ℝ).symm : _ →L[ℝ] _), fun q => ?_,
      fun q v => ?_⟩
    · exact (LinearIsometryEquiv.norm_map _ q).le
    · show q 0 = q v
      exact congrArg q (Subsingleton.elim _ _)
  | succ n ih =>
    have : SequentialSpace (Fin n → Completion F) := inferInstance
    have : CompleteSpace (Completion F [×n]→L[ℝ] ℝ) :=
      ContinuousMultilinearMap.instCompleteSpace (𝕜 := ℝ) (E := fun _ : Fin n => Completion F)
    -- the first variable is extended after the others
    obtain ⟨R, hR, hRv⟩ := ih
    obtain ⟨R₁, hR₁, hR₁v⟩ := exists_extend_free F (Completion F [×n]→L[ℝ] ℝ)
    let a := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => F) ℝ
    let b := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Completion F) ℝ
    refine ⟨(b.symm : _ →L[ℝ] _).comp (R₁.comp ((ContinuousLinearMap.compL ℝ F _ _ R).comp
      (a : _ →L[ℝ] _))), fun q => ?_, fun q v => ?_⟩
    · show ‖b.symm (R₁ (R.comp (a q)))‖ ≤ ‖q‖
      rw [LinearIsometryEquiv.norm_map]
      refine (hR₁ _).trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
      refine (hR _).trans (((a q).le_opNorm v).trans ?_)
      rw [LinearIsometryEquiv.norm_map]
    · show R₁ (R.comp (a q)) (v 0 : Completion F) (fun i => (v i.succ : Completion F)) = q v
      rw [hR₁v]
      show R (a q (v 0)) (fun i => (v i.succ : Completion F)) = q v
      rw [hRv]
      show q (Fin.cons (v 0) fun i => v i.succ) = q v
      exact congrArg q (Fin.cons_self_tail v)

/-- Helper: **a real function that is analytic at `G(x)`, after a map `G` that is analytic as a map
into the completion, is analytic.** -/
private theorem analyticAt_comp_completion_free {f : F → ℝ} {G : E → F} {x : E}
    (hf : AnalyticAt ℝ f (G x)) (hG : AnalyticAt ℝ (fun x => (G x : Completion F)) x) :
    AnalyticAt ℝ (fun x => f (G x)) x := by
  obtain ⟨q, r, hq⟩ := hf
  choose R hR hRv using exists_extend_multilinear_free F
  -- the power series of `f`, extended to the completion
  let q' : FormalMultilinearSeries ℝ (Completion F) ℝ := fun n => R n (q n)
  have hrad : q.radius ≤ q'.radius :=
    FormalMultilinearSeries.radius_le_of_le fun n => hR n (q n)
  have hpos : 0 < q'.radius := hq.r_pos.trans_le (hq.r_le.trans hrad)
  have h1 : AnalyticAt ℝ q'.sum ((G x : Completion F) - (G x : Completion F)) := by
    rw [sub_self]
    exact (q'.hasFPowerSeriesOnBall hpos).analyticAt
  have h2 : AnalyticAt ℝ (fun x' => q'.sum ((G x' : Completion F) - (G x : Completion F))) x :=
    h1.comp_of_eq (hG.fun_sub analyticAt_const) rfl
  refine h2.congr ?_
  -- it has the values of `f` near `G(x)`
  have hc : ContinuousAt G x :=
    (Completion.isUniformInducing_coe F).isInducing.continuousAt_iff.2 hG.continuousAt
  filter_upwards [hc.eventually_mem (Metric.eball_mem_nhds (G x) hq.r_pos)] with x' hx'
  have h3 := hq.hasSum (y := G x' - G x) (by
    rwa [Metric.mem_eball, edist_zero_right, ← eDist_eq_eNorm_sub])
  rw [add_sub_cancel] at h3
  rw [← h3.tsum_eq]
  refine tsum_congr fun n => ?_
  have h4 := hRv n (q n) fun _ => G x' - G x
  rw [← h4]
  simp only [Completion.coe_sub]
  rfl

end Completion

/-- Helper: points `(G(x), y)`, with `G` analytic as a map into the completion. -/
private theorem analyticAt_prod_completion_free {E F G' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G']
    [NormedSpace ℝ G'] {G : E → F} {q : E × G'}
    (hG : AnalyticAt ℝ (fun x => (G x : UniformSpace.Completion F)) q.1) :
    AnalyticAt ℝ (fun q : E × G' => ((G q.1, q.2) : UniformSpace.Completion (F × G'))) q := by
  let e : F →L[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  let e' : F × G' →L[ℝ] UniformSpace.Completion (F × G') := UniformSpace.Completion.toComplL
  -- `x ↦ (x, 0)` on the completions
  let l : UniformSpace.Completion F →L[ℝ] UniformSpace.Completion (F × G') :=
    (e'.comp (ContinuousLinearMap.inl ℝ F G')).extend e
  have hl : ∀ x : F, l (e x) = e' (x, 0) := fun x =>
    ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
      (UniformSpace.Completion.isUniformInducing_coe F) x
  have h1 : AnalyticAt ℝ (fun q : E × G' => l (e (G q.1))) q :=
    (l.analyticAt _).comp_of_eq (hG.comp_of_eq analyticAt_fst rfl) rfl
  have h2 : AnalyticAt ℝ (fun q : E × G' => e' (0, q.2)) q :=
    ((e'.comp (ContinuousLinearMap.inr ℝ F G')).analyticAt _).comp_of_eq analyticAt_snd rfl
  refine (h1.fun_add h2).congr (Eventually.of_forall fun q => ?_)
  show l (e (G q.1)) + e' (0, q.2) = e' (G q.1, q.2)
  rw [hl, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- **A change of the states with further variables:** let `ρ(x, z)` be a state of `N` for `(x, z)`
in the set `U`, and let `x ↦ ρ(x, z)` have a local inverse that is analytic, for fixed `z`. If the
numbers `w_λ` are free at the states in `N`, the numbers `w_λ(ρ(x, z))` are free at the points
`(x, z)` of `U`. -/
theorem FreeOn.comp {X' Z : Type*} [NormedAddCommGroup X'] [NormedSpace ℝ X']
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {N : Set X} {wf : ℝ → X → Y} (h : FreeOn N wf)
    {U : Set (X' × Z)} (ρ : X' × Z → X) (hρ : ∀ p ∈ U, ρ p ∈ N)
    (hσ : ∀ p ∈ U, ∃ σ : X → X', AnalyticAt ℝ σ (ρ p) ∧ σ (ρ p) = p.1
      ∧ ∀ᶠ x in 𝓝 (ρ p), ρ (σ x, p.2) = x) :
    FreeOn U fun lam p => wf lam (ρ p) := by
  rintro m O hO hOU S ψ hψ hz a ha ⟨p, y⟩ hp
  choose! σ hσa hσ1 hσ2 using hσ
  have hpU : ∀ i, p i ∈ U := hOU p hp.1
  -- the points `(σ_i(x_i), z_i)` for states `x_i` near `ρ(p_i)`
  let G : (Fin m → X) → Fin m → X' × Z := fun x i => (σ (p i) (x i), (p i).2)
  let x₀ : Fin m → X := fun i => ρ (p i)
  have hG0 : G x₀ = p := funext fun i => Prod.ext (hσ1 _ (hpU i)) rfl
  have hGa : AnalyticAt ℝ G x₀ := by
    refine AnalyticAt.pi fun i => AnalyticAt.prod ?_ analyticAt_const
    exact (hσa _ (hpU i)).comp_of_eq
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => X) i).analyticAt x₀) rfl
  -- `X'` and `Z` need not be complete, so `G` is analytic near `x₀` as a map into the completion
  let e : (Fin m → X' × Z) →L[ℝ] UniformSpace.Completion (Fin m → X' × Z) :=
    UniformSpace.Completion.toComplL
  have hGe : AnalyticAt ℝ (fun x => (G x : UniformSpace.Completion (Fin m → X' × Z))) x₀ :=
    (e.analyticAt _).comp_of_eq hGa rfl
  -- there these points lie in `O` and have the states `x_i`
  let D : Set (Fin m → X) :=
    {x | AnalyticAt ℝ (fun x => (G x : UniformSpace.Completion (Fin m → X' × Z))) x ∧ G x ∈ O ∧
      ∀ i, ρ (G x i) = x i}
  have hD : D ∈ 𝓝 x₀ := by
    have h1 : ∀ᶠ x in 𝓝 x₀, G x ∈ O :=
      hGa.continuousAt.eventually_mem (hO.mem_nhds (hG0.symm ▸ hp.1))
    have h2 : ∀ᶠ x in 𝓝 x₀, ∀ i, ρ (G x i) = x i := eventually_all.2 fun i =>
      ((continuous_apply (A := fun _ : Fin m => X) i).tendsto x₀).eventually
        (p := fun v => ρ (σ (p i) v, (p i).2) = v) (hσ2 _ (hpU i))
    exact hGe.eventually_analyticAt.and (h1.and h2)
  have h3 := h m (interior D) isOpen_interior
    (fun x hx i => by
      have h4 := interior_subset hx
      rw [← h4.2.2 i]
      exact hρ _ (hOU _ h4.2.1 i))
    S (fun b q => ψ b (G q.1, q.2)) (fun b hb q hq => ?_) (fun x hx => ?_) a ha (x₀, y)
    ⟨mem_interior_iff_mem_nhds.2 hD, trivial⟩
  · have h5 : ψ a (G x₀, y) = 0 := h3
    rwa [hG0] at h5
  · have h4 := interior_subset hq.1
    exact analyticAt_comp_completion_free (G := fun q : (Fin m → X) × (Fin m → Y) => (G q.1, q.2))
      (hψ b hb (G q.1, q.2) ⟨h4.2.1, trivial⟩) (analyticAt_prod_completion_free h4.1)
  · have h4 := interior_subset hx
    have h5 := hz (G x) h4.2.1
    simp only [h4.2.2] at h5
    exact h5

/-- The rows `α_t u_t` of the state `u` multiplied by the numbers `α`. -/
def scaleRows {T d : Type*} (α : T → ℝ) (u : Matrix T d ℝ) : Matrix T d ℝ :=
  Matrix.of fun t => α t • u t

section Chart

variable {T d : Type*} [Fintype d]

/-- Helper: the inverse of `N_ε`: the row `n_t` goes to `√(ε / (1 - ‖n_t‖² / d)) n_t`. -/
private noncomputable def invRMS_free (ε : ℝ) (n : Matrix T d ℝ) : Matrix T d ℝ :=
  Matrix.of fun t => Real.sqrt (ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) • n t

/-- Helper: `‖c v‖² / d = c² ‖v‖² / d`. -/
private theorem dot_smul_div_free (c : ℝ) (v : d → ℝ) :
    (c • v) ⬝ᵥ (c • v) / (Fintype.card d : ℝ) = c ^ 2 * (v ⬝ᵥ v / (Fintype.card d : ℝ)) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Helper: `‖v‖² / d ≥ 0`. -/
private theorem dot_div_nonneg_free (v : d → ℝ) : 0 ≤ v ⬝ᵥ v / (Fintype.card d : ℝ) :=
  div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) (Nat.cast_nonneg _)

/-- Helper: every row of `N_ε(h)` has `1 - ‖n_t‖² / d = ε / (‖h_t‖² / d + ε)`. -/
private theorem one_sub_rmsNorm_free {ε : ℝ} (hε : 0 < ε) (h : Matrix T d ℝ) (t : T) :
    1 - Skips.rmsNorm ε h t ⬝ᵥ Skips.rmsNorm ε h t / (Fintype.card d : ℝ)
      = ε / (h t ⬝ᵥ h t / (Fintype.card d : ℝ) + ε) := by
  have h0 := dot_div_nonneg_free (h t)
  have h1 : 0 < h t ⬝ᵥ h t / (Fintype.card d : ℝ) + ε := by linarith
  show 1 - Skips.rmsRow ε (h t) ⬝ᵥ Skips.rmsRow ε (h t) / (Fintype.card d : ℝ) = _
  unfold Skips.rmsRow
  rw [dot_smul_div_free, inv_pow, Real.sq_sqrt h1.le, eq_div_iff h1.ne', sub_mul, mul_right_comm,
    inv_mul_cancel₀ h1.ne']
  ring

/-- Helper: every row of `N_ε(h)` has `‖n_t‖² / d < 1`. -/
private theorem dot_rmsNorm_lt_free {ε : ℝ} (hε : 0 < ε) (h : Matrix T d ℝ) (t : T) :
    Skips.rmsNorm ε h t ⬝ᵥ Skips.rmsNorm ε h t / (Fintype.card d : ℝ) < 1 := by
  have h1 := one_sub_rmsNorm_free hε h t
  have h2 := dot_div_nonneg_free (h t)
  have h3 : 0 < ε / (h t ⬝ᵥ h t / (Fintype.card d : ℝ) + ε) := div_pos hε (by linarith)
  linarith

/-- Helper: the inverse, applied to `N_ε(h)`, gives `h`. -/
private theorem invRMS_rmsNorm_free {ε : ℝ} (hε : 0 < ε) (h : Matrix T d ℝ) :
    invRMS_free ε (Skips.rmsNorm ε h) = h := by
  funext t
  have h1 : 0 < h t ⬝ᵥ h t / (Fintype.card d : ℝ) + ε := by
    have := dot_div_nonneg_free (h t); linarith
  show Real.sqrt (ε / (1 - Skips.rmsNorm ε h t ⬝ᵥ Skips.rmsNorm ε h t / (Fintype.card d : ℝ)))
    • Skips.rmsRow ε (h t) = h t
  rw [one_sub_rmsNorm_free hε, div_div_cancel₀ hε.ne', Skips.rmsRow, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h1).ne', one_smul]

/-- Helper: `N_ε` of the inverse at `n` is `n`, if every row of `n` has `‖n_t‖² / d < 1`. -/
private theorem rmsNorm_invRMS_free {ε : ℝ} (hε : 0 < ε) (n : Matrix T d ℝ)
    (hn : ∀ t, n t ⬝ᵥ n t / (Fintype.card d : ℝ) < 1) :
    Skips.rmsNorm ε (invRMS_free ε n) = n := by
  funext t
  have h1 : 0 < 1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ) := by linarith [hn t]
  have h2 : 0 < ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ)) := div_pos hε h1
  show Skips.rmsRow ε (Real.sqrt (ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) • n t) = n t
  -- the number under the root is the square of the factor
  have h3 : ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ)) * (n t ⬝ᵥ n t / (Fintype.card d : ℝ)) + ε
      = ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ)) := by
    generalize n t ⬝ᵥ n t / (Fintype.card d : ℝ) = a at h1
    field_simp
    ring
  rw [Skips.rmsRow, dot_smul_div_free, Real.sq_sqrt h2.le, h3, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.2 h2).ne', one_smul]

variable [Fintype T]

/-- Helper: the entries of a matrix are analytic. -/
private theorem analyticAt_entry_free (n : Matrix T d ℝ) (t : T) (i : d) :
    AnalyticAt ℝ (fun n : Matrix T d ℝ => n t i) n :=
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℝ) (z := n)) t) i

/-- Helper: `n ↦ ‖n_t‖² / d` is a polynomial. -/
private theorem analyticAt_dot_free (n : Matrix T d ℝ) (t : T) :
    AnalyticAt ℝ (fun n : Matrix T d ℝ => n t ⬝ᵥ n t / (Fintype.card d : ℝ)) n := by
  show AnalyticAt ℝ
    (fun n : Matrix T d ℝ => (∑ i, n t i * n t i) / (Fintype.card d : ℝ)) n
  exact (Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticAt_entry_free n t i).fun_mul (analyticAt_entry_free n t i)).div_const

/-- Helper: `√` is analytic at a positive number. -/
private theorem analyticAt_sqrt_free {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h : AnalyticAt ℝ (Real.exp ∘ fun y => Real.log y * (1 / 2)) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp
  refine h.congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  show Real.exp (Real.log y * (1 / 2)) = Real.sqrt y
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]

/-- Helper: the inverse of `N_ε` is analytic where every row has `‖n_t‖² / d < 1`. -/
private theorem analyticAt_invRMS_free {ε : ℝ} (hε : 0 < ε) {n : Matrix T d ℝ}
    (hn : ∀ t, n t ⬝ᵥ n t / (Fintype.card d : ℝ) < 1) :
    AnalyticAt ℝ (invRMS_free (T := T) (d := d) ε) n := by
  show AnalyticAt ℝ (fun n : Matrix T d ℝ => fun t i =>
    Real.sqrt (ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) * n t i) n
  refine AnalyticAt.pi fun t => AnalyticAt.pi fun i => ?_
  have h1 : 0 < 1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ) := by linarith [hn t]
  have h2 : AnalyticAt ℝ
      (fun n : Matrix T d ℝ => ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) n :=
    analyticAt_const.fun_div (analyticAt_const.fun_sub (analyticAt_dot_free n t)) h1.ne'
  have h3 := (analyticAt_sqrt_free (div_pos hε h1)).comp (f := fun n : Matrix T d ℝ =>
    ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) h2
  exact h3.mul (analyticAt_entry_free n t i)

/-- Helper: `v ↦ α v`, with one factor for every row, is analytic. -/
private theorem analyticAt_scaleRows_free (α : T → ℝ) (n : Matrix T d ℝ) :
    AnalyticAt ℝ (scaleRows (d := d) α) n := by
  show AnalyticAt ℝ (fun n : Matrix T d ℝ => fun t i => α t * n t i) n
  exact AnalyticAt.pi fun t => AnalyticAt.pi fun i =>
    analyticAt_const.fun_mul (analyticAt_entry_free n t i)

omit [Fintype d] [Fintype T] in
/-- Helper: the factors `α_t` and `1 / α_t` cancel. -/
private theorem scaleRows_inv_free {α β : T → ℝ} (h : ∀ t, α t * β t = 1) (u : Matrix T d ℝ) :
    scaleRows α (scaleRows β u) = u := by
  funext t
  show α t • β t • u t = u t
  rw [smul_smul, h, one_smul]

/-- Helper: **the local inverse of a normalization:** near a value `χ(h)` there is an analytic map
`M` with `M(χ(h)) = h` and `χ(M(v)) = v`. -/
private theorem exists_inverse_normalization_free {χ : Normalization} (hχ : χ.Pos)
    (h : Matrix T d ℝ) : ∃ M : Matrix T d ℝ → Matrix T d ℝ, AnalyticAt ℝ M (χ.map h) ∧
      M (χ.map h) = h ∧ ∀ᶠ v in 𝓝 (χ.map h), χ.map (M v) = v := by
  cases χ with
  | none => exact ⟨id, analyticAt_id, rfl, Eventually.of_forall fun v => rfl⟩
  | rms ε =>
    have hε : 0 < ε := hχ
    refine ⟨invRMS_free ε, analyticAt_invRMS_free hε (dot_rmsNorm_lt_free hε h),
      invRMS_rmsNorm_free hε h, ?_⟩
    have h1 : ∀ᶠ v in 𝓝 (Skips.rmsNorm ε h), ∀ t, v t ⬝ᵥ v t / (Fintype.card d : ℝ) < 1 :=
      eventually_all.2 fun t => (analyticAt_dot_free (Skips.rmsNorm ε h) t).continuousAt
        |>.eventually_lt continuousAt_const (dot_rmsNorm_lt_free hε h t)
    exact h1.mono fun v hv => rmsNorm_invRMS_free hε v hv

end Chart

/-- **The states `χ(α u)` that the layers read,** with a normalization `χ` (`ε > 0` for RMSNorm) and
positive factors `α_t` of the rows as further variables: the numbers of a layer that are free at the
states in `N` are free in `(u, α)`. -/
theorem FreeOn.comp_normalization {T d : Type*} [Fintype T] [Fintype d] {χ : Normalization}
    (hχ : χ.Pos) {N : Set (Matrix T d ℝ)} {wf : ℝ → Matrix T d ℝ → Y} (h : FreeOn N wf) :
    FreeOn {p : Matrix T d ℝ × (T → ℝ) | (∀ t, 0 < p.2 t) ∧ χ.map (scaleRows p.2 p.1) ∈ N}
      fun lam p => wf lam (χ.map (scaleRows p.2 p.1)) := by
  refine h.comp (fun p => χ.map (scaleRows p.2 p.1)) (fun p hp => hp.2) fun p hp => ?_
  have hα : ∀ t, p.2 t ≠ 0 := fun t => (hp.1 t).ne'
  -- the local inverse is `v ↦ α⁻¹ M(v)`, with the local inverse `M` of the normalization
  obtain ⟨M, hMa, hM1, hM2⟩ := exists_inverse_normalization_free hχ (scaleRows p.2 p.1)
  refine ⟨fun v => scaleRows (fun t => (p.2 t)⁻¹) (M v),
    (analyticAt_scaleRows_free _ _).comp_of_eq hMa rfl, ?_, hM2.mono fun v hv => ?_⟩
  · show scaleRows _ (M (χ.map (scaleRows p.2 p.1))) = p.1
    rw [hM1]
    exact scaleRows_inv_free (fun t => inv_mul_cancel₀ (hα t)) p.1
  · show χ.map (scaleRows p.2 (scaleRows _ (M v))) = v
    rw [scaleRows_inv_free (fun t => mul_inv_cancel₀ (hα t)), hv]

/-! ### Laurent polynomials in `λ` with analytic coefficients

Copied from `SkipsLean/EqualRows/FreeFamily.lean`, where they are private. -/

/-- Helper: `f(λ, p) = ∑_a λ^a ψ_a(p)` for `λ > 0` and `p ∈ D`, with `ψ_a` analytic on `D`. -/
private def IsLaurent_free {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : Set Z)
    (f : ℝ → Z → ℝ) : Prop :=
  ∃ (S : Finset ℤ) (ψ : ℤ → Z → ℝ), (∀ a ∈ S, AnalyticOnNhd ℝ (ψ a) D) ∧
    ∀ lam : ℝ, 0 < lam → ∀ p ∈ D, f lam p = ∑ a ∈ S, lam ^ a * ψ a p

section Laurent

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : Set Z}

/-- Helper: constants. -/
private theorem isLaurent_const_free (c : ℝ) : IsLaurent_free D fun _ _ => c :=
  ⟨{0}, fun _ _ => c, fun _ _ => analyticOnNhd_const, fun lam _ p _ => by simp⟩

/-- Helper: sums of two Laurent polynomials. -/
private theorem IsLaurent_free.add {f g : ℝ → Z → ℝ} (hf : IsLaurent_free D f)
    (hg : IsLaurent_free D g) : IsLaurent_free D fun lam p => f lam p + g lam p := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  refine ⟨S ∪ S', fun a p => (if a ∈ S then ψ a p else 0) + (if a ∈ S' then ψ' a p else 0),
    fun a _ => AnalyticOnNhd.add ?_ ?_, fun lam hl p hp => ?_⟩
  · by_cases ha : a ∈ S
    · simpa only [ha, ite_true] using hψ a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · by_cases ha : a ∈ S'
    · simpa only [ha, ite_true] using hψ' a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · beta_reduce
    rw [ef lam hl p hp, eg lam hl p hp]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

/-- Helper: products of two Laurent polynomials. -/
private theorem IsLaurent_free.mul {f g : ℝ → Z → ℝ} (hf : IsLaurent_free D f)
    (hg : IsLaurent_free D g) : IsLaurent_free D fun lam p => f lam p * g lam p := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  -- the coefficient of `λ^c` is the sum of the products over the pairs `(a, b)` with `a + b = c`
  refine ⟨(S ×ˢ S').image fun q => q.1 + q.2,
    fun c p => ∑ q ∈ (S ×ˢ S').filter fun q => q.1 + q.2 = c, ψ q.1 p * ψ' q.2 p,
    fun c _ => Finset.analyticOnNhd_fun_sum _ fun q hq => ?_, fun lam hl p hp => ?_⟩
  · have h1 := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
    exact (hψ _ h1.1).mul (hψ' _ h1.2)
  · beta_reduce
    rw [ef lam hl p hp, eg lam hl p hp, Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to (g := fun q : ℤ × ℤ => q.1 + q.2)
        (t := (S ×ˢ S').image fun q => q.1 + q.2) fun q hq => Finset.mem_image_of_mem _ hq]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← (Finset.mem_filter.1 hq).2, zpow_add₀ hl.ne']
    ring

/-- Helper: finite sums of Laurent polynomials. -/
private theorem isLaurent_sum_free {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLaurent_free D (f i)) : IsLaurent_free D fun lam p => ∑ i ∈ s, f i lam p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_const_free (D := D) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: finite products of Laurent polynomials. -/
private theorem isLaurent_prod_free {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLaurent_free D (f i)) : IsLaurent_free D fun lam p => ∏ i ∈ s, f i lam p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_const_free (D := D) 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: the determinant of a matrix of Laurent polynomials. -/
private theorem isLaurent_det_free {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Z → Matrix n n ℝ} (hM : ∀ i j, IsLaurent_free D fun lam p => M lam p i j) :
    IsLaurent_free D fun lam p => (M lam p).det := by
  simp only [Matrix.det_apply']
  exact isLaurent_sum_free _ fun σ _ => (isLaurent_const_free _).mul
    (isLaurent_prod_free _ fun i _ => hM (σ i) i)

end Laurent

/-- Helper: in a finite-dimensional space, finitely many submodules of a family have the same
intersection as the whole family. -/
private theorem exists_finset_iInf_eq_free {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (N : ι → Submodule ℝ V) :
    ∃ s : Finset ι, ⨅ i ∈ s, N i = ⨅ i, N i := by
  classical
  -- a finite intersection that is minimal among the finite intersections
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := WellFounded.has_min
    (wellFounded_lt (α := Submodule ℝ V)) (Set.range fun s : Finset ι => ⨅ i ∈ s, N i)
    ⟨_, ∅, rfl⟩
  refine ⟨s, le_antisymm (le_iInf fun i => ?_) (le_iInf₂ fun i _ => iInf_le N i)⟩
  have h1 : (⨅ j ∈ insert i s, N j) ≤ ⨅ j ∈ s, N j :=
    le_iInf₂ fun j hj => iInf₂_le j (Finset.mem_insert_of_mem hj)
  have h2 : (⨅ j ∈ insert i s, N j) = ⨅ j ∈ s, N j := by
    by_contra hne
    exact hs _ ⟨insert i s, rfl⟩ (lt_of_le_of_ne h1 hne)
  exact h2.ge.trans (iInf₂_le i (Finset.mem_insert_self i s))

/-- Helper: a subspace that meets a complement of `K` only in `0` has at most the dimension of
`K`. -/
private theorem finrank_le_of_disjoint_compl_free {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {K C N : Submodule ℝ V} (hC : IsCompl K C) (hN : N ⊓ C = ⊥) :
    Module.finrank ℝ N ≤ Module.finrank ℝ K := by
  have h1 := Submodule.finrank_add_eq_of_isCompl hC
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq N C
  have h3 := Submodule.finrank_le (N ⊔ C)
  rw [hN, finrank_bot] at h2
  omega

/-! ### Lemma 6 -/

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Helper: the dimension of a common kernel, when the maps are written in another way. -/
private theorem finrank_iInf_ker_congr_free [AddCommGroup V] [Module ℝ V] [AddCommGroup E]
    [Module ℝ E] {κ : Sort*} {f g : κ → V →ₗ[ℝ] E} (h : ∀ p, f p = g p) :
    Module.finrank ℝ (⨅ p, LinearMap.ker (f p) : Submodule ℝ V)
      = Module.finrank ℝ (⨅ p, LinearMap.ker (g p) : Submodule ℝ V) := by
  rw [funext h]

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] in
/-- Helper: the linear map of a sum of continuous linear maps. -/
private theorem toLinearMap_sum_free {κ : Type*} (s : Finset κ) (L : κ → V →L[ℝ] E) :
    (∑ a ∈ s, L a).toLinearMap = ∑ a ∈ s, (L a).toLinearMap := by
  refine LinearMap.ext fun v => ?_
  show (∑ a ∈ s, L a) v = _
  rw [_root_.sum_apply, LinearMap.sum_apply]
  rfl

/-- `FreeOn.exists_finrank_le` for linear maps that are analytic at every direction. -/
theorem FreeOn.exists_finrank_le_linearMap {B : Set X} (hB : IsOpen B) {wf : ℝ → X → Y}
    (hfree : FreeOn B wf) (S : Finset ℤ) (Φ : ℤ → X × Y → V →ₗ[ℝ] E)
    (hΦ : ∀ a ∈ S, ∀ η, AnalyticOnNhd ℝ (fun p => Φ a p η) (B ×ˢ Set.univ)) (r : ℕ)
    (hr : Module.finrank ℝ (⨅ p : (B ×ˢ (Set.univ : Set Y) : Set (X × Y)),
      LinearMap.ker (∑ a ∈ S, Φ a p) : Submodule ℝ V) ≤ r) :
    ∃ᶠ lam : ℝ in atTop, Module.finrank ℝ
      (⨅ h : B, LinearMap.ker (∑ a ∈ S, lam ^ a • Φ a (h, wf lam h)) : Submodule ℝ V) ≤ r := by
  classical
  -- `J(λ, q)`, `q` a tuple of points: the values of the maps at the points, on the complement `C`
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl
    (⨅ p : (B ×ˢ (Set.univ : Set Y) : Set (X × Y)), LinearMap.ker (∑ a ∈ S, Φ a p) :
      Submodule ℝ V)
  obtain ⟨s, hs⟩ := exists_finset_iInf_eq_free
    fun p : (B ×ˢ (Set.univ : Set Y) : Set (X × Y)) => LinearMap.ker (∑ a ∈ S, Φ a p)
  let m := s.card
  let ι : Fin m ≃ s := s.equivFin.symm
  let J : ℝ → (Fin m → X) × (Fin m → Y) → C →ₗ[ℝ] (Fin m → E) := fun lam q =>
    LinearMap.pi fun i => (∑ a ∈ S, lam ^ a • Φ a (q.1 i, q.2 i)) ∘ₗ C.subtype
  have hJ : ∀ lam q (c : C) i, J lam q c i = ∑ a ∈ S, lam ^ a • Φ a (q.1 i, q.2 i) c := by
    intro lam q c i
    show (∑ a ∈ S, lam ^ a • Φ a (q.1 i, q.2 i)) (c : V) = _
    rw [LinearMap.sum_apply]
    rfl
  -- `J` is injective at `λ = 1` and finitely many points `q₁`
  let q₁ : (Fin m → X) × (Fin m → Y) :=
    (fun i => ((ι i : (B ×ˢ (Set.univ : Set Y) : Set (X × Y))) : X × Y).1,
      fun i => ((ι i : (B ×ˢ (Set.univ : Set Y) : Set (X × Y))) : X × Y).2)
  have hq₁ : ∀ i, q₁.1 i ∈ B :=
    fun i => (ι i : (B ×ˢ (Set.univ : Set Y) : Set (X × Y))).2.1
  have hinj₁ : LinearMap.ker (J 1 q₁) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
    have h1 : (c : V) ∈ (⨅ p : (B ×ˢ (Set.univ : Set Y) : Set (X × Y)),
        LinearMap.ker (∑ a ∈ S, Φ a p) : Submodule ℝ V) := by
      rw [← hs]
      refine (Submodule.mem_iInf _).2 fun p => (Submodule.mem_iInf _).2 fun hp => ?_
      have h2 := congrFun (LinearMap.mem_ker.1 hc) (ι.symm ⟨p, hp⟩)
      have h3 : (q₁.1 (ι.symm ⟨p, hp⟩), q₁.2 (ι.symm ⟨p, hp⟩)) = (p : X × Y) := by
        show ((ι (ι.symm ⟨p, hp⟩) : (B ×ˢ (Set.univ : Set Y) : Set (X × Y))) : X × Y) = p
        rw [Equiv.apply_symm_apply]
      rw [hJ, h3] at h2
      simp only [_root_.one_zpow, one_smul] at h2
      rw [LinearMap.mem_ker, LinearMap.sum_apply]
      exact h2
    have h5 : (c : V) ∈ (⊥ : Submodule ℝ V) := by
      rw [← hC.inf_eq_bot]; exact ⟨h1, c.2⟩
    exact Subtype.ext ((Submodule.mem_bot ℝ).1 h5)
  -- with a left inverse `K`, the determinant `Δ(λ, q)` of `K ∘ J(λ, q)`
  obtain ⟨K, hK⟩ := (J 1 q₁).exists_leftInverse_of_injective hinj₁
  let b := Module.finBasis ℝ C
  let Δ : ℝ → (Fin m → X) × (Fin m → Y) → ℝ :=
    fun lam q => (LinearMap.toMatrix b b (K ∘ₗ J lam q)).det
  have hΔ₁ : Δ 1 q₁ ≠ 0 := by
    show (LinearMap.toMatrix b b (K ∘ₗ J 1 q₁)).det ≠ 0
    rw [hK, LinearMap.toMatrix_id, Matrix.det_one]
    exact one_ne_zero
  have hΔinj : ∀ lam q, Δ lam q ≠ 0 → LinearMap.ker (J lam q) = ⊥ := by
    intro lam q h
    have hdet : LinearMap.det (K ∘ₗ J lam q) ≠ 0 := by
      rw [← LinearMap.det_toMatrix b]
      exact h
    have hinj := ((Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))).1
    rw [LinearMap.coe_comp] at hinj
    exact LinearMap.ker_eq_bot.2 hinj.of_comp
  -- `Δ` is a Laurent polynomial in `λ` with analytic coefficients
  let O : Set (Fin m → X) := {h | ∀ i, h i ∈ B}
  have hO : IsOpen O := by
    have h1 : O = ⋂ i, (fun h : Fin m → X => h i) ⁻¹' B := by ext h; simp [O]
    rw [h1]
    exact isOpen_iInter_of_finite fun i => hB.preimage (continuous_apply i)
  have hΔL : IsLaurent_free (O ×ˢ (Set.univ : Set (Fin m → Y))) Δ := by
    refine isLaurent_det_free fun i j => ⟨S, fun a q => LinearMap.toContinuousLinearMap
      (b.coord i ∘ₗ K) (fun l => Φ a (q.1 l, q.2 l) (b j : V)), fun a ha => ?_,
      fun lam _ q _ => ?_⟩
    · refine (ContinuousLinearMap.analyticOnNhd _ Set.univ).comp (AnalyticOnNhd.pi fun l => ?_)
        (Set.mapsTo_univ _ _)
      intro q hq
      have h1 : AnalyticAt ℝ (fun q : (Fin m → X) × (Fin m → Y) => (q.1 l, q.2 l)) q :=
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => X) l).comp
          (ContinuousLinearMap.fst ℝ _ _)).prod
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Y) l).comp
          (ContinuousLinearMap.snd ℝ _ _))).analyticAt q
      exact (hΦ a ha (b j : V) (q.1 l, q.2 l) ⟨hq.1 l, trivial⟩).comp_of_eq h1 rfl
    · beta_reduce
      rw [LinearMap.toMatrix_apply]
      show b.coord i (K (J lam q (b j))) = ∑ a ∈ S, lam ^ a * (b.coord i ∘ₗ K) _
      have h1 : J lam q (b j) = ∑ a ∈ S, lam ^ a • fun l => Φ a (q.1 l, q.2 l) (b j : V) := by
        funext l
        rw [hJ, Finset.sum_apply]
        rfl
      rw [h1, map_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
      rfl
  obtain ⟨S₀, ψ, hψ, eψ⟩ := hΔL
  -- otherwise `Δ` vanishes at `w = w_λ` for all large `λ`
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  have hzero := hfree m O hO (fun h hh => hh) S₀ ψ hψ fun h hh => by
    filter_upwards [hcon, eventually_gt_atTop 0] with lam h1 h2
    rw [← eψ lam h2 _ ⟨hh, trivial⟩]
    by_contra hne
    refine h1 ((finrank_le_of_disjoint_compl_free hC ?_).trans hr)
    refine (Submodule.eq_bot_iff _).2 fun c hc => ?_
    have h4 : (⟨c, hc.2⟩ : C) ∈ LinearMap.ker (J lam (h, fun i => wf lam (h i))) := by
      refine LinearMap.mem_ker.2 (funext fun i => ?_)
      exact LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hc.1 ⟨h i, hh i⟩)
    rw [hΔinj _ _ hne] at h4
    exact congrArg Subtype.val ((Submodule.mem_bot ℝ).1 h4)
  -- so `Δ` vanishes at `λ = 1` and the points `q₁`
  refine hΔ₁ ((eψ 1 one_pos q₁ ⟨hq₁, trivial⟩).trans (Finset.sum_eq_zero fun a ha => ?_))
  rw [hzero a ha q₁ ⟨hq₁, trivial⟩, mul_zero]

/-- **Lemma 6 for one group of numbers:** let `∑_a λ^a Φ_a(h, w)` be linear maps with `Φ_a` analytic
for `h ∈ B` and all `w`, and let the numbers `w_λ` be free at the states of the open set `B`. If the
common kernel at `λ = 1` with independent `h` and `w` has dimension at most `r`, then for
arbitrarily large `λ` the common kernel at the numbers `w_λ(h)`, `h ∈ B`, has dimension at most
`r`. -/
theorem FreeOn.exists_finrank_le {B : Set X} (hB : IsOpen B) {wf : ℝ → X → Y} (hfree : FreeOn B wf)
    (S : Finset ℤ) (Φ : ℤ → X × Y → V →L[ℝ] E)
    (hΦ : ∀ a ∈ S, AnalyticOnNhd ℝ (Φ a) (B ×ˢ Set.univ)) (r : ℕ)
    (hr : Module.finrank ℝ (⨅ p : (B ×ˢ (Set.univ : Set Y) : Set (X × Y)),
      LinearMap.ker (∑ a ∈ S, Φ a p).toLinearMap : Submodule ℝ V) ≤ r) :
    ∃ᶠ lam : ℝ in atTop, Module.finrank ℝ
      (⨅ h : B, LinearMap.ker (∑ a ∈ S, lam ^ a • Φ a (h, wf lam h)).toLinearMap :
        Submodule ℝ V) ≤ r := by
  have h := hfree.exists_finrank_le_linearMap hB S (fun a p => (Φ a p).toLinearMap)
    (fun a ha η p hp => ((ContinuousLinearMap.apply ℝ E η).analyticAt _).comp_of_eq
      (hΦ a ha p hp) rfl) r
    ((finrank_iInf_ker_congr_free fun p : (B ×ˢ (Set.univ : Set Y) : Set (X × Y)) =>
      toLinearMap_sum_free S fun a => Φ a p).ge.trans hr)
  exact h.mono fun lam hl => (finrank_iInf_ker_congr_free fun x : B =>
    toLinearMap_sum_free S fun a => lam ^ a • Φ a (x, wf lam x)).le.trans hl

/-- `exists_scales` for linear maps that are analytic at every direction. -/
theorem exists_scales_linearMap {ι : Type*} [Fintype ι] {Yk : ι → Type*}
    [∀ k, NormedAddCommGroup (Yk k)] [∀ k, NormedSpace ℝ (Yk k)] {B : Set X} (hB : IsOpen B)
    (num : ∀ k, ℝ → X → Yk k) (hfree : ∀ k, FreeOn B (num k))
    (hnum : ∀ k lam, 0 < lam → AnalyticOnNhd ℝ (num k lam) B)
    (Φ₀ : X × (∀ k, Yk k) → V →ₗ[ℝ] E) (Φ : ι → X × (∀ k, Yk k) → V →ₗ[ℝ] E)
    (hΦ₀ : ∀ η, AnalyticOnNhd ℝ (fun p => Φ₀ p η) (B ×ˢ Set.univ))
    (hΦ : ∀ k η, AnalyticOnNhd ℝ (fun p => Φ k p η) (B ×ˢ Set.univ)) (r : ℕ)
    (hr : Module.finrank ℝ (⨅ p : (B ×ˢ (Set.univ : Set (∀ k, Yk k)) : Set (X × ∀ k, Yk k)),
      LinearMap.ker (Φ₀ p + ∑ k, Φ k p) : Submodule ℝ V) ≤ r) :
    ∃ lam : ι → ℝ, (∀ k, 0 < lam k) ∧ Module.finrank ℝ
      (⨅ h : B, LinearMap.ker (Φ₀ ((h : X), fun k => num k (lam k) h)
        + ∑ k, lam k • Φ k ((h : X), fun k => num k (lam k) h)) : Submodule ℝ V) ≤ r := by
  classical
  -- the numbers of the layers in `J` at the scales `lam`, the others free
  let pt : Finset ι → (ι → ℝ) → X × (∀ k, Yk k) → X × (∀ k, Yk k) := fun J lam p =>
    (p.1, fun k => if k ∈ J then num k (lam k) p.1 else p.2 k)
  -- one layer after the other
  have key : ∀ J : Finset ι, ∃ lam : ι → ℝ, (∀ k, 0 < lam k) ∧ (∀ k ∉ J, lam k = 1) ∧
      Module.finrank ℝ (⨅ p : (B ×ˢ (Set.univ : Set (∀ k, Yk k)) : Set (X × ∀ k, Yk k)),
        LinearMap.ker (Φ₀ (pt J lam p) + ∑ k, lam k • Φ k (pt J lam p)) : Submodule ℝ V) ≤ r := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => 1, fun _ => one_pos, fun _ _ => rfl, ?_⟩
      have h1 : ∀ p, pt ∅ (fun _ => 1) p = p := fun p => by
        simp only [pt, Finset.notMem_empty, ite_false]
      refine (finrank_iInf_ker_congr_free fun p => ?_).le.trans hr
      simp only [h1, one_smul]
    | insert k₀ J hk₀ ih =>
      obtain ⟨lam, hpos, hone, hle⟩ := ih
      -- the point with the number `w` of the layer `k₀`
      let Q : (X × ∀ k, Yk k) × Yk k₀ → X × ∀ k, Yk k := fun q =>
        pt J lam (q.1.1, Function.update q.1.2 k₀ q.2)
      have hQ : ∀ q ∈ (B ×ˢ (Set.univ : Set (∀ k, Yk k))) ×ˢ (Set.univ : Set (Yk k₀)),
          AnalyticAt ℝ Q q ∧ Q q ∈ B ×ˢ (Set.univ : Set (∀ k, Yk k)) := by
        intro q hq
        have h1 : AnalyticAt ℝ (fun q : (X × ∀ k, Yk k) × Yk k₀ => q.1.1) q :=
          ((ContinuousLinearMap.fst ℝ X (∀ k, Yk k)).comp
            (ContinuousLinearMap.fst ℝ (X × ∀ k, Yk k) (Yk k₀))).analyticAt q
        refine ⟨h1.prod (AnalyticAt.pi fun k => ?_), hq.1.1, trivial⟩
        by_cases hk : k ∈ J
        · simp only [hk, ite_true]
          exact (hnum k _ (hpos k) _ hq.1.1).comp_of_eq h1 rfl
        · simp only [hk, ite_false]
          by_cases hkk : k = k₀
          · subst hkk
            simp only [Function.update_self]
            exact analyticAt_snd
          · simp only [Function.update_of_ne hkk]
            exact ((ContinuousLinearMap.proj (R := ℝ) (φ := Yk) k).comp
              ((ContinuousLinearMap.snd ℝ X (∀ k, Yk k)).comp
                (ContinuousLinearMap.fst ℝ (X × ∀ k, Yk k) (Yk k₀)))).analyticAt q
      -- the numbers of the layer `k₀` are free, with the other numbers as further variables
      have hfree' : FreeOn (B ×ˢ (Set.univ : Set (∀ k, Yk k)))
          fun mu (p : X × ∀ k, Yk k) => num k₀ mu p.1 :=
        (hfree k₀).comp Prod.fst (fun p hp => hp.1) fun p _ =>
          ⟨id, analyticAt_id, rfl, Eventually.of_forall fun _ => rfl⟩
      -- the maps are affine in the scale of the layer `k₀`
      let Ψ : ℤ → (X × ∀ k, Yk k) × Yk k₀ → V →ₗ[ℝ] E := fun a q =>
        if a = 0 then Φ₀ (Q q) + ∑ k ∈ Finset.univ.erase k₀, lam k • Φ k (Q q) else Φ k₀ (Q q)
      have hΨ : ∀ (c : ℝ) q, ∑ a ∈ ({0, 1} : Finset ℤ), c ^ a • Ψ a q
          = Φ₀ (Q q) + ∑ k ∈ Finset.univ.erase k₀, lam k • Φ k (Q q) + c • Φ k₀ (Q q) := by
        intro c q
        rw [Finset.sum_pair zero_ne_one, zpow_zero, one_smul, zpow_one]
        rfl
      have hsum : ∀ (c : ι → ℝ) p, Φ₀ p + ∑ k, c k • Φ k p
          = Φ₀ p + ∑ k ∈ Finset.univ.erase k₀, c k • Φ k p + c k₀ • Φ k₀ p := by
        intro c p
        rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ k₀)]
      have hstep := hfree'.exists_finrank_le_linearMap (hB.prod isOpen_univ) {0, 1} Ψ
        (fun a _ η q hq => ?_) r ?_
      · obtain ⟨mu, hmu, hmu0⟩ := (hstep.and_eventually (eventually_gt_atTop 0)).exists
        refine ⟨Function.update lam k₀ mu, fun k => ?_, fun k hk => ?_, ?_⟩
        · by_cases hkk : k = k₀
          · subst hkk; rwa [Function.update_self]
          · rw [Function.update_of_ne hkk]; exact hpos k
        · rw [Finset.mem_insert, not_or] at hk
          rw [Function.update_of_ne hk.1]
          exact hone k hk.2
        · -- the numbers and the maps at the new scales
          have h1 : ∀ p : X × ∀ k, Yk k,
              pt (insert k₀ J) (Function.update lam k₀ mu) p = Q (p, num k₀ mu p.1) := by
            intro p
            refine Prod.ext rfl (funext fun k => ?_)
            show (if k ∈ insert k₀ J then num k (Function.update lam k₀ mu k) p.1 else p.2 k)
              = if k ∈ J then num k (lam k) p.1 else Function.update p.2 k₀ (num k₀ mu p.1) k
            by_cases hkk : k = k₀
            · subst hkk
              rw [ite_eq_left (Finset.mem_insert_self k J), ite_eq_right hk₀,
                Function.update_self, Function.update_self]
            · rw [Function.update_of_ne hkk, Function.update_of_ne hkk]
              simp only [Finset.mem_insert, hkk, false_or]
          refine (finrank_iInf_ker_congr_free fun p => ?_).le.trans hmu
          rw [hΨ, hsum, h1, Function.update_self]
          refine congrArg (fun M => Φ₀ _ + M + _) (Finset.sum_congr rfl fun k hk => ?_)
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      · -- the maps are analytic
        have h1 : ∀ k, AnalyticAt ℝ (fun q => Φ k (Q q) η) q := fun k =>
          (hΦ k η _ (hQ q hq).2).comp_of_eq (hQ q hq).1 rfl
        by_cases ha : a = 0
        · have h2 : AnalyticAt ℝ (fun q => Φ₀ (Q q) η
              + ∑ k ∈ Finset.univ.erase k₀, lam k • Φ k (Q q) η) q :=
            ((hΦ₀ η _ (hQ q hq).2).comp_of_eq (hQ q hq).1 rfl).fun_add
              (Finset.analyticAt_fun_sum _ fun k _ => (h1 k).fun_const_smul)
          simpa only [Ψ, ha, ite_true, LinearMap.add_apply, LinearMap.sum_apply,
            LinearMap.smul_apply] using h2
        · simpa only [Ψ, ha, ite_false] using h1 k₀
      · -- at the scale `1` all points occur
        refine (Submodule.finrank_mono (le_iInf fun p => ?_)).trans hle
        have h1 : Q ((p : X × ∀ k, Yk k), (p : X × ∀ k, Yk k).2 k₀) = pt J lam p := by
          show pt J lam (_, Function.update _ k₀ _) = _
          rw [Function.update_eq_self]
        refine (iInf_le _ ⟨((p : X × ∀ k, Yk k), (p : X × ∀ k, Yk k).2 k₀),
          Set.mk_mem_prod p.2 (Set.mem_univ _)⟩).trans (le_of_eq (congrArg LinearMap.ker ?_))
        have h2 := hΨ 1 ((p : X × ∀ k, Yk k), (p : X × ∀ k, Yk k).2 k₀)
        simp only [_root_.one_zpow, one_smul] at h2
        refine h2.trans ?_
        rw [h1, hsum, hone k₀ hk₀, one_smul]
  -- at the end no number is free
  obtain ⟨lam, hpos, -, hle⟩ := key Finset.univ
  refine ⟨lam, hpos, (Submodule.finrank_mono (le_iInf fun p => ?_)).trans hle⟩
  have h1 : pt Finset.univ lam p
      = ((p : X × ∀ k, Yk k).1, fun k => num k (lam k) (p : X × ∀ k, Yk k).1) := by
    simp only [pt, Finset.mem_univ, ite_true]
  rw [h1]
  exact iInf_le (fun h : B => LinearMap.ker (Φ₀ ((h : X), fun k => num k (lam k) h)
    + ∑ k, lam k • Φ k ((h : X), fun k => num k (lam k) h))) ⟨(p : X × ∀ k, Yk k).1, p.2.1⟩

/-- **Lemma 6 for the numbers of several layers, one layer after the other:** layer `k` has the
numbers `num k λ h` at the scale `λ`, free at the states of `B` and analytic there, and the linear
maps are `Φ₀ + ∑_k λ_k Φ_k`, with coefficients that are analytic in the state and in the numbers of
all layers. If the common kernel with all scales `1` and all numbers independent has dimension at
most `r`, there are positive scales at which the common kernel has dimension at most `r`. -/
theorem exists_scales {ι : Type*} [Fintype ι] {Yk : ι → Type*} [∀ k, NormedAddCommGroup (Yk k)]
    [∀ k, NormedSpace ℝ (Yk k)] {B : Set X} (hB : IsOpen B) (num : ∀ k, ℝ → X → Yk k)
    (hfree : ∀ k, FreeOn B (num k)) (hnum : ∀ k lam, 0 < lam → AnalyticOnNhd ℝ (num k lam) B)
    (Φ₀ : X × (∀ k, Yk k) → V →L[ℝ] E) (Φ : ι → X × (∀ k, Yk k) → V →L[ℝ] E)
    (hΦ₀ : AnalyticOnNhd ℝ Φ₀ (B ×ˢ Set.univ)) (hΦ : ∀ k, AnalyticOnNhd ℝ (Φ k) (B ×ˢ Set.univ))
    (r : ℕ)
    (hr : Module.finrank ℝ (⨅ p : (B ×ˢ (Set.univ : Set (∀ k, Yk k)) : Set (X × ∀ k, Yk k)),
      LinearMap.ker (Φ₀ p + ∑ k, Φ k p).toLinearMap : Submodule ℝ V) ≤ r) :
    ∃ lam : ι → ℝ, (∀ k, 0 < lam k) ∧ Module.finrank ℝ
      (⨅ h : B, LinearMap.ker (Φ₀ ((h : X), fun k => num k (lam k) h)
        + ∑ k, lam k • Φ k ((h : X), fun k => num k (lam k) h)).toLinearMap : Submodule ℝ V)
        ≤ r := by
  -- the linear map of the sum is the sum of the linear maps
  have e1 : ∀ p : (B ×ˢ (Set.univ : Set (∀ k, Yk k)) : Set (X × ∀ k, Yk k)),
      (Φ₀ p + ∑ k, Φ k p).toLinearMap = (Φ₀ p).toLinearMap + ∑ k, (Φ k p).toLinearMap := fun p =>
    congrArg ((Φ₀ p).toLinearMap + ·) (toLinearMap_sum_free _ fun k => Φ k p)
  have e2 : ∀ (lam : ι → ℝ) (p : X × ∀ k, Yk k), (Φ₀ p + ∑ k, lam k • Φ k p).toLinearMap
      = (Φ₀ p).toLinearMap + ∑ k, lam k • (Φ k p).toLinearMap := fun lam p =>
    congrArg ((Φ₀ p).toLinearMap + ·) (toLinearMap_sum_free _ fun k => lam k • Φ k p)
  obtain ⟨lam, hpos, hl⟩ := exists_scales_linearMap hB num hfree hnum
    (fun p => (Φ₀ p).toLinearMap) (fun k p => (Φ k p).toLinearMap)
    (fun η p hp => ((ContinuousLinearMap.apply ℝ E η).analyticAt _).comp_of_eq (hΦ₀ p hp) rfl)
    (fun k η p hp => ((ContinuousLinearMap.apply ℝ E η).analyticAt _).comp_of_eq
      (hΦ k p hp) rfl) r ((finrank_iInf_ker_congr_free e1).ge.trans hr)
  exact ⟨lam, hpos, (finrank_iInf_ker_congr_free fun h : B => e2 lam _).le.trans hl⟩

end HyperLatent
