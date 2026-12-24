import SkipsLean.Imports
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# `tanh` of a meromorphic function, and functions that are analytic off a countable closed set

Tools for the functions of a `tanh` network at complex inputs (`TanhIdent/ComplexMaps.lean`).

* `exists_isolated_of_countable`: a countable closed set of complex numbers has isolated points near
  each of its points. This takes the place of the clustering depth of V. Vlačić and H. Bölcskei,
  *Affine Symmetries and Neural Network Identifiability* (arXiv 2006.11727v2).
* `eq_of_frequently_eq_of_countable`: the identity theorem for functions that are analytic off a
  countable set.
* `tanh ∘ K` is meromorphic where `K` is meromorphic without a pole, analytic where `K` is analytic
  with `cosh K ≠ 0`, and has a pole where `K` is analytic, not constant, with `cosh K = 0`.
-/

namespace Skips

open Filter
open scoped Topology

/-- **A countable closed set has isolated points near each of its points** (Baire). -/
theorem exists_isolated_of_countable {Y : Set ℂ} (hc : Y.Countable) (hY : IsClosed Y) {q : ℂ}
    (hq : q ∈ Y) {r : ℝ} (hr : 0 < r) :
    ∃ q' ∈ Y, dist q' q < r ∧ ∃ ε > 0, ∀ y ∈ Y, dist y q' < ε → y = q' := by
  -- the part of `Y` in the open ball is locally compact, so a Baire space
  have hloc : IsLocallyClosed (Y ∩ Metric.ball q r) :=
    hY.isLocallyClosed.inter Metric.isOpen_ball.isLocallyClosed
  have : LocallyCompactSpace ↥(Y ∩ Metric.ball q r) := hloc.locallyCompactSpace
  have : Countable ↥(Y ∩ Metric.ball q r) := (hc.mono Set.inter_subset_left).to_subtype
  have : Nonempty ↥(Y ∩ Metric.ball q r) := ⟨⟨q, hq, Metric.mem_ball_self hr⟩⟩
  -- so one of its countably many points is open
  obtain ⟨⟨q', hq'Y, hq'r⟩, x, hx⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun y : ↥(Y ∩ Metric.ball q r) => {y}) (fun _ => isClosed_singleton)
    (Set.iUnion_of_singleton _)
  obtain rfl : x = ⟨q', hq'Y, hq'r⟩ := interior_subset hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_ball.mem_nhds hq'r |> Metric.mem_nhds_iff.1
  refine ⟨q', hq'Y, hq'r, min ε δ, lt_min hε hδ, fun y hy hd => ?_⟩
  have h1 : (⟨y, hy, hsub (hd.trans_le (min_le_right _ _))⟩ : ↥(Y ∩ Metric.ball q r))
      ∈ Metric.ball (⟨q', hq'Y, hq'r⟩ : ↥(Y ∩ Metric.ball q r)) ε := hd.trans_le (min_le_left _ _)
  exact congrArg Subtype.val (hball h1)

/-- **The identity theorem off a countable set:** two functions that are analytic at every
point outside `Y` and agree at points that accumulate at a point outside `Y` agree outside `Y`. -/
theorem eq_of_frequently_eq_of_countable {Y : Set ℂ} (hc : Y.Countable)
    {F G : ℂ → ℂ} (hF : ∀ z ∉ Y, AnalyticAt ℂ F z) (hG : ∀ z ∉ Y, AnalyticAt ℂ G z) {z₀ : ℂ}
    (hz₀ : z₀ ∉ Y) (h : ∃ᶠ z in 𝓝[≠] z₀, F z = G z) : ∀ z ∉ Y, F z = G z := by
  have hconn : IsPreconnected Yᶜ := (hc.isConnected_compl_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isPreconnected
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (U := Yᶜ) hF hG hconn hz₀ h

/-- **If the points where `F` is not meromorphic are countably many, so are the points where it is
not analytic.** -/
theorem countable_not_analyticAt {F : ℂ → ℂ} (h : {z | ¬MeromorphicAt F z}.Countable) :
    {z | ¬AnalyticAt ℂ F z}.Countable := by
  -- the singular points where `F` is meromorphic are isolated, so countably many
  have h1 : MeromorphicOn F {z | MeromorphicAt F z} := fun _ hz => hz
  refine (h1.countable_compl_analyticAt_inter.union h).mono fun z hz => ?_
  by_cases hm : MeromorphicAt F z
  · exact Or.inl ⟨hz, hm⟩
  · exact Or.inr hm

/-- `tanh ∘ K` is meromorphic where `K` is meromorphic without a pole. -/
theorem meromorphicAt_tanh_comp {K : ℂ → ℂ} {z : ℂ} (hK : MeromorphicAt K z)
    (h : ¬meromorphicOrderAt K z < 0) : MeromorphicAt (fun x => Complex.tanh (K x)) z := by
  obtain ⟨g, hg, hKg⟩ := hK.meromorphicOrderAt_nonneg_iff.1 (not_lt.1 h)
  have h1 : MeromorphicAt (fun x => Complex.sinh (g x) / Complex.cosh (g x)) z :=
    (Complex.analyticAt_sinh.comp hg).meromorphicAt.div
      (Complex.analyticAt_cosh.comp hg).meromorphicAt
  refine h1.congr (hKg.mono fun x hx => ?_)
  simp only [hx, Complex.tanh_eq_sinh_div_cosh]

/-- `tanh ∘ K` is analytic where `K` is analytic with `cosh K ≠ 0`. -/
theorem analyticAt_tanh_comp {K : ℂ → ℂ} {z : ℂ} (hK : AnalyticAt ℂ K z)
    (h : Complex.cosh (K z) ≠ 0) : AnalyticAt ℂ (fun x => Complex.tanh (K x)) z := by
  have h1 : AnalyticAt ℂ (fun x => Complex.sinh (K x) / Complex.cosh (K x)) z :=
    (Complex.analyticAt_sinh.comp hK).div (Complex.analyticAt_cosh.comp hK) h
  simpa only [Complex.tanh_eq_sinh_div_cosh] using h1

/-- `tanh ∘ K` has a pole where `K` is analytic, not constant, with `cosh K = 0`. -/
theorem meromorphicOrderAt_tanh_comp_neg {K : ℂ → ℂ} {z : ℂ} (hK : AnalyticAt ℂ K z)
    (h : Complex.cosh (K z) = 0) (hne : ¬∀ᶠ x in 𝓝 z, K x = K z) :
    meromorphicOrderAt (fun x => Complex.tanh (K x)) z < 0 := by
  have hs : AnalyticAt ℂ (fun x => Complex.sinh (K x)) z := Complex.analyticAt_sinh.comp hK
  have hc : AnalyticAt ℂ (fun x => Complex.cosh (K x)) z := Complex.analyticAt_cosh.comp hK
  have hs0 : Complex.sinh (K z) ≠ 0 := fun h0 => by
    have h1 := Complex.cosh_sq_sub_sinh_sq (K z)
    rw [h, h0] at h1
    norm_num at h1
  -- `cosh ∘ K` is not `0` near `z`, as the zeros of `cosh` are isolated and `K` is not constant
  have hfin : ¬∀ᶠ x in 𝓝 z, Complex.cosh (K x) = 0 := fun h0 => hne <| by
    have h1 := (Complex.hasDerivAt_cosh (K z)).eventually_ne (c := 0) hs0
    filter_upwards [h0, hK.continuousAt.eventually (eventually_nhdsWithin_iff.1 h1)] with x hx hx'
    by_contra hxz
    exact hx' hxz hx
  have hc1 : analyticOrderAt (fun x => Complex.cosh (K x)) z ≠ 0 := hc.analyticOrderAt_ne_zero.2 h
  have hc2 : analyticOrderAt (fun x => Complex.cosh (K x)) z ≠ ⊤ :=
    fun h0 => hfin (analyticOrderAt_eq_top.1 h0)
  have h1 : (fun x => Complex.tanh (K x))
      = (fun x => Complex.sinh (K x)) * (fun x => Complex.cosh (K x))⁻¹ := by
    funext x
    rw [Complex.tanh_eq_sinh_div_cosh, div_eq_mul_inv]
    rfl
  -- so the order is minus the order of `cosh ∘ K`
  rw [h1, meromorphicOrderAt_mul_of_ne_zero hs hs0, meromorphicOrderAt_inv,
    hc.meromorphicOrderAt_eq]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hc2
  rw [← hn] at hc1 ⊢
  have hn0 : n ≠ 0 := by exact_mod_cast hc1
  rw [ENat.map_natCast]
  have h2 : (-(n : ℤ) : ℤ) < 0 := by omega
  exact_mod_cast h2

end Skips
