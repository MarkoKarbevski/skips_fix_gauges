import SkipsLean.TanhIdent.ComplexTanh
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# `tanh` networks with one input, at complex inputs

`LineNet U` is an irreducible `tanh` network with one input and the hidden nodes `U` on an acyclic
graph: node `u` reads `w_u x + ∑_v ω_{uv} φ_v(x) + θ_u`. The same recursion with a complex number
`z` in the place of `x` gives the functions `Φ_u : ℂ → ℂ` (`IsComplexMap`). Mathlib's `tanh = sinh
/ cosh` has the value `0` at its poles, so `Φ_u` is defined everywhere, with values without meaning
at some points. What we use is where `Φ_u` is meromorphic or analytic: outside a countable closed
set.

`comb Φ a c lam z = a z + ∑_v lam_v Φ_v(z) + c` is a linear combination of the functions of the
nodes, the input and `1`. What a node reads is one (`arg`).
-/

namespace Skips

open Filter
open scoped Topology

/-- An irreducible `tanh` network with one input and the hidden nodes `U` on an acyclic graph. -/
structure LineNet (U : Type) where
  /-- the weight of the edge from the input to a node, `0` if there is no edge -/
  w : U → ℝ
  /-- the weight of the edge from the node `v` to the node `u`, `ω u v`, `0` if there is no edge -/
  ω : U → U → ℝ
  /-- the biases -/
  θ : U → ℝ
  /-- a level for every node -/
  lvl : U → ℕ
  /-- the graph is acyclic: an edge goes from a lower to a higher level -/
  lt_of_edge : ∀ u v, ω u v ≠ 0 → lvl v < lvl u
  /-- a hidden node has a parent -/
  parent : ∀ u, w u ≠ 0 ∨ ∃ v, ω u v ≠ 0
  /-- no two nodes have incoming weights and biases that agree up to one sign -/
  irreducible : ∀ u₁ u₂, u₁ ≠ u₂ → ∀ s : ℝ, s = 1 ∨ s = -1 →
    ¬(w u₁ = s * w u₂ ∧ (∀ v, ω u₁ v = s * ω u₂ v) ∧ θ u₁ = s * θ u₂)

namespace LineNet

variable {U : Type} [Fintype U]

/-- The linear combination `a z + ∑_v lam_v Φ_v(z) + c`. -/
def comb (Φ : U → ℂ → ℂ) (a c : ℂ) (lam : U → ℂ) (z : ℂ) : ℂ := a * z + ∑ v, lam v * Φ v z + c

/-- What the node `u` reads: `w_u z + ∑_v ω_{uv} Φ_v(z) + θ_u`. -/
def arg (N : LineNet U) (Φ : U → ℂ → ℂ) (u : U) : ℂ → ℂ :=
  comb Φ (N.w u) (N.θ u) fun v => N.ω u v

/-- The functions `Φ u` of the nodes at complex inputs. -/
def IsComplexMap (N : LineNet U) (Φ : U → ℂ → ℂ) : Prop :=
  ∀ u z, Φ u z = Complex.tanh (N.arg Φ u z)

/-- The functions `φ u` of the nodes at real inputs. -/
def IsRealMap (N : LineNet U) (φ : U → ℝ → ℝ) : Prop :=
  ∀ u x, φ u x = Real.tanh (N.w u * x + ∑ v, N.ω u v * φ v x + N.θ u)

variable (N : LineNet U)

omit [Fintype U] in
/-- Helper: an induction along the acyclic graph. -/
private theorem induct_cmx {P : U → Prop} (h : ∀ u, (∀ v, N.ω u v ≠ 0 → P v) → P u) (u : U) : P u :=
  (measure N.lvl).wf.induction u fun u ih => h u fun v hv => ih v (N.lt_of_edge u v hv)

/-- Helper: a combination is meromorphic where the functions with a nonzero coefficient are. -/
private theorem meromorphicAt_comb_cmx {Φ : U → ℂ → ℂ} {a c : ℂ} {lam : U → ℂ} {z : ℂ}
    (h : ∀ v, lam v ≠ 0 → MeromorphicAt (Φ v) z) : MeromorphicAt (comb Φ a c lam) z := by
  have h1 : ∀ v ∈ Finset.univ, MeromorphicAt (fun x => lam v * Φ v x) z := fun v _ => by
    by_cases hv : lam v = 0
    · simpa only [hv, zero_mul] using MeromorphicAt.const (0 : ℂ) z
    · exact (MeromorphicAt.const (lam v) z).mul (h v hv)
  exact (((MeromorphicAt.const a z).mul (MeromorphicAt.id z)).add
    (MeromorphicAt.fun_sum h1)).add (MeromorphicAt.const c z)

/-- Helper: a combination is analytic where the functions with a nonzero coefficient are. -/
private theorem analyticAt_comb_cmx {Φ : U → ℂ → ℂ} {a c : ℂ} {lam : U → ℂ} {z : ℂ}
    (h : ∀ v, lam v ≠ 0 → AnalyticAt ℂ (Φ v) z) : AnalyticAt ℂ (comb Φ a c lam) z := by
  have h1 : ∀ v ∈ Finset.univ, AnalyticAt ℂ (fun x => lam v * Φ v x) z := fun v _ => by
    by_cases hv : lam v = 0
    · simpa only [hv, zero_mul] using analyticAt_const
    · exact analyticAt_const.mul (h v hv)
  exact ((analyticAt_const.mul analyticAt_id).add
    (Finset.analyticAt_fun_sum _ h1)).add analyticAt_const

/-- Helper: what a node reads at a real input is real if its parents have real values there. -/
private theorem arg_ofReal_cmx {Φ : U → ℂ → ℂ} {u : U} {x : ℝ} {r : U → ℝ}
    (h : ∀ v, N.ω u v ≠ 0 → Φ v (x : ℂ) = (r v : ℂ)) :
    N.arg Φ u (x : ℂ) = ((N.w u * x + ∑ v, N.ω u v * r v + N.θ u : ℝ) : ℂ) := by
  have h1 : ∑ v, (N.ω u v : ℂ) * Φ v (x : ℂ) = ∑ v, (N.ω u v : ℂ) * (r v : ℂ) :=
    Finset.sum_congr rfl fun v _ => by
      by_cases hv : N.ω u v = 0
      · rw [hv, Complex.ofReal_zero, zero_mul, zero_mul]
      · rw [h v hv]
  simp only [arg, comb, h1]
  push_cast
  rfl

omit [Fintype U] in
/-- Helper: every punctured neighbourhood has points outside a countable set. -/
private theorem frequently_notMem_cmx {Y : Set ℂ} (hc : Y.Countable) (q : ℂ) :
    ∃ᶠ z in 𝓝[≠] q, z ∉ Y := by
  intro h
  obtain ⟨V, hV, hVo, hq⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
  obtain ⟨z, hzV, hz⟩ := ((hc.union (Set.countable_singleton q)).dense_compl ℂ).inter_open_nonempty
    V hVo ⟨q, hq⟩
  exact hV z hzV (fun h1 => hz (Or.inr h1)) fun h1 => hz (Or.inl h1)

/-- They exist, by recursion on the graph. -/
theorem exists_isComplexMap : ∃ Φ : U → ℂ → ℂ, N.IsComplexMap Φ := by
  classical
  let F : ∀ u, (∀ v, (measure N.lvl).rel v u → ℂ → ℂ) → ℂ → ℂ := fun u ih z =>
    Complex.tanh (N.w u * z +
      ∑ v, (if h : N.ω u v ≠ 0 then (N.ω u v : ℂ) * ih v (N.lt_of_edge u v h) z else 0) + N.θ u)
  refine ⟨(measure N.lvl).wf.fix F, fun u z => ?_⟩
  have h1 : N.arg ((measure N.lvl).wf.fix F) u z = N.w u * z +
      ∑ v, (if h : N.ω u v ≠ 0 then (N.ω u v : ℂ) * (measure N.lvl).wf.fix F v z else 0)
        + N.θ u := by
    refine congrArg (fun t => N.w u * z + t + N.θ u) (Finset.sum_congr rfl fun v _ => ?_)
    by_cases h : N.ω u v = 0 <;> simp [h]
  rw [h1, WellFounded.fix_eq]

variable {N} {Φ : U → ℂ → ℂ} (hΦ : N.IsComplexMap Φ)
include hΦ

/-- At real inputs they are the functions of the network. -/
theorem IsComplexMap.ofReal {φ : U → ℝ → ℝ} (hφ : N.IsRealMap φ) (u : U) (x : ℝ) :
    Φ u (x : ℂ) = (φ u x : ℂ) := by
  refine induct_cmx N (P := fun u => Φ u (x : ℂ) = (φ u x : ℂ)) (fun u ih => ?_) u
  rw [hΦ u, arg_ofReal_cmx N ih, hφ u x, Complex.ofReal_tanh]

/-- They are analytic at real inputs. -/
theorem IsComplexMap.analyticAt_ofReal (u : U) (x : ℝ) : AnalyticAt ℂ (Φ u) (x : ℂ) := by
  -- by induction on the graph, together with: the value at `x` is real
  refine (induct_cmx N (P := fun u => AnalyticAt ℂ (Φ u) (x : ℂ) ∧
    Φ u (x : ℂ) = ((Φ u (x : ℂ)).re : ℂ)) (fun u ih => ?_) u).1
  have h1 := arg_ofReal_cmx N (r := fun v => (Φ v (x : ℂ)).re) fun v hv => (ih v hv).2
  have h2 : AnalyticAt ℂ (N.arg Φ u) (x : ℂ) :=
    analyticAt_comb_cmx fun v hv => (ih v fun h0 => hv (by rw [h0, Complex.ofReal_zero])).1
  constructor
  · rw [show Φ u = fun z => Complex.tanh (N.arg Φ u z) from funext (hΦ u)]
    refine analyticAt_tanh_comp h2 ?_
    rw [h1, ← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.2 (Real.cosh_pos _).ne'
  · rw [hΦ u, h1, ← Complex.ofReal_tanh, Complex.ofReal_re]

/-- **They are meromorphic outside a countable set.** -/
theorem IsComplexMap.countable_not_meromorphicAt (u : U) :
    {z | ¬MeromorphicAt (Φ u) z}.Countable := by
  refine induct_cmx N (P := fun u => {z | ¬MeromorphicAt (Φ u) z}.Countable) (fun u ih => ?_) u
  -- what `u` reads is meromorphic where its parents are
  have h1 : {z | ¬MeromorphicAt (N.arg Φ u) z}.Countable := by
    refine (Set.countable_iUnion fun v => Set.countable_iUnion fun hv => ih v hv).mono
      fun z hz => ?_
    by_contra h0
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_not] at h0
    exact hz (meromorphicAt_comb_cmx fun v hv =>
      h0 v fun h => hv (by rw [h, Complex.ofReal_zero]))
  -- and `Φ u` is meromorphic where that is analytic
  refine (Skips.countable_not_analyticAt h1).mono fun z hz => ?_
  by_contra h0
  have hz' : AnalyticAt ℂ (N.arg Φ u) z := not_not.1 h0
  refine hz ?_
  rw [show Φ u = fun z => Complex.tanh (N.arg Φ u z) from funext (hΦ u)]
  exact meromorphicAt_tanh_comp hz'.meromorphicAt (not_lt.2 hz'.meromorphicOrderAt_nonneg)

/-- **They are analytic outside a countable set.** -/
theorem IsComplexMap.countable_not_analyticAt (u : U) : {z | ¬AnalyticAt ℂ (Φ u) z}.Countable := by
  exact Skips.countable_not_analyticAt (hΦ.countable_not_meromorphicAt u)

/-- **A combination that vanishes near one point vanishes wherever the functions of the nodes are
analytic,** in particular at every real number. The combination may have complex coefficients. -/
theorem IsComplexMap.comb_eq_zero_of_eventually {a c : ℂ} {lam : U → ℂ} {p : ℂ}
    (h : ∀ᶠ z in 𝓝[≠] p, comb Φ a c lam z = 0) (z : ℂ) (hz : ∀ v, AnalyticAt ℂ (Φ v) z) :
    comb Φ a c lam z = 0 := by
  let Y : Set ℂ := ⋃ v, {z | ¬AnalyticAt ℂ (Φ v) z}
  have hc : Y.Countable := Set.countable_iUnion fun v => hΦ.countable_not_analyticAt v
  have hF : ∀ z ∉ Y, AnalyticAt ℂ (comb Φ a c lam) z := fun z hz =>
    analyticAt_comb_cmx fun v _ => by_contra fun h0 => hz (Set.mem_iUnion.2 ⟨v, h0⟩)
  -- a point `z₀` outside `Y` such that the combination vanishes near `z₀`
  obtain ⟨z₀, hz₀, h1, h2⟩ := ((frequently_notMem_cmx hc p).and_eventually
    ((eventually_eventually_nhdsWithin.2 h).and self_mem_nhdsWithin)).exists
  rw [isOpen_compl_singleton.nhdsWithin_eq h2] at h1
  refine eq_of_frequently_eq_of_countable hc hF (G := fun _ => 0) (fun _ _ => analyticAt_const)
    hz₀ (h1.filter_mono nhdsWithin_le_nhds).frequently z fun h0 => ?_
  obtain ⟨v, hv⟩ := Set.mem_iUnion.1 h0
  exact hv (hz v)

/-- **A combination that vanishes at every real number has no pole.** -/
theorem IsComplexMap.not_meromorphicOrderAt_neg {a c : ℂ} {lam : U → ℂ}
    (h : ∀ x : ℝ, comb Φ a c lam x = 0) (q : ℂ) :
    ¬meromorphicOrderAt (comb Φ a c lam) q < 0 := by
  -- the combination vanishes near `0`, since it vanishes at the real numbers
  have h1 : AnalyticAt ℂ (comb Φ a c lam) 0 :=
    analyticAt_comb_cmx fun v _ => by simpa using hΦ.analyticAt_ofReal v 0
  have h2 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using Complex.ofReal_ne_zero.2 hx
  have h3 : ∀ᶠ z in 𝓝 0, comb Φ a c lam z = 0 := h1.frequently_zero_iff_eventually_zero.1
    (h2.frequently (Eventually.of_forall h).frequently)
  -- so it vanishes outside a countable set, which has no pole in its neighbourhood
  intro h4
  have h5 := (tendsto_cobounded_of_meromorphicOrderAt_neg h4).eventually_ne_cobounded 0
  have hc : (⋃ v, {z | ¬AnalyticAt ℂ (Φ v) z}).Countable :=
    Set.countable_iUnion fun v => hΦ.countable_not_analyticAt v
  obtain ⟨z, hz, hz'⟩ := ((frequently_notMem_cmx hc q).and_eventually h5).exists
  exact hz' (hΦ.comb_eq_zero_of_eventually (h3.filter_mono nhdsWithin_le_nhds) z fun v =>
    by_contra fun h0 => hz (Set.mem_iUnion.2 ⟨v, h0⟩))

end LineNet

end Skips
