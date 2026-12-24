import SkipsLean.TanhIdent.PolesNear
import SkipsLean.TanhIdent.ComplexMaps

/-!
# The functions of the nodes of an irreducible `tanh` network are linearly independent

For an irreducible `tanh` network with one input, `clusters` says: a combination `F = a z + ∑_v
lam_v Φ_v + c` with some `lam_v ≠ 0` has a pole, and its poles accumulate at every point where some
`Φ_v` with `lam_v ≠ 0` is not meromorphic. So `F` is not zero, and the functions of the nodes and
`1` are linearly independent (`eq_zero_of_forall_real`). In the words of V. Vlačić and H. Bölcskei,
*Affine Symmetries and Neural Network Identifiability* (arXiv 2006.11727v2), this gives the general
null-net condition (their Definition 21) for `tanh` on one input, which they get from their
Proposition 1 and Theorem 4; `clusters` is the counterpart of their Proposition 8.

The proof is by induction on the largest level of a node `v` with `lam_v ≠ 0`. Let `K_v` be what
node `v` reads, so `Φ_v = tanh (K_v)`.

1. If every such node reads the input only, then `K_v(z) = w_v z + θ_v` with `w_v ≠ 0`, and
`exists_frequently_cosh_eq_zero` at `0`, for the functions `ζ ↦ w_v / ζ + θ_v`, gives a pole of
`F`. 2. Otherwise let `v` run over the nodes with `lam_v ≠ 0`, let `Y` be the closed countable set
of the points where some node read by such a `v` is not meromorphic, and `P` the set of the poles
of the `K_v`. Where neither holds, all `Φ_v` are meromorphic. At a point of `P` outside `Y` all
`K_v` are meromorphic and one has a pole, so poles of `F` accumulate there, by
`exists_frequently_cosh_eq_zero`. Its hypothesis holds: if `K_v = ρ K_{v'} + iπ κ` near the point
with a rational `ρ` and a real `κ`, then this holds at all real numbers, where both are real, so `κ
= 0`; and `ρ = ± 1` would make a combination of nodes of smaller level vanish, so by induction the
weights of `v` and `v'` agree up to a sign, against irreducibility. At a point `q` of `Y`: near `q`
there is an isolated point `q'` of `Y`; by induction poles of some `K_v` accumulate at `q'`; these
are not in `Y`, so poles of `F` accumulate at each of them, and hence at `q`. And `P ∪ Y` is not
empty, by induction.
-/

namespace Skips

open Filter
open scoped Topology Real

namespace LineNet

variable {U : Type} [Fintype U] {N : LineNet U} {Φ : U → ℂ → ℂ}

/-- The points where some `Φ_v` with `lam_v ≠ 0` is not meromorphic. -/
def badSet (Φ : U → ℂ → ℂ) (lam : U → ℝ) : Set ℂ := {z | ∃ v, lam v ≠ 0 ∧ ¬MeromorphicAt (Φ v) z}

/-- The poles of `a z + ∑_v lam_v Φ_v + c` at which every `Φ_v` with `lam_v ≠ 0` is meromorphic. -/
def poleSet (Φ : U → ℂ → ℂ) (a c : ℝ) (lam : U → ℝ) : Set ℂ :=
  {z | z ∉ badSet Φ lam ∧ meromorphicOrderAt (comb Φ a c fun v => lam v) z < 0}

/-- A combination is meromorphic where the functions that occur in it are. -/
private theorem meromorphicAt_comb_clu {a c : ℂ} {μ : U → ℂ} {z : ℂ}
    (h : ∀ v, μ v ≠ 0 → MeromorphicAt (Φ v) z) : MeromorphicAt (comb Φ a c μ) z := by
  change MeromorphicAt (fun x => a * x + ∑ v, μ v * Φ v x + c) z
  refine MeromorphicAt.fun_add (MeromorphicAt.fun_add ?_ (MeromorphicAt.fun_sum fun v _ => ?_))
    (.const c z)
  · exact (MeromorphicAt.const a z).fun_mul (.id z)
  · by_cases hv : μ v = 0
    · simp [hv]
    · exact (MeromorphicAt.const (μ v) z).fun_mul (h v hv)

/-- A combination is analytic where the functions that occur in it are. -/
private theorem analyticAt_comb_clu {a c : ℂ} {μ : U → ℂ} {z : ℂ}
    (h : ∀ v, μ v ≠ 0 → AnalyticAt ℂ (Φ v) z) : AnalyticAt ℂ (comb Φ a c μ) z := by
  change AnalyticAt ℂ (fun x => a * x + ∑ v, μ v * Φ v x + c) z
  refine AnalyticAt.fun_add (AnalyticAt.fun_add ?_ (Finset.analyticAt_fun_sum _ fun v _ => ?_))
    analyticAt_const
  · exact analyticAt_const.fun_mul analyticAt_id
  · by_cases hv : μ v = 0
    · simpa [hv] using (analyticAt_const : AnalyticAt ℂ (fun _ => (0 : ℂ)) z)
    · exact analyticAt_const.fun_mul (h v hv)

/-- A combination with real coefficients is real where the functions that occur in it are. -/
private theorem im_comb_clu {a c : ℝ} {μ : U → ℝ} {x : ℝ}
    (h : ∀ v, μ v ≠ 0 → (Φ v (x : ℂ)).im = 0) :
    (comb Φ a c (fun v => (μ v : ℂ)) (x : ℂ)).im = 0 := by
  have hs : ∀ v, ((μ v : ℂ) * Φ v (x : ℂ)).im = 0 := by
    intro v
    rw [Complex.im_ofReal_mul]
    by_cases hv : μ v = 0
    · rw [hv, zero_mul]
    · rw [h v hv, mul_zero]
  simp [comb, Complex.add_im, Complex.im_sum, hs]

/-- The functions of the nodes are real at real inputs. -/
private theorem im_ofReal_clu (hΦ : N.IsComplexMap Φ) (x : ℝ) (u : U) : (Φ u (x : ℂ)).im = 0 := by
  have H : ∀ n u, N.lvl u < n → (Φ u (x : ℂ)).im = 0 := by
    intro n
    induction n with
    | zero => intro u hu; exact absurd hu (Nat.not_lt_zero _)
    | succ n ih =>
      intro u hu
      have h0 : (N.arg Φ u (x : ℂ)).im = 0 :=
        im_comb_clu fun v hv => ih v (by have := N.lt_of_edge u v hv; omega)
      have h1 : N.arg Φ u (x : ℂ) = ((N.arg Φ u (x : ℂ)).re : ℂ) :=
        Complex.ext (by simp) (by simpa using h0)
      rw [hΦ u x, h1, Complex.tanh_ofReal_im]
  exact H _ u (Nat.lt_succ_self _)

/-- What the induction gives for the combinations of nodes of a level less than `n`: a pole, and
poles that accumulate where some function is not meromorphic. -/
private def Below_clu (N : LineNet U) (Φ : U → ℂ → ℂ) (n : ℕ) : Prop :=
  ∀ (a c : ℝ) (μ : U → ℝ), (∃ v, μ v ≠ 0) → (∀ v, μ v ≠ 0 → N.lvl v < n) →
    (poleSet Φ a c μ).Nonempty ∧ ∀ q ∈ badSet Φ μ, AccPt q (𝓟 (poleSet Φ a c μ))

/-- A combination of nodes of a level less than `n` that vanishes near a point has only the
coefficients `0`. The constant may be complex. -/
private theorem coeffs_eq_zero_clu (hΦ : N.IsComplexMap Φ) {n : ℕ} (ih : Below_clu N Φ n)
    {a : ℝ} {c : ℂ} {μ : U → ℝ} (hμ : ∀ v, μ v ≠ 0 → N.lvl v < n) {p : ℂ}
    (h : ∀ᶠ z in 𝓝[≠] p, comb Φ a c (fun v => (μ v : ℂ)) z = 0) :
    a = 0 ∧ c = 0 ∧ ∀ v, μ v = 0 := by
  -- it vanishes at every real number
  have h0 : ∀ x : ℝ, comb Φ a c (fun v => (μ v : ℂ)) x = 0 := fun x =>
    hΦ.comb_eq_zero_of_eventually h x fun v => hΦ.analyticAt_ofReal v x
  -- so the constant is real
  have hc : c = (c.re : ℂ) := by
    refine Complex.ext (by simp) ?_
    have h1 := im_comb_clu (Φ := Φ) (a := a) (c := 0) (μ := μ) (x := 0)
      fun v _ => im_ofReal_clu hΦ 0 v
    have h2 := congrArg Complex.im (h0 0)
    simp only [comb, Complex.add_im, Complex.zero_im, Complex.ofReal_zero] at h1 h2
    simp only [Complex.ofReal_im]
    linarith
  rw [hc] at h0
  -- all coefficients of nodes vanish, since there is no pole
  have h3 : ∀ v, μ v = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨q, hq⟩ := (ih a c.re μ hne hμ).1
    exact hΦ.not_meromorphicOrderAt_neg h0 q hq.2
  have h4 : ∀ x : ℝ, (a : ℂ) * x + (c.re : ℂ) = 0 := by
    intro x
    simpa [comb, h3] using h0 x
  have h5 : c = 0 := by
    rw [hc]
    simpa using h4 0
  refine ⟨?_, h5, h3⟩
  simpa [h5] using h4 1

/-- **What a node reads is not constant near a point.** -/
private theorem arg_not_const_clu (hΦ : N.IsComplexMap Φ) {n : ℕ} (ih : Below_clu N Φ n)
    {u : U} (hu : N.lvl u < n + 1) {p κ : ℂ} (h : ∀ᶠ z in 𝓝[≠] p, N.arg Φ u z = κ) : False := by
  have h1 := coeffs_eq_zero_clu (a := N.w u) (c := N.θ u - κ) (μ := N.ω u) (p := p) hΦ ih
    (fun v hv => by have := N.lt_of_edge u v hv; omega) (by
      filter_upwards [h] with z hz
      rw [← sub_eq_zero.2 hz]
      simp only [arg, comb]
      ring)
  rcases N.parent u with hw | ⟨v, hv⟩
  · exact hw h1.1
  · exact hv (h1.2.2 v)

/-- **A relation `K_s = ρ K_{s'} + iπ κ` between what two nodes read** has `κ = 0` and `ρ ≠ ± 1`. -/
private theorem rel_clu (hΦ : N.IsComplexMap Φ) {n : ℕ} (ih : Below_clu N Φ n)
    {s s' : U} (hss : s ≠ s') (hs : N.lvl s < n + 1) (hs' : N.lvl s' < n + 1) {p : ℂ}
    (ρ : ℚ) (κ : ℝ) (h : ∀ᶠ z in 𝓝[≠] p,
      N.arg Φ s z = (ρ : ℂ) * N.arg Φ s' z + κ * (π * Complex.I)) : κ = 0 ∧ |ρ| ≠ 1 := by
  obtain ⟨h1, h2, h3⟩ := coeffs_eq_zero_clu (a := N.w s - ρ * N.w s')
    (c := N.θ s - ρ * N.θ s' - κ * (π * Complex.I)) (μ := fun v => N.ω s v - ρ * N.ω s' v)
    (p := p) hΦ ih
    (fun v hv => by
      have hv' : N.ω s v ≠ 0 ∨ N.ω s' v ≠ 0 := by
        by_contra hne
        push Not at hne
        exact hv (by simp [hne.1, hne.2])
      rcases hv' with hv' | hv'
      · have := N.lt_of_edge s v hv'; omega
      · have := N.lt_of_edge s' v hv'; omega) (by
      filter_upwards [h] with z hz
      rw [← sub_eq_zero.2 hz]
      simp only [arg, comb]
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib, mul_add, Finset.mul_sum, mul_assoc]
      ring)
  have hre : N.θ s - ρ * N.θ s' = 0 := by
    have := congrArg Complex.re h2
    simpa using this
  have him : κ = 0 := by
    have := congrArg Complex.im h2
    simpa [Real.pi_ne_zero] using this
  refine ⟨him, fun hρ => ?_⟩
  have hρ' : (ρ : ℝ) = 1 ∨ (ρ : ℝ) = -1 := by
    rcases (abs_eq (zero_le_one' ℚ)).1 hρ with h | h
    · left; rw [h]; simp
    · right; rw [h]; simp
  exact N.irreducible s s' hss ρ hρ'
    ⟨by linarith, fun v => by have := h3 v; linarith, by linarith⟩

/-- **A pole of one `Φ_{v₁}` only is a pole of the combination.** -/
private theorem mem_poleSet_clu (hΦ : N.IsComplexMap Φ) {n : ℕ} (ih : Below_clu N Φ n)
    (a c : ℝ) {lam : U → ℝ} (hlvl : ∀ v, lam v ≠ 0 → N.lvl v < n + 1) {x : ℂ}
    (hK : ∀ v, lam v ≠ 0 → AnalyticAt ℂ (N.arg Φ v) x) {v₁ : U} (h₁ : lam v₁ ≠ 0)
    (h0 : Complex.cosh (N.arg Φ v₁ x) = 0)
    (hne : ∀ v, lam v ≠ 0 → v ≠ v₁ → Complex.cosh (N.arg Φ v x) ≠ 0) :
    x ∈ poleSet Φ a c lam := by
  classical
  have hfun : ∀ v, Φ v = fun z => Complex.tanh (N.arg Φ v z) := fun v => funext (hΦ v)
  refine ⟨?_, ?_⟩
  · rintro ⟨v, hv, hbad⟩
    refine hbad ?_
    rw [hfun v]
    exact meromorphicAt_tanh_comp (hK v hv).meromorphicAt
      (not_lt.2 (hK v hv).meromorphicOrderAt_nonneg)
  · -- the term with the pole
    have hpole : meromorphicOrderAt (Φ v₁) x < 0 := by
      rw [hfun v₁]
      refine meromorphicOrderAt_tanh_comp_neg (hK v₁ h₁) h0 fun hcon => ?_
      exact arg_not_const_clu hΦ ih (hlvl v₁ h₁) (hcon.filter_mono nhdsWithin_le_nhds)
    have hterm : meromorphicOrderAt ((lam v₁ : ℂ) • Φ v₁) x < 0 := by
      rwa [meromorphicOrderAt_const_smul_eq_meromorphicOrderAt (Complex.ofReal_ne_zero.2 h₁)]
    -- the other terms
    have hrest : AnalyticAt ℂ (comb Φ a c fun v => if v = v₁ then 0 else (lam v : ℂ)) x := by
      refine analyticAt_comb_clu fun v hv => ?_
      have hv₁ : v ≠ v₁ := fun h => hv (by simp [h])
      have hv0 : lam v ≠ 0 := fun h => hv (by simp [h])
      rw [hfun v]
      exact analyticAt_tanh_comp (hK v hv0) (hne v hv0 hv₁)
    have hsum : (comb Φ a c fun v => (lam v : ℂ)) =
        (lam v₁ : ℂ) • Φ v₁ + comb Φ a c fun v => if v = v₁ then 0 else (lam v : ℂ) := by
      funext z
      have h1 : ∑ v, (lam v : ℂ) * Φ v z = (lam v₁ : ℂ) * Φ v₁ z +
          ∑ v, (if v = v₁ then 0 else (lam v : ℂ)) * Φ v z := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₁),
          ← Finset.add_sum_erase _ (fun v => (if v = v₁ then 0 else (lam v : ℂ)) * Φ v z)
            (Finset.mem_univ v₁)]
        simp only [ite_true, zero_mul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hv)]
      simp only [comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1]
      ring
    rw [hsum, meromorphicOrderAt_add_eq_left_of_lt hrest.meromorphicAt
      (hterm.trans_le hrest.meromorphicOrderAt_nonneg)]
    exact hterm

/-- **Case 1:** no node of the combination has a hidden parent. The combination has a pole. -/
private theorem exists_pole_affine_clu (hΦ : N.IsComplexMap Φ) {n : ℕ} (ih : Below_clu N Φ n)
    (a c : ℝ) {lam : U → ℝ} (hlam : ∃ v, lam v ≠ 0) (hlvl : ∀ v, lam v ≠ 0 → N.lvl v < n + 1)
    (hω : ∀ v, lam v ≠ 0 → ∀ v', N.ω v v' = 0) : (poleSet Φ a c lam).Nonempty := by
  have harg : ∀ v, lam v ≠ 0 → ∀ z, N.arg Φ v z = N.w v * z + N.θ v := by
    intro v hv z
    simp [arg, comb, hω v hv]
  have hw : ∀ v, lam v ≠ 0 → N.w v ≠ 0 := by
    intro v hv
    rcases N.parent v with h | ⟨v', h⟩
    · exact h
    · exact absurd (hω v hv v') h
  -- the functions near infinity, in the coordinate `ζ = 1 / z`
  let h : {v // lam v ≠ 0} → ℂ → ℂ := fun v ζ => N.w v * ζ⁻¹ + N.θ v
  have hinv : MeromorphicAt (fun ζ : ℂ => ζ⁻¹) 0 := (MeromorphicAt.id (0 : ℂ)).fun_inv
  have hmer : ∀ v, MeromorphicAt (h v) 0 := fun v =>
    ((MeromorphicAt.const _ _).fun_mul hinv).fun_add (.const _ _)
  have hpole : ∀ v, meromorphicOrderAt (h v) 0 < 0 := by
    intro v
    rw [← tendsto_cobounded_iff_meromorphicOrderAt_neg (hmer v)]
    have h1 : Tendsto (fun ζ : ℂ => (N.w v : ℂ) * ζ⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) :=
      (tendsto_mul_left_cobounded (Complex.ofReal_ne_zero.2 (hw v v.2))).comp
        tendsto_inv₀_nhdsNE_zero
    exact tendsto_add_const_cobounded _ |>.comp h1
  obtain ⟨v₀, hv₀⟩ := hlam
  obtain ⟨v₁, -, hfr⟩ := exists_frequently_cosh_eq_zero h 0 hmer ⟨⟨v₀, hv₀⟩, hpole _⟩ (by
    intro s s' hss _ ρ κ hrel
    -- a relation near `0` in `ζ` gives one near some `z₀`
    obtain ⟨ζ₀, hζ₀, hne⟩ := ((eventually_nhdsNE_eventually_nhds_iff.2 hrel).and
      (eventually_mem_nhdsWithin : ∀ᶠ ζ : ℂ in 𝓝[≠] 0, ζ ∈ ({0}ᶜ : Set ℂ))).exists
    have hne' : ζ₀⁻¹ ≠ 0 := inv_ne_zero hne
    have hcont : Tendsto (fun z : ℂ => z⁻¹) (𝓝 ζ₀⁻¹) (𝓝 ζ₀) := by
      simpa using (continuousAt_inv₀ hne').tendsto
    refine rel_clu hΦ ih (fun h => hss (Subtype.ext h)) (hlvl s s.2) (hlvl s' s'.2)
      (p := ζ₀⁻¹) ρ κ ?_
    filter_upwards [(hcont.eventually hζ₀).filter_mono nhdsWithin_le_nhds] with z hz
    rw [harg s s.2, harg s' s'.2]
    simpa [h] using hz)
  obtain ⟨ζ, h0, h1⟩ := hfr.exists
  refine ⟨ζ⁻¹, mem_poleSet_clu hΦ ih a c hlvl (fun v hv => ?_) v₁.2 ?_ fun v hv hvv => ?_⟩
  · exact analyticAt_comb_clu fun v' hv' => absurd (by simp [hω v hv v']) hv'
  · rw [harg v₁ v₁.2]
    exact h0
  · rw [harg v hv]
    exact h1 ⟨v, hv⟩ fun h => hvv (congrArg Subtype.val h)

/-- **Case 2, at a pole of a `K_v`:** where all `K_v` of the combination are meromorphic and one has
a pole, the poles of the combination accumulate. -/
private theorem accPt_of_pole_clu (hΦ : N.IsComplexMap Φ) {n : ℕ} (ih : Below_clu N Φ n)
    (a c : ℝ) {lam : U → ℝ} (hlvl : ∀ v, lam v ≠ 0 → N.lvl v < n + 1) {p : ℂ}
    (hp : ∀ v, lam v ≠ 0 → p ∉ badSet Φ (N.ω v)) {v₀ : U} (hv₀ : lam v₀ ≠ 0)
    (hpole : meromorphicOrderAt (N.arg Φ v₀) p < 0) : AccPt p (𝓟 (poleSet Φ a c lam)) := by
  have hmer : ∀ v : {v // lam v ≠ 0}, MeromorphicAt (N.arg Φ v) p := by
    intro v
    refine meromorphicAt_comb_clu fun v' hv' => ?_
    by_contra hbad
    exact hp v v.2 ⟨v', Complex.ofReal_ne_zero.1 hv', hbad⟩
  obtain ⟨v₁, -, hfr⟩ := exists_frequently_cosh_eq_zero (fun v : {v // lam v ≠ 0} => N.arg Φ v) p
    hmer ⟨⟨v₀, hv₀⟩, hpole⟩ fun s s' hss _ ρ κ hrel =>
      rel_clu hΦ ih (fun h => hss (Subtype.ext h)) (hlvl s s.2) (hlvl s' s'.2) ρ κ hrel
  rw [accPt_iff_frequently_nhdsNE]
  have hana : ∀ᶠ z in 𝓝[≠] p, ∀ v : {v // lam v ≠ 0}, AnalyticAt ℂ (N.arg Φ v) z :=
    eventually_all.2 fun v => (hmer v).eventually_analyticAt
  refine (hfr.and_eventually hana).mono ?_
  rintro z ⟨⟨h0, h1⟩, h2⟩
  exact mem_poleSet_clu hΦ ih a c hlvl (fun v hv => h2 ⟨v, hv⟩) v₁.2 h0
    fun v hv hvv => h1 ⟨v, hv⟩ fun h => hvv (congrArg Subtype.val h)

/-- The set `Y`: the points where some function read by a node of the combination is not
meromorphic. -/
private def readSet_clu (N : LineNet U) (Φ : U → ℂ → ℂ) (lam : U → ℝ) : Set ℂ :=
  {z | ∃ v, lam v ≠ 0 ∧ z ∈ badSet Φ (N.ω v)}

/-- They are countably many. -/
private theorem countable_readSet_clu (hΦ : N.IsComplexMap Φ) (lam : U → ℝ) :
    (readSet_clu N Φ lam).Countable := by
  refine (Set.countable_iUnion fun v : U => hΦ.countable_not_meromorphicAt v).mono ?_
  rintro z ⟨v, -, v', -, h⟩
  exact Set.mem_iUnion.2 ⟨v', h⟩

omit [Fintype U] in
/-- They form a closed set. -/
private theorem isClosed_readSet_clu [Finite U] (N : LineNet U) (Φ : U → ℂ → ℂ) (lam : U → ℝ) :
    IsClosed (readSet_clu N Φ lam) := by
  have h1 : ∀ v, IsClosed {z | ¬MeromorphicAt (Φ v) z} := by
    intro v
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    have hz' : MeromorphicAt (Φ v) z := not_not.1 hz
    have h2 : ∀ᶠ y in 𝓝 z, MeromorphicAt (Φ v) y := by
      have h3 := eventually_nhdsWithin_iff.1 hz'.eventually_analyticAt
      filter_upwards [h3] with y hy
      by_cases hyz : y = z
      · rwa [hyz]
      · exact (hy hyz).meromorphicAt
    filter_upwards [h2] with y hy
    exact not_not.2 hy
  have h2 : readSet_clu N Φ lam =
      ⋃ e : {e : U × U // lam e.1 ≠ 0 ∧ N.ω e.1 e.2 ≠ 0}, {z | ¬MeromorphicAt (Φ e.1.2) z} := by
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨v, hv, v', hv', h⟩
      exact ⟨⟨(v, v'), hv, hv'⟩, h⟩
    · rintro ⟨⟨⟨v, v'⟩, hv, hv'⟩, h⟩
      exact ⟨v, hv, v', hv', h⟩
  rw [h2]
  exact isClosed_iUnion_of_finite fun e => h1 _

/-- **Case 2, at a point of `Y`:** where some function read by a node of the combination is not
meromorphic, the poles of the combination accumulate. -/
private theorem accPt_of_mem_readSet_clu (hΦ : N.IsComplexMap Φ) {n : ℕ} (ih : Below_clu N Φ n)
    (a c : ℝ) {lam : U → ℝ} (hlvl : ∀ v, lam v ≠ 0 → N.lvl v < n + 1) {q : ℂ}
    (hq : q ∈ readSet_clu N Φ lam) : AccPt q (𝓟 (poleSet Φ a c lam)) := by
  rw [accPt_iff_nhds]
  intro W hW
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
  -- an isolated point `q'` near `q`
  obtain ⟨q', hq', hqq', ε, hε, hiso⟩ := exists_isolated_of_countable
    (countable_readSet_clu hΦ lam) (isClosed_readSet_clu N Φ lam) hq hr
  obtain ⟨v, hv, hbad⟩ := id hq'
  obtain ⟨v', hv', -⟩ := id hbad
  -- poles `p` of `K_v` accumulate at `q'`
  have hacc := (ih (N.w v) (N.θ v) (N.ω v) ⟨v', hv'⟩ fun u hu => by
    have := N.lt_of_edge v u hu
    have := hlvl v hv
    omega).2 q' hbad
  obtain ⟨p, ⟨hpW, hpP⟩, hpq'⟩ := accPt_iff_nhds.1 hacc
    (Metric.ball q' (min ε (r - dist q' q))) (Metric.ball_mem_nhds _ (lt_min hε (by linarith)))
  rw [Metric.mem_ball, lt_min_iff] at hpW
  have hpY : p ∉ readSet_clu N Φ lam := fun h => hpq' (hiso p h hpW.1)
  have hpq : p ≠ q := fun h => hpY (h ▸ hq)
  have hpr : dist p q < r := by linarith [dist_triangle p q' q, hpW.2]
  -- poles of the combination accumulate at `p`
  have hacc' := accPt_of_pole_clu hΦ ih a c hlvl (p := p) (fun u hu h => hpY ⟨u, hu, h⟩) hv hpP.2
  obtain ⟨y, ⟨hyW, hyP⟩, -⟩ := accPt_iff_nhds.1 hacc'
    (Metric.ball p (min (dist p q) (r - dist p q)))
    (Metric.ball_mem_nhds _ (lt_min (dist_pos.2 hpq) (by linarith)))
  rw [Metric.mem_ball, lt_min_iff] at hyW
  refine ⟨y, ⟨hrW ?_, hyP⟩, ?_⟩
  · rw [Metric.mem_ball]
    linarith [dist_triangle y p q, hyW.2]
  · rintro rfl
    rw [dist_comm] at hyW
    exact lt_irrefl _ hyW.1

/-- **The step of the induction.** -/
private theorem below_succ_clu (hΦ : N.IsComplexMap Φ) {n : ℕ} (ih : Below_clu N Φ n) :
    Below_clu N Φ (n + 1) := by
  intro a c lam hlam hlvl
  have hacc : ∀ q ∈ badSet Φ lam, AccPt q (𝓟 (poleSet Φ a c lam)) := by
    rintro q ⟨v, hv, hbad⟩
    by_cases hq : q ∈ readSet_clu N Φ lam
    · exact accPt_of_mem_readSet_clu hΦ ih a c hlvl hq
    · have hq' : ∀ u, lam u ≠ 0 → q ∉ badSet Φ (N.ω u) := fun u hu h => hq ⟨u, hu, h⟩
      have hK : MeromorphicAt (N.arg Φ v) q := by
        refine meromorphicAt_comb_clu fun v' hv' => ?_
        by_contra hbad'
        exact hq' v hv ⟨v', Complex.ofReal_ne_zero.1 hv', hbad'⟩
      refine accPt_of_pole_clu hΦ ih a c hlvl hq' hv ?_
      by_contra hneg
      refine hbad ?_
      rw [show Φ v = fun z => Complex.tanh (N.arg Φ v z) from funext (hΦ v)]
      exact meromorphicAt_tanh_comp hK hneg
  refine ⟨?_, hacc⟩
  by_cases hω : ∀ v, lam v ≠ 0 → ∀ v', N.ω v v' = 0
  · exact exists_pole_affine_clu hΦ ih a c hlam hlvl hω
  · push Not at hω
    obtain ⟨v, hv, v', hv'⟩ := hω
    obtain ⟨p, hp⟩ := (ih (N.w v) (N.θ v) (N.ω v) ⟨v', hv'⟩ fun u hu => by
      have := N.lt_of_edge v u hu
      have := hlvl v hv
      omega).1
    have hp' : AccPt p (𝓟 (poleSet Φ a c lam)) := by
      by_cases hpY : p ∈ readSet_clu N Φ lam
      · exact accPt_of_mem_readSet_clu hΦ ih a c hlvl hpY
      · exact accPt_of_pole_clu hΦ ih a c hlvl (fun u hu h => hpY ⟨u, hu, h⟩) hv hp.2
    exact (accPt_iff_frequently_nhdsNE.1 hp').exists

/-- **A combination with some `lam_v ≠ 0` has a pole, and its poles accumulate where some `Φ_v` with
`lam_v ≠ 0` is not meromorphic.** -/
theorem clusters (hΦ : N.IsComplexMap Φ) (a c : ℝ) (lam : U → ℝ) (hlam : ∃ v, lam v ≠ 0) :
    (poleSet Φ a c lam).Nonempty ∧ ∀ q ∈ badSet Φ lam, AccPt q (𝓟 (poleSet Φ a c lam)) := by
  have H : ∀ n, Below_clu N Φ n := by
    intro n
    induction n with
    | zero => exact fun _ _ μ ⟨v, hv⟩ hμ => absurd (hμ v hv) (Nat.not_lt_zero _)
    | succ n ih => exact below_succ_clu hΦ ih
  exact H (Finset.univ.sup N.lvl + 1) a c lam hlam fun v _ =>
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ v))

/-- **If `a x + ∑_v lam_v φ_v(x) + c = 0` for all real `x`, every `lam_v` is zero:** the functions
of the nodes are linearly independent modulo the affine functions of the input. -/
theorem eq_zero_of_forall_real (N : LineNet U) {φ : U → ℝ → ℝ} (hφ : N.IsRealMap φ) {a c : ℝ}
    {lam : U → ℝ} (h : ∀ x, a * x + ∑ v, lam v * φ v x + c = 0) (v : U) : lam v = 0 := by
  obtain ⟨Φ, hΦ⟩ := N.exists_isComplexMap
  by_contra hv
  obtain ⟨q, hq⟩ := (clusters hΦ a c lam ⟨v, hv⟩).1
  refine hΦ.not_meromorphicOrderAt_neg (fun x => ?_) q hq.2
  simp only [comb, hΦ.ofReal hφ]
  exact_mod_cast h x

end LineNet

end Skips
