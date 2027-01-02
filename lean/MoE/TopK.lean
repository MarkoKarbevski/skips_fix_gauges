import MoE.Pattern
import MoE.Rules
import MoE.RoutedCount
import MoE.Skipless

/-!
# Mixtures of experts with top-`k` routing

The router computes the logits `z = v_t R` of the token `t`, and the token uses the `k` experts with
the largest logits. Where two logits tie at the border, any choice is allowed.

* `TopK X k`: a rule that selects `k` largest logits (all experts if there are at most `k`);
  `TopK.NoTie z`: every selected logit is larger than every other one.
* `topkMoE`: the layer, as one that chooses a pattern (`MoE/Routed.lean`): the pattern is the
  selection `σ : T → Finset X`.
* `topkMoE_good`, `topkMoE_goodSkipless`: it has the properties that the count uses in networks with
  and without skips, with the symmetries `moeSym` of the selections that occur. Without skips the
  selections have to be connected by shared hidden units (`Connected`).
* `ae_admissible`: **ties are exceptional:** for almost all weights, a given input with nonzero rows
  has no tie in any layer.
-/

namespace MoE

open Matrix HyperLatent LinearHybrid Filter Topology MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T X J d : Type} [Fintype T] [Fintype X] [Fintype J] [Fintype d]

/-! ### The selection -/

/-- **A rule that selects `k` largest logits.** -/
structure TopK (X : Type) [Fintype X] (k : ℕ) where
  sel : (X → ℝ) → Finset X
  card_sel : ∀ z, (sel z).card = min k (Fintype.card X)
  largest : ∀ z, ∀ x ∈ sel z, ∀ y ∉ sel z, z y ≤ z x

namespace TopK

variable {k : ℕ}

/-- **No tie at the border of the selection.** -/
def NoTie (r : TopK X k) (z : X → ℝ) : Prop := ∀ x ∈ r.sel z, ∀ y ∉ r.sel z, z y < z x

/-- There is such a rule: take a set of this size with the largest sum of logits. -/
theorem nonempty_topK (X : Type) [Fintype X] (k : ℕ) : Nonempty (TopK X k) := by
  classical
  have h : ∀ z : X → ℝ, ∃ S : Finset X, S.card = min k (Fintype.card X) ∧
      ∀ x ∈ S, ∀ y ∉ S, z y ≤ z x := by
    intro z
    obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
      (Finset.powersetCard (min k (Fintype.card X)) (Finset.univ : Finset X))
        (fun S => ∑ x ∈ S, z x) (Finset.powersetCard_nonempty.2 (min_le_right _ _))
    have hc := (Finset.mem_powersetCard.1 hS).2
    refine ⟨S, hc, fun x hx y hy => ?_⟩
    have hy' : y ∉ S.erase x := fun h => hy (Finset.mem_of_mem_erase h)
    have h1 := hmax (insert y (S.erase x)) (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
      rw [Finset.card_insert_of_notMem hy', Finset.card_erase_add_one hx, hc]⟩)
    simp only [Finset.sum_insert hy', ← Finset.add_sum_erase S z hx] at h1
    linarith
  choose sel h1 h2 using h
  exact ⟨⟨sel, h1, h2⟩⟩

/-- **Without a tie the selection is locally constant.** -/
theorem eventually_sel (r : TopK X k) {z : X → ℝ} (hz : r.NoTie z) :
    ∀ᶠ z' in 𝓝 z, r.NoTie z' ∧ r.sel z' = r.sel z := by
  classical
  have h1 : ∀ᶠ z' : X → ℝ in 𝓝 z, ∀ x ∈ r.sel z, ∀ y ∉ r.sel z, z' y < z' x := by
    have h2 : ∀ x y : X, ∀ᶠ z' : X → ℝ in 𝓝 z, x ∈ r.sel z → y ∉ r.sel z → z' y < z' x := by
      intro x y
      by_cases h : x ∈ r.sel z ∧ y ∉ r.sel z
      · filter_upwards [((continuous_apply y).continuousAt).eventually_lt
          ((continuous_apply x).continuousAt) (hz x h.1 y h.2)] with z' hz' _ _
        exact hz'
      · exact Eventually.of_forall fun z' hx hy => absurd ⟨hx, hy⟩ h
    filter_upwards [eventually_all.2 fun x => eventually_all.2 fun y => h2 x y]
      with z' hz' x hx y hy
    exact hz' x y hx hy
  filter_upwards [h1] with z' hz'
  -- two sets of the same size with this property are equal
  have h3 : r.sel z ⊆ r.sel z' := by
    intro x hx
    by_contra hx'
    have h4 : ¬ r.sel z' ⊆ r.sel z := fun h5 => by
      have h6 := Finset.eq_of_subset_of_card_le h5 (by rw [r.card_sel, r.card_sel])
      exact hx' (h6 ▸ hx)
    obtain ⟨y, hy, hy'⟩ := Finset.not_subset.1 h4
    exact absurd (hz' x hx y hy') (not_lt.2 (r.largest z' y hy x hx'))
  have h4 := Finset.eq_of_subset_of_card_le h3 (by rw [r.card_sel, r.card_sel])
  refine ⟨fun x hx y hy => ?_, h4.symm⟩
  rw [← h4] at hx hy
  exact hz' x hx y hy

end TopK

/-! ### The layer -/

/-- **A mixture-of-experts layer with top-`k` routing** and SwiGLU experts (`a = SiLU`) or GLU
experts (`a` the sigmoid): the pattern is the selection of the experts for every token. -/
noncomputable def topkMoE (T : Type) [Fintype T] (d : Type) [Fintype d] (a : Act) (g : Gating X)
    {k : ℕ} (r : TopK X k) (ex : J → X) : Routed T d where
  In := Matrix d X ℝ × (Matrix d J ℝ × Matrix d J ℝ)
  w := J
  Pat := T → Finset X
  f σ := (gluMoE d a g σ ex).f
  route R v t := r.sel ((v * R.1) t)
  calm R v := ∀ t, r.NoTie ((v * R.1) t)

/-- The sets of experts that occur in the selections `𝒬`. -/
def selected (𝒬 : Set (T → Finset X)) : Set (Finset X) := {S | ∃ σ ∈ 𝒬, ∃ t, σ t = S}

/-- **The number of symmetries** of the layer, for the selections that occur. -/
noncomputable def topkSym (g : Gating X) (ex : J → X) (d : ℕ) (𝒬 : Set (T → Finset X)) : ℕ :=
  moeSym g ex (selected 𝒬) d

omit [Fintype T] [Fintype X] in
theorem selected_range {ι : Type} (π : ι → T → Finset X) :
    selected (Set.range π) = Set.range fun p : ι × T => π p.1 p.2 := by
  ext S
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, t, rfl⟩
    exact ⟨(i, t), rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, ⟨p.1, rfl⟩, p.2, rfl⟩

variable {a : Act} {g : Gating X} {k : ℕ} {r : TopK X k} {ex : J → X}

/-- On a batch of inputs the layer is a mixture of experts on more tokens. -/
theorem topkMoE_batch {ι : Type} [Fintype ι] (π : ι → T → Finset X) :
    (topkMoE T d a g r ex).batch π = gluMoE d a g (fun p : ι × T => π p.1 p.2) ex := rfl

theorem topkMoE_fixed (σ : T → Finset X) :
    (topkMoE T d a g r ex).fixed σ = gluMoE d a g σ ex := rfl

theorem topkMoE_calm [Nonempty T] [Nonempty d] : (topkMoE T d a g r ex).Calm where
  analytic σ := (moe_hasSymmetries (a := a) (g := g) (σ := σ) (ex := ex) (d := d)).analytic
  analytic_batch n π := (moe_hasSymmetries (T := Fin (n + 1) × T) (a := a) (g := g)
    (σ := fun p => π p.1 p.2) (ex := ex) (d := d)).analytic
  calm_nhds R v h := by
    have h1 : ∀ t, ∀ᶠ p : (topkMoE T d a g r ex).In × Matrix T d ℝ in 𝓝 (R, v),
        r.NoTie ((p.2 * p.1.1) t) ∧ r.sel ((p.2 * p.1.1) t) = r.sel ((v * R.1) t) := by
      intro t
      have h2 : Continuous fun p : (Matrix d X ℝ × (Matrix d J ℝ × Matrix d J ℝ)) × Matrix T d ℝ =>
          (p.2 * p.1.1) t :=
        (continuous_apply t).comp (continuous_snd.matrix_mul (continuous_fst.comp continuous_fst))
      exact (h2.tendsto (R, v)).eventually (r.eventually_sel (h t))
    filter_upwards [eventually_all.2 h1] with p hp
    exact ⟨fun t => (hp t).1, funext fun t => (hp t).2⟩

private theorem topkMoE_symmetric [Nonempty T] [Nonempty d] (n : ℕ)
    (π : Fin (n + 1) → T → Finset X) : ((topkMoE T d a g r ex).batch π).HasSymmetries
      (topkSym g ex (Fintype.card d) (Set.range π)) := by
  have h1 := moe_hasSymmetries (T := Fin (n + 1) × T) (d := d) (a := a) (g := g) (ex := ex)
    (σ := fun p => π p.1 p.2)
  rw [← selected_range π] at h1
  exact h1

/-- **The layer has the properties that the count with skips uses,** if nothing in the router is
invisible but the motions that no gate sees, and every expert has a hidden unit. -/
theorem topkMoE_good [Nonempty T] [Nonempty d] (hg : ∀ 𝒮, g.Rigid 𝒮 d)
    (hex : Function.Surjective ex) :
    (topkMoE T d a g r ex).Good (topkSym g ex (Fintype.card d)) where
  toCalm := topkMoE_calm
  symmetric n π := topkMoE_symmetric n π
  isolated n π := by
    have h1 := moe_isolated (T := Fin (n + 1) × T) (d := d) (a := a) (g := g) (ex := ex)
      (σ := fun p => π p.1 p.2) (hg _) fun _ x _ => hex x
    rw [← selected_range (fun i => (π i : T → Finset X))] at h1
    exact h1

/-- **The layer has the properties that the count without skips uses,** for SwiGLU experts and
selections that are connected by shared hidden units. -/
theorem topkMoE_goodSkipless [Nonempty T] [Nonempty d] (hg : ∀ 𝒮, g.Rigid 𝒮 d)
    (hex : Function.Surjective ex) :
    (topkMoE T d .silu g r ex).GoodSkipless (topkSym g ex (Fintype.card d))
      fun 𝒬 => Connected (Fintype.card d) ex (selected (T := T) 𝒬) where
  toCalm := topkMoE_calm
  symmetric n π := topkMoE_symmetric n π
  chained n π hok := by
    have h0 : Connected (Fintype.card d) ex (selected (Set.range fun i => (π i : T → Finset X))) :=
      hok
    rw [selected_range (fun i => (π i : T → Finset X))] at h0
    have h1 := moe_chained_of_connected (T := Fin (n + 1) × T) (d := d) (g := g) (ex := ex)
      (σ := fun p => π p.1 p.2) (hg _) hex h0
    rw [← selected_range (fun i => (π i : T → Finset X))] at h1
    exact h1

/-! ### Ties are exceptional -/

/-- **A layer whose ties are exceptional:** there are finitely many analytic functions of the inner
weights and the input such that the choice is calm where none of them vanishes, and for every input
with nonzero rows, each of them does not vanish at some weights. -/
def Routed.FewTies (s : Routed T d) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (τ : ι → s.In × Matrix T d ℝ → ℝ),
    (∀ i, AnalyticOnNhd ℝ (τ i) Set.univ) ∧ (∀ R v, (∀ i, τ i (R, v) ≠ 0) → s.calm R v) ∧
      ∀ i v, (∀ t, v t ≠ 0) → ∃ R, τ i (R, v) ≠ 0

theorem topkMoE_fewTies : (topkMoE T d a g r ex).FewTies := by
  classical
  refine ⟨T × {p : X × X // p.1 ≠ p.2}, inferInstance,
    fun i x => (x.2 * x.1.1) i.1 i.2.1.1 - (x.2 * x.1.1) i.1 i.2.1.2, fun i x _ => ?_,
      fun R v h t x hx y hy => ?_, fun i v hv => ?_⟩
  · have h1 : ∀ c, AnalyticAt ℝ (fun x : (Matrix d X ℝ × (Matrix d J ℝ × Matrix d J ℝ))
        × Matrix T d ℝ => (x.2 * x.1.1) i.1 c) x := fun c =>
      analyticAt_entry (analyticAt_matrix_mul analyticAt_snd
        (analyticAt_fst.comp analyticAt_fst)) i.1 c
    exact (h1 _).fun_sub (h1 _)
  · -- different logits are ordered strictly
    have hne : x ≠ y := fun h1 => hy (h1 ▸ hx)
    exact lt_of_le_of_ne (r.largest _ x hx y hy) fun h1 =>
      h (t, ⟨(x, y), hne⟩) (sub_eq_zero.2 h1.symm)
  · -- the router with the column `v_t` at the expert `x` and zeros elsewhere
    refine ⟨((Matrix.of fun j x => if x = i.2.1.1 then v i.1 j else 0), 0), ?_⟩
    show ∑ j, v i.1 j * (if i.2.1.1 = i.2.1.1 then v i.1 j else 0)
      - ∑ j, v i.1 j * (if i.2.1.2 = i.2.1.1 then v i.1 j else 0) ≠ 0
    have h1 : i.2.1.2 ≠ i.2.1.1 := Ne.symm i.2.2
    simp only [ite_true, ite_eq_right h1, mul_zero, Finset.sum_const_zero, sub_zero]
    exact fun h2 => hv i.1 (dotProduct_self_eq_zero.1 h2)

omit [Fintype T] in
/-- Nonzero rows stay nonzero under the normalizations. -/
theorem map_row_ne_zero {ν : Normalization} (hν : ν.Pos) {v : Matrix T d ℝ} (h : ∀ t, v t ≠ 0)
    (t : T) : ν.map v t ≠ 0 := by
  cases ν with
  | none => exact h t
  | rms ε =>
    have hε : 0 < ε := hν
    have h1 : 0 ≤ (v t ⬝ᵥ v t) / (Fintype.card d : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun j _ => mul_self_nonneg (v t j)) (Nat.cast_nonneg _)
    exact smul_ne_zero (inv_ne_zero (Real.sqrt_ne_zero'.2 (by linarith))) (h t)

/-- **Ties are exceptional:** for almost all weights, a given input with nonzero rows has no tie in
any layer of a network with skips. -/
theorem ae_admissible {dIn dOut : Type} [Fintype dIn] [Fintype dOut] {L : ℕ}
    {s : Fin L → Routed T d} {χ : HiddenNorm L} [Nonempty d]
    (han : ∀ ℓ π, AnalyticOnNhd ℝ (fun p : ((s ℓ).fixed π).Wt × Matrix T d ℝ =>
      ((s ℓ).fixed π).out p.1 p.2) Set.univ) (hs : ∀ ℓ, (s ℓ).FewTies) (hχ : χ.Pos)
    {x₀ : Matrix T dIn ℝ} (hx₀ : ∀ t, x₀ t ≠ 0)
    (μ : Measure (NetParams d dIn dOut (RoutedWts s))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Admissible true s χ θ x₀ := by
  classical
  choose ι hfin τ hτa hτc hτn using hs
  -- an embedding that keeps the rows of `x₀` nonzero
  obtain ⟨E, hE⟩ : ∃ E : Matrix dIn d ℝ, ∀ t, (x₀ * E) t ≠ 0 := by
    obtain ⟨e, he⟩ := (Generically.all (E := dIn → ℝ) (P := fun t e => x₀ t ⬝ᵥ e ≠ 0) fun t =>
      ⟨fun e => x₀ t ⬝ᵥ e, fun e _ => Finset.analyticAt_fun_sum _ fun i _ =>
        analyticAt_const.fun_mul (analyticAt_pi_iff.1 analyticAt_id i),
          ⟨x₀ t, fun h => hx₀ t (dotProduct_self_eq_zero.1 h)⟩, fun _ h => h⟩).exists_mem
    obtain ⟨i₀⟩ := ‹Nonempty d›
    refine ⟨Matrix.of fun i _ => e i, fun t h => he t ?_⟩
    exact congrFun h i₀
  -- for fixed patterns `π` no function `τ` vanishes, at almost all weights
  have h1 : ∀ᵐ θ ∂μ, ∀ (π : ∀ ℓ, (s ℓ).Pat) (ℓ : Fin L) (i : ι ℓ), τ ℓ i ((θ.2.1 ℓ).1,
      χ.map ℓ.castSucc (fixedHidden true s χ π θ x₀ ℓ.castSucc)) ≠ 0 := by
    refine ae_all_iff.2 fun π => ae_all_iff.2 fun ℓ => ?_
    have := hfin ℓ
    refine ae_all_iff.2 fun i => ?_
    refine Generically.ae (E := NetParams d dIn dOut (RoutedWts s)) ⟨fun θ => τ ℓ i ((θ.2.1 ℓ).1,
      χ.map ℓ.castSucc (fixedHidden true s χ π θ x₀ ℓ.castSucc)), ?_, ?_, fun _ h => h⟩ μ
    · have h2 : AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (RoutedWts s) => (θ.2.1 ℓ).1)
          Set.univ := analyticOnNhd_fst.comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (s ℓ).Wt) ℓ).analyticOnNhd _).comp
          analyticOnNhd_netMid (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)
      have h3 := (Normalization.analyticOnNhd_map (T := T) (d := d) (hχ ℓ.castSucc)).comp
        (analyticOnNhd_residualHidden (dOut := dOut) (fun ℓ => han ℓ (π ℓ)) hχ x₀ ℓ.castSucc)
          (Set.mapsTo_univ _ _)
      exact (hτa ℓ i).comp (h2.prod h3) (Set.mapsTo_univ _ _)
    · -- with zero writes every hidden state is `x₀ E`
      obtain ⟨R, hR⟩ := hτn ℓ i (χ.map ℓ.castSucc (x₀ * E)) (map_row_ne_zero (hχ _) hE)
      let θ₀ : NetParams d dIn dOut (RoutedWts s) :=
        (E, Pi.single (M := fun ℓ => (s ℓ).Wt) ℓ (R, 0), 0)
      have h2 : ∀ ℓ' : Fin L, (θ₀.2.1 ℓ').2 = 0 := by
        intro ℓ'
        by_cases h : ℓ' = ℓ
        · subst h
          exact congrArg Prod.snd (Pi.single_eq_same (M := fun ℓ => (s ℓ).Wt) ℓ' (R, 0))
        · exact congrArg Prod.snd (Pi.single_eq_of_ne (M := fun ℓ => (s ℓ).Wt) h (R, 0))
      have h3 : ∀ m : Fin (L + 1), fixedHidden true s χ π θ₀ x₀ m = x₀ * E := by
        intro m
        induction m using Fin.induction with
        | zero => rfl
        | succ m ih =>
          rw [fixedHidden, netHidden_succ, ← fixedHidden, ih]
          have h4 : ∀ v, lyr (fun ℓ => (s ℓ).fixed (π ℓ)) θ₀.2.1 m v
              = (s m).f (π m) (θ₀.2.1 m).1 v * (θ₀.2.1 m).2 := fun _ => rfl
          rw [h4, h2, Matrix.mul_zero]
          exact add_zero _
      refine ⟨θ₀, ?_⟩
      have h4 : (θ₀.2.1 ℓ).1 = R :=
        congrArg Prod.fst (Pi.single_eq_same (M := fun ℓ => (s ℓ).Wt) ℓ (R, 0))
      show τ ℓ i ((θ₀.2.1 ℓ).1, χ.map ℓ.castSucc (fixedHidden true s χ π θ₀ x₀ ℓ.castSucc)) ≠ 0
      rw [h3, h4]
      exact hR
  filter_upwards [h1] with θ hθ ℓ
  refine hτc ℓ _ _ fun i => ?_
  rw [layerInput, routedHidden_eq_self]
  exact hθ (patternAt true s χ θ x₀) ℓ i

end MoE
