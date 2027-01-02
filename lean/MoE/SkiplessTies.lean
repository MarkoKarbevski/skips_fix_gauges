import MoE.Gain

/-!
# Inputs without ties in networks without skips

The functional dimension of a network with top-`k` routing is taken over the inputs without ties.
Here is the proof that **at almost all weights there is such an input also without skips**
(`ae_exists_admissible_skipless`), if every token attends to itself.

The input has equal rows. Then the rows of every hidden state are equal, and all tokens select the
same experts. For a fixed choice of experts in every layer, the difference of two logits is analytic
in the weights, and for some weights it does not vanish, because every layer can send a nonzero row
to a nonzero row (`Flows`).
-/

namespace MoE

open Matrix HyperLatent LinearHybrid Filter Topology MeasureTheory
open scoped Matrix.Norms.Elementwise

/-- **The matrix whose rows are all `u`.** -/
def rows (T : Type) {m : Type} (u : m → ℝ) : Matrix T m ℝ := Matrix.of fun _ => u

theorem rows_mul {T d m : Type} [Fintype d] (u : d → ℝ) (M : Matrix d m ℝ) :
    rows T u * M = rows T (u ᵥ* M) := rfl

theorem map_rows {T d : Type} [Fintype d] (ν : Normalization) (u : d → ℝ) :
    ∃ u', ν.map (rows T u) = rows T u' := by
  cases ν with
  | none => exact ⟨u, rfl⟩
  | rms ε => exact ⟨(Normalization.rms ε).map (rows Unit u) (), Matrix.ext fun _ _ => rfl⟩

/-- **What the argument uses of a layer,** for the patterns with the property `ok`: these are all
patterns that it chooses at equal rows, it maps equal rows to equal rows, and for every row `u ≠ 0`
there are inner weights at which some unit does not vanish at any token. -/
structure Flows {T d : Type} (s : Routed T d) (ok : s.Pat → Prop) : Prop where
  route : ∀ R u, ok (s.route R (rows T u))
  equal : ∀ π, ok π → ∀ R u, ∃ w, s.f π R (rows T u) = rows T w
  alive : ∀ π, ok π → ∀ u, u ≠ 0 → ∃ (R : s.In) (j : s.w), ∀ t, s.f π R (rows T u) t j ≠ 0

section Layers

variable {T d : Type} [Fintype T] [Fintype d]

omit [Fintype T] in
/-- Weights of a layer that send the row `u ≠ 0` to a nonzero row. -/
private theorem Flows.exists_wt {s : Routed T d} {ok : s.Pat → Prop} [Nonempty T] [Nonempty d]
    (h : Flows s ok) {π : s.Pat} (hπ : ok π) (u : d → ℝ) :
    ∃ q : s.Wt, u ≠ 0 → ∃ w, w ≠ 0 ∧ s.f π q.1 (rows T u) * q.2 = rows T w := by
  classical
  by_cases hu : u = 0
  · exact ⟨0, fun h => absurd hu h⟩
  obtain ⟨R, j, hj⟩ := h.alive π hπ u hu
  obtain ⟨w, hw⟩ := h.equal π hπ R u
  obtain ⟨t⟩ := ‹Nonempty T›
  obtain ⟨i⟩ := ‹Nonempty d›
  refine ⟨(R, Matrix.of fun j' _ => if j' = j then 1 else 0), fun _ => ⟨_, fun h0 => hj t ?_,
    (congrArg (· * _) hw).trans (rows_mul w _)⟩⟩
  have h1 : ∑ j', w j' * (if j' = j then (1 : ℝ) else 0) = 0 := congrFun h0 i
  rw [Finset.sum_eq_single j (fun j' _ hj' => by rw [ite_eq_right hj', mul_zero])
    fun h => absurd (Finset.mem_univ j) h, ite_eq_left rfl, mul_one] at h1
  have h2 : s.f π R (rows T u) t j = w j := by rw [hw]; rfl
  exact h2.trans h1

/-- A column that has the product `1` with `u`. -/
private theorem exists_column {u : d → ℝ} (hu : u ≠ 0) : ∃ c : d → ℝ, ∑ i, u i * c i = 1 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  refine ⟨Pi.single i (u i)⁻¹, ?_⟩
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
    fun h => absurd (Finset.mem_univ i) h, Pi.single_eq_same]
  exact mul_inv_cancel₀ hi

omit [Fintype T] in
private theorem flows_mlp {σ : ℝ → ℝ} (hσ : σ 1 ≠ 0) {hid : Type} [Fintype hid] [Nonempty hid] :
    Flows (ordinary (mlpLayer T d σ hid)) fun _ => True where
  route _ _ := trivial
  equal _ _ G u := ⟨fun j => σ ((u ᵥ* G) j), rfl⟩
  alive _ _ u hu := by
    obtain ⟨c, hc⟩ := exists_column hu
    obtain ⟨j⟩ := ‹Nonempty hid›
    refine ⟨(Matrix.of fun i _ => c i : Matrix d hid ℝ), j, fun _ => ?_⟩
    show σ (∑ i, u i * c i) ≠ 0
    rw [hc]
    exact hσ

omit [Fintype T] in
private theorem flows_gated {σ : ℝ → ℝ} (hσ : σ 1 ≠ 0) {hid : Type} [Fintype hid]
    [Nonempty hid] : Flows (ordinary (gatedLayer T d σ hid)) fun _ => True where
  route _ _ := trivial
  equal _ _ G u := ⟨fun j => σ ((u ᵥ* G.1) j) * (u ᵥ* G.2) j, rfl⟩
  alive _ _ u hu := by
    obtain ⟨c, hc⟩ := exists_column hu
    obtain ⟨j⟩ := ‹Nonempty hid›
    refine ⟨((Matrix.of fun i _ => c i, Matrix.of fun i _ => c i) :
      Matrix d hid ℝ × Matrix d hid ℝ), j, fun _ => ?_⟩
    show σ (∑ i, u i * c i) * ∑ i, u i * c i ≠ 0
    rw [hc, mul_one]
    exact hσ

/-- The weights of a softmax have the sum `1`. -/
private theorem sum_attnWeights {sees : T → T → Prop} [DecidableRel sees] (hrefl : ∀ t, sees t t)
    (Z : Matrix T T ℝ) (t : T) : ∑ s, Skips.attnWeights sees Z t s = 1 := by
  have hS : 0 < ∑ s', if sees t s' then Real.exp (Z t s') else 0 :=
    Finset.sum_pos' (fun s' _ => by split_ifs <;> positivity)
      ⟨t, Finset.mem_univ _, by simp only [hrefl t, ite_true]; exact Real.exp_pos _⟩
  have h1 : ∀ s, Skips.attnWeights sees Z t s = (if sees t s then Real.exp (Z t s) else 0)
      / ∑ s', if sees t s' then Real.exp (Z t s') else 0 := by
    intro s
    simp only [Skips.attnWeights, Matrix.of_apply]
    split_ifs
    · rfl
    · rw [zero_div]
  simp only [h1, ← Finset.sum_div, div_self hS.ne']

private theorem flows_attention {sees : T → T → Prop} [DecidableRel sees]
    (hrefl : ∀ t, sees t t) {H dh : Type} [Fintype H] [Fintype dh] [Nonempty (H × dh)]
    {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ} :
    Flows (ordinary (attentionLayer d sees H dh K b)) fun _ => True := by
  have h1 : ∀ (R : (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)) (u : d → ℝ)
      (t : T) (p : H × dh), attentionMap sees K b R (rows T u) t p = (u ᵥ* R.2.2 p.1) p.2 := by
    intro R u t p
    show ∑ s, Skips.attnWeights sees _ t s * (u ᵥ* R.2.2 p.1) p.2 = _
    rw [← Finset.sum_mul, sum_attnWeights hrefl, one_mul]
  refine ⟨fun _ _ => trivial, fun _ _ R u => ⟨fun p => (u ᵥ* R.2.2 p.1) p.2, ?_⟩,
    fun _ _ u hu => ?_⟩
  · exact Matrix.ext fun t p => h1 R u t p
  · obtain ⟨c, hc⟩ := exists_column hu
    obtain ⟨p⟩ := ‹Nonempty (H × dh)›
    refine ⟨((0, 0, fun _ => Matrix.of fun i _ => c i) :
      (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)), p, fun t => ?_⟩
    have h2 := h1 (0, 0, fun _ => Matrix.of fun i _ => c i) u t p
    refine fun h3 => one_ne_zero ((hc.symm.trans ?_ : (1 : ℝ) = 0))
    exact h2.symm.trans h3

private theorem silu_one : Skips.silu 1 ≠ 0 :=
  (div_pos one_pos (add_pos one_pos (Real.exp_pos _))).ne'

/-- A mixture of experts, for the patterns in which all tokens select the same nonempty set. -/
private theorem flows_experts {X J : Type} [Fintype X] [Fintype J] [Nonempty X] {g : Gating X}
    {k : ℕ} (hk : 1 ≤ k) (r : TopK X k) {ex : J → X} (hex : Function.Surjective ex) :
    Flows (topkMoE T d .silu g r ex) fun π => ∃ S : Finset X, S.Nonempty ∧ π = fun _ => S where
  route R u := ⟨r.sel (u ᵥ* R.1), by
    rw [← Finset.card_pos, r.card_sel]
    exact lt_min hk Fintype.card_pos, rfl⟩
  equal := by
    rintro _ ⟨S, -, rfl⟩ R u
    exact ⟨fun j => g.p S (u ᵥ* R.1) (ex j) * (Skips.silu ((u ᵥ* R.2.1) j) * (u ᵥ* R.2.2) j), rfl⟩
  alive := by
    rintro _ ⟨S, ⟨x, hx⟩, rfl⟩ u hu
    obtain ⟨c, hc⟩ := exists_column hu
    obtain ⟨j, hj⟩ := hex x
    refine ⟨((0, (Matrix.of fun i _ => c i, Matrix.of fun i _ => c i)) :
      Matrix d X ℝ × (Matrix d J ℝ × Matrix d J ℝ)), j, fun _ => ?_⟩
    show g.p S (u ᵥ* (0 : Matrix d X ℝ)) (ex j)
      * (Skips.silu (∑ i, u i * c i) * ∑ i, u i * c i) ≠ 0
    rw [hc, mul_one, Matrix.vecMul_zero]
    exact mul_ne_zero (g.ne_zero S _ (hj ▸ hx)) silu_one

/-- **All layers in the scope without skips have the property.** -/
theorem MoEKind.exists_flows (κ : MoEKind T) (hd : 2 ≤ Fintype.card d) {t : T}
    (h : κ.SkiplessScope d t) : ∃ ok, Flows (κ.routed d) ok := by
  cases κ with
  | ordinary κ =>
    obtain ⟨h, hs⟩ := h
    cases κ with
    | attention sees H dh K b Rot =>
      have h2 : Nonempty (H × dh) := Fintype.card_pos_iff.1 (by
        rw [Fintype.card_prod]
        exact lt_of_lt_of_le (by omega) (hd.trans h.2.1))
      exact ⟨_, flows_attention hs⟩
    | tanh hid =>
      have h2 : Nonempty hid := Fintype.card_pos_iff.1 (lt_of_lt_of_le (by omega) (hd.trans h))
      refine ⟨_, flows_mlp ?_⟩
      rw [Real.tanh_eq_sinh_div_cosh]
      exact (div_pos (Real.sinh_pos_iff.2 one_pos) (Real.cosh_pos 1)).ne'
    | gelu hid =>
      have h2 : Nonempty hid := Fintype.card_pos_iff.1 (lt_of_lt_of_le (by omega) (hd.trans h))
      exact ⟨_, flows_mlp (mul_pos one_pos (Skips.gaussCdf_pos 1)).ne'⟩
    | swiglu hid =>
      have h2 : Nonempty hid := Fintype.card_pos_iff.1 (lt_of_lt_of_le (by omega) (hd.trans h))
      exact ⟨_, flows_gated silu_one⟩
    | geglu hid =>
      have h2 : Nonempty hid := Fintype.card_pos_iff.1 (lt_of_lt_of_le (by omega) (hd.trans h))
      exact ⟨_, flows_gated (mul_pos one_pos (Skips.gaussCdf_pos 1)).ne'⟩
    | mla => exact hs.elim
    | mlaDirect => exact hs.elim
  | experts ρ X J k r ex =>
    have : Nonempty X := h.1
    exact ⟨_, flows_experts h.2.2.1 r h.2.1⟩

end Layers

/-! ### The network -/

variable {T d dIn dOut : Type} [Fintype T] [Nonempty T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {L : ℕ}

/-- **Without skips, at almost all weights there is an input without ties,** for layers with the
property `Flows`. -/
theorem ae_exists_admissible_of_flows [Nonempty d] [Nonempty dIn] {s : Fin L → Routed T d}
    {χ : HiddenNorm L} (ok : ∀ ℓ, (s ℓ).Pat → Prop) (hs : ∀ ℓ, Flows (s ℓ) (ok ℓ))
    (hcalm : ∀ ℓ, (s ℓ).Calm) (hf : ∀ ℓ, (s ℓ).FewTies) (hχ : χ.Pos)
    (μ : Measure (NetParams d dIn dOut (RoutedWts s))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ x, Admissible false s χ θ x := by
  classical
  choose ι hfin τ hτa hτc hτn using hf
  obtain ⟨t₀⟩ := id ‹Nonempty T›
  let x₀ : Matrix T dIn ℝ := rows T fun _ => 1
  have hne : ∀ u : d → ℝ, u ≠ 0 → ∀ ℓ, ∃ u', u' ≠ 0 ∧ χ.map ℓ (rows T u) = rows T u' := by
    intro u hu ℓ
    obtain ⟨u', hu'⟩ := map_rows (T := T) (χ.get ℓ) u
    have h1 := map_row_ne_zero (T := T) (hχ ℓ) (v := rows T u) (fun _ => hu) t₀
    have h2 : (χ.get ℓ).map (rows T u) t₀ = u' := congrFun hu' t₀
    exact ⟨u', h2 ▸ h1, hu'⟩
  -- for fixed patterns with the property `ok` no function `τ` vanishes, at almost all weights
  have h1 : ∀ᵐ θ ∂μ, ∀ (π : ∀ ℓ, (s ℓ).Pat) (ℓ : Fin L) (i : ι ℓ), (∀ ℓ, ok ℓ (π ℓ)) →
      τ ℓ i ((θ.2.1 ℓ).1, χ.map ℓ.castSucc (fixedHidden false s χ π θ x₀ ℓ.castSucc)) ≠ 0 := by
    refine ae_all_iff.2 fun π => ae_all_iff.2 fun ℓ₀ => ?_
    have := hfin ℓ₀
    refine ae_all_iff.2 fun i => ?_
    by_cases hπ : ∀ ℓ, ok ℓ (π ℓ)
    swap
    · exact Eventually.of_forall fun _ h => absurd h hπ
    refine (Generically.ae (E := NetParams d dIn dOut (RoutedWts s)) ⟨fun θ => τ ℓ₀ i
      ((θ.2.1 ℓ₀).1, χ.map ℓ₀.castSucc (fixedHidden false s χ π θ x₀ ℓ₀.castSucc)), ?_, ?_,
        fun _ h => h⟩ μ).mono fun _ h _ => h
    · have h2 : AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (RoutedWts s) => (θ.2.1 ℓ₀).1)
          Set.univ := analyticOnNhd_fst.comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (s ℓ).Wt) ℓ₀).analyticOnNhd _).comp
          analyticOnNhd_netMid (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)
      have h3 : AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (RoutedWts s) =>
          fixedHidden false s χ π θ x₀ ℓ₀.castSucc) Set.univ := fun θ _ =>
        (analyticOnNhd_hidden_joint (b := false) (κ := fun ℓ => (s ℓ).fixed (π ℓ))
          (fun ℓ => (hcalm ℓ).analytic (π ℓ)) hχ ℓ₀.castSucc (θ, x₀) (Set.mem_univ _)).comp_of_eq
            (f := fun θ : NetParams d dIn dOut (RoutedWts s) => (θ, x₀))
              (analyticAt_id.prod analyticAt_const) rfl
      have h4 := (Normalization.analyticOnNhd_map (T := T) (d := d) (hχ ℓ₀.castSucc)).comp h3
        (Set.mapsTo_univ _ _)
      exact (hτa ℓ₀ i).comp (h2.prod h4) (Set.mapsTo_univ _ _)
    · -- weights that depend on the row that the layer reads, one layer after the other
      choose Q hQ using fun ℓ => (hs ℓ).exists_wt (hπ ℓ)
      let E : Matrix dIn d ℝ := Matrix.of fun _ _ => 1
      let Hid := netHidden false (fun ℓ v => (s ℓ).f (π ℓ) (Q ℓ (v t₀)).1 v * (Q ℓ (v t₀)).2)
        χ.map (x₀ * E)
      have hHid : ∀ m, ∃ u : d → ℝ, u ≠ 0 ∧ Hid m = rows T u := by
        intro m
        induction m using Fin.induction with
        | zero =>
          refine ⟨(fun _ => 1) ᵥ* E, fun h => ?_, netHidden_zero _ _ _ _⟩
          obtain ⟨i₀⟩ := ‹Nonempty d›
          have h2 : ∑ _ : dIn, (1 : ℝ) * 1 = 0 := congrFun h i₀
          rw [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
          exact (Nat.cast_ne_zero.2 Fintype.card_ne_zero) h2
        | succ m ih =>
          obtain ⟨u, hu, hm⟩ := ih
          obtain ⟨u', hu', hm'⟩ := hne u hu m.castSucc
          obtain ⟨w, hw, hm''⟩ := hQ m u' hu'
          refine ⟨w, hw, ?_⟩
          have h2 : Hid m.succ = (s m).f (π m)
              (Q m (χ.map m.castSucc (Hid m.castSucc) t₀)).1 (χ.map m.castSucc (Hid m.castSucc))
                * (Q m (χ.map m.castSucc (Hid m.castSucc) t₀)).2 := netHidden_succ _ _ _ _ _
          rw [h2, hm, hm']
          exact hm''
      -- at the layer `ℓ₀` the router for which `τ` does not vanish
      obtain ⟨u, hu, hHu⟩ := hHid ℓ₀.castSucc
      obtain ⟨u', hu', hHu'⟩ := hne u hu ℓ₀.castSucc
      obtain ⟨R, hR⟩ := hτn ℓ₀ i (rows T u') fun _ => hu'
      let w₀ : ∀ ℓ, (s ℓ).Wt := Function.update
        (fun ℓ => Q ℓ (χ.map ℓ.castSucc (Hid ℓ.castSucc) t₀)) ℓ₀ (R, 0)
      let θ₀ : NetParams d dIn dOut (RoutedWts s) := (E, w₀, 0)
      have hsame : ∀ m : Fin (L + 1), m ≤ ℓ₀.castSucc →
          fixedHidden false s χ π θ₀ x₀ m = Hid m := by
        intro m
        induction m using Fin.induction with
        | zero => exact fun _ => (netHidden_zero _ _ _ _).trans (netHidden_zero _ _ _ _).symm
        | succ m ih =>
          intro hm
          have hlt : m < ℓ₀ := by
            have h2 : (m : ℕ) + 1 ≤ ℓ₀ := hm
            exact Fin.lt_def.2 (by omega)
          have h2 := ih (le_trans (Fin.castSucc_lt_succ).le hm)
          have h3 : Hid m.succ = (s m).f (π m)
              (Q m (χ.map m.castSucc (Hid m.castSucc) t₀)).1 (χ.map m.castSucc (Hid m.castSucc))
                * (Q m (χ.map m.castSucc (Hid m.castSucc) t₀)).2 := netHidden_succ _ _ _ _ _
          have h4 : fixedHidden false s χ π θ₀ x₀ m.succ = (s m).f (π m) (θ₀.2.1 m).1
              (χ.map m.castSucc (fixedHidden false s χ π θ₀ x₀ m.castSucc)) * (θ₀.2.1 m).2 :=
            netHidden_succ _ _ _ _ _
          have h5 : θ₀.2.1 m = Q m (χ.map m.castSucc (Hid m.castSucc) t₀) := by
            show w₀ m = _
            simp only [w₀, Function.update_of_ne hlt.ne]
          rw [h4, h3, h5, h2]
      refine ⟨θ₀, ?_⟩
      have h2 : (θ₀.2.1 ℓ₀).1 = R := by
        show (w₀ ℓ₀).1 = R
        simp only [w₀, Function.update_self]
      show τ ℓ₀ i ((θ₀.2.1 ℓ₀).1,
        χ.map ℓ₀.castSucc (fixedHidden false s χ π θ₀ x₀ ℓ₀.castSucc)) ≠ 0
      rw [hsame _ le_rfl, h2, hHu, hHu']
      exact hR
  filter_upwards [h1] with θ hθ
  -- the rows of the hidden states are equal, so the patterns that occur have the property `ok`
  have hrows : ∀ m, ∃ u : d → ℝ, routedHidden false s χ θ x₀ m = rows T u := by
    intro m
    induction m using Fin.induction with
    | zero => exact ⟨(fun _ => 1) ᵥ* θ.1, netHidden_zero _ _ _ _⟩
    | succ m ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨u', hu'⟩ := map_rows (T := T) (χ.get m.castSucc) u
      have h2 : routedHidden false s χ θ x₀ m.succ = (s m).out (θ.2.1 m)
          (χ.map m.castSucc (routedHidden false s χ θ x₀ m.castSucc)) := netHidden_succ _ _ _ _ _
      obtain ⟨w, hw⟩ := (hs m).equal _ ((hs m).route (θ.2.1 m).1 u') (θ.2.1 m).1 u'
      refine ⟨w ᵥ* (θ.2.1 m).2, ?_⟩
      have h3 : χ.map m.castSucc (rows T u) = rows T u' := hu'
      rw [h2, hu, h3, Routed.out, hw, rows_mul]
  have hok : ∀ ℓ, ok ℓ (patternAt false s χ θ x₀ ℓ) := by
    intro ℓ
    obtain ⟨u, hu⟩ := hrows ℓ.castSucc
    obtain ⟨u', hu'⟩ := map_rows (T := T) (χ.get ℓ.castSucc) u
    have h2 : layerInput false s χ θ x₀ ℓ = rows T u' := by
      rw [layerInput, hu]
      exact hu'
    rw [patternAt, h2]
    exact (hs ℓ).route _ _
  refine ⟨x₀, fun ℓ => hτc ℓ _ _ fun i => ?_⟩
  rw [layerInput, routedHidden_eq_self]
  exact hθ (patternAt false s χ θ x₀) ℓ i hok

/-- **Without skips, at almost all weights there is an input without ties,** for networks with
top-`k` mixtures of experts in which every token attends to itself. -/
theorem ae_exists_admissible_skipless (κ : Fin L → MoEKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).SkiplessScope d t)
    (μ : Measure (NetParams d dIn dOut (RoutedWts (moeLayers d κ)))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ x, Admissible false (moeLayers d κ) χ θ x := by
  have hd0 : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hIn0 : Nonempty dIn := Fintype.card_pos_iff.1 (by omega)
  choose ok hok using fun ℓ => (κ ℓ).exists_flows hd (hκ ℓ)
  exact ae_exists_admissible_of_flows ok hok (fun ℓ => ((κ ℓ).goodSkipless hd (hκ ℓ)).toCalm)
    (fun ℓ => (κ ℓ).fewTies) hχ μ

end MoE
