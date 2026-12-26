import HyperLatent.General.Free
import SkipsLean.EqualRows.Separation
import SkipsLean.Network.Attention

/-!
# Softmax weights with general scores are free (Lemma 6, the group (a))

Paper, Appendix B.2, the group (a) of Lemma 6: the attention weights of the heads. "The rates are
the differences of two scores of a token in one head in (a) […]. They are analytic in `u`. […] It is
therefore enough to show for almost all weights that no combination of the rates with integer
coefficients, not all zero, vanishes for all `u`." The authors' library proves this for the bilinear
scores of attention (`SkipsLean/PositionDepth/FreeFamiliesMask.lean`). In latent attention the
scores also pass through the normalizations of the latents, so here it is proved for any analytic
scores.

The weights of a token add up to `1`, so the weight of one token `ref t` to which `t` attends is
given by the others, and the others are the free numbers. A token that attends to no token has none.

The proof: at a dense set of tuples of states no relation between the scores with integer
coefficients holds (`subset_closure_scores_fsm`). There one score of every token is the largest in
every head, and the differences to the others are linearly independent over `ℚ`
(`exists_winner_fsm`). The weights are analytic functions of the small numbers `e^{-λ (difference)}`
(`weights_eq_ofSmall_fsm`), and the separation theorem of the library applies
(`eq_zero_of_generic_fsm`). A state and a head together play the role of a head.
-/

namespace HyperLatent

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

/-! ### Generic tuples of states -/

/-- Helper (Baire): countably many continuous functions on an open set `O`, none of them zero on a
nonempty open part of `O`, are all nonzero on a dense part of `O`. -/
private theorem subset_closure_generic_fsm {E I : Type*} [TopologicalSpace E] [BaireSpace E]
    [Countable I] {O : Set E} (hO : IsOpen O) (F : I → E → ℝ) (hF : ∀ i, ContinuousOn (F i) O)
    (hne : ∀ i, ∀ U ⊆ O, IsOpen U → U.Nonempty → ∃ x ∈ U, F i x ≠ 0) :
    O ⊆ closure (O ∩ {x | ∀ i, F i x ≠ 0}) := by
  let V : I → Set E := fun i => O ∩ {x | F i x ≠ 0} ∪ (closure O)ᶜ
  have hVo : ∀ i, IsOpen (V i) := fun i =>
    ((hF i).isOpen_inter_preimage hO isOpen_ne).union isClosed_closure.isOpen_compl
  have hVd : ∀ i, Dense (V i) := fun i => by
    refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_
    by_cases hxc : x ∈ closure O
    · obtain ⟨z, hz, hFz⟩ := hne i (U ∩ O) Set.inter_subset_right (hU.inter hO)
        (mem_closure_iff.1 hxc U hU hx)
      exact ⟨z, hz.1, Or.inl ⟨hz.2, hFz⟩⟩
    · exact ⟨x, hx, Or.inr hxc⟩
  refine ((dense_iInter_of_isOpen hVo hVd).open_subset_closure_inter hO).trans
    (closure_mono fun x hx => ⟨hx.1, fun i => ?_⟩)
  rcases Set.mem_iInter.1 hx.2 i with h | h
  · exact h.2
  · exact absurd (subset_closure hx.1) h

/-- Helper: a relation between the scores at `m` states with integer coefficients, not all zero,
does not vanish on a nonempty open set of tuples of states: move one state `h_l` whose coefficients
are not all zero, and keep the others fixed. -/
private theorem exists_relation_ne_zero_fsm {X T H : Type*} [TopologicalSpace X] [Fintype T]
    [Fintype H] {sees : T → T → Prop} {sc : H → T → T → X → ℝ} {N : Set X}
    (hind : ∀ κ : H → T → T → ℤ, (∀ i t s, ¬ sees t s → κ i t s = 0) →
      (∀ i t, ∑ s, κ i t s = 0) → κ ≠ 0 → ∀ O ⊆ N, IsOpen O → O.Nonempty → ∀ c : ℝ,
        ∃ h ∈ O, ∑ i, ∑ t, ∑ s, (κ i t s : ℝ) * sc i t s h ≠ c)
    {m : ℕ} (κ : Fin m × H → T → T → ℤ) (hne : κ ≠ 0) (hrow : ∀ k t, ∑ s, κ k t s = 0)
    (hmask : ∀ k t s, ¬ sees t s → κ k t s = 0) {U : Set (Fin m → X)} (hU : IsOpen U)
    (hUN : ∀ h ∈ U, ∀ l, h l ∈ N) (hU0 : U.Nonempty) :
    ∃ h ∈ U, ∑ k, ∑ t, ∑ s, (κ k t s : ℝ) * sc k.2 t s (h k.1) ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ := hU0
  obtain ⟨⟨l, i⟩, hli⟩ := Function.ne_iff.1 hne
  -- the part of the state `l'`
  let G : Fin m → X → ℝ := fun l' z => ∑ i, ∑ t, ∑ s, (κ (l', i) t s : ℝ) * sc i t s z
  have hG : ∀ h : Fin m → X, ∑ k, ∑ t, ∑ s, (κ k t s : ℝ) * sc k.2 t s (h k.1)
      = G l (h l) + ∑ l' ∈ Finset.univ.erase l, G l' (h l') := fun h => by
    rw [Fintype.sum_prod_type, Finset.add_sum_erase _ (fun l' => G l' (h l')) (Finset.mem_univ l)]
  have hup : Continuous fun z : X => Function.update x l z :=
    continuous_const.update l continuous_id
  obtain ⟨z, hz, hz1⟩ := hind (fun i t s => κ (l, i) t s) (fun i => hmask (l, i))
    (fun i => hrow (l, i)) (fun h0 => hli (congrFun h0 i))
    {z | Function.update x l z ∈ U} (fun z hz => by
      have h1 := hUN _ hz l
      rwa [Function.update_self] at h1) (hU.preimage hup)
    ⟨x l, by show Function.update x l (x l) ∈ U; rwa [Function.update_eq_self]⟩
    (-∑ l' ∈ Finset.univ.erase l, G l' (x l'))
  refine ⟨Function.update x l z, hz, fun h0 => hz1 ?_⟩
  rw [hG, Function.update_self, Finset.sum_congr rfl fun l' hl' => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')]] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- **Generic tuples of states:** in an open set of tuples of states, the tuples at which no
relation between the scores with integer coefficients holds are dense. -/
private theorem subset_closure_scores_fsm {X T H : Type*} [TopologicalSpace X] [Fintype T]
    [Fintype H] {sees : T → T → Prop} {sc : H → T → T → X → ℝ} {N : Set X}
    (hsc : ∀ i t s, ContinuousOn (sc i t s) N)
    (hind : ∀ κ : H → T → T → ℤ, (∀ i t s, ¬ sees t s → κ i t s = 0) →
      (∀ i t, ∑ s, κ i t s = 0) → κ ≠ 0 → ∀ O ⊆ N, IsOpen O → O.Nonempty → ∀ c : ℝ,
        ∃ h ∈ O, ∑ i, ∑ t, ∑ s, (κ i t s : ℝ) * sc i t s h ≠ c)
    {m : ℕ} [BaireSpace (Fin m → X)] {O : Set (Fin m → X)} (hO : IsOpen O)
    (hON : ∀ h ∈ O, ∀ l, h l ∈ N) :
    O ⊆ closure (O ∩ {h | ∀ κ : Fin m × H → T → T → ℤ, κ ≠ 0 → (∀ k t, ∑ s, κ k t s = 0) →
      (∀ k t s, ¬ sees t s → κ k t s = 0) →
      ∑ k, ∑ t, ∑ s, (κ k t s : ℝ) * sc k.2 t s (h k.1) ≠ 0}) := by
  refine (subset_closure_generic_fsm hO
    (I := {κ : Fin m × H → T → T → ℤ // κ ≠ 0 ∧ (∀ k t, ∑ s, κ k t s = 0) ∧
      ∀ k t s, ¬ sees t s → κ k t s = 0})
    (fun κ h => ∑ k, ∑ t, ∑ s, (κ.1 k t s : ℝ) * sc k.2 t s (h k.1)) (fun κ => ?_)
    fun κ U hUO hU hU0 => exists_relation_ne_zero_fsm hind κ.1 κ.2.1 κ.2.2.1 κ.2.2.2 hU
      (fun h hh => hON h (hUO hh)) hU0).trans
    (closure_mono fun h hh => ⟨hh.1, fun κ h1 h2 h3 => hh.2 ⟨κ, h1, h2, h3⟩⟩)
  refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun t _ =>
    continuousOn_finsetSum _ fun s _ => continuousOn_const.mul ?_
  exact (hsc k.2 t s).comp (continuous_apply k.1).continuousOn fun h hh => hON h hh k.1

/-! ### The winners at a generic tuple of states, and the rates -/

section Winners

variable {T K : Type*} [Fintype T] {sees : T → T → Prop} {w : K → T → T}

/-- The indices of the small numbers: a head `k`, a token `t`, and a token `s` that `t` attends to
and that is not the winner `w k t`. -/
private abbrev SmallIdx_fsm (sees : T → T → Prop) (w : K → T → T) : Type _ :=
  {p : K × T × T // sees p.2.1 p.2.2 ∧ p.2.2 ≠ w p.1 p.2.1}

/-- Helper: without relations with integer coefficients, two scores of a token in one head are
different. -/
private theorem score_ne_fsm [Fintype K] (q : K → T → T → ℝ)
    (hq : ∀ κ : K → T → T → ℤ, κ ≠ 0 → (∀ k t, ∑ s, κ k t s = 0) →
      (∀ k t s, ¬ sees t s → κ k t s = 0) → ∑ k, ∑ t, ∑ s, (κ k t s : ℝ) * q k t s ≠ 0)
    {k : K} {t s s' : T} (h1 : sees t s) (h1' : sees t s') (hs : s ≠ s') : q k t s ≠ q k t s' := by
  classical
  intro heq
  let κ : K → T → T → ℤ := fun k' t' r =>
    if k' = k ∧ t' = t then (if r = s then 1 else 0) - (if r = s' then 1 else 0) else 0
  refine hq κ ?_ ?_ ?_ ?_
  · intro h0
    have := congrFun (congrFun (congrFun h0 k) t) s
    simp [κ, hs] at this
  · intro k' t'
    by_cases h : k' = k ∧ t' = t
    · simp [κ, h]
    · simp [κ, h]
  · intro k' t' r hr
    by_cases h : k' = k ∧ t' = t
    · have e1 : r ≠ s := fun e => hr (by rw [h.2, e]; exact h1)
      have e2 : r ≠ s' := fun e => hr (by rw [h.2, e]; exact h1')
      simp [κ, h, e1, e2]
    · simp [κ, h]
  · rw [Finset.sum_eq_single k, Finset.sum_eq_single t]
    · have h2 : ∀ r, ((κ k t r : ℤ) : ℝ) * q k t r
          = (if r = s then q k t r else 0) - (if r = s' then q k t r else 0) := by
        intro r
        simp only [κ, and_self, ite_true]
        split_ifs <;> simp
      simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [heq, sub_self]
    · intro t' _ ht'
      exact Finset.sum_eq_zero fun r _ => by simp [κ, ht']
    · intro h; exact absurd (Finset.mem_univ t) h
    · intro k' _ hk'
      exact Finset.sum_eq_zero fun t' _ => Finset.sum_eq_zero fun r _ => by simp [κ, hk']
    · intro h; exact absurd (Finset.mem_univ k) h

/-- For scores `q` without relations with integer coefficients, every token has, in every head, one
token with the largest score, and the differences to the other scores are linearly independent over
`ℚ`. -/
private theorem exists_winner_fsm [Fintype K] [DecidableRel sees] (hsees : ∀ t, ∃ s, sees t s)
    (q : K → T → T → ℝ)
    (hq : ∀ κ : K → T → T → ℤ, κ ≠ 0 → (∀ k t, ∑ s, κ k t s = 0) →
      (∀ k t s, ¬ sees t s → κ k t s = 0) → ∑ k, ∑ t, ∑ s, (κ k t s : ℝ) * q k t s ≠ 0) :
    ∃ w : K → T → T, (∀ k t, sees t (w k t)) ∧
      (∀ k t s, sees t s → s ≠ w k t → q k t s < q k t (w k t)) ∧
      LinearIndependent ℚ (fun p : SmallIdx_fsm sees w =>
        q p.1.1 p.1.2.1 (w p.1.1 p.1.2.1) - q p.1.1 p.1.2.1 p.1.2.2) := by
  classical
  -- the winner
  have hw : ∀ k t, ∃ w, sees t w ∧ ∀ s, sees t s → s ≠ w → q k t s < q k t w := by
    intro k t
    obtain ⟨s₀, hs₀⟩ := hsees t
    obtain ⟨w, hw1, hw2⟩ := (Finset.univ.filter fun s => sees t s).exists_max_image (q k t)
      ⟨s₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs₀⟩⟩
    refine ⟨w, (Finset.mem_filter.1 hw1).2, fun s hs hne => ?_⟩
    exact lt_of_le_of_ne (hw2 s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩))
      (score_ne_fsm q hq hs (Finset.mem_filter.1 hw1).2 hne)
  choose w hw1 hw2 using hw
  refine ⟨w, hw1, hw2, ?_⟩
  -- a relation of the rates is a relation of the scores with row sums `0`
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
  intro g hg
  let g' : K → T → T → ℤ := fun k t s =>
    if h : sees t s ∧ s ≠ w k t then g ⟨(k, t, s), h⟩ else 0
  let κ : K → T → T → ℤ := fun k t s => (if s = w k t then ∑ r, g' k t r else 0) - g' k t s
  have hκ : κ = 0 := by
    by_contra hne
    refine hq κ hne (fun k t => ?_) (fun k t s hs => ?_) ?_
    · simp only [κ, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        sub_self]
    · -- the token attends to the winner, so the relation has only allowed pairs
      have e1 : s ≠ w k t := fun e => hs (by rw [e]; exact hw1 k t)
      have e2 : ¬ (sees t s ∧ s ≠ w k t) := fun h => hs h.1
      simp only [κ, g', e1, e2, ite_false, dite_false, sub_self]
    · have h1 : ∀ k t, ∑ s, ((κ k t s : ℤ) : ℝ) * q k t s
          = ∑ s, (g' k t s : ℝ) * (q k t (w k t) - q k t s) := by
        intro k t
        have h2 : ∀ s, ((κ k t s : ℤ) : ℝ) * q k t s
            = (if s = w k t then (∑ r, (g' k t r : ℝ)) * q k t s else 0)
              - (g' k t s : ℝ) * q k t s := by
          intro s
          simp only [κ]
          split_ifs
          · push_cast; ring
          · push_cast; ring
        simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          mul_sub, Finset.sum_mul]
      simp only [h1]
      have h3 : ∑ p : K × T × T, (g' p.1 p.2.1 p.2.2 : ℝ)
          * (q p.1 p.2.1 (w p.1 p.2.1) - q p.1 p.2.1 p.2.2) = 0 := by
        rw [← Finset.sum_filter_of_ne (p := fun p : K × T × T =>
          sees p.2.1 p.2.2 ∧ p.2.2 ≠ w p.1 p.2.1) ?_]
        · rw [Finset.sum_subtype (p := fun p : K × T × T =>
            sees p.2.1 p.2.2 ∧ p.2.2 ≠ w p.1 p.2.1) _ (fun x => by simp)]
          rw [← hg]
          refine Finset.sum_congr rfl fun p _ => ?_
          have h4 : g' p.1.1 p.1.2.1 p.1.2.2 = g p := dite_eq_left p.2
          rw [h4, zsmul_eq_mul]
        · intro p _ hne'
          by_contra hp
          have h4 : g' p.1 p.2.1 p.2.2 = 0 := dite_eq_right hp
          exact hne' (by rw [h4, Int.cast_zero, zero_mul])
      simp only [Fintype.sum_prod_type] at h3
      exact h3
  rintro ⟨⟨k, t, s⟩, hp⟩
  have h1 := congrFun (congrFun (congrFun hκ k) t) s
  have h2 : κ k t s = -g ⟨(k, t, s), hp⟩ := by
    simp only [κ, g']
    rw [ite_eq_right hp.2, dite_eq_left hp, zero_sub]
  rw [h2] at h1
  exact neg_eq_zero.1 h1

/-! ### The weights as functions of the small numbers -/

open Classical in
/-- The weights before the division by their row sums: `1` at the winner, the small numbers `ζ` at
the other tokens that `t` attends to, `0` elsewhere. -/
private noncomputable def numW_fsm (w : K → T → T) (ζ : SmallIdx_fsm sees w → ℝ) (k : K) (t s : T) :
    ℝ :=
  if h : sees t s ∧ s ≠ w k t then ζ ⟨(k, t, s), h⟩ else if s = w k t then 1 else 0

/-- The weights `ζ_s / ∑_r ζ_r` (with `ζ = 1` at the winner). -/
private noncomputable def ofSmall_fsm (w : K → T → T) (ζ : SmallIdx_fsm sees w → ℝ) (k : K)
    (t s : T) : ℝ :=
  numW_fsm w ζ k t s / ∑ r, numW_fsm w ζ k t r

omit [Fintype T] in
/-- Helper: the numerator of the winner is `1`. -/
private theorem numW_winner_fsm (ζ : SmallIdx_fsm sees w → ℝ) (k : K) (t : T) :
    numW_fsm w ζ k t (w k t) = 1 := by
  unfold numW_fsm
  rw [dite_eq_right (fun h => h.2 rfl), ite_eq_left rfl]

omit [Fintype T] in
/-- Helper: the numerator of another token that `t` attends to is its small number. -/
private theorem numW_small_fsm (ζ : SmallIdx_fsm sees w → ℝ) (k : K) (t s : T) (hs : sees t s)
    (hne : s ≠ w k t) : numW_fsm w ζ k t s = ζ ⟨(k, t, s), hs, hne⟩ := by
  unfold numW_fsm
  rw [dite_eq_left ⟨hs, hne⟩]

omit [Fintype T] in
/-- Helper: the numerator of a token that `t` does not attend to is `0`. -/
private theorem numW_unseen_fsm (ζ : SmallIdx_fsm sees w → ℝ) (k : K) (t s : T) (hs : ¬ sees t s)
    (hne : s ≠ w k t) : numW_fsm w ζ k t s = 0 := by
  unfold numW_fsm
  rw [dite_eq_right (fun h => hs h.1), ite_eq_right hne]

open Classical in
omit [Fintype T] in
/-- Helper: at `ζ = 0` only the numerator of the winner is not `0`. -/
private theorem numW_zero_fsm (k : K) (t s : T) :
    numW_fsm w (0 : SmallIdx_fsm sees w → ℝ) k t s = if s = w k t then 1 else 0 := by
  by_cases hne : s = w k t
  · rw [hne, numW_winner_fsm, ite_eq_left rfl]
  · rw [ite_eq_right hne]
    by_cases hs : sees t s
    · rw [numW_small_fsm _ _ _ _ hs hne]; rfl
    · exact numW_unseen_fsm _ _ _ _ hs hne

/-- Helper: at `ζ = 0` the numerators of a row add up to `1`. -/
private theorem sum_numW_zero_fsm (k : K) (t : T) :
    ∑ r, numW_fsm w (0 : SmallIdx_fsm sees w → ℝ) k t r = 1 := by
  classical
  simp only [numW_zero_fsm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

open Classical in
/-- At `ζ = 0` every token attends to its winner. -/
private theorem ofSmall_zero_fsm (k : K) (t s : T) :
    ofSmall_fsm w (0 : SmallIdx_fsm sees w → ℝ) k t s = if s = w k t then 1 else 0 := by
  rw [ofSmall_fsm, sum_numW_zero_fsm, div_one, numW_zero_fsm]

/-- Helper: at `ζ = 0` the row sums are `1`. -/
private theorem sum_ofSmall_zero_fsm (k : K) (t : T) :
    ∑ s, ofSmall_fsm w (0 : SmallIdx_fsm sees w → ℝ) k t s = 1 := by
  classical
  simp only [ofSmall_zero_fsm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The weights are analytic in the small numbers at `0`. -/
private theorem analyticAt_ofSmall_fsm [Fintype (SmallIdx_fsm sees w)] (k : K) (t s : T) :
    AnalyticAt ℝ (fun ζ : SmallIdx_fsm sees w → ℝ => ofSmall_fsm w ζ k t s) 0 := by
  have hnum : ∀ s, AnalyticAt ℝ (fun ζ : SmallIdx_fsm sees w → ℝ => numW_fsm w ζ k t s) 0 := by
    intro s
    by_cases h : sees t s ∧ s ≠ w k t
    · simp only [numW_small_fsm _ k t s h.1 h.2]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SmallIdx_fsm sees w => ℝ)
        ⟨(k, t, s), h.1, h.2⟩).analyticAt 0
    · unfold numW_fsm
      simp only [h, dite_false]
      exact analyticAt_const
  have hne : ∑ r, numW_fsm w (0 : SmallIdx_fsm sees w → ℝ) k t r ≠ 0 := by
    rw [sum_numW_zero_fsm]
    exact one_ne_zero
  exact (hnum s).fun_div (Finset.analyticAt_fun_sum _ fun r _ => hnum r) hne

/-- **The attention weights with the scores `λ q_k(t, s) + b_k(t, s)`** are the weights with the
small numbers `e^{b_k(t,s) - b_k(t,w)} exp(-r λ)`, where `r` is the difference of the largest score
`q_k(t, w)` and the score `q_k(t, s)`. -/
private theorem weights_eq_ofSmall_fsm [DecidableRel sees] (hw : ∀ k t, sees t (w k t))
    (q b : K → T → T → ℝ) (lam : ℝ) (k : K) (t s : T) :
    Skips.attnWeights sees (Matrix.of fun r r' => lam * q k r r' + b k r r') t s = ofSmall_fsm w
      (fun p : SmallIdx_fsm sees w =>
        Real.exp (b p.1.1 p.1.2.1 p.1.2.2 - b p.1.1 p.1.2.1 (w p.1.1 p.1.2.1))
        * Real.exp (-((q p.1.1 p.1.2.1 (w p.1.1 p.1.2.1) - q p.1.1 p.1.2.1 p.1.2.2) * lam)))
      k t s := by
  set ζ : SmallIdx_fsm sees w → ℝ := fun p =>
    Real.exp (b p.1.1 p.1.2.1 p.1.2.2 - b p.1.1 p.1.2.1 (w p.1.1 p.1.2.1))
      * Real.exp (-((q p.1.1 p.1.2.1 (w p.1.1 p.1.2.1) - q p.1.1 p.1.2.1 p.1.2.2) * lam)) with hζ
  -- every numerator is the largest exponential times `numW`
  have hnum : ∀ s, (if sees t s then Real.exp (lam * q k t s + b k t s) else 0)
      = Real.exp (lam * q k t (w k t) + b k t (w k t)) * numW_fsm w ζ k t s := by
    intro s
    by_cases hne : s = w k t
    · rw [hne, numW_winner_fsm, mul_one, ite_eq_left (hw k t)]
    · by_cases hs : sees t s
      · rw [ite_eq_left hs, numW_small_fsm _ _ _ _ hs hne]
        show _ = _ * (Real.exp _ * Real.exp _)
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      · rw [ite_eq_right hs, numW_unseen_fsm _ _ _ _ hs hne, mul_zero]
  show (if sees t s then Real.exp (lam * q k t s + b k t s)
      / ∑ s', (if sees t s' then Real.exp (lam * q k t s' + b k t s') else 0) else 0)
    = numW_fsm w ζ k t s / ∑ r, numW_fsm w ζ k t r
  have h2 : ∀ x y : ℝ, (if sees t s then x / y else 0) = (if sees t s then x else 0) / y :=
    fun x y => by rw [ite_div, zero_div]
  rw [h2]
  simp only [hnum]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- Weights `π` with row sums `1` are the weights with the small numbers `π_{ts} / π_{t w}`. -/
private theorem ofSmall_quot_fsm (π : K → T → T → ℝ) (hsum : ∀ k t, ∑ s, π k t s = 1)
    (hmask : ∀ k t s, ¬ sees t s → π k t s = 0) (hne : ∀ k t, π k t (w k t) ≠ 0) :
    ofSmall_fsm w (fun p : SmallIdx_fsm sees w =>
      π p.1.1 p.1.2.1 p.1.2.2 / π p.1.1 p.1.2.1 (w p.1.1 p.1.2.1)) = π := by
  funext k t s
  set ζ : SmallIdx_fsm sees w → ℝ := fun p =>
    π p.1.1 p.1.2.1 p.1.2.2 / π p.1.1 p.1.2.1 (w p.1.1 p.1.2.1) with hζ
  have hnum : ∀ s, numW_fsm w ζ k t s = π k t s / π k t (w k t) := by
    intro s
    by_cases h : s = w k t
    · rw [h, numW_winner_fsm, div_self (hne k t)]
    · by_cases hs : sees t s
      · rw [numW_small_fsm _ _ _ _ hs h]
      · rw [numW_unseen_fsm _ _ _ _ hs h, hmask k t s hs, zero_div]
  rw [ofSmall_fsm]
  simp only [hnum]
  rw [← Finset.sum_div, hsum, div_div_div_cancel_right₀ (hne k t), div_one]

end Winners

/-! ### All weights from the free ones -/

section Full

variable {T H : Type*} {m : ℕ} {sees Q : T → T → Prop} {ref : T → T}

open Classical in
/-- The free weights `y`, and `0` at the other pairs. -/
private noncomputable def offPart_fsm (y : Fin m → ∀ t : T, H → {s : T // Q t s} → ℝ)
    (k : Fin m × H) (t s : T) : ℝ :=
  if h : Q t s then y k.1 t k.2 ⟨s, h⟩ else 0

variable [Fintype T]

open Classical in
/-- All weights from the free weights `y`: the weight of the token `ref t` is given by the others,
as the weights of `t` add up to `1`. -/
private noncomputable def full_fsm (ref : T → T) (y : Fin m → ∀ t : T, H → {s : T // Q t s} → ℝ)
    (k : Fin m × H) (t s : T) : ℝ :=
  (if s = ref t then 1 - ∑ r, offPart_fsm y k t r else 0) + offPart_fsm y k t s

/-- Helper: the row sums are `1`. -/
private theorem sum_full_fsm (y : Fin m → ∀ t : T, H → {s : T // Q t s} → ℝ) (k : Fin m × H)
    (t : T) : ∑ s, full_fsm ref y k t s = 1 := by
  classical
  simp only [full_fsm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    sub_add_cancel]

/-- Helper: a token that `t` does not attend to has the weight `0`. -/
private theorem full_unseen_fsm (href : ∀ t, sees t (ref t))
    (hQ : ∀ t s, Q t s ↔ sees t s ∧ s ≠ ref t) (y : Fin m → ∀ t : T, H → {s : T // Q t s} → ℝ)
    (k : Fin m × H) (t s : T) (h : ¬ sees t s) : full_fsm ref y k t s = 0 := by
  have h1 : s ≠ ref t := fun e => h (e ▸ href t)
  have h2 : ¬ Q t s := fun h' => h ((hQ t s).1 h').1
  rw [full_fsm, ite_eq_right h1, offPart_fsm, dite_eq_right h2, add_zero]

/-- Helper: the free weights among all weights. -/
private theorem full_apply_fsm (hQ : ∀ t s, Q t s ↔ sees t s ∧ s ≠ ref t)
    (y : Fin m → ∀ t : T, H → {s : T // Q t s} → ℝ) (l : Fin m) (i : H) (t : T)
    (s : {s : T // Q t s}) : full_fsm ref y (l, i) t s = y l t i s := by
  rw [full_fsm, ite_eq_right ((hQ t s).1 s.2).2, zero_add, offPart_fsm, dite_eq_left s.2]

/-- Helper: weights with row sums `1` are given by the free ones. -/
private theorem full_restr_fsm (hQ : ∀ t s, Q t s ↔ sees t s ∧ s ≠ ref t)
    (π : Fin m × H → T → T → ℝ) (hsum : ∀ k t, ∑ s, π k t s = 1)
    (hmask : ∀ k t s, ¬ sees t s → π k t s = 0) :
    full_fsm ref (fun l t i (s : {s : T // Q t s}) => π (l, i) t s) = π := by
  classical
  have h1 : ∀ k t s, offPart_fsm (fun l t i (s : {s : T // Q t s}) => π (l, i) t s) k t s
      = π k t s - if s = ref t then π k t (ref t) else 0 := by
    intro k t s
    unfold offPart_fsm
    by_cases hs : s = ref t
    · rw [dite_eq_right fun h => ((hQ _ _).1 h).2 hs, ite_eq_left hs, hs, sub_self]
    · rw [ite_eq_right hs, sub_zero]
      by_cases h : Q t s
      · rw [dite_eq_left h]
      · rw [dite_eq_right h]
        exact (hmask k t s fun h' => h ((hQ _ _).2 ⟨h', hs⟩)).symm
  funext k t s
  simp only [full_fsm, h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    hsum, sub_sub_cancel]
  split_ifs with hs
  · rw [hs, sub_self, add_zero]
  · rw [zero_add, sub_zero]

/-- Helper: all weights are continuous in the free ones. -/
private theorem continuous_full_fsm (k : Fin m × H) (t s : T) :
    Continuous fun y : Fin m → ∀ t : T, H → {s : T // Q t s} → ℝ => full_fsm ref y k t s := by
  classical
  have h1 : ∀ s, Continuous fun y : Fin m → ∀ t : T, H → {s : T // Q t s} → ℝ =>
      offPart_fsm y k t s := by
    intro s
    unfold offPart_fsm
    split_ifs with h
    · fun_prop
    · exact continuous_const
  have h2 : Continuous fun y : Fin m → ∀ t : T, H → {s : T // Q t s} → ℝ =>
      if s = ref t then 1 - ∑ r, offPart_fsm y k t r else 0 := by
    by_cases hs : s = ref t
    · simp only [hs, ite_true]
      exact continuous_const.sub (continuous_finsetSum _ fun r _ => h1 r)
    · simp only [hs, ite_false]
      exact continuous_const
  exact h2.add (h1 s)

end Full

/-! ### Free weights -/

section Free

variable {T H : Type*} [Fintype T] [Fintype H] {sees Q : T → T → Prop} [DecidableRel sees]
  {ref : T → T} [∀ t, Fintype {s : T // Q t s}]

/-- **The free weights at one generic tuple of states:** let `q` be scores without relations with
integer coefficients. A Laurent polynomial in `λ` whose coefficients `g_a` are analytic in the free
weights of `m` states, and that vanishes at the weights with the scores `λ q + b` for all large `λ`,
has coefficients that vanish for all numbers. They vanish near the limit of the weights as `λ → ∞`,
where every weight is `0` or `1`, and so everywhere by analyticity. -/
private theorem eq_zero_of_generic_fsm (href : ∀ t, sees t (ref t))
    (hQ : ∀ t s, Q t s ↔ sees t s ∧ s ≠ ref t) {m : ℕ} (q : Fin m × H → T → T → ℝ)
    (b : H → T → T → ℝ)
    (hq : ∀ κ : Fin m × H → T → T → ℤ, κ ≠ 0 → (∀ k t, ∑ s, κ k t s = 0) →
      (∀ k t s, ¬ sees t s → κ k t s = 0) → ∑ k, ∑ t, ∑ s, (κ k t s : ℝ) * q k t s ≠ 0)
    {S : Finset ℤ} (g : ℤ → (Fin m → ∀ t : T, H → {s : T // Q t s} → ℝ) → ℝ)
    (hg : ∀ a ∈ S, AnalyticOnNhd ℝ (g a) Set.univ)
    (hzero : ∀ᶠ lam : ℝ in atTop, ∑ a ∈ S, lam ^ a * g a (fun l t i s => Skips.attnWeights sees
      (Matrix.of fun r r' => lam * q (l, i) r r' + b i r r') t s) = 0) {a : ℤ} (ha : a ∈ S)
    (y : Fin m → ∀ t : T, H → {s : T // Q t s} → ℝ) : g a y = 0 := by
  classical
  -- the winners, and the rates
  obtain ⟨w, hw, hlt, hli⟩ := exists_winner_fsm (fun t => ⟨ref t, href t⟩) q hq
  -- the constants from the bias
  let c : SmallIdx_fsm sees w → ℝ := fun p =>
    Real.exp (b p.1.1.2 p.1.2.1 p.1.2.2 - b p.1.1.2 p.1.2.1 (w p.1.1 p.1.2.1))
  have hc : ∀ p, c p ≠ 0 := fun p => (Real.exp_pos _).ne'
  -- the free weights as analytic functions of the small numbers
  let P : (SmallIdx_fsm sees w → ℝ) → Fin m → ∀ t : T, H → {s : T // Q t s} → ℝ :=
    fun ζ l t i s => ofSmall_fsm w (fun p => c p * ζ p) (l, i) t s
  have hcζ : AnalyticAt ℝ (fun ζ : SmallIdx_fsm sees w → ℝ => fun p => c p * ζ p) 0 :=
    analyticAt_pi_iff.2 fun p => analyticAt_const.fun_mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SmallIdx_fsm sees w => ℝ) p).analyticAt 0)
  have hc0 : (fun p => c p * (0 : SmallIdx_fsm sees w → ℝ) p) = 0 := funext fun p => mul_zero _
  have hP : AnalyticAt ℝ P 0 := analyticAt_pi_iff.2 fun l => analyticAt_pi_iff.2 fun t =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun s => by
      have h1 := AnalyticAt.comp_of_eq (analyticAt_ofSmall_fsm (w := w) (l, i) t s) hcζ hc0
      exact h1
  -- the coefficients vanish for small `ζ`
  have key := Skips.eventually_eq_zero_of_sum_zpow_mul_exp
    (fun p : SmallIdx_fsm sees w =>
      q p.1.1 p.1.2.1 (w p.1.1 p.1.2.1) - q p.1.1 p.1.2.1 p.1.2.2)
    (fun p => sub_pos.2 (hlt _ _ _ p.2.1 p.2.2)) hli S (fun a ζ => g a (P ζ))
    (fun a ha => AnalyticAt.comp_of_eq (hg a ha (P 0) trivial) hP rfl) (by
      filter_upwards [hzero] with lam hlam
      rw [← hlam]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 2
      funext l t i s
      exact (weights_eq_ofSmall_fsm hw q (fun k => b k.2) lam (l, i) t s).symm) a ha
  -- the small numbers as functions of the free weights: `π_{ts} / π_{tw}`, up to the constants
  let R : (Fin m → ∀ t : T, H → {s : T // Q t s} → ℝ) → SmallIdx_fsm sees w → ℝ := fun y p =>
    full_fsm ref y p.1.1 p.1.2.1 p.1.2.2 / full_fsm ref y p.1.1 p.1.2.1 (w p.1.1 p.1.2.1) / c p
  have hfull0 : full_fsm ref (P 0) = ofSmall_fsm w (0 : SmallIdx_fsm sees w → ℝ) := by
    have h1 : P 0 = fun l t i (s : {s : T // Q t s}) =>
        ofSmall_fsm w (0 : SmallIdx_fsm sees w → ℝ) (l, i) t s := by
      funext l t i s
      show ofSmall_fsm w (fun p => c p * (0 : SmallIdx_fsm sees w → ℝ) p) (l, i) t s = _
      rw [hc0]
    rw [h1]
    refine full_restr_fsm hQ _ sum_ofSmall_zero_fsm fun k t s hs => ?_
    rw [ofSmall_zero_fsm]
    exact ite_eq_right fun h => hs (by rw [h]; exact hw k t)
  have hw1 : ∀ k t, full_fsm ref (P 0) k t (w k t) = 1 := fun k t => by
    rw [hfull0, ofSmall_zero_fsm, ite_eq_left rfl]
  have hR : Tendsto R (𝓝 (P 0)) (𝓝 0) := by
    have h1 : ContinuousAt R (P 0) := continuousAt_pi.2 fun p =>
      ((continuous_full_fsm _ _ _).continuousAt.div (continuous_full_fsm _ _ _).continuousAt
        (by rw [hw1]; exact one_ne_zero)).div_const _
    have h2 : R (P 0) = 0 := by
      funext p
      show full_fsm ref (P 0) _ _ _ / _ / _ = 0
      rw [hfull0, ofSmall_zero_fsm, ite_eq_right p.2.2, zero_div, zero_div]
    rw [ContinuousAt, h2] at h1
    exact h1
  have hne : ∀ᶠ y in 𝓝 (P 0), ∀ k t, full_fsm ref y k t (w k t) ≠ 0 :=
    eventually_all.2 fun k => eventually_all.2 fun t =>
      (continuous_full_fsm k t (w k t)).continuousAt.eventually_ne (by
        rw [hw1]; exact one_ne_zero)
  -- so the coefficients vanish near the limit of the weights
  have hnear : g a =ᶠ[𝓝 (P 0)] 0 := by
    filter_upwards [hR.eventually key, hne] with y h1 h2
    have h3 : P (R y) = y := by
      have h4 : (fun p => c p * R y p) = fun p : SmallIdx_fsm sees w =>
          full_fsm ref y p.1.1 p.1.2.1 p.1.2.2 / full_fsm ref y p.1.1 p.1.2.1 (w p.1.1 p.1.2.1) :=
        funext fun p => mul_div_cancel₀ _ (hc p)
      funext l t i s
      show ofSmall_fsm w (fun p => c p * R y p) (l, i) t s = y l t i s
      rw [h4, ofSmall_quot_fsm (full_fsm ref y) (sum_full_fsm y) (full_unseen_fsm href hQ y) h2,
        full_apply_fsm hQ]
    rw [h3] at h1
    exact h1
  -- and by analyticity for all numbers
  exact (hg a ha).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) hnear (Set.mem_univ y)

/-- Helper: the theorem for a mask in which every token attends to its reference token; the free
pairs are given by any predicate `Q` that says so. -/
private theorem freeOn_of_ref_fsm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (href : ∀ t, sees t (ref t))
    (hQ : ∀ t s, Q t s ↔ sees t s ∧ s ≠ ref t) (sc : H → T → T → X → ℝ) (b : H → T → T → ℝ)
    {N : Set X} (hsc : ∀ i t s, AnalyticOnNhd ℝ (sc i t s) N)
    (hind : ∀ κ : H → T → T → ℤ, (∀ i t s, ¬ sees t s → κ i t s = 0) →
      (∀ i t, ∑ s, κ i t s = 0) → κ ≠ 0 → ∀ O ⊆ N, IsOpen O → O.Nonempty → ∀ c : ℝ,
        ∃ h ∈ O, ∑ i, ∑ t, ∑ s, (κ i t s : ℝ) * sc i t s h ≠ c) :
    FreeOn (Y := ∀ t : T, H → {s : T // Q t s} → ℝ) N
      fun lam h t i s => Skips.attnWeights sees
        (Matrix.of fun r r' => lam * sc i r r' h + b i r r') t s := by
  rintro m O hO hON S ψ hψ hz a ha ⟨h₀, y⟩ hp
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  -- at generic states `ψ a` vanishes for all numbers
  have hgen : ∀ h ∈ O ∩ {h | ∀ κ : Fin m × H → T → T → ℤ, κ ≠ 0 → (∀ k t, ∑ s, κ k t s = 0) →
      (∀ k t s, ¬ sees t s → κ k t s = 0) →
      ∑ k, ∑ t, ∑ s, (κ k t s : ℝ) * sc k.2 t s (h k.1) ≠ 0}, ψ a (h, y) = 0 := fun h hh =>
    eq_zero_of_generic_fsm href hQ (fun k t s => sc k.2 t s (h k.1)) b hh.2
      (fun a y => ψ a (h, y)) (fun a ha w _ => (hψ a ha (h, w) ⟨hh.1, trivial⟩).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl) (hz h hh.1) ha y
  -- they are dense, and `ψ a` is continuous
  have hcl := subset_closure_scores_fsm (fun i t s => (hsc i t s).continuousOn) hind hO hON hp.1
  have hcont : ContinuousAt (fun h => ψ a (h, y)) h₀ :=
    ContinuousAt.comp (f := fun h => (h, y)) (hψ a ha _ hp).continuousAt
      (continuous_id.prodMk continuous_const).continuousAt
  have h1 : ψ a (h₀, y) ∈ closure ({0} : Set ℝ) :=
    hcont.continuousWithinAt.mem_closure hcl fun h hh => hgen h hh
  rwa [closure_singleton] at h1

end Free

/-- **The attention weights are free for general scores.** Head `i` gives token `s` for token `t`
the score `λ sc_i(t, s; h) + b_i(t, s)`, analytic in the state `h ∈ N`. Suppose that no combination
`∑ κ_i(t, s) sc_i(t, s; h)` with integer coefficients that are zero where the mask does not allow
the pair, add up to zero over `s`, and are not all zero, is constant on a nonempty open set of
states. Then the weights of every token `t` for the tokens `s ≠ ref t` that it attends to, in all
heads, are free at the states in `N`. -/
theorem freeOn_softmax {X T H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X] [Fintype T] [DecidableEq T] [Fintype H]
    (sees : T → T → Prop) [DecidableRel sees] (ref : T → T)
    (href : ∀ t, (∃ s, sees t s) → sees t (ref t)) (sc : H → T → T → X → ℝ) (b : H → T → T → ℝ)
    {N : Set X} (hsc : ∀ i t s, AnalyticOnNhd ℝ (sc i t s) N)
    (hind : ∀ κ : H → T → T → ℤ, (∀ i t s, ¬ sees t s → κ i t s = 0) →
      (∀ i t, ∑ s, κ i t s = 0) → κ ≠ 0 → ∀ O ⊆ N, IsOpen O → O.Nonempty → ∀ c : ℝ,
        ∃ h ∈ O, ∑ i, ∑ t, ∑ s, (κ i t s : ℝ) * sc i t s h ≠ c) :
    FreeOn (Y := ∀ t : T, H → {s : T // sees t s ∧ s ≠ ref t} → ℝ) N
      fun lam h t i s => Skips.attnWeights sees
        (Matrix.of fun r r' => lam * sc i r r' h + b i r r') t s := by
  classical
  -- a token that attends to nothing may attend to itself: it has no free pair
  let sees' : T → T → Prop := fun t s => sees t s ∨ ((¬ ∃ r, sees t r) ∧ s = t)
  let ref' : T → T := fun t => if ∃ r, sees t r then ref t else t
  have href' : ∀ t, sees' t (ref' t) := fun t => by
    by_cases h : ∃ r, sees t r
    · simp only [ref', h, ite_true]
      exact Or.inl (href t h)
    · simp only [ref', h, ite_false]
      exact Or.inr ⟨h, rfl⟩
  have hQ : ∀ t s, (sees t s ∧ s ≠ ref t) ↔ sees' t s ∧ s ≠ ref' t := fun t s => by
    by_cases h : ∃ r, sees t r
    · simp only [ref', sees', h, ite_true, not_true_eq_false, false_and, or_false]
    · have h1 : ¬ sees t s := fun hs => h ⟨s, hs⟩
      simp only [ref', sees', h, h1, ite_false, not_false_eq_true, true_and, false_or, false_and,
        ne_eq, and_not_self_iff]
  -- the relations are the same: `κ(t, t)` is the row sum if `t` attends to nothing
  have hκ : ∀ κ : H → T → T → ℤ, (∀ i t s, ¬ sees' t s → κ i t s = 0) →
      (∀ i t, ∑ s, κ i t s = 0) → ∀ i t s, ¬ sees t s → κ i t s = 0 := by
    intro κ hmask hrow i t s hs
    by_cases hs' : sees' t s
    · obtain ⟨h1, rfl⟩ := hs'.resolve_left hs
      rw [← hrow i s]
      refine (Finset.sum_eq_single s (fun r _ hr => hmask i s r fun h2 => ?_)
        fun h => absurd (Finset.mem_univ s) h).symm
      exact h2.elim (fun h3 => h1 ⟨r, h3⟩) fun h3 => hr h3.2
    · exact hmask i t s hs'
  have h := freeOn_of_ref_fsm (Q := fun t s => sees t s ∧ s ≠ ref t) href' hQ sc b hsc
    fun κ hmask hrow => hind κ (hκ κ hmask hrow) hrow
  -- the row of a token that attends to some token is the same for the two masks
  have h2 : (fun (lam : ℝ) (h : X) (t : T) (i : H) (s : {s : T // sees t s ∧ s ≠ ref t}) =>
      Skips.attnWeights sees (Matrix.of fun r r' => lam * sc i r r' h + b i r r') t s)
      = fun lam h t i (s : {s : T // sees t s ∧ s ≠ ref t}) => Skips.attnWeights sees'
        (Matrix.of fun r r' => lam * sc i r r' h + b i r r') t s := by
    funext lam h t i s
    have h1 : ∀ r, sees' t r ↔ sees t r := fun r => by
      simp only [sees', (⟨s, s.2.1⟩ : ∃ r, sees t r), not_true_eq_false, false_and, or_false]
    simp only [Skips.attnWeights, Matrix.of_apply, h1]
  rw [h2]
  exact h

end HyperLatent
