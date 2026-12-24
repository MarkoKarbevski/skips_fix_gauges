import SkipsLean.OneHot.Defs
import SkipsLean.PositionDepth.FreeWeights

/-!
# The attention weights on contexts that share words are free

Paper (extended abstract): the appendix on language models, "Free attention weights".
`freeFamily_pairWeights` is for hidden states whose rows are all independent of each other. Here the
rows are words `x v`, and a word may occur in several contexts `c k : T → 𝒱`, as long as the words
of every context are different and no two words occur together in two contexts.
-/

namespace Skips

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

/-! ### Hidden states without zero rows, and generic ones among them -/

section Generic

variable {ρ d : Type*} [Fintype d]

/-- `chi0 z` on one row. -/
private noncomputable def rowChi_wwt (z : Bool) (v : d → ℝ) : d → ℝ :=
  if z then rmsRow 0 v else v

private lemma chi0_row_wwt (z : Bool) (ξ : Matrix ρ d ℝ) (t : ρ) :
    chi0 z ξ t = rowChi_wwt z (ξ t) := by
  cases z <;> rfl

private lemma rowChi_neg_wwt (z : Bool) (v : d → ℝ) : rowChi_wwt z (-v) = -rowChi_wwt z v := by
  cases z
  · rfl
  · show rmsRow 0 (-v) = -rmsRow 0 v
    simp only [rmsRow, neg_dotProduct_neg, smul_neg]

/-- `chi0 z` multiplies a row that is not zero by a positive number. -/
private lemma rowChi_pos_wwt (z : Bool) {v : d → ℝ} (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ rowChi_wwt z v = r • v := by
  cases z
  · exact ⟨1, one_pos, (one_smul ℝ v).symm⟩
  · refine ⟨_, ?_, rfl⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    have : Nonempty d := ⟨j⟩
    have h1 : 0 < v ⬝ᵥ v := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => ?_
      exact hv (dotProduct_self_eq_zero.1 h.symm)
    have h2 : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
    exact inv_pos.2 (Real.sqrt_pos.2 (by positivity))

variable [Fintype ρ]

/-- The entries of `chi0 z` are analytic where no row vanishes. -/
private lemma analyticAt_chi0_wwt (z : Bool) {ξ : Matrix ρ d ℝ} (hξ : ∀ t, ξ t ≠ 0) (t : ρ)
    (j : d) : AnalyticAt ℝ (fun ξ : Matrix ρ d ℝ => chi0 z ξ t j) ξ := by
  have h1 : AnalyticAt ℝ (chi0 z : Matrix ρ d ℝ → Matrix ρ d ℝ) ξ := by
    cases z
    · exact analyticAt_id
    · exact analyticAt_rmsNorm_zero ξ hξ
  exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h1 t) j

omit [Fintype ρ] [Fintype d] in
private lemma isOpen_rows_wwt [Finite ρ] : IsOpen {ξ : Matrix ρ d ℝ | ∀ t, ξ t ≠ 0} := by
  have h : {ξ : Matrix ρ d ℝ | ∀ t, ξ t ≠ 0} = ⋂ t, {ξ : Matrix ρ d ℝ | ξ t ≠ 0} := by
    ext ξ; simp
  rw [h]
  exact isOpen_iInter_of_finite fun t =>
    isOpen_ne_fun (continuous_apply (A := fun _ : ρ => d → ℝ) t) continuous_const

omit [Fintype ρ] in
/-- For `d ≥ 2` the hidden states without zero rows are a connected set. -/
private lemma isPreconnected_rows_wwt (hd : 2 ≤ Fintype.card d) :
    IsPreconnected {ξ : Matrix ρ d ℝ | ∀ t, ξ t ≠ 0} := by
  have h1 : IsPreconnected ({0}ᶜ : Set (d → ℝ)) := by
    refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected
    rw [rank_fun']
    exact_mod_cast hd
  have h2 := isPreconnected_univ_pi (fun _ : ρ => h1)
  have h3 : {ξ : Matrix ρ d ℝ | ∀ t, ξ t ≠ 0}
      = Set.pi Set.univ fun _ : ρ => ({0}ᶜ : Set (d → ℝ)) := by
    refine Set.ext fun ξ => ?_
    exact ⟨fun h t _ => h t, fun h t => h t (Set.mem_univ t)⟩
  rw [h3]
  exact h2

/-- **Generic hidden states:** countably many analytic functions, none of them identically zero
where no row vanishes, are all nonzero on a dense part of every open set without zero rows. -/
private lemma subset_closure_generic_wwt (hd : 2 ≤ Fintype.card d) {I : Type*} [Countable I]
    (F : I → Matrix ρ d ℝ → ℝ)
    (hF : ∀ i, ∀ ξ : Matrix ρ d ℝ, (∀ t, ξ t ≠ 0) → AnalyticAt ℝ (F i) ξ)
    (hne : ∀ i, ∃ ξ : Matrix ρ d ℝ, (∀ t, ξ t ≠ 0) ∧ F i ξ ≠ 0) (U : Set (Matrix ρ d ℝ))
    (hU : IsOpen U) (hU0 : ∀ ξ ∈ U, ∀ t, ξ t ≠ 0) :
    U ⊆ closure (U ∩ {ξ | ∀ i, F i ξ ≠ 0}) := by
  have : BaireSpace (Matrix ρ d ℝ) := inferInstanceAs (BaireSpace (ρ → d → ℝ))
  let Ω : Set (Matrix ρ d ℝ) := {ξ | ∀ t, ξ t ≠ 0}
  have hΩ : IsOpen Ω := isOpen_rows_wwt
  let V : I → Set (Matrix ρ d ℝ) := fun i => Ω ∩ {ξ | F i ξ ≠ 0} ∪ (closure Ω)ᶜ
  have hVo : ∀ i, IsOpen (V i) := fun i => by
    refine IsOpen.union ?_ isClosed_closure.isOpen_compl
    have h1 : ContinuousOn (F i) Ω := fun ξ hξ => (hF i ξ hξ).continuousAt.continuousWithinAt
    exact h1.isOpen_inter_preimage hΩ isOpen_ne
  have hVd : ∀ i, Dense (V i) := fun i => by
    refine dense_iff_inter_open.2 fun O hO hOne => ?_
    obtain ⟨x, hx⟩ := hOne
    by_cases hxc : x ∈ closure Ω
    · obtain ⟨y, hyO, hyΩ⟩ := mem_closure_iff.1 hxc O hO hx
      by_contra hemp
      -- `F i` vanishes near `y`, so on `Ω`
      have h0 : F i =ᶠ[𝓝 y] 0 := by
        filter_upwards [(hO.inter hΩ).mem_nhds ⟨hyO, hyΩ⟩] with ξ hξ
        by_contra h1
        exact hemp ⟨ξ, hξ.1, Or.inl ⟨hξ.2, h1⟩⟩
      obtain ⟨ξ₁, h1, h2⟩ := hne i
      have h3 : AnalyticOnNhd ℝ (F i) Ω := fun ξ hξ => hF i ξ hξ
      exact h2 (h3.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_rows_wwt hd)
        hyΩ h0 h1)
    · exact ⟨x, hx, Or.inr hxc⟩
  refine ((dense_iInter_of_isOpen hVo hVd).open_subset_closure_inter hU).trans
    (closure_mono fun ξ hξ => ⟨hξ.1, fun i => ?_⟩)
  rcases Set.mem_iInter.1 hξ.2 i with h | h
  · exact h.2
  · exact absurd (subset_closure (hU0 ξ hξ.1)) h

/-- **A family is free if it is free near one point `w₀`, at generic hidden states.** The `m` hidden
states of the definition are the rows of one hidden state with the tokens `Fin m × T`. -/
private lemma freeFamily_of_generic_wwt {T Y : Type*} [Fintype T] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {B : Set (Matrix T d ℝ)} (hB : IsOpen B) (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0)
    {W : Set Y} (hWc : IsPreconnected W) (wf : ℝ → Matrix T d ℝ → Y)
    (hmem : ∀ᶠ lam : ℝ in atTop, ∀ h ∈ B, wf lam h ∈ W)
    (D : ∀ m : ℕ, Set (Matrix (Fin m × T) d ℝ))
    (hD : ∀ (m : ℕ) (U : Set (Matrix (Fin m × T) d ℝ)), IsOpen U → (∀ ξ ∈ U, ∀ t, ξ t ≠ 0) →
      U ⊆ closure (U ∩ D m))
    (hloc : ∀ (m : ℕ) (ξ : Matrix (Fin m × T) d ℝ),
      (∀ i, (Matrix.of fun t => ξ (i, t)) ∈ B) → ξ ∈ D m →
      ∃ w₀ : Fin m → Y, (∀ i, w₀ i ∈ W) ∧ ∀ (S : Finset ℤ) (g : ℤ → (Fin m → Y) → ℝ),
        (∀ a ∈ S, AnalyticAt ℝ (g a) w₀) →
        (∀ᶠ lam : ℝ in atTop,
          ∑ a ∈ S, lam ^ a * g a (fun i => wf lam (Matrix.of fun t => ξ (i, t))) = 0) →
        ∀ a ∈ S, ∀ᶠ w in 𝓝 w₀, g a w = 0) :
    FreeFamily B W wf := by
  refine ⟨hmem, fun m S ψ hψ hzero a ha p hp => ?_⟩
  -- the values at a fixed `w`, as a function of the hidden states
  let row : Matrix (Fin m × T) d ℝ → Fin m → Matrix T d ℝ := fun ξ i => Matrix.of fun t => ξ (i, t)
  have hrow : Continuous row := continuous_pi fun i => continuous_pi fun t =>
    continuous_apply (A := fun _ : Fin m × T => d → ℝ) (i, t)
  let U : Set (Matrix (Fin m × T) d ℝ) := {ξ | ∀ i, row ξ i ∈ B}
  have hUo : IsOpen U := by
    have h1 : U = ⋂ i, (fun ξ => row ξ i) ⁻¹' B := by ext ξ; simp [U]
    rw [h1]
    exact isOpen_iInter_of_finite fun i => hB.preimage ((continuous_apply i).comp hrow)
  have hU0 : ∀ ξ ∈ U, ∀ t, ξ t ≠ 0 := fun ξ hξ ⟨i, t⟩ => hB0 _ (hξ i) t
  let ξ₀ : Matrix (Fin m × T) d ℝ := Matrix.of fun q => (p q.1).1 q.2
  have hξ₀ : ξ₀ ∈ U := fun i => (hp i).1
  -- at generic hidden states `ψ a` vanishes
  have hgen : ∀ ξ ∈ U ∩ D m, ψ a (fun i => (row ξ i, (p i).2)) = 0 := by
    rintro ξ ⟨hξU, hξD⟩
    obtain ⟨w₀, hw₀, hfree⟩ := hloc m ξ hξU hξD
    let c : (Fin m → Y) → Fin m → Matrix T d ℝ × Y := fun w i => (row ξ i, w i)
    have hc : ∀ w, AnalyticAt ℝ c w := fun w => analyticAt_pi_iff.2 fun i =>
      analyticAt_const.prod ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Y)
        i).analyticAt w)
    have han : ∀ b ∈ S, ∀ w : Fin m → Y, (∀ i, w i ∈ W) →
        AnalyticAt ℝ (fun w => ψ b (c w)) w := fun b hb w hw =>
      AnalyticAt.comp (g := ψ b) (f := c) (hψ b hb (c w) fun i => ⟨hξU i, hw i⟩) (hc w)
    have h1 := hfree S (fun b w => ψ b (c w)) (fun b hb => han b hb w₀ hw₀) (by
      filter_upwards [hzero] with lam hlam
      exact hlam (row ξ) hξU) a ha
    have h2 : AnalyticOnNhd ℝ (fun w => ψ a (c w)) (Set.pi Set.univ fun _ : Fin m => W) :=
      fun w hw => han a ha w fun i => hw i (Set.mem_univ i)
    exact h2.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_univ_pi fun _ => hWc) (fun i _ => hw₀ i) h1
      (fun i _ => (hp i).2 : (fun i => (p i).2) ∈ Set.pi Set.univ fun _ : Fin m => W)
  -- and by continuity at all hidden states
  have hcl := hD m U hUo hU0 hξ₀
  have hcont : ContinuousAt (fun ξ => ψ a (fun i => (row ξ i, (p i).2))) ξ₀ := by
    have h1 : ContinuousAt (ψ a) (fun i => (row ξ₀ i, (p i).2)) := (hψ a ha _ hp).continuousAt
    exact ContinuousAt.comp (f := fun ξ i => (row ξ i, (p i).2)) h1
      (continuous_pi fun i => ((continuous_apply i).comp hrow).prodMk continuous_const).continuousAt
  have h3 : ψ a (fun i => (row ξ₀ i, (p i).2)) ∈ closure ({0} : Set ℝ) :=
    hcont.continuousWithinAt.mem_closure hcl fun ξ hξ => hgen ξ hξ
  rw [closure_singleton] at h3
  exact h3

end Generic

/-! ### Generic scores -/

section Scores

variable {ρ d : Type*} [Fintype ρ] [Fintype d]

/-- The scores without the bias, `n_t Γ_i(t, s) n_s^⊤`. -/
private def scoreQ_wwt {H : Type*} (Γ : H → ρ → ρ → Matrix d d ℝ) (n : Matrix ρ d ℝ) (i : H)
    (t s : ρ) : ℝ :=
  (n t ᵥ* Γ i t s) ⬝ᵥ n s

/-- If a combination of bilinear forms of all pairs of rows vanishes for all signs of two rows, then
the part that belongs to these two rows vanishes. -/
private lemma pair_eq_zero_of_signs_wwt [DecidableEq ρ] (k : ρ → ρ → ℝ) {a₀ b₀ : ρ} (hab : a₀ ≠ b₀)
    (h : ∀ α β : ℝ, (α = 1 ∨ α = -1) → (β = 1 ∨ β = -1) →
      ∑ a, ∑ b, (if a = a₀ then α else if a = b₀ then β else 1)
        * (if b = a₀ then α else if b = b₀ then β else 1) * k a b = 0) :
    k a₀ b₀ + k b₀ a₀ = 0 := by
  have h1 := h 1 1 (Or.inl rfl) (Or.inl rfl)
  have h2 := h (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have h3 := h 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have h4 := h (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have h5 : ∑ a, ∑ b, ((if a = a₀ then if b = b₀ then 4 * k a b else 0 else 0)
      + (if a = b₀ then if b = a₀ then 4 * k a b else 0 else 0)) = 0 := by
    have h6 := congrArg₂ (· - ·) (congrArg₂ (· + ·) h1 h4) (congrArg₂ (· + ·) h2 h3)
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, add_zero, sub_zero] at h6
    refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_) h6
    have hba := hab.symm
    by_cases e1 : a = a₀
    · by_cases e2 : b = a₀
      · simp only [e1, e2, hab, ite_true, ite_false]; ring
      · by_cases e3 : b = b₀
        · simp only [e1, e3, hab, hba, ite_true, ite_false]; ring
        · simp only [e1, e2, e3, hab, ite_true, ite_false]; ring
    · by_cases e4 : a = b₀
      · by_cases e2 : b = a₀
        · simp only [e4, e2, hab, hba, ite_true, ite_false]; ring
        · by_cases e3 : b = b₀
          · simp only [e4, e3, hba, ite_true, ite_false]; ring
          · simp only [e4, e2, e3, hba, ite_true, ite_false]; ring
      · simp only [e1, e4, ite_false]
        split_ifs <;> ring
  have h7 : ∀ (x y : ρ), ∑ a, ∑ b, (if a = x then if b = y then 4 * k a b else 0 else 0)
      = 4 * k x y := by
    intro x y
    rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    · simp
    · intro b _ hb; simp [hb]
    · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro a _ ha; simp [ha]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  simp only [Finset.sum_add_distrib, h7] at h5
  linarith

/-- `pair_eq_zero_of_signs_wwt` for rows that share words: token `a` has the word `word a`, the
signs belong to the words, and of all pairs of tokens with the two given words only `(a₀, b₀)` and
`(b₀, a₀)` occur in the combination. -/
private lemma pair_eq_zero_of_word_signs_wwt {τ : Type*} [Fintype τ] [DecidableEq τ] (word : ρ → τ)
    (k : ρ → ρ → ℝ) {a₀ b₀ : ρ} (hab : word a₀ ≠ word b₀)
    (h1 : ∀ a b, word a = word a₀ → word b = word b₀ → k a b ≠ 0 → a = a₀ ∧ b = b₀)
    (h2 : ∀ a b, word a = word b₀ → word b = word a₀ → k a b ≠ 0 → a = b₀ ∧ b = a₀)
    (h : ∀ α β : ℝ, (α = 1 ∨ α = -1) → (β = 1 ∨ β = -1) →
      ∑ a, ∑ b, (if word a = word a₀ then α else if word a = word b₀ then β else 1)
        * (if word b = word a₀ then α else if word b = word b₀ then β else 1) * k a b = 0) :
    k a₀ b₀ + k b₀ a₀ = 0 := by
  classical
  -- the sum of `k` over the pairs of tokens with two given words
  let k' : τ → τ → ℝ := fun u v =>
    ∑ a, ∑ b, if word a = u then if word b = v then k a b else 0 else 0
  have hsum : ∀ s : τ → ℝ, ∑ u, ∑ v, s u * s v * k' u v
      = ∑ a, ∑ b, s (word a) * s (word b) * k a b := by
    intro s
    have e : ∀ a b, s (word a) * s (word b) * k a b
        = ∑ u, ∑ v, s u * s v * (if word a = u then if word b = v then k a b else 0 else 0) := by
      intro a b
      rw [Finset.sum_eq_single (word a), Finset.sum_eq_single (word b)]
      · simp only [ite_true]
      · intro v _ hv
        rw [ite_eq_left rfl, ite_eq_right hv.symm, mul_zero]
      · intro hv; exact absurd (Finset.mem_univ _) hv
      · intro u _ hu
        exact Finset.sum_eq_zero fun v _ => by rw [ite_eq_right hu.symm, mul_zero]
      · intro hu; exact absurd (Finset.mem_univ _) hu
    simp only [e, k', Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun u _ => Finset.sum_comm) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact Eq.trans (Finset.sum_congr rfl fun u _ => Finset.sum_comm) Finset.sum_comm
  -- only one pair of tokens has the two words
  have hone : ∀ x y : ρ, (∀ a b, word a = word x → word b = word y → k a b ≠ 0 → a = x ∧ b = y) →
      k' (word x) (word y) = k x y := by
    intro x y hxy
    show ∑ a, ∑ b, (if word a = word x then if word b = word y then k a b else 0 else 0) = k x y
    have h0 : ∀ a b, ¬ (a = x ∧ b = y) →
        (if word a = word x then if word b = word y then k a b else 0 else 0) = 0 := by
      intro a b hn
      split_ifs with e1 e2
      · by_contra hk
        exact hn (hxy a b e1 e2 hk)
      · rfl
      · rfl
    rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
    · simp only [ite_true]
    · intro b _ hb; exact h0 x b fun e => hb e.2
    · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro a _ ha; exact Finset.sum_eq_zero fun b _ => h0 a b fun e => ha e.1
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have key := pair_eq_zero_of_signs_wwt k' hab fun α β hα hβ =>
    (hsum fun u => if u = word a₀ then α else if u = word b₀ then β else 1).trans (h α β hα hβ)
  rw [hone a₀ b₀ h1, hone b₀ a₀ h2] at key
  exact key

/-- For a dense set of word tuples `ξ`, no rational combination of the scores of the seen pairs of
tokens with row sums `0` vanishes unless it is trivial. Token `a` has the word `word a` and lies in
the context `ctx a`; the words of a context are different, and no two words occur together in two
contexts. The part of a relation `κ` in the words of two different tokens `a`, `b` of one context is
`∑_i n_a (κ_{iab} Γ_i(a,b) + κ_{iba} Γ_i(b,a)^⊤) n_b^⊤`; the diagonal of `κ` follows from the row
sums, so the matrices `Γ_i(a, a)` need no condition. -/
private lemma subset_closure_scores_wwt [DecidableEq d] (z : Bool) (hd : 2 ≤ Fintype.card d)
    {H τ P : Type*} [Fintype H] [Fintype τ] (sees : ρ → ρ → Prop) (ctx : ρ → P) (word : ρ → τ)
    (hctx : ∀ a b, sees a b → ctx a = ctx b)
    (hinj : ∀ a b, ctx a = ctx b → word a = word b → a = b)
    (hpair : ∀ a b a' b', ctx a = ctx b → ctx a' = ctx b' → a ≠ b → word a' = word a →
      word b' = word b → ctx a' = ctx a)
    (Γ : H → ρ → ρ → Matrix d d ℝ)
    (hΓ : ∀ a b, a ≠ b → sees a b → LinearIndependent ℚ
      (Sum.elim (fun i => Γ i a b) fun i => (Γ i b a)ᵀ)) (U : Set (Matrix τ d ℝ))
    (hU : IsOpen U) (hU0 : ∀ ξ ∈ U, ∀ t, ξ t ≠ 0) :
    U ⊆ closure (U ∩ {ξ | ∀ lam : H → ρ → ρ → ℚ, lam ≠ 0 → (∀ i t, ∑ s, lam i t s = 0) →
      (∀ i t s, ¬ sees t s → lam i t s = 0) →
      ∑ i, ∑ t, ∑ s, (lam i t s : ℝ)
        * scoreQ_wwt Γ (Matrix.of fun a => chi0 z ξ (word a)) i t s ≠ 0}) := by
  classical
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  refine (subset_closure_generic_wwt hd
    (I := {lam : H → ρ → ρ → ℚ // lam ≠ 0 ∧ (∀ i t, ∑ s, lam i t s = 0) ∧
      ∀ i t s, ¬ sees t s → lam i t s = 0})
    (fun lam ξ => ∑ i, ∑ t, ∑ s, (lam.1 i t s : ℝ)
      * scoreQ_wwt Γ (Matrix.of fun a => chi0 z ξ (word a)) i t s)
    (fun lam ξ hξ => ?_) (fun lam => ?_) U hU hU0).trans
    (closure_mono fun ξ hξ => ⟨hξ.1, fun lam h1 h2 h3 => hξ.2 ⟨lam, h1, h2, h3⟩⟩)
  · refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun t _ =>
      Finset.analyticAt_fun_sum _ fun s _ => analyticAt_const.fun_mul ?_
    exact Finset.analyticAt_fun_sum _ fun b _ => (Finset.analyticAt_fun_sum _ fun a _ =>
      (analyticAt_chi0_wwt z hξ (word t) a).fun_mul analyticAt_const).fun_mul
        (analyticAt_chi0_wwt z hξ (word s) b)
  · obtain ⟨lam, hne, hrow, hmask⟩ := lam
    by_contra! h
    -- the form of two tokens
    let K : ρ → ρ → (d → ℝ) → (d → ℝ) → ℝ := fun a b x y =>
      ∑ i, (lam i a b : ℝ) * ((x ᵥ* Γ i a b) ⬝ᵥ y)
    have hK : ∀ a b (r r' : ℝ) x y, K a b (r • x) (r' • y) = r * r' * K a b x y := by
      intro a b r r' x y
      simp only [K, Matrix.smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    -- it vanishes for two tokens of different contexts
    have hKctx : ∀ a b x y, K a b x y ≠ 0 → ctx a = ctx b := by
      intro a b x y hk
      by_contra hab
      refine hk (Finset.sum_eq_zero fun i _ => ?_)
      rw [hmask i a b fun hs => hab (hctx a b hs), Rat.cast_zero, zero_mul]
    have hsum : ∀ ξ : Matrix τ d ℝ, (∀ t, ξ t ≠ 0) →
        ∑ a, ∑ b, K a b (rowChi_wwt z (ξ (word a))) (rowChi_wwt z (ξ (word b))) = 0 := by
      intro ξ hξ
      rw [← h ξ hξ]
      simp only [scoreQ_wwt, chi0_row_wwt, K]
      rw [Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun b _ => Finset.sum_comm) ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    have he : (fun _ : d => (1 : ℝ)) ≠ 0 := fun h0 => by
      obtain ⟨i⟩ := ‹Nonempty d›
      exact one_ne_zero (congrFun h0 i)
    -- the part of the words of two different tokens of one context vanishes
    have hpart : ∀ a₀ b₀, a₀ ≠ b₀ → ctx a₀ = ctx b₀ → ∀ u v : d → ℝ, u ≠ 0 → v ≠ 0 →
        K a₀ b₀ u v + K b₀ a₀ v u = 0 := by
      intro a₀ b₀ hab hc u v hu hv
      have hwab : word a₀ ≠ word b₀ := fun e => hab (hinj a₀ b₀ hc e)
      let base : τ → d → ℝ := fun w =>
        if w = word a₀ then u else if w = word b₀ then v else fun _ => 1
      have hbase : ∀ w, base w ≠ 0 := fun w => by
        simp only [base]; split_ifs
        · exact hu
        · exact hv
        · exact he
      have h1 := pair_eq_zero_of_word_signs_wwt word
        (fun a b => K a b (rowChi_wwt z (base (word a))) (rowChi_wwt z (base (word b)))) hwab
        (fun a b ha hb hk => by
          have e1 := hKctx a b _ _ hk
          have e2 := hpair a₀ b₀ a b hc e1 hab ha hb
          exact ⟨hinj a a₀ e2 ha, hinj b b₀ (e1.symm.trans (e2.trans hc)) hb⟩)
        (fun a b ha hb hk => by
          have e1 := hKctx a b _ _ hk
          have e2 := hpair b₀ a₀ a b hc.symm e1 hab.symm ha hb
          exact ⟨hinj a b₀ e2 ha, hinj b a₀ (e1.symm.trans (e2.trans hc.symm)) hb⟩) (by
          intro α β hα hβ
          let s : τ → ℝ := fun w => if w = word a₀ then α else if w = word b₀ then β else 1
          have hs : ∀ w, s w = 1 ∨ s w = -1 := fun w => by
            simp only [s]; split_ifs
            · exact hα
            · exact hβ
            · exact Or.inl rfl
          have hχ : ∀ w, rowChi_wwt z (s w • base w) = s w • rowChi_wwt z (base w) := fun w => by
            rcases hs w with h2 | h2
            · rw [h2, one_smul, one_smul]
            · rw [h2, neg_one_smul, neg_one_smul, rowChi_neg_wwt]
          have h3 := hsum (Matrix.of fun w => s w • base w) (fun w => by
            have h2 : s w ≠ 0 := by rcases hs w with h2 | h2 <;> rw [h2] <;> norm_num
            exact smul_ne_zero h2 (hbase w))
          rw [← h3]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          show s (word a) * s (word b) * _ = K a b (rowChi_wwt z (s (word a) • base (word a)))
            (rowChi_wwt z (s (word b) • base (word b)))
          rw [hχ, hχ, hK])
      have ea : base (word a₀) = u := by simp only [base, ite_true]
      have eb : base (word b₀) = v := by simp only [base, hwab.symm, ite_true, ite_false]
      rw [ea, eb] at h1
      obtain ⟨r, hr, h2⟩ := rowChi_pos_wwt z hu
      obtain ⟨r', hr', h3⟩ := rowChi_pos_wwt z hv
      rw [h2, h3, hK, hK] at h1
      have h4 : (r * r') * (K a₀ b₀ u v + K b₀ a₀ v u) = 0 := by linarith
      exact (mul_eq_zero.1 h4).resolve_left (mul_pos hr hr').ne'
    have hentry : ∀ (M : Matrix d d ℝ) (a b : d),
        (Pi.single a (1 : ℝ) ᵥ* M) ⬝ᵥ Pi.single b (1 : ℝ) = M a b := fun M a b => by
      rw [Matrix.single_one_vecMul, dotProduct_single, mul_one]
      rfl
    -- so all coefficients off the diagonal vanish, and then all
    have hoff : ∀ i a₀ b₀, a₀ ≠ b₀ → lam i a₀ b₀ = 0 := by
      intro i a₀ b₀ hab
      by_cases hsee : sees a₀ b₀
      swap
      · exact hmask i a₀ b₀ hsee
      refine (Fintype.linearIndependent_iff.1 (hΓ a₀ b₀ hab hsee))
        (Sum.elim (fun i => lam i a₀ b₀) fun i => lam i b₀ a₀) ?_ (Sum.inl i)
      rw [Fintype.sum_sum_type]
      ext a b
      have h2 := hpart a₀ b₀ hab (hctx _ _ hsee) (Pi.single a 1) (Pi.single b 1) (by simp)
        (by simp)
      simp only [K, hentry] at h2
      simpa only [Sum.elim_inl, Sum.elim_inr, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply, Rat.smul_def, Matrix.transpose_apply, Matrix.zero_apply] using h2
    refine hne (funext fun i => funext fun t => funext fun s => ?_)
    by_cases hts : t = s
    · subst hts
      have h1 := hrow i t
      rwa [Finset.sum_eq_single t (fun s _ hs => hoff i t s hs.symm)
        (fun hs => absurd (Finset.mem_univ t) hs)] at h1
    · exact hoff i t s hts

end Scores

/-! ### The winners of a generic hidden state, and the rates -/

section Winners

variable {T : Type*} [Fintype T]

/-- The indices of the small terms: a head `i`, a token `t`, and a token `s` that `t` sees and that
is not the winner `w i t`. -/
private abbrev SmallIdx_wwt {H : Type*} (sees : T → T → Prop) (w : H → T → T) : Type _ :=
  {p : H × T × T // sees p.2.1 p.2.2 ∧ p.2.2 ≠ w p.1 p.2.1}

/-- For scores `q` without nontrivial rational relations of the seen pairs with row sums `0`,
every token has, in
every head, one seen token with the largest score, and the differences to the other scores are
linearly independent over `ℚ`. -/
private lemma exists_winner_wwt {H : Type*} [Fintype H] (sees : T → T → Prop) [DecidableRel sees]
    (hsees : ∀ t, ∃ s, sees t s) (q : H → T → T → ℝ)
    (hq : ∀ lam : H → T → T → ℚ, lam ≠ 0 → (∀ i t, ∑ s, lam i t s = 0) →
      (∀ i t s, ¬ sees t s → lam i t s = 0) →
      ∑ i, ∑ t, ∑ s, (lam i t s : ℝ) * q i t s ≠ 0) :
    ∃ w : H → T → T, (∀ i t, sees t (w i t)) ∧
      (∀ i t s, sees t s → s ≠ w i t → q i t s < q i t (w i t)) ∧
      LinearIndependent ℚ (fun p : SmallIdx_wwt sees w =>
        q p.1.1 p.1.2.1 (w p.1.1 p.1.2.1) - q p.1.1 p.1.2.1 p.1.2.2) := by
  classical
  -- two scores of one row are different
  have hinj : ∀ i t s s', sees t s → sees t s' → s ≠ s' → q i t s ≠ q i t s' := by
    intro i t s s' h1 h1' hs heq
    let lam : H → T → T → ℚ := fun i' t' r =>
      if i' = i ∧ t' = t then (if r = s then 1 else 0) - (if r = s' then 1 else 0) else 0
    refine hq lam ?_ ?_ ?_ ?_
    · intro h0
      have := congrFun (congrFun (congrFun h0 i) t) s
      simp [lam, hs] at this
    · intro i' t'
      by_cases h : i' = i ∧ t' = t
      · simp [lam, h]
      · simp [lam, h]
    · intro i' t' r hr
      by_cases h : i' = i ∧ t' = t
      · have e1 : r ≠ s := fun e => hr (by rw [h.2, e]; exact h1)
        have e2 : r ≠ s' := fun e => hr (by rw [h.2, e]; exact h1')
        simp [lam, h, e1, e2]
      · simp [lam, h]
    · rw [Finset.sum_eq_single i, Finset.sum_eq_single t]
      · have h1 : ∀ r, ((lam i t r : ℚ) : ℝ) * q i t r
            = (if r = s then q i t r else 0) - (if r = s' then q i t r else 0) := by
          intro r
          simp only [lam, and_self, ite_true]
          split_ifs <;> simp
        simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [heq, sub_self]
      · intro t' _ ht'
        exact Finset.sum_eq_zero fun r _ => by simp [lam, ht']
      · intro h; exact absurd (Finset.mem_univ t) h
      · intro i' _ hi'
        exact Finset.sum_eq_zero fun t' _ => Finset.sum_eq_zero fun r _ => by simp [lam, hi']
      · intro h; exact absurd (Finset.mem_univ i) h
  -- the winner
  have hw : ∀ i t, ∃ w, sees t w ∧ ∀ s, sees t s → s ≠ w → q i t s < q i t w := by
    intro i t
    obtain ⟨s₀, hs₀⟩ := hsees t
    obtain ⟨w, hw1, hw2⟩ := (Finset.univ.filter fun s => sees t s).exists_max_image (q i t)
      ⟨s₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs₀⟩⟩
    refine ⟨w, (Finset.mem_filter.1 hw1).2, fun s hs hne => ?_⟩
    exact lt_of_le_of_ne (hw2 s (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩))
      (hinj i t s w hs (Finset.mem_filter.1 hw1).2 hne)
  choose w hw1 hw2 using hw
  refine ⟨w, hw1, hw2, ?_⟩
  -- a relation of the rates is a relation of the scores with row sums `0`
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let g' : H → T → T → ℚ := fun i t s =>
    if h : sees t s ∧ s ≠ w i t then g ⟨(i, t, s), h⟩ else 0
  let lam : H → T → T → ℚ := fun i t s => (if s = w i t then ∑ r, g' i t r else 0) - g' i t s
  have hlam : lam = 0 := by
    by_contra hne
    refine hq lam hne (fun i t => ?_) (fun i t s hs => ?_) ?_
    · simp only [lam, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        sub_self]
    · -- the winner is seen, so the relation has only seen pairs
      have e1 : s ≠ w i t := fun e => hs (by rw [e]; exact hw1 i t)
      have e2 : ¬ (sees t s ∧ s ≠ w i t) := fun h => hs h.1
      simp only [lam, g', e1, e2, ite_false, dite_false, sub_self]
    · have h1 : ∀ i t, ∑ s, ((lam i t s : ℚ) : ℝ) * q i t s
          = ∑ s, (g' i t s : ℝ) * (q i t (w i t) - q i t s) := by
        intro i t
        have h2 : ∀ s, ((lam i t s : ℚ) : ℝ) * q i t s
            = (if s = w i t then (∑ r, (g' i t r : ℝ)) * q i t s else 0)
              - (g' i t s : ℝ) * q i t s := by
          intro s
          simp only [lam]
          split_ifs
          · push_cast; ring
          · push_cast; ring
        simp only [h2, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          mul_sub, Finset.sum_mul]
      simp only [h1]
      have h3 : ∑ p : H × T × T, (g' p.1 p.2.1 p.2.2 : ℝ)
          * (q p.1 p.2.1 (w p.1 p.2.1) - q p.1 p.2.1 p.2.2) = 0 := by
        rw [← Finset.sum_filter_of_ne (p := fun p : H × T × T =>
          sees p.2.1 p.2.2 ∧ p.2.2 ≠ w p.1 p.2.1) ?_]
        · rw [Finset.sum_subtype (p := fun p : H × T × T =>
            sees p.2.1 p.2.2 ∧ p.2.2 ≠ w p.1 p.2.1) _ (fun x => by simp)]
          rw [← hg]
          refine Finset.sum_congr rfl fun p _ => ?_
          have h4 : g' p.1.1 p.1.2.1 p.1.2.2 = g p := dite_eq_left p.2
          rw [h4, Rat.smul_def]
        · intro p _ hne'
          by_contra hp
          have h4 : g' p.1 p.2.1 p.2.2 = 0 := dite_eq_right hp
          exact hne' (by rw [h4, Rat.cast_zero, zero_mul])
      simp only [Fintype.sum_prod_type] at h3
      exact h3
  rintro ⟨⟨i, t, s⟩, hp⟩
  have h1 := congrFun (congrFun (congrFun hlam i) t) s
  have h2 : lam i t s = -g ⟨(i, t, s), hp⟩ := by
    simp only [lam, g']
    rw [ite_eq_right hp.2, dite_eq_left hp, zero_sub]
  rw [h2] at h1
  exact neg_eq_zero.1 h1

/-! ### The weights as functions of the small terms -/

section Weights

variable {H : Type*} {sees : T → T → Prop} {w : H → T → T}

open Classical in
/-- The weights before the division by their row sums: `1` at the winner, the small terms `ζ` at the
other seen tokens, `0` elsewhere. -/
private noncomputable def numW_wwt (w : H → T → T) (ζ : SmallIdx_wwt sees w → ℝ) (i : H) (t s : T) :
    ℝ :=
  if h : sees t s ∧ s ≠ w i t then ζ ⟨(i, t, s), h⟩ else if s = w i t then 1 else 0

/-- The weights `ζ_s / ∑_r ζ_r` (with `ζ = 1` at the winner). -/
private noncomputable def ofSmall_wwt (w : H → T → T) (ζ : SmallIdx_wwt sees w → ℝ) (i : H) :
    Matrix T T ℝ :=
  Matrix.of fun t s => numW_wwt w ζ i t s / ∑ r, numW_wwt w ζ i t r

omit [Fintype T] in
private lemma numW_winner_wwt (ζ : SmallIdx_wwt sees w → ℝ) (i : H) (t : T) :
    numW_wwt w ζ i t (w i t) = 1 := by
  unfold numW_wwt
  rw [dite_eq_right (fun h => h.2 rfl), ite_eq_left rfl]

omit [Fintype T] in
private lemma numW_small_wwt (ζ : SmallIdx_wwt sees w → ℝ) (i : H) (t s : T) (hs : sees t s)
    (hne : s ≠ w i t) : numW_wwt w ζ i t s = ζ ⟨(i, t, s), hs, hne⟩ := by
  unfold numW_wwt
  rw [dite_eq_left ⟨hs, hne⟩]

omit [Fintype T] in
private lemma numW_unseen_wwt (ζ : SmallIdx_wwt sees w → ℝ) (i : H) (t s : T) (hs : ¬ sees t s)
    (hne : s ≠ w i t) : numW_wwt w ζ i t s = 0 := by
  unfold numW_wwt
  rw [dite_eq_right (fun h => hs h.1), ite_eq_right hne]

open Classical in
omit [Fintype T] in
private lemma numW_zero_wwt (i : H) (t s : T) :
    numW_wwt w (0 : SmallIdx_wwt sees w → ℝ) i t s = if s = w i t then 1 else 0 := by
  by_cases hne : s = w i t
  · rw [hne, numW_winner_wwt, ite_eq_left rfl]
  · rw [ite_eq_right hne]
    by_cases hs : sees t s
    · rw [numW_small_wwt _ _ _ _ hs hne]; rfl
    · exact numW_unseen_wwt _ _ _ _ hs hne

private lemma sum_numW_zero_wwt (i : H) (t : T) :
    ∑ r, numW_wwt w (0 : SmallIdx_wwt sees w → ℝ) i t r = 1 := by
  classical
  simp only [numW_zero_wwt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The weights are analytic in the small terms at `0`. -/
private lemma analyticAt_ofSmall_wwt [Fintype (SmallIdx_wwt sees w)] (i : H) :
    AnalyticAt ℝ (fun ζ : SmallIdx_wwt sees w → ℝ => ofSmall_wwt w ζ i) 0 := by
  have hnum : ∀ t s, AnalyticAt ℝ (fun ζ : SmallIdx_wwt sees w → ℝ => numW_wwt w ζ i t s) 0 := by
    intro t s
    by_cases h : sees t s ∧ s ≠ w i t
    · simp only [numW_small_wwt _ i t s h.1 h.2]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : SmallIdx_wwt sees w => ℝ)
        ⟨(i, t, s), h.1, h.2⟩).analyticAt 0
    · unfold numW_wwt
      simp only [h, dite_false]
      exact analyticAt_const
  refine analyticAt_pi_iff.2 fun t => analyticAt_pi_iff.2 fun s => ?_
  have hne : ∑ r, numW_wwt w (0 : SmallIdx_wwt sees w → ℝ) i t r ≠ 0 := by
    rw [sum_numW_zero_wwt]
    exact one_ne_zero
  exact (hnum t s).fun_div (Finset.analyticAt_fun_sum _ fun r _ => hnum t r) hne

open Classical in
/-- At `ζ = 0` every token attends to its winner. -/
private lemma ofSmall_zero_wwt (i : H) (t s : T) :
    ofSmall_wwt w (0 : SmallIdx_wwt sees w → ℝ) i t s = if s = w i t then 1 else 0 := by
  show numW_wwt w _ i t s / ∑ r, numW_wwt w _ i t r = _
  rw [sum_numW_zero_wwt, div_one, numW_zero_wwt]

/-- **The attention weights with the scores `λ n_t Γ_i(t, s) n_s^⊤ + b_i(t, s)`** are the weights
with the small terms `e^{b_i(t,s) - b_i(t,w)} exp(-r λ)`, where `r` is the difference of the largest
score and the score at `λ = 1`, without the bias. -/
private lemma weights_eq_ofSmall_wwt [DecidableRel sees] (hw : ∀ i t, sees t (w i t)) {d : Type*}
    [Fintype d] (Γ : H → T → T → Matrix d d ℝ) (b : H → T → T → ℝ) (n : Matrix T d ℝ) (τ : ℝ)
    (i : H) :
    pairWeights sees (fun i t s => τ • Γ i t s) b n i
      = ofSmall_wwt w (fun p : SmallIdx_wwt sees w =>
      Real.exp (b p.1.1 p.1.2.1 p.1.2.2 - b p.1.1 p.1.2.1 (w p.1.1 p.1.2.1))
        * Real.exp (-((scoreQ_wwt Γ n p.1.1 p.1.2.1 (w p.1.1 p.1.2.1)
          - scoreQ_wwt Γ n p.1.1 p.1.2.1 p.1.2.2) * τ))) i := by
  ext t s
  let Z : Matrix T T ℝ := pairScores (fun t s => τ • Γ i t s) (b i) n
  have hscale : ∀ s, Z t s = τ * scoreQ_wwt Γ n i t s + b i t s := by
    intro s
    show (n t ᵥ* (τ • Γ i t s)) ⬝ᵥ n s + b i t s = _
    rw [Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul]
    rfl
  -- every numerator is the largest exponential times `numW`
  set ζ : SmallIdx_wwt sees w → ℝ := fun p =>
    Real.exp (b p.1.1 p.1.2.1 p.1.2.2 - b p.1.1 p.1.2.1 (w p.1.1 p.1.2.1))
      * Real.exp (-((scoreQ_wwt Γ n p.1.1 p.1.2.1 (w p.1.1 p.1.2.1)
        - scoreQ_wwt Γ n p.1.1 p.1.2.1 p.1.2.2) * τ)) with hζ
  have hnum : ∀ s, (if sees t s then Real.exp (Z t s) else 0)
      = Real.exp (τ * scoreQ_wwt Γ n i t (w i t) + b i t (w i t)) * numW_wwt w ζ i t s := by
    intro s
    by_cases hne : s = w i t
    · rw [hne, numW_winner_wwt, mul_one, ite_eq_left (hw i t), hscale]
    · by_cases hs : sees t s
      · rw [ite_eq_left hs, numW_small_wwt _ _ _ _ hs hne, hscale]
        show _ = _ * (Real.exp _ * Real.exp _)
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      · rw [ite_eq_right hs, numW_unseen_wwt _ _ _ _ hs hne, mul_zero]
  show (if sees t s then Real.exp (Z t s)
      / ∑ s', (if sees t s' then Real.exp (Z t s') else 0) else 0)
    = numW_wwt w ζ i t s / ∑ r, numW_wwt w ζ i t r
  have h2 : (if sees t s then Real.exp (Z t s)
      / ∑ s', (if sees t s' then Real.exp (Z t s') else 0) else 0)
      = (if sees t s then Real.exp (Z t s) else 0)
      / ∑ s', (if sees t s' then Real.exp (Z t s') else 0) := by
    split_ifs
    · rfl
    · rw [zero_div]
  rw [h2]
  simp only [hnum]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- At `ζ = 0` the row sums are `1`. -/
private lemma sum_ofSmall_zero_wwt (i : H) (t : T) :
    ∑ s, ofSmall_wwt w (0 : SmallIdx_wwt sees w → ℝ) i t s = 1 := by
  classical
  simp only [ofSmall_zero_wwt, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Weights `π` with row sums `1` are the weights with the small terms `π_{ts} / π_{t w}`. -/
private lemma ofSmall_quot_wwt (π : H → Matrix T T ℝ) (hsum : ∀ i t, ∑ s, π i t s = 1)
    (hmask : ∀ i t s, ¬ sees t s → π i t s = 0) (hne : ∀ i t, π i t (w i t) ≠ 0) :
    ofSmall_wwt w (fun p : SmallIdx_wwt sees w =>
      π p.1.1 p.1.2.1 p.1.2.2 / π p.1.1 p.1.2.1 (w p.1.1 p.1.2.1)) = π := by
  funext i
  ext t s
  set ζ : SmallIdx_wwt sees w → ℝ := fun p =>
    π p.1.1 p.1.2.1 p.1.2.2 / π p.1.1 p.1.2.1 (w p.1.1 p.1.2.1) with hζ
  show numW_wwt w ζ i t s / ∑ r, numW_wwt w ζ i t r = _
  have hnum : ∀ s, numW_wwt w ζ i t s = π i t s / π i t (w i t) := by
    intro s
    by_cases h : s = w i t
    · rw [h, numW_winner_wwt, div_self (hne i t)]
    · by_cases hs : sees t s
      · rw [numW_small_wwt _ _ _ _ hs h]
      · rw [numW_unseen_wwt _ _ _ _ hs h, hmask i t s hs, zero_div]
  simp only [hnum]
  rw [← Finset.sum_div, hsum]
  have := hne i t
  field_simp

end Weights

end Winners

/-! ### The weights off the diagonal of the contexts of `m'` word tuples -/

section Stack

variable {T : Type*} {m' m : ℕ} {H : Type} {sees : T → T → Prop}

/-- The mask for the contexts of several word tuples: a token sees tokens of its own
context only. -/
private abbrev stackSees_wwt (P : Type) (sees : T → T → Prop) (a b : P × T) : Prop :=
  a.1 = b.1 ∧ sees a.2 b.2

/-- The entries off the diagonal of weights for the contexts `k` of the word tuples `l`. -/
private def restr_wwt (sees : T → T → Prop)
    (π : H → Matrix ((Fin m' × Fin m) × T) ((Fin m' × Fin m) × T) ℝ) :
    Fin m' → Fin m → H → OffDiag sees → ℝ :=
  fun l k i p => π i ((l, k), p.1.1) ((l, k), p.1.2)

open Classical in
/-- Entries `y` off the diagonal as a matrix. -/
private noncomputable def offPart_wwt (y : Fin m' → Fin m → H → OffDiag sees → ℝ) (i : H)
    (a b : (Fin m' × Fin m) × T) : ℝ :=
  if h : a.1 = b.1 ∧ a.2 ≠ b.2 ∧ sees a.2 b.2 then y a.1.1 a.1.2 i ⟨(a.2, b.2), h.2⟩ else 0

open Classical in
/-- The weights with the entries `y` off the diagonal and the row sums `1`. -/
private noncomputable def full_wwt [Fintype T] (y : Fin m' → Fin m → H → OffDiag sees → ℝ) (i : H) :
    Matrix ((Fin m' × Fin m) × T) ((Fin m' × Fin m) × T) ℝ :=
  Matrix.of fun a b => (if a = b then 1 - ∑ r, offPart_wwt y i a r else 0) + offPart_wwt y i a b

variable [Fintype T]

private lemma sum_full_wwt (y : Fin m' → Fin m → H → OffDiag sees → ℝ) (i : H)
    (a : (Fin m' × Fin m) × T) :
    ∑ b, full_wwt y i a b = 1 := by
  classical
  show ∑ b, ((if a = b then 1 - ∑ r, offPart_wwt y i a r else 0) + offPart_wwt y i a b) = 1
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

private lemma full_unseen_wwt (hrefl : ∀ t, sees t t)
    (y : Fin m' → Fin m → H → OffDiag sees → ℝ) (i : H) (a b : (Fin m' × Fin m) × T)
    (h : ¬ stackSees_wwt (Fin m' × Fin m) sees a b) : full_wwt y i a b = 0 := by
  classical
  have hab : a ≠ b := fun e => h (by rw [e]; exact ⟨rfl, hrefl _⟩)
  have h1 : ¬ (a.1 = b.1 ∧ a.2 ≠ b.2 ∧ sees a.2 b.2) := fun h' => h ⟨h'.1, h'.2.2⟩
  show (if a = b then _ else 0) + offPart_wwt y i a b = 0
  rw [ite_eq_right hab, offPart_wwt, dite_eq_right h1, add_zero]

private lemma restr_full_wwt (y : Fin m' → Fin m → H → OffDiag sees → ℝ) :
    restr_wwt sees (full_wwt y) = y := by
  classical
  funext l k i p
  have hab : (((l, k), p.1.1) : (Fin m' × Fin m) × T) ≠ ((l, k), p.1.2) :=
    fun e => p.2.1 (congrArg Prod.snd e)
  show (if (((l, k), p.1.1) : (Fin m' × Fin m) × T) = ((l, k), p.1.2) then _ else 0)
    + offPart_wwt y i ((l, k), p.1.1) ((l, k), p.1.2) = y l k i p
  rw [ite_eq_right hab, zero_add, offPart_wwt, dite_eq_left ⟨rfl, p.2⟩]

private lemma full_restr_wwt (π : H → Matrix ((Fin m' × Fin m) × T) ((Fin m' × Fin m) × T) ℝ)
    (hsum : ∀ i a, ∑ b, π i a b = 1)
    (hmask : ∀ i a b, ¬ stackSees_wwt (Fin m' × Fin m) sees a b → π i a b = 0) :
    full_wwt (restr_wwt sees π) = π := by
  classical
  have h1 : ∀ i a b, offPart_wwt (restr_wwt sees π) i a b
      = π i a b - if a = b then π i a a else 0 := by
    intro i a b
    unfold offPart_wwt
    by_cases hab : a = b
    · subst hab
      rw [dite_eq_right (fun h => h.2.1 rfl), ite_eq_left rfl, sub_self]
    · rw [ite_eq_right hab, sub_zero]
      by_cases h : a.1 = b.1 ∧ a.2 ≠ b.2 ∧ sees a.2 b.2
      · rw [dite_eq_left h]
        show π i (a.1, a.2) (a.1, b.2) = π i a b
        rw [show ((a.1, b.2) : (Fin m' × Fin m) × T) = b from Prod.ext h.1 rfl]
      · rw [dite_eq_right h]
        refine (hmask i a b fun h' => h ⟨h'.1, fun e => hab (Prod.ext h'.1 e), h'.2⟩).symm
  funext i
  ext a b
  show (if a = b then 1 - ∑ r, offPart_wwt (restr_wwt sees π) i a r else 0)
    + offPart_wwt (restr_wwt sees π) i a b = π i a b
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, hsum]
  split_ifs with hab
  · rw [hab]; ring
  · ring

private lemma continuous_full_wwt (i : H) (a b : (Fin m' × Fin m) × T) :
    Continuous fun y : Fin m' → Fin m → H → OffDiag sees → ℝ => full_wwt y i a b := by
  classical
  have h1 : ∀ a b, Continuous
      fun y : Fin m' → Fin m → H → OffDiag sees → ℝ => offPart_wwt y i a b := by
    intro a b
    unfold offPart_wwt
    split_ifs with h
    · exact (continuous_apply _).comp ((continuous_apply i).comp
        ((continuous_apply a.1.2).comp (continuous_apply a.1.1)))
    · exact continuous_const
  show Continuous fun y : Fin m' → Fin m → H → OffDiag sees → ℝ =>
    (if a = b then 1 - ∑ r, offPart_wwt y i a r else 0) + offPart_wwt y i a b
  have h2 : Continuous fun y : Fin m' → Fin m → H → OffDiag sees → ℝ =>
      if a = b then 1 - ∑ r, offPart_wwt y i a r else 0 := by
    by_cases hab : a = b
    · simp only [hab, ite_true]
      exact continuous_const.sub (continuous_finsetSum _ fun r _ => h1 b r)
    · simp only [hab, ite_false]
      exact continuous_const
  exact h2.add (h1 a b)

/-- The attention weights of one of several stacked contexts. -/
private lemma pairWeights_stack_wwt [DecidableRel sees] {P : Type} [Fintype P] [DecidableEq P]
    {d : Type*} [Fintype d] (n : Matrix (P × T) d ℝ) (Γ : H → T → T → Matrix d d ℝ)
    (b : H → T → T → ℝ) (i : H) (l : P) (t s : T) :
    pairWeights sees Γ b (Matrix.of fun t => n (l, t)) i t s
      = pairWeights (stackSees_wwt P sees) (fun i a c => Γ i a.2 c.2) (fun i a c => b i a.2 c.2)
          n i (l, t) (l, s) := by
  let Z : Matrix (P × T) (P × T) ℝ :=
    pairScores (fun a c => Γ i a.2 c.2) (fun a c => b i a.2 c.2) n
  have h1 : ∀ t s, pairScores (Γ i) (b i) (Matrix.of fun t => n (l, t)) t s
      = Z (l, t) (l, s) := fun t s => rfl
  show attnWeights sees _ t s = attnWeights (stackSees_wwt P sees) Z (l, t) (l, s)
  unfold attnWeights
  simp only [Matrix.of_apply, h1]
  have h2 : ∑ s' : P × T, (if stackSees_wwt P sees (l, t) s' then
        Real.exp (Z (l, t) s') else 0)
      = ∑ s', if sees t s' then Real.exp (Z (l, t) (l, s')) else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
    · simp only [stackSees_wwt, true_and]
    · intro l' _ hl'
      refine Finset.sum_eq_zero fun s' _ => ite_eq_right fun h => hl' h.1.symm
    · intro hl; exact absurd (Finset.mem_univ l) hl
  rw [h2]
  by_cases hs : sees t s
  · have h3 : stackSees_wwt P sees (l, t) (l, s) := ⟨rfl, hs⟩
    rw [ite_eq_left hs, ite_eq_left h3]
  · have h3 : ¬ stackSees_wwt P sees (l, t) (l, s) := fun h => hs h.2
    rw [ite_eq_right hs, ite_eq_right h3]

end Stack

universe u

/-- **The attention weights on several contexts are free,** when the words of every context are
different and no two words occur together in two different contexts. -/
theorem freeFamily_wordWeights {T : Type u} {d : Type*} [Fintype T] [DecidableEq T] [Fintype d]
    [DecidableEq d] (z : Bool) (hd : 2 ≤ Fintype.card d) (sees : T → T → Prop) [DecidableRel sees]
    (hrefl : ∀ t, sees t t) {H : Type} [Fintype H] (Γ : H → T → T → Matrix d d ℝ)
    (b : H → T → T → ℝ)
    (hΓ : ∀ t s, t ≠ s → LinearIndependent ℚ
      (Sum.elim (fun i => Γ i t s) fun i => (Γ i s t)ᵀ))
    {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω) (hΩ0 : ∀ u ∈ Ω, u ≠ 0)
    (m : ℕ) (𝒱 : Type) [Fintype 𝒱] (c : Fin m → T → 𝒱) (hinj : ∀ k, Function.Injective (c k))
    (hpair : ∀ k l t s t' s', k ≠ l → t ≠ s → c k t = c l t' → c k s = c l s' → False) :
    FreeFamily {x : 𝒱 → d → ℝ | ∀ v, x v ∈ Ω}
      {y : Fin m → H → OffDiag sees → ℝ | ∀ k, y k ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2}
      (fun lam x k i p => pairWeights sees (fun i t s => lam • Γ i t s) b
        (chi0 z (Matrix.of fun t => x (c k t))) i p.1.1 p.1.2) := by
  classical
  -- a weight lies in `[0, 1]`
  have hW1 : ∀ (Z : Matrix T T ℝ) t s, |attnWeights sees Z t s| ≤ 1 := by
    intro Z t s
    show |if sees t s then Real.exp (Z t s) / ∑ s', (if sees t s' then Real.exp (Z t s') else 0)
      else 0| ≤ 1
    have h0 : ∀ s' ∈ Finset.univ, 0 ≤ if sees t s' then Real.exp (Z t s') else 0 := fun s' _ => by
      split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    split_ifs with hs
    · have h1 := Finset.single_le_sum h0 (Finset.mem_univ s)
      rw [ite_eq_left hs] at h1
      have h2 : 0 < ∑ s', (if sees t s' then Real.exp (Z t s') else 0) :=
        (Real.exp_pos _).trans_le h1
      rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le h2.le), div_le_one h2]
      exact h1
    · rw [abs_zero]; exact zero_le_one
  -- the domain of the words and that of the weights
  have hBo : IsOpen {x : 𝒱 → d → ℝ | ∀ v, x v ∈ Ω} := by
    have h1 : {x : 𝒱 → d → ℝ | ∀ v, x v ∈ Ω} = ⋂ v, (fun x : 𝒱 → d → ℝ => x v) ⁻¹' Ω := by
      ext x; simp
    rw [h1]
    exact isOpen_iInter_of_finite fun v => hΩ.preimage (continuous_apply v)
  have hWc : IsPreconnected
      {y : Fin m → H → OffDiag sees → ℝ | ∀ k, y k ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2} := by
    have h1 := isPreconnected_univ_pi fun _ : Fin m =>
      (convex_ball (0 : H → OffDiag sees → ℝ) 2).isPreconnected
    have h2 : {y : Fin m → H → OffDiag sees → ℝ |
        ∀ k, y k ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2}
        = Set.pi Set.univ fun _ : Fin m => Metric.ball (0 : H → OffDiag sees → ℝ) 2 :=
      Set.ext fun y => ⟨fun h k _ => h k, fun h k => h k (Set.mem_univ k)⟩
    rw [h2]
    exact h1
  -- the token `((l, k), t)` has the word `(l, c k t)`; its row is `n ξ ((l, k), t)`
  let word : ∀ m' : ℕ, (Fin m' × Fin m) × T → Fin m' × 𝒱 := fun m' a => (a.1.1, c a.1.2 a.2)
  let n : ∀ m' : ℕ, Matrix (Fin m' × 𝒱) d ℝ → Matrix ((Fin m' × Fin m) × T) d ℝ :=
    fun m' ξ => Matrix.of fun a => chi0 z ξ (word m' a)
  refine freeFamily_of_generic_wwt hBo (fun x hx v => hΩ0 _ (hx v)) hWc _
    (Eventually.of_forall fun lam x _ k => ?_)
    (fun m' => {ξ | ∀ κ : H → (Fin m' × Fin m) × T → (Fin m' × Fin m) × T → ℚ, κ ≠ 0 →
      (∀ i t, ∑ s, κ i t s = 0) →
      (∀ i t s, ¬ stackSees_wwt (Fin m' × Fin m) sees t s → κ i t s = 0) →
      ∑ i, ∑ t, ∑ s, (κ i t s : ℝ) * scoreQ_wwt (fun i a c => Γ i a.2 c.2) (n m' ξ) i t s ≠ 0})
    (fun m' => subset_closure_scores_wwt z hd (stackSees_wwt (Fin m' × Fin m) sees) Prod.fst
      (word m') (fun a b hs => hs.1) (fun a b h1 h2 => ?_) (fun a b a' b' h1 h2 hab ha hb => ?_)
      (fun i a c => Γ i a.2 c.2) fun a c hac hs => hΓ a.2 c.2 fun e => hac (Prod.ext hs.1 e))
    fun m' ξ _ hξ => ?_
  · rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => ?_) one_lt_two
    exact hW1 _ _ _
  · -- the words of a context are different
    have h3 : c a.1.2 a.2 = c b.1.2 b.2 := congrArg Prod.snd h2
    rw [← h1] at h3
    exact Prod.ext h1 (hinj _ h3)
  · -- two words occur together in one context only
    have e1 : a'.1.1 = a.1.1 := congrArg (fun q : Fin m' × 𝒱 => q.1) ha
    have e2 : c a'.1.2 a'.2 = c a.1.2 a.2 := congrArg Prod.snd ha
    have e3 : c b'.1.2 b'.2 = c b.1.2 b.2 := congrArg Prod.snd hb
    rw [← h1, ← h2] at e3
    refine Prod.ext e1 ?_
    by_contra hk
    exact hpair a.1.2 a'.1.2 a.2 b.2 a'.2 b'.2 (fun e => hk e.symm)
      (fun e => hab (Prod.ext h1 e)) e2.symm e3.symm
  -- the winners, and the rates
  have hrefl' : ∀ a, stackSees_wwt (Fin m' × Fin m) sees a a := fun a => ⟨rfl, hrefl _⟩
  obtain ⟨w, hw, hlt, hli⟩ := exists_winner_wwt (stackSees_wwt (Fin m' × Fin m) sees)
    (fun a => ⟨a, hrefl' a⟩) (scoreQ_wwt (fun i a c => Γ i a.2 c.2) (n m' ξ)) hξ
  -- the constants from the bias
  let e : SmallIdx_wwt (stackSees_wwt (Fin m' × Fin m) sees) w → ℝ := fun p =>
    Real.exp (b p.1.1 p.1.2.1.2 p.1.2.2.2 - b p.1.1 p.1.2.1.2 (w p.1.1 p.1.2.1).2)
  have hc : ∀ p, e p ≠ 0 := fun p => (Real.exp_pos _).ne'
  -- the weights as analytic functions of the small terms
  let P : (SmallIdx_wwt (stackSees_wwt (Fin m' × Fin m) sees) w → ℝ) →
      Fin m' → Fin m → H → OffDiag sees → ℝ := fun ζ =>
    restr_wwt sees (ofSmall_wwt w fun p => e p * ζ p)
  have hcζ : AnalyticAt ℝ (fun ζ : SmallIdx_wwt (stackSees_wwt (Fin m' × Fin m) sees) w → ℝ =>
      fun p => e p * ζ p) 0 := analyticAt_pi_iff.2 fun p => analyticAt_const.fun_mul
    ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : SmallIdx_wwt (stackSees_wwt (Fin m' × Fin m) sees) w => ℝ) p).analyticAt 0)
  have hc0 : (fun p => e p * (0 : SmallIdx_wwt (stackSees_wwt (Fin m' × Fin m) sees) w → ℝ) p)
      = 0 := funext fun p => mul_zero _
  have hP : AnalyticAt ℝ P 0 := analyticAt_pi_iff.2 fun l => analyticAt_pi_iff.2 fun k =>
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun p => by
      have h1 := AnalyticAt.comp_of_eq (analyticAt_ofSmall_wwt (w := w) i) hcζ hc0
      exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h1 ((l, k), p.1.1)) ((l, k), p.1.2)
  have hP0 : P 0 = restr_wwt sees
      (ofSmall_wwt w (0 : SmallIdx_wwt (stackSees_wwt (Fin m' × Fin m) sees) w → ℝ)) := by
    show restr_wwt sees (ofSmall_wwt w fun p => e p * 0) = _
    simp only [mul_zero]
    rfl
  refine ⟨P 0, fun l k => ?_, fun S g hg hzero => ?_⟩
  · rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => ?_) one_lt_two
    rw [hP0]
    show ‖ofSmall_wwt w 0 i ((l, k), p.1.1) ((l, k), p.1.2)‖ ≤ 1
    rw [ofSmall_zero_wwt]
    split_ifs <;> simp
  have key := eventually_eq_zero_of_sum_zpow_mul_exp
    (fun p : SmallIdx_wwt (stackSees_wwt (Fin m' × Fin m) sees) w =>
      scoreQ_wwt (fun i a c => Γ i a.2 c.2) (n m' ξ) p.1.1 p.1.2.1 (w p.1.1 p.1.2.1)
        - scoreQ_wwt (fun i a c => Γ i a.2 c.2) (n m' ξ) p.1.1 p.1.2.1 p.1.2.2)
    (fun p => sub_pos.2 (hlt _ _ _ p.2.1 p.2.2)) hli S (fun a ζ => g a (P ζ))
    (fun a ha => AnalyticAt.comp_of_eq (hg a ha) hP rfl) (by
      filter_upwards [hzero] with lam hlam
      rw [← hlam]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 2
      funext l k i p
      -- the rows that context `k` of the word tuple `l` reads
      have h1 : chi0 z (Matrix.of fun t => ξ (l, c k t))
          = Matrix.of fun t => n m' ξ ((l, k), t) := by
        funext t
        show chi0 z (Matrix.of fun t => ξ (l, c k t)) t = chi0 z ξ (l, c k t)
        rw [chi0_row_wwt, chi0_row_wwt]
        rfl
      show ofSmall_wwt w _ i ((l, k), p.1.1) ((l, k), p.1.2)
        = pairWeights sees _ b (chi0 z (Matrix.of fun t => ξ (l, c k t))) i p.1.1 p.1.2
      rw [h1, pairWeights_stack_wwt]
      exact (congrFun (congrFun (weights_eq_ofSmall_wwt hw (fun i a c => Γ i a.2 c.2)
        (fun i a c => b i a.2 c.2) (n m' ξ) lam i) _) _).symm)
  -- the small terms as functions of the weights: `π_{ab} / π_{a w}`, up to the constants
  intro a ha
  let R : (Fin m' → Fin m → H → OffDiag sees → ℝ) →
      SmallIdx_wwt (stackSees_wwt (Fin m' × Fin m) sees) w → ℝ := fun y p =>
    full_wwt y p.1.1 p.1.2.1 p.1.2.2 / full_wwt y p.1.1 p.1.2.1 (w p.1.1 p.1.2.1) / e p
  have hfull0 : full_wwt (P 0)
      = ofSmall_wwt w (0 : SmallIdx_wwt (stackSees_wwt (Fin m' × Fin m) sees) w → ℝ) := by
    rw [hP0]
    refine full_restr_wwt _ sum_ofSmall_zero_wwt fun i a b hab => ?_
    rw [ofSmall_zero_wwt]
    exact ite_eq_right fun h => hab (by rw [h]; exact hw i a)
  have hw1 : ∀ i a, full_wwt (P 0) i a (w i a) = 1 := fun i a => by
    rw [hfull0, ofSmall_zero_wwt, ite_eq_left rfl]
  have hR : Tendsto R (𝓝 (P 0)) (𝓝 0) := by
    have h1 : ContinuousAt R (P 0) := continuousAt_pi.2 fun p =>
      ((continuous_full_wwt _ _ _).continuousAt.div (continuous_full_wwt _ _ _).continuousAt
        (by rw [hw1]; exact one_ne_zero)).div_const _
    have h2 : R (P 0) = 0 := by
      funext p
      show full_wwt (P 0) _ _ _ / _ / _ = 0
      rw [hfull0, ofSmall_zero_wwt, ite_eq_right p.2.2, zero_div, zero_div]
    rw [ContinuousAt, h2] at h1
    exact h1
  have hne : ∀ᶠ y in 𝓝 (P 0), ∀ i a, full_wwt y i a (w i a) ≠ 0 :=
    eventually_all.2 fun i => eventually_all.2 fun a =>
      (continuous_full_wwt i a (w i a)).continuousAt.eventually_ne (by
        rw [hw1]; exact one_ne_zero)
  filter_upwards [hR.eventually (key a ha), hne] with y h1 h2
  have h3 : P (R y) = y := by
    have h4 : (fun p => e p * R y p)
        = fun p : SmallIdx_wwt (stackSees_wwt (Fin m' × Fin m) sees) w =>
          full_wwt y p.1.1 p.1.2.1 p.1.2.2 / full_wwt y p.1.1 p.1.2.1 (w p.1.1 p.1.2.1) :=
      funext fun p => mul_div_cancel₀ _ (hc p)
    show restr_wwt sees (ofSmall_wwt w fun p => e p * R y p) = y
    rw [h4, ofSmall_quot_wwt (full_wwt y) (sum_full_wwt y) (full_unseen_wwt hrefl y) h2,
      restr_full_wwt]
  rw [h3] at h1
  exact h1

end Skips
