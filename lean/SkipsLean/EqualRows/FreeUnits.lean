import SkipsLean.EqualRows.FreeFamily
import SkipsLean.EqualRows.Good
import SkipsLean.EqualRows.Separation

/-!
# The hidden units of an MLP block give free families

Paper (dimension paper), Lemma D.4 (i) for MLP blocks, without normalization and for `ε = 0`: when
the read of an MLP block grows with `λ`, the outputs of `tanh`, the sigmoids, and the pairs of
values of `Φ` and `φ` at what the hidden units read are free families, near hidden states at which
all hidden units read positive numbers.
-/

namespace Skips

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

/-! ### Hidden states without zero rows, and generic ones among them -/

section Generic

variable {ρ d : Type*} [Fintype d]

/-- `chi0 z` on one row. -/
private noncomputable def rowChi_fu (z : Bool) (v : d → ℝ) : d → ℝ :=
  if z then rmsRow 0 v else v

private lemma chi0_row_fu (z : Bool) (ξ : Matrix ρ d ℝ) (t : ρ) :
    chi0 z ξ t = rowChi_fu z (ξ t) := by
  cases z <;> rfl

private lemma rowChi_neg_fu (z : Bool) (v : d → ℝ) : rowChi_fu z (-v) = -rowChi_fu z v := by
  cases z
  · rfl
  · show rmsRow 0 (-v) = -rmsRow 0 v
    simp only [rmsRow, neg_dotProduct_neg, smul_neg]

/-- `chi0 z` multiplies a row that is not zero by a positive number. -/
private lemma rowChi_pos_fu (z : Bool) {v : d → ℝ} (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ rowChi_fu z v = r • v := by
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

/-- In the case (0) the rows of `chi0 z ξ` have the squared norm `d`. -/
private lemma rowChi_sq_fu {v : d → ℝ} (hv : v ≠ 0) :
    rowChi_fu true v ⬝ᵥ rowChi_fu true v = Fintype.card d := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have : Nonempty d := ⟨j⟩
  have h1 : 0 < v ⬝ᵥ v := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h => ?_
    exact hv (dotProduct_self_eq_zero.1 h.symm)
  have h2 : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
  show rmsRow 0 v ⬝ᵥ rmsRow 0 v = _
  rw [rmsRow, smul_dotProduct, dotProduct_smul, add_zero, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt (by positivity)]
  field_simp

variable [Fintype ρ]

/-- The entries of `chi0 z` are analytic where no row vanishes. -/
private lemma analyticAt_chi0_fu (z : Bool) {ξ : Matrix ρ d ℝ} (hξ : ∀ t, ξ t ≠ 0) (t : ρ)
    (j : d) : AnalyticAt ℝ (fun ξ : Matrix ρ d ℝ => chi0 z ξ t j) ξ := by
  have h1 : AnalyticAt ℝ (chi0 z : Matrix ρ d ℝ → Matrix ρ d ℝ) ξ := by
    cases z
    · exact analyticAt_id
    · exact analyticAt_rmsNorm_zero ξ hξ
  exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h1 t) j

omit [Fintype ρ] [Fintype d] in
private lemma isOpen_rows_fu [Finite ρ] : IsOpen {ξ : Matrix ρ d ℝ | ∀ t, ξ t ≠ 0} := by
  have h : {ξ : Matrix ρ d ℝ | ∀ t, ξ t ≠ 0} = ⋂ t, {ξ : Matrix ρ d ℝ | ξ t ≠ 0} := by
    ext ξ; simp
  rw [h]
  exact isOpen_iInter_of_finite fun t =>
    isOpen_ne_fun (continuous_apply (A := fun _ : ρ => d → ℝ) t) continuous_const

omit [Fintype ρ] in
/-- For `d ≥ 2` the hidden states without zero rows are a connected set. -/
private lemma isPreconnected_rows_fu (hd : 2 ≤ Fintype.card d) :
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
private lemma subset_closure_generic_fu (hd : 2 ≤ Fintype.card d) {I : Type*} [Countable I]
    (F : I → Matrix ρ d ℝ → ℝ)
    (hF : ∀ i, ∀ ξ : Matrix ρ d ℝ, (∀ t, ξ t ≠ 0) → AnalyticAt ℝ (F i) ξ)
    (hne : ∀ i, ∃ ξ : Matrix ρ d ℝ, (∀ t, ξ t ≠ 0) ∧ F i ξ ≠ 0) (U : Set (Matrix ρ d ℝ))
    (hU : IsOpen U) (hU0 : ∀ ξ ∈ U, ∀ t, ξ t ≠ 0) :
    U ⊆ closure (U ∩ {ξ | ∀ i, F i ξ ≠ 0}) := by
  have : BaireSpace (Matrix ρ d ℝ) := inferInstanceAs (BaireSpace (ρ → d → ℝ))
  let Ω : Set (Matrix ρ d ℝ) := {ξ | ∀ t, ξ t ≠ 0}
  have hΩ : IsOpen Ω := isOpen_rows_fu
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
      exact h2 (h3.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_rows_fu hd)
        hyΩ h0 h1)
    · exact ⟨x, hx, Or.inr hxc⟩
  refine ((dense_iInter_of_isOpen hVo hVd).open_subset_closure_inter hU).trans
    (closure_mono fun ξ hξ => ⟨hξ.1, fun i => ?_⟩)
  rcases Set.mem_iInter.1 hξ.2 i with h | h
  · exact h.2
  · exact absurd (subset_closure (hU0 ξ hξ.1)) h

/-- **A family is free if it is free near one point `w₀`, at generic hidden states.** The `m` hidden
states of the definition are the rows of one hidden state with the tokens `Fin m × T`. -/
private lemma freeFamily_of_generic_fu {T Y : Type*} [Fintype T] [NormedAddCommGroup Y]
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
    have h1 := hfree S (fun b w => ψ b (c w)) (fun b hb => han b hb w₀ hw₀) (hzero (row ξ) hξU) a ha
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

/-! ### What the hidden units read, at generic hidden states -/

section Reads

variable {ρ d hid : Type*} [Fintype ρ] [Fintype d] [Fintype hid]

omit [Fintype ρ] [Fintype hid] in
/-- What hidden unit `j` reads at token `t`. -/
private lemma read_apply_fu (z : Bool) (ξ : Matrix ρ d ℝ) (c : Matrix d hid ℝ) (t : ρ) (j : hid) :
    (chi0 z ξ * c) t j = rowChi_fu z (ξ t) ⬝ᵥ fun i => c i j := by
  rw [Matrix.mul_apply', chi0_row_fu]

omit [Fintype ρ] [Fintype hid] in
/-- What the hidden units read at one of `m` hidden states that are stacked. -/
private lemma read_stack_fu {T : Type*} {m : ℕ} (z : Bool) (ξ : Matrix (Fin m × T) d ℝ)
    (c : Matrix d hid ℝ) (i : Fin m) (t : T) (j : hid) :
    (chi0 z (Matrix.of fun t => ξ (i, t)) * c) t j = (chi0 z ξ * c) (i, t) j := by
  rw [read_apply_fu, read_apply_fu]
  rfl

omit [Fintype hid] in
private lemma analyticAt_read_fu (z : Bool) (c : Matrix d hid ℝ) {ξ : Matrix ρ d ℝ}
    (hξ : ∀ t, ξ t ≠ 0) (t : ρ) (j : hid) :
    AnalyticAt ℝ (fun ξ : Matrix ρ d ℝ => (chi0 z ξ * c) t j) ξ := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticAt_chi0_fu z hξ t i).fun_mul analyticAt_const

omit [Fintype d] in
/-- A sum over the tokens that is `0` at all hidden states without zero rows: its part at one token
takes the same value at all rows that are not zero. -/
private lemma row_eq_of_sum_eq_zero_fu [Nonempty d] (f : ρ → (d → ℝ) → ℝ)
    (h : ∀ ξ : Matrix ρ d ℝ, (∀ t, ξ t ≠ 0) → ∑ t, f t (ξ t) = 0) (t₀ : ρ) {u u' : d → ℝ}
    (hu : u ≠ 0) (hu' : u' ≠ 0) : f t₀ u = f t₀ u' := by
  classical
  have he : (fun _ : d => (1 : ℝ)) ≠ 0 := fun h0 => by
    obtain ⟨i⟩ := ‹Nonempty d›
    exact one_ne_zero (congrFun h0 i)
  -- all other rows are `(1, …, 1)`
  have h1 : ∀ v : d → ℝ, v ≠ 0 →
      f t₀ v + ∑ t ∈ Finset.univ.erase t₀, f t (fun _ => 1) = 0 := by
    intro v hv
    have h2 := h (Matrix.of fun t => if t = t₀ then v else fun _ => 1) (fun t => by
      show (if t = t₀ then v else fun _ => 1) ≠ 0
      split_ifs
      · exact hv
      · exact he)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)] at h2
    refine Eq.trans (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun t ht => ?_)) h2
    · show _ = f t₀ (if t₀ = t₀ then v else fun _ => 1)
      rw [ite_eq_left rfl]
    · show _ = f t (if t = t₀ then v else fun _ => 1)
      rw [ite_eq_right (Finset.ne_of_mem_erase ht)]
  linarith [h1 u hu, h1 u' hu']

/-- For a dense set of hidden states the numbers that the hidden units read are linearly
independent over `ℚ`. -/
private lemma subset_closure_linear_fu (z : Bool) (hd : 2 ≤ Fintype.card d) (c : Matrix d hid ℝ)
    (hc : LinearIndependent ℚ fun j : hid => fun i : d => c i j) (U : Set (Matrix ρ d ℝ))
    (hU : IsOpen U) (hU0 : ∀ ξ ∈ U, ∀ t, ξ t ≠ 0) :
    U ⊆ closure (U ∩ {ξ | LinearIndependent ℚ
      fun p : ρ × hid => (chi0 z ξ * c) p.1 p.2}) := by
  classical
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  refine (subset_closure_generic_fu hd (I := {κ : ρ × hid → ℚ // κ ≠ 0})
    (fun κ ξ => ∑ p, (κ.1 p : ℝ) * (chi0 z ξ * c) p.1 p.2) (fun κ ξ hξ => ?_) (fun κ => ?_)
    U hU hU0).trans (closure_mono fun ξ hξ => ⟨hξ.1, ?_⟩)
  · exact Finset.analyticAt_fun_sum _ fun p _ =>
      analyticAt_const.fun_mul (analyticAt_read_fu z c hξ p.1 p.2)
  · obtain ⟨κ, hκ⟩ := κ
    by_contra! h
    refine hκ (funext fun ⟨t₀, j₀⟩ => ?_)
    -- the part at the token `t₀` is odd and constant
    have h1 := fun u u' : d → ℝ => row_eq_of_sum_eq_zero_fu (u := u) (u' := u')
      (fun t v => ∑ j, (κ (t, j) : ℝ) * (rowChi_fu z v ⬝ᵥ fun i => c i j)) (fun ξ hξ => by
        have h2 := h ξ hξ
        rw [Fintype.sum_prod_type] at h2
        simpa only [read_apply_fu] using h2) t₀
    refine Fintype.linearIndependent_iff.1 hc (fun j => κ (t₀, j)) ?_ j₀
    funext i
    have hu : (Pi.single i (1 : ℝ) : d → ℝ) ≠ 0 := by simp
    have h2 := h1 _ _ hu (neg_ne_zero.2 hu)
    obtain ⟨r, hr, h3⟩ := rowChi_pos_fu z hu
    simp only [rowChi_neg_fu, h3, neg_dotProduct, smul_dotProduct, single_dotProduct, one_mul,
      smul_eq_mul, mul_neg, Finset.sum_neg_distrib] at h2
    have h4 : r * ∑ j, (κ (t₀, j) : ℝ) * c i j = 0 := by
      rw [Finset.mul_sum]
      have h5 : ∑ j, r * ((κ (t₀, j) : ℝ) * c i j) = ∑ j, (κ (t₀, j) : ℝ) * (r * c i j) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [h5]; linarith
    simp only [Finset.sum_apply, Pi.smul_apply, Rat.smul_def, Pi.zero_apply]
    exact (mul_eq_zero.1 h4).resolve_left hr.ne'
  · refine Fintype.linearIndependent_iff.2 fun κ h0 p => ?_
    by_contra hne
    refine hξ.2 ⟨κ, fun h1 => hne (by rw [h1]; rfl)⟩ ?_
    simpa only [Rat.smul_def] using h0

/-- For a dense set of hidden states the squares of the numbers that the hidden units read are
linearly independent over `ℚ`. -/
private lemma subset_closure_sq_fu [DecidableEq d] (z : Bool) (hd : 2 ≤ Fintype.card d)
    (c : Matrix d hid ℝ) (hc : ∀ κ : hid → ℚ,
      (∃ x : ℝ, ∑ j, (κ j : ℝ) • Matrix.vecMulVec (fun i => c i j) (fun i => c i j)
        = x • (1 : Matrix d d ℝ)) → κ = 0) (U : Set (Matrix ρ d ℝ))
    (hU : IsOpen U) (hU0 : ∀ ξ ∈ U, ∀ t, ξ t ≠ 0) :
    U ⊆ closure (U ∩ {ξ | LinearIndependent ℚ
      fun p : ρ × hid => (chi0 z ξ * c) p.1 p.2 ^ 2}) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  refine (subset_closure_generic_fu hd (I := {κ : ρ × hid → ℚ // κ ≠ 0})
    (fun κ ξ => ∑ p, (κ.1 p : ℝ) * (chi0 z ξ * c) p.1 p.2 ^ 2) (fun κ ξ hξ => ?_) (fun κ => ?_)
    U hU hU0).trans (closure_mono fun ξ hξ => ⟨hξ.1, ?_⟩)
  · exact Finset.analyticAt_fun_sum _ fun p _ =>
      analyticAt_const.fun_mul ((analyticAt_read_fu z c hξ p.1 p.2).fun_pow 2)
  · obtain ⟨κ, hκ⟩ := κ
    by_contra! h
    refine hκ (funext fun ⟨t₀, j₀⟩ => ?_)
    -- the part at the token `t₀` is constant
    have h1 := fun u u' : d → ℝ => row_eq_of_sum_eq_zero_fu (u := u) (u' := u')
      (fun t v => ∑ j, (κ (t, j) : ℝ) * (rowChi_fu z v ⬝ᵥ fun i => c i j) ^ 2) (fun ξ hξ => by
        have h2 := h ξ hξ
        rw [Fintype.sum_prod_type] at h2
        simpa only [read_apply_fu] using h2) t₀
    -- the quadratic form is a multiple of the squared norm
    let Q : (d → ℝ) → ℝ := fun u => ∑ j, (κ (t₀, j) : ℝ) * (u ⬝ᵥ fun i => c i j) ^ 2
    have hQsmul : ∀ (r : ℝ) u, Q (r • u) = r ^ 2 * Q u := fun r u => by
      simp only [Q, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h1' : ∀ u u' : d → ℝ, u ≠ 0 → u' ≠ 0 → Q (rowChi_fu z u) = Q (rowChi_fu z u') := h1
    have he : (fun _ : d => (1 : ℝ)) ≠ 0 := fun h0 => by
      obtain ⟨i⟩ := ‹Nonempty d›
      exact one_ne_zero (congrFun h0 i)
    obtain ⟨x, hx⟩ : ∃ x : ℝ, ∀ u, Q u = x * (u ⬝ᵥ u) := by
      have hQ0 : Q 0 = 0 := by simp [Q]
      cases z
      · -- `Q` is constant and homogeneous
        refine ⟨0, fun u => ?_⟩
        rw [zero_mul]
        by_cases hu : u = 0
        · rw [hu, hQ0]
        · have h2 : Q u = Q ((2 : ℝ) • u) := h1' u _ hu (smul_ne_zero two_ne_zero hu)
          rw [hQsmul] at h2
          linarith
      · have hd0 : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
        refine ⟨Q (rowChi_fu true fun _ => 1) / Fintype.card d, fun u => ?_⟩
        by_cases hu : u = 0
        · rw [hu, hQ0, zero_dotProduct, mul_zero]
        · obtain ⟨r, hr, h3⟩ := rowChi_pos_fu true hu
          have h4 := rowChi_sq_fu hu
          have h5 := h1' u _ hu he
          rw [h3, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h4
          rw [h3, hQsmul] at h5
          rw [← h5, ← h4]
          have h6 : u ⬝ᵥ u ≠ 0 := fun h0 => by
            rw [h0, mul_zero, mul_zero] at h4; exact hd0.ne h4
          field_simp
    -- so the matrix of the form is a multiple of `1`
    refine congrFun (hc (fun j => κ (t₀, j)) ⟨x, ?_⟩) j₀
    ext a b
    have hab := hx (Pi.single a 1 + Pi.single b 1)
    have ha := hx (Pi.single a 1)
    have hb := hx (Pi.single b 1)
    simp only [Q, add_dotProduct, dotProduct_add, single_dotProduct, one_mul,
      Pi.single_apply] at ha hb hab
    have h7 : ∑ j, (κ (t₀, j) : ℝ) * (c a j + c b j) ^ 2
        = ∑ j, (κ (t₀, j) : ℝ) * c a j ^ 2 + ∑ j, (κ (t₀, j) : ℝ) * c b j ^ 2
          + 2 * ∑ j, (κ (t₀, j) : ℝ) * (c a j * c b j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h7, ha, hb] at hab
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Matrix.one_apply]
    by_cases hne : a = b
    · subst hne
      simp only [ite_true] at hab ⊢
      linarith
    · have hne' : b ≠ a := fun h => hne h.symm
      simp only [hne, hne', ite_true, ite_false] at hab ⊢
      linarith
  · refine Fintype.linearIndependent_iff.2 fun κ h0 p => ?_
    by_contra hne
    refine hξ.2 ⟨κ, fun h1 => hne (by rw [h1]; rfl)⟩ ?_
    simpa only [Rat.smul_def] using h0

end Reads

/-- **One activation:** let `act u = p (exp(-k u))` with `p` analytic at `0`, `p 0 = 1`, and `q` a
continuous local inverse of `p`. Then the numbers `act(λ n c)` are a free family. -/
private lemma freeFamily_chart_fu {T d : Type*} [Fintype T] [Fintype d] {hid : Type} [Fintype hid]
    (act p q : ℝ → ℝ) (k : ℚ) (hk : 0 < k)
    (hact : ∀ u, act u = p (Real.exp (-(k * u)))) (hp : AnalyticAt ℝ p 0) (hp0 : p 0 = 1)
    (hq : ContinuousAt q 1) (hq1 : q 1 = 0) (hpq : ∀ᶠ y in 𝓝 (1 : ℝ), p (q y) = y)
    (z : Bool) (hd : 2 ≤ Fintype.card d) (c : Matrix d hid ℝ)
    (hc : LinearIndependent ℚ fun j : hid => fun i : d => c i j) (B : Set (Matrix T d ℝ))
    (hB : IsOpen B) (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) (δ : ℝ) (hδ : 0 < δ)
    (hBδ : ∀ h ∈ B, ∀ t j, δ ≤ (chi0 z h * c) t j) (W : Set (Matrix T hid ℝ)) (hW : IsOpen W)
    (hWc : IsPreconnected W) (hW1 : (Matrix.of fun _ _ => 1) ∈ W) :
    FreeFamily B W (fun lam h => Matrix.of fun t j => act (lam * (chi0 z h * c) t j)) := by
  classical
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine freeFamily_of_generic_fu hB hB0 hWc _ ?_
    (fun m => {ξ | LinearIndependent ℚ fun p : (Fin m × T) × hid => (chi0 z ξ * c) p.1 p.2})
    (fun m => subset_closure_linear_fu z hd c hc) fun m ξ hξB hξ => ?_
  · -- for large `λ` the family lies in `W`
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW _ hW1
    have hlim : Tendsto act atTop (𝓝 1) := by
      have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk')
      have h2 := hp.continuousAt.tendsto.comp h1
      rw [hp0] at h2
      exact h2.congr fun u => (hact u).symm
    obtain ⟨u₀, hu₀⟩ := eventually_atTop.1 (hlim.eventually (Metric.ball_mem_nhds 1 hε))
    filter_upwards [eventually_ge_atTop (|u₀| / δ)] with lam hlam h hh
    refine hball ((dist_pi_lt_iff hε).2 fun t => (dist_pi_lt_iff hε).2 fun j => hu₀ _ ?_)
    have h1 : |u₀| ≤ lam * δ := (div_le_iff₀ hδ).1 hlam
    have h2 : 0 ≤ lam := le_trans (by positivity) hlam
    exact (le_abs_self u₀).trans (h1.trans (mul_le_mul_of_nonneg_left (hBδ h hh t j) h2))
  -- the limit is the matrix of ones
  refine ⟨fun _ => Matrix.of fun _ _ => 1, fun _ => hW1, fun S g hg hzero => ?_⟩
  -- the family as an analytic function of the small terms
  let P : ((Fin m × T) × hid → ℝ) → Fin m → Matrix T hid ℝ := fun ζ i =>
    Matrix.of fun t j => p (ζ ((i, t), j))
  have hP0 : P 0 = fun _ => Matrix.of fun _ _ => 1 := by
    funext i; ext t j; exact hp0
  have hP : AnalyticAt ℝ P 0 := analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun t =>
    analyticAt_pi_iff.2 fun j => AnalyticAt.comp_of_eq (g := p)
      (f := fun ζ : (Fin m × T) × hid → ℝ => ζ ((i, t), j)) hp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (Fin m × T) × hid => ℝ)
        ((i, t), j)).analyticAt 0) rfl
  have hξ' : LinearIndependent ℚ fun p : (Fin m × T) × hid => (k : ℝ) * (chi0 z ξ * c) p.1 p.2 := by
    have h1 := LinearIndependent.units_smul hξ (fun _ => Units.mk0 k hk.ne')
    convert h1 using 1
    funext p
    simp only [Pi.smul_apply', Units.smul_def, Units.val_mk0, Rat.smul_def]
  have hread : ∀ p : (Fin m × T) × hid, 0 < (chi0 z ξ * c) p.1 p.2 := fun p => by
    have h1 := hBδ _ (hξB p.1.1) p.1.2 p.2
    rw [read_stack_fu] at h1
    exact hδ.trans_le h1
  have key := eventually_eq_zero_of_sum_zpow_mul_exp
    (fun p : (Fin m × T) × hid => (k : ℝ) * (chi0 z ξ * c) p.1 p.2)
    (fun p => mul_pos hk' (hread p)) hξ' S (fun a ζ => g a (P ζ))
    (fun a ha => AnalyticAt.comp_of_eq (hg a ha) hP hP0) (by
      filter_upwards [hzero] with lam hlam
      rw [← hlam]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 2
      funext i
      ext t j
      show p (Real.exp (-((k : ℝ) * (chi0 z ξ * c) (i, t) j * lam)))
        = act (lam * (chi0 z (Matrix.of fun t => ξ (i, t)) * c) t j)
      rw [hact, read_stack_fu]
      congr 2
      ring)
  -- the small terms as functions of the free variables
  intro a ha
  let R : (Fin m → Matrix T hid ℝ) → (Fin m × T) × hid → ℝ := fun w p => q (w p.1.1 p.1.2 p.2)
  have hent : ∀ p : (Fin m × T) × hid,
      Continuous fun w : Fin m → Matrix T hid ℝ => w p.1.1 p.1.2 p.2 := fun p =>
    (continuous_apply p.2).comp ((continuous_apply (A := fun _ : T => hid → ℝ) p.1.2).comp
      (continuous_apply (A := fun _ : Fin m => T → hid → ℝ) p.1.1))
  have hR : Tendsto R (𝓝 fun _ => Matrix.of fun _ _ => 1) (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun p => ?_
    have h1 : Tendsto (fun w : Fin m → Matrix T hid ℝ => w p.1.1 p.1.2 p.2)
      (𝓝 fun _ => Matrix.of fun _ _ => 1) (𝓝 1) := (hent p).tendsto _
    have h2 := hq.tendsto.comp h1
    rw [hq1] at h2
    exact h2
  have hPR : ∀ᶠ w in 𝓝 (fun _ : Fin m => (Matrix.of fun _ _ => 1 : Matrix T hid ℝ)),
      P (R w) = w := by
    have h1 : ∀ᶠ w in 𝓝 (fun _ : Fin m => (Matrix.of fun _ _ => 1 : Matrix T hid ℝ)),
        ∀ p' : (Fin m × T) × hid, p (q (w p'.1.1 p'.1.2 p'.2)) = w p'.1.1 p'.1.2 p'.2 :=
      eventually_all.2 fun p' => by
        have h2 : Tendsto (fun w : Fin m → Matrix T hid ℝ => w p'.1.1 p'.1.2 p'.2)
          (𝓝 fun _ => Matrix.of fun _ _ => 1) (𝓝 1) := (hent p').tendsto _
        exact h2.eventually hpq
    filter_upwards [h1] with w hw
    funext i; ext t j
    exact hw ((i, t), j)
  filter_upwards [hR.eventually (key a ha), hPR] with w h1 h2
  rw [h2] at h1
  exact h1

variable {T d : Type*} [Fintype T] [Fintype d] [DecidableEq d] {hid : Type} [Fintype hid]

/-- **`tanh`:** let the columns of `c` be linearly independent over `ℚ`, `d ≥ 2`, and let the
entries of `n c`, `n = chi0 z h`, be at least `δ > 0` for `h` in the open set `B`. Then `tanh(λ n
c)` is a free family on `B` and every connected open set `W` that contains the matrix of ones. -/
theorem freeFamily_tanh (z : Bool) (hd : 2 ≤ Fintype.card d) (c : Matrix d hid ℝ)
    (hc : LinearIndependent ℚ fun j : hid => fun i : d => c i j) (B : Set (Matrix T d ℝ))
    (hB : IsOpen B) (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) (δ : ℝ) (hδ : 0 < δ)
    (hBδ : ∀ h ∈ B, ∀ t j, δ ≤ (chi0 z h * c) t j) (W : Set (Matrix T hid ℝ)) (hW : IsOpen W)
    (hWc : IsPreconnected W) (hW1 : (Matrix.of fun _ _ => 1) ∈ W) :
    FreeFamily B W (fun lam h => Matrix.of fun t j => Real.tanh (lam * (chi0 z h * c) t j)) := by
  -- `tanh u = (1 - ζ) / (1 + ζ)` with `ζ = exp(-2 u)`, and `ζ = (1 - y) / (1 + y)`
  refine freeFamily_chart_fu Real.tanh (fun ζ => (1 - ζ) / (1 + ζ)) (fun y => (1 - y) / (1 + y)) 2
    two_pos (fun u => ?_) ?_ (by norm_num) ?_ (by norm_num) ?_ z hd c hc B hB hB0 δ hδ hBδ W hW hWc
    hW1
  · have h1 : Real.exp (-(((2 : ℚ) : ℝ) * u)) = Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    have h2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    have hp1 : 0 < Real.exp u := Real.exp_pos u
    have hp2 : 0 < Real.exp (-u) := Real.exp_pos _
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h1,
      div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (Real.exp (-u)) * h2
  · exact (analyticAt_const.fun_sub analyticAt_id).fun_div (analyticAt_const.fun_add analyticAt_id)
      (by simp)
  · exact (continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id)
      (by show (1 : ℝ) + 1 ≠ 0; norm_num)
  · filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with y hy
    have : 1 + y ≠ 0 := by positivity
    field_simp
    ring

/-- **The sigmoid of SiLU:** the same for `1 / (1 + exp(-λ n c))`. -/
theorem freeFamily_sigmoid (z : Bool) (hd : 2 ≤ Fintype.card d) (c : Matrix d hid ℝ)
    (hc : LinearIndependent ℚ fun j : hid => fun i : d => c i j) (B : Set (Matrix T d ℝ))
    (hB : IsOpen B) (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) (δ : ℝ) (hδ : 0 < δ)
    (hBδ : ∀ h ∈ B, ∀ t j, δ ≤ (chi0 z h * c) t j) (W : Set (Matrix T hid ℝ)) (hW : IsOpen W)
    (hWc : IsPreconnected W) (hW1 : (Matrix.of fun _ _ => 1) ∈ W) :
    FreeFamily B W
      (fun lam h => Matrix.of fun t j => (1 + Real.exp (-(lam * (chi0 z h * c) t j)))⁻¹) := by
  -- `(1 + ζ)⁻¹` with `ζ = exp(-u)`, and `ζ = y⁻¹ - 1`
  refine freeFamily_chart_fu (fun u => (1 + Real.exp (-u))⁻¹) (fun ζ => (1 + ζ)⁻¹)
    (fun y => y⁻¹ - 1) 1 one_pos (fun u => ?_) ?_ (by norm_num) ?_ (by norm_num) ?_ z hd c hc B hB
    hB0 δ hδ hBδ W hW hWc hW1
  · simp
  · exact (analyticAt_const.fun_add analyticAt_id).fun_inv (by simp)
  · exact (continuousAt_id.inv₀ (by norm_num)).sub continuousAt_const
  · refine Eventually.of_forall fun y => ?_
    simp

/-- **`Φ` and `φ`:** the same for the pair `(Φ(λ n c), φ(λ n c))`, if no rational combination of the
matrices `c_j c_j^⊤` other than `0` is a multiple of the identity matrix. This is the condition of
the paper for `ε = 0`; without normalization the paper asks a little less, that no combination is
zero. -/
theorem freeFamily_gauss (z : Bool) (hd : 2 ≤ Fintype.card d) (c : Matrix d hid ℝ)
    (hc : ∀ κ : hid → ℚ, (∃ x : ℝ, ∑ j, (κ j : ℝ) • Matrix.vecMulVec (fun i => c i j)
      (fun i => c i j)
      = x • (1 : Matrix d d ℝ)) → κ = 0)
    (B : Set (Matrix T d ℝ)) (hB : IsOpen B) (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) (δ : ℝ) (hδ : 0 < δ)
    (hBδ : ∀ h ∈ B, ∀ t j, δ ≤ (chi0 z h * c) t j) (W : Set (Matrix T hid ℝ × Matrix T hid ℝ))
    (hW : IsOpen W) (hWc : IsPreconnected W) (hW1 : (Matrix.of fun _ _ => 1, 0) ∈ W) :
    FreeFamily B W (fun lam h => (Matrix.of fun t j => gaussCdf (lam * (chi0 z h * c) t j),
      Matrix.of fun t j => gaussPdf (lam * (chi0 z h * c) t j))) := by
  classical
  refine freeFamily_of_generic_fu hB hB0 hWc _ ?_
    (fun m => {ξ | LinearIndependent ℚ
      fun p : (Fin m × T) × hid => (chi0 z ξ * c) p.1 p.2 ^ 2})
    (fun m => subset_closure_sq_fu z hd c hc) fun m ξ hξB hξ => ?_
  · -- for large `λ` the family lies in `W`
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW _ hW1
    obtain ⟨u₀, hu₀⟩ := eventually_atTop.1
      ((tendsto_gaussCdf_atTop.eventually (Metric.ball_mem_nhds 1 hε)).and
        (tendsto_gaussPdf_atTop.eventually (Metric.ball_mem_nhds 0 hε)))
    filter_upwards [eventually_ge_atTop (|u₀| / δ)] with lam hlam h hh
    have h1 : |u₀| ≤ lam * δ := (div_le_iff₀ hδ).1 hlam
    have h2 : 0 ≤ lam := le_trans (by positivity) hlam
    have h3 : ∀ t j, u₀ ≤ lam * (chi0 z h * c) t j := fun t j =>
      (le_abs_self u₀).trans (h1.trans (mul_le_mul_of_nonneg_left (hBδ h hh t j) h2))
    refine hball (Metric.mem_ball.2 (lt_of_eq_of_lt Prod.dist_eq (max_lt ?_ ?_)))
    · exact (dist_pi_lt_iff hε).2 fun t => (dist_pi_lt_iff hε).2 fun j => (hu₀ _ (h3 t j)).1
    · exact (dist_pi_lt_iff hε).2 fun t => (dist_pi_lt_iff hε).2 fun j => (hu₀ _ (h3 t j)).2
  refine ⟨fun _ => (Matrix.of fun _ _ => 1, 0), fun _ => hW1, fun S g hg hzero => ?_⟩
  -- the family as an analytic function of `1 - Φ` and `φ`
  let P : ((Fin m × T) × hid → ℝ) × ((Fin m × T) × hid → ℝ) →
      Fin m → Matrix T hid ℝ × Matrix T hid ℝ := fun ζ i =>
    (Matrix.of fun t j => 1 - ζ.1 ((i, t), j), Matrix.of fun t j => ζ.2 ((i, t), j))
  have hP0 : P 0 = fun _ => (Matrix.of fun _ _ => 1, 0) := by
    funext i
    refine Prod.ext ?_ rfl
    ext t j
    exact sub_zero 1
  have hproj : ∀ (p : (Fin m × T) × hid) (v : (Fin m × T) × hid → ℝ),
      AnalyticAt ℝ (fun v : (Fin m × T) × hid → ℝ => v p) v := fun p v =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (Fin m × T) × hid => ℝ) p).analyticAt v
  have hP : AnalyticAt ℝ P 0 := by
    refine analyticAt_pi_iff.2 fun i => AnalyticAt.prod ?_ ?_
    · exact analyticAt_pi_iff.2 fun t => analyticAt_pi_iff.2 fun j =>
        analyticAt_const.fun_sub (AnalyticAt.comp_of_eq (hproj ((i, t), j) 0) analyticAt_fst rfl)
    · exact analyticAt_pi_iff.2 fun t => analyticAt_pi_iff.2 fun j =>
        AnalyticAt.comp_of_eq (hproj ((i, t), j) 0) analyticAt_snd rfl
  have hread : ∀ p : (Fin m × T) × hid, 0 < (chi0 z ξ * c) p.1 p.2 := fun p => by
    have h1 := hBδ _ (hξB p.1.1) p.1.2 p.2
    rw [read_stack_fu] at h1
    exact hδ.trans_le h1
  have key := eventually_eq_zero_of_sum_zpow_mul_gauss
    (fun p : (Fin m × T) × hid => (chi0 z ξ * c) p.1 p.2)
    hread hξ S (fun a ζ => g a (P ζ))
    (fun a ha => AnalyticAt.comp_of_eq (hg a ha) hP hP0) (by
      filter_upwards [hzero] with lam hlam
      rw [← hlam]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 2
      funext i
      refine Prod.ext ?_ ?_
      · ext t j
        show 1 - (1 - gaussCdf (lam * (chi0 z ξ * c) (i, t) j)) = _
        rw [sub_sub_cancel, ← read_stack_fu]; rfl
      · ext t j
        show gaussPdf (lam * (chi0 z ξ * c) (i, t) j) = _
        rw [← read_stack_fu]; rfl)
  -- `1 - Φ` and `φ` as functions of the free variables
  intro a ha
  let R : (Fin m → Matrix T hid ℝ × Matrix T hid ℝ) →
      ((Fin m × T) × hid → ℝ) × ((Fin m × T) × hid → ℝ) := fun w =>
    (fun p => 1 - (w p.1.1).1 p.1.2 p.2, fun p => (w p.1.1).2 p.1.2 p.2)
  have hent : ∀ (t : T) (j : hid), Continuous fun M : Matrix T hid ℝ => M t j := fun t j =>
    (continuous_apply j).comp (continuous_apply (A := fun _ : T => hid → ℝ) t)
  have hR : Continuous R := by
    refine Continuous.prodMk (continuous_pi fun p => ?_) (continuous_pi fun p => ?_)
    · exact continuous_const.sub ((hent _ _).comp (continuous_fst.comp (continuous_apply p.1.1)))
    · exact (hent _ _).comp (continuous_snd.comp (continuous_apply p.1.1))
  have hR0 : R (fun _ => (Matrix.of fun _ _ => 1, 0)) = 0 := by
    refine Prod.ext (funext fun p => sub_self 1) rfl
  have hR' : Tendsto R (𝓝 fun _ => (Matrix.of fun _ _ => 1, 0)) (𝓝 0) := by
    have h1 := hR.tendsto (fun _ => (Matrix.of fun _ _ => 1, 0))
    rw [hR0] at h1
    exact h1
  filter_upwards [hR'.eventually (key a ha)] with w h1
  have h2 : P (R w) = w := by
    funext i
    refine Prod.ext ?_ rfl
    ext t j
    exact sub_sub_cancel 1 _
  rw [h2] at h1
  exact h1

end Skips
