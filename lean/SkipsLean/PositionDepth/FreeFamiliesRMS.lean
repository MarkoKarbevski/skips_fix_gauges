import SkipsLean.PositionDepth.FreeWeights
import SkipsLean.EqualRows.FreeUnits

/-!
# The free families under pre-RMSNorm with `ε > 0`

Paper (extended abstract), Appendix C.3, the lemma "Free variables", for the three cases of the
normalization: "When the reads of a layer grow, its attention weights and the outputs of its hidden
units approach their limits at rates that tell them apart, so an identity that holds for all inputs
holds with independent variables in their place."

Part (i) of the lemma is the property `FreeFamily` (`EqualRows/FreeFamily.lean`), and part (ii)
follows from it for any family (`FreeFamily.exists_finrank_iInf_ker_le`). Without normalization and
for `ε = 0` part (i) is in `EqualRows/FreeWeights.lean`, `PositionDepth/FreeWeights.lean` (with one
matrix for every pair of tokens, as with rotary embeddings, and a bias) and
`EqualRows/FreeUnits.lean`. Here is the case `ε > 0`. The map `N_ε` is an analytic diffeomorphism
of the rows onto an open ball, so the families here are those without normalization at the hidden
states `N_ε(h)` (`FreeFamily.comp_of_leftInverse`).
-/

namespace Skips

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

/-- **A free family stays free after a change of the hidden states:** let `N` map the set `B` into
`B'`, let `M` map `B'` into `B` and be analytic there, with `N (M n) = n` on `B'`. If `w_λ` is free
on `B' × W`, then `w_λ ∘ N` is free on `B × W`, when `M (N h) = h` on `B`. -/
theorem FreeFamily.comp_of_leftInverse {X X' Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {B : Set X}
    {B' : Set X'} {W : Set Y} {wf : ℝ → X' → Y} (h : FreeFamily B' W wf) {N : X → X'} {M : X' → X}
    (hN : Set.MapsTo N B B') (hM : Set.MapsTo M B' B) (hMa : AnalyticOnNhd ℝ M B')
    (hNM : ∀ n ∈ B', N (M n) = n) (hMN : ∀ x ∈ B, M (N x) = x) :
    FreeFamily B W fun lam x => wf lam (N x) := by
  refine ⟨h.mem.mono fun lam hl x hx => hl _ (hN hx), fun m S ψ hψ hz a ha p hp => ?_⟩
  -- the coefficients at `(M n_i, w_i)` are analytic on `(B' × W)^m`
  have hg : AnalyticOnNhd ℝ (fun (q : Fin m → X' × Y) (i : Fin m) => (M (q i).1, (q i).2))
      {q | ∀ i, q i ∈ B' ×ˢ W} := by
    refine AnalyticOnNhd.pi fun i => ?_
    have h1 : AnalyticOnNhd ℝ (fun q : Fin m → X' × Y => (q i).1) {q | ∀ i, q i ∈ B' ×ˢ W} :=
      ((ContinuousLinearMap.fst ℝ X' Y).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => X' × Y) i)).analyticOnNhd _
    have h2 : AnalyticOnNhd ℝ (fun q : Fin m → X' × Y => (q i).2) {q | ∀ i, q i ∈ B' ×ˢ W} :=
      ((ContinuousLinearMap.snd ℝ X' Y).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => X' × Y) i)).analyticOnNhd _
    have h3 := hMa.comp h1 fun q hq => (hq i).1
    exact h3.prod h2
  have hψ' : ∀ a ∈ S, AnalyticOnNhd ℝ
      (fun q : Fin m → X' × Y => ψ a fun i => (M (q i).1, (q i).2)) {q | ∀ i, q i ∈ B' ×ˢ W} := by
    intro a ha
    have h4 := (hψ a ha).comp hg fun q hq i => ⟨hM (hq i).1, (hq i).2⟩
    exact h4
  -- the relation for all `h_i ∈ B`, at `h_i = M n_i`, where `N (M n_i) = n_i`
  have hz' : ∀ᶠ lam : ℝ in atTop, ∀ n : Fin m → X', (∀ i, n i ∈ B') →
      ∑ a ∈ S, lam ^ a * ψ a (fun i => (M (n i), wf lam (n i))) = 0 := by
    filter_upwards [hz] with lam hl n hn
    have h5 := hl (fun i => M (n i)) fun i => hM (hn i)
    simp only [hNM _ (hn _)] at h5
    exact h5
  -- the conclusion at `n_i = N h_i`, where `M (N h_i) = h_i`
  have h6 := h.free m S (fun a q => ψ a fun i => (M (q i).1, (q i).2)) hψ' hz' a ha
    (fun i => (N (p i).1, (p i).2)) fun i => ⟨hN (hp i).1, (hp i).2⟩
  simp only [hMN _ (hp _).1] at h6
  exact h6

section Chart

variable {T d : Type*} [Fintype d]

/-- Helper: the inverse of `N_ε`: the row `n_t` goes to `√(ε / (1 - ‖n_t‖² / d)) n_t`. -/
private noncomputable def invRMS_frm (ε : ℝ) (n : Matrix T d ℝ) : Matrix T d ℝ :=
  Matrix.of fun t => Real.sqrt (ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) • n t

/-- Helper: `‖c v‖² / d = c² ‖v‖² / d`. -/
private theorem dot_smul_div_frm (c : ℝ) (v : d → ℝ) :
    (c • v) ⬝ᵥ (c • v) / (Fintype.card d : ℝ) = c ^ 2 * (v ⬝ᵥ v / (Fintype.card d : ℝ)) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Helper: `‖v‖² / d ≥ 0`. -/
private theorem dot_div_nonneg_frm (v : d → ℝ) : 0 ≤ v ⬝ᵥ v / (Fintype.card d : ℝ) :=
  div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) (Nat.cast_nonneg _)

/-- Helper: every row of `N_ε(h)` has `‖n_t‖² / d < 1`, and `1 - ‖n_t‖² / d = ε / (‖h_t‖² / d + ε)`.
-/
private theorem one_sub_rmsNorm_frm {ε : ℝ} (hε : 0 < ε) (h : Matrix T d ℝ) (t : T) :
    1 - rmsNorm ε h t ⬝ᵥ rmsNorm ε h t / (Fintype.card d : ℝ)
      = ε / (h t ⬝ᵥ h t / (Fintype.card d : ℝ) + ε) := by
  have h0 := dot_div_nonneg_frm (h t)
  have h1 : 0 < h t ⬝ᵥ h t / (Fintype.card d : ℝ) + ε := by linarith
  show 1 - rmsRow ε (h t) ⬝ᵥ rmsRow ε (h t) / (Fintype.card d : ℝ) = _
  unfold rmsRow
  rw [dot_smul_div_frm, inv_pow, Real.sq_sqrt h1.le, eq_div_iff h1.ne', sub_mul, mul_right_comm,
    inv_mul_cancel₀ h1.ne']
  ring

/-- Helper: `M (N_ε(h)) = h`. -/
private theorem invRMS_rmsNorm_frm {ε : ℝ} (hε : 0 < ε) (h : Matrix T d ℝ) :
    invRMS_frm ε (rmsNorm ε h) = h := by
  funext t
  have h1 : 0 < h t ⬝ᵥ h t / (Fintype.card d : ℝ) + ε := by
    have := dot_div_nonneg_frm (h t); linarith
  show Real.sqrt (ε / (1 - rmsNorm ε h t ⬝ᵥ rmsNorm ε h t / (Fintype.card d : ℝ)))
    • rmsRow ε (h t) = h t
  rw [one_sub_rmsNorm_frm hε, div_div_cancel₀ hε.ne', rmsRow, smul_smul,
    mul_inv_cancel₀ (Real.sqrt_pos.2 h1).ne', one_smul]

/-- Helper: `N_ε(M(n)) = n`, if every row of `n` has `‖n_t‖² / d < 1`. -/
private theorem rmsNorm_invRMS_frm {ε : ℝ} (hε : 0 < ε) (n : Matrix T d ℝ)
    (hn : ∀ t, n t ⬝ᵥ n t / (Fintype.card d : ℝ) < 1) : rmsNorm ε (invRMS_frm ε n) = n := by
  funext t
  have h1 : 0 < 1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ) := by linarith [hn t]
  have h2 : 0 < ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ)) := div_pos hε h1
  show rmsRow ε (Real.sqrt (ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) • n t) = n t
  -- the number under the root is the square of the factor
  have h3 : ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ)) * (n t ⬝ᵥ n t / (Fintype.card d : ℝ)) + ε
      = ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ)) := by
    generalize n t ⬝ᵥ n t / (Fintype.card d : ℝ) = a at h1
    field_simp
    ring
  rw [rmsRow, dot_smul_div_frm, Real.sq_sqrt h2.le, h3, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.2 h2).ne', one_smul]

variable [Fintype T]

/-- Helper: `n ↦ ‖n_t‖² / d` is a polynomial. -/
private theorem analyticOnNhd_dot_frm (t : T) : AnalyticOnNhd ℝ
    (fun n : Matrix T d ℝ => n t ⬝ᵥ n t / (Fintype.card d : ℝ)) Set.univ := by
  show AnalyticOnNhd ℝ
    (fun n : Matrix T d ℝ => (∑ i, n t i * n t i) / (Fintype.card d : ℝ)) Set.univ
  exact (Finset.analyticOnNhd_fun_sum _ fun i _ =>
    (analyticOnNhd_matrix_entry t i).mul (analyticOnNhd_matrix_entry t i)).div_const

/-- Helper (the private lemma of `Depth/SuffixRMS.lean`): `√` is analytic at a positive number. -/
private theorem analyticAt_sqrt_frm {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h : AnalyticAt ℝ (Real.exp ∘ fun y => Real.log y * (1 / 2)) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp
  refine h.congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  show Real.exp (Real.log y * (1 / 2)) = Real.sqrt y
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]

/-- Helper: `M` is analytic where every row has `‖n_t‖² / d < 1`. -/
private theorem analyticOnNhd_invRMS_frm {ε : ℝ} (hε : 0 < ε) :
    AnalyticOnNhd ℝ (invRMS_frm (T := T) (d := d) ε)
      {n | ∀ t, n t ⬝ᵥ n t / (Fintype.card d : ℝ) < 1} := by
  intro n hn
  show AnalyticAt ℝ (fun n : Matrix T d ℝ => fun t i =>
    Real.sqrt (ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) * n t i) n
  refine AnalyticAt.pi fun t => AnalyticAt.pi fun i => ?_
  have h1 : 0 < 1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ) := by linarith [hn t]
  have h2 : AnalyticAt ℝ
      (fun n : Matrix T d ℝ => ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) n :=
    analyticAt_const.fun_div (analyticAt_const.fun_sub (analyticOnNhd_dot_frm t n trivial)) h1.ne'
  have h3 := (analyticAt_sqrt_frm (div_pos hε h1)).comp (f := fun n : Matrix T d ℝ =>
    ε / (1 - n t ⬝ᵥ n t / (Fintype.card d : ℝ))) h2
  exact h3.mul (analyticOnNhd_matrix_entry t i n trivial)

/-- Helper: **`N_ε` maps `B` onto an open set `B'` of matrices without zero rows, with the analytic
inverse `M`.** -/
private theorem exists_chart_frm {ε : ℝ} (hε : 0 < ε) {B : Set (Matrix T d ℝ)} (hB : IsOpen B)
    (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) :
    ∃ (B' : Set (Matrix T d ℝ)) (M : Matrix T d ℝ → Matrix T d ℝ), IsOpen B' ∧
      (∀ n ∈ B', ∀ t, n t ≠ 0) ∧ Set.MapsTo (rmsNorm ε) B B' ∧ Set.MapsTo M B' B ∧
      AnalyticOnNhd ℝ M B' ∧ (∀ n ∈ B', rmsNorm ε (M n) = n) ∧ ∀ h ∈ B, M (rmsNorm ε h) = h := by
  have hM := analyticOnNhd_invRMS_frm (T := T) (d := d) hε
  have hopen : IsOpen {n : Matrix T d ℝ | ∀ t, n t ⬝ᵥ n t / (Fintype.card d : ℝ) < 1} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun t =>
      isOpen_lt (continuousOn_univ.1 (analyticOnNhd_dot_frm t).continuousOn) continuous_const
  refine ⟨{n | ∀ t, n t ⬝ᵥ n t / (Fintype.card d : ℝ) < 1} ∩ invRMS_frm ε ⁻¹' B, invRMS_frm ε,
    hM.continuousOn.isOpen_inter_preimage hopen hB, fun n hn t h0 => ?_, fun h hh => ⟨fun t => ?_,
      ?_⟩, fun n hn => hn.2, hM.mono Set.inter_subset_left,
    fun n hn => rmsNorm_invRMS_frm hε n hn.1, fun h _ => invRMS_rmsNorm_frm hε h⟩
  · -- a zero row of `n` is a zero row of `M(n) ∈ B`
    refine hB0 _ hn.2 t ?_
    show Real.sqrt _ • n t = 0
    rw [h0, smul_zero]
  · have h1 := one_sub_rmsNorm_frm hε h t
    have h2 := dot_div_nonneg_frm (h t)
    have h3 : 0 < ε / (h t ⬝ᵥ h t / (Fintype.card d : ℝ) + ε) := div_pos hε (by linarith)
    linarith
  · show invRMS_frm ε (rmsNorm ε h) ∈ B
    rw [invRMS_rmsNorm_frm hε]
    exact hh

end Chart

universe u

section Heads

variable {T : Type u} {d : Type*} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]

/-- **The attention weights are free for `ε > 0`,** with one matrix for every pair of tokens and a
bias on the scores. -/
theorem freeFamily_pairWeights_rmsNorm {ε : ℝ} (hε : 0 < ε) (hd : 2 ≤ Fintype.card d)
    (sees : T → T → Prop) [DecidableRel sees] (hrefl : ∀ t, sees t t) {H : Type} [Fintype H]
    (Γ : H → T → T → Matrix d d ℝ) (b : H → T → T → ℝ)
    (hΓ : ∀ t s, t ≠ s → LinearIndependent ℚ
      (Sum.elim (fun i => Γ i t s) fun i => (Γ i s t)ᵀ))
    (B : Set (Matrix T d ℝ)) (hB : IsOpen B) (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) :
    FreeFamily B (Metric.ball (0 : H → OffDiag sees → ℝ) 2)
      (fun lam h i p => pairWeights sees (fun i t s => lam • Γ i t s) b (rmsNorm ε h) i
        p.1.1 p.1.2) := by
  -- `N_ε` is a change of coordinates from `B` onto `B'`
  obtain ⟨B', M, h1, h2, h3, h4, h5, h6, h7⟩ := exists_chart_frm hε hB hB0
  exact (freeFamily_pairWeights false hd sees hrefl Γ b hΓ B' h1 h2).comp_of_leftInverse h3 h4 h5
    h6 h7

end Heads

section Units

variable {T d : Type*} [Fintype T] [Fintype d] [DecidableEq d] {hid : Type} [Fintype hid]

/-- **`tanh` for `ε > 0`.** -/
theorem freeFamily_tanh_rmsNorm {ε : ℝ} (hε : 0 < ε) (hd : 2 ≤ Fintype.card d) (c : Matrix d hid ℝ)
    (hc : LinearIndependent ℚ fun j : hid => fun i : d => c i j) (B : Set (Matrix T d ℝ))
    (hB : IsOpen B) (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) (δ : ℝ) (hδ : 0 < δ)
    (hBδ : ∀ h ∈ B, ∀ t j, δ ≤ (rmsNorm ε h * c) t j) (W : Set (Matrix T hid ℝ)) (hW : IsOpen W)
    (hWc : IsPreconnected W) (hW1 : (Matrix.of fun _ _ => 1) ∈ W) :
    FreeFamily B W (fun lam h => Matrix.of fun t j => Real.tanh (lam * (rmsNorm ε h * c) t j)) := by
  -- `N_ε` is a change of coordinates from `B` onto `B'`
  obtain ⟨B', M, h1, h2, h3, h4, h5, h6, h7⟩ := exists_chart_frm hε hB hB0
  have h8 : ∀ n ∈ B', ∀ t j, δ ≤ (chi0 false n * c) t j := fun n hn t j => by
    have h := hBδ _ (h4 hn) t j
    rw [h6 n hn] at h
    exact h
  exact (freeFamily_tanh false hd c hc B' h1 h2 δ hδ h8 W hW hWc hW1).comp_of_leftInverse h3 h4
    h5 h6 h7

/-- **The gate of SwiGLU for `ε > 0`.** -/
theorem freeFamily_sigmoid_rmsNorm {ε : ℝ} (hε : 0 < ε) (hd : 2 ≤ Fintype.card d)
    (c : Matrix d hid ℝ)
    (hc : LinearIndependent ℚ fun j : hid => fun i : d => c i j) (B : Set (Matrix T d ℝ))
    (hB : IsOpen B) (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) (δ : ℝ) (hδ : 0 < δ)
    (hBδ : ∀ h ∈ B, ∀ t j, δ ≤ (rmsNorm ε h * c) t j) (W : Set (Matrix T hid ℝ)) (hW : IsOpen W)
    (hWc : IsPreconnected W) (hW1 : (Matrix.of fun _ _ => 1) ∈ W) :
    FreeFamily B W
      (fun lam h => Matrix.of fun t j => (1 + Real.exp (-(lam * (rmsNorm ε h * c) t j)))⁻¹) := by
  -- `N_ε` is a change of coordinates from `B` onto `B'`
  obtain ⟨B', M, h1, h2, h3, h4, h5, h6, h7⟩ := exists_chart_frm hε hB hB0
  have h8 : ∀ n ∈ B', ∀ t j, δ ≤ (chi0 false n * c) t j := fun n hn t j => by
    have h := hBδ _ (h4 hn) t j
    rw [h6 n hn] at h
    exact h
  exact (freeFamily_sigmoid false hd c hc B' h1 h2 δ hδ h8 W hW hWc hW1).comp_of_leftInverse h3 h4
    h5 h6 h7

/-- **GELU and the gate of GeGLU for `ε > 0`:** the distribution function and the density. -/
theorem freeFamily_gauss_rmsNorm {ε : ℝ} (hε : 0 < ε) (hd : 2 ≤ Fintype.card d) (c : Matrix d hid ℝ)
    (hc : ∀ κ : hid → ℚ, (∃ x : ℝ, ∑ j, (κ j : ℝ) • Matrix.vecMulVec (fun i => c i j)
      (fun i => c i j)
      = x • (1 : Matrix d d ℝ)) → κ = 0)
    (B : Set (Matrix T d ℝ)) (hB : IsOpen B) (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) (δ : ℝ) (hδ : 0 < δ)
    (hBδ : ∀ h ∈ B, ∀ t j, δ ≤ (rmsNorm ε h * c) t j)
    (W : Set (Matrix T hid ℝ × Matrix T hid ℝ))
    (hW : IsOpen W) (hWc : IsPreconnected W) (hW1 : (Matrix.of fun _ _ => 1, 0) ∈ W) :
    FreeFamily B W (fun lam h => (Matrix.of fun t j => gaussCdf (lam * (rmsNorm ε h * c) t j),
      Matrix.of fun t j => gaussPdf (lam * (rmsNorm ε h * c) t j))) := by
  -- `N_ε` is a change of coordinates from `B` onto `B'`
  obtain ⟨B', M, h1, h2, h3, h4, h5, h6, h7⟩ := exists_chart_frm hε hB hB0
  have h8 : ∀ n ∈ B', ∀ t j, δ ≤ (chi0 false n * c) t j := fun n hn t j => by
    have h := hBδ _ (h4 hn) t j
    rw [h6 n hn] at h
    exact h
  exact (freeFamily_gauss false hd c hc B' h1 h2 δ hδ h8 W hW hWc hW1).comp_of_leftInverse h3 h4
    h5 h6 h7

end Units

end Skips
