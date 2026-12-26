import HyperLatent.Deployed.FirstOrder
import HyperLatent.Manifold.Kernel

/-!
# mHC as deployed at free numbers

Paper, Appendix D.2, proof of Theorem 14, the steps "From the last layer to the first", "The gates
of layer `ℓ`" and "The mixing". The
state `u`, the numbers of the layers and all gates `a_k`, `b_k` are independent; the logits are the
functions `Ω_k = mat(û φ̄_k)` of `u`, with matrices `φ̄_k` at which the mixing sees all logits but
the redundant ones (`MixMap.Detects`). If `c Γ_L = 0` for the rows `c` of a set `C` with `𝟏^⊤ ∈ C`,
for all states and all free numbers, then the direction has no component at the connection
parameters, among those that are left, and moves no layer.

The proof goes from the last layer to the first. Let `s_ℓ = c A_L ⋯ A_{ℓ+1}` (`tailRow`, the paper's
`ǎ_ℓ`). From `s_ℓ Γ_ℓ = 0` the terms with `b_ℓ` give `ȯ_ℓ = 0` and that the write gates do not move,
and what is left is `s_{ℓ-1} Γ_{ℓ-1} + (s_ℓ Ȧ_ℓ) Δ_{ℓ-1} = 0`. Where only the layer `ℓ - 1` writes,
this is a polynomial in `b_{ℓ-1}`, and its coefficients give `s_ℓ DS(Ω_ℓ)[X(u)] = 0` and
`s_ℓ DS(Ω_ℓ)[∑_i b_i X_i] b = 0`. So the components at `φ^res_ℓ` and `β^res_ℓ` vanish, `Ȧ_ℓ = 0`,
and `s_{ℓ-1} Γ_{ℓ-1} = 0`.

* `RowZero_dk2`: the claim `s_p Γ_p = 0`; `rowZero_dk2`: it holds for all states `p`.
* `mix_K2_dk2`, `mix_K1_dk2`, `mixing_dk2`: the coefficients of degree two and one in `b_{ℓ-1}`, and
  that the mixing matrices do not move.
* `gates_zero_dk2`: the read and the write gates do not move.
* `eq_zero_of_lastMove_freeData`, `eq_zero_of_endMove_freeData`: the two results.
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise

/-! ### The mixing matrices and the rows `s = c A_L ⋯ A_{p+1}` -/

section Mixing

variable {n L : ℕ}

/-- Helper: the entries of the row `𝟏^⊤ A_L ⋯ A_{p+1}` are positive if those of the matrices are. -/
private theorem tailRow_pos_dk2 (hn : 1 ≤ n) {A : Fin L → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ k i j, 0 < A k i j) (p : Fin (L + 1)) : ∀ i, 0 < tailRow A 1 p i := by
  induction p using Fin.reverseInduction with
  | last =>
    intro i
    rw [tailRow_last]
    exact one_pos
  | cast k ih =>
    intro j
    rw [tailRow_castSucc]
    exact Finset.sum_pos (fun i _ => mul_pos (ih i) (hA k i j)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- The number `s DS(Ω)[X] b` as a linear map of the change `X` of the logits. -/
private noncomputable def dMix_dk2 (M : MixMap n) (s b : Fin n → ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun X := s ⬝ᵥ (fderiv ℝ M.S Ω X *ᵥ b)
  map_add' X Y := by rw [map_add, Matrix.add_mulVec, dotProduct_add]
  map_smul' a X := by
    rw [map_smul, Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply]

/-- Helper: `s DS(Ω)[X] b` is linear in the column `b`. -/
private theorem dMix_neg_dk2 (M : MixMap n) (s b : Fin n → ℝ) (Ω X : Matrix (Fin n) (Fin n) ℝ) :
    dMix_dk2 M s (-b) Ω X = -dMix_dk2 M s b Ω X := by
  show s ⬝ᵥ (fderiv ℝ M.S Ω X *ᵥ (-b)) = -(s ⬝ᵥ (fderiv ℝ M.S Ω X *ᵥ b))
  rw [Matrix.mulVec_neg, dotProduct_neg]

/-- Helper: `DS(Ω)[X] 𝟏 = 0`, since the rows of `S` add up to one. -/
private theorem dMix_one_dk2 (M : MixMap n) (s : Fin n → ℝ) (Ω X : Matrix (Fin n) (Fin n) ℝ) :
    dMix_dk2 M s 1 Ω X = 0 := by
  have h1 : fderiv ℝ M.S Ω X *ᵥ (1 : Fin n → ℝ) = 0 := by
    funext i
    -- the sum of the row `i` is a linear map after `S`
    let l : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun A => ∑ j, A i j
        map_add' := fun A B => by simp only [Matrix.add_apply, Finset.sum_add_distrib]
        map_smul' := fun a A => by
          simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply] }
    have h2 : HasFDerivAt (fun Ω => l (M.S Ω))
        ((LinearMap.toContinuousLinearMap l).comp (fderiv ℝ M.S Ω)) Ω :=
      (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp Ω
        (M.analytic Ω (Set.mem_univ _)).differentiableAt.hasFDerivAt
    have h3 : (fun Ω => l (M.S Ω)) = fun _ => 1 := funext fun Ω => M.sum_row Ω i
    rw [h3] at h2
    have h4 := DFunLike.congr_fun (h2.unique (hasFDerivAt_const (1 : ℝ) Ω)) X
    have h5 : ∑ j, fderiv ℝ M.S Ω X i j = 0 := h4
    show ∑ j, fderiv ℝ M.S Ω X i j * 1 = 0
    simpa only [mul_one] using h5
  show s ⬝ᵥ (fderiv ℝ M.S Ω X *ᵥ 1) = 0
  rw [h1, dotProduct_zero]

/-- Helper: the terms `∑_m (s Ȧ)_m (b_m r)`. -/
private theorem sum_vecMul_smul_dk2 {d : Type} (s b : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (r : d → ℝ) : ∑ m, (s ᵥ* A) m • b m • r = (s ⬝ᵥ (A *ᵥ b)) • r := by
  rw [Matrix.dotProduct_mulVec]
  simp only [smul_smul, ← Finset.sum_smul]
  rfl

variable {T d E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper: the row `c A_L ⋯ A_{p+1}` is analytic if the logits are. -/
private theorem analytic_tailRow_dk2 (M : MixMap n) {Ω : Fin L → E → Matrix (Fin n) (Fin n) ℝ}
    (hΩ : ∀ k, AnalyticOnNhd ℝ (Ω k) Set.univ) (c : Fin n → ℝ) (p : Fin (L + 1)) :
    ∀ i, AnalyticOnNhd ℝ (fun x => tailRow (fun k => M.S (Ω k x)) c p i) Set.univ := by
  induction p using Fin.reverseInduction with
  | last =>
    intro i
    simp only [tailRow_last]
    exact analyticOnNhd_const
  | cast k ih =>
    intro j
    have h1 : (fun x => tailRow (fun k => M.S (Ω k x)) c k.castSucc j)
        = fun x => ∑ i, tailRow (fun k => M.S (Ω k x)) c k.succ i * M.S (Ω k x) i j :=
      funext fun x => by rw [tailRow_castSucc]; rfl
    rw [h1]
    refine Finset.analyticOnNhd_fun_sum _ fun i _ x hx => (ih i x hx).fun_mul ?_
    exact analyticOnNhd_linear_mk (Matrix.entryLinearMap ℝ ℝ i j)
      (fun x hx => (M.analytic _ (Set.mem_univ _)).comp_of_eq (hΩ k x hx) rfl) x hx

/-- Helper: `s DS(Ω)[X] b` is analytic if `s`, `Ω` and `X` are. -/
private theorem analytic_dMix_dk2 (M : MixMap n) {s : E → Fin n → ℝ}
    (hs : ∀ i, AnalyticOnNhd ℝ (fun x => s x i) Set.univ) (b : Fin n → ℝ)
    {Ω : E → Matrix (Fin n) (Fin n) ℝ} (hΩ : AnalyticOnNhd ℝ Ω Set.univ)
    {X : E → Matrix (Fin n) (Fin n) ℝ} (hX : AnalyticOnNhd ℝ X Set.univ) :
    AnalyticOnNhd ℝ (fun x => dMix_dk2 M (s x) b (Ω x) (X x)) Set.univ := by
  refine analyticOnNhd_apply_mk (fun e => ?_) hX
  let l : Fin n → Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun M => (M *ᵥ b) i
      map_add' := fun M M' => congrFun (Matrix.add_mulVec M M' b) i
      map_smul' := fun a M => congrFun (Matrix.smul_mulVec a M b) i }
  have h1 := analyticOnNhd_fderiv_apply_mk M.analytic e
  have h2 : ∀ i, AnalyticOnNhd ℝ (fun x => l i (fderiv ℝ M.S (Ω x) e)) Set.univ := fun i =>
    analyticOnNhd_linear_mk (l i) fun x hx =>
      (h1 _ (Set.mem_univ _)).comp_of_eq (hΩ x hx) rfl
  have h3 := Finset.analyticOnNhd_fun_sum Finset.univ fun i _ x hx =>
    (hs i x hx).fun_mul (h2 i x hx)
  exact h3

end Mixing

/-! ### The outputs of a layer at a fixed row -/

section Reach

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] {t : T} {e₀ : d → ℝ} {ε : ℝ}
  {s : LayerSpec T d} {q : s.Wt} {sym : ℕ} (G : FreeForm s q t e₀ sym)

/-- **Lemma 11 at a fixed row, for differences:** a linear map that does not depend on the numbers
at the row `t` of the outputs of a layer, at the inputs `N(u)` with `u_t = u₀_t`, is zero. -/
private theorem reach_diff_dk2 (hε : 0 < ε) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : (d → ℝ) →ₗ[ℝ] E) {u₀ : Matrix T d ℝ} (hu₀ : G.g ((Normalization.rms ε).map u₀) ≠ 0)
    (h : ∀ u : Matrix T d ℝ, u t = u₀ t → ∀ w w',
      l (G.o ((Normalization.rms ε).map u, w) t) = l (G.o ((Normalization.rms ε).map u, w') t))
    (r : d → ℝ) : l r = 0 := by
  -- the other rows of the input are arbitrary, by analyticity
  have h2 : ∀ (v' : Matrix T d ℝ), v' t = (Normalization.rms ε).map u₀ t → ∀ w w',
      l (G.o (v', w) t) - l (G.o (v', w') t) = 0 := by
    intro v' hv' w w'
    let ρ : Matrix T d ℝ → Matrix T d ℝ := fun s => s.updateRow t ((Normalization.rms ε).map u₀ t)
    have hρ : AnalyticOnNhd ℝ ρ Set.univ := by
      refine AnalyticOnNhd.pi fun t' => ?_
      by_cases ht' : t' = t
      · have e : (fun s => ρ s t') = fun _ => (Normalization.rms ε).map u₀ t := funext fun s => by
          rw [ht']; exact Matrix.updateRow_self
        rw [e]
        exact analyticOnNhd_const
      · have e : (fun s => ρ s t') = fun s : Matrix T d ℝ => s t' := funext fun s =>
          Matrix.updateRow_ne ht'
        rw [e]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) t').analyticOnNhd _
    have ha : ∀ w, AnalyticOnNhd ℝ (fun s => (l ∘ₗ rowOf_mk t) (G.o (ρ s, w))) Set.univ := fun w =>
      analyticOnNhd_linear_mk (l ∘ₗ rowOf_mk t) fun s hs =>
        (G.analytic_o _ (Set.mem_univ _)).comp_of_eq ((hρ s hs).prod analyticAt_const) rfl
    have h3 := eq_zero_of_N_mk hε
      (f := fun s => (l ∘ₗ rowOf_mk t) (G.o (ρ s, w)) - (l ∘ₗ rowOf_mk t) (G.o (ρ s, w')))
      (fun s hs => (ha w s hs).fun_sub (ha w' s hs)) (fun u => ?_) v'
    · have e : ρ v' = v' := by
        show v'.updateRow t ((Normalization.rms ε).map u₀ t) = v'
        rw [← hv']
        exact Matrix.updateRow_eq_self v' t
      rw [e] at h3
      exact h3
    · -- `N(u)` with the row `N(u₀)_t` is a value of `N`, at a state with the row `(u₀)_t`
      let u' : Matrix T d ℝ := u.updateRow t (u₀ t)
      have hu't : u' t = u₀ t := Matrix.updateRow_self
      have e : ρ ((Normalization.rms ε).map u) = (Normalization.rms ε).map u' := by
        refine funext fun t' => ?_
        by_cases ht' : t' = t
        · subst ht'
          exact (Matrix.updateRow_self).trans (N_row_mk ε hu't.symm)
        · exact (Matrix.updateRow_ne ht').trans (N_row_mk ε (Matrix.updateRow_ne ht').symm)
      show l (G.o (ρ ((Normalization.rms ε).map u), w) t)
        - l (G.o (ρ ((Normalization.rms ε).map u), w') t) = 0
      rw [e]
      exact sub_eq_zero.2 (h u' hu't w w')
  -- Lemma 11: the differences of the outputs span all rows
  have h3 : LinearMap.ker l = ⊤ := by
    refine top_le_iff.1 ((G.reaches ((Normalization.rms ε).map u₀) hu₀).symm.trans_le
      (Submodule.span_le.2 ?_))
    rintro _ ⟨v', hv', y, z, rfl⟩
    exact LinearMap.mem_ker.2 ((map_sub l _ _).trans (h2 v' hv' _ _))
  exact LinearMap.mem_ker.1 (h3 ▸ Submodule.mem_top)

/-- Helper: if `c(u, w) o(N(u); w)_t = 0` for all states and numbers, the continuous function `c` is
zero, since the output is an analytic function that is not zero everywhere. -/
private theorem gate_zero_joint_dk2 [Nonempty d] (hε : 0 < ε)
    {c : Matrix T d ℝ × (∀ t', G.Y t') → ℝ} (hc : Continuous c)
    (h : ∀ u w, c (u, w) • G.o ((Normalization.rms ε).map u, w) t = 0)
    (x : Matrix T d ℝ × (∀ t', G.Y t')) : c x = 0 := by
  by_contra hx
  have h1 := eq_zero_of_smul_mk (analytic_out_mk G hε) hc (fun x => h x.1 x.2) hx
  have h2 := congrFun (reach_ker_all_mk G hε LinearMap.id (fun u w => h1 (u, w)) (fun _ => 1))
    (Classical.arbitrary d)
  exact one_ne_zero h2

end Reach

/-! ### The logits -/

section Logits

variable {T d : Type} [Fintype T] [Fintype d] {n : ℕ}

omit [Fintype T] in
/-- Helper: the logits of a row are linear in the normalized row. -/
private theorem rowLogits_eq_dk2 (ε : ℝ) (φ : Matrix d (Fin n × Fin n) ℝ) (u : Matrix T d ℝ)
    (t : T) : rowLogits ε φ (u t) = rowLogits_mk φ (Skips.rmsNorm ε u t) := by
  ext i m
  rw [rowLogits_apply_mk]
  rfl

/-- Helper: the logits are analytic in the state. -/
private theorem analytic_rowLogits_dk2 {ε : ℝ} (hε : 0 < ε) (φ : Matrix d (Fin n × Fin n) ℝ)
    (t : T) : AnalyticOnNhd ℝ (fun u : Matrix T d ℝ => rowLogits ε φ (u t)) Set.univ := by
  have h1 : (fun u : Matrix T d ℝ => rowLogits ε φ (u t))
      = fun u => (rowLogits_mk φ ∘ₗ rowOf_mk t) ((Normalization.rms ε).map u) :=
    funext fun u => rowLogits_eq_dk2 ε φ u t
  rw [h1]
  exact analyticOnNhd_linear_mk _ (analytic_N_mk hε)

omit [Fintype T] in
/-- Helper: `u ↦ ς(u_t)^{-1/2}` is continuous. -/
private theorem continuous_rmsFactor_dk2 {ε : ℝ} (hε : 0 < ε) (t : T) :
    Continuous fun u : Matrix T d ℝ => rmsFactor ε u t := by
  have h1 : Continuous fun u : Matrix T d ℝ => (u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε := by
    have h2 : Continuous fun u : Matrix T d ℝ => u t := continuous_apply t
    exact ((h2.dotProduct h2).div_const _).add continuous_const
  exact h1.sqrt.inv₀ fun u h0 => (inv_sqrt_pos_mk hε (u t)).ne' (by rw [h0, _root_.inv_zero])

variable (M : MixMap n) {φ : Matrix (Fin n × d) (Fin n × Fin n) ℝ}

omit [Fintype T] [Fintype d] in
/-- Helper: `center` fixes the rows of `φ̄^res` if it fixes those of `φ^res`. -/
private theorem center_blockSum_dk2 (h : ∀ p, M.center (logitRow φ p) = logitRow φ p) (j : d) :
    M.center (logitRow (blockSum φ) j) = logitRow (blockSum φ) j := by
  have h1 : logitRow (blockSum φ) j = ∑ i, logitRow φ (i, j) := by
    ext r m
    rw [Matrix.sum_apply]
    rfl
  rw [h1, map_sum]
  exact Finset.sum_congr rfl fun i _ => h (i, j)

omit [Fintype T] [Fintype d] in
/-- Helper: `center` fixes the rows of `ψ^res` if it fixes those of `φ^res`. -/
private theorem center_blockDiff_dk2 (h : ∀ p, M.center (logitRow φ p) = logitRow φ p)
    (p : Fin n × d) : M.center (logitRow (blockDiff φ) p) = logitRow (blockDiff φ) p := by
  have h1 : logitRow (blockDiff φ) p
      = logitRow φ p - (n : ℝ)⁻¹ • logitRow (blockSum φ) p.2 := by
    ext r m
    show φ p (r, m) - blockSum φ p.2 (r, m) / n = φ p (r, m) - (n : ℝ)⁻¹ * blockSum φ p.2 (r, m)
    rw [div_eq_inv_mul]
  rw [h1, map_sub, map_smul, h, center_blockSum_dk2 M h]

omit [Fintype T] in
/-- Helper: `center` fixes `mat(r φ)` if it fixes the rows of `φ`. -/
private theorem center_rowLogits_dk2 {φ : Matrix d (Fin n × Fin n) ℝ}
    (h : ∀ j, M.center (logitRow φ j) = logitRow φ j) (r : d → ℝ) :
    M.center (rowLogits_mk φ r) = rowLogits_mk φ r := by
  show M.center (∑ j, r j • logitRow φ j) = ∑ j, r j • logitRow φ j
  simp only [map_sum, map_smul, h]

end Logits

/-! ### The changes `Δ` and `Γ` for a general mixing map -/

section Changes

variable {T d : Type} [Fintype T] [Fintype d] {n L : ℕ} {κ : Fin L → LayerSpec T d}
  (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (D D' : FirstOrder κ n)
  {χ : HiddenNorm L} {εg : Fin L → ℝ} {u : Matrix T d ℝ} {wd : LayerWts κ}
  {Z : Fin L → GateIn n d}

omit [Fintype T] [Fintype d] in
/-- Helper: the rows of `Δ_k = A_k Δ_{k-1} + b_k o_k`. -/
private theorem state_row_dk2 (k : Fin L) (i : Fin n) (t : T) :
    D.state S k.succ i t
      = ∑ m, S (D.Ω k t) i m • D.state S k.castSucc m t + D.b k t i • D.o k t := by
  funext j
  rw [FirstOrder.state_succ, Pi.add_apply, Finset.sum_apply]
  rfl

omit [Fintype T] in
/-- Helper: the rows of `Γ_k = A_k Γ_{k-1} + Ȧ_k Δ_{k-1} + b_k ȯ_k + ḃ_k o_k`. -/
private theorem stateMove_row_dk2 (k : Fin L) (i : Fin n) (t : T) :
    D.stateMove S χ εg u (wd, Z) k.succ i t
      = ∑ m, S (D.Ω k t) i m • D.stateMove S χ εg u (wd, Z) k.castSucc m t
        + ∑ m, D.mixMove S εg u Z k t i m • D.state S k.castSucc m t
        + D.b k t i • D.outMove S χ εg u (wd, Z) k t
        + D.writeMove S εg u Z k t i • D.o k t := by
  funext j
  rw [FirstOrder.stateMove_succ, Pi.add_apply, Pi.add_apply, Pi.add_apply, Finset.sum_apply,
    Finset.sum_apply]
  rfl

omit [Fintype T] in
/-- Helper: **the recursion of `Γ`, multiplied by a row `s`.** -/
private theorem sum_stateMove_dk2 (s : Fin n → ℝ) (k : Fin L) (t : T) :
    ∑ i, s i • D.stateMove S χ εg u (wd, Z) k.succ i t
      = ∑ m, (s ᵥ* S (D.Ω k t)) m • D.stateMove S χ εg u (wd, Z) k.castSucc m t
        + ∑ m, (s ᵥ* D.mixMove S εg u Z k t) m • D.state S k.castSucc m t
        + (∑ i, s i * D.b k t i) • D.outMove S χ εg u (wd, Z) k t
        + (∑ i, s i * D.writeMove S εg u Z k t i) • D.o k t := by
  have h1 : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (Γ : Fin n → d → ℝ),
      ∑ i, s i • ∑ m, A i m • Γ m = ∑ m, (s ᵥ* A) m • Γ m := by
    intro A Γ
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_smul]
    rfl
  simp only [stateMove_row_dk2, smul_add, Finset.sum_add_distrib, h1, smul_smul, ← Finset.sum_smul]

omit [Fintype T] [Fintype d] in
/-- Helper: `Δ` vanishes at a token at which no earlier layer writes. -/
private theorem state_row_zero_dk2 {t : T} (p : Fin (L + 1))
    (h : ∀ j : Fin L, (j : ℕ) < p → D.b j t = 0) (i : Fin n) : D.state S p i t = 0 := by
  induction p using Fin.induction generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [state_row_dk2, h k (by rw [Fin.val_succ]; omega), Pi.zero_apply, zero_smul, add_zero]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [ih (fun j hj => h j (by rw [Fin.val_castSucc] at hj; rw [Fin.val_succ]; omega)), smul_zero]

omit [Fintype T] in
/-- Helper: `Γ` vanishes at a token at which no earlier layer writes. -/
private theorem stateMove_row_zero_dk2 {t : T} (p : Fin (L + 1))
    (h : ∀ j : Fin L, (j : ℕ) < p → D.b j t = 0) (i : Fin n) :
    D.stateMove S χ εg u (wd, Z) p i t = 0 := by
  induction p using Fin.induction generalizing i with
  | zero => rfl
  | succ k ih =>
    have h0 : D.b k t = 0 := h k (by rw [Fin.val_succ]; omega)
    have h1 : ∀ m, D.stateMove S χ εg u (wd, Z) k.castSucc m t = 0 :=
      ih fun j hj => h j (by rw [Fin.val_castSucc] at hj; rw [Fin.val_succ]; omega)
    have h2 : ∀ m, D.state S k.castSucc m t = 0 := state_row_zero_dk2 S D k.castSucc fun j hj =>
      h j (by rw [Fin.val_castSucc] at hj; rw [Fin.val_succ]; omega)
    rw [stateMove_row_dk2, FirstOrder.writeMove]
    simp only [h0, h1, h2, Pi.zero_apply, zero_mul, zero_smul, smul_zero, Finset.sum_const_zero,
      add_zero]

omit [Fintype T] [Fintype d] in
/-- Helper: `Δ` before the layer `k`, at a token at which only the layer `m = k - 1` writes. -/
private theorem state_row_single_dk2 {t : T} {k m : Fin L} (hmk : (m : ℕ) + 1 = k)
    (h : ∀ j : Fin L, (j : ℕ) < m → D.b j t = 0) (i : Fin n) :
    D.state S k.castSucc i t = D.b m t i • D.o m t := by
  have h1 : k.castSucc = m.succ := Fin.ext (by rw [Fin.val_castSucc, Fin.val_succ]; exact hmk.symm)
  rw [h1, state_row_dk2]
  have h2 : ∀ i, D.state S m.castSucc i t = 0 := state_row_zero_dk2 S D m.castSucc h
  simp only [h2, smul_zero, Finset.sum_const_zero, zero_add]

omit [Fintype T] [Fintype d] in
/-- Helper: `Δ` before a layer depends on the earlier layers only. -/
private theorem state_congr_dk2 (p : Fin (L + 1)) (h : ∀ j : Fin L, (j : ℕ) < p →
    D.b j = D'.b j ∧ D.Ω j = D'.Ω j ∧ D.o j = D'.o j) : D.state S p = D'.state S p := by
  induction p using Fin.induction with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := h k (by rw [Fin.val_succ]; omega)
    refine funext fun i => funext fun t => ?_
    rw [state_row_dk2, state_row_dk2, h1, h2, h3,
      ih fun j hj => h j (by rw [Fin.val_castSucc] at hj; rw [Fin.val_succ]; omega)]

omit [Fintype T] in
/-- Helper: the change of the output of a layer depends on this layer, but not on its write gates,
and on the earlier layers. -/
private theorem outMove_congr_dk2 (k : Fin L) (ha : D.a k = D'.a k) (hP : D.P k = D'.P k)
    (hV : D.V k = D'.V k) (h : ∀ j : Fin L, (j : ℕ) < k →
      D.b j = D'.b j ∧ D.Ω j = D'.Ω j ∧ D.o j = D'.o j) :
    D.outMove S χ εg u (wd, Z) k = D'.outMove S χ εg u (wd, Z) k := by
  have h1 : D.readMove S εg u Z k = D'.readMove S εg u Z k := funext fun t => funext fun i => by
    rw [FirstOrder.readMove, FirstOrder.readMove, ha, state_congr_dk2 S D D' k.castSucc h]
  rw [FirstOrder.outMove, FirstOrder.outMove, h1, ha, hP, hV]

omit [Fintype T] in
/-- Helper: the change of a mixing matrix depends on its logits and on the earlier layers only. -/
private theorem mixMove_congr_dk2 (k : Fin L) (hΩ : D.Ω k = D'.Ω k) (h : ∀ j : Fin L, (j : ℕ) < k →
    D.b j = D'.b j ∧ D.Ω j = D'.Ω j ∧ D.o j = D'.o j) :
    D.mixMove S εg u Z k = D'.mixMove S εg u Z k := funext fun t => by
  rw [FirstOrder.mixMove, FirstOrder.mixMove, hΩ, state_congr_dk2 S D D' k.castSucc h]

omit [Fintype T] in
/-- Helper: `Γ` before a layer does not depend on the write gates of the later layers. -/
private theorem stateMove_congr_dk2 (ha : D.a = D'.a) (hΩ : D.Ω = D'.Ω) (ho : D.o = D'.o)
    (hP : D.P = D'.P) (hV : D.V = D'.V) (p : Fin (L + 1))
    (h : ∀ j : Fin L, (j : ℕ) < p → D.b j = D'.b j) :
    D.stateMove S χ εg u (wd, Z) p = D'.stateMove S χ εg u (wd, Z) p := by
  induction p using Fin.induction with
  | zero => rfl
  | succ k ih =>
    have h0 := h k (by rw [Fin.val_succ]; omega)
    have h1 : ∀ j : Fin L, (j : ℕ) < k → D.b j = D'.b j := fun j hj =>
      h j (by rw [Fin.val_succ]; omega)
    have h2 : ∀ j : Fin L, (j : ℕ) < k →
        D.b j = D'.b j ∧ D.Ω j = D'.Ω j ∧ D.o j = D'.o j := fun j hj =>
      ⟨h1 j hj, congrFun hΩ j, congrFun ho j⟩
    have h3 : D.state S k.castSucc = D'.state S k.castSucc := state_congr_dk2 S D D' k.castSucc h2
    refine funext fun i => funext fun t => ?_
    rw [stateMove_row_dk2, stateMove_row_dk2, ih h1, h3, FirstOrder.writeMove, FirstOrder.writeMove,
      h3, outMove_congr_dk2 S D D' k (congrFun ha k) (congrFun hP k) (congrFun hV k) h2,
      mixMove_congr_dk2 S D D' k (congrFun hΩ k) h2, h0, hΩ, ho]

end Changes

section FreeLayers

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] {n L : ℕ}
  {κ : Fin L → LayerSpec T d} {q : LayerWts κ} {t : T} {e₀ : d → ℝ} {sym : Fin L → ℕ}

/-! ### Every layer by itself -/

/-- The first-order quantities at the state `u`, the gates `a` and `b` and the numbers `w`. -/
private noncomputable def dat_dk2 (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k))
    (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ) (φ : Fin L → Matrix d (Fin n × Fin n) ℝ)
    (u : Matrix T d ℝ) (a b : Fin L → T → Fin n → ℝ) (w : ∀ k t', (F k).Y t') : FirstOrder κ n :=
  freeData F (.rms ε) εg φ 1 u fun k => ((a k, b k), w k)

/-- The row `c A_L ⋯ A_{p+1}` of a token with the row `r` in all streams. -/
private noncomputable def row_dk2 (M : MixMap n) (εg : Fin L → ℝ)
    (φ : Fin L → Matrix d (Fin n × Fin n) ℝ) (c : Fin n → ℝ) (p : Fin (L + 1)) (r : d → ℝ) :
    Fin n → ℝ :=
  tailRow (fun j => M.S (rowLogits (εg j) (φ j) r)) c p

/-- **The claim `I(p)`:** `(c A_L ⋯ A_{p+1}) Γ_p = 0` at every token, for all states, all rows
`c ∈ C` and all free numbers. -/
private def RowZero_dk2 (M : MixMap n) (C : Set (Fin n → ℝ))
    (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k)) (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ)
    (φ : Fin L → Matrix d (Fin n × Fin n) ℝ) (wd : LayerWts κ) (Z : Fin L → GateIn n d)
    (p : Fin (L + 1)) : Prop :=
  ∀ u a b w, ∀ c ∈ C, ∀ t', ∑ i, row_dk2 M εg φ c p (u t') i
    • (dat_dk2 F ε εg φ u a b w).stateMove M.S (.rms ε) εg u (wd, Z) p i t' = 0

variable {M : MixMap n} {C : Set (Fin n → ℝ)} {F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k)}
  {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} {φ : Fin L → Matrix d (Fin n × Fin n) ℝ}
  {wd : LayerWts κ} {Z : Fin L → GateIn n d}

/-- Helper: the change `Θ'_{k,i}` of the numbers of the write gates of the layer `k`. -/
private noncomputable def postDir_dk2 (M : MixMap n) (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k))
    (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ) (φ : Fin L → Matrix d (Fin n × Fin n) ℝ)
    (Z : Fin L → GateIn n d) (k : Fin L) (u : Matrix T d ℝ) (a b : Fin L → T → Fin n → ℝ)
    (w : ∀ k t', (F k).Y t') (t' : T) (i : Fin n) : ℝ :=
  FirstOrder.gateDir (εg k) u ((dat_dk2 F ε εg φ u a b w).state M.S k.castSucc)
    (Z k).2.1.1 (Z k).2.1.2.1 t' i

/-- Helper: `Γ_{p}` does not change with the write gates of the later layers. -/
private theorem stateMove_dat_congr_dk2 (p : Fin (L + 1)) (u : Matrix T d ℝ)
    (a : Fin L → T → Fin n → ℝ) {b b' : Fin L → T → Fin n → ℝ} (w : ∀ k t', (F k).Y t')
    (h : ∀ j : Fin L, (j : ℕ) < p → b j = b' j) :
    (dat_dk2 F ε εg φ u a b w).stateMove M.S (.rms ε) εg u (wd, Z) p
      = (dat_dk2 F ε εg φ u a b' w).stateMove M.S (.rms ε) εg u (wd, Z) p :=
  stateMove_congr_dk2 M.S (dat_dk2 F ε εg φ u a b w) (dat_dk2 F ε εg φ u a b' w) rfl rfl rfl rfl
    rfl p h

/-- Helper: **the claim `I(k + 1)` with the numbers `β` as write gates of the layer `k`:** the
equation is a polynomial in `β` whose coefficients do not depend on `b_k`. -/
private theorem layer_eq_dk2 {k : Fin L} (h : RowZero_dk2 M C F ε εg φ wd Z k.succ)
    (u : Matrix T d ℝ) (a b : Fin L → T → Fin n → ℝ) (w : ∀ k t', (F k).Y t') {c : Fin n → ℝ}
    (hc : c ∈ C) (t' : T) (β : Fin n → ℝ) :
    ∑ m, row_dk2 M εg φ c k.castSucc (u t') m
        • (dat_dk2 F ε εg φ u a b w).stateMove M.S (.rms ε) εg u (wd, Z) k.castSucc m t'
      + ∑ m, (row_dk2 M εg φ c k.succ (u t')
          ᵥ* (dat_dk2 F ε εg φ u a b w).mixMove M.S εg u Z k t') m
        • (dat_dk2 F ε εg φ u a b w).state M.S k.castSucc m t'
      + (∑ i, row_dk2 M εg φ c k.succ (u t') i * β i)
        • (dat_dk2 F ε εg φ u a b w).outMove M.S (.rms ε) εg u (wd, Z) k t'
      + (∑ i, row_dk2 M εg φ c k.succ (u t') i
          * (β i * (1 - β i / 2) * postDir_dk2 M F ε εg φ Z k u a b w t' i))
        • (dat_dk2 F ε εg φ u a b w).o k t' = 0 := by
  have h1 := h u a (Function.update b k fun _ => β) w c hc t'
  have hb : ∀ j : Fin L, (j : ℕ) < k → Function.update b k (fun _ => β) j = b j := fun j hj =>
    Function.update_of_ne (Fin.ne_of_lt (Fin.lt_def.2 hj)) _ _
  have hs : (dat_dk2 F ε εg φ u a (Function.update b k fun _ => β) w).state M.S k.castSucc
      = (dat_dk2 F ε εg φ u a b w).state M.S k.castSucc :=
    state_congr_dk2 M.S _ _ k.castSucc fun j hj => ⟨hb j hj, rfl, rfl⟩
  have hbk : (dat_dk2 F ε εg φ u a (Function.update b k fun _ => β) w).b k = fun _ => β :=
    Function.update_self _ _ _
  have hm : (dat_dk2 F ε εg φ u a (Function.update b k fun _ => β) w).mixMove M.S εg u Z k
      = (dat_dk2 F ε εg φ u a b w).mixMove M.S εg u Z k :=
    mixMove_congr_dk2 M.S _ _ k rfl fun j hj => ⟨hb j hj, rfl, rfl⟩
  have ho : (dat_dk2 F ε εg φ u a (Function.update b k fun _ => β) w).outMove M.S (.rms ε) εg u
      (wd, Z) k = (dat_dk2 F ε εg φ u a b w).outMove M.S (.rms ε) εg u (wd, Z) k :=
    outMove_congr_dk2 M.S _ _ k rfl rfl rfl fun j hj => ⟨hb j hj, rfl, rfl⟩
  rw [sum_stateMove_dk2] at h1
  simp only [FirstOrder.writeMove, hbk, hs] at h1
  rw [stateMove_dat_congr_dk2 (b' := b) k.castSucc u a w hb, hm, ho] at h1
  have hr : row_dk2 M εg φ c k.castSucc (u t') = row_dk2 M εg φ c k.succ (u t')
      ᵥ* M.S ((dat_dk2 F ε εg φ u a (Function.update b k fun _ => β) w).Ω k t') :=
    tailRow_castSucc _ c k
  rw [hr]
  exact h1

/-- **The part of the claim without the write gates:** `b_k = 0`. -/
private theorem layer_zero_dk2 {k : Fin L} (h : RowZero_dk2 M C F ε εg φ wd Z k.succ)
    (u : Matrix T d ℝ) (a b : Fin L → T → Fin n → ℝ) (w : ∀ k t', (F k).Y t') {c : Fin n → ℝ}
    (hc : c ∈ C) (t' : T) :
    ∑ m, row_dk2 M εg φ c k.castSucc (u t') m
        • (dat_dk2 F ε εg φ u a b w).stateMove M.S (.rms ε) εg u (wd, Z) k.castSucc m t'
      + ∑ m, (row_dk2 M εg φ c k.succ (u t')
          ᵥ* (dat_dk2 F ε εg φ u a b w).mixMove M.S εg u Z k t') m
        • (dat_dk2 F ε εg φ u a b w).state M.S k.castSucc m t' = 0 := by
  have h1 := layer_eq_dk2 h u a b w hc t' 0
  simpa only [Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, zero_smul, add_zero]
    using h1

/-- Helper: a sum with one entry of a unit vector. -/
private theorem sum_mul_single_dk2 (s : Fin n → ℝ) (i : Fin n) {f : Fin n → ℝ}
    (hf : ∀ m, m ≠ i → f m = 0) : ∑ m, s m * f m = s i * f i :=
  Finset.sum_eq_single i (fun m _ hm => by rw [hf m hm, mul_zero])
    fun hi => absurd (Finset.mem_univ i) hi

/-- **The output of the layer `k` does not move:** take `b_k = 2 ι_1` at every token and
`c = 𝟏^⊤`. -/
private theorem outMove_eq_zero_dk2 (hn : 1 ≤ n) (hC : (1 : Fin n → ℝ) ∈ C) {k : Fin L}
    (h : RowZero_dk2 M C F ε εg φ wd Z k.succ) (u : Matrix T d ℝ) (a b : Fin L → T → Fin n → ℝ)
    (w : ∀ k t', (F k).Y t') :
    (dat_dk2 F ε εg φ u a b w).outMove M.S (.rms ε) εg u (wd, Z) k = 0 := by
  refine funext fun t' => ?_
  let i₀ : Fin n := ⟨0, hn⟩
  have h1 := layer_eq_dk2 h u a b w hC t' (Pi.single i₀ 2)
  rw [layer_zero_dk2 h u a b w hC t', zero_add,
    sum_mul_single_dk2 _ i₀ (fun m hm => Pi.single_eq_of_ne hm _),
    sum_mul_single_dk2 _ i₀ (fun m hm => by rw [Pi.single_eq_of_ne hm, zero_mul, zero_mul]),
    Pi.single_eq_same, div_self two_ne_zero, sub_self, mul_zero, zero_mul, mul_zero, zero_smul,
    add_zero] at h1
  exact (smul_eq_zero.1 h1).resolve_left (mul_ne_zero
    (tailRow_pos_dk2 hn (fun j => M.pos _) k.succ i₀).ne' two_ne_zero)

/-- **The write gates of the layer `k` and its output:** take `b_k = ι_i` and `c = 𝟏^⊤`. -/
private theorem post_factor_dk2 (hn : 1 ≤ n) (hC : (1 : Fin n → ℝ) ∈ C) {k : Fin L}
    (h : RowZero_dk2 M C F ε εg φ wd Z k.succ) (u : Matrix T d ℝ) (a b : Fin L → T → Fin n → ℝ)
    (w : ∀ k t', (F k).Y t') (t' : T) (i : Fin n) :
    postDir_dk2 M F ε εg φ Z k u a b w t' i • (dat_dk2 F ε εg φ u a b w).o k t' = 0 := by
  have h1 := layer_eq_dk2 h u a b w hC t' (Pi.single i 1)
  have h0 : (0 : Matrix T d ℝ) t' = 0 := rfl
  rw [layer_zero_dk2 h u a b w hC t', zero_add, outMove_eq_zero_dk2 hn hC h, h0, smul_zero,
    zero_add,
    sum_mul_single_dk2 _ i (fun m hm => by rw [Pi.single_eq_of_ne hm, zero_mul, zero_mul]),
    Pi.single_eq_same, ← mul_assoc, mul_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left (mul_ne_zero
    (tailRow_pos_dk2 hn (fun j => M.pos _) k.succ i).ne' (by norm_num))

/-! ### The mixing matrices -/

/-- Helper: the logits `X(u) = mat(û φ̄̇^res) + β̇^res`. -/
private noncomputable def sumLogits_dk2 (εg : ℝ) (z : GateIn n d) (r : d → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  rowLogits εg (blockSum z.2.2.1) r + z.2.2.2.1

/-- Helper: the logits `∑_i b_i X_i(r)`, `X_i(r) = mat(r ψ̇^res_(i))`, as a linear map of `r`. -/
private noncomputable def diffLogits_dk2 (z : GateIn n d) (b : Fin n → ℝ) :
    (d → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  ∑ i, b i • rowLogits_mk (block_mk (blockDiff z.2.2.1) i)

/-- Helper: the values of `diffLogits_dk2`. -/
private theorem diffLogits_apply_dk2 (z : GateIn n d) (b : Fin n → ℝ) (r : d → ℝ) :
    diffLogits_dk2 z b r = ∑ i, b i • rowLogits_mk (block_mk (blockDiff z.2.2.1) i) r := by
  simp only [diffLogits_dk2, LinearMap.sum_apply, LinearMap.smul_apply]

omit [Fintype T] [DecidableEq T] in
/-- Helper: the change `Ȧ_k` of the mixing at a token where the rows of `Δ` are `b_m r`. -/
private theorem mixMove_single_dk2 {D : FirstOrder κ n} {u : Matrix T d ℝ} {k : Fin L} {t' : T}
    {b : Fin n → ℝ} {r : d → ℝ} (hΔ : ∀ m, D.state M.S k.castSucc m t' = b m • r) :
    D.mixMove M.S εg u Z k t' = fderiv ℝ M.S (D.Ω k t')
      (sumLogits_dk2 (εg k) (Z k) (u t') + rmsFactor (εg k) u t' • diffLogits_dk2 (Z k) b r) := by
  refine congrArg (fun X => fderiv ℝ M.S (D.Ω k t') X) ?_
  ext i j
  rw [of_apply, gateDir_single_mk hΔ, Matrix.add_apply, diffLogits_apply_dk2, sumLogits_dk2,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply, rowLogits_apply_mk, smul_eq_mul]
  rfl

/-- Helper: the numbers `Θ'_i(u) = (û φ̄̇^post + β̇^post)_i` of a layer at the token `t`. -/
private noncomputable def postSum_dk2 (t : T) (εg : ℝ) (z : GateIn n d) (u : Matrix T d ℝ)
    (i : Fin n) : ℝ :=
  (Skips.rmsNorm εg u * blockSum z.2.1.1) t i + z.2.1.2.1 i

/-- Helper: the change of the output of the layer `m` at the token `t`, where every layer reads its
first stream and no earlier layer writes. -/
private noncomputable def firstOut_dk2 (M : MixMap n) (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k))
    (ε : Fin (L + 1) → ℝ) (εg : Fin L → ℝ) (φ : Fin L → Matrix d (Fin n × Fin n) ℝ)
    (wd : LayerWts κ) (Z : Fin L → GateIn n d) (i₀ : Fin n) (m : Fin L) (u : Matrix T d ℝ)
    (y : ∀ t', (F m).Y t') : d → ℝ :=
  (dat_dk2 F ε εg φ u (fun _ _ => Pi.single i₀ 1) 0 (Function.update 0 m y)).outMove M.S (.rms ε)
    εg u (wd, Z) m t

/-- Helper: the output of a layer that reads the first stream. -/
private theorem out_first_dk2 (i₀ : Fin n) (m : Fin L) (u : Matrix T d ℝ)
    (b : Fin L → T → Fin n → ℝ) (w : ∀ k t', (F k).Y t') :
    (dat_dk2 F ε εg φ u (fun _ _ => Pi.single i₀ 1) b w).o m
      = (F m).o ((Normalization.rms (ε m.castSucc)).map u, w m) :=
  congrArg (fun v => (F m).o ((Normalization.rms (ε m.castSucc)).map v, w m))
    (scaleRows_one_mk (α := fun _ => ∑ i, (Pi.single i₀ 1 : Fin n → ℝ) i)
      (fun _ => sum_single_mk _ _) u)

/-- **The claim `I(k + 1)` with `b_k = 0` where only the layer `m = k - 1` writes,** with the
numbers `β`: a polynomial of degree two in `β`. -/
private theorem mix_eq_dk2 (hn : 1 ≤ n) {k m : Fin L} (hmk : (m : ℕ) + 1 = k)
    (h : RowZero_dk2 M C F ε εg φ wd Z k.succ) (u : Matrix T d ℝ) (y : ∀ t', (F m).Y t')
    {c : Fin n → ℝ} (hc : c ∈ C) (β : Fin n → ℝ) :
    (∑ i, row_dk2 M εg φ c k.castSucc (u t) i * β i)
        • firstOut_dk2 M F ε εg φ wd Z ⟨0, hn⟩ m u y
      + (∑ i, row_dk2 M εg φ c k.castSucc (u t) i
            * (β i * (1 - β i / 2) * postSum_dk2 t (εg m) (Z m) u i)
          + dMix_dk2 M (row_dk2 M εg φ c k.succ (u t)) β (rowLogits (εg k) (φ k) (u t))
            (sumLogits_dk2 (εg k) (Z k) (u t) + rmsFactor (εg k) u t • diffLogits_dk2 (Z k) β
              ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t)))
        • (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t = 0 := by
  let a : Fin L → T → Fin n → ℝ := fun _ _ => Pi.single ⟨0, hn⟩ 1
  let b : Fin L → T → Fin n → ℝ := Function.update 0 m fun _ => β
  let w : ∀ k t', (F k).Y t' := Function.update 0 m y
  have hb : ∀ j : Fin L, (j : ℕ) < m → b j = 0 := fun j hj =>
    Function.update_of_ne (Fin.ne_of_lt (Fin.lt_def.2 hj)) _ _
  have hbm : (dat_dk2 F ε εg φ u a b w).b m = fun _ => β := Function.update_self _ _ _
  have ho : (dat_dk2 F ε εg φ u a b w).o m
      = (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) := by
    have e : w m = y := Function.update_self _ _ _
    rw [out_first_dk2, e]
  have h1 := layer_zero_dk2 h u a b w hc t
  -- the second term, `(s' Ȧ_k) Δ_k`
  have h2 : ∀ i, (dat_dk2 F ε εg φ u a b w).state M.S k.castSucc i t
      = β i • (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t := fun i => by
    rw [state_row_single_dk2 M.S _ hmk (fun j hj => congrFun (hb j hj) t), ho, hbm]
  have h3 : ∑ i, (row_dk2 M εg φ c k.succ (u t)
        ᵥ* (dat_dk2 F ε εg φ u a b w).mixMove M.S εg u Z k t) i
        • (dat_dk2 F ε εg φ u a b w).state M.S k.castSucc i t
      = dMix_dk2 M (row_dk2 M εg φ c k.succ (u t)) β (rowLogits (εg k) (φ k) (u t))
          (sumLogits_dk2 (εg k) (Z k) (u t) + rmsFactor (εg k) u t • diffLogits_dk2 (Z k) β
            ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t))
        • (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t := by
    rw [mixMove_single_dk2 h2]
    simp only [h2]
    exact sum_vecMul_smul_dk2 _ _ _ _
  -- the first term, `s Γ_k`
  have e : k.castSucc = m.succ := Fin.ext (by rw [Fin.val_castSucc, Fin.val_succ]; exact hmk.symm)
  have h4 : ∀ i, (dat_dk2 F ε εg φ u a b w).state M.S m.castSucc i t = 0 :=
    state_row_zero_dk2 M.S _ m.castSucc fun j hj => congrFun (hb j hj) t
  have h5 : ∀ i, (dat_dk2 F ε εg φ u a b w).stateMove M.S (.rms ε) εg u (wd, Z) m.castSucc i t
      = 0 := stateMove_row_zero_dk2 M.S _ m.castSucc fun j hj => congrFun (hb j hj) t
  have h6 : (dat_dk2 F ε εg φ u a b w).outMove M.S (.rms ε) εg u (wd, Z) m t
      = firstOut_dk2 M F ε εg φ wd Z ⟨0, hn⟩ m u y :=
    congrFun (outMove_congr_dk2 M.S (dat_dk2 F ε εg φ u a b w) (dat_dk2 F ε εg φ u a 0 w) m rfl rfl
      rfl fun j hj => ⟨hb j hj, rfl, rfl⟩) t
  have h7 : ∑ i, row_dk2 M εg φ c k.castSucc (u t) i
        • (dat_dk2 F ε εg φ u a b w).stateMove M.S (.rms ε) εg u (wd, Z) k.castSucc i t
      = (∑ i, row_dk2 M εg φ c k.castSucc (u t) i * β i)
          • firstOut_dk2 M F ε εg φ wd Z ⟨0, hn⟩ m u y
        + (∑ i, row_dk2 M εg φ c k.castSucc (u t) i
            * (β i * (1 - β i / 2) * postSum_dk2 t (εg m) (Z m) u i))
          • (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t := by
    rw [e, sum_stateMove_dk2, h6, ho]
    simp only [h4, h5, smul_zero, Finset.sum_const_zero, zero_add, FirstOrder.writeMove, hbm,
      gateDir_zero_mk h4]
    rfl
  rw [h3, h7, add_assoc, ← add_smul] at h1
  exact h1

/-- Helper: **the parts of degree one and two in `β`** of `mix_eq_dk2`: compare `β` and `-β`. -/
private theorem mix_parts_dk2 (hn : 1 ≤ n) {k m : Fin L} (hmk : (m : ℕ) + 1 = k)
    (h : RowZero_dk2 M C F ε εg φ wd Z k.succ) (u : Matrix T d ℝ) (y : ∀ t', (F m).Y t')
    {c : Fin n → ℝ} (hc : c ∈ C) (β : Fin n → ℝ) :
    (∑ i, row_dk2 M εg φ c k.castSucc (u t) i * β i)
          • firstOut_dk2 M F ε εg φ wd Z ⟨0, hn⟩ m u y
        + (∑ i, row_dk2 M εg φ c k.castSucc (u t) i * (β i * postSum_dk2 t (εg m) (Z m) u i)
          + dMix_dk2 M (row_dk2 M εg φ c k.succ (u t)) β (rowLogits (εg k) (φ k) (u t))
            (sumLogits_dk2 (εg k) (Z k) (u t)))
          • (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t = 0
      ∧ (rmsFactor (εg k) u t
            * dMix_dk2 M (row_dk2 M εg φ c k.succ (u t)) β (rowLogits (εg k) (φ k) (u t))
              (diffLogits_dk2 (Z k) β ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t))
          - ∑ i, row_dk2 M εg φ c k.castSucc (u t) i
            * (β i ^ 2 / 2 * postSum_dk2 t (εg m) (Z m) u i))
          • (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t = 0 := by
  have h1 := mix_eq_dk2 hn hmk h u y hc β
  have h2 := mix_eq_dk2 hn hmk h u y hc (-β)
  have h3 : ∀ r, diffLogits_dk2 (Z k) (-β) r = -diffLogits_dk2 (Z k) β r := fun r => by
    simp only [diffLogits_apply_dk2, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  have h4 : ∀ (s p : Fin n → ℝ), ∑ i, s i * (β i * (1 - β i / 2) * p i)
      = ∑ i, s i * (β i * p i) - ∑ i, s i * (β i ^ 2 / 2 * p i) := fun s p => by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∀ (s p : Fin n → ℝ), ∑ i, s i * ((-β) i * (1 - (-β) i / 2) * p i)
      = -∑ i, s i * (β i * p i) - ∑ i, s i * (β i ^ 2 / 2 * p i) := fun s p => by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply]; ring
  have h6 : ∀ s : Fin n → ℝ, ∑ i, s i * (-β) i = -∑ i, s i * β i := fun s => by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  rw [h4, map_add, map_smul, smul_eq_mul] at h1
  rw [h5, h6, h3, dMix_neg_dk2, map_add, map_smul, map_neg, smul_eq_mul] at h2
  constructor
  · funext j
    have e1 := congrFun h1 j
    have e2 := congrFun h2 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 ⊢
    linear_combination (1 / 2) * e1 - (1 / 2) * e2
  · funext j
    have e1 := congrFun h1 j
    have e2 := congrFun h2 j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 ⊢
    linear_combination (1 / 2) * e1 + (1 / 2) * e2

omit [DecidableEq T] in
/-- Helper: the row `c A_L ⋯ A_{p+1}` is analytic in the state. -/
private theorem analytic_row_dk2 (M : MixMap n) (hεg : ∀ ℓ, 0 < εg ℓ)
    (φ : Fin L → Matrix d (Fin n × Fin n) ℝ) (c : Fin n → ℝ) (p : Fin (L + 1)) (t : T) (i : Fin n) :
    AnalyticOnNhd ℝ (fun u : Matrix T d ℝ => row_dk2 M εg φ c p (u t) i) Set.univ :=
  analytic_tailRow_dk2 M (Ω := fun j (u : Matrix T d ℝ) => rowLogits (εg j) (φ j) (u t))
    (fun j => analytic_rowLogits_dk2 (hεg j) (φ j) t) c p i

omit [DecidableEq T] in
/-- Helper: the numbers `Θ'_i(u)` are analytic in the state. -/
private theorem analytic_postSum_dk2 {εg : ℝ} (hεg : 0 < εg) (z : GateIn n d) (t : T) (i : Fin n) :
    AnalyticOnNhd ℝ (fun u : Matrix T d ℝ => postSum_dk2 t εg z u i) Set.univ :=
  analytic_gate_mk hεg _ _ t i

/-- **The part of degree two, divided by the output:** the factor of the output is continuous, and
the output is an analytic function that is not zero everywhere. -/
private theorem mix_quad_dk2 [Nonempty d] (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    {k m : Fin L} (hmk : (m : ℕ) + 1 = k) (h : RowZero_dk2 M C F ε εg φ wd Z k.succ)
    {c : Fin n → ℝ} (hc : c ∈ C) (β : Fin n → ℝ) (u : Matrix T d ℝ) (y : ∀ t', (F m).Y t') :
    rmsFactor (εg k) u t
        * dMix_dk2 M (row_dk2 M εg φ c k.succ (u t)) β (rowLogits (εg k) (φ k) (u t))
          (diffLogits_dk2 (Z k) β ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t))
      - ∑ i, row_dk2 M εg φ c k.castSucc (u t) i
        * (β i ^ 2 / 2 * postSum_dk2 t (εg m) (Z m) u i) = 0 := by
  refine gate_zero_joint_dk2 (F m) (hε m.castSucc)
    (c := fun x => rmsFactor (εg k) x.1 t
        * dMix_dk2 M (row_dk2 M εg φ c k.succ (x.1 t)) β (rowLogits (εg k) (φ k) (x.1 t))
          (diffLogits_dk2 (Z k) β ((F m).o ((Normalization.rms (ε m.castSucc)).map x.1, x.2) t))
      - ∑ i, row_dk2 M εg φ c k.castSucc (x.1 t) i
        * (β i ^ 2 / 2 * postSum_dk2 t (εg m) (Z m) x.1 i)) ?_
    (fun u y => (mix_parts_dk2 hn hmk h u y hc β).2) (u, y)
  have h1 : Continuous fun x : Matrix T d ℝ × (∀ t', (F m).Y t') => rmsFactor (εg k) x.1 t :=
    (continuous_rmsFactor_dk2 (hεg k) t).comp continuous_fst
  have h2 : Continuous fun x : Matrix T d ℝ × (∀ t', (F m).Y t') =>
      dMix_dk2 M (row_dk2 M εg φ c k.succ (x.1 t)) β (rowLogits (εg k) (φ k) (x.1 t))
        (diffLogits_dk2 (Z k) β ((F m).o ((Normalization.rms (ε m.castSucc)).map x.1, x.2) t)) :=
    continuous_mk (analytic_dMix_dk2 M
      (fun i x _ => (analytic_row_dk2 M hεg φ c k.succ t i x.1 (Set.mem_univ _)).comp_of_eq
        analyticAt_fst rfl) β
      (fun x _ => (analytic_rowLogits_dk2 (hεg k) (φ k) t x.1 (Set.mem_univ _)).comp_of_eq
        analyticAt_fst rfl)
      (analyticOnNhd_linear_mk _ (analytic_out_mk (F m) (hε m.castSucc))))
  have h3 : ∀ i, Continuous fun x : Matrix T d ℝ × (∀ t', (F m).Y t') =>
      row_dk2 M εg φ c k.castSucc (x.1 t) i
        * (β i ^ 2 / 2 * postSum_dk2 t (εg m) (Z m) x.1 i) := fun i =>
    ((continuous_mk (analytic_row_dk2 M hεg φ c k.castSucc t i)).comp continuous_fst).mul
      (continuous_const.mul
        ((continuous_mk (analytic_postSum_dk2 (hεg m) (Z m) t i)).comp continuous_fst))
  exact (h1.mul h2).sub (continuous_finsetSum _ fun i _ => h3 i)

/-- **The part of degree two, (K2):** it is a constant plus a linear function of the output, and at
a fixed row `u_t` the differences of the outputs span `ℝ^d`. So the linear function vanishes. -/
private theorem mix_K2_dk2 [Nonempty d] (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    {k m : Fin L} (hmk : (m : ℕ) + 1 = k) (h : RowZero_dk2 M C F ε εg φ wd Z k.succ)
    {c : Fin n → ℝ} (hc : c ∈ C) (β : Fin n → ℝ) (r : d → ℝ) (u : Matrix T d ℝ) :
    dMix_dk2 M (row_dk2 M εg φ c k.succ (u t)) β (rowLogits (εg k) (φ k) (u t))
      (diffLogits_dk2 (Z k) β r) = 0 := by
  obtain ⟨u₁, hu₁⟩ := exists_g_mk (F m) (hε m.castSucc)
  refine eq_zero_of_ne_zero_mk (analytic_dMix_dk2 M
      (fun i => analytic_row_dk2 M hεg φ c k.succ t i) β
      (analytic_rowLogits_dk2 (hεg k) (φ k) t) analyticOnNhd_const)
    ((continuous_mk (F m).analytic_g).comp (continuous_mk (analytic_N_mk (hε m.castSucc)))) hu₁
    (fun u₀ hu₀ => ?_) u
  refine reach_diff_dk2 (F m) (hε m.castSucc) (dMix_dk2 M (row_dk2 M εg φ c k.succ (u₀ t)) β
    (rowLogits (εg k) (φ k) (u₀ t)) ∘ₗ diffLogits_dk2 (Z k) β) hu₀ (fun u hu w w' => ?_) r
  have h1 := mix_quad_dk2 hε hεg hn hmk h hc β u w
  have h2 := mix_quad_dk2 hε hεg hn hmk h hc β u w'
  rw [hu] at h1 h2
  have h3 : rmsFactor (εg k) u t ≠ 0 := (inv_sqrt_pos_mk (hεg k) (u t)).ne'
  exact mul_left_cancel₀ h3 (by linear_combination h1 - h2)

/-- **The write gates of the layer `m = k - 1`,** from the part of degree two: `Θ'(u) = 0`. -/
private theorem postSum_zero_dk2 [Nonempty d] (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    (hn : 1 ≤ n) (hC : (1 : Fin n → ℝ) ∈ C) {k m : Fin L} (hmk : (m : ℕ) + 1 = k)
    (h : RowZero_dk2 M C F ε εg φ wd Z k.succ) (u : Matrix T d ℝ) (i : Fin n) :
    postSum_dk2 t (εg m) (Z m) u i = 0 := by
  have h1 := mix_quad_dk2 hε hεg hn hmk h hC (Pi.single i 1) u 0
  rw [mix_K2_dk2 hε hεg hn hmk h hC, mul_zero, zero_sub, neg_eq_zero,
    sum_mul_single_dk2 _ i (fun m hm => by
      rw [Pi.single_eq_of_ne hm, zero_pow two_ne_zero, zero_div, zero_mul]),
    Pi.single_eq_same, ← mul_assoc] at h1
  exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero
    (tailRow_pos_dk2 hn (fun j => M.pos _) k.castSucc i).ne' (by norm_num))

/-- **The part of degree one, (K1):** at `β = 𝟏` the mixing does not contribute, so the output of
the layer `m = k - 1` does not move; what is left is `(s' DS(Ω_k)[X(u)] β) o = 0`. -/
private theorem mix_K1_dk2 [Nonempty d] (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (hC : (1 : Fin n → ℝ) ∈ C) {k m : Fin L} (hmk : (m : ℕ) + 1 = k)
    (h : RowZero_dk2 M C F ε εg φ wd Z k.succ) {c : Fin n → ℝ} (hc : c ∈ C) (β : Fin n → ℝ)
    (u : Matrix T d ℝ) :
    dMix_dk2 M (row_dk2 M εg φ c k.succ (u t)) β (rowLogits (εg k) (φ k) (u t))
      (sumLogits_dk2 (εg k) (Z k) (u t)) = 0 := by
  have h1 : ∀ {c : Fin n → ℝ}, c ∈ C → ∀ β u y,
      (∑ i, row_dk2 M εg φ c k.castSucc (u t) i * β i)
          • firstOut_dk2 M F ε εg φ wd Z ⟨0, hn⟩ m u y
        + dMix_dk2 M (row_dk2 M εg φ c k.succ (u t)) β (rowLogits (εg k) (φ k) (u t))
            (sumLogits_dk2 (εg k) (Z k) (u t))
          • (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t = 0 := by
    intro c hc β u y
    have h2 := (mix_parts_dk2 hn hmk h u y hc β).1
    simpa only [postSum_zero_dk2 hε hεg hn hC hmk h, mul_zero, Finset.sum_const_zero, zero_add]
      using h2
  -- `β = 𝟏` and `c = 𝟏^⊤`
  have h2 : ∀ u y, firstOut_dk2 M F ε εg φ wd Z ⟨0, hn⟩ m u y = 0 := by
    intro u y
    have h3 := h1 hC 1 u y
    rw [dMix_one_dk2, zero_smul, add_zero] at h3
    refine (smul_eq_zero.1 h3).resolve_left (Finset.sum_pos (fun i _ => ?_)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩).ne'
    rw [Pi.one_apply, mul_one]
    exact tailRow_pos_dk2 hn (fun j => M.pos _) k.castSucc i
  refine gate_zero_mk (F m) (hε m.castSucc) (c := fun u => dMix_dk2 M
      (row_dk2 M εg φ c k.succ (u t)) β (rowLogits (εg k) (φ k) (u t))
      (sumLogits_dk2 (εg k) (Z k) (u t))) (continuous_mk (analytic_dMix_dk2 M
      (fun i => analytic_row_dk2 M hεg φ c k.succ t i) β
      (analytic_rowLogits_dk2 (hεg k) (φ k) t) fun u hu =>
        (analytic_rowLogits_dk2 (hεg k) _ t u hu).fun_add analyticAt_const)) (fun u y => ?_) u
  have h3 := h1 hc β u y
  rwa [h2, smul_zero, zero_add] at h3

/-- **The mixing in the layer `k ≥ 1`:** `φ̇^res = 0` and `β̇^res = 0`, since the mixing sees all
logits but the redundant ones. -/
private theorem mixing_dk2 [Nonempty d] (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (hC : (1 : Fin n → ℝ) ∈ C) (hφ : M.Detects C εg φ) {k m : Fin L} (hmk : (m : ℕ) + 1 = k)
    (h : RowZero_dk2 M C F ε εg φ wd Z k.succ)
    (h1 : ∀ p, M.center (logitRow (Z k).2.2.1 p) = logitRow (Z k).2.2.1 p)
    (h2 : M.center (Z k).2.2.2.1 = (Z k).2.2.2.1) : (Z k).2.2.1 = 0 ∧ (Z k).2.2.2.1 = 0 := by
  have hk : 0 < (k : ℕ) := by omega
  -- the block sum and the bias
  obtain ⟨h3, h4⟩ := hφ.linear k hk (blockSum (Z k).2.2.1) (Z k).2.2.2.1 fun r c hc => by
    refine funext fun j => ?_
    have h5 := mix_K1_dk2 hε hεg hn hC hmk h hc (Pi.single j 1) (rowEmb_mk t r)
    rw [rowEmb_self_mk] at h5
    have h6 : row_dk2 M εg φ c k.succ r ⬝ᵥ (fderiv ℝ M.S (rowLogits (εg k) (φ k) r)
      (sumLogits_dk2 (εg k) (Z k) r) *ᵥ Pi.single j 1) = 0 := h5
    rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at h6
    exact h6
  have hsum : blockSum (Z k).2.2.1 = 0 := by
    refine funext fun j => funext fun e => ?_
    have h5 := (center_blockSum_dk2 M h1 j).symm.trans (h3 j)
    exact congrFun (congrFun h5 e.1) e.2
  -- the block differences
  have hdiff : blockDiff (Z k).2.2.1 = 0 := by
    have h5 : ∀ i r, rowLogits_mk (block_mk (blockDiff (Z k).2.2.1) i) r = 0 := by
      intro i r
      have h6 := hφ.quadratic k hk
        (fun i => rowLogits_mk (block_mk (blockDiff (Z k).2.2.1) i) r) (fun r₀ c hc b => by
          have h7 := mix_K2_dk2 hε hεg hn hmk h hc b r (rowEmb_mk t r₀)
          rw [rowEmb_self_mk, diffLogits_apply_dk2] at h7
          exact h7) i
      rw [← h6]
      exact (center_rowLogits_dk2 M (fun j => center_blockDiff_dk2 M h1 (i, j)) r).symm
    ext p e
    exact congrFun (congrFun (eq_zero_of_rowLogits_mk (h5 p.1)) p.2) e
  exact ⟨eq_zero_of_blocks_mk hsum hdiff, h2.symm.trans h4⟩

omit [Fintype T] [DecidableEq T] in
/-- Helper: the mixing matrix of a layer does not move if `φ̇^res = 0` and `β̇^res = 0`. -/
private theorem mixMove_zero_dk2 (D : FirstOrder κ n) (u : Matrix T d ℝ) {k : Fin L}
    (h1 : (Z k).2.2.1 = 0) (h2 : (Z k).2.2.2.1 = 0) (t' : T) :
    D.mixMove M.S εg u Z k t' = 0 := by
  have h3 : (Matrix.of fun r m => FirstOrder.gateDir (εg k) u (D.state M.S k.castSucc) (Z k).2.2.1
      (fun e => (Z k).2.2.2.1 e.1 e.2) t' (r, m) : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    have h4 := FirstOrder.gateDir_smul 0 (εg k) u (D.state M.S k.castSucc)
      (0 : Matrix (Fin n × d) (Fin n × Fin n) ℝ) 0
    rw [zero_smul, zero_smul, zero_smul] at h4
    rw [h1, h2]
    ext r m
    exact congrFun (congrFun h4 t') (r, m)
  rw [FirstOrder.mixMove, h3, map_zero]

/-- **The claim `I(p)` for all states `p`,** and `φ̇^res = 0`, `β̇^res = 0` in every layer. -/
private theorem rowZero_dk2 (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (hC : (1 : Fin n → ℝ) ∈ C) (hφ : M.Detects C εg φ) (hZ : ∀ k, Z k ∈ leftGateDirs M d k)
    (h : RowZero_dk2 M C F ε εg φ wd Z (Fin.last L)) (p : Fin (L + 1)) :
    RowZero_dk2 M C F ε εg φ wd Z p
      ∧ ∀ k : Fin L, p ≤ k.castSucc → (Z k).2.2.1 = 0 ∧ (Z k).2.2.2.1 = 0 := by
  induction p using Fin.reverseInduction with
  | last => exact ⟨h, fun k hk => absurd (Fin.castSucc_lt_last k) (not_lt.2 hk)⟩
  | cast k ih =>
    obtain ⟨ih, ih'⟩ := ih
    have : Nonempty d := by
      by_contra hd
      exact (F k).B_ne_zero (funext fun j => absurd ⟨j⟩ hd)
    obtain ⟨-, h0, h1, h2⟩ := hZ k
    have h3 : (Z k).2.2.1 = 0 ∧ (Z k).2.2.2.1 = 0 := by
      by_cases hk : (k : ℕ) = 0
      · exact ⟨(h0 hk).2.2.1, (h0 hk).2.2.2⟩
      · have hmk : ((⟨k - 1, by omega⟩ : Fin L) : ℕ) + 1 = k := by
          show (k : ℕ) - 1 + 1 = k
          omega
        exact mixing_dk2 hε hεg hn hC hφ hmk ih h1 h2
    refine ⟨fun u a b w c hc t' => ?_, fun j hj => ?_⟩
    · have h4 := layer_zero_dk2 ih u a b w hc t'
      rw [mixMove_zero_dk2 _ u h3.1 h3.2, Matrix.vecMul_zero] at h4
      simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] using h4
    · by_cases e : j = k
      · rw [e]
        exact h3
      · refine ih' j (Fin.le_def.2 ?_)
        have h5 : (k : ℕ) ≤ j := Fin.le_def.1 hj
        have h6 : (k : ℕ) ≠ j := fun e' => e (Fin.ext e'.symm)
        rw [Fin.val_succ, Fin.val_castSucc]
        omega

/-! ### The weights of the layers, and what a layer sees -/

omit [Fintype T] [DecidableEq T] in
/-- Helper: the change of what a layer reads at a token at which it reads one stream, with the
gate `s`. -/
private theorem sum_readMove_dk2 (D : FirstOrder κ n) (u : Matrix T d ℝ) (k : Fin L) {t' : T}
    {i : Fin n} {s : ℝ} (ha : D.a k t' = Pi.single i s) :
    ∑ m, D.readMove M.S εg u Z k t' m = s * (1 - s)
      * FirstOrder.gateDir (εg k) u (D.state M.S k.castSucc) (Z k).1.1 (Z k).1.2.1 t' i := by
  rw [Finset.sum_eq_single i (fun m _ hm => by
      rw [FirstOrder.readMove, ha, Pi.single_eq_of_ne hm, zero_mul, zero_mul])
    (fun hi => absurd (Finset.mem_univ i) hi), FirstOrder.readMove, ha, Pi.single_eq_same]

/-- **The change of the output of a layer at free numbers** vanishes: the equation `ȯ_k = 0` in the
terms of the layer. -/
private theorem out_eq_dk2 (hn : 1 ≤ n) (hC : (1 : Fin n → ℝ) ∈ C) {k : Fin L}
    (h : RowZero_dk2 M C F ε εg φ wd Z k.succ) (u : Matrix T d ℝ) (a b : Fin L → T → Fin n → ℝ)
    (w : ∀ k t', (F k).Y t') :
    ((F k).P₀ (layerInput (.rms (ε k.castSucc)) (a k) u, w k)
        + (F k).P₁ (layerInput (.rms (ε k.castSucc)) (a k) u, w k)) (wd k)
      + ((F k).V₀ (layerInput (.rms (ε k.castSucc)) (a k) u, w k)
        + (F k).V₁ (layerInput (.rms (ε k.castSucc)) (a k) u, w k))
        (dN_mk (ε k.castSucc) (scaleRows (fun t' => ∑ i, a k t' i) u) (scaleRows (fun t' =>
          ∑ i, (dat_dk2 F ε εg φ u a b w).readMove M.S εg u Z k t' i) u)) = 0 := by
  have h1 : ((F k).P₀ (layerInput (.rms (ε k.castSucc)) (a k) u, w k)
        + (1 : ℝ) • (F k).P₁ (layerInput (.rms (ε k.castSucc)) (a k) u, w k)) (wd k)
      + ((F k).V₀ (layerInput (.rms (ε k.castSucc)) (a k) u, w k)
        + (1 : ℝ) • (F k).V₁ (layerInput (.rms (ε k.castSucc)) (a k) u, w k))
        (dN_mk (ε k.castSucc) (scaleRows (fun t' => ∑ i, a k t' i) u) (scaleRows (fun t' =>
          ∑ i, (dat_dk2 F ε εg φ u a b w).readMove M.S εg u Z k t' i) u)) = 0 :=
    outMove_eq_zero_dk2 hn hC h u a b w
  rwa [one_smul, one_smul] at h1

/-- **The weights do not move the layers:** take `a_k = ι_1` at every token; then
`𝓛̇_k(N(u); w) = 0`, and the values `N(u)` form an open set. -/
private theorem weights_dk2 (hε : ∀ ℓ, 0 < ε ℓ) (hn : 1 ≤ n) (hC : (1 : Fin n → ℝ) ∈ C) {k : Fin L}
    (h : RowZero_dk2 M C F ε εg φ wd Z k.succ) (v : Matrix T d ℝ) (y : ∀ t', (F k).Y t') :
    ((F k).P₀ (v, y) + (F k).P₁ (v, y)) (wd k) = 0 := by
  refine eq_zero_of_N_mk (hε k.castSucc) (analytic_weights_mk (F k) (wd k) y) (fun u => ?_) v
  let a : Fin L → T → Fin n → ℝ := fun _ _ => Pi.single ⟨0, hn⟩ 1
  let w : ∀ k t', (F k).Y t' := Function.update 0 k y
  have h1 := out_eq_dk2 hn hC h u a 0 w
  have h2 : scaleRows (fun t' =>
      ∑ i, (dat_dk2 F ε εg φ u a 0 w).readMove M.S εg u Z k t' i) u = 0 := funext fun t' => by
    show (∑ i, (dat_dk2 F ε εg φ u a 0 w).readMove M.S εg u Z k t' i) • u t' = 0
    rw [sum_readMove_dk2 _ u k (i := ⟨0, hn⟩) (s := 1) rfl, sub_self, mul_zero, zero_mul,
      zero_smul]
  have h3 : layerInput (.rms (ε k.castSucc)) (a k) u = (Normalization.rms (ε k.castSucc)).map u :=
    congrArg (fun v => (Normalization.rms (ε k.castSucc)).map v)
      (scaleRows_one_mk (α := fun t' => ∑ i, a k t' i) (fun _ => sum_single_mk _ _) u)
  have h4 : w k = y := Function.update_self _ _ _
  rwa [h2, map_zero, map_zero, add_zero, h3, h4] at h1

/-- **What the layer `k` sees through one stream:** let it read `s ι_i` at the token `t` and `ι_1`
at the others. Then only the row `s (1 - s) θ_i u_t` of what it reads moves, and
`(DN(ā_k u)[s (1 - s) θ_i u])_t B_k = 0` if the input is not exceptional. -/
private theorem sees_row_dk2 (hε : ∀ ℓ, 0 < ε ℓ) (hn : 1 ≤ n) (hC : (1 : Fin n → ℝ) ∈ C) {k : Fin L}
    (h : RowZero_dk2 M C F ε εg φ wd Z k.succ) (u : Matrix T d ℝ)
    {a b : Fin L → T → Fin n → ℝ} (w : ∀ k t', (F k).Y t') {i : Fin n} {s : ℝ}
    (ha : a k = readAt_mk t ⟨0, hn⟩ i s)
    (hg : (F k).g ((Normalization.rms (ε k.castSucc)).map
      (scaleRows (fun t' => if t' = t then s else 1) u)) ≠ 0) :
    dN_mk (ε k.castSucc) (scaleRows (fun t' => if t' = t then s else 1) u) (rowEmb_mk t
      ((s * (1 - s) * FirstOrder.gateDir (εg k) u
          ((dat_dk2 F ε εg φ u a b w).state M.S k.castSucc) (Z k).1.1 (Z k).1.2.1 t i) • u t)) t
        ᵥ* (F k).B = 0 := by
  have hs : (fun t' => ∑ i, a k t' i) = fun t' => if t' = t then s else 1 := funext fun t' => by
    rw [ha, sum_readAt_mk]
  -- only the row `t` of what the layer reads moves
  have hp : scaleRows (fun t' =>
        ∑ i, (dat_dk2 F ε εg φ u a b w).readMove M.S εg u Z k t' i) u
      = rowEmb_mk t ((s * (1 - s) * FirstOrder.gateDir (εg k) u
          ((dat_dk2 F ε εg φ u a b w).state M.S k.castSucc) (Z k).1.1 (Z k).1.2.1 t i) • u t) := by
    refine funext fun t' => ?_
    show (∑ i, (dat_dk2 F ε εg φ u a b w).readMove M.S εg u Z k t' i) • u t' = _
    by_cases ht' : t' = t
    · have e : (dat_dk2 F ε εg φ u a b w).a k t = Pi.single i s := by
        show a k t = _
        rw [ha]
        exact ite_eq_left rfl
      rw [ht', rowEmb_self_mk, sum_readMove_dk2 _ u k e]
    · have e : (dat_dk2 F ε εg φ u a b w).a k t' = Pi.single ⟨0, hn⟩ 1 := by
        show a k t' = _
        rw [ha]
        exact ite_eq_right ht'
      rw [rowEmb_ne_mk ht', sum_readMove_dk2 _ u k e, sub_self, mul_zero, zero_mul, zero_smul]
  -- the derivative along this direction vanishes at all numbers of the layer
  have h1 : ∀ y : ∀ t', (F k).Y t', ((F k).V₀ (layerInput (.rms (ε k.castSucc)) (a k) u, y)
      + (F k).V₁ (layerInput (.rms (ε k.castSucc)) (a k) u, y))
        (dN_mk (ε k.castSucc) (scaleRows (fun t' => ∑ i, a k t' i) u) (scaleRows (fun t' =>
          ∑ i, (dat_dk2 F ε εg φ u a b w).readMove M.S εg u Z k t' i) u)) = 0 := by
    intro y
    have h2 := out_eq_dk2 hn hC h u a b (Function.update w k y)
    have h3 : (dat_dk2 F ε εg φ u a b (Function.update w k y)).readMove M.S εg u Z k
        = (dat_dk2 F ε εg φ u a b w).readMove M.S εg u Z k := by
      have h4 : (dat_dk2 F ε εg φ u a b (Function.update w k y)).state M.S k.castSucc
          = (dat_dk2 F ε εg φ u a b w).state M.S k.castSucc :=
        state_congr_dk2 M.S _ _ k.castSucc fun j hj => ⟨rfl, rfl, by
          show (F j).o (layerInput (.rms (ε j.castSucc)) (a j) u, Function.update w k y j)
            = (F j).o (layerInput (.rms (ε j.castSucc)) (a j) u, w j)
          rw [Function.update_of_ne (Fin.ne_of_lt (Fin.lt_def.2 hj))]⟩
      refine funext fun t' => funext fun i => ?_
      rw [FirstOrder.readMove, FirstOrder.readMove, h4]
      rfl
    rwa [weights_dk2 hε hn hC h, zero_add, Function.update_self, h3] at h2
  rw [hp, hs] at h1
  refine (F k).sees _ hg _ (fun t' ht' => dN_row_zero_mk (hε k.castSucc) (rowEmb_ne_mk ht' _))
    fun y y' => ?_
  have e : layerInput (.rms (ε k.castSucc)) (a k) u = (Normalization.rms (ε k.castSucc)).map
      (scaleRows (fun t' => if t' = t then s else 1) u) :=
    congrArg (fun α => (Normalization.rms (ε k.castSucc)).map (scaleRows α u)) hs
  rw [e] at h1
  exact congrFun ((h1 y).trans (h1 y').symm) t

/-- **The read gates of the layer `k`:** at `a_k = 2 ι_i` at the token `t`, the row that moves is
`-2 θ_i u_t`, and `DN(2 u_t)[u_t]` is a multiple of `u_t` that is not zero. So `θ_i u_t B_k = 0`. -/
private theorem read_gate_dk2 (hε : ∀ ℓ, 0 < ε ℓ) (hn : 1 ≤ n) (hC : (1 : Fin n → ℝ) ∈ C)
    {k : Fin L} (h : RowZero_dk2 M C F ε εg φ wd Z k.succ) (u : Matrix T d ℝ)
    {a b : Fin L → T → Fin n → ℝ} (w : ∀ k t', (F k).Y t') {i : Fin n}
    (ha : a k = readAt_mk t ⟨0, hn⟩ i 2)
    (hg : (F k).g ((Normalization.rms (ε k.castSucc)).map
      (scaleRows (fun t' => if t' = t then 2 else 1) u)) ≠ 0) :
    FirstOrder.gateDir (εg k) u ((dat_dk2 F ε εg φ u a b w).state M.S k.castSucc) (Z k).1.1
      (Z k).1.2.1 t i • (u t ᵥ* (F k).B) = 0 := by
  have h1 := sees_row_dk2 (b := b) hε hn hC h u w ha hg
  have h2 : scaleRows (fun t' => if t' = t then (2 : ℝ) else 1) u t = (2 : ℝ) • u t := by
    show (if t = t then (2 : ℝ) else 1) • u t = _
    rw [ite_eq_left rfl]
  obtain ⟨r, hr, h3⟩ := exists_dN_two_mk (hε k.castSucc) h2 (rowEmb_self_mk t _)
  rw [h3, Matrix.smul_vecMul, mul_smul, mul_smul] at h1
  have h4 := (smul_eq_zero.1 h1).resolve_left hr
  exact (smul_eq_zero.1 h4).resolve_left (by norm_num)

/-! ### The gates -/

/-- Helper: `Δ` before the layer `k` where every earlier layer reads its first stream, and only the
layer `m = k - 1` writes at the token `t`, to the stream `i'`. -/
private theorem state_first_dk2 {k m : Fin L} (hmk : (m : ℕ) + 1 = k) (i₀ i' : Fin n)
    (u : Matrix T d ℝ) {a b : Fin L → T → Fin n → ℝ} {w : ∀ k t', (F k).Y t'}
    {y : ∀ t', (F m).Y t'} (ha : a m = fun _ => Pi.single i₀ 1) (hw : w m = y)
    (hbm : b m t = Pi.single i' 1) (hb : ∀ j : Fin L, (j : ℕ) < m → b j t = 0) (l : Fin n) :
    (dat_dk2 F ε εg φ u a b w).state M.S k.castSucc l t = (Pi.single i' 1 : Fin n → ℝ) l
      • (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t := by
  have h1 : (dat_dk2 F ε εg φ u a b w).o m
      = (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) := by
    show (F m).o (layerInput (.rms (ε m.castSucc)) (a m) u, w m) = _
    rw [hw, ha]
    exact congrArg (fun v => (F m).o ((Normalization.rms (ε m.castSucc)).map v, y))
      (scaleRows_one_mk (α := fun _ => ∑ i, (Pi.single i₀ 1 : Fin n → ℝ) i)
        (fun _ => sum_single_mk _ _) u)
  have h2 : (dat_dk2 F ε εg φ u a b w).b m t = Pi.single i' 1 := hbm
  rw [state_row_single_dk2 M.S _ hmk hb, h1, h2]

/-- **The write gates, the block sum and the bias:** at `b_j = 0` for `j < k`,
`(û φ̄̇^post + β̇^post)_i o_k = 0`. -/
private theorem writeSum_dk2 [Nonempty d] (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (hC : (1 : Fin n → ℝ) ∈ C) {k : Fin L} (h : RowZero_dk2 M C F ε εg φ wd Z k.succ) (i : Fin n) :
    (∀ j, blockSum (Z k).2.1.1 j i = 0) ∧ (Z k).2.1.2.1 i = 0 := by
  refine coeff_zero_mk (hεg k) _ _ t i ?_
  refine gate_zero_mk (F k) (hε k.castSucc) (continuous_mk (analytic_gate_mk (hεg k) _ _ t i))
    fun u y => ?_
  let w : ∀ k t', (F k).Y t' := Function.update 0 k y
  have h1 := post_factor_dk2 hn hC h u (fun _ _ => Pi.single ⟨0, hn⟩ 1) 0 w t i
  have e : w k = y := Function.update_self _ _ _
  rw [postDir_dk2, gateDir_zero_mk (state_row_zero_dk2 M.S _ k.castSucc fun _ _ => rfl),
    out_first_dk2, e] at h1
  exact h1

/-- **The write gates, the block differences:** let only the layer `m = k - 1` write, to the stream
`i'`; then `(o_m ψ̇^post_(i'))_i o_k = 0`, and the outputs `o_m` span `ℝ^d`. -/
private theorem writeDiff_dk2 [Nonempty d] (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (hC : (1 : Fin n → ℝ) ∈ C) {k m : Fin L} (hmk : (m : ℕ) + 1 = k)
    (h : RowZero_dk2 M C F ε εg φ wd Z k.succ) : blockDiff (Z k).2.1.1 = 0 := by
  have hne : m ≠ k := fun e => by rw [e] at hmk; omega
  ext ⟨i', j⟩ i
  refine colMap_zero_mk (fun r => ?_) j
  refine reach_ker_all_mk (F m) (hε m.castSucc) (colMap_mk (blockDiff (Z k).2.1.1) i' i)
    (fun u y => ?_) r
  -- `c(u) = o_m(N(u); y)_t ψ̇^post_(i'),i` is continuous, and `c(u) o_k = 0`
  refine gate_zero_mk (F k) (hε k.castSucc) (c := fun u => colMap_mk (blockDiff (Z k).2.1.1) i' i
    ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t))
    (continuous_mk (analyticOnNhd_linear_mk _ (analytic_out_state_mk (F m) (hε m.castSucc) y)))
    (fun u y' => ?_) u
  let a : Fin L → T → Fin n → ℝ := fun _ _ => Pi.single ⟨0, hn⟩ 1
  let b : Fin L → T → Fin n → ℝ := Function.update 0 m fun _ => Pi.single i' 1
  let w : ∀ k t', (F k).Y t' := Function.update (Function.update 0 m y) k y'
  have h1 := post_factor_dk2 hn hC h u a b w t i
  have hwk : w k = y' := Function.update_self _ _ _
  have hwm : w m = y := (Function.update_of_ne hne _ _).trans (Function.update_self _ _ _)
  have hbm : b m = fun _ => Pi.single i' 1 := Function.update_self _ _ _
  have hb : ∀ j : Fin L, (j : ℕ) < m → b j = 0 := fun j hj =>
    Function.update_of_ne (Fin.ne_of_lt (Fin.lt_def.2 hj)) _ _
  have h4 := state_first_dk2 (M := M) (ε := ε) (εg := εg) (φ := φ) hmk ⟨0, hn⟩ i' u (a := a)
    (b := b) rfl hwm (congrFun hbm t) fun j hj => congrFun (hb j hj) t
  obtain ⟨h5, h6⟩ := writeSum_dk2 hε hεg hn hC h i
  rw [postDir_dk2, gateDir_stream_mk h4 h5 h6, out_first_dk2, hwk, mul_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left (inv_sqrt_pos_mk (hεg k) (u t)).ne'

omit [Fintype T] in
/-- Helper: the factors `2` at the token `t` and `1` at the others are not zero. -/
private theorem two_one_ne_dk2 (t t' : T) : (if t' = t then (2 : ℝ) else 1) ≠ 0 := by
  split_ifs
  · exact two_ne_zero
  · exact one_ne_zero

/-- **The read gates, the block sum and the bias:** at `b_j = 0` for `j < k`. -/
private theorem readSum_dk2 (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (hC : (1 : Fin n → ℝ) ∈ C) {k : Fin L} (h : RowZero_dk2 M C F ε εg φ wd Z k.succ) (i : Fin n) :
    (∀ j, blockSum (Z k).1.1 j i = 0) ∧ (Z k).1.2.1 i = 0 := by
  refine coeff_zero_mk (hεg k) _ _ t i ?_
  refine read_zero_mk (F k) (hε k.castSucc) (two_one_ne_dk2 t)
    (analytic_gate_mk (hεg k) _ _ t i) fun u hu => ?_
  have h1 := read_gate_dk2 hε hn hC h u (a := fun _ => readAt_mk t ⟨0, hn⟩ i 2) (b := 0) 0 rfl hu
  rwa [gateDir_zero_mk (state_row_zero_dk2 M.S _ k.castSucc fun _ _ => rfl)] at h1

/-- **The read gates, the block differences:** let only the layer `m = k - 1` write, to the stream
`i'`. -/
private theorem readDiff_dk2 (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (hC : (1 : Fin n → ℝ) ∈ C) {k m : Fin L} (hmk : (m : ℕ) + 1 = k)
    (h : RowZero_dk2 M C F ε εg φ wd Z k.succ) : blockDiff (Z k).1.1 = 0 := by
  have hne : m ≠ k := fun e => by rw [e] at hmk; omega
  ext ⟨i', j⟩ i
  refine colMap_zero_mk (fun r => ?_) j
  refine reach_ker_all_mk (F m) (hε m.castSucc) (colMap_mk (blockDiff (Z k).1.1) i' i)
    (fun u y => ?_) r
  -- `c(u) = o_m(N(u); y)_t ψ̇^pre_(i'),i` is analytic, and `c(u) u_t B_k = 0`
  refine read_zero_mk (F k) (hε k.castSucc) (two_one_ne_dk2 t)
    (c := fun u => colMap_mk (blockDiff (Z k).1.1) i' i
      ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t))
    (analyticOnNhd_linear_mk _ (analytic_out_state_mk (F m) (hε m.castSucc) y)) (fun u hu => ?_) u
  let a : Fin L → T → Fin n → ℝ := fun j =>
    if j = k then readAt_mk t ⟨0, hn⟩ i 2 else fun _ => Pi.single ⟨0, hn⟩ 1
  let b : Fin L → T → Fin n → ℝ := Function.update 0 m fun _ => Pi.single i' 1
  let w : ∀ k t', (F k).Y t' := Function.update 0 m y
  have h1 := read_gate_dk2 hε hn hC h u (a := a) (b := b) w (ite_eq_left rfl) hu
  have hbm : b m = fun _ => Pi.single i' 1 := Function.update_self _ _ _
  have hb : ∀ j : Fin L, (j : ℕ) < m → b j = 0 := fun j hj =>
    Function.update_of_ne (Fin.ne_of_lt (Fin.lt_def.2 hj)) _ _
  have h4 := state_first_dk2 (M := M) (ε := ε) (εg := εg) (φ := φ) hmk ⟨0, hn⟩ i' u (a := a)
    (b := b) (w := w) (ite_eq_right hne) (Function.update_self _ _ _) (congrFun hbm t)
    fun j hj => congrFun (hb j hj) t
  obtain ⟨h5, h6⟩ := readSum_dk2 hε hεg hn hC h i
  rw [gateDir_stream_mk h4 h5 h6, mul_smul] at h1
  exact (smul_eq_zero.1 h1).resolve_left (inv_sqrt_pos_mk (hεg k) (u t)).ne'

/-- **The connection parameters of a layer do not move,** given the claim after the layer and that
the mixing matrix does not move. -/
private theorem gates_zero_dk2 (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ) (hn : 1 ≤ n)
    (hC : (1 : Fin n → ℝ) ∈ C) {k : Fin L} (hZ : Z k ∈ leftGateDirs M d k)
    (h : RowZero_dk2 M C F ε εg φ wd Z k.succ) (hr : (Z k).2.2.1 = 0 ∧ (Z k).2.2.2.1 = 0) :
    Z k = 0 := by
  have : Nonempty d := by
    by_contra hd
    exact (F k).B_ne_zero (funext fun j => absurd ⟨j⟩ hd)
  obtain ⟨⟨hs1, hs2, hs3⟩, h0, -, -⟩ := hZ
  -- the block differences of the gates: by `leftGateDirs` in the first layer
  have hd : blockDiff (Z k).1.1 = 0 ∧ blockDiff (Z k).2.1.1 = 0 := by
    by_cases hk0 : (k : ℕ) = 0
    · exact ⟨(h0 hk0).1, (h0 hk0).2.1⟩
    · have hmk : ((⟨k - 1, by omega⟩ : Fin L) : ℕ) + 1 = k := by
        show (k : ℕ) - 1 + 1 = k
        omega
      exact ⟨readDiff_dk2 hε hεg hn hC hmk h, writeDiff_dk2 hε hεg hn hC hmk h⟩
  have hpre : (Z k).1.1 = 0 := eq_zero_of_blocks_mk
    (by ext j i; exact (readSum_dk2 hε hεg hn hC h i).1 j) hd.1
  have hpost : (Z k).2.1.1 = 0 := eq_zero_of_blocks_mk
    (by ext j i; exact (writeSum_dk2 hε hεg hn hC h i).1 j) hd.2
  exact Prod.ext
    (Prod.ext hpre (Prod.ext (funext fun i => (readSum_dk2 hε hεg hn hC h i).2) hs1))
    (Prod.ext (Prod.ext hpost (Prod.ext (funext fun i => (writeSum_dk2 hε hεg hn hC h i).2) hs2))
      (Prod.ext hr.1 (Prod.ext hr.2 hs3)))

end FreeLayers

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] {n L : ℕ}
  {κ : Fin L → LayerSpec T d} {q : LayerWts κ} {t : T} {e₀ : d → ℝ} {sym : Fin L → ℕ}

/-! ### The two results -/

/-- **The solutions of `c Γ_L = 0` at free numbers:** a direction `(ẇ, ζ)`, with `ζ` among the
directions of the connection parameters that are left, for which `c Γ_L` vanishes at all states, all
free numbers and all rows `c ∈ C`, has `ζ = 0`, and `𝓛̇_k(v; w) = 0` for every layer and all `v` and
`w`. -/
theorem eq_zero_of_lastMove_freeData (M : MixMap n) (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k))
    (hn : 1 ≤ n) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
    {C : Set (Fin n → ℝ)} (hC : (1 : Fin n → ℝ) ∈ C) {φ : Fin L → Matrix d (Fin n × Fin n) ℝ}
    (hφ : M.Detects C εg φ) (wd : LayerWts κ) (ζ : ∀ ℓ : Fin L, leftGateDirs M d ℓ)
    (h : ∀ u y, ∀ c ∈ C, ∑ i, c i • (freeData F (.rms ε) εg φ 1 u y).lastMove M.S (.rms ε) εg u
      (leftIncl M κ (wd, ζ)) i = 0) :
    ζ = 0 ∧ ∀ k v (y : ∀ t', (F k).Y t'), ((F k).P₀ (v, y) + (F k).P₁ (v, y)) (wd k) = 0 := by
  -- the claim `I(L)` is the hypothesis
  have hL : RowZero_dk2 M C F ε εg φ wd (fun ℓ => (ζ ℓ : GateIn n d)) (Fin.last L) := by
    intro u a b w c hc t'
    have h1 := congrArg (rowOf_mk t') (h u (fun k => ((a k, b k), w k)) c hc)
    rw [map_sum, map_zero] at h1
    simp only [map_smul] at h1
    have h2 : row_dk2 M εg φ c (Fin.last L) (u t') = c := tailRow_last _ c
    rw [h2]
    exact h1
  have hZ : ∀ k, (ζ k : GateIn n d) ∈ leftGateDirs M d k := fun k => (ζ k).2
  have hI := rowZero_dk2 hε hεg hn hC hφ hZ hL
  refine ⟨funext fun k => Subtype.ext ?_, fun k v y => weights_dk2 hε hn hC (hI k.succ).1 v y⟩
  exact gates_zero_dk2 hε hεg hn hC (hZ k) (hI k.succ).1 ((hI k.castSucc).2 k le_rfl)

/-- **The end at free gates:** if the part `Λ` of the change of `a_{L+1} h_L` vanishes at
all states, all free numbers of the layers and all numbers `c` of the gates at the end, then
`Γ_L = 0` for all of them, and the block differences `ψ̇` of the gates at the end vanish. -/
theorem eq_zero_of_endMove_freeData (M : MixMap n) (F : ∀ k, FreeForm (κ k) (q k) t e₀ (sym k))
    (hn : 1 ≤ n) (hL : 1 ≤ L) {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} {εe : ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (hεe : 0 < εe) (φ : Fin L → Matrix d (Fin n × Fin n) ℝ) (φe : Matrix d (Fin n) ℝ)
    (η : LayerWts κ × (Fin L → GateIn n d)) (ψ : Matrix (Fin n × d) (Fin n) ℝ)
    (h : ∀ u y c, (freeData F (.rms ε) εg φ 1 u y).endMove M.S (.rms ε) εg εe φe c u (η, ψ) = 0) :
    (∀ u y, (freeData F (.rms ε) εg φ 1 u y).lastMove M.S (.rms ε) εg u η = 0) ∧ ψ = 0 := by
  -- the entries of `Λ`
  have h0 : ∀ u y (c : Fin n → ℝ) t' j,
      ∑ i, c i * (freeData F (.rms ε) εg φ 1 u y).lastMove M.S (.rms ε) εg u η i t' j
        + (∑ i, c i * (1 - c i)
          * (rmsFactor εe u t'
              * (stackRows ((freeData F (.rms ε) εg φ 1 u y).state M.S (Fin.last L)) * ψ) t' i
            + (fderiv ℝ (Skips.rmsNorm εe) u ((n : ℝ)⁻¹
              • (freeData F (.rms ε) εg φ 1 u y).sumMove M.S (.rms ε) εg u η) * φe) t' i))
          * u t' j = 0 := fun u y c t' j => congrFun (congrFun (h u y fun _ => c) t') j
  -- the gates `c = ι_i`: `Γ_L` vanishes
  have h1 : ∀ u y, (freeData F (.rms ε) εg φ 1 u y).lastMove M.S (.rms ε) εg u η = 0 := by
    intro u y
    refine funext fun i => funext fun t' => funext fun j => ?_
    have h2 := h0 u y (Pi.single i 1) t' j
    rw [Finset.sum_eq_single i (fun m _ hm => by rw [Pi.single_eq_of_ne hm, zero_mul])
        (fun hi => absurd (Finset.mem_univ i) hi),
      Finset.sum_eq_single i (fun m _ hm => by rw [Pi.single_eq_of_ne hm, zero_mul, zero_mul])
        (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, sub_self, mul_zero, zero_mul,
      zero_mul, add_zero, one_mul] at h2
    exact h2
  refine ⟨h1, ?_⟩
  -- the gates `c = 2 ι_i`: `(vec(Δ_L) ψ̇)_i u = 0`
  have h2 : ∀ u y t' i j,
      (stackRows ((freeData F (.rms ε) εg φ 1 u y).state M.S (Fin.last L)) * ψ) t' i * u t' j
        = 0 := by
    intro u y t' i j
    have h3 := h0 u y (Pi.single i 2) t' j
    have h4 : (freeData F (.rms ε) εg φ 1 u y).sumMove M.S (.rms ε) εg u η = 0 := by
      rw [FirstOrder.sumMove_apply, ← FirstOrder.lastMove_apply, h1]
      exact Finset.sum_const_zero
    rw [h1, h4, smul_zero, map_zero, Matrix.zero_mul,
      Finset.sum_eq_zero (fun m _ => mul_zero _), zero_add,
      Finset.sum_eq_single i (fun m _ hm => by rw [Pi.single_eq_of_ne hm, zero_mul, zero_mul])
        (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, Matrix.zero_apply,
      add_zero] at h3
    have h5 : rmsFactor εe u t'
        * ((stackRows ((freeData F (.rms ε) εg φ 1 u y).state M.S (Fin.last L)) * ψ) t' i
          * u t' j) = 0 := by linear_combination (-1 / 2) * h3
    exact (mul_eq_zero.1 h5).resolve_left (inv_sqrt_pos_mk hεe (u t')).ne'
  -- only the last layer writes, to the stream `i'`
  let m : Fin L := ⟨L - 1, by omega⟩
  have hm : Fin.last L = m.succ := Fin.ext (by
    show L = L - 1 + 1
    omega)
  have : Nonempty d := by
    by_contra hd
    exact (F m).B_ne_zero (funext fun j => absurd ⟨j⟩ hd)
  ext ⟨i', j'⟩ i
  refine colMap_zero_mk (fun r => ?_) j'
  refine reach_ker_all_mk (F m) (hε m.castSucc) (colMap_mk ψ i' i) (fun u y => ?_) r
  refine by_contra fun hu => ?_
  -- else `u_t = 0` for all states
  have h3 := eq_zero_of_smul_mk (f := fun u : Matrix T d ℝ => u t)
    (analyticOnNhd_linear_mk (rowOf_mk t) (r := fun u : Matrix T d ℝ => u) analyticOnNhd_id)
    (c := fun u => colMap_mk ψ i' i ((F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t))
    (continuous_mk (analyticOnNhd_linear_mk _ (analytic_out_state_mk (F m) (hε m.castSucc) y)))
    (fun u => ?_) hu (rowEmb_mk t fun _ => 1)
  · rw [rowEmb_self_mk] at h3
    exact one_ne_zero (congrFun h3 (Classical.arbitrary d))
  let a : Fin L → T → Fin n → ℝ := fun _ _ => Pi.single ⟨0, hn⟩ 1
  let b : Fin L → T → Fin n → ℝ := Function.update 0 m fun _ => Pi.single i' 1
  let w : ∀ k t', (F k).Y t' := Function.update 0 m y
  have hw : w m = y := Function.update_self _ _ _
  have hbm : (dat_dk2 F ε εg φ u a b w).b m = fun _ => Pi.single i' 1 :=
    Function.update_self _ _ _
  have h4 : ∀ l, (dat_dk2 F ε εg φ u a b w).state M.S (Fin.last L) l t
      = (Pi.single i' 1 : Fin n → ℝ) l
        • (F m).o ((Normalization.rms (ε m.castSucc)).map u, y) t := by
    intro l
    have h5 : ∀ l, (dat_dk2 F ε εg φ u a b w).state M.S m.castSucc l t = 0 :=
      state_row_zero_dk2 M.S _ m.castSucc fun j hj => congrFun
        (Function.update_of_ne (Fin.ne_of_lt (Fin.lt_def.2 hj)) _ _ : b j = 0) t
    rw [hm, state_row_dk2, out_first_dk2, hw, hbm]
    simp only [h5, smul_zero, Finset.sum_const_zero, zero_add]
  funext j
  have h5 : (stackRows ((dat_dk2 F ε εg φ u a b w).state M.S (Fin.last L)) * ψ) t i * u t j = 0 :=
    h2 u (fun k => ((a k, b k), w k)) t i j
  rw [stack_mul_mk ψ h4, Finset.sum_eq_single i' (fun m _ hm => by
      rw [Pi.single_eq_of_ne hm, zero_mul]) (fun hi => absurd (Finset.mem_univ i') hi),
    Pi.single_eq_same, one_mul] at h5
  exact h5

end HyperLatent
