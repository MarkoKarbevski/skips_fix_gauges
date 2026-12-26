import HyperLatent.Deployed.FirstOrder

/-!
# The first-order changes of mHC as deployed are bounded

Paper, Appendix D.2, proof of Theorem 14. Under pre-RMSNorm the change `𝟏^⊤ Γ_L` of the sum of the
streams, and with gates at the end the part `Λ` (the paper's `Ψ`) of the change of `a_{L+1} h_L`,
are bounded functions of the state `u`, because `û`, `1/ς(u)`, all gates and `1/ā_k` are, and
`ς(u)^{-1/2} u = û`. The mixing map and its derivative are continuous, and the logits `mat(û φ̄)`
stay in a compact set.
-/

namespace HyperLatent

open Matrix Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {n L : ℕ}

section BoundedMix

variable {κ : Fin L → LayerSpec T d} {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ)
  (w : LayerWts κ) (g : Fin L → GateBar n d)

omit [Fintype T] in
include hεg in
/-- The mixing matrices `S(Ω_k)` are bounded: `S` is continuous and the logits are bounded. -/
private theorem bdd_mix_db (M : MixMap n) (χ : HiddenNorm L) (k : Fin L) (t : T) (i m : Fin n) :
    BddFam fun u => M.S ((trueData κ χ εg w g u).Ω k t) i m := by
  have hG : Continuous fun Ω : Matrix (Fin n) (Fin n) ℝ => M.S Ω i m :=
    continuousOn_univ.1 (analytic_entry_mhl M.analytic i m).continuousOn
  exact BddFam.comp_continuous hG (bdd_logits_mhl hεg w g χ k t)

omit [Fintype T] in
include hεg in
/-- The derivatives `DS(Ω_k)[X]` of the mixing matrices are bounded along bounded directions. -/
private theorem bdd_fderiv_mix_db (M : MixMap n) (χ : HiddenNorm L) (k : Fin L) (t : T)
    {X : Matrix T d ℝ → Matrix (Fin n) (Fin n) ℝ} (hX : ∀ r m, BddFam fun u => X u r m)
    (i m : Fin n) :
    BddFam fun u => fderiv ℝ M.S ((trueData κ χ εg w g u).Ω k t) (X u) i m := by
  have h1 : ContDiff ℝ 1 (M.S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
    contDiff_iff_contDiffAt.2 fun Ω => (M.analytic Ω (Set.mem_univ _)).contDiffAt
  have hG : Continuous fun p : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ =>
      fderiv ℝ M.S p.1 p.2 i m :=
    (continuous_apply m).comp ((continuous_apply i).comp
      (h1.continuous_fderiv_apply one_ne_zero))
  obtain ⟨B, hB⟩ := bdd_logits_mhl hεg w g χ k t
  obtain ⟨B', hB'⟩ := exists_norm_le_mhl (f := X) hX
  exact BddFam.comp_continuous hG (f := fun u => ((trueData κ χ εg w g u).Ω k t, X u))
    ⟨max B B', fun u => max_le_max (hB u) (hB' u)⟩

end BoundedMix

section BoundedMoves

variable {κ : Fin L → LayerSpec T d}
  (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
  {ε : Fin (L + 1) → ℝ} {εg : Fin L → ℝ} (hε : ∀ ℓ, 0 < ε ℓ) (hεg : ∀ ℓ, 0 < εg ℓ)
  (w : LayerWts κ) (g : Fin L → GateBar n d) (M : MixMap n)
  (η : LayerWts κ × (Fin L → GateIn n d))

include hκ hε hεg in
/-- The changes `Δ_ℓ` are bounded. -/
private theorem bdd_state_db (ℓ : Fin (L + 1)) (i : Fin n) (t : T) (j : d) :
    BddFam fun u => (trueData κ (.rms ε) εg w g u).state M.S ℓ i t j := by
  induction ℓ using Fin.induction generalizing i t j with
  | zero => exact BddFam.const 0
  | succ k ih =>
    have h1 : ∀ u, (trueData κ (.rms ε) εg w g u).state M.S k.succ i t j
        = ∑ m, M.S ((trueData κ (.rms ε) εg w g u).Ω k t) i m
            * (trueData κ (.rms ε) εg w g u).state M.S k.castSucc m t j
          + (trueData κ (.rms ε) εg w g u).b k t i * (trueData κ (.rms ε) εg w g u).o k t j :=
      fun u => by
        rw [FirstOrder.state_succ]
        rfl
    simp only [h1]
    exact (BddFam.sum _ fun m => (bdd_mix_db hεg w g M _ k t i m).mul (ih m t j)).add
      ((bdd_b_mhl w g _ k t i).mul (bdd_o_mhl hκ hε w g k t j))

include hκ hε hεg in
/-- The numbers `(vec(Δ_ℓ) ψ)_e` are bounded. -/
private theorem bdd_stack_db {c : Type} (ψ : Matrix (Fin n × d) c ℝ) (ℓ : Fin (L + 1)) (t : T)
    (e : c) : BddFam fun u =>
      (stackRows ((trueData κ (.rms ε) εg w g u).state M.S ℓ) * ψ) t e := by
  simp only [Matrix.mul_apply]
  exact BddFam.sum _ fun q => (bdd_state_db hκ hε hεg w g M ℓ q.1 t q.2).mul (BddFam.const _)

include hκ hε hεg in
/-- The changes of the numbers of a gate are bounded. -/
private theorem bdd_gateDir_db {c : Type} (φd : Matrix (Fin n × d) c ℝ) (βd : c → ℝ) (k : Fin L)
    (t : T) (e : c) : BddFam fun u => FirstOrder.gateDir (εg k) u
      ((trueData κ (.rms ε) εg w g u).state M.S k.castSucc) φd βd t e :=
  ((bdd_rmsNorm_mul_mhl (hεg k) _ t e).add (BddFam.const _)).add
    ((bdd_rmsFactor_mhl (hεg k) id t).mul
      (bdd_stack_db hκ hε hεg w g M (blockDiff φd) k.castSucc t e))

include hκ hε hεg in
/-- The changes `Ȧ_k` of the mixing matrices are bounded. -/
private theorem bdd_mixMove_db (ζ : Fin L → GateIn n d) (k : Fin L) (t : T) (i m : Fin n) :
    BddFam fun u => (trueData κ (.rms ε) εg w g u).mixMove M.S εg u ζ k t i m :=
  bdd_fderiv_mix_db hεg w g M _ k t (fun r m => bdd_gateDir_db hκ hε hεg w g M (ζ k).2.2.1
    (fun e => (ζ k).2.2.2.1 e.1 e.2) k t (r, m)) i m

include hκ hε hεg in
/-- The changes `ȧ_k` of the read gates are bounded. -/
private theorem bdd_readMove_db (ζ : Fin L → GateIn n d) (k : Fin L) (t : T) (i : Fin n) :
    BddFam fun u => (trueData κ (.rms ε) εg w g u).readMove M.S εg u ζ k t i :=
  ((bdd_a_mhl w g _ k t i).mul ((BddFam.const 1).sub (bdd_a_mhl w g _ k t i))).mul
    (bdd_gateDir_db hκ hε hεg w g M _ _ k t i)

include hκ hε hεg in
/-- The changes `ḃ_k` of the write gates are bounded. -/
private theorem bdd_writeMove_db (ζ : Fin L → GateIn n d) (k : Fin L) (t : T) (i : Fin n) :
    BddFam fun u => (trueData κ (.rms ε) εg w g u).writeMove M.S εg u ζ k t i := by
  have h1 : BddFam fun u => (trueData κ (.rms ε) εg w g u).b k t i / 2 := by
    simp only [div_eq_mul_inv]
    exact (bdd_b_mhl w g _ k t i).mul (BddFam.const _)
  exact ((bdd_b_mhl w g _ k t i).mul ((BddFam.const 1).sub h1)).mul
    (bdd_gateDir_db hκ hε hεg w g M _ _ k t i)

include hκ hε hεg in
/-- The changes `DN(ā_k u)[ǡ_k u]` of the inputs of the layers are bounded, since `1 / ā_k` is. -/
private theorem bdd_fderiv_input_db (ζ : Fin L → GateIn n d) (hn : 1 ≤ n) (k : Fin L) (t : T)
    (j : d) : BddFam fun u => fderiv ℝ (Skips.rmsNorm (ε k.castSucc))
      (scaleRows (fun t => ∑ i, (trueData κ (.rms ε) εg w g u).a k t i) u)
      (scaleRows (fun t => ∑ i, (trueData κ (.rms ε) εg w g u).readMove M.S εg u ζ k t i) u)
        t j := by
  classical
  have h1 := bdd_fderiv_rmsNorm_mhl (hε k.castSucc)
    (f := fun u => scaleRows (fun t => ∑ i, (trueData κ (.rms ε) εg w g u).a k t i) u)
    (z := fun _ => 0)
    (c := fun u t => (∑ i, (trueData κ (.rms ε) εg w g u).readMove M.S εg u ζ k t i)
      * (∑ i, (trueData κ (.rms ε) εg w g u).a k t i)⁻¹)
    (fun t => (BddFam.sum _ fun i => bdd_readMove_db hκ hε hεg w g M ζ k t i).mul
      (bdd_inv_sum_a_mhl hεg w g hn _ k t))
    (fun _ _ => BddFam.const 0) t j
  -- `ǡ u = (ǡ / ā) (ā u)`
  have h2 : ∀ u,
      scaleRows (fun t => ∑ i, (trueData κ (.rms ε) εg w g u).readMove M.S εg u ζ k t i) u
      = Matrix.of fun t j =>
          ((∑ i, (trueData κ (.rms ε) εg w g u).readMove M.S εg u ζ k t i)
            * (∑ i, (trueData κ (.rms ε) εg w g u).a k t i)⁻¹)
              * scaleRows (fun t => ∑ i, (trueData κ (.rms ε) εg w g u).a k t i) u t j
            + (0 : Matrix T d ℝ) t j := by
    intro u
    ext t j
    have h3 := (sum_a_pos_mhl (κ := κ) (εg := εg) w g hn (.rms ε) k t u).ne'
    have h4 : scaleRows (fun t => ∑ i, (trueData κ (.rms ε) εg w g u).a k t i) u t j
        = (∑ i, (trueData κ (.rms ε) εg w g u).a k t i) * u t j := rfl
    rw [of_apply, h4, mul_assoc, inv_mul_cancel_left₀ h3, Matrix.zero_apply, add_zero]
    rfl
  simp only [h2]
  exact h1

include hκ hε hεg in
/-- The changes `ȯ_k` of the outputs of the layers are bounded. -/
private theorem bdd_outMove_db (hn : 1 ≤ n) (k : Fin L) (t : T) (j : d) :
    BddFam fun u => (trueData κ (.rms ε) εg w g u).outMove M.S (.rms ε) εg u η k t j := by
  have hz : ∀ t j, BddFam fun u => fderiv ℝ (Normalization.rms (ε k.castSucc)).map
      (scaleRows (fun t => ∑ i, (trueData κ (.rms ε) εg w g u).a k t i) u)
      (scaleRows (fun t => ∑ i, (trueData κ (.rms ε) εg w g u).readMove M.S εg u η.2 k t i) u)
        t j :=
    bdd_fderiv_input_db hκ hε hεg w g M η.2 hn k
  exact (bdd_P_mhl hκ hε (εg := εg) w g k (η.1 k) t j).add
    (bdd_V_mhl hκ hε (εg := εg) w g k hz t j)

include hκ hε hεg in
/-- The changes `Γ_ℓ` are bounded. -/
private theorem bdd_stateMove_db (hn : 1 ≤ n) (ℓ : Fin (L + 1)) (i : Fin n) (t : T) (j : d) :
    BddFam fun u => (trueData κ (.rms ε) εg w g u).stateMove M.S (.rms ε) εg u η ℓ i t j := by
  induction ℓ using Fin.induction generalizing i t j with
  | zero => exact BddFam.const 0
  | succ k ih =>
    simp only [FirstOrder.stateMove_succ, of_apply]
    exact (((BddFam.sum _ fun m => (bdd_mix_db hεg w g M _ k t i m).mul (ih m t j)).add
      (BddFam.sum _ fun m => (bdd_mixMove_db hκ hε hεg w g M η.2 k t i m).mul
        (bdd_state_db hκ hε hεg w g M k.castSucc m t j))).add
      ((bdd_b_mhl w g _ k t i).mul (bdd_outMove_db hκ hε hεg w g M η hn k t j))).add
      ((bdd_writeMove_db hκ hε hεg w g M η.2 k t i).mul (bdd_o_mhl hκ hε w g k t j))

include hκ hε hεg in
/-- The entries of the change `𝟏^⊤ Γ_L` of the sum of the streams are bounded. -/
private theorem bdd_sumMove_db (hn : 1 ≤ n) (t : T) (j : d) :
    BddFam fun u => (trueData κ (.rms ε) εg w g u).sumMove M.S (.rms ε) εg u η t j := by
  simp only [FirstOrder.sumMove_apply, Matrix.sum_apply]
  exact BddFam.sum _ fun i => bdd_stateMove_db hκ hε hεg w g M η hn (Fin.last L) i t j

end BoundedMoves

/-- **The derivative of RMSNorm at `u` along a bounded `p` is bounded even after multiplication by
an entry of `u`:** `u_{tj} DN(u)[p]_{tl} = û_{tj} p_{tl} - (û_t p_t^⊤ / d) û_{tl} û_{tj}`. -/
private theorem bdd_fderiv_mul_entry_db {ε : ℝ} (hε : 0 < ε) {p : Matrix T d ℝ → Matrix T d ℝ}
    (hp : ∀ t j, BddFam fun u => p u t j) (t : T) (l j : d) :
    BddFam fun u => fderiv ℝ (Skips.rmsNorm ε) u (p u) t l * u t j := by
  classical
  have h1 : ∀ u, fderiv ℝ (Skips.rmsNorm ε) u (p u) t l * u t j
      = Skips.rmsNorm ε u t j * p u t l
        - (∑ q, Skips.rmsNorm ε u t q * p u t q) * (Fintype.card d : ℝ)⁻¹
          * (Skips.rmsNorm ε u t l * Skips.rmsNorm ε u t j) := by
    intro u
    have h2 : ∀ q, Skips.rmsNorm ε u t q = rmsFactor ε u t * u t q := fun _ => rfl
    have h3 : fderiv ℝ (Skips.rmsNorm ε) u (p u) t l
        = rmsFactor ε u t * p u t l
          - ((∑ q, u t q * p u t q) / (Fintype.card d : ℝ) * rmsFactor ε u t ^ 3) * u t l :=
      congrFun (congrFun (Skips.fderiv_rmsNorm_apply hε u (p u)) t) l
    have h4 : ∑ q, Skips.rmsNorm ε u t q * p u t q
        = rmsFactor ε u t * ∑ q, u t q * p u t q := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by rw [h2, mul_assoc]
    rw [h3, h4, h2, h2, div_eq_mul_inv]
    ring
  simp only [h1]
  have hv := bdd_rmsNorm_mhl (T := T) (d := d) hε id t
  exact ((hv j).mul (hp t l)).sub (((BddFam.sum _ fun q => (hv q).mul (hp t q)).mul
    (BddFam.const _)).mul ((hv l).mul (hv j)))

omit [Fintype T] in
/-- The gates `c = σ(û φ̄)` at the end are bounded. -/
private theorem bdd_endRow_db (ε : ℝ) (φ : Matrix d (Fin n) ℝ) (t : T) (i : Fin n) :
    BddFam fun u : Matrix T d ℝ => endRow ε φ u t i :=
  ⟨1, fun u => by
    have h : endRow ε φ u t i = Real.sigmoid ((Skips.rmsNorm ε u * φ) t i) := rfl
    dsimp only
    rw [h, abs_of_pos (Real.sigmoid_pos _)]
    exact (Real.sigmoid_lt_one _).le⟩

/-- **`𝟏^⊤ Γ_L` is bounded** in the state `u`, at the weights of a network. -/
theorem sumMove_trueData_bounded (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (hN : χ ≠ .none) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ)
    (hn : 1 ≤ n) (w : LayerWts κ) (g : Fin L → GateBar n d)
    (η : LayerWts κ × (Fin L → GateIn n d)) :
    ∃ C : ℝ, ∀ u, ‖(trueData κ χ εg w g u).sumMove M.S χ εg u η‖ ≤ C := by
  cases χ with
  | none => exact absurd rfl hN
  | rms ε => exact exists_norm_le_mhl fun t j => bdd_sumMove_db hκ hχ hεg w g M η hn t j

/-- **The part `Λ` is bounded** in the state `u`, at the weights of a network. -/
theorem endMove_trueData_bounded (M : MixMap n) (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (hN : χ ≠ .none) {εg : Fin L → ℝ} (hεg : ∀ ℓ, 0 < εg ℓ)
    {εe : ℝ} (hεe : 0 < εe) (hn : 1 ≤ n) (w : LayerWts κ) (g : Fin L → GateBar n d)
    (φ : Matrix d (Fin n) ℝ)
    (η : (LayerWts κ × (Fin L → GateIn n d)) × Matrix (Fin n × d) (Fin n) ℝ) :
    ∃ C : ℝ, ∀ u, ‖(trueData κ χ εg w g u).endMove M.S χ εg εe φ (endRow εe φ u) u η‖ ≤ C := by
  cases χ with
  | none => exact absurd rfl hN
  | rms ε =>
    refine exists_norm_le_mhl fun t j => ?_
    -- the factor `u` goes to `ς(u)^{-1/2}` and to `DN(u)`
    have h1 : ∀ u, (trueData κ (.rms ε) εg w g u).endMove M.S (.rms ε) εg εe φ
          (endRow εe φ u) u η t j
        = ∑ i, endRow εe φ u t i
            * (trueData κ (.rms ε) εg w g u).stateMove M.S (.rms ε) εg u η.1 (Fin.last L) i t j
          + ∑ i, endRow εe φ u t i * (1 - endRow εe φ u t i)
            * (Skips.rmsNorm εe u t j
                * (stackRows ((trueData κ (.rms ε) εg w g u).state M.S (Fin.last L)) * η.2) t i
              + ∑ l, fderiv ℝ (Skips.rmsNorm εe) u ((n : ℝ)⁻¹
                  • (trueData κ (.rms ε) εg w g u).sumMove M.S (.rms ε) εg u η.1) t l * u t j
                * φ l i) := by
      intro u
      have h2 : Skips.rmsNorm εe u t j = rmsFactor εe u t * u t j := rfl
      have h3 : (trueData κ (.rms ε) εg w g u).endMove M.S (.rms ε) εg εe φ
            (endRow εe φ u) u η t j
          = ∑ i, endRow εe φ u t i
              * (trueData κ (.rms ε) εg w g u).stateMove M.S (.rms ε) εg u η.1 (Fin.last L) i t j
            + (∑ i, endRow εe φ u t i * (1 - endRow εe φ u t i)
              * (rmsFactor εe u t
                  * (stackRows ((trueData κ (.rms ε) εg w g u).state M.S (Fin.last L)) * η.2) t i
                + (fderiv ℝ (Skips.rmsNorm εe) u ((n : ℝ)⁻¹
                    • (trueData κ (.rms ε) εg w g u).sumMove M.S (.rms ε) εg u η.1) * φ) t i))
              * u t j := rfl
      rw [h3, Finset.sum_mul]
      refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
      rw [Matrix.mul_apply (N := φ), h2, mul_assoc, add_mul, Finset.sum_mul]
      refine congrArg (endRow εe φ u t i * (1 - endRow εe φ u t i) * ·) ?_
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l _ => ?_) <;> ring
    simp only [h1]
    have hc := bdd_endRow_db (d := d) εe φ t
    have hp : ∀ t j, BddFam fun u => ((n : ℝ)⁻¹
        • (trueData κ (.rms ε) εg w g u).sumMove M.S (.rms ε) εg u η.1) t j :=
      fun t j => (BddFam.const _).mul (bdd_sumMove_db hκ hχ hεg w g M η.1 hn t j)
    exact (BddFam.sum _ fun i => (hc i).mul
      (bdd_stateMove_db hκ hχ hεg w g M η.1 hn (Fin.last L) i t j)).add
      (BddFam.sum _ fun i => ((hc i).mul ((BddFam.const 1).sub (hc i))).mul
        (((bdd_rmsNorm_mhl hεe id t j).mul
          (bdd_stack_db hκ hχ hεg w g M η.2 (Fin.last L) t i)).add
        (BddFam.sum _ fun l => (bdd_fderiv_mul_entry_db hεe hp t l j).mul (BddFam.const _))))

end HyperLatent
