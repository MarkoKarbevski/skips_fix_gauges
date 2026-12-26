import HyperLatent.Networks.Dense
import HyperLatent.Networks.StaticRank
import SkipsLean.Depth.SuffixRMS

/-!
# The flat directions of a network with static hyper-connections (Theorem 4, the count)

Paper, Appendix C.4, proof of Theorem 4: "A direction `(θ̇, 𝔭̇)` of the network with
hyper-connections is flat if and only if `(θ̇, DC(𝔭)[𝔭̇])` is flat for the dense network." The same
section: "The dense network keeps the symmetries of the residual network, and it can be rescaled:
for nonzero numbers `λ_0, …, λ_L`, the map `C_kj ↦ λ_j C_kj`, `E ↦ E/λ_0`,
`W_write^j ↦ W_write^j/λ_j` preserves the function. Without normalization, so does
`C_kj ↦ C_kj/λ'_k`, `W_read^k ↦ λ'_k W_read^k`, `D ↦ λ'_{L+1} D`."

* `connFam_sta κ χ c`: the dense network whose connections `C = c(v)` depend on parameters `v`. The
  two kinds of static hyper-connections of Theorem 4 are the cases `c = staticConnFamily` and
  `c = dsConnFamily`.
* `finrank_flatOf_connFam_sta`: its flat directions have the dimension `dim v - rank Dc(v)` plus
  that of the flat directions of the dense network with `Ċ` in the range of `Dc(v)`.
* `mem_flatOf_denseFam_sta`: the changes of basis and the rescalings are flat for the dense network;
  `le_finrank_flatOf_denseFam_sta`: they are independent, together with the flat directions inside
  the layers, where `E` has rank `d` and no `C_kj` vanishes.
* `eventually_finrank_flatOf_le_sta`: the dimension of the flat directions is upper semicontinuous.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {L : ℕ}

/-! ### Chain rules -/

/-- The chain rule for a map of two arguments along a curve: the sum of the two partial
derivatives. -/
private theorem hasDerivAt_comp_prod_sta {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {F : A × B → C} {a : ℝ → A} {b : ℝ → B} {a' : A} {b' : B} {r : ℝ}
    (hF : DifferentiableAt ℝ F (a r, b r)) (ha : HasDerivAt a a' r) (hb : HasDerivAt b b' r) :
    HasDerivAt (fun s => F (a s, b s))
      (fderiv ℝ (fun q => F (q, b r)) (a r) a' + fderiv ℝ (fun v => F (a r, v)) (b r) b') r := by
  have h1 : HasFDerivAt (fun q => F (q, b r))
      ((fderiv ℝ F (a r, b r)).comp (ContinuousLinearMap.inl ℝ A B)) (a r) :=
    HasFDerivAt.comp (g := F) (a r) hF.hasFDerivAt (hasFDerivAt_prodMk_left (a r) (b r))
  have h2 : HasFDerivAt (fun v => F (a r, v))
      ((fderiv ℝ F (a r, b r)).comp (ContinuousLinearMap.inr ℝ A B)) (b r) :=
    HasFDerivAt.comp (g := F) (b r) hF.hasFDerivAt (hasFDerivAt_prodMk_right (a r) (b r))
  have h := hF.hasFDerivAt.comp_hasDerivAt r (ha.prodMk hb)
  refine h.congr_deriv ?_
  rw [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
    add_zero, zero_add]

/-- The line through `p` along `v` has the derivative `v`. -/
private theorem hasDerivAt_line_sta {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (p v : P) : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  rw [one_smul] at h
  exact h

/-- The product rule for matrices along a curve. -/
private theorem hasDerivAt_matrix_mul_sta {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : ℝ → Matrix m n ℝ} {g : ℝ → Matrix n p ℝ} {f' : Matrix m n ℝ} {g' : Matrix n p ℝ} {r : ℝ}
    (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r) :
    HasDerivAt (fun s => f s * g s) (f' * g r + f r * g') r := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hf i) k).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hg k) j)

/-- The normalization of a hidden state along such a direction: if `h` moves along `h Y - r h` with
`Y ∈ 𝔤`, and `r = 0` under RMSNorm, then `χ(h)` moves along `χ(h) Y - r χ(h)`. -/
private theorem hasDerivAt_map_sta {χ : HiddenNorm L} (hχ : χ.Pos) {Y : Matrix d d ℝ}
    (hY : Y ∈ χ.lie d) {ρ' : Fin (L + 1) → ℝ} (hρ' : χ ≠ .none → ρ' = 0) (k : Fin (L + 1))
    {h : ℝ → Matrix T d ℝ} (hh : HasDerivAt h (h 0 * Y - ρ' k • h 0) 0) :
    HasDerivAt (fun s => (χ k).map (h s)) ((χ k).map (h 0) * Y - ρ' k • (χ k).map (h 0)) 0 := by
  by_cases hN : χ = .none
  · subst hN
    exact hh
  · rw [hρ' hN, Pi.zero_apply, zero_smul, sub_zero] at hh
    rw [hρ' hN, Pi.zero_apply, zero_smul, sub_zero]
    have h1 := ((Normalization.analyticOnNhd_map (T := T) (d := d) (hχ k)) _
      (Set.mem_univ (h 0))).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hh
    exact h1.congr_deriv (Normalization.fderiv_map_mul_of_mem_lie (hχ k) _
      ((χ.lie_get d k).symm ▸ hY))

/-! ### The flat directions of the dense network -/

/-- What a row of the dense network reads along a symmetry: if column `j` of `C` moves at the rate
`ρ_j`, row `k` at the rate `-ρ'_k`, and `o_j` along `o_j Y - ρ_j o_j`, the combination `r` that row
`k` reads moves along `r Y - ρ'_k r`. -/
private theorem hasDerivAt_connRead_sta {C : ℝ → ConnIdx L → ℝ}
    {ρ ρ' : Fin (L + 1) → ℝ} (hC : ∀ q, HasDerivAt (fun s => C s q) (rescaleDir (C 0) ρ ρ' q) 0)
    {o : ℝ → Fin (L + 1) → Matrix T d ℝ} {Y : Matrix d d ℝ}
    (ho : ∀ j, HasDerivAt (fun s => o s j) (o 0 j * Y - ρ j • o 0 j) 0) (k : Fin (L + 1)) :
    HasDerivAt (fun s => connRead (connExtend (C s)) (o s) k)
      (connRead (connExtend (C 0)) (o 0) k * Y - ρ' k • connRead (connExtend (C 0)) (o 0) k) 0 := by
  have h : ∀ j ∈ Finset.univ.filter (· ≤ k), HasDerivAt
      (fun s => connExtend (C s) k j • o s j)
      (connExtend (C 0) k j • o 0 j * Y - ρ' k • connExtend (C 0) k j • o 0 j) 0 := by
    intro j hj
    have hj' : j ≤ k := (Finset.mem_filter.1 hj).2
    have hCj : HasDerivAt (fun s => connExtend (C s) k j)
        ((ρ j - ρ' k) * connExtend (C 0) k j) 0 := by
      simp only [connExtend, Matrix.of_apply, dite_eq_left hj']
      exact hC ⟨(k, j), hj'⟩
    refine (hCj.fun_smul (ho j)).congr_deriv ?_
    -- `(ρ_j - ρ'_k) C_kj o_j + C_kj (o_j Y - ρ_j o_j) = C_kj o_j Y - ρ'_k C_kj o_j`
    rw [Matrix.smul_mul, smul_sub, smul_smul, smul_smul, sub_mul, sub_smul,
      mul_comm (connExtend (C 0) k j) (ρ j)]
    abel
  have h2 := HasDerivAt.fun_sum h
  refine h2.congr_deriv ?_
  unfold connRead
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
  congr 1
  exact (Matrix.sum_mul _ _ _).symm

/-- **The outputs along a symmetry of the dense network:** if the input `u` moves along
`u Y - ρ_0 u`, the connections along the rescaling with the rates `ρ`, `ρ'`, and the weights of
layer `ℓ` undo the change `v Y - ρ'_ℓ v` of its input up to the rate `ρ_{ℓ+1}` of its output, then
every output `o_j` moves along `o_j Y - ρ_j o_j`. -/
private theorem hasDerivAt_denseOut_sta (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {Y : Matrix d d ℝ} (hY : Y ∈ χ.lie d)
    {ρ ρ' : Fin (L + 1) → ℝ} (hρ' : χ ≠ .none → ρ' = 0)
    {w : ℝ → LayerWts κ} {w' : LayerWts κ} (hw : ∀ ℓ, HasDerivAt (fun s => w s ℓ) (w' ℓ) 0)
    {C : ℝ → ConnIdx L → ℝ} (hC : ∀ q, HasDerivAt (fun s => C s q) (rescaleDir (C 0) ρ ρ' q) 0)
    {u : ℝ → Matrix T d ℝ} (hu : HasDerivAt u (u 0 * Y - ρ 0 • u 0) 0)
    (hstep : ∀ ℓ (v : Matrix T d ℝ), fderiv ℝ (fun q => (κ ℓ).out q v) (w 0 ℓ) (w' ℓ)
      + fderiv ℝ ((κ ℓ).out (w 0 ℓ)) v (v * Y - ρ' ℓ.castSucc • v)
        = (κ ℓ).out (w 0 ℓ) v * Y - ρ ℓ.succ • (κ ℓ).out (w 0 ℓ) v) (ℓ j : Fin (L + 1)) :
    HasDerivAt (fun s => denseOut (lyr κ (w s)) χ.map (connExtend (C s)) (u s) ℓ j)
      (denseOut (lyr κ (w 0)) χ.map (connExtend (C 0)) (u 0) ℓ j * Y
        - ρ j • denseOut (lyr κ (w 0)) χ.map (connExtend (C 0)) (u 0) ℓ j) 0 := by
  induction ℓ using Fin.induction generalizing j with
  | zero =>
    simp only [denseOut_zero_dns]
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [Function.update_self]
      exact hu
    · simp only [Function.update_of_ne hj, Pi.zero_apply, Matrix.zero_mul, smul_zero, sub_zero]
      exact hasDerivAt_const _ _
  | succ ℓ ih =>
    simp only [denseOut_succ_dns]
    rcases eq_or_ne j ℓ.succ with rfl | hj
    · simp only [Function.update_self]
      -- the input `v = χ(r)` of the layer moves along `v Y - ρ'_ℓ v`
      have hv := hasDerivAt_map_sta hχ hY hρ' ℓ.castSucc (hasDerivAt_connRead_sta hC ih ℓ.castSucc)
      -- so its output `o` moves along `o Y - ρ_{ℓ+1} o`
      have ho := hasDerivAt_comp_prod_sta ((hκ ℓ) _ (Set.mem_univ _)).differentiableAt (hw ℓ) hv
      exact ho.congr_deriv (hstep ℓ _)
    · simp only [Function.update_of_ne hj]
      exact ih j

/-- **The symmetries of the dense network are flat:** the change of basis `Y ∈ 𝔤` together with the
rescaling of the columns at the rates `ρ` and of the rows at the rates `ρ'`, where `ρ' = 0` under
RMSNorm and the readout row stays. -/
theorem mem_flatOf_denseFam_sta (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos)
    (θ η : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)))
    {Y : Matrix d d ℝ} (hY : Y ∈ χ.lie d) {ρ ρ' : Fin (L + 1) → ℝ} (hρ' : χ ≠ .none → ρ' = 0)
    (hlast : ρ' (Fin.last L) = 0) (hE : η.1 = θ.1 * Y - ρ 0 • θ.1) (hD : η.2.2 = -(Y * θ.2.2))
    (hC : η.2.1.2 = rescaleDir θ.2.1.2 ρ ρ')
    (hstep : ∀ ℓ (v : Matrix T d ℝ), fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1.1 ℓ) (η.2.1.1 ℓ)
      + fderiv ℝ ((κ ℓ).out (θ.2.1.1 ℓ)) v (v * Y - ρ' ℓ.castSucc • v)
        = (κ ℓ).out (θ.2.1.1 ℓ) v * Y - ρ ℓ.succ • (κ ℓ).out (θ.2.1.1 ℓ) v) :
    η ∈ flatOf (denseFam (dIn := dIn) (dOut := dOut) κ χ) θ := by
  refine mem_flatOf.2 fun x => ?_
  -- the line `γ` through `θ` along the direction, and its coordinates
  obtain ⟨γ, hγ0, hγ, hγE, hγw, hγC, hγD⟩ :
      ∃ γ : ℝ → NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)), γ 0 = θ
      ∧ HasDerivAt γ η 0 ∧ HasDerivAt (fun s => (γ s).1) η.1 0
      ∧ (∀ ℓ, HasDerivAt (fun s => (γ s).2.1.1 ℓ) (η.2.1.1 ℓ) 0)
      ∧ (∀ q, HasDerivAt (fun s => (γ s).2.1.2 q) (η.2.1.2 q) 0)
      ∧ HasDerivAt (fun s => (γ s).2.2) η.2.2 0 :=
    ⟨fun s => θ + s • η, by simp only [zero_smul, add_zero], hasDerivAt_line_sta θ η,
      hasDerivAt_line_sta θ.1 η.1, fun ℓ => hasDerivAt_line_sta (θ.2.1.1 ℓ) (η.2.1.1 ℓ),
      fun q => hasDerivAt_line_sta (θ.2.1.2 q) (η.2.1.2 q), hasDerivAt_line_sta θ.2.2 η.2.2⟩
  -- the input `u = x E` moves along `u Y - ρ_0 u`
  have hu : HasDerivAt (fun s => x * (γ s).1) (x * (γ 0).1 * Y - ρ 0 • (x * (γ 0).1)) 0 := by
    have h := hasDerivAt_matrix_mul_sta (hasDerivAt_const (0 : ℝ) x) hγE
    refine h.congr_deriv ?_
    rw [Matrix.zero_mul, zero_add, hE, hγ0, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_smul]
  have hγC' : ∀ q, HasDerivAt (fun s => (γ s).2.1.2 q) (rescaleDir (γ 0).2.1.2 ρ ρ' q) 0 := by
    intro q
    rw [hγ0, ← hC]
    exact hγC q
  -- so what the readout reads, `r`, moves along `r Y`, and `χ(r)` along `χ(r) Y`
  have hr := hasDerivAt_connRead_sta hγC'
    (fun j => hasDerivAt_denseOut_sta κ hκ hχ hY hρ' hγw hγC' hu (by rw [hγ0]; exact hstep)
      (Fin.last L) j) (Fin.last L)
  have hv := hasDerivAt_map_sta hχ hY hρ' (Fin.last L) hr
  -- the output does not move: `χ(r) Y D - χ(r) Y D = 0`
  have ho := (hasDerivAt_matrix_mul_sta hv hγD).congr_deriv (g' := 0) (by
    rw [hD, hγ0, hlast, zero_smul, sub_zero, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel])
  have hF := ((analyticOnNhd_denseFam hκ hχ x) (γ 0)
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  rw [hγ0] at hF
  exact hF.unique ho

/-! ### Counting the symmetries -/

/-- Multiplying the write of a layer multiplies its output: `D_q 𝓛(v)[(0, W)] = 𝓛(v)`. -/
private theorem fderiv_out_write_sta (s : LayerSpec T d)
    (hs : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ) (q : s.Wt)
    (v : Matrix T d ℝ) : fderiv ℝ (fun q' => s.out q' v) q (0, q.2) = s.out q v := by
  have hd : DifferentiableAt ℝ (fun q' => s.out q' v) q :=
    (hs.comp (analyticOnNhd_id.prod analyticOnNhd_const) (Set.mapsTo_univ _ _) q
      (Set.mem_univ _)).differentiableAt
  -- along the line `q + t (0, W)` the output is `(1 + t) 𝓛(v)`
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hd.hasFDerivAt
    (hasDerivAt_line_sta q ((0, q.2) : s.Wt)) (by rw [zero_smul, add_zero])
  have h2 : ∀ t : ℝ, s.out (q + t • ((0, q.2) : s.Wt)) v = s.out q v + t • s.out q v := by
    intro t
    show s.f (q.1 + t • (0 : s.In)) v * (q.2 + t • q.2) = s.f q.1 v * q.2 + t • (s.f q.1 v * q.2)
    rw [smul_zero, add_zero, Matrix.mul_add, Matrix.mul_smul]
  have h3 : HasDerivAt (fun t : ℝ => s.out (q + t • ((0, q.2) : s.Wt)) v) (s.out q v) 0 := by
    simp only [h2]
    exact hasDerivAt_line_sta _ _
  exact h1.unique h3

/-- **The symmetries of the dense network are independent** where `E` has rank `d` and no `C_kj`
vanishes: the changes of basis `Y ∈ 𝔤`, the flat directions `V_ℓ` of the layers, and rescalings with
rates `ρ` in the image of `i₁` and `ρ'` in the image of `i₂`, where the readout row stays, and under
RMSNorm all rows. If the directions `Ċ` of these rescalings lie in a space `R`, they give a space of
flat directions with `Ċ ∈ R`. -/
theorem le_finrank_flatOf_denseFam_sta (κ : Fin L → LayerSpec T d) {sym : Fin L → ℕ}
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) {χ : HiddenNorm L} (hχ : χ.Pos)
    (θ : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)))
    (hE : ∀ Y : Matrix d d ℝ, θ.1 * Y = 0 → Y = 0) (hC : ∀ q, θ.2.1.2 q ≠ 0)
    (hV : ∀ ℓ, ∃ V : Submodule ℝ (κ ℓ).Wt, sym ℓ ≤ Module.finrank ℝ V
      ∧ ∀ η ∈ V, ∀ v, fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1.1 ℓ) η = 0)
    {m₁ m₂ : ℕ} {i₁ : (Fin m₁ → ℝ) →ₗ[ℝ] (Fin (L + 1) → ℝ)}
    {i₂ : (Fin m₂ → ℝ) →ₗ[ℝ] (Fin (L + 1) → ℝ)} (h₁ : Function.Injective i₁)
    (h₂ : Function.Injective i₂) (hlast : ∀ s, i₂ s (Fin.last L) = 0)
    (hN : χ ≠ .none → ∀ s, i₂ s = 0) (R : Submodule ℝ (ConnIdx L → ℝ))
    (hR : ∀ s s', rescaleDir θ.2.1.2 (i₁ s) (i₂ s') ∈ R) :
    χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ + (m₁ + m₂) ≤ Module.finrank ℝ
      (flatOf (denseFam (dIn := dIn) (dOut := dOut) κ χ) θ ⊓ R.comap (connProj κ) :
        Submodule ℝ (NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)))) := by
  classical
  choose V hVdim hVflat using hV
  choose cob hcob using fun ℓ => (hsym ℓ).changeOfBasis (θ.2.1.1 ℓ)
  -- the direction of `(Y, (v_ℓ)_ℓ, s, s')`, with `ρ = i₁ s` and `ρ' = i₂ s'`
  let wr : ∀ ℓ, (κ ℓ).Wt := fun ℓ => (0, (θ.2.1.1 ℓ).2)
  let Φ : ((χ.lie d) × (∀ ℓ, V ℓ) × (Fin m₁ → ℝ) × (Fin m₂ → ℝ)) →ₗ[ℝ]
      NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) :=
    { toFun := fun p => (θ.1 * (p.1 : Matrix d d ℝ) - i₁ p.2.2.1 0 • θ.1,
        (fun ℓ => cob ℓ ((p.1 : Matrix d d ℝ) - i₂ p.2.2.2 ℓ.castSucc • 1)
            + (i₂ p.2.2.2 ℓ.castSucc - i₁ p.2.2.1 ℓ.succ) • wr ℓ + (p.2.1 ℓ : (κ ℓ).Wt),
          rescaleDir θ.2.1.2 (i₁ p.2.2.1) (i₂ p.2.2.2)), -((p.1 : Matrix d d ℝ) * θ.2.2))
      map_add' := fun p p' => by
        refine Prod.ext ?_ (Prod.ext (Prod.ext (funext fun ℓ => ?_) (funext fun q => ?_)) ?_)
        · show θ.1 * ((p.1 : Matrix d d ℝ) + (p'.1 : Matrix d d ℝ))
            - i₁ (p.2.2.1 + p'.2.2.1) 0 • θ.1 = (_ - _) + (_ - _)
          rw [map_add, Pi.add_apply, Matrix.mul_add, add_smul]
          abel
        · show cob ℓ (((p.1 : Matrix d d ℝ) + (p'.1 : Matrix d d ℝ))
              - i₂ (p.2.2.2 + p'.2.2.2) ℓ.castSucc • 1)
            + (i₂ (p.2.2.2 + p'.2.2.2) ℓ.castSucc - i₁ (p.2.2.1 + p'.2.2.1) ℓ.succ) • wr ℓ
            + ((p.2.1 ℓ : (κ ℓ).Wt) + (p'.2.1 ℓ : (κ ℓ).Wt)) = (_ + _ + _) + (_ + _ + _)
          have e : ((p.1 : Matrix d d ℝ) + (p'.1 : Matrix d d ℝ))
              - i₂ (p.2.2.2 + p'.2.2.2) ℓ.castSucc • (1 : Matrix d d ℝ)
              = ((p.1 : Matrix d d ℝ) - i₂ p.2.2.2 ℓ.castSucc • 1)
                + ((p'.1 : Matrix d d ℝ) - i₂ p'.2.2.2 ℓ.castSucc • 1) := by
            rw [map_add, Pi.add_apply, add_smul]
            abel
          rw [e, map_add (cob ℓ), map_add i₂, map_add i₁, Pi.add_apply, Pi.add_apply,
            sub_smul, sub_smul, sub_smul, add_smul, add_smul]
          abel
        · show (i₁ (p.2.2.1 + p'.2.2.1) q.1.2 - i₂ (p.2.2.2 + p'.2.2.2) q.1.1) * θ.2.1.2 q
            = (_ - _) * _ + (_ - _) * _
          rw [map_add, map_add, Pi.add_apply, Pi.add_apply]
          ring
        · show -(((p.1 : Matrix d d ℝ) + (p'.1 : Matrix d d ℝ)) * θ.2.2) = -_ + -_
          rw [Matrix.add_mul, neg_add]
      map_smul' := fun c p => by
        refine Prod.ext ?_ (Prod.ext (Prod.ext (funext fun ℓ => ?_) (funext fun q => ?_)) ?_)
        · show θ.1 * (c • (p.1 : Matrix d d ℝ)) - i₁ (c • p.2.2.1) 0 • θ.1 = c • (_ - _)
          rw [map_smul, Pi.smul_apply, Matrix.mul_smul, smul_sub, smul_assoc]
        · show cob ℓ (c • (p.1 : Matrix d d ℝ) - i₂ (c • p.2.2.2) ℓ.castSucc • 1)
            + (i₂ (c • p.2.2.2) ℓ.castSucc - i₁ (c • p.2.2.1) ℓ.succ) • wr ℓ
            + c • (p.2.1 ℓ : (κ ℓ).Wt) = c • (_ + _ + _)
          have e : c • (p.1 : Matrix d d ℝ) - i₂ (c • p.2.2.2) ℓ.castSucc • (1 : Matrix d d ℝ)
              = c • ((p.1 : Matrix d d ℝ) - i₂ p.2.2.2 ℓ.castSucc • 1) := by
            rw [map_smul, Pi.smul_apply, smul_sub, smul_assoc]
          rw [e, map_smul (cob ℓ), map_smul i₂, map_smul i₁, Pi.smul_apply, Pi.smul_apply,
            ← smul_sub, smul_assoc, smul_add, smul_add]
        · show (i₁ (c • p.2.2.1) q.1.2 - i₂ (c • p.2.2.2) q.1.1) * θ.2.1.2 q = c * ((_ - _) * _)
          rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
          ring
        · show -((c • (p.1 : Matrix d d ℝ)) * θ.2.2) = c • -_
          rw [Matrix.smul_mul, smul_neg] }
  -- they are independent
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨Y, v, s, s'⟩ hp
    have e : Φ (Y, v, s, s') = 0 := LinearMap.mem_ker.1 hp
    -- `Ċ = 0`: all rates are equal, and `0` as the readout row stays
    have e1 : ∀ q : ConnIdx L, i₁ s q.1.2 = i₂ s' q.1.1 := by
      intro q
      have h : (i₁ s q.1.2 - i₂ s' q.1.1) * θ.2.1.2 q = 0 := congrFun
        (congrArg (fun η : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) => η.2.1.2) e) q
      exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (hC q))
    have e2 : i₁ s = 0 := funext fun j => (e1 ⟨(Fin.last L, j), Fin.le_last j⟩).trans (hlast s')
    have e3 : i₂ s' = 0 := funext fun k => by
      rw [← e1 ⟨(k, 0), Fin.zero_le k⟩, e2]
      rfl
    have hs : s = 0 := h₁ (e2.trans (map_zero i₁).symm)
    have hs' : s' = 0 := h₂ (e3.trans (map_zero i₂).symm)
    -- `Ė = E Y = 0`
    have e4 : θ.1 * (Y : Matrix d d ℝ) - i₁ s 0 • θ.1 = 0 :=
      congrArg (fun η : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) => η.1) e
    rw [e2, Pi.zero_apply, zero_smul, sub_zero] at e4
    have hY : (Y : Matrix d d ℝ) = 0 := hE _ e4
    -- so what is left are the directions inside the layers
    have hv : v = 0 := by
      funext ℓ
      have h : cob ℓ ((Y : Matrix d d ℝ) - i₂ s' ℓ.castSucc • 1)
          + (i₂ s' ℓ.castSucc - i₁ s ℓ.succ) • wr ℓ + (v ℓ : (κ ℓ).Wt) = 0 := congrFun
        (congrArg (fun η : NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) => η.2.1.1) e) ℓ
      rw [e2, e3, hY, Pi.zero_apply, Pi.zero_apply, zero_smul, sub_zero, sub_zero, map_zero,
        zero_smul, add_zero, zero_add] at h
      exact Subtype.ext h
    rw [hs, hs', hv, show Y = 0 from Subtype.ext hY]
    rfl
  -- they are flat, with `Ċ ∈ R`
  have hle : LinearMap.range Φ
      ≤ flatOf (denseFam (dIn := dIn) (dOut := dOut) κ χ) θ ⊓ R.comap (connProj κ) := by
    rintro _ ⟨⟨Y, v, s, s'⟩, rfl⟩
    refine ⟨mem_flatOf_denseFam_sta κ (fun ℓ => (hsym ℓ).analytic) hχ θ _ Y.2 (ρ := i₁ s)
      (ρ' := i₂ s') (fun h => hN h s') (hlast s') rfl rfl rfl fun ℓ x => ?_, hR s s'⟩
    show fderiv ℝ (fun q => (κ ℓ).out q x) (θ.2.1.1 ℓ)
        (cob ℓ ((Y : Matrix d d ℝ) - i₂ s' ℓ.castSucc • 1)
          + (i₂ s' ℓ.castSucc - i₁ s ℓ.succ) • wr ℓ + (v ℓ : (κ ℓ).Wt)) + _ = _
    have h1 := hcob ℓ ((Y : Matrix d d ℝ) - i₂ s' ℓ.castSucc • 1) x
    have h2 := fderiv_out_write_sta (κ ℓ) (hsym ℓ).analytic (θ.2.1.1 ℓ) x
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_one] at h1
    rw [map_add, map_add, hVflat ℓ _ (v ℓ).2, add_zero, map_smul, h2, add_right_comm, h1, sub_smul]
    abel
  refine le_trans ?_ (Submodule.finrank_mono hle)
  rw [LinearMap.finrank_range_of_inj hΦ, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_prod, HiddenNorm.finrank_lie, Module.finrank_pi_fintype,
    Module.finrank_fin_fun, Module.finrank_fin_fun]
  have h := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) => hVdim ℓ
  omega

/-! ### Connections that depend on parameters -/

section Family

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The dense network whose connections `C = c(v)` depend on parameters `v`.** The networks with
static hyper-connections are of this kind, by equation (13). -/
noncomputable def connFam_sta (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L)
    (c : V → ConnIdx L → ℝ) (θ : NetParams d dIn dOut (LayerWts κ × V)) (x : Matrix T dIn ℝ) :
    Matrix T dOut ℝ :=
  denseFam κ χ ((θ.1, (θ.2.1.1, c θ.2.1.2), θ.2.2) :
    NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ))) x

/-- The parameters of the dense network with the connections `c(v)`. -/
private def toDense_sta (κ : Fin L → LayerSpec T d) (c : V → ConnIdx L → ℝ)
    (θ : NetParams d dIn dOut (LayerWts κ × V)) :
    NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) :=
  (θ.1, (θ.2.1.1, c θ.2.1.2), θ.2.2)

/-- The derivative of `toDense_sta`, for the derivative `c'` of the connections. -/
private def toDenseLin_sta (κ : Fin L → LayerSpec T d) (c' : V →ₗ[ℝ] (ConnIdx L → ℝ)) :
    NetParams d dIn dOut (LayerWts κ × V) →ₗ[ℝ]
      NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)) where
  toFun η := (η.1, (η.2.1.1, c' η.2.1.2), η.2.2)
  map_add' η η' := by
    refine Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) rfl)
    exact map_add c' _ _
  map_smul' r η := by
    refine Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) rfl)
    exact map_smul c' _ _

omit [Fintype T] in
/-- The parameters of the dense network are analytic in those of the family. -/
private theorem analyticOnNhd_toDense_sta (κ : Fin L → LayerSpec T d) {c : V → ConnIdx L → ℝ}
    (hc : AnalyticOnNhd ℝ c Set.univ) :
    AnalyticOnNhd ℝ (toDense_sta (dIn := dIn) (dOut := dOut) κ c) Set.univ := by
  have hfst : AnalyticOnNhd ℝ
      (fun θ : NetParams d dIn dOut (LayerWts κ × V) => θ.1) Set.univ := analyticOnNhd_fst
  have hsnd : AnalyticOnNhd ℝ
      (fun θ : NetParams d dIn dOut (LayerWts κ × V) => θ.2.2) Set.univ :=
    analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have hmid : AnalyticOnNhd ℝ
      (fun θ : NetParams d dIn dOut (LayerWts κ × V) => θ.2.1) Set.univ :=
    analyticOnNhd_fst.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have hw : AnalyticOnNhd ℝ
      (fun θ : NetParams d dIn dOut (LayerWts κ × V) => θ.2.1.1) Set.univ :=
    analyticOnNhd_fst.comp hmid (Set.mapsTo_univ _ _)
  have hv : AnalyticOnNhd ℝ
      (fun θ : NetParams d dIn dOut (LayerWts κ × V) => θ.2.1.2) Set.univ :=
    analyticOnNhd_snd.comp hmid (Set.mapsTo_univ _ _)
  exact hfst.prod ((hw.prod (hc.comp hv (Set.mapsTo_univ _ _))).prod hsnd)

omit [Fintype T] in
/-- The derivative of `toDense_sta`. -/
private theorem fderiv_toDense_sta (κ : Fin L → LayerSpec T d) {c : V → ConnIdx L → ℝ}
    (hc : AnalyticOnNhd ℝ c Set.univ) (θ η : NetParams d dIn dOut (LayerWts κ × V)) :
    fderiv ℝ (toDense_sta (dIn := dIn) (dOut := dOut) κ c) θ η
      = toDenseLin_sta κ (fderiv ℝ c θ.2.1.2).toLinearMap η := by
  -- along the line through `θ` along `η`, component by component
  have h1 := (analyticOnNhd_toDense_sta (dIn := dIn) (dOut := dOut) κ hc θ
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_line_sta θ η) (by rw [zero_smul, add_zero])
  have h2 : HasDerivAt (fun s : ℝ => c (θ.2.1.2 + s • η.2.1.2))
      (fderiv ℝ c θ.2.1.2 η.2.1.2) 0 :=
    (hc θ.2.1.2 (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (hasDerivAt_line_sta θ.2.1.2 η.2.1.2) (by rw [zero_smul, add_zero])
  exact h1.unique ((hasDerivAt_line_sta θ.1 η.1).prodMk
    (((hasDerivAt_line_sta θ.2.1.1 η.2.1.1).prodMk h2).prodMk (hasDerivAt_line_sta θ.2.2 η.2.2)))

/-- The family is analytic in its parameters. -/
theorem analyticOnNhd_connFam_sta {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {c : V → ConnIdx L → ℝ} (hc : AnalyticOnNhd ℝ c Set.univ)
    (x : Matrix T dIn ℝ) :
    AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (LayerWts κ × V) => connFam_sta κ χ c θ x)
      Set.univ :=
  (analyticOnNhd_denseFam hκ hχ x).comp (analyticOnNhd_toDense_sta κ hc) (Set.mapsTo_univ _ _)

/-- **The flat directions of the family:** "A direction `(θ̇, 𝔭̇)` of the network with
hyper-connections is flat if and only if `(θ̇, DC(𝔭)[𝔭̇])` is flat for the dense network." -/
private theorem flatOf_connFam_sta {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {c : V → ConnIdx L → ℝ} (hc : AnalyticOnNhd ℝ c Set.univ)
    (θ : NetParams d dIn dOut (LayerWts κ × V)) :
    flatOf (connFam_sta κ χ c) θ = (flatOf (denseFam κ χ) (toDense_sta κ c θ)).comap
      (toDenseLin_sta κ (fderiv ℝ c θ.2.1.2).toLinearMap) := by
  ext η
  rw [Submodule.mem_comap, mem_flatOf, mem_flatOf]
  refine forall_congr' fun x => ?_
  -- the chain rule
  have h1 := ((analyticOnNhd_denseFam (dOut := dOut) hκ hχ x (toDense_sta κ c θ)
    (Set.mem_univ _)).differentiableAt.hasFDerivAt).comp θ
    (analyticOnNhd_toDense_sta κ hc θ (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h2 : fderiv ℝ (fun θ => connFam_sta κ χ c θ x) θ η
      = fderiv ℝ (fun θ => denseFam κ χ θ x) (toDense_sta κ c θ)
        (fderiv ℝ (toDense_sta κ c) θ η) := DFunLike.congr_fun h1.fderiv η
  rw [h2, fderiv_toDense_sta κ hc]

end Family

/-- The dimension of the preimage of a space `S` under a linear map: the kernel and the part of `S`
in the range. -/
private theorem finrank_comap_sta {P Q : Type*} [AddCommGroup P] [Module ℝ P]
    [FiniteDimensional ℝ P] [AddCommGroup Q] [Module ℝ Q] (f : P →ₗ[ℝ] Q) (S : Submodule ℝ Q) :
    Module.finrank ℝ (S.comap f) = Module.finrank ℝ (LinearMap.ker f)
      + Module.finrank ℝ (S ⊓ LinearMap.range f : Submodule ℝ Q) := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict (S.comap f))
  have h1 : LinearMap.range (f.domRestrict (S.comap f)) = S ⊓ LinearMap.range f := by
    ext y
    constructor
    · rintro ⟨⟨p, hp⟩, rfl⟩
      exact ⟨hp, p, rfl⟩
    · rintro ⟨hy, p, rfl⟩
      exact ⟨⟨p, hy⟩, rfl⟩
  have h2 : Module.finrank ℝ (LinearMap.ker (f.domRestrict (S.comap f)))
      = Module.finrank ℝ (LinearMap.ker f) := by
    rw [LinearMap.ker_domRestrict]
    have hle : LinearMap.ker f ≤ S.comap f := fun p hp => by
      rw [Submodule.mem_comap, LinearMap.mem_ker.1 hp]
      exact S.zero_mem
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  rw [h1, h2] at h
  omega

/-- **The count of the flat directions:** `dim v - rank Dc(v)` for the directions that do not move
the connections, and the flat directions of the dense network whose `Ċ` lies in the range of
`Dc(v)`. -/
theorem finrank_flatOf_connFam_sta {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {c : V → ConnIdx L → ℝ} (hc : AnalyticOnNhd ℝ c Set.univ)
    (θ : NetParams d dIn dOut (LayerWts κ × V)) :
    Module.finrank ℝ (flatOf (connFam_sta κ χ c) θ)
        + Module.finrank ℝ (LinearMap.range (fderiv ℝ c θ.2.1.2).toLinearMap)
      = Module.finrank ℝ V + Module.finrank ℝ
        (flatOf (denseFam κ χ) ((θ.1, (θ.2.1.1, c θ.2.1.2), θ.2.2) :
          NetParams d dIn dOut (LayerWts κ × (ConnIdx L → ℝ)))
          ⊓ (LinearMap.range (fderiv ℝ c θ.2.1.2).toLinearMap).comap (connProj κ) :
            Submodule ℝ _) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ c θ.2.1.2).toLinearMap
  -- the kernel is that of `Dc(v)`
  let ι : V →ₗ[ℝ] NetParams d dIn dOut (LayerWts κ × V) :=
    { toFun := fun v => (0, (0, v), 0)
      map_add' := fun v v' => Prod.ext (add_zero _).symm (Prod.ext (Prod.ext (add_zero _).symm rfl)
        (add_zero _).symm)
      map_smul' := fun r v => Prod.ext (smul_zero _).symm (Prod.ext
        (Prod.ext (smul_zero _).symm rfl) (smul_zero _).symm) }
  have hι : Function.Injective ι := fun v v' h =>
    congrArg (fun η : NetParams d dIn dOut (LayerWts κ × V) => η.2.1.2) h
  have h2 : LinearMap.ker (toDenseLin_sta (dIn := dIn) (dOut := dOut) κ
      (fderiv ℝ c θ.2.1.2).toLinearMap)
      = (LinearMap.ker (fderiv ℝ c θ.2.1.2).toLinearMap).map ι := by
    ext η
    constructor
    · intro hη
      have e : toDenseLin_sta (dIn := dIn) (dOut := dOut) κ
        (fderiv ℝ c θ.2.1.2).toLinearMap η = 0 := hη
      have e1 : η.1 = 0 := congrArg (fun η => η.1) e
      have e2 : η.2.1.1 = 0 := congrArg (fun η => η.2.1.1) e
      have e3 : fderiv ℝ c θ.2.1.2 η.2.1.2 = 0 := congrArg (fun η => η.2.1.2) e
      have e4 : η.2.2 = 0 := congrArg (fun η => η.2.2) e
      exact ⟨η.2.1.2, e3, Prod.ext e1.symm (Prod.ext (Prod.ext e2.symm rfl) e4.symm)⟩
    · rintro ⟨v, hv, rfl⟩
      exact Prod.ext rfl (Prod.ext (Prod.ext rfl hv) rfl)
  have h3 : Module.finrank ℝ (LinearMap.ker (toDenseLin_sta (dIn := dIn) (dOut := dOut) κ
      (fderiv ℝ c θ.2.1.2).toLinearMap))
      = Module.finrank ℝ (LinearMap.ker (fderiv ℝ c θ.2.1.2).toLinearMap) := by
    rw [h2]
    exact (Submodule.equivMapOfInjective ι hι _).finrank_eq.symm
  -- the range is given by `Ċ ∈ range Dc(v)`
  have h4 : LinearMap.range (toDenseLin_sta (dIn := dIn) (dOut := dOut) κ
      (fderiv ℝ c θ.2.1.2).toLinearMap)
      = (LinearMap.range (fderiv ℝ c θ.2.1.2).toLinearMap).comap
        (connProj (dIn := dIn) (dOut := dOut) κ) := by
    ext η
    constructor
    · rintro ⟨η, rfl⟩
      exact ⟨η.2.1.2, rfl⟩
    · rintro ⟨v, hv⟩
      exact ⟨(η.1, (η.2.1.1, v), η.2.2), Prod.ext rfl (Prod.ext (Prod.ext rfl hv) rfl)⟩
  rw [flatOf_connFam_sta hκ hχ hc, finrank_comap_sta, h3, h4]
  unfold toDense_sta
  omega

/-! ### The dimension of the flat directions near a point -/

omit [Fintype dIn] in
/-- **The flat directions are upper semicontinuous:** near `p₀` they form a space of at most the
dimension at `p₀`, for a family that is analytic in the parameters. -/
theorem eventually_finrank_flatOf_le_sta {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] (F : P → Matrix T dIn ℝ → Matrix T dOut ℝ)
    (hF : ∀ x, AnalyticOnNhd ℝ (fun q => F q x) Set.univ) (p₀ : P) :
    ∀ᶠ p in nhds p₀, Module.finrank ℝ (flatOf F p) ≤ Module.finrank ℝ (flatOf F p₀) := by
  -- the ranks in the definition of the functional dimension are bounded
  have hb : ∀ p, BddAbove {r : ℕ | ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      r = Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p).toLinearMap)} := by
    intro p
    refine ⟨Module.finrank ℝ P, ?_⟩
    rintro _ ⟨n, X, rfl⟩
    exact LinearMap.finrank_range_le _
  -- a batch `X` on which the rank at `p₀` is the functional dimension at `p₀`
  obtain ⟨n, X, hX⟩ : ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), Skips.funDimOf F p₀
      = Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p₀).toLinearMap) :=
    Nat.sSup_mem (s := {r : ℕ | ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      r = Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p₀).toLinearMap)})
      ⟨_, 0, fun i => i.elim0, rfl⟩ (hb p₀)
  have hG : AnalyticOnNhd ℝ (fun q : P => fun i : Fin n => F q (X i)) Set.univ :=
    fun q hq => AnalyticAt.pi fun i => hF (X i) q hq
  -- the rank on `X` is lower semicontinuous
  have hcont := (hG.fderiv p₀ (Set.mem_univ _)).continuousAt
  have hopen := (isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := P) (F := Fin n → Matrix T dOut ℝ)
    (Skips.funDimOf F p₀)).mem_nhds (x := fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p₀)
    (by
      show ((Skips.funDimOf F p₀ : ℕ) : Cardinal) ≤ LinearMap.rank _
      rw [hX, LinearMap.rank, ← Module.finrank_eq_rank])
  filter_upwards [hcont hopen] with p hp
  have h1 : Skips.funDimOf F p₀ ≤ Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p).toLinearMap) := by
    have h : ((Skips.funDimOf F p₀ : ℕ) : Cardinal) ≤ LinearMap.rank _ := hp
    rw [LinearMap.rank, ← Module.finrank_eq_rank, Nat.cast_le] at h
    exact h
  have h2 : Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p).toLinearMap) ≤ Skips.funDimOf F p :=
    le_csSup (hb p) ⟨n, X, rfl⟩
  have h3 := funDimOf_add_finrank_flatOf F p fun x => (hF x p (Set.mem_univ _)).differentiableAt
  have h4 := funDimOf_add_finrank_flatOf F p₀ fun x => (hF x p₀ (Set.mem_univ _)).differentiableAt
  omega

end HyperLatent
