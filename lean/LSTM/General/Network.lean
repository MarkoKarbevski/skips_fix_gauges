import LSTM.General.Tail

/-!
# Networks of any layers with any skips

Paper, equation (2): "A network of `L` layers maps `x` to `y` by `h_0 = x E`,
`h_ℓ = h_{ℓ-1} A_ℓ + 𝓛_ℓ(χ(h_{ℓ-1}))`, `y = χ(h_L) D`", here for `L` abstract layers, `Block`s.

* `chainFam`: the network as a family of functions of its parameters.
* `exists_finrank_flatOf_chainFam_le`: the lower bound for the functional dimension, Appendix B.4.
* `ae_funDimOf_chainFam_le`: the upper bound, Appendix B.1.
* `ae_funDimOf_chainFam`: **Theorem 1 for abstract blocks:** at almost all weights the functional
  dimension is `Params - F dim 𝔤 - ∑ sym`, where `F` is the number of free segments.
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {d dIn dOut : Type} {L : ℕ}

/-- **The network** `y = χ(h_L) D`, with `h_0 = x E`, as a family of functions of its parameters.
The normalization `χ` is that of the readout; the blocks contain those of the layers. -/
noncomputable def chainFam [Fintype d] [Fintype dIn] (b : Fin L → Block d) (χ : Normalization)
    (T : ℕ) (θ : NetParams d dIn dOut (BlockWts b)) (x : Matrix (Fin T) dIn ℝ) :
    Matrix (Fin T) dOut ℝ :=
  χ.map (hidden b T θ.2.1 (x * θ.1) (Fin.last L)) * θ.2.2

variable [Fintype d]

variable [Fintype dIn] [Fintype dOut]

/-- The network is analytic in its parameters, for every input. -/
theorem analyticOnNhd_chainFam {b : Fin L → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos) (T : ℕ) (x : Matrix (Fin T) dIn ℝ) :
    AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (BlockWts b) => chainFam b χ T θ x)
      Set.univ := by
  have hw : ∀ ℓ, AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (BlockWts b) => θ.2.1 ℓ)
      Set.univ := fun ℓ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (b ℓ).Wt) ℓ).analyticOnNhd _).comp
      analyticOnNhd_netMid (Set.mapsTo_univ _ _)
  exact Skips.analyticOnNhd_matrix_mul ((Normalization.analyticOnNhd_map hχ).comp
    (analyticOnNhd_hidden (fun ℓ => hb ℓ T) hw
      (Skips.analyticOnNhd_matrix_mul analyticOnNhd_const analyticOnNhd_netE) (Fin.last L))
    (Set.mapsTo_univ _ _)) analyticOnNhd_netD

/-- **From the first hidden state to the embedding:** if `E` has rank `d` and the derivative of the
output in the first hidden state is injective somewhere, the flat directions of the network are
given by the pairs of equation (16). -/
private theorem finrank_flatOf_chainFam_le {b : Fin L → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos) (θ : NetParams d dIn dOut (BlockWts b))
    (hE : θ.1.rank = Fintype.card d)
    (hreg : (tailRest b (Rest.readout χ θ.2.2) θ.2.1).Regular) :
    Module.finrank ℝ (flatOf (fun θ (x : Matrix (Fin 2) dIn ℝ) => chainFam b χ 2 θ x) θ)
      ≤ Module.finrank ℝ (tailRest b (Rest.readout χ θ.2.2) θ.2.1).pairs := by
  classical
  obtain ⟨Ep, hEp⟩ : ∃ Ep : Matrix d dIn ℝ, Ep * θ.1 = 1 :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.1
      (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
  let r : Rest (Fin 2) d := Rest.readout χ θ.2.2
  -- the state `χ(h_L)` as a function of the weights and the first hidden state
  let S : BlockWts b × Matrix (Fin 2) d ℝ → Matrix (Fin 2) d ℝ := fun z =>
    χ.map (hidden b 2 z.1 z.2 (Fin.last L))
  have hS : AnalyticOnNhd ℝ S Set.univ := by
    have hw : ∀ ℓ, AnalyticOnNhd ℝ (fun z : BlockWts b × Matrix (Fin 2) d ℝ => z.1 ℓ)
        Set.univ := fun ℓ =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (b ℓ).Wt) ℓ).analyticOnNhd _).comp
        analyticOnNhd_fst (Set.mapsTo_univ _ _)
    exact (Normalization.analyticOnNhd_map hχ).comp
      (analyticOnNhd_hidden (fun ℓ => hb ℓ 2) hw analyticOnNhd_snd (Fin.last L))
      (Set.mapsTo_univ _ _)
  have hSD : AnalyticOnNhd ℝ (fun z => S z * θ.2.2) Set.univ :=
    Skips.analyticOnNhd_matrix_mul hS analyticOnNhd_const
  -- the equation of a flat direction, by the chain rule
  have hflat : ∀ η ∈ flatOf (fun θ (x : Matrix (Fin 2) dIn ℝ) => chainFam b χ 2 θ x) θ,
      ∀ x : Matrix (Fin 2) dIn ℝ,
        fderiv ℝ (fun h => S (θ.2.1, h) * θ.2.2) (x * θ.1) (x * η.1)
          + (fderiv ℝ (fun w' => S (w', x * θ.1) * θ.2.2) θ.2.1 η.2.1
            + S (θ.2.1, x * θ.1) * η.2.2) = 0 := by
    intro η hη x
    have h1 : HasDerivAt (fun s : ℝ => chainFam b χ 2 (θ + s • η) x) _ 0 :=
      hasDerivAt_comp_line (F := fun θ => chainFam b χ 2 θ x)
        ((analyticOnNhd_chainFam hb hχ 2 x) _ (Set.mem_univ _)).differentiableAt η
    have h1' := h1.congr_deriv (mem_flatOf.1 hη x)
    have hu : HasDerivAt (fun s : ℝ => x * (θ.1 + s • η.1)) (x * η.1) 0 := by
      have h := hasDerivAt_matrix_mul (hasDerivAt_const (0 : ℝ) x) (hasDerivAt_line θ.1 η.1)
      rw [Matrix.zero_mul, zero_add] at h
      exact h
    -- the motion of `χ(h_L)`, and its product with the readout
    have hz := (hasDerivAt_line θ.2.1 η.2.1).prodMk hu
    have h2 := (hS (θ.2.1 + (0 : ℝ) • η.2.1, x * (θ.1 + (0 : ℝ) • η.1))
      (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hz
    have h3 := hasDerivAt_matrix_mul h2 (hasDerivAt_line θ.2.2 η.2.2)
    have h4 := hasDerivAt_matrix_mul h2 (hasDerivAt_const (0 : ℝ) θ.2.2)
    have h5 := hasDerivAt_comp_prod (F := fun z => S z * θ.2.2)
      (hSD _ (Set.mem_univ _)).differentiableAt (hasDerivAt_line θ.2.1 η.2.1) hu
    have h6 := h1'.unique h3
    have h7 := h5.unique h4
    simp only [Function.comp_apply, zero_smul, add_zero, Matrix.mul_zero] at h6 h7
    have h8 : ∀ a c e : Matrix (Fin 2) dOut ℝ, c + a + e = 0 → a + (c + e) = 0 :=
      fun a c e h => by rw [← add_assoc, add_comm a c, h]
    exact h8 _ _ _ ((congrArg (· + S (θ.2.1, x * θ.1) * η.2.2) h7).trans h6.symm)
  -- `Ė = E Z` with `Z = E⁺ Ė`
  have hEZ : ∀ η ∈ flatOf (fun θ (x : Matrix (Fin 2) dIn ℝ) => chainFam b χ 2 θ x) θ,
      η.1 = θ.1 * (Ep * η.1) := by
    intro η hη
    obtain ⟨h, hh⟩ := hreg
    have hh' : Function.Injective (fderiv ℝ (fun h => S (θ.2.1, h) * θ.2.2) h) := hh
    refine sub_eq_zero.1 (eq_zero_of_forall_mul_eq_zero (T := Fin 2) fun y => ?_)
    -- the input `y - y E E⁺` does not change the first hidden state
    have h0 : (y - y * θ.1 * Ep) * θ.1 = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (y * θ.1), hEp, Matrix.mul_one, sub_self]
    have h1 := hflat η hη (h * Ep)
    have h2 := hflat η hη (h * Ep + (y - y * θ.1 * Ep))
    have h3 : h * Ep * θ.1 = h := by rw [Matrix.mul_assoc, hEp, Matrix.mul_one]
    rw [Matrix.add_mul (h * Ep) _ θ.1, h0, add_zero, h3, Matrix.add_mul, map_add] at h2
    rw [h3] at h1
    have h4 : fderiv ℝ (fun h => S (θ.2.1, h) * θ.2.2) h ((y - y * θ.1 * Ep) * η.1) = 0 := by
      rw [add_right_comm, h1, zero_add] at h2
      exact h2
    have h5 : (y - y * θ.1 * Ep) * η.1 = 0 := (injective_iff_map_eq_zero _).1 hh' _ h4
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul]
    exact h5
  -- the linear map `(Ė, ẇ, Ḋ) ↦ (E⁺ Ė, (ẇ, Ḋ))`
  let l : flatOf (fun θ (x : Matrix (Fin 2) dIn ℝ) => chainFam b χ 2 θ x) θ →ₗ[ℝ]
      (tailRest b (Rest.readout χ θ.2.2) θ.2.1).pairs :=
    { toFun := fun η => ⟨(Ep * (η : NetParams d dIn dOut (BlockWts b)).1,
          (η : NetParams d dIn dOut (BlockWts b)).2), fun h => by
        have h1 := hflat η η.2 (h * Ep)
        have h3 : h * Ep * θ.1 = h := by rw [Matrix.mul_assoc, hEp, Matrix.mul_one]
        rw [h3, Matrix.mul_assoc] at h1
        exact h1⟩
      map_add' := fun η η' => Subtype.ext (Prod.ext (Matrix.mul_add _ _ _) rfl)
      map_smul' := fun c η => Subtype.ext (Prod.ext (Matrix.mul_smul _ _ _) rfl) }
  refine LinearMap.finrank_le_finrank_of_injective (f := l) fun η η' h => ?_
  have h1 : Ep * (η : NetParams d dIn dOut (BlockWts b)).1
      = Ep * (η' : NetParams d dIn dOut (BlockWts b)).1 := congrArg (fun z => z.1.1) h
  have h2 : (η : NetParams d dIn dOut (BlockWts b)).2
      = (η' : NetParams d dIn dOut (BlockWts b)).2 := congrArg (fun z => z.1.2) h
  refine Subtype.ext (Prod.ext ?_ h2)
  exact (hEZ η η.2).trans ((congrArg (θ.1 * ·) h1).trans (hEZ η' η'.2).symm)

/-- **The lower bound for the functional dimension:** for two tokens there are weights at which the
flat directions form a space of dimension at most `F dim 𝔤 + ∑ sym`. -/
theorem exists_finrank_flatOf_chainFam_le {b : Fin L → Block d} {κ : Fin L → Link}
    {sym : Fin L → ℕ} {χ : Normalization} (hχ : χ.Pos)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) (hp : ∀ ℓ, (b ℓ).Passes (χ.dim (Fintype.card d)) (κ ℓ) (sym ℓ)) :
    ∃ θ : NetParams d dIn dOut (BlockWts b),
      Module.finrank ℝ (flatOf (fun θ (x : Matrix (Fin 2) dIn ℝ) => chainFam b χ 2 θ x) θ)
        ≤ freeSegments κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ := by
  obtain ⟨D', hD'⟩ := (generically_rank_eq_card hOut).exists_mem
  obtain ⟨E, hE⟩ := (generically_rank_eq_card hIn).exists_mem
  obtain ⟨h1, h2, h3, h4⟩ := readout_props hχ (D := D'ᵀ) (by rw [Matrix.rank_transpose, hD'])
  obtain ⟨w, hreg, hP1, hP2, -⟩ := exists_tailRest h1 h2 h3 h4 b κ sym hb hp
  refine ⟨((E, w, D'ᵀ) : NetParams d dIn dOut (BlockWts b)),
    (finrank_flatOf_chainFam_le hb hχ (E, w, D'ᵀ) hE hreg).trans ?_⟩
  rw [freeSegments_eq]
  by_cases hf : firstFree κ
  · simpa only [hf, ite_true, add_mul, one_mul] using hP1 hf
  · simpa only [hf, ite_false, add_zero] using hP2 hf

/-- **The directions of the symmetries are flat:** one change of basis `Z_ℓ ∈ 𝔤` for every hidden
state, with `Ė = E Z_0`, `Ḋ = -Z_L D` and weights of the blocks that turn `Z_{ℓ-1}` into `Z_ℓ`. -/
private theorem fderiv_chainFam_eq_zero {b : Fin L → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos) (T : ℕ) (θ η : NetParams d dIn dOut (BlockWts b))
    {Z : Fin (L + 1) → Matrix d d ℝ} (hZ : Z (Fin.last L) ∈ χ.lie d) (hE : η.1 = θ.1 * Z 0)
    (hD : η.2.2 = -(Z (Fin.last L) * θ.2.2))
    (hstep : ∀ ℓ (h : Matrix (Fin T) d ℝ),
      fderiv ℝ (fun q => (b ℓ).out T q h) (θ.2.1 ℓ) (η.2.1 ℓ)
        + fderiv ℝ ((b ℓ).out T (θ.2.1 ℓ)) h (h * Z ℓ.castSucc)
          = (b ℓ).out T (θ.2.1 ℓ) h * Z ℓ.succ)
    (x : Matrix (Fin T) dIn ℝ) : fderiv ℝ (fun θ => chainFam b χ T θ x) θ η = 0 := by
  -- the line `γ` through `θ` along the direction, and its coordinates
  obtain ⟨γ, hγ0, hγ, hγE, hγw, hγD⟩ : ∃ γ : ℝ → NetParams d dIn dOut (BlockWts b), γ 0 = θ
      ∧ HasDerivAt γ η 0 ∧ HasDerivAt (fun s => (γ s).1) η.1 0
      ∧ (∀ ℓ, HasDerivAt (fun s => (γ s).2.1 ℓ) (η.2.1 ℓ) 0)
      ∧ HasDerivAt (fun s => (γ s).2.2) η.2.2 0 :=
    ⟨fun s => θ + s • η, by simp only [zero_smul, add_zero], hasDerivAt_line θ η,
      hasDerivAt_line θ.1 η.1, fun ℓ => hasDerivAt_line (θ.2.1 ℓ) (η.2.1 ℓ),
      hasDerivAt_line θ.2.2 η.2.2⟩
  -- the input `u = x E` moves along `u Z_0`
  have hu : HasDerivAt (fun s => x * (γ s).1) (x * (γ 0).1 * Z 0) 0 := by
    have h := hasDerivAt_matrix_mul (hasDerivAt_const (0 : ℝ) x) hγE
    refine h.congr_deriv ?_
    rw [Matrix.zero_mul, zero_add, hE, hγ0, Matrix.mul_assoc]
  -- so the last hidden state `h_L` moves along `h_L Z_L`, and `χ(h_L)` along `χ(h_L) Z_L`
  have hh := hasDerivAt_hidden (fun ℓ => hb ℓ T) hγw hu (by rw [hγ0]; exact hstep) (Fin.last L)
  have hv := ((Normalization.analyticOnNhd_map (T := Fin T) (d := d) hχ) _
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hh
  have hv' := hv.congr_deriv (Normalization.fderiv_map_mul_of_mem_lie hχ _ hZ)
  -- the output does not move: `χ(h_L) Z_L D - χ(h_L) Z_L D = 0`
  have ho := (hasDerivAt_matrix_mul hv' hγD).congr_deriv (g' := 0) (by
    rw [hD, Function.comp_apply, hγ0, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel])
  have hF := ((analyticOnNhd_chainFam hb hχ T x) (γ 0)
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  rw [hγ0] at hF
  exact hF.unique ho

/-- The embedding, as a linear map of the parameters. -/
private noncomputable def netE (b : Fin L → Block d) :
    NetParams d dIn dOut (BlockWts b) →L[ℝ] Matrix dIn d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- The weights of the block `ℓ`, as a linear map of the parameters. -/
private noncomputable def netWt (b : Fin L → Block d) (ℓ : Fin L) :
    NetParams d dIn dOut (BlockWts b) →L[ℝ] (b ℓ).Wt :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.2.1 ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Every weight of the block `ℓ` occurs. -/
private theorem netWt_surjective (b : Fin L → Block d) (ℓ : Fin L) :
    Function.Surjective (netWt (dIn := dIn) (dOut := dOut) b ℓ) := by
  classical
  exact fun q => ⟨(0, Pi.single (M := fun ℓ => (b ℓ).Wt) ℓ q, 0),
    Pi.single_eq_same (M := fun ℓ => (b ℓ).Wt) ℓ q⟩

/-- **The upper bound for the functional dimension:** at almost all weights the directions of the
symmetries, one `Z ∈ 𝔤` for every free segment and those inside the blocks, are flat and
independent. -/
theorem ae_funDimOf_chainFam_le {b : Fin L → Block d} {κ : Fin L → Link} {sym : Fin L → ℕ}
    {χ : Normalization} (hχ : χ.Pos) (T : ℕ) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hs : ∀ ℓ, (b ℓ).HasSymmetries (χ.lie d) (κ ℓ) (sym ℓ))
    (hp : ∀ ℓ, (b ℓ).Passes (χ.dim (Fintype.card d)) (κ ℓ) (sym ℓ))
    (μ : Measure (NetParams d dIn dOut (BlockWts b))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix (Fin T) dIn ℝ) => chainFam b χ T θ x) θ
        + (freeSegments κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
      ≤ Module.finrank ℝ (NetParams d dIn dOut (BlockWts b)) := by
  classical
  have hb := fun ℓ => (hs ℓ).analytic
  -- for almost all weights `E` has rank `d`, every block has its space of flat directions, and no
  -- change of basis of the output of a block is without effect
  have hgE : Generically fun θ : NetParams d dIn dOut (BlockWts b) =>
      θ.1.rank = Fintype.card d :=
    (generically_rank_eq_card hIn).comp_linearMap (netE b) fun E => ⟨(E, 0, 0), rfl⟩
  have hgw : Generically fun θ : NetParams d dIn dOut (BlockWts b) =>
      ∀ ℓ, ∃ V : Submodule ℝ (b ℓ).Wt, sym ℓ ≤ Module.finrank ℝ V
        ∧ ∀ η ∈ V, ∀ (T : ℕ) (h : Matrix (Fin T) d ℝ),
          fderiv ℝ (fun q' => (b ℓ).out T q' h) (θ.2.1 ℓ) η = 0 :=
    Generically.all fun ℓ => (hs ℓ).generic_flat.comp_linearMap (netWt b ℓ)
      (netWt_surjective b ℓ)
  have hgo : Generically fun θ : NetParams d dIn dOut (BlockWts b) =>
      ∀ ℓ, ∀ Z : Matrix d d ℝ, (∀ h, (b ℓ).out 2 (θ.2.1 ℓ) h * Z = 0) → Z = 0 :=
    Generically.all fun ℓ => (generically_out_mul_eq_zero (hb ℓ 2) (hp ℓ)).comp_linearMap
      (netWt b ℓ) (netWt_surjective b ℓ)
  obtain ⟨S, hS, hrel⟩ := exists_segments κ (χ.lie d)
  filter_upwards [((hgE.and hgw).and hgo).ae μ] with θ hθ
  obtain ⟨⟨hE, hV⟩, hO⟩ := hθ
  choose V hVdim hVflat using hV
  choose ρ hρ using fun ℓ => (hs ℓ).changeOfBasis (θ.2.1 ℓ)
  -- the matrix `Z_m` of the hidden state `m`, for one `ζ_k ∈ 𝔤` for every free segment
  let Z : ({k : Fin (L + 1) // StartsSegment κ k ∧ FreeFrom κ k} → χ.lie d) →
      Fin (L + 1) → Matrix d d ℝ := fun ζ m => (S ζ m : Matrix d d ℝ)
  have hZa : ∀ ζ ζ' m, Z (ζ + ζ') m = Z ζ m + Z ζ' m := fun ζ ζ' m => by
    simp only [Z, map_add, Pi.add_apply, Submodule.coe_add]
  have hZs : ∀ (c : ℝ) ζ m, Z (c • ζ) m = c • Z ζ m := fun c ζ m => by
    simp only [Z, map_smul, Pi.smul_apply, Submodule.coe_smul]
  -- the directions of these matrices and of `σ_ℓ ∈ V_ℓ`
  let Φ : (({k : Fin (L + 1) // StartsSegment κ k ∧ FreeFrom κ k} → χ.lie d) × ∀ ℓ, V ℓ) →ₗ[ℝ]
      NetParams d dIn dOut (BlockWts b) :=
    { toFun := fun p => (θ.1 * Z p.1 0,
        fun ℓ => ρ ℓ (Z p.1 ℓ.castSucc, Z p.1 ℓ.succ) + (p.2 ℓ : (b ℓ).Wt),
        -(Z p.1 (Fin.last L) * θ.2.2))
      map_add' := fun p p' => by
        refine Prod.ext ?_ (Prod.ext (funext fun ℓ => ?_) ?_)
        · exact (congrArg (θ.1 * ·) (hZa p.1 p'.1 0)).trans (Matrix.mul_add _ _ _)
        · show ρ ℓ (Z (p.1 + p'.1) ℓ.castSucc, Z (p.1 + p'.1) ℓ.succ)
            + ((p.2 ℓ : (b ℓ).Wt) + (p'.2 ℓ : (b ℓ).Wt))
            = (ρ ℓ (Z p.1 ℓ.castSucc, Z p.1 ℓ.succ) + (p.2 ℓ : (b ℓ).Wt))
              + (ρ ℓ (Z p'.1 ℓ.castSucc, Z p'.1 ℓ.succ) + (p'.2 ℓ : (b ℓ).Wt))
          rw [hZa, hZa, ← Prod.mk_add_mk, map_add, add_add_add_comm]
        · show -(Z (p.1 + p'.1) (Fin.last L) * θ.2.2)
            = -(Z p.1 (Fin.last L) * θ.2.2) + -(Z p'.1 (Fin.last L) * θ.2.2)
          rw [hZa, Matrix.add_mul, neg_add]
      map_smul' := fun c p => by
        refine Prod.ext ?_ (Prod.ext (funext fun ℓ => ?_) ?_)
        · exact (congrArg (θ.1 * ·) (hZs c p.1 0)).trans (Matrix.mul_smul _ _ _)
        · show ρ ℓ (Z (c • p.1) ℓ.castSucc, Z (c • p.1) ℓ.succ) + c • (p.2 ℓ : (b ℓ).Wt)
            = c • (ρ ℓ (Z p.1 ℓ.castSucc, Z p.1 ℓ.succ) + (p.2 ℓ : (b ℓ).Wt))
          rw [hZs, hZs, ← Prod.smul_mk, map_smul, smul_add]
        · show -(Z (c • p.1) (Fin.last L) * θ.2.2) = c • -(Z p.1 (Fin.last L) * θ.2.2)
          rw [hZs, Matrix.smul_mul, smul_neg] }
  -- the motion of the block `ℓ` along these directions
  have hmove : ∀ p ℓ (T : ℕ) (h : Matrix (Fin T) d ℝ),
      fderiv ℝ (fun q => (b ℓ).out T q h) (θ.2.1 ℓ) ((Φ p).2.1 ℓ)
        + fderiv ℝ ((b ℓ).out T (θ.2.1 ℓ)) h (h * Z p.1 ℓ.castSucc)
          = (b ℓ).out T (θ.2.1 ℓ) h * Z p.1 ℓ.succ := by
    intro p ℓ T h
    show fderiv ℝ (fun q => (b ℓ).out T q h) (θ.2.1 ℓ)
      (ρ ℓ (Z p.1 ℓ.castSucc, Z p.1 ℓ.succ) + (p.2 ℓ : (b ℓ).Wt)) + _ = _
    rw [map_add, hVflat ℓ _ (p.2 ℓ).2 T h, add_zero]
    exact hρ ℓ _ (S p.1 ℓ.castSucc).2 _ (S p.1 ℓ.succ).2 (hrel p.1 ℓ) T h
  -- they are independent
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    have e : Φ p = 0 := LinearMap.mem_ker.1 hp
    obtain ⟨Ep, hEp⟩ : ∃ Ep : Matrix d dIn ℝ, Ep * θ.1 = 1 :=
      Matrix.vecMul_surjective_iff_exists_left_inverse.1
        (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
    have e1 : θ.1 * Z p.1 0 = 0 :=
      congrArg (fun η : NetParams d dIn dOut (BlockWts b) => η.1) e
    have e2 : ∀ ℓ, (Φ p).2.1 ℓ = 0 := fun ℓ =>
      congrArg (fun η : NetParams d dIn dOut (BlockWts b) => η.2.1 ℓ) e
    -- `Z_ℓ = 0`, one hidden state after the other
    have hY : ∀ ℓ, Z p.1 ℓ = 0 := by
      intro ℓ
      induction ℓ using Fin.induction with
      | zero => rw [← Matrix.one_mul (Z p.1 0), ← hEp, Matrix.mul_assoc, e1, Matrix.mul_zero]
      | succ ℓ ih =>
        refine hO ℓ _ fun h => ?_
        rw [← hmove p ℓ 2 h, e2 ℓ, ih, Matrix.mul_zero, map_zero, map_zero, add_zero]
    have h1 : p.1 = 0 := hS (by
      rw [map_zero]
      exact funext fun ℓ => Subtype.ext (hY ℓ))
    refine Prod.ext h1 (funext fun ℓ => Subtype.ext ?_)
    have h : ρ ℓ (Z p.1 ℓ.castSucc, Z p.1 ℓ.succ) + (p.2 ℓ : (b ℓ).Wt) = 0 := e2 ℓ
    rw [hY, hY, Prod.mk_zero_zero, map_zero, zero_add] at h
    exact h
  -- they are flat
  have hflat : ∀ η ∈ LinearMap.range Φ, ∀ x : Matrix (Fin T) dIn ℝ,
      fderiv ℝ (fun θ' => chainFam b χ T θ' x) θ η = 0 := by
    rintro _ ⟨p, rfl⟩ x
    exact fderiv_chainFam_eq_zero hb hχ T θ (Φ p) (Z := Z p.1) (S p.1 (Fin.last L)).2 rfl rfl
      (fun ℓ => hmove p ℓ T) x
  -- the count of the directions
  have hdim : freeSegments κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ
      ≤ Module.finrank ℝ (LinearMap.range Φ) := by
    have hF : freeSegments κ = Fintype.card {k : Fin (L + 1) // StartsSegment κ k ∧ FreeFrom κ k} :=
      Nat.card_eq_fintype_card
    rw [hF, LinearMap.finrank_range_of_inj hΦ, Module.finrank_prod, Module.finrank_pi_fintype,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Normalization.finrank_lie, smul_eq_mul]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun ℓ _ => hVdim ℓ) _
  have h := funDimOf_add_finrank_le (fun θ (x : Matrix (Fin T) dIn ℝ) => chainFam b χ T θ x) θ
    (fun x => (analyticOnNhd_chainFam hb hχ T x θ (Set.mem_univ _)).differentiableAt) _ hflat
  omega

omit [Fintype dOut] in
/-- **The first tokens of the output depend only on the first tokens of the input.** -/
private theorem chainFam_submatrix {b : Fin L → Block d} (χ : Normalization) {T T' : ℕ}
    (hT : T' ≤ T) (hc : ∀ ℓ (q : (b ℓ).Wt) (h : Matrix (Fin T) d ℝ),
      ((b ℓ).out T q h).submatrix (Fin.castLE hT) id
        = (b ℓ).out T' q (h.submatrix (Fin.castLE hT) id))
    (θ : NetParams d dIn dOut (BlockWts b)) (x : Matrix (Fin T) dIn ℝ) :
    (chainFam b χ T θ x).submatrix (Fin.castLE hT) id
      = chainFam b χ T' θ (x.submatrix (Fin.castLE hT) id) := by
  -- the same for the hidden states
  have h1 : ∀ ℓ, (hidden b T θ.2.1 (x * θ.1) ℓ).submatrix (Fin.castLE hT) id
      = hidden b T' θ.2.1 (x.submatrix (Fin.castLE hT) id * θ.1) ℓ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => rfl
    | succ ℓ ih => exact (hc ℓ _ _).trans (congrArg ((b ℓ).out T' (θ.2.1 ℓ)) ih)
  -- the normalization acts row by row
  have h2 : ∀ h : Matrix (Fin T) d ℝ, (χ.map h).submatrix (Fin.castLE hT) id
      = χ.map (h.submatrix (Fin.castLE hT) id) := fun h => by cases χ <;> rfl
  have h3 := (h2 _).trans (congrArg χ.map (h1 (Fin.last L)))
  exact congrArg (· * θ.2.2) h3

/-- **A direction that is flat for `T` tokens is flat for fewer tokens,** if the blocks are
causal. -/
private theorem flatOf_chainFam_le {b : Fin L → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos) {T T' : ℕ} (hT : T' ≤ T)
    (hc : ∀ ℓ (q : (b ℓ).Wt) (h : Matrix (Fin T) d ℝ),
      ((b ℓ).out T q h).submatrix (Fin.castLE hT) id
        = (b ℓ).out T' q (h.submatrix (Fin.castLE hT) id))
    (θ : NetParams d dIn dOut (BlockWts b)) :
    flatOf (fun θ (x : Matrix (Fin T) dIn ℝ) => chainFam b χ T θ x) θ
      ≤ flatOf (fun θ (x : Matrix (Fin T') dIn ℝ) => chainFam b χ T' θ x) θ := by
  classical
  intro η hη
  refine mem_flatOf.2 fun x' => ?_
  -- the input `x'` with further tokens
  let x : Matrix (Fin T) dIn ℝ := Matrix.of fun t j =>
    if ht : (t : ℕ) < T' then x' ⟨t, ht⟩ j else 0
  have hx : x.submatrix (Fin.castLE hT) id = x' := by
    ext t j
    exact dite_eq_left t.2
  -- the first rows, as a linear map of the output
  let l : Matrix (Fin T) dOut ℝ →L[ℝ] Matrix (Fin T') dOut ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun y => y.submatrix (Fin.castLE hT) id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 : (fun θ => chainFam b χ T' θ x') = fun θ => l (chainFam b χ T θ x) := by
    funext θ
    rw [← hx]
    exact (chainFam_submatrix χ hT hc θ x).symm
  have h2 := l.hasFDerivAt.comp θ
    (analyticOnNhd_chainFam hb hχ T x θ (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h3 : fderiv ℝ (fun θ => l (chainFam b χ T θ x)) θ η
      = l (fderiv ℝ (fun θ => chainFam b χ T θ x) θ η) := DFunLike.congr_fun h2.fderiv η
  show fderiv ℝ (fun θ => chainFam b χ T' θ x') θ η = 0
  rw [h1, h3, mem_flatOf.1 hη x, map_zero]

/-- **Theorem 1 for abstract blocks** (see the header). -/
theorem ae_funDimOf_chainFam {b : Fin L → Block d} {κ : Fin L → Link} {sym : Fin L → ℕ}
    {χ : Normalization} (hχ : χ.Pos) {T : ℕ} (hT : 2 ≤ T)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hs : ∀ ℓ, (b ℓ).HasSymmetries (χ.lie d) (κ ℓ) (sym ℓ))
    (hp : ∀ ℓ, (b ℓ).Passes (χ.dim (Fintype.card d)) (κ ℓ) (sym ℓ))
    (μ : Measure (NetParams d dIn dOut (BlockWts b))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (fun θ (x : Matrix (Fin T) dIn ℝ) => chainFam b χ T θ x) θ
        + (freeSegments κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
      = Module.finrank ℝ (NetParams d dIn dOut (BlockWts b)) := by
  have hb := fun ℓ => (hs ℓ).analytic
  -- weights at which the flat directions form a space of at most the claimed dimension
  obtain ⟨θ₀, h0⟩ := exists_finrank_flatOf_chainFam_le (dIn := dIn) (dOut := dOut) hχ hIn hOut hb hp
  have h1 := Submodule.finrank_mono (flatOf_chainFam_le (dIn := dIn) (dOut := dOut) hb hχ hT
    (fun ℓ => (hs ℓ).causal T 2 hT) θ₀)
  have h2 := funDimOf_add_finrank_flatOf
    (fun θ (x : Matrix (Fin T) dIn ℝ) => chainFam b χ T θ x) θ₀ fun x =>
      (analyticOnNhd_chainFam hb hχ T x _ (Set.mem_univ _)).differentiableAt
  -- the outputs are analytic in the weights, so the same bound holds for almost all weights
  filter_upwards [ae_funDimOf_chainFam_le hχ T hIn hs hp μ,
    ae_funDimOf_ge μ (fun θ (x : Matrix (Fin T) dIn ℝ) => chainFam b χ T θ x)
      (analyticOnNhd_chainFam hb hχ T) θ₀] with θ h3 h4
  omega

end LSTM
