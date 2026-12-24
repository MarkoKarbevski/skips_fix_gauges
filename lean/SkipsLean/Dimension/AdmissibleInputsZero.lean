import SkipsLean.Dimension.AdmissibleInputs
import SkipsLean.Lossless.RMSNormZero

/-!
# The functional dimension for RMSNorm with `ε = 0`: the inputs at which the network is defined

Paper (extended abstract), Appendix B: for `ε = 0` "a network is defined at the inputs at which no
row of a hidden state `h_0, …, h_L` vanishes, and the functional dimension is taken over these
inputs." The skips paper (Lemma G.1) and the dimension paper (Lemma H.1) state the equivalent forms
of the functional dimension, with these inputs, for all their blocks and also for `ε = 0`.

The lemma is proved in `Dimension/AdmissibleInputs.lean` for every set `Ω_θ` of inputs with the
property `SmoothInputs`. Here is this property for `Ω_θ = inputsDefined A S θ`, the inputs at which
the network is defined, with any real-analytic blocks, and for the inputs at which moreover no
hidden unit of a ReLU, ReLU² or ReGLU block sits at its kink. `funDimAdm_eq_funDim_of_batch`
compares the functional dimension over the inputs in `Ω_θ` with the one over all inputs, for which
the library states the values.
-/

namespace Skips

open Matrix MeasureTheory Filter
open scoped Matrix.Norms.Elementwise Topology

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

omit [Fintype T] [Fintype d] in
/-- The matrices without a zero row form an open set. -/
private theorem isOpen_rows_ne_zero_admz [Finite T] :
    IsOpen {h : Matrix T d ℝ | ∀ t, h t ≠ 0} := by
  have hrow : ∀ t, Continuous fun h : Matrix T d ℝ => h t := fun t => continuous_apply t
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun t => isOpen_ne_fun (hrow t) continuous_const

/-- **Real-analytic blocks, `ε = 0`.** -/
theorem smoothInputs_inputsDefined (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) :
    SmoothInputs (dIn := dIn) (dOut := dOut) A S (inputsDefined A S) := by
  -- `χ` is analytic at the matrices without a zero row, and the blocks everywhere
  have h := smoothInputs_of_isOpen (A := A) (dIn := dIn) (dOut := dOut) S
    {h | ∀ t, h t ≠ 0} isOpen_rows_ne_zero_admz (fun h hh => by
      rw [hχ]
      exact analyticAt_rmsNorm_zero h hh)
    (fun _ => Set.univ) (fun _ => isOpen_univ) fun ℓ M _ => hf ℓ M (Set.mem_univ M)
  simp only [Set.mem_univ, implies_true, Set.ofPred_true, Set.inter_univ] at h
  exact h

/-- At fixed weights the inputs at which the network is defined form an open set. -/
theorem isOpen_inputsDefined (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) :
    IsOpen (inputsDefined A S θ) :=
  (smoothInputs_inputsDefined A S hχ hf).isOpen.preimage (Continuous.prodMk_right θ)

/-- **A batch of inputs in `Ω_θ` on which the Jacobian has the rank `fd(θ)`,** the largest rank over
all batches, shows that the functional dimension with the inputs in `Ω_θ` is `fd(θ)` as well. -/
theorem funDimAdm_eq_funDim_of_batch {A : Arch T d L} {S : Fin L → Matrix d d ℝ}
    {Ω : Params A dIn dOut → Set (Matrix T dIn ℝ)} {θ : Params A dIn dOut} {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) (hX : ∀ i, X i ∈ Ω θ)
    (h : funDim A S θ ≤ jacobianRank A S X θ) : funDimAdm A S Ω θ = funDim A S θ := by
  refine le_antisymm ?_ (h.trans (le_csSup ⟨funDim A S θ, ?_⟩ ⟨n, X, hX, rfl⟩))
  · obtain ⟨m, Y, -, hY⟩ := exists_jacobianRank_eq_funDimAdm (A := A) (S := S) (Ω := Ω) θ
    exact hY ▸ jacobianRank_le_funDim θ Y
  · rintro _ ⟨m, Y, -, rfl⟩
    exact jacobianRank_le_funDim θ Y

variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
  (sees : T → T → Prop) [DecidableRel sees] {σ : ℝ → ℝ} (S : Fin L → Matrix d d ℝ)

/-- **Attention blocks with ReLU or ReLU² blocks, `ε = 0`.** -/
theorem smoothInputs_admissibleMlp_zero (hσ : ∀ z ≠ 0, AnalyticAt ℝ σ z) :
    SmoothInputs (Arch.attentionMlp (d := d) sees σ (rmsNorm 0) H dh hid) S
      (fun θ : Params _ dIn dOut =>
        inputsDefined _ S θ ∩ admissibleMlp sees σ (rmsNorm 0) S θ) := by
  -- `rmsNorm 0` is analytic at the matrices without a zero row
  exact smoothInputs_admissibleMlp_of_isOpen sees S hσ {h | ∀ t, h t ≠ 0}
    isOpen_rows_ne_zero_admz fun h hh => analyticAt_rmsNorm_zero h hh

/-- **Attention blocks with ReGLU blocks, `ε = 0`.** -/
theorem smoothInputs_admissibleGated_zero (hσ : ∀ z ≠ 0, AnalyticAt ℝ σ z) :
    SmoothInputs (Arch.attentionGated (d := d) sees σ (rmsNorm 0) H dh hid) S
      (fun θ : Params _ dIn dOut =>
        inputsDefined _ S θ ∩ admissibleGated sees σ (rmsNorm 0) S θ) := by
  -- `rmsNorm 0` is analytic at the matrices without a zero row
  exact smoothInputs_admissibleGated_of_isOpen sees S hσ {h | ∀ t, h t ≠ 0}
    isOpen_rows_ne_zero_admz fun h hh => analyticAt_rmsNorm_zero h hh

/-- **Attention blocks with ReLU blocks, `ε = 0`.** -/
theorem smoothInputs_relu_zero :
    SmoothInputs (Arch.attentionMlp (d := d) sees relu (rmsNorm 0) H dh hid) S
      (fun θ : Params _ dIn dOut =>
        inputsDefined _ S θ ∩ admissibleMlp sees relu (rmsNorm 0) S θ) :=
  smoothInputs_admissibleMlp_zero sees S fun _ hz => (analyticAt_relu_of_ne_zero hz).1

/-- **Attention blocks with ReLU² blocks, `ε = 0`.** -/
theorem smoothInputs_reluSq_zero :
    SmoothInputs (Arch.attentionMlp (d := d) sees reluSq (rmsNorm 0) H dh hid) S
      (fun θ : Params _ dIn dOut =>
        inputsDefined _ S θ ∩ admissibleMlp sees reluSq (rmsNorm 0) S θ) :=
  smoothInputs_admissibleMlp_zero sees S fun _ hz => (analyticAt_relu_of_ne_zero hz).2

/-- **Attention blocks with ReGLU blocks, `ε = 0`.** -/
theorem smoothInputs_reglu_zero :
    SmoothInputs (Arch.attentionGated (d := d) sees relu (rmsNorm 0) H dh hid) S
      (fun θ : Params _ dIn dOut =>
        inputsDefined _ S θ ∩ admissibleGated sees relu (rmsNorm 0) S θ) :=
  smoothInputs_admissibleGated_zero sees S fun _ hz => (analyticAt_relu_of_ne_zero hz).1

end Skips
