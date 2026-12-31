import SkipsLean.Dimension.DefinitionForms
import SkipsLean.Network.Transformer
import SkipsLean.Activations.ReLU

/-!
# The functional dimension of networks with ReLU, ReLU² or ReGLU layers

Paper (extended abstract): Appendix A.2.2, "Networks with ReLU, ReLU² or ReGLU layers".

* "Hidden unit `i` […] sits at its kink at `(θ, x)` if `z^ℓ(θ, x)_{t,i} = 0` for some token
  `t` […]",
  with the pre-activations `z^ℓ(θ, x) = χ(h_{ℓ-1}) W`, `W` the read of a ReLU or ReLU² layer and
  the gate matrix of a ReGLU layer. "The set of admissible inputs at `θ`", `Ω_θ`, holds the inputs
  "at which no hidden unit sits at its kink": `admissibleMlp`, `admissibleGated`. The network may
  also have attention layers.
* "The set `Ω_θ` is open, and an input admissible at `θ` is admissible at every `θ'` near `θ`. Near
  such a pair `(θ, x)` every hidden unit stays on one side of its kink, so `F` is real-analytic in
  `(θ, x)` there." `SmoothInputs`, `smoothInputs_admissibleMlp`, `smoothInputs_admissibleGated`.
* Definition "Functional dimension": "`fd_F(θ) = max_X rank DF_X(θ)`, where the maximum is over all
  batches `X` admissible at `θ`": `funDimAdm`. The flat directions and the Fisher information
  matrix "are defined […] with the admissible inputs in place of all inputs": `flatAdm`,
  `fisherMatrixAdm`.
* Lemma "ReLU, ReLU² and ReGLU layers": "[…] let `p` be a continuous probability density that is
  positive everywhere and for which `I_p(θ)` is finite. The following are equivalent: (i) `fd(θ) =
  r`; (ii) `dim 𝒦(θ) = P - r`; (iii) `rank I_p(θ) = r`. Moreover, some batch admissible at `θ`, of
  at most `max(fd(θ), 1)` inputs, attains the maximum in the definition of `fd(θ)`, and every `θ'`
  close enough to `θ` lies in `Θ` and has `fd(θ') ≥ fd(θ)`." `funDimAdm_eq_iff`,
  `rank_fisherMatrixAdm`, `exists_admissible_batch_card_le_funDimAdm`, `eventually_funDimAdm_ge`.
  Here `Θ` is the set of the `θ` with an admissible input, and a batch may be empty, so `fd(θ)`
  inputs are enough.
-/

namespace Skips

open Matrix MeasureTheory Filter
open scoped Matrix.Norms.Elementwise Topology

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

/-! ### The definitions, for any set of inputs that depends on the weights -/

section Definitions

variable (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
  (Ω : Params A dIn dOut → Set (Matrix T dIn ℝ))

/-- The set `Ω_θ` is open, also jointly in the weights and the input, and near a pair of weights
`θ` and an input in `Ω_θ` the output is real-analytic in both. -/
structure SmoothInputs : Prop where
  /-- the pairs `(θ, x)` with `x ∈ Ω_θ` form an open set -/
  isOpen : IsOpen {q : Params A dIn dOut × Matrix T dIn ℝ | q.2 ∈ Ω q.1}
  /-- near such a pair the output is analytic -/
  analyticAt : ∀ (θ : Params A dIn dOut), ∀ x ∈ Ω θ,
    AnalyticAt ℝ (fun q : Params A dIn dOut × Matrix T dIn ℝ => eval A S q.1 q.2) (θ, x)

/-- **Definition (Functional dimension):** the largest rank of the Jacobian on a finite batch of
inputs in `Ω_θ`. -/
noncomputable def funDimAdm (θ : Params A dIn dOut) : ℕ :=
  sSup {r : ℕ | ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ Ω θ) ∧ r = jacobianRank A S X θ}

/-- The flat directions, with the inputs in `Ω_θ`. -/
noncomputable def flatAdm (θ : Params A dIn dOut) : Submodule ℝ (Params A dIn dOut) :=
  ⨅ x ∈ Ω θ, LinearMap.ker (fderiv ℝ (fun θ' => eval A S θ' x) θ).toLinearMap

/-- The Fisher information matrix for the density `p`, with the integral over `Ω_θ`. -/
noncomputable def fisherMatrixAdm [DecidableEq (Params.Entry A dIn dOut)] (p : Matrix T dIn ℝ → ℝ)
    (θ : Params A dIn dOut) : Matrix (Params.Entry A dIn dOut) (Params.Entry A dIn dOut) ℝ :=
  Matrix.of fun e e' => ∫ x : T → dIn → ℝ in {x | Matrix.of x ∈ Ω θ}, (∑ t, ∑ o,
    entryDeriv A S θ e (Matrix.of x) t o * entryDeriv A S θ e' (Matrix.of x) t o) * p (Matrix.of x)

/-- The integrals in this matrix are finite. -/
def FisherFiniteAdm [DecidableEq (Params.Entry A dIn dOut)] (p : Matrix T dIn ℝ → ℝ)
    (θ : Params A dIn dOut) : Prop :=
  ∀ e e', IntegrableOn (fun x : T → dIn → ℝ => (∑ t, ∑ o,
    entryDeriv A S θ e (Matrix.of x) t o * entryDeriv A S θ e' (Matrix.of x) t o) * p (Matrix.of x))
    {x | Matrix.of x ∈ Ω θ}

end Definitions

/-! ### The lemma -/

section Lemma

variable {A : Arch T d L} {S : Fin L → Matrix d d ℝ}
  {Ω : Params A dIn dOut → Set (Matrix T dIn ℝ)}

/-- The set `Ω_θ` is open. -/
private theorem isOpen_slice_adm (hΩ : SmoothInputs A S Ω) (θ : Params A dIn dOut) :
    IsOpen (Ω θ) := by
  have h : Continuous fun x : Matrix T dIn ℝ => ((θ, x) : Params A dIn dOut × Matrix T dIn ℝ) :=
    continuous_const.prodMk continuous_id
  exact hΩ.isOpen.preimage h

/-- At an input of `Ω_θ` the output is real-analytic in the weights at `θ`. -/
private theorem analyticAt_eval_adm (hΩ : SmoothInputs A S Ω) (θ : Params A dIn dOut)
    {x : Matrix T dIn ℝ} (hx : x ∈ Ω θ) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => eval A S θ' x) θ :=
  (hΩ.analyticAt θ x hx).curry_left

omit [Fintype T] in
/-- A direction is flat if and only if the derivative of the output at every input of `Ω_θ`
vanishes along it. -/
private theorem mem_flatAdm_adm (θ η : Params A dIn dOut) :
    η ∈ flatAdm A S Ω θ ↔ ∀ x ∈ Ω θ, fderiv ℝ (fun θ' => eval A S θ' x) θ η = 0 := by
  rw [flatAdm, Submodule.mem_iInf]
  refine forall_congr' fun x => ?_
  rw [Submodule.mem_iInf]
  exact Iff.rfl

/-- A direction is in the kernel of the Jacobian on a batch of inputs of `Ω_θ` if and only if the
derivative of the output at every input of the batch vanishes along it. -/
private theorem mem_ker_fderiv_evalBatch_adm (hΩ : SmoothInputs A S Ω) (θ : Params A dIn dOut)
    {n : ℕ} (X : Fin n → Matrix T dIn ℝ) (hX : ∀ i, X i ∈ Ω θ) (η : Params A dIn dOut) :
    η ∈ LinearMap.ker (fderiv ℝ (evalBatch A S X) θ).toLinearMap ↔
      ∀ i, fderiv ℝ (fun θ' => eval A S θ' (X i)) θ η = 0 := by
  -- the derivative of the outputs on the batch is the tuple of the derivatives of the outputs
  have h : fderiv ℝ (evalBatch A S X) θ =
      ContinuousLinearMap.pi fun i => fderiv ℝ (fun θ' => eval A S θ' (X i)) θ :=
    fderiv_pi fun i => (analyticAt_eval_adm hΩ θ (hX i)).differentiableAt
  rw [LinearMap.mem_ker]
  show fderiv ℝ (evalBatch A S X) θ η = 0 ↔ _
  rw [h]
  constructor
  · intro h0 i
    exact congr_fun h0 i
  · intro h0
    funext i
    exact h0 i

omit [Fintype T] in
/-- Rank–nullity for the Jacobian on a batch. -/
private theorem jacobianRank_add_ker_adm (θ : Params A dIn dOut) {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) :
    jacobianRank A S X θ +
        Module.finrank ℝ (LinearMap.ker (fderiv ℝ (evalBatch A S X) θ).toLinearMap) =
      Module.finrank ℝ (Params A dIn dOut) :=
  LinearMap.finrank_range_add_finrank_ker _

/-- The ranks in the definition of `funDimAdm` are at most `P`. -/
private theorem bddAbove_funDimAdm_adm (θ : Params A dIn dOut) :
    BddAbove {r : ℕ | ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ Ω θ) ∧
      r = jacobianRank A S X θ} := by
  refine ⟨Module.finrank ℝ (Params A dIn dOut), ?_⟩
  rintro _ ⟨n, X, -, rfl⟩
  exact jacobianRank_le_finrank θ X

/-- The rank on an admissible batch is at most the functional dimension. -/
private theorem jacobianRank_le_funDimAdm_adm (θ : Params A dIn dOut) {n : ℕ}
    (X : Fin n → Matrix T dIn ℝ) (hX : ∀ i, X i ∈ Ω θ) :
    jacobianRank A S X θ ≤ funDimAdm A S Ω θ :=
  le_csSup (bddAbove_funDimAdm_adm θ) ⟨n, X, hX, rfl⟩

/-- The maximum in the definition is attained. -/
theorem exists_jacobianRank_eq_funDimAdm (θ : Params A dIn dOut) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i, X i ∈ Ω θ) ∧
      jacobianRank A S X θ = funDimAdm A S Ω θ := by
  -- the set of ranks is nonempty (the empty batch) and bounded by `P`: it contains its supremum
  obtain ⟨n, X, hX, h⟩ := Nat.sSup_mem (s := {r : ℕ | ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      (∀ i, X i ∈ Ω θ) ∧ r = jacobianRank A S X θ})
    ⟨_, 0, fun i => i.elim0, fun i => i.elim0, rfl⟩ (bddAbove_funDimAdm_adm θ)
  exact ⟨n, X, hX, h.symm⟩

/-- `fd(θ) + dim 𝒦(θ) = P`, with the inputs in `Ω_θ`: the kernel on every admissible batch contains
`𝒦(θ)`, and on some admissible batch it is `𝒦(θ)`. -/
private theorem funDimAdm_add_finrank_flatAdm_adm (hΩ : SmoothInputs A S Ω)
    (θ : Params A dIn dOut) :
    funDimAdm A S Ω θ + Module.finrank ℝ (flatAdm A S Ω θ) =
      Module.finrank ℝ (Params A dIn dOut) := by
  -- an admissible batch `X₀` of rank `P - dim 𝒦(θ)`
  obtain ⟨n₀, X₀, hX₀, h₀⟩ := exists_jacobianRank_add_finrank_flatOn (S := S) θ (Ω θ)
    fun x hx => (analyticAt_eval_adm hΩ θ hx).differentiableAt
  have h₀' : jacobianRank A S X₀ θ + Module.finrank ℝ (flatAdm A S Ω θ) =
    Module.finrank ℝ (Params A dIn dOut) := h₀
  have hge := jacobianRank_le_funDimAdm_adm (S := S) θ X₀ hX₀
  -- a batch that attains `fd(θ)`: its kernel contains `𝒦(θ)`
  obtain ⟨n, X, hX, h⟩ := exists_jacobianRank_eq_funDimAdm (A := A) (S := S) (Ω := Ω) θ
  have hle : flatAdm A S Ω θ ≤ LinearMap.ker (fderiv ℝ (evalBatch A S X) θ).toLinearMap :=
    fun η hη => (mem_ker_fderiv_evalBatch_adm hΩ θ X hX η).2 fun i =>
      (mem_flatAdm_adm θ η).1 hη (X i) (hX i)
  have h1 := Submodule.finrank_mono hle
  have h2 := jacobianRank_add_ker_adm (S := S) θ X
  omega

/-- **(i) and (ii):** the functional dimension is `r` if and only if the flat directions have
dimension `P - r`, for `r ≤ P`. -/
theorem funDimAdm_eq_iff (hΩ : SmoothInputs A S Ω) (θ : Params A dIn dOut) {r : ℕ}
    (hr : r ≤ Module.finrank ℝ (Params A dIn dOut)) :
    funDimAdm A S Ω θ = r ↔
      Module.finrank ℝ (flatAdm A S Ω θ) = Module.finrank ℝ (Params A dIn dOut) - r := by
  -- `fd(θ) + dim 𝒦(θ) = P`
  have h := funDimAdm_add_finrank_flatAdm_adm hΩ θ
  omega

/-- The derivative of the output along a fixed direction of the weights is a continuous function of
the input on `Ω_θ`: near `x₀ ∈ Ω_θ` it is `DF(θ, x) (η, 0)` for the output `F` as a function of
both. -/
private theorem continuousOn_dir_adm (hΩ : SmoothInputs A S Ω) (θ η : Params A dIn dOut) :
    ContinuousOn (fun x : Matrix T dIn ℝ => fderiv ℝ (fun θ' => eval A S θ' x) θ η) (Ω θ) := by
  intro x₀ hx₀
  have h1 := (hΩ.analyticAt θ x₀ hx₀).fderiv.continuousAt
  have h2 : ContinuousAt
      (fun x : Matrix T dIn ℝ => ((θ, x) : Params A dIn dOut × Matrix T dIn ℝ)) x₀ :=
    (continuous_const.prodMk continuous_id).continuousAt
  have h3 := (ContinuousAt.comp (f := fun x : Matrix T dIn ℝ =>
    ((θ, x) : Params A dIn dOut × Matrix T dIn ℝ)) (x := x₀) h1 h2).clm_apply
      (continuousAt_const (y := ((η, 0) : Params A dIn dOut × Matrix T dIn ℝ)))
  refine (h3.congr ?_).continuousWithinAt
  filter_upwards [(isOpen_slice_adm hΩ θ).mem_nhds hx₀] with x hx
  -- the chain rule for `θ' ↦ (θ', x)`
  have h4 : HasFDerivAt (fun θ' : Params A dIn dOut => (θ', x))
      (ContinuousLinearMap.inl ℝ (Params A dIn dOut) (Matrix T dIn ℝ)) θ :=
    hasFDerivAt_prodMk_left θ x
  have h5 := (hΩ.analyticAt θ x hx).differentiableAt.hasFDerivAt.comp θ h4
  exact (DFunLike.congr_fun h5.fderiv η).symm

omit [Fintype T] in
/-- The derivative along the direction with the entries `v` is `∑ v_e` times the derivative in the
entry `e`. -/
private theorem sum_entryDeriv_adm [DecidableEq (Params.Entry A dIn dOut)] (θ : Params A dIn dOut)
    (v : Params.Entry A dIn dOut → ℝ) (x : Matrix T dIn ℝ) (t : T) (o : dOut) :
    ∑ e, v e * entryDeriv A S θ e x t o =
      fderiv ℝ (fun θ' : Params A dIn dOut => eval A S θ' x) θ (Params.entryEquiv.symm v) t o := by
  -- the derivative after `entryEquiv⁻¹`, at the entry `(t, o)` of the output, is linear in `v`
  let l : (Params.Entry A dIn dOut → ℝ) →ₗ[ℝ] ℝ :=
    Matrix.entryLinearMap ℝ ℝ t o ∘ₗ
      (fderiv ℝ (fun θ' : Params A dIn dOut => eval A S θ' x) θ).toLinearMap ∘ₗ
      (Params.entryEquiv (A := A) (dIn := dIn) (dOut := dOut)).symm.toLinearMap
  have h := LinearMap.pi_apply_eq_sum_univ l v
  have h' : ∀ e : Params.Entry A dIn dOut,
      (fun j => if e = j then (1 : ℝ) else 0) = Pi.single e 1 := by
    intro e
    funext j
    rw [Pi.single_apply]
    simp only [eq_comm]
  simp only [h', smul_eq_mul] at h
  exact h.symm

/-- The Fisher information matrix applied to `v`: the entry `e` is the integral over `Ω_θ` of the
derivative in the entry `e` times the derivative along `v`. -/
private theorem fisher_mulVec_adm [DecidableEq (Params.Entry A dIn dOut)] (θ : Params A dIn dOut)
    {p : Matrix T dIn ℝ → ℝ} (hfin : FisherFiniteAdm A S Ω p θ)
    (v : Params.Entry A dIn dOut → ℝ) (e : Params.Entry A dIn dOut) :
    (IntegrableOn (fun x : T → dIn → ℝ => (∑ t, ∑ o, entryDeriv A S θ e (Matrix.of x) t o *
      fderiv ℝ (fun θ' : Params A dIn dOut => eval A S θ' (Matrix.of x)) θ
        (Params.entryEquiv.symm v) t o) * p (Matrix.of x)) {x | Matrix.of x ∈ Ω θ}) ∧
    (fisherMatrixAdm A S Ω p θ *ᵥ v) e = ∫ x : T → dIn → ℝ in {x | Matrix.of x ∈ Ω θ},
      (∑ t, ∑ o, entryDeriv A S θ e (Matrix.of x) t o *
        fderiv ℝ (fun θ' : Params A dIn dOut => eval A S θ' (Matrix.of x)) θ
          (Params.entryEquiv.symm v) t o) * p (Matrix.of x) := by
  -- the integrand is the sum over `e'` of `v e'` times the integrands of the matrix
  have h : (fun x : T → dIn → ℝ => (∑ t, ∑ o, entryDeriv A S θ e (Matrix.of x) t o *
      fderiv ℝ (fun θ' : Params A dIn dOut => eval A S θ' (Matrix.of x)) θ
        (Params.entryEquiv.symm v) t o) * p (Matrix.of x)) =
      fun x => ∑ e', (∑ t, ∑ o, entryDeriv A S θ e (Matrix.of x) t o *
        entryDeriv A S θ e' (Matrix.of x) t o) * p (Matrix.of x) * v e' := by
    funext x
    simp only [← sum_entryDeriv_adm, Finset.mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun e' _ => ?_
    ring
  rw [h]
  have hi : ∀ e' ∈ Finset.univ, Integrable (fun x : T → dIn → ℝ =>
      (∑ t, ∑ o, entryDeriv A S θ e (Matrix.of x) t o *
        entryDeriv A S θ e' (Matrix.of x) t o) * p (Matrix.of x) * v e')
      (volume.restrict {x | Matrix.of x ∈ Ω θ}) :=
    fun e' _ => Integrable.mul_const (hfin e e') (v e')
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun e' _ => (integral_mul_const _ _).symm

/-- **The kernel of the Fisher information matrix is the space of flat directions,** in the
coordinates given by the entries. -/
private theorem fisher_mulVec_eq_zero_iff_adm [DecidableEq (Params.Entry A dIn dOut)]
    (hΩ : SmoothInputs A S Ω) (θ : Params A dIn dOut) {p : Matrix T dIn ℝ → ℝ}
    (hpc : Continuous p) (hp : ∀ x, 0 < p x) (hfin : FisherFiniteAdm A S Ω p θ)
    (v : Params.Entry A dIn dOut → ℝ) :
    fisherMatrixAdm A S Ω p θ *ᵥ v = 0 ↔ Params.entryEquiv.symm v ∈ flatAdm A S Ω θ := by
  -- `G x` is the derivative of the output at `x` along `v`, continuous on the open set `Ω_θ`
  set G : Matrix T dIn ℝ → Matrix T dOut ℝ := fun x =>
    fderiv ℝ (fun θ' : Params A dIn dOut => eval A S θ' x) θ (Params.entryEquiv.symm v) with hG
  have hGc : ContinuousOn G (Ω θ) := continuousOn_dir_adm hΩ θ _
  let s : Set (T → dIn → ℝ) := {x | Matrix.of x ∈ Ω θ}
  have hs : IsOpen s := isOpen_slice_adm hΩ θ
  rw [mem_flatAdm_adm]
  constructor
  · intro h0
    -- `vᵀ I v = ∫ ‖G x‖² p x dx = 0`
    have hq : ∀ x : T → dIn → ℝ, ∑ e, v e * ((∑ t, ∑ o, entryDeriv A S θ e (Matrix.of x) t o *
        G (Matrix.of x) t o) * p (Matrix.of x)) =
        (∑ t, ∑ o, G (Matrix.of x) t o ^ 2) * p (Matrix.of x) := by
      intro x
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun o _ => ?_
      -- `∑ v_e` times the derivative in the entry `e` is `G x`
      have hs : ∑ e, v e * entryDeriv A S θ e (Matrix.of x) t o = G (Matrix.of x) t o :=
        sum_entryDeriv_adm θ v (Matrix.of x) t o
      calc ∑ e, v e * (entryDeriv A S θ e (Matrix.of x) t o * G (Matrix.of x) t o *
            p (Matrix.of x))
          = (∑ e, v e * entryDeriv A S θ e (Matrix.of x) t o) *
              (G (Matrix.of x) t o * p (Matrix.of x)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun e _ => by ring
        _ = G (Matrix.of x) t o ^ 2 * p (Matrix.of x) := by rw [hs]; ring
    have hi : ∀ e ∈ Finset.univ, Integrable (fun x : T → dIn → ℝ =>
        v e * ((∑ t, ∑ o, entryDeriv A S θ e (Matrix.of x) t o *
          G (Matrix.of x) t o) * p (Matrix.of x))) (volume.restrict s) :=
      fun e _ => Integrable.const_mul (fisher_mulVec_adm θ hfin v e).1 (v e)
    have hint : Integrable (fun x : T → dIn → ℝ =>
        (∑ t, ∑ o, G (Matrix.of x) t o ^ 2) * p (Matrix.of x)) (volume.restrict s) := by
      have h := integrable_finsetSum _ hi
      simpa only [hq] using h
    have hzero : ∫ x : T → dIn → ℝ in s,
        (∑ t, ∑ o, G (Matrix.of x) t o ^ 2) * p (Matrix.of x) = 0 := by
      have h := integral_finsetSum _ hi
      simp only [hq] at h
      rw [h]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [integral_const_mul]
      have h1 := (fisher_mulVec_adm θ hfin v e).2
      rw [h0, Pi.zero_apply] at h1
      exact mul_eq_zero_of_right _ h1.symm
    have hnn : ∀ x : T → dIn → ℝ, 0 ≤ (∑ t, ∑ o, G (Matrix.of x) t o ^ 2) * p (Matrix.of x) :=
      fun x => mul_nonneg (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun o _ => sq_nonneg _)
        (hp _).le
    have hae := (integral_eq_zero_iff_of_nonneg (fun x => hnn x) hint).1 hzero
    -- the integrand is continuous on the open set, so it vanishes on all of it
    have hcont : ContinuousOn (fun x : T → dIn → ℝ =>
        (∑ t, ∑ o, G (Matrix.of x) t o ^ 2) * p (Matrix.of x)) s := by
      have hGc' : ContinuousOn (fun x : T → dIn → ℝ => G (Matrix.of x)) s := hGc
      have h1 : ∀ t o, ContinuousOn (fun x : T → dIn → ℝ => G (Matrix.of x) t o) s := fun t o =>
        continuousOn_pi.1 (continuousOn_pi.1 hGc' t) o
      have h2 : Continuous fun x : T → dIn → ℝ => p (Matrix.of x) := hpc
      exact (continuousOn_finsetSum _ fun t _ => continuousOn_finsetSum _ fun o _ =>
        (h1 t o).pow 2).mul h2.continuousOn
    have hall := Measure.eqOn_open_of_ae_eq hae hs hcont continuousOn_const
    -- the density is positive, so `G = 0` there
    intro x hx
    have h1 : (∑ t, ∑ o, G x t o ^ 2) * p x = 0 := hall hx
    have h2 := (mul_eq_zero.1 h1).resolve_right (hp x).ne'
    show G x = 0
    ext t o
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
      Finset.sum_nonneg fun o _ => sq_nonneg (G x t o)).1 h2 t (Finset.mem_univ t)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun o _ => sq_nonneg (G x t o)).1 h3 o
      (Finset.mem_univ o)
    exact pow_eq_zero_iff two_ne_zero |>.1 h4
  · -- a flat direction makes every integrand `0` on `Ω_θ`
    intro h0
    funext e
    rw [(fisher_mulVec_adm θ hfin v e).2]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have h1 : G (Matrix.of x) = 0 := h0 _ hx
    show (∑ t, ∑ o, entryDeriv A S θ e (Matrix.of x) t o * G (Matrix.of x) t o) * _ = 0
    simp [h1]

/-- **(iii):** the Fisher information matrix has the functional dimension as its rank, for a
continuous density that is positive everywhere and for which the integrals are finite. -/
theorem rank_fisherMatrixAdm [DecidableEq (Params.Entry A dIn dOut)] (hΩ : SmoothInputs A S Ω)
    (θ : Params A dIn dOut) {p : Matrix T dIn ℝ → ℝ} (hpc : Continuous p) (hp : ∀ x, 0 < p x)
    (hfin : FisherFiniteAdm A S Ω p θ) :
    (fisherMatrixAdm A S Ω p θ).rank = funDimAdm A S Ω θ := by
  -- the kernel of the matrix is the image of the flat directions in the coordinates
  have hker : LinearMap.ker (fisherMatrixAdm A S Ω p θ).mulVecLin =
      (flatAdm A S Ω θ).map
        (Params.entryEquiv (A := A) (dIn := dIn) (dOut := dOut)).toLinearMap := by
    ext v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
      fisher_mulVec_eq_zero_iff_adm hΩ θ hpc hp hfin v]
    exact (Submodule.mem_map_equiv (e := Params.entryEquiv) (p := flatAdm A S Ω θ)).symm
  -- rank–nullity for the matrix, and `fd(θ) + dim 𝒦(θ) = P`
  have h1 := LinearMap.finrank_range_add_finrank_ker (fisherMatrixAdm A S Ω p θ).mulVecLin
  rw [hker, LinearEquiv.finrank_map_eq, Module.finrank_fintype_fun_eq_card,
    Params.card_entry] at h1
  have h2 := funDimAdm_add_finrank_flatAdm_adm hΩ θ
  have h3 : (fisherMatrixAdm A S Ω p θ).rank =
    Module.finrank ℝ (LinearMap.range (fisherMatrixAdm A S Ω p θ).mulVecLin) := rfl
  omega

/-- The greedy choice of a batch: for every `m` some admissible batch of at most `m` inputs has a
Jacobian of rank at least `min m (fd(θ))`. An input is added only if it raises the rank. -/
private theorem exists_batch_le_adm (hΩ : SmoothInputs A S Ω) (θ : Params A dIn dOut) (m : ℕ) :
    ∃ n ≤ m, ∃ X : Fin n → Matrix T dIn ℝ, (∀ i, X i ∈ Ω θ) ∧
      min m (funDimAdm A S Ω θ) ≤ jacobianRank A S X θ := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun i => i.elim0, fun i => i.elim0, by simp⟩
  | succ m ih =>
    obtain ⟨n, hn, X, hXΩ, hX⟩ := ih
    by_cases hlt : jacobianRank A S X θ < funDimAdm A S Ω θ
    · -- the batch with an input of `Ω_θ` added is admissible
      have hcons : ∀ x ∈ Ω θ, ∀ i, (Fin.cons x X : Fin (n + 1) → Matrix T dIn ℝ) i ∈ Ω θ := by
        intro x hx i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using hx
        · simpa only [Fin.cons_succ] using hXΩ j
      -- some input raises the rank: otherwise the kernel on `X` is flat at every input
      have hex : ∃ x ∈ Ω θ, jacobianRank A S X θ <
          jacobianRank A S (Fin.cons x X : Fin (n + 1) → Matrix T dIn ℝ) θ := by
        by_contra hno
        push Not at hno
        have hle : LinearMap.ker (fderiv ℝ (evalBatch A S X) θ).toLinearMap ≤
            flatAdm A S Ω θ := by
          intro η hη
          rw [mem_flatAdm_adm]
          intro x hx
          -- adding `x` to the batch can only shrink the kernel
          have hle' : LinearMap.ker (fderiv ℝ (evalBatch A S
                (Fin.cons x X : Fin (n + 1) → Matrix T dIn ℝ)) θ).toLinearMap ≤
              LinearMap.ker (fderiv ℝ (evalBatch A S X) θ).toLinearMap := by
            intro ξ hξ
            rw [mem_ker_fderiv_evalBatch_adm hΩ θ _ (hcons x hx)] at hξ
            rw [mem_ker_fderiv_evalBatch_adm hΩ θ X hXΩ]
            intro i
            simpa only [Fin.cons_succ] using hξ i.succ
          -- the rank is not larger, so the kernel stays the same
          have heq := Submodule.eq_of_le_of_finrank_le hle' (by
            have h1 := jacobianRank_add_ker_adm (S := S) θ X
            have h2 := jacobianRank_add_ker_adm (S := S) θ
              (Fin.cons x X : Fin (n + 1) → Matrix T dIn ℝ)
            have h3 := hno x hx
            omega)
          rw [← heq, mem_ker_fderiv_evalBatch_adm hΩ θ _ (hcons x hx)] at hη
          simpa only [Fin.cons_zero] using hη 0
        -- then the rank on `X` is `P - dim 𝒦(θ) = fd(θ)`
        have h1 := Submodule.finrank_mono hle
        have h2 := jacobianRank_add_ker_adm (S := S) θ X
        have h3 := funDimAdm_add_finrank_flatAdm_adm hΩ θ
        omega
      obtain ⟨x, hxΩ, hx⟩ := hex
      refine ⟨n + 1, by omega, Fin.cons x X, hcons x hxΩ, ?_⟩
      have h1 : m ≤ jacobianRank A S X θ := by
        rcases min_le_iff.1 hX with h | h
        · exact h
        · omega
      exact (min_le_left _ _).trans (by omega)
    · -- the rank is already the functional dimension
      exact ⟨n, by omega, X, hXΩ, (min_le_right _ _).trans (not_lt.1 hlt)⟩

/-- **"Moreover":** some admissible batch of at most `fd(θ)` inputs attains the functional
dimension. -/
theorem exists_admissible_batch_card_le_funDimAdm (hΩ : SmoothInputs A S Ω)
    (θ : Params A dIn dOut) :
    ∃ n ≤ funDimAdm A S Ω θ, ∃ X : Fin n → Matrix T dIn ℝ, (∀ i, X i ∈ Ω θ) ∧
      jacobianRank A S X θ = funDimAdm A S Ω θ := by
  -- the greedy choice with `m = fd(θ)`
  obtain ⟨n, hn, X, hXΩ, hX⟩ := exists_batch_le_adm hΩ θ (funDimAdm A S Ω θ)
  rw [min_self] at hX
  exact ⟨n, hn, X, hXΩ, le_antisymm (jacobianRank_le_funDimAdm_adm θ X hXΩ) hX⟩

/-- The rank of a continuous family of linear maps does not fall near a point: the linear maps of
rank at least `r` form an open set. -/
private theorem eventually_finrank_range_ge_adm {W E F : Type*} [TopologicalSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {J : W → E →L[ℝ] F} {w : W} (hJ : ContinuousAt J w) :
    ∀ᶠ w' in 𝓝 w, Module.finrank ℝ (LinearMap.range (J w).toLinearMap) ≤
      Module.finrank ℝ (LinearMap.range (J w').toLinearMap) := by
  have hrank : ∀ f : E →L[ℝ] F, (f : E →ₗ[ℝ] F).rank =
      ((Module.finrank ℝ (LinearMap.range f.toLinearMap) : ℕ) : Cardinal) :=
    fun f => (Module.finrank_eq_rank ℝ (LinearMap.range f.toLinearMap)).symm
  have hopen := isOpen_setOfPred_nat_le_rank (𝕜 := ℝ) (E := E) (F := F)
    (Module.finrank ℝ (LinearMap.range (J w).toLinearMap))
  have hmem := hopen.mem_nhds (x := J w) (hrank (J w)).ge
  filter_upwards [hJ.preimage_mem_nhds hmem] with w' hw'
  have h : ((Module.finrank ℝ (LinearMap.range (J w).toLinearMap) : ℕ) : Cardinal) ≤
      (J w' : E →ₗ[ℝ] F).rank := hw'
  rw [hrank (J w')] at h
  exact_mod_cast h

/-- An input admissible at `θ` is admissible at every `θ'` near `θ`. -/
private theorem eventually_mem_adm (hΩ : SmoothInputs A S Ω) (θ : Params A dIn dOut)
    {x : Matrix T dIn ℝ} (hx : x ∈ Ω θ) : ∀ᶠ θ' in 𝓝 θ, x ∈ Ω θ' := by
  have h : ContinuousAt
      (fun θ' : Params A dIn dOut => ((θ', x) : Params A dIn dOut × Matrix T dIn ℝ)) θ :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact h.preimage_mem_nhds (hΩ.isOpen.mem_nhds hx)

/-- **The bound near `θ`:** if some input is admissible at `θ`, every `θ'` near `θ` has an
admissible input and a functional dimension that is not lower. -/
theorem eventually_funDimAdm_ge (hΩ : SmoothInputs A S Ω) (θ : Params A dIn dOut)
    (hne : (Ω θ).Nonempty) :
    ∀ᶠ θ' in 𝓝 θ, (Ω θ').Nonempty ∧ funDimAdm A S Ω θ ≤ funDimAdm A S Ω θ' := by
  -- a batch that attains `fd(θ)` is admissible near `θ`, and its rank does not fall there
  obtain ⟨x, hx⟩ := hne
  obtain ⟨n, X, hXΩ, hX⟩ := exists_jacobianRank_eq_funDimAdm (A := A) (S := S) (Ω := Ω) θ
  have hcont : ContinuousAt (fderiv ℝ (evalBatch A S X : Params A dIn dOut → _)) θ :=
    (AnalyticAt.pi fun i => analyticAt_eval_adm hΩ θ (hXΩ i)).fderiv.continuousAt
  have hrank : ∀ᶠ θ' in 𝓝 θ, jacobianRank A S X θ ≤ jacobianRank A S X θ' :=
    eventually_finrank_range_ge_adm hcont
  filter_upwards [eventually_mem_adm hΩ θ hx, hrank,
    eventually_all.2 fun i => eventually_mem_adm hΩ θ (hXΩ i)] with θ' h1 h2 h3
  exact ⟨⟨x, h1⟩, hX ▸ h2.trans (jacobianRank_le_funDimAdm_adm θ' X h3)⟩

end Lemma

/-! ### The admissible inputs of the networks -/

section Networks

variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
  (sees : T → T → Prop) [DecidableRel sees] (σ : ℝ → ℝ) (χ : Matrix T d ℝ → Matrix T d ℝ)
  (S : Fin L → Matrix d d ℝ)

/-- **Admissible inputs,** attention layers and ReLU or ReLU² layers: no pre-activation
`(χ(h_{ℓ-1}) W_read^ℓ)_{t,i}` of a hidden unit vanishes. -/
def admissibleMlp (θ : Params (Arch.attentionMlp (d := d) sees σ χ H dh hid) dIn dOut) :
    Set (Matrix T dIn ℝ) :=
  {x | ∀ (ℓ : Fin L) (t : T) (i : hid ℓ),
    (χ (hidden (Arch.attentionMlp sees σ χ H dh hid) S θ x ℓ.castSucc) * θ.read ℓ) t
      (Sum.inr i) ≠ 0}

/-- **Admissible inputs,** attention layers and ReGLU layers: no gate `(χ(h_{ℓ-1}) W_g^ℓ)_{t,i}`
vanishes. -/
def admissibleGated (θ : Params (Arch.attentionGated (d := d) sees σ χ H dh hid) dIn dOut) :
    Set (Matrix T dIn ℝ) :=
  {x | ∀ (ℓ : Fin L) (t : T) (i : hid ℓ),
    (χ (hidden (Arch.attentionGated sees σ χ H dh hid) S θ x ℓ.castSucc) * θ.read ℓ) t
      (Sum.inr (Sum.inl i)) ≠ 0}

/-- The ReLU and its square are real-analytic away from `0`. -/
theorem analyticAt_relu_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    AnalyticAt ℝ relu z ∧ AnalyticAt ℝ reluSq z := by
  have h : AnalyticAt ℝ relu z := by
    rcases lt_or_gt_of_ne hz with hneg | hpos
    · -- near `z < 0` the ReLU is `0`
      refine (analyticAt_const (v := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds hneg] with y hy
      exact (max_eq_right (le_of_lt hy)).symm
    · -- near `z > 0` the ReLU is the identity
      refine analyticAt_id.congr ?_
      filter_upwards [Ioi_mem_nhds hpos] with y hy
      exact (max_eq_left (le_of_lt hy)).symm
  -- the square of an analytic function
  exact ⟨h, h.fun_pow 2⟩

variable {σ χ}

omit [∀ ℓ, Fintype (hid ℓ)] [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)] in
/-- A linear map of the weights, as a function of the pair (weights, input), is analytic. -/
private theorem analyticAt_fst_adm {A : Arch T d L} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (l : Params A dIn dOut →ₗ[ℝ] F) (q : Params A dIn dOut × Matrix T dIn ℝ) :
    AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ => l p.1) q :=
  ((LinearMap.toContinuousLinearMap l).comp
    (ContinuousLinearMap.fst ℝ (Params A dIn dOut) (Matrix T dIn ℝ))).analyticAt q

/-- The product of two analytic matrix-valued maps is analytic: matrix multiplication is a
continuous bilinear map. -/
private theorem analyticAt_matMul_adm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {y : E}
    (hf : AnalyticAt ℝ f y) (hg : AnalyticAt ℝ g y) : AnalyticAt ℝ (fun y => f y * g y) y := by
  let B : Matrix m n ℝ →ₗ[ℝ] Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
      Matrix.mul_add (fun c a b => Matrix.mul_smul a c b)
  let B' : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap :
        (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ B)
  have hB : (fun y => f y * g y) = fun y => B' (f y) (g y) := rfl
  rw [hB]
  exact (B'.analyticAt_bilinear (f y, g y)).comp₂ hf hg

/-- **The induction over the layers.** Let `Gχ` be an open set of matrices at which `χ` is
real-analytic, and for every layer `ℓ` let `G ℓ` be an open set of arguments at which the map `f_ℓ`
is real-analytic. The inputs `x` for which every hidden state lies in `Gχ` and the argument
`χ(h_{ℓ-1}) W_read^ℓ` of every layer lies in `G ℓ` then satisfy `SmoothInputs`: at such a pair
`(θ, x)` the hidden states are analytic one after the other, so the hidden states and the arguments
are continuous and stay in the open sets. -/
theorem smoothInputs_of_isOpen {A : Arch T d L} (S : Fin L → Matrix d d ℝ)
    (Gχ : Set (Matrix T d ℝ)) (hGχ : IsOpen Gχ) (hχ : ∀ h ∈ Gχ, AnalyticAt ℝ A.χ h)
    (G : ∀ ℓ, Set (Matrix T (A.r ℓ) ℝ)) (hG : ∀ ℓ, IsOpen (G ℓ))
    (hf : ∀ ℓ, ∀ M ∈ G ℓ, AnalyticAt ℝ (A.f ℓ) M) :
    SmoothInputs A S fun θ : Params A dIn dOut =>
      {x | ∀ j, hidden A S θ x j ∈ Gχ} ∩
        {x | ∀ ℓ, A.χ (hidden A S θ x ℓ.castSucc) * θ.read ℓ ∈ G ℓ} := by
  -- the weights are continuous linear functions of the pair, and so is the input
  have hE : ∀ q, AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ => p.1.E) q :=
    analyticAt_fst_adm (F := Matrix dIn d ℝ)
      { toFun := fun θ => θ.E, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hr : ∀ ℓ q, AnalyticAt ℝ
      (fun p : Params A dIn dOut × Matrix T dIn ℝ => p.1.read ℓ) q := fun ℓ =>
    analyticAt_fst_adm (F := Matrix d (A.r ℓ) ℝ)
      { toFun := fun θ => θ.read ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hw : ∀ ℓ q, AnalyticAt ℝ
      (fun p : Params A dIn dOut × Matrix T dIn ℝ => p.1.write ℓ) q := fun ℓ =>
    analyticAt_fst_adm (F := Matrix (A.w ℓ) d ℝ)
      { toFun := fun θ => θ.write ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hD : ∀ q, AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ => p.1.D) q :=
    analyticAt_fst_adm (F := Matrix d dOut ℝ)
      { toFun := fun θ => θ.D, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hx : ∀ q, AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ => p.2) q :=
    (ContinuousLinearMap.snd ℝ (Params A dIn dOut) (Matrix T dIn ℝ)).analyticAt
  -- the argument of layer `ℓ` is analytic where the hidden state before it is, and lies in `Gχ`
  have harg : ∀ (q : Params A dIn dOut × Matrix T dIn ℝ) (ℓ : Fin L),
      AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ =>
        hidden A S p.1 p.2 ℓ.castSucc) q → hidden A S q.1 q.2 ℓ.castSucc ∈ Gχ →
      AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ =>
        A.χ (hidden A S p.1 p.2 ℓ.castSucc) * p.1.read ℓ) q := by
    intro q ℓ h hq
    have h1 := (hχ _ hq).comp (f := fun p : Params A dIn dOut × Matrix T dIn ℝ =>
      hidden A S p.1 p.2 ℓ.castSucc) (x := q) h
    exact analyticAt_matMul_adm h1 (hr ℓ q)
  -- at an admissible pair every hidden state is analytic, by induction on `ℓ`
  have hh : ∀ q : Params A dIn dOut × Matrix T dIn ℝ, (∀ j, hidden A S q.1 q.2 j ∈ Gχ) →
      (∀ ℓ, A.χ (hidden A S q.1 q.2 ℓ.castSucc) * q.1.read ℓ ∈ G ℓ) → ∀ ℓ : Fin (L + 1),
      AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T dIn ℝ => hidden A S p.1 p.2 ℓ) q := by
    intro q hqχ hq ℓ
    induction ℓ using Fin.induction with
    | zero =>
      -- `h_0 = x E`
      simp only [hidden_zero]
      exact analyticAt_matMul_adm (hx q) (hE q)
    | succ ℓ ih =>
      -- `h_{ℓ+1} = h_ℓ S_ℓ + f_ℓ (χ(h_ℓ) W_read) W_write`, with `f_ℓ` analytic at its argument
      simp only [hidden_succ]
      have h1 := (hf ℓ _ (hq ℓ)).comp (f := fun p : Params A dIn dOut × Matrix T dIn ℝ =>
        A.χ (hidden A S p.1 p.2 ℓ.castSucc) * p.1.read ℓ) (x := q)
        (harg q ℓ ih (hqχ _))
      exact (analyticAt_matMul_adm ih analyticAt_const).fun_add
        (analyticAt_matMul_adm h1 (hw ℓ q))
  refine ⟨isOpen_iff_mem_nhds.2 fun q hq => ?_, fun θ x hx' => ?_⟩
  · -- the hidden states and the arguments are continuous at `q`, and stay in the open sets
    have h0 : ∀ᶠ q' in 𝓝 q, ∀ j, hidden A S q'.1 q'.2 j ∈ Gχ :=
      eventually_all.2 fun j => (hh q hq.1 hq.2 j).continuousAt.preimage_mem_nhds
        (hGχ.mem_nhds (hq.1 j))
    have h1 : ∀ᶠ q' in 𝓝 q, ∀ ℓ,
        A.χ (hidden A S q'.1 q'.2 ℓ.castSucc) * q'.1.read ℓ ∈ G ℓ :=
      eventually_all.2 fun ℓ =>
        (harg q ℓ (hh q hq.1 hq.2 _) (hq.1 _)).continuousAt.preimage_mem_nhds
          ((hG ℓ).mem_nhds (hq.2 ℓ))
    exact h0.and h1
  · -- the output `χ(h_L) D`
    have h1 := (hχ _ (hx'.1 (Fin.last L))).comp
      (f := fun p : Params A dIn dOut × Matrix T dIn ℝ => hidden A S p.1 p.2 (Fin.last L))
      (x := (θ, x)) (hh (θ, x) hx'.1 hx'.2 _)
    exact analyticAt_matMul_adm h1 (hD _)

omit [Fintype d] in
/-- The map of a block of a sum is real-analytic at `M` if the map of the first block is analytic
and that of the second is analytic at the second part of `M`. -/
private theorem analyticAt_f_sum_adm {A B : Arch T d L} {ℓ : Fin L}
    (hA : AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (M : Matrix T (A.r ℓ ⊕ B.r ℓ) ℝ)
    (hB : AnalyticAt ℝ (B.f ℓ) (M.submatrix id Sum.inr)) : AnalyticAt ℝ ((A.sum B).f ℓ) M := by
  -- taking some columns is linear
  have hl : AnalyticAt ℝ
      (fun M : Matrix T (A.r ℓ ⊕ B.r ℓ) ℝ => fun t => fun k => M t (Sum.inl k)) M :=
    AnalyticAt.pi fun t => AnalyticAt.pi fun k => analyticOnNhd_matrix_entry t _ M (Set.mem_univ _)
  have hr : AnalyticAt ℝ
      (fun M : Matrix T (A.r ℓ ⊕ B.r ℓ) ℝ => fun t => fun k => M t (Sum.inr k)) M :=
    AnalyticAt.pi fun t => AnalyticAt.pi fun k => analyticOnNhd_matrix_entry t _ M (Set.mem_univ _)
  have hA' := (hA _ (Set.mem_univ _)).comp (f := fun M : Matrix T (A.r ℓ ⊕ B.r ℓ) ℝ =>
    M.submatrix id Sum.inl) (x := M) hl
  have hB' := hB.comp (f := fun M : Matrix T (A.r ℓ ⊕ B.r ℓ) ℝ =>
    M.submatrix id Sum.inr) (x := M) hr
  show AnalyticAt ℝ (fun M : Matrix T (A.r ℓ ⊕ B.r ℓ) ℝ => fun t => fun p =>
    Sum.elim (A.f ℓ (M.submatrix id Sum.inl) t) (B.f ℓ (M.submatrix id Sum.inr) t) p) M
  -- entry by entry: an entry of the output of `f_ℓ^A` or of `f_ℓ^B`
  refine AnalyticAt.pi fun t => AnalyticAt.pi fun p => ?_
  cases p with
  | inl a => exact (analyticOnNhd_matrix_entry t a _ (Set.mem_univ _)).comp hA'
  | inr b => exact (analyticOnNhd_matrix_entry t b _ (Set.mem_univ _)).comp hB'

omit [Fintype T] [Fintype d] in
/-- The matrices whose entries in some columns `c i` do not vanish form an open set. -/
private theorem isOpen_ne_zero_adm {m n : Type*} [Finite T] [Finite m] (c : m → n) :
    IsOpen {M : Matrix T n ℝ | ∀ (t : T) (i : m), M t (c i) ≠ 0} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun t => isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun ((continuous_apply (c i)).comp (continuous_apply t)) continuous_const

/-- Attention layers and ReLU or ReLU² layers, for any skips, with a `χ` that is real-analytic on an
open set `Gχ`: the admissible inputs at which every hidden state lies in `Gχ`. -/
theorem smoothInputs_admissibleMlp_of_isOpen (hσ : ∀ z ≠ 0, AnalyticAt ℝ σ z)
    (Gχ : Set (Matrix T d ℝ)) (hGχ : IsOpen Gχ) (hχ : ∀ h ∈ Gχ, AnalyticAt ℝ χ h) :
    SmoothInputs (Arch.attentionMlp (d := d) sees σ χ H dh hid) S fun θ : Params _ dIn dOut =>
      {x | ∀ j, hidden (Arch.attentionMlp sees σ χ H dh hid) S θ x j ∈ Gχ} ∩
        admissibleMlp sees σ χ S θ := by
  -- the good arguments of layer `ℓ`: the entries in the columns of the hidden units are nonzero
  have h := smoothInputs_of_isOpen (A := Arch.attentionMlp (d := d) sees σ χ H dh hid)
    (dIn := dIn) (dOut := dOut) S Gχ hGχ hχ
    (fun ℓ => {M | ∀ (t : T) (i : hid ℓ), M t (Sum.inr i) ≠ 0})
    (fun ℓ => isOpen_ne_zero_adm Sum.inr) fun ℓ M hM => ?_
  · exact h
  -- attention is analytic everywhere, and `σ` at the nonzero pre-activations
  refine analyticAt_f_sum_adm (analyticOnNhd_f_attention sees χ H dh ℓ) M ?_
  show AnalyticAt ℝ (fun M : Matrix T (hid ℓ) ℝ => fun t => fun i => σ (M t i)) _
  exact AnalyticAt.pi fun t => AnalyticAt.pi fun i =>
    AnalyticAt.comp (g := σ) (f := fun M : Matrix T (hid ℓ) ℝ => M t i) (hσ _ (hM t i))
      (analyticOnNhd_matrix_entry t i _ (Set.mem_univ _))

/-- Attention layers and ReLU or ReLU² layers, for any skips, without normalization or with a
real-analytic one. -/
theorem smoothInputs_admissibleMlp (hσ : ∀ z ≠ 0, AnalyticAt ℝ σ z)
    (hχ : AnalyticOnNhd ℝ χ Set.univ) :
    SmoothInputs (Arch.attentionMlp (d := d) sees σ χ H dh hid) S
      (admissibleMlp (dIn := dIn) (dOut := dOut) sees σ χ S) := by
  -- the general statement, with the set of all matrices for `χ`
  have h := smoothInputs_admissibleMlp_of_isOpen (dIn := dIn) (dOut := dOut) (H := H) (dh := dh)
    (hid := hid) sees S hσ Set.univ isOpen_univ (fun h _ => hχ h (Set.mem_univ h))
  simpa only [Set.mem_univ, implies_true, Set.ofPred_true, Set.univ_inter] using h

/-- Attention layers and ReGLU layers, for any skips, with a `χ` that is real-analytic on an open
set `Gχ`: the admissible inputs at which every hidden state lies in `Gχ`. -/
theorem smoothInputs_admissibleGated_of_isOpen (hσ : ∀ z ≠ 0, AnalyticAt ℝ σ z)
    (Gχ : Set (Matrix T d ℝ)) (hGχ : IsOpen Gχ) (hχ : ∀ h ∈ Gχ, AnalyticAt ℝ χ h) :
    SmoothInputs (Arch.attentionGated (d := d) sees σ χ H dh hid) S fun θ : Params _ dIn dOut =>
      {x | ∀ j, hidden (Arch.attentionGated sees σ χ H dh hid) S θ x j ∈ Gχ} ∩
        admissibleGated sees σ χ S θ := by
  -- the good arguments of layer `ℓ`: the entries in the gate columns are nonzero
  have h := smoothInputs_of_isOpen (A := Arch.attentionGated (d := d) sees σ χ H dh hid)
    (dIn := dIn) (dOut := dOut) S Gχ hGχ hχ
    (fun ℓ => {M | ∀ (t : T) (i : hid ℓ), M t (Sum.inr (Sum.inl i)) ≠ 0})
    (fun ℓ => isOpen_ne_zero_adm fun i => Sum.inr (Sum.inl i)) fun ℓ M hM => ?_
  · exact h
  -- attention is analytic everywhere, and `σ` at the nonzero gates; the values enter linearly
  refine analyticAt_f_sum_adm (analyticOnNhd_f_attention sees χ H dh ℓ) M ?_
  show AnalyticAt ℝ (fun M : Matrix T (hid ℓ ⊕ hid ℓ) ℝ => fun t => fun i =>
    σ (M t (Sum.inl i)) * M t (Sum.inr i)) _
  exact AnalyticAt.pi fun t => AnalyticAt.pi fun i =>
    (AnalyticAt.comp (g := σ) (f := fun M : Matrix T (hid ℓ ⊕ hid ℓ) ℝ => M t (Sum.inl i))
      (hσ _ (hM t i)) (analyticOnNhd_matrix_entry t (Sum.inl i) _ (Set.mem_univ _))).fun_mul
      (analyticOnNhd_matrix_entry t (Sum.inr i) _ (Set.mem_univ _))

/-- Attention layers and ReGLU layers, for any skips, without normalization or with a real-analytic
one. -/
theorem smoothInputs_admissibleGated (hσ : ∀ z ≠ 0, AnalyticAt ℝ σ z)
    (hχ : AnalyticOnNhd ℝ χ Set.univ) :
    SmoothInputs (Arch.attentionGated (d := d) sees σ χ H dh hid) S
      (admissibleGated (dIn := dIn) (dOut := dOut) sees σ χ S) := by
  -- the general statement, with the set of all matrices for `χ`
  have h := smoothInputs_admissibleGated_of_isOpen (dIn := dIn) (dOut := dOut) (H := H) (dh := dh)
    (hid := hid) sees S hσ Set.univ isOpen_univ (fun h _ => hχ h (Set.mem_univ h))
  simpa only [Set.mem_univ, implies_true, Set.ofPred_true, Set.univ_inter] using h

/-- **Attention layers and ReLU layers:** the lemma of this file holds for the admissible inputs. -/
theorem smoothInputs_relu (hχ : AnalyticOnNhd ℝ χ Set.univ) :
    SmoothInputs (Arch.attentionMlp (d := d) sees relu χ H dh hid) S
      (admissibleMlp (dIn := dIn) (dOut := dOut) sees relu χ S) :=
  smoothInputs_admissibleMlp sees S (fun _ hz => (analyticAt_relu_of_ne_zero hz).1) hχ

/-- **Attention layers and ReLU² layers.** -/
theorem smoothInputs_reluSq (hχ : AnalyticOnNhd ℝ χ Set.univ) :
    SmoothInputs (Arch.attentionMlp (d := d) sees reluSq χ H dh hid) S
      (admissibleMlp (dIn := dIn) (dOut := dOut) sees reluSq χ S) :=
  smoothInputs_admissibleMlp sees S (fun _ hz => (analyticAt_relu_of_ne_zero hz).2) hχ

/-- **Attention layers and ReGLU layers.** -/
theorem smoothInputs_reglu (hχ : AnalyticOnNhd ℝ χ Set.univ) :
    SmoothInputs (Arch.attentionGated (d := d) sees relu χ H dh hid) S
      (admissibleGated (dIn := dIn) (dOut := dOut) sees relu χ S) :=
  smoothInputs_admissibleGated sees S (fun _ hz => (analyticAt_relu_of_ne_zero hz).1) hχ

end Networks

/-! ### An example at a parameter that is not generic -/

/-- The derivative of a continuous bilinear map at `(0, 0)` is `0`. -/
private theorem fderiv_bilinear_zero_adm {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : E →L[ℝ] F →L[ℝ] G) : fderiv ℝ (fun q : E × F => B q.1 q.2) (0, 0) = 0 := by
  -- the derivative at `(a, b)` is `(u, v) ↦ B a v + B u b`
  have h := B.hasFDerivAt_of_bilinear (x := ((0, 0) : E × F)) hasFDerivAt_fst hasFDerivAt_snd
  rw [h.fderiv]
  ext v <;> simp

/-- Paper, Appendix A.2.1: "For the linear model `F(θ, x) = x M₁ M₂` […] every batch Jacobian
vanishes at `θ = (0, 0)`, […] while the functions computed near it are all the maps `x ↦ x M` with
`M` small": the derivative of `(M₁, M₂) ↦ x M₁ M₂` at `(0, 0)` is zero, and near `(0, 0)` every
small `M` is a product. -/
theorem linearModel_at_zero [DecidableEq d] :
    (∀ x : Matrix T d ℝ,
      fderiv ℝ (fun q : Matrix d d ℝ × Matrix d d ℝ => x * q.1 * q.2) (0, 0) = 0) ∧
      ∀ U ∈ 𝓝 ((0, 0) : Matrix d d ℝ × Matrix d d ℝ), ∀ᶠ M in 𝓝 (0 : Matrix d d ℝ),
        ∃ q ∈ U, q.1 * q.2 = M := by
  constructor
  · -- `(M₁, M₂) ↦ x M₁ M₂` is bilinear
    intro x
    let B : Matrix d d ℝ →ₗ[ℝ] Matrix d d ℝ →ₗ[ℝ] Matrix T d ℝ :=
      LinearMap.mk₂ ℝ (fun a b => x * a * b)
        (fun a a' b => by rw [Matrix.mul_add, Matrix.add_mul])
        (fun c a b => by rw [Matrix.mul_smul, Matrix.smul_mul])
        (fun a b b' => Matrix.mul_add _ _ _) (fun c a b => Matrix.mul_smul _ _ _)
    let B' : Matrix d d ℝ →L[ℝ] Matrix d d ℝ →L[ℝ] Matrix T d ℝ :=
      LinearMap.toContinuousLinearMap
        ((LinearMap.toContinuousLinearMap :
          (Matrix d d ℝ →ₗ[ℝ] Matrix T d ℝ) ≃ₗ[ℝ]
            (Matrix d d ℝ →L[ℝ] Matrix T d ℝ)).toLinearMap ∘ₗ B)
    exact fderiv_bilinear_zero_adm B'
  · -- `M = (c I) (c⁻¹ M)`, with a small fixed `c ≠ 0`
    intro U hU
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 hU
    have h1 : ContinuousAt (fun c : ℝ => c • (1 : Matrix d d ℝ)) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have hV' : V ∈ 𝓝 ((0 : ℝ) • (1 : Matrix d d ℝ)) := by
      rw [zero_smul]
      exact hV
    have h2 : ∀ᶠ c in 𝓝 (0 : ℝ), c • (1 : Matrix d d ℝ) ∈ V := h1.preimage_mem_nhds hV'
    have h2' : ∀ᶠ c in 𝓝[≠] (0 : ℝ), c • (1 : Matrix d d ℝ) ∈ V :=
      h2.filter_mono nhdsWithin_le_nhds
    obtain ⟨c, hcV, hc⟩ := (h2'.and self_mem_nhdsWithin).exists
    have h3 : Continuous fun M : Matrix d d ℝ => c⁻¹ • M := continuous_const_smul c⁻¹
    have hW' : W ∈ 𝓝 (c⁻¹ • (0 : Matrix d d ℝ)) := by
      rw [smul_zero]
      exact hW
    have h4 : ∀ᶠ M in 𝓝 (0 : Matrix d d ℝ), c⁻¹ • M ∈ W :=
      h3.continuousAt.preimage_mem_nhds hW'
    filter_upwards [h4] with M hM
    refine ⟨(c • (1 : Matrix d d ℝ), c⁻¹ • M), hVW ⟨hcV, hM⟩, ?_⟩
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

end Skips
