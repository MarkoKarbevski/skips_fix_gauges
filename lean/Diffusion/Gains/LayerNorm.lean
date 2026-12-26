import Diffusion.Gains.LayerNormAlgebra
import SkipsLean.Network.LayerNorm

/-!
# Free modulation under LayerNorm (Proposition 16)

Paper, **Proposition 16** (Free modulation under LayerNorm): "Let the layers of the residual network
(2) be MLP layers as in Theorem 2 and attention layers with `H ≥ 2` heads and normalized queries and
keys, with LayerNorm in the place of `N` and `d ≥ 4`. Let every layer have a free scale and a free
gate, of its own or shared, and the readout a free scale. At three or more timesteps and for almost
all parameters, the functional dimension is `Params - K - layer symmetries - d_in`."

"The rescalings, the layer symmetries and `E ↦ E + v 𝟏^⊤` are flat and independent." The last ones,
`d_in` in number, change nothing because every layer sees a hidden state `h` only through `h P`.

* `lnNorm`: LayerNorm of the rows of a matrix, `N(h P)`.
* `GainKind.LayerNormScope`: the layers of the proposition.
* `ResidualF2`: (F2) for residual networks with the same layers and another width, as a hypothesis.
* `ae_funDimOn_layerNorm_of_residualF2`: Proposition 16, from (F2) for the network of width `d - 1`.

The proof. Let the columns of `U` be an orthonormal basis of the rows of mean zero, so that `P = U
U^⊤`. The network computes the function of a network of width `d - 1` under RMSNorm with the weights
`E U`, `√(d/(d-1)) U^⊤ W_read`, `W_write U`, `√(d/(d-1)) U^⊤ D` (`narrow`, `eval_narrow`). By (F2)
the flat directions of that network at generic weights are those of the changes of basis and of the
layer symmetries. So a direction that is flat at all timesteps satisfies the equations (8) to (11)
up to `P` (`equations`). `Gains/LayerNormAlgebra.lean` compares the timesteps: there is no change of
basis, and the rest is a rescaling, a layer symmetry or `E ↦ E + v 𝟏^⊤` (`exists_direction`). These
directions are flat (`flatOn_eq_range`) and independent (`finrank_range_lnDir`).
-/

namespace Diffusion

open Matrix Skips MeasureTheory
open HyperLatent (Generically)
open scoped Matrix.Norms.Elementwise

/-- **LayerNorm of the rows of a matrix:** `N(h P)`, "it subtracts the mean of every row first". -/
noncomputable def lnNorm {T d : Type*} [Fintype d] [DecidableEq d] (ε : ℝ) (h : Matrix T d ℝ) :
    Matrix T d ℝ :=
  rmsNorm ε (h * centering d)

section Narrow

variable {T d m dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype m]
  [DecidableEq m] [Fintype dIn] [Fintype dOut]
variable {A : GainArch T d L} {I G : Type*} [Fintype I] [Fintype G] {S : ℕ}

/-! ### A narrower network -/

/-- The network with the same layers on hidden states of the width `m`, with the normalization `χ`.
-/
private abbrev GainArch.withWidth (A : GainArch T d L) (m : Type*)
    (χ : Matrix T m ℝ → Matrix T m ℝ) : GainArch T m L where
  r := A.r
  w := A.w
  Γ := A.Γ
  f := A.f
  χ := χ

/-- The layer symmetries do not depend on the width of the hidden states. -/
private abbrev GainSyms.toWidth {χ : Matrix T m ℝ → Matrix T m ℝ} (Y : GainSyms (A.withWidth m χ)) :
    GainSyms A where
  alg := Y.alg
  scal := Y.scal
  fderiv_f := Y.fderiv_f
  fderiv_γ := Y.fderiv_γ

/-- **The weights of the narrower network,** in an orthonormal basis `U` of the rows of mean zero:
`E U`, `q U^⊤ W_read`, `W_write U` and `q U^⊤ D`, with a number `q`, and the same gains. -/
private def narrow (U : Matrix d m ℝ) (q : ℝ) (χ : Matrix T m ℝ → Matrix T m ℝ) :
    GainParams A dIn dOut →ₗ[ℝ] GainParams (A.withWidth m χ) dIn dOut where
  toFun θ := (⟨θ.1.E * U, fun ℓ => q • (Uᵀ * θ.1.read ℓ), fun ℓ => θ.1.write ℓ * U,
    q • (Uᵀ * θ.1.D)⟩, θ.2)
  map_add' θ θ' := by
    refine Prod.ext (Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_) rfl
    · exact Matrix.add_mul _ _ _
    · exact (congrArg (q • ·) (Matrix.mul_add _ _ _)).trans (smul_add _ _ _)
    · exact Matrix.add_mul _ _ _
    · exact (congrArg (q • ·) (Matrix.mul_add _ _ _)).trans (smul_add _ _ _)
  map_smul' t θ := by
    refine Prod.ext (Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_) rfl
    · exact Matrix.smul_mul _ _ _
    · exact (congrArg (q • ·) (Matrix.mul_smul _ _ _)).trans (smul_comm _ _ _)
    · exact Matrix.smul_mul _ _ _
    · exact (congrArg (q • ·) (Matrix.mul_smul _ _ _)).trans (smul_comm _ _ _)

omit [Fintype T] [Fintype d] [DecidableEq d] [DecidableEq m] [Fintype dIn] [Fintype dOut] in
/-- `W ↦ q U^⊤ W` is onto. -/
private theorem smul_transpose_mul [Fintype d] [DecidableEq m] {n : Type*} {U : Matrix d m ℝ}
    (hU : Uᵀ * U = 1) {q : ℝ} (hq : q ≠ 0) (W : Matrix m n ℝ) :
    q • (Uᵀ * (q⁻¹ • (U * W))) = W := by
  rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hq, one_smul, ← Matrix.mul_assoc, hU,
    Matrix.one_mul]

omit [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- All weights of the narrower network occur. -/
private theorem narrow_surjective {U : Matrix d m ℝ} (hU : Uᵀ * U = 1) {q : ℝ} (hq : q ≠ 0)
    (χ : Matrix T m ℝ → Matrix T m ℝ) :
    Function.Surjective (narrow (A := A) (dIn := dIn) (dOut := dOut) U q χ) := by
  intro θ
  refine ⟨(⟨θ.1.E * Uᵀ, fun ℓ => q⁻¹ • (U * θ.1.read ℓ), fun ℓ => θ.1.write ℓ * Uᵀ,
    q⁻¹ • (U * θ.1.D)⟩, θ.2), Prod.ext (Params.ext' ?_ (fun ℓ => smul_transpose_mul hU hq _)
    (fun ℓ => ?_) (smul_transpose_mul hU hq _)) rfl⟩ <;>
  exact (Matrix.mul_assoc _ _ _).trans ((congrArg _ hU).trans (Matrix.mul_one _))

omit [Fintype T] in
/-- **LayerNorm in the basis `U`:** `N(h P) R` is `N'(h U) (q U^⊤ R)`, with the RMSNorm `N'` of the
width `m` and `q = √(d/m)`. -/
private theorem lnNorm_mul {U : Matrix d m ℝ} (hU : Uᵀ * U = 1) (hP : U * Uᵀ = centering d)
    (hm : 0 < Fintype.card m) (ε : ℝ) {n : Type*} (h : Matrix T d ℝ) (R : Matrix d n ℝ) :
    lnNorm ε h * R = rmsNorm (ε * (Fintype.card d : ℝ) / (Fintype.card m : ℝ)) (h * U)
      * (Real.sqrt ((Fintype.card d : ℝ) / (Fintype.card m : ℝ)) • (Uᵀ * R)) := by
  have h1 : lnNorm ε h = Real.sqrt ((Fintype.card d : ℝ) / (Fintype.card m : ℝ))
      • (rmsNorm (ε * (Fintype.card d : ℝ) / (Fintype.card m : ℝ)) (h * U) * Uᵀ) := by
    rw [lnNorm, ← hP, ← Matrix.mul_assoc]
    ext t j
    exact congrFun (rmsRow_vecMul_transpose_of_orthonormal U hU hm ε ((h * U) t)) j
  rw [h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

omit [Fintype T] [Fintype dOut] in
/-- **The residual network under LayerNorm is a narrower one under RMSNorm:** its hidden states are
`h_ℓ U`. -/
private theorem eval_narrow {ε : ℝ} (hA : A.χ = lnNorm ε) {U : Matrix d m ℝ} (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = centering d) (hm : 0 < Fintype.card m) (θ : GainParams A dIn dOut)
    (x : Matrix T dIn ℝ) : A.eval 1 θ x
      = (A.withWidth m (rmsNorm (ε * (Fintype.card d : ℝ) / (Fintype.card m : ℝ)))).eval 1
        (narrow U (Real.sqrt ((Fintype.card d : ℝ) / (Fintype.card m : ℝ))) _ θ) x := by
  set A' := A.withWidth m (rmsNorm (ε * (Fintype.card d : ℝ) / (Fintype.card m : ℝ))) with hA'
  set θ' : GainParams A' dIn dOut :=
    narrow U (Real.sqrt ((Fintype.card d : ℝ) / (Fintype.card m : ℝ))) _ θ with hθ'
  have hh : ∀ ℓ, A'.hidden 1 θ' x ℓ = A.hidden 1 θ x ℓ * U := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      rw [GainArch.hidden_zero, GainArch.hidden_zero, Matrix.mul_assoc]
      rfl
    | succ ℓ ih =>
      rw [GainArch.hidden_succ, GainArch.hidden_succ, ih, hA, lnNorm_mul hU hP hm, Pi.one_apply,
        Pi.one_apply, Matrix.mul_one, Matrix.mul_one, Matrix.add_mul, Matrix.mul_assoc _ _ U]
      rfl
  rw [GainArch.eval, GainArch.eval, hh, hA, lnNorm_mul hU hP hm]
  rfl

/-! ### The folded weights -/

omit [Fintype T] in
/-- The folded weights are a smooth function of the parameters. -/
private theorem contDiff_fold {n : WithTop ℕ∞} (c : Sharing L I G) (j : Fin S) :
    ContDiff ℝ n (gainFold (A := A) (dIn := dIn) (dOut := dOut) c j) := by
  have h0 : ContDiff ℝ n fun p : GainModParams A I G S dIn dOut => p.matrices := contDiff_linear
    { toFun := fun p : GainModParams A I G S dIn dOut => p.matrices
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h2 : ContDiff ℝ n fun p : GainModParams A I G S dIn dOut => p.1.2 := contDiff_linear
    { toFun := fun p : GainModParams A I G S dIn dOut => p.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ((contDiff_foldAt c j).comp h0).prodMk h2

omit [Fintype T] in
/-- The derivative of the folded weights: the gains stay as they are. -/
private theorem fderiv_fold (c : Sharing L I G) (j : Fin S)
    (p η : GainModParams A I G S dIn dOut) :
    fderiv ℝ (gainFold c j) p η = (foldDir c j p.matrices η.matrices, η.1.2) := by
  have h1 := (((contDiff_foldAt (A := A.frame) (dIn := dIn) (dOut := dOut) (n := 1) c
    j).differentiable one_ne_zero) p.matrices).hasFDerivAt.comp p
    (LinearMap.toContinuousLinearMap
      { toFun := fun p : GainModParams A I G S dIn dOut => p.matrices
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).hasFDerivAt
  have h2 : HasFDerivAt (gainFold (A := A) (dIn := dIn) (dOut := dOut) c j) _ p :=
    h1.prodMk (LinearMap.toContinuousLinearMap
      { toFun := fun p : GainModParams A I G S dIn dOut => p.1.2
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).hasFDerivAt
  rw [h2.fderiv]
  exact Prod.ext (fderiv_foldAt c j p.matrices η.matrices) rfl

omit [Fintype T] [DecidableEq m] in
/-- The folded weights of the narrower network are a smooth function of the parameters. -/
private theorem contDiff_narrow_fold {n : WithTop ℕ∞} (U : Matrix d m ℝ) (q : ℝ)
    (χ : Matrix T m ℝ → Matrix T m ℝ) (c : Sharing L I G) (j : Fin S) :
    ContDiff ℝ n fun p : GainModParams A I G S dIn dOut => narrow U q χ (gainFold c j p) :=
  (contDiff_linear (narrow (A := A) (dIn := dIn) (dOut := dOut) U q χ)).comp (contDiff_fold c j)

omit [Fintype T] [DecidableEq m] in
/-- Their derivative. -/
private theorem fderiv_narrow_fold (U : Matrix d m ℝ) (q : ℝ) (χ : Matrix T m ℝ → Matrix T m ℝ)
    (c : Sharing L I G) (j : Fin S) (p η : GainModParams A I G S dIn dOut) :
    fderiv ℝ (fun p : GainModParams A I G S dIn dOut => narrow U q χ (gainFold c j p)) p η
      = narrow U q χ (foldDir c j p.matrices η.matrices, η.1.2) := by
  have h := (LinearMap.toContinuousLinearMap
    (narrow (A := A) (dIn := dIn) (dOut := dOut) U q χ)).hasFDerivAt.comp p
    (((contDiff_fold (n := 1) c j).differentiable one_ne_zero) p).hasFDerivAt
  have h1 : fderiv ℝ (fun p : GainModParams A I G S dIn dOut => narrow U q χ (gainFold c j p)) p
    = _ := h.fderiv
  rw [h1, ← fderiv_fold]
  rfl

omit [Fintype T] [DecidableEq d] in
/-- The modulations without a zero entry at a timestep are an open set. -/
private theorem isOpen_neZero' (j : Fin S) :
    IsOpen {p : GainModParams A I G S dIn dOut | (p.2 j).NeZero} := by
  have h : {p : GainModParams A I G S dIn dOut | (p.2 j).NeZero}
      = (⋂ i, ⋂ k, {p | (p.2 j).1 i k ≠ 0}) ∩ ⋂ i, ⋂ k, {p | (p.2 j).2 i k ≠ 0} := by
    ext p
    simp only [Modulation.NeZero, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [h]
  refine IsOpen.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k => ?_)
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k => ?_)
  · exact isOpen_ne_fun (by fun_prop) continuous_const
  · exact isOpen_ne_fun (by fun_prop) continuous_const

omit [Fintype T] in
/-- The folded weights of the narrower network are a submersion where the modulation has no zero
entry. -/
private theorem surjective_fderiv_narrow_fold {U : Matrix d m ℝ} (hU : Uᵀ * U = 1) {q : ℝ}
    (hq : q ≠ 0) (χ : Matrix T m ℝ → Matrix T m ℝ) (c : Sharing L I G) (j : Fin S)
    {p : GainModParams A I G S dIn dOut} (hp : (p.2 j).NeZero) : Function.Surjective
      (fderiv ℝ (fun p : GainModParams A I G S dIn dOut => narrow U q χ (gainFold c j p)) p) := by
  intro ξ
  obtain ⟨ζ, rfl⟩ := narrow_surjective hU hq χ ξ
  obtain ⟨η, hη⟩ := foldDir_surjective (p := p.matrices) c j hp ζ.1
  refine ⟨((η.1, ζ.2), η.2), (fderiv_narrow_fold U q χ c j p _).trans (congrArg _ ?_)⟩
  exact Prod.ext hη rfl

/-! ### Flat directions -/

section Flat

omit [Fintype d] [DecidableEq d] [DecidableEq m] in
/-- The outputs of the narrower network are differentiable in its weights. -/
private theorem differentiable_eval_withWidth {ε : ℝ} (hε : 0 < ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ
      (fun q : (A.Γ ℓ → ℝ) × Matrix T (A.r ℓ) ℝ => A.f ℓ q.1 q.2) Set.univ)
    (M : Fin L → Matrix m m ℝ) (x : Matrix T dIn ℝ) : Differentiable ℝ
      fun θ : GainParams (A.withWidth m (rmsNorm ε)) dIn dOut =>
        (A.withWidth m (rmsNorm ε)).eval M θ x := fun θ =>
  (GainArch.analyticOnNhd_eval (A := A.withWidth m (rmsNorm ε)) hf (analyticOnNhd_rmsNorm hε) M x θ
    trivial).differentiableAt

variable {ε q : ℝ} {U : Matrix d m ℝ}
  (hεm : 0 < ε) (hf : ∀ ℓ, AnalyticOnNhd ℝ
    (fun q : (A.Γ ℓ → ℝ) × Matrix T (A.r ℓ) ℝ => A.f ℓ q.1 q.2) Set.univ)
  (heval : ∀ (θ : GainParams A dIn dOut) (x : Matrix T dIn ℝ),
    A.eval 1 θ x = (A.withWidth m (rmsNorm ε)).eval 1 (narrow U q _ θ) x)
include heval

omit [Fintype T] [Fintype dOut] [Fintype I] [Fintype G] in
/-- The network at `S` timesteps is the narrower network at the folded weights. -/
private theorem gainFam_narrow (c : Sharing L I G) (j : Fin S)
    (x : Matrix T dIn ℝ) :
    (fun p : GainModParams A I G S dIn dOut => gainFam A 1 c p (j, x))
      = (fun θ => (A.withWidth m (rmsNorm ε)).eval 1 θ x)
        ∘ fun p => narrow U q (rmsNorm ε) (gainFold c j p) :=
  funext fun p => (gainFam_eq A 1 c p (j, x)).trans (heval _ x)

include hεm hf

/-- The outputs at `S` timesteps are differentiable in the parameters. -/
private theorem differentiableAt_gainFam_ln (c : Sharing L I G)
    (p : GainModParams A I G S dIn dOut) (z : Fin S × Matrix T dIn ℝ) :
    DifferentiableAt ℝ (fun p => gainFam A 1 c p z) p := by
  have h : (fun p : GainModParams A I G S dIn dOut => gainFam A 1 c p z) = _ :=
    gainFam_narrow heval c z.1 z.2
  rw [h]
  exact (differentiable_eval_withWidth hεm hf 1 z.2 _).comp p
    (((contDiff_narrow_fold (n := 1) U q _ c z.1).differentiable one_ne_zero) p)

/-- **Flat at `S` timesteps means flat at every timestep,** for the narrower network. -/
private theorem mem_flatOn_ln (c : Sharing L I G) {p η : GainModParams A I G S dIn dOut} :
    η ∈ flatOn (gainFam A 1 c) p ↔ ∀ j,
      narrow U q (rmsNorm ε) (foldDir c j p.matrices η.matrices, η.1.2)
        ∈ flatOn ((A.withWidth m (rmsNorm ε)).eval 1)
          (narrow U q (rmsNorm ε) (gainFold c j p)) := by
  have key : ∀ (j : Fin S) (x : Matrix T dIn ℝ), fderiv ℝ (fun p => gainFam A 1 c p (j, x)) p η
      = fderiv ℝ (fun θ => (A.withWidth m (rmsNorm ε)).eval 1 θ x)
        (narrow U q (rmsNorm ε) (gainFold c j p))
        (narrow U q (rmsNorm ε) (foldDir c j p.matrices η.matrices, η.1.2)) := by
    intro j x
    rw [gainFam_narrow heval c j x, fderiv_comp p (differentiable_eval_withWidth hεm hf 1 x _)
      (((contDiff_narrow_fold (n := 1) U q _ c j).differentiable one_ne_zero) p),
      ContinuousLinearMap.comp_apply, fderiv_narrow_fold]
  rw [mem_flatOn]
  exact ⟨fun h j => mem_flatOn.2 fun x => (key j x).symm.trans (h (j, x)),
    fun h z => (key z.1 z.2).trans (mem_flatOn.1 (h z.1) z.2)⟩

end Flat

/-- The sharing without any free scale or gate. -/
private def noSharing (L : ℕ) : Sharing L Empty Empty where
  scale _ := none
  gate _ := none
  scale_used i := i.elim
  gate_used i := i.elim

/-- **The layer symmetries of a network without conditioning are flat:** they are so at one timestep
without scales and gates. -/
private theorem sym_mem_flatOn {skips : Bool} {A : GainArch T d L}
    (N : GainAdmissible A dIn dOut skips)
    (hf : ∀ (M : Fin L → Matrix d d ℝ) (x : Matrix T dIn ℝ),
      Differentiable ℝ fun θ : GainParams A dIn dOut => A.eval M θ x)
    (M : Fin L → Matrix d d ℝ) (θ : GainParams A dIn dOut)
    (X : ∀ ℓ, N.syms.alg ℓ) (y : ∀ ℓ, N.syms.scal ℓ) :
    ((inDir θ.1 (fun ℓ => (X ℓ).1), fun ℓ => (y ℓ : A.Γ ℓ → ℝ) * θ.2 ℓ) : GainParams A dIn dOut)
      ∈ flatOn (A.eval M) θ := by
  let p₀ : GainModParams A Empty Empty 1 dIn dOut := (θ, 0)
  have h := N.gainSymLin_mem_flatOn M (noSharing L) p₀ (0, X, y)
  refine mem_flatOn.2 fun x => ?_
  have h1 := mem_flatOn.1 h (0, x)
  -- the network at one timestep without scales and gates is the network without conditioning
  have h2 : (fun p : GainModParams A Empty Empty 1 dIn dOut =>
      gainFam A M (noSharing L) p (0, x)) = (fun θ => A.eval M θ x) ∘ Prod.fst := by
    funext p
    refine (gainFam_eq A M _ p _).trans (congrArg (fun θ => A.eval M θ x) (Prod.ext ?_ rfl))
    refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) ?_
    · exact (congrArg (· * _) Matrix.diagonal_one).trans (Matrix.one_mul _)
    · exact (congrArg (_ * ·) Matrix.diagonal_one).trans (Matrix.mul_one _)
    · exact (congrArg (· * _) Matrix.diagonal_one).trans (Matrix.one_mul _)
  have h4 := ((hf M x θ).hasFDerivAt.comp p₀ (hasFDerivAt_fst (𝕜 := ℝ) (p := p₀))).fderiv
  rw [h2] at h1
  have h5 := (DFunLike.congr_fun h4 (gainSymLin (noSharing L) N.syms p₀ (0, X, y))).symm.trans h1
  have hz : diagonal (0 : d → ℝ) = 0 := Matrix.diagonal_zero
  -- and the direction is the one of the layer symmetries
  have h3 : (gainSymLin (noSharing L) N.syms p₀ (0, X, y)).1
      = (inDir θ.1 (fun ℓ => (X ℓ).1), fun ℓ => (y ℓ : A.Γ ℓ → ℝ) * θ.2 ℓ) := by
    refine Prod.ext (Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) ?_) rfl
    · show θ.1.read ℓ * (X ℓ).1.1 - diagonal ((noSharing L).scalesDir
        (0 : Modulation Empty Empty d) ℓ.castSucc) * θ.1.read ℓ = θ.1.read ℓ * (X ℓ).1.1
      rw [show (noSharing L).scalesDir (0 : Modulation Empty Empty d) ℓ.castSucc = 0 from rfl,
        hz, Matrix.zero_mul, sub_zero]
    · show -((X ℓ).1.2 * θ.1.write ℓ) - θ.1.write ℓ * diagonal ((noSharing L).gatesDir
        (0 : Modulation Empty Empty d) ℓ) = -((X ℓ).1.2 * θ.1.write ℓ)
      rw [show (noSharing L).gatesDir (0 : Modulation Empty Empty d) ℓ = 0 from rfl,
        hz, Matrix.mul_zero, sub_zero]
    · show -(diagonal ((noSharing L).scalesDir (0 : Modulation Empty Empty d) (Fin.last L))
        * θ.1.D) = 0
      rw [show (noSharing L).scalesDir (0 : Modulation Empty Empty d) (Fin.last L) = 0 from rfl,
        hz, Matrix.zero_mul, neg_zero]
  rw [← h3]
  exact h5

/-! ### The equations at one timestep -/

/-- **The generic conditions on the parameters** in the proof of Proposition 16. -/
private structure LnGood (c : Sharing L I G) (Y : GainSyms A) (p : GainModParams A I G S dIn dOut) :
    Prop where
  good : GainGood c Y p
  read : ∀ ℓ i, GoodRows (fun j => (p.2 j).1 i) →
    ReadRigid (Y.alg ℓ) (p.1.1.read ℓ) fun j => (p.2 j).1 i
  write : ∀ ℓ, ThreeRows (p.1.1.write ℓ)ᵀ
  out : ThreeRows p.1.1.D
  three : ∀ i, ThreeRows (Matrix.of fun a j => (p.2 j).1 i a)

/-- **The direction of the embedding** `E ↦ E + v 𝟏^⊤`, linear in `v`. -/
private def embLin (A : GainArch T d L) (I G : Type*) (S : ℕ) (dIn dOut : Type*) :
    (dIn → ℝ) →ₗ[ℝ] GainModParams A I G S dIn dOut where
  toFun v := ((⟨Matrix.of fun i _ => v i, 0, 0, 0⟩, 0), 0)
  map_add' v v' := by
    refine Prod.ext (Prod.ext (Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) ?_) ?_) ?_ <;>
      exact (add_zero _).symm
  map_smul' t v := by
    refine Prod.ext (Prod.ext (Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) ?_) ?_) ?_ <;>
      exact (smul_zero _).symm

section Equations

variable {χ : Matrix T m ℝ → Matrix T m ℝ} {Y : GainSyms (A.withWidth m χ)} {U : Matrix d m ℝ}
  {q : ℝ} {c : Sharing L I G} {p η : GainModParams A I G S dIn dOut} {j : Fin S}
  {Z : Matrix m m ℝ} {X : ∀ ℓ, Y.alg ℓ} {y : ∀ ℓ, Y.scal ℓ}

omit [DecidableEq m] in
/-- `q U^⊤ F = -Z q U^⊤ W + q U^⊤ W X` up to the factor `q`, multiplied by `U`. -/
private theorem read_aux (hP : U * Uᵀ = centering d) (hq : q ≠ 0) {n : Type*}
    {F W W' : Matrix d n ℝ}
    (h : q • (Uᵀ * F) = -(Z * (q • (Uᵀ * W))) + q • (Uᵀ * W')) :
    centering d * F = -(U * Z * Uᵀ * W) + centering d * W' := by
  have h1 : Uᵀ * F = -(Z * (Uᵀ * W)) + Uᵀ * W' := by
    refine smul_right_injective _ hq ?_
    show q • (Uᵀ * F) = q • (-(Z * (Uᵀ * W)) + Uᵀ * W')
    rw [h, Matrix.mul_smul, smul_add, smul_neg]
  rw [← hP, Matrix.mul_assoc, h1, Matrix.mul_add, Matrix.mul_neg]
  simp only [Matrix.mul_assoc]

omit [Fintype T] [DecidableEq m] [Fintype dIn] [Fintype dOut] [Fintype I] [Fintype G] in
/-- The equations (E), (R), (W) and (D) at one timestep. -/
private theorem equations (hP : U * Uᵀ = centering d) (hq : q ≠ 0)
    (h : narrow U q χ (foldDir c j p.matrices η.matrices, η.1.2)
      = plainDir Y (narrow U q χ (gainFold c j p)) (fun _ => Z) X y) :
    η.1.1.E * U = p.1.1.E * U * Z
    ∧ (∀ ℓ, centering d * (diagonal (c.scalesDir (η.2 j) ℓ.castSucc) * p.1.1.read ℓ
          + diagonal (c.scales (p.2 j) ℓ.castSucc) * η.1.1.read ℓ)
        = -(U * Z * Uᵀ * (diagonal (c.scales (p.2 j) ℓ.castSucc) * p.1.1.read ℓ))
          + centering d * (diagonal (c.scales (p.2 j) ℓ.castSucc)
            * (p.1.1.read ℓ * (X ℓ).1.1)))
    ∧ (∀ ℓ, (η.1.1.write ℓ * diagonal (c.gates (p.2 j) ℓ)
          + p.1.1.write ℓ * diagonal (c.gatesDir (η.2 j) ℓ)) * U
        = p.1.1.write ℓ * diagonal (c.gates (p.2 j) ℓ) * U * Z
          + -((X ℓ).1.2 * (p.1.1.write ℓ * diagonal (c.gates (p.2 j) ℓ) * U)))
    ∧ centering d * (diagonal (c.scalesDir (η.2 j) (Fin.last L)) * p.1.1.D
          + diagonal (c.scales (p.2 j) (Fin.last L)) * η.1.1.D)
        = -(U * Z * Uᵀ * (diagonal (c.scales (p.2 j) (Fin.last L)) * p.1.1.D))
    ∧ η.1.2 = fun ℓ => (y ℓ : A.Γ ℓ → ℝ) * p.1.2 ℓ := by
  have h1 := congrArg Prod.fst h
  refine ⟨?_, fun ℓ => ?_, fun ℓ => ?_, ?_, congrArg Prod.snd h⟩
  · exact (congrArg Params.E h1).trans (add_zero _)
  · refine read_aux hP hq ((congrArg (fun θ : Params (A.withWidth m χ).frame dIn dOut =>
      θ.read ℓ) h1).trans (congrArg (_ + ·) ?_))
    show q • (Uᵀ * (diagonal (c.scales (p.2 j) ℓ.castSucc) * p.1.1.read ℓ)) * (X ℓ).1.1 = _
    rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  · exact congrArg (fun θ : Params (A.withWidth m χ).frame dIn dOut => θ.write ℓ) h1
  · have h2 := read_aux (W' := 0) hP hq ((congrArg Params.D h1).trans
      (congrArg (_ + ·) (show (0 : Matrix m dOut ℝ) = q • (Uᵀ * (0 : Matrix d dOut ℝ)) by
        rw [Matrix.mul_zero, smul_zero])))
    rw [Matrix.mul_zero, add_zero] at h2
    exact h2

end Equations

/-! ### The flat directions -/

section Shared

variable {c : Sharing L I G} (m : Modulation I G d)

omit [Fintype d] [DecidableEq d] [Fintype I] [Fintype G] in
private theorem scales_some {ℓ : Fin (L + 1)} {i : I} (h : c.scale ℓ = some i) :
    c.scales m ℓ = m.1 i := by
  unfold Sharing.scales; rw [h]; rfl

omit [Fintype d] [DecidableEq d] [Fintype I] [Fintype G] in
private theorem scalesDir_some {ℓ : Fin (L + 1)} {i : I} (h : c.scale ℓ = some i) :
    c.scalesDir m ℓ = m.1 i := by
  unfold Sharing.scalesDir; rw [h]; rfl

omit [Fintype d] [DecidableEq d] [Fintype I] [Fintype G] in
private theorem gates_some {ℓ : Fin L} {i : G} (h : c.gate ℓ = some i) :
    c.gates m ℓ = m.2 i := by
  unfold Sharing.gates; rw [h]; rfl

omit [Fintype d] [DecidableEq d] [Fintype I] [Fintype G] in
private theorem gatesDir_some {ℓ : Fin L} {i : G} (h : c.gate ℓ = some i) :
    c.gatesDir m ℓ = m.2 i := by
  unfold Sharing.gatesDir; rw [h]; rfl

end Shared

omit [Fintype T] [Fintype dIn] [Fintype I] [Fintype G] in
/-- The scales of the timesteps at good parameters. -/
private theorem goodRows_scale {c : Sharing L I G} {Y : GainSyms A}
    {p : GainModParams A I G S dIn dOut} (hp : GainGood c Y p) (i : I) :
    GoodRows fun j => (p.2 j).1 i where
  ne_zero j := (hp.1.ne_zero j).1 i
  ratio j j' hj a b hab h := by
    have n : ∀ a, (p.2 j).1 i a ≠ 0 := (hp.1.ne_zero j).1 i
    rw [div_eq_div_iff (n a) (n b)] at h
    refine hp.1.scale_ne i j j' hj a b hab ?_
    show (p.2 j).1 i a * (p.2 j').1 i b = (p.2 j').1 i a * (p.2 j).1 i b
    rw [h, mul_comm]

omit [Fintype T] [Fintype dIn] [Fintype I] [Fintype G] in
/-- The gates of the timesteps at good parameters. -/
private theorem goodRows_gate {c : Sharing L I G} {Y : GainSyms A}
    {p : GainModParams A I G S dIn dOut} (hp : GainGood c Y p) (i : G) :
    GoodRows fun j => (p.2 j).2 i where
  ne_zero j := (hp.1.ne_zero j).2 i
  ratio j j' hj a b hab h := by
    have n : ∀ a, (p.2 j).2 i a ≠ 0 := (hp.1.ne_zero j).2 i
    rw [div_eq_div_iff (n a) (n b)] at h
    refine hp.1.gate_ne i j j' hj a b hab ?_
    show (p.2 j).2 i a ^ 2 * (p.2 j').2 i b ^ 2 = (p.2 j').2 i a ^ 2 * (p.2 j).2 i b ^ 2
    rw [← mul_pow, ← mul_pow, h, mul_comm]

omit [Fintype T] [Fintype I] [Fintype G] in
/-- **There are no other flat directions.** If at every timestep the direction of the folded weights
of the narrower network is one of a change of basis and of layer symmetries, then the direction `η`
is one of rescalings, layer symmetries and `E ↦ E + v 𝟏^⊤`. -/
private theorem exists_direction {χ : Matrix T m ℝ → Matrix T m ℝ} {Y : GainSyms (A.withWidth m χ)}
    {U : Matrix d m ℝ} (hU : Uᵀ * U = 1) (hP : U * Uᵀ = centering d) {q : ℝ} (hq : q ≠ 0)
    (hd : 4 ≤ Fintype.card d) {c : Sharing L I G} (hs : ∀ ℓ, ∃ i, c.scale ℓ = some i)
    (hg : ∀ ℓ, ∃ i, c.gate ℓ = some i) [Nontrivial (Fin S)] {p η : GainModParams A I G S dIn dOut}
    (hp : LnGood c Y.toWidth p) {Z : Fin S → Matrix m m ℝ} (hZ : ∀ j, (Z j)ᵀ = -Z j)
    {X : Fin S → ∀ ℓ, Y.alg ℓ} {y : Fin S → ∀ ℓ, Y.scal ℓ}
    (h : ∀ j, narrow U q χ (foldDir c j p.matrices η.matrices, η.1.2)
      = plainDir Y (narrow U q χ (gainFold c j p)) (fun _ => Z j) (X j) (y j)) (j₀ : Fin S) :
    ∃ (l : Modulation I G d) (v : dIn → ℝ),
      η = gainSymLin c Y.toWidth p (l, X j₀, y j₀) + embLin A I G S dIn dOut v := by
  have e := fun j => equations hP hq (h j)
  have hPU : centering d * U = U := by rw [← hP, Matrix.mul_assoc, hU, Matrix.mul_one]
  -- the change of basis is the same at all timesteps, since `E` has rank `d`
  obtain ⟨B, hB⟩ : ∃ B : Matrix d dIn ℝ, B * p.1.1.E = 1 :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.1
      (Matrix.vecMul_surjective_iff_rank_eq_card.2 hp.good.1.rank_E)
  have hZc : ∀ j, Z j = Z j₀ := by
    have h1 : ∀ j, Z j = Uᵀ * (B * (η.1.1.E * U)) := fun j => by
      rw [(e j).1, Matrix.mul_assoc p.1.1.E, ← Matrix.mul_assoc B, hB, Matrix.one_mul,
        ← Matrix.mul_assoc, hU, Matrix.one_mul]
    exact fun j => (h1 j).trans (h1 j₀).symm
  -- and three timesteps at the readout leave none
  have hΞ : U * Z j₀ * Uᵀ = 0 := by
    obtain ⟨i, hi⟩ := hs (Fin.last L)
    obtain ⟨V, hV⟩ : ∃ V : Matrix dOut d ℝ, p.1.1.D * V = 1 :=
      Matrix.mulVec_surjective_iff_exists_right_inverse.1
        (Matrix.mulVec_surjective_iff_rank_eq_card.2 hp.good.1.rank_D)
    refine eq_zero_of_centering_anti (Z := η.1.1.D * V) (s' := fun j => (η.2 j).1 i) (by omega) ?_
      (hp.three i) fun j => ?_
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hZ,
        Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    · have h1 := congrArg (· * V) (e j).2.2.2.1
      simp only [scales_some _ hi, scalesDir_some _ hi, hZc j, Matrix.mul_add, Matrix.add_mul,
        Matrix.neg_mul, Matrix.mul_assoc, hV, Matrix.mul_one] at h1
      have h2 : centering d * (U * (Z j₀ * (Uᵀ * diagonal ((p.2 j).1 i))))
          = U * (Z j₀ * (Uᵀ * diagonal ((p.2 j).1 i))) := by rw [← Matrix.mul_assoc, hPU]
      simp only [Matrix.mul_add, Matrix.mul_assoc]
      rw [h2, h1, neg_add_cancel]
  have hZ0 : ∀ j, Z j = 0 := fun j => by
    have h1 : Uᵀ * (U * Z j₀ * Uᵀ) * U = Z j₀ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc (U * Z j₀), hU, Matrix.mul_one, ← Matrix.mul_assoc,
        hU, Matrix.one_mul]
    rw [hZc j, ← h1, hΞ, Matrix.mul_zero, Matrix.zero_mul]
  -- all columns of the direction of `E` are equal
  have hE : ∀ i a b, η.1.1.E i a = η.1.1.E i b := by
    have h1 : η.1.1.E * centering d = 0 := by
      rw [← hP, ← Matrix.mul_assoc, (e j₀).1, hZ0, Matrix.mul_zero, Matrix.zero_mul]
    have h2 := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, transpose_centering, Matrix.transpose_zero] at h2
    exact fun i a b => row_eq_of_centering_mul h2 a b i
  -- the reads
  have hr : ∀ ℓ, ∃ l : d → ℝ, (∀ j, c.scalesDir (η.2 j) ℓ.castSucc
        = l * c.scales (p.2 j) ℓ.castSucc) ∧ (∀ j, X j ℓ = X j₀ ℓ)
      ∧ η.1.1.read ℓ = p.1.1.read ℓ * (X j₀ ℓ).1.1 - diagonal l * p.1.1.read ℓ := by
    intro ℓ
    obtain ⟨i, hi⟩ := hs ℓ.castSucc
    obtain ⟨h1, l, h2, h3⟩ := hp.read ℓ i (goodRows_scale hp.good i) (fun j => (η.2 j).1 i)
      (η.1.1.read ℓ) (fun j => (X j ℓ).1) (fun j => (X j ℓ).2) fun j => by
        have h1 := (e j).2.1 ℓ
        rw [hZ0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, neg_zero, zero_add] at h1
        simpa only [scales_some _ hi, scalesDir_some _ hi] using h1
    refine ⟨l, fun j => ?_, fun j => Subtype.ext (h1 j j₀), h3 j₀⟩
    rw [scales_some _ hi, scalesDir_some _ hi]
    exact h2 j
  -- the writes
  have hw : ∀ ℓ, ∃ l : d → ℝ, (∀ j, c.gatesDir (η.2 j) ℓ = l * c.gates (p.2 j) ℓ)
      ∧ η.1.1.write ℓ = -((X j₀ ℓ).1.2 * p.1.1.write ℓ) - p.1.1.write ℓ * diagonal l := by
    intro ℓ
    obtain ⟨i, hi⟩ := hg ℓ
    obtain ⟨-, -, hX, -⟩ := hr ℓ
    obtain ⟨l, h2, h3⟩ := writes_eq hd (hp.write ℓ) (goodRows_gate hp.good i)
      (g' := fun j => (η.2 j).2 i) (V' := η.1.1.write ℓ) (X := (X j₀ ℓ).1.2) fun j => by
        have h1 := congrArg (· * Uᵀ) ((e j).2.2.1 ℓ)
        simp only [hZ0, hX j, Matrix.mul_zero, zero_add, gates_some _ hi, gatesDir_some _ hi] at h1
        rw [← hP, ← Matrix.mul_assoc, h1, Matrix.neg_mul, Matrix.neg_mul]
        simp only [Matrix.mul_assoc]
    refine ⟨l, fun j => ?_, h3⟩
    rw [gates_some _ hi, gatesDir_some _ hi]
    exact h2 j
  -- the readout
  have ho : ∃ l : d → ℝ, (∀ j, c.scalesDir (η.2 j) (Fin.last L)
      = l * c.scales (p.2 j) (Fin.last L)) ∧ η.1.1.D = -(diagonal l * p.1.1.D) := by
    obtain ⟨i, hi⟩ := hs (Fin.last L)
    obtain ⟨l, h2, h3⟩ := diagonals_all hd hp.out (goodRows_scale hp.good i)
      (s' := fun j => (η.2 j).1 i) (Z' := η.1.1.D) fun j => by
        have h1 := (e j).2.2.2.1
        rw [hZ0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, neg_zero] at h1
        simpa only [scales_some _ hi, scalesDir_some _ hi] using h1
    refine ⟨l, fun j => ?_, h3⟩
    rw [scales_some _ hi, scalesDir_some _ hi]
    exact h2 j
  -- the relative motion of the scales and gates at the timestep `j₀`
  let l : Modulation I G d := (fun i a => (η.2 j₀).1 i a / (p.2 j₀).1 i a,
    fun i a => (η.2 j₀).2 i a / (p.2 j₀).2 i a)
  have hl : ∀ ℓ (l' : d → ℝ), (∀ j, c.scalesDir (η.2 j) ℓ = l' * c.scales (p.2 j) ℓ) →
      c.scalesDir l ℓ = l' := by
    intro ℓ l' h1
    obtain ⟨i, hi⟩ := hs ℓ
    have h2 := h1 j₀
    rw [scales_some _ hi, scalesDir_some _ hi] at h2
    rw [scalesDir_some _ hi]
    exact funext fun a => (div_eq_iff ((hp.good.1.ne_zero j₀).1 i a)).2 (congrFun h2 a)
  have hl' : ∀ ℓ (l' : d → ℝ), (∀ j, c.gatesDir (η.2 j) ℓ = l' * c.gates (p.2 j) ℓ) →
      c.gatesDir l ℓ = l' := by
    intro ℓ l' h1
    obtain ⟨i, hi⟩ := hg ℓ
    have h2 := h1 j₀
    rw [gates_some _ hi, gatesDir_some _ hi] at h2
    rw [gatesDir_some _ hi]
    exact funext fun a => (div_eq_iff ((hp.good.1.ne_zero j₀).2 i a)).2 (congrFun h2 a)
  obtain ⟨a₀⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  refine ⟨l, fun i => η.1.1.E i a₀, Prod.ext (Prod.ext (Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_)
    ?_) ?_) (funext fun j => Prod.ext (funext fun i => ?_) (funext fun i => ?_))⟩
  · refine Eq.trans ?_ (zero_add _).symm
    ext i a
    exact hE i a a₀
  · refine Eq.trans ?_ (add_zero _).symm
    obtain ⟨l', h1, -, h2⟩ := hr ℓ
    rw [h2, ← hl _ l' h1]
    rfl
  · refine Eq.trans ?_ (add_zero _).symm
    obtain ⟨l', h1, h2⟩ := hw ℓ
    rw [h2, ← hl' _ l' h1]
    rfl
  · refine Eq.trans ?_ (add_zero _).symm
    obtain ⟨l', h1, h2⟩ := ho
    rw [h2, ← hl _ l' h1]
    rfl
  · exact (e j₀).2.2.2.2.trans (add_zero _).symm
  · -- the scale `i` is used by a layer or by the readout
    refine Eq.trans ?_ (add_zero _).symm
    obtain ⟨ℓ, hℓ⟩ := c.scale_used i
    obtain ⟨l', h1⟩ : ∃ l' : d → ℝ, ∀ j, c.scalesDir (η.2 j) ℓ = l' * c.scales (p.2 j) ℓ := by
      cases ℓ using Fin.lastCases with
      | last => exact ho.imp fun _ h => h.1
      | cast ℓ => exact (hr ℓ).imp fun _ h => h.1
    have h2 := h1 j
    rw [← hl _ l' h1, scales_some _ hℓ, scalesDir_some _ hℓ, scalesDir_some _ hℓ] at h2
    exact h2
  · refine Eq.trans ?_ (add_zero _).symm
    obtain ⟨ℓ, hℓ⟩ := c.gate_used i
    obtain ⟨l', h1, -⟩ := hw ℓ
    have h2 := h1 j
    rw [← hl' _ l' h1, gates_some _ hℓ, gatesDir_some _ hℓ, gatesDir_some _ hℓ] at h2
    exact h2

/-- **Rescalings, layer symmetries and `E ↦ E + v 𝟏^⊤`** as one linear map. -/
private noncomputable def lnDir (c : Sharing L I G) (Y : GainSyms A)
    (p : GainModParams A I G S dIn dOut) :
    ((Modulation I G d × (∀ ℓ, Y.alg ℓ) × ∀ ℓ, Y.scal ℓ) × (dIn → ℝ)) →ₗ[ℝ]
      GainModParams A I G S dIn dOut :=
  (gainSymLin c Y p).coprod (embLin A I G S dIn dOut)

omit [Fintype T] [Fintype dIn] [Fintype I] [Fintype G] in
/-- **They are independent** at good parameters. -/
private theorem lnDir_injective [Nonempty d] {c : Sharing L I G} {Y : GainSyms A}
    {p : GainModParams A I G S dIn dOut} (hp : GainGood c Y p) (j₀ : Fin S) :
    Function.Injective (lnDir c Y p) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨x, v⟩ h
  have h1 : gainSymLin c Y p x + embLin A I G S dIn dOut v = 0 := LinearMap.mem_ker.1 h
  -- rescalings and layer symmetries do not move `E`
  have hv : v = 0 := by
    obtain ⟨a⟩ := ‹Nonempty d›
    funext i
    have h2 := congrFun (congrFun (congrArg
      (fun z : GainModParams A I G S dIn dOut => z.1.1.E) h1) i) a
    exact (zero_add (v i)).symm.trans h2
  subst hv
  rw [map_zero, add_zero] at h1
  exact Prod.ext (gainSymLin_injective hp j₀ (h1.trans (map_zero _).symm)) rfl

omit [Fintype T] in
/-- **Their number.** -/
private theorem finrank_range_lnDir [Nonempty d] {c : Sharing L I G} {Y : GainSyms A}
    {p : GainModParams A I G S dIn dOut} (hp : GainGood c Y p) (j₀ : Fin S) :
    Module.finrank ℝ (LinearMap.range (lnDir c Y p))
      = Fintype.card d * (Fintype.card I + Fintype.card G) + Y.count + Fintype.card dIn := by
  have h1 : Module.finrank ℝ (∀ ℓ, Y.alg ℓ) = ∑ ℓ, Module.finrank ℝ (Y.alg ℓ) :=
    Module.finrank_pi_fintype ℝ
  have h2 : Module.finrank ℝ (∀ ℓ, Y.scal ℓ) = ∑ ℓ, Module.finrank ℝ (Y.scal ℓ) :=
    Module.finrank_pi_fintype ℝ
  have h3 : Module.finrank ℝ (Modulation I G d × (∀ ℓ, Y.alg ℓ) × ∀ ℓ, Y.scal ℓ)
      = Module.finrank ℝ (Modulation I G d) + (Module.finrank ℝ (∀ ℓ, Y.alg ℓ)
        + Module.finrank ℝ (∀ ℓ, Y.scal ℓ)) :=
    Module.finrank_prod.trans (congrArg _ Module.finrank_prod)
  have h4 : Module.finrank ℝ ((Modulation I G d × (∀ ℓ, Y.alg ℓ) × ∀ ℓ, Y.scal ℓ) × (dIn → ℝ))
      = Module.finrank ℝ (Modulation I G d × (∀ ℓ, Y.alg ℓ) × ∀ ℓ, Y.scal ℓ)
        + Module.finrank ℝ (dIn → ℝ) := Module.finrank_prod
  rw [LinearMap.finrank_range_of_inj (lnDir_injective hp j₀), h4, h3, finrank_modulation, h1, h2,
    GainSyms.count, Finset.sum_add_distrib, Module.finrank_fintype_fun_eq_card]

omit [Fintype T] [DecidableEq d] [Fintype m] [DecidableEq m] [Fintype dIn] [Fintype dOut] in
/-- The layer symmetries as directions of the narrower network. -/
private theorem narrow_inDir [Fintype m] (U : Matrix d m ℝ) (q : ℝ)
    (χ : Matrix T m ℝ → Matrix T m ℝ) (θ : GainParams A dIn dOut)
    (X : ∀ ℓ, Matrix (A.r ℓ) (A.r ℓ) ℝ × Matrix (A.w ℓ) (A.w ℓ) ℝ) (y : ∀ ℓ, A.Γ ℓ → ℝ) :
    narrow U q χ ((inDir θ.1 X, y) : GainParams A dIn dOut)
      = (inDir (narrow U q χ θ).1 X, y) := by
  refine Prod.ext (Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_) rfl
  · exact Matrix.zero_mul _
  · show q • (Uᵀ * (θ.1.read ℓ * (X ℓ).1)) = q • (Uᵀ * θ.1.read ℓ) * (X ℓ).1
    rw [Matrix.smul_mul, Matrix.mul_assoc]
  · show -((X ℓ).2 * θ.1.write ℓ) * U = -((X ℓ).2 * (θ.1.write ℓ * U))
    rw [Matrix.neg_mul, Matrix.mul_assoc]
  · show q • (Uᵀ * (0 : Matrix d dOut ℝ)) = 0
    rw [Matrix.mul_zero, smul_zero]

omit [Fintype T] [Fintype dIn] [Fintype dOut] [Fintype I] [Fintype G] in
/-- **The narrower network does not see `E ↦ E + v 𝟏^⊤`,** since `𝟏^⊤ U = 𝟏^⊤ P U = 0`. -/
private theorem narrow_embLin [Nonempty d] {U : Matrix d m ℝ} (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = centering d) (q : ℝ) (χ : Matrix T m ℝ → Matrix T m ℝ) (c : Sharing L I G)
    (j : Fin S) (p : GainModParams A I G S dIn dOut) (v : dIn → ℝ) :
    narrow U q χ ((foldDir c j p.matrices (embLin A I G S dIn dOut v).matrices,
      (embLin A I G S dIn dOut v).1.2) : GainParams A dIn dOut) = 0 := by
  have hs : ∀ ℓ, c.scalesDir (0 : Modulation I G d) ℓ = 0 := fun ℓ => by
    unfold Sharing.scalesDir; cases c.scale ℓ <;> rfl
  have hg : ∀ ℓ, c.gatesDir (0 : Modulation I G d) ℓ = 0 := fun ℓ => by
    unfold Sharing.gatesDir; cases c.gate ℓ <;> rfl
  have hz : diagonal (0 : d → ℝ) = 0 := Matrix.diagonal_zero
  refine Prod.ext (Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_) rfl
  · -- `v 𝟏^⊤ P = 0`
    have h1 : (Matrix.of fun i _ => v i : Matrix dIn d ℝ) * centering d = 0 := by
      have hd0 : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      ext i a
      rw [centering, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.mul_apply]
      simp [hd0]
    show (Matrix.of fun i _ => v i : Matrix dIn d ℝ) * U = 0
    rw [← Matrix.mul_one U, ← hU, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ U, hP,
      h1, Matrix.zero_mul]
  · show q • (Uᵀ * (diagonal (c.scalesDir (0 : Modulation I G d) ℓ.castSucc) * p.1.1.read ℓ
      + diagonal (c.scales (p.2 j) ℓ.castSucc) * (0 : Matrix d (A.r ℓ) ℝ))) = 0
    rw [hs, hz, Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_zero, smul_zero]
  · show ((0 : Matrix (A.w ℓ) d ℝ) * diagonal (c.gates (p.2 j) ℓ)
      + p.1.1.write ℓ * diagonal (c.gatesDir (0 : Modulation I G d) ℓ)) * U = 0
    rw [hg, hz, Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.zero_mul]
  · show q • (Uᵀ * (diagonal (c.scalesDir (0 : Modulation I G d) (Fin.last L)) * p.1.1.D
      + diagonal (c.scales (p.2 j) (Fin.last L)) * (0 : Matrix d dOut ℝ))) = 0
    rw [hs, hz, Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.mul_zero, smul_zero]

/-! ### Generic parameters -/

omit [Fintype T] in
/-- **The generic conditions hold at generic parameters.** -/
private theorem generically_lnGood (c : Sharing L I G) (Y : GainSyms A) (hd : 4 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hw : ∀ ℓ, Fintype.card d ≤ Fintype.card (A.w ℓ))
    (hr : ∀ ℓ, ∃ W s₁ s₂, Rigid (d := d) (Y.alg ℓ) W s₁ s₂) (hS : 3 ≤ S)
    (hR : ∀ ℓ, Generically fun z : Matrix d (A.r ℓ) ℝ × (Fin S → d → ℝ) =>
      GoodRows z.2 → ReadRigid (Y.alg ℓ) z.1 z.2) :
    Generically fun p : GainModParams A I G S dIn dOut => LnGood c Y p := by
  -- the conditions of Theorem 2, and no gain is zero
  have h1 : Generically fun p : GainModParams A I G S dIn dOut => GoodAt c Y.frame p.matrices :=
    comp_linear (generically_goodAt c Y.frame hdIn hdOut hw hr)
      { toFun := fun p : GainModParams A I G S dIn dOut => p.matrices
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } fun q => ⟨((q.1, 0), q.2), rfl⟩
  have h2 : Generically fun p : GainModParams A I G S dIn dOut => ∀ ℓ x, p.1.2 ℓ x ≠ 0 :=
    Generically.all fun ℓ => Generically.all fun x => generically_ne_zero (contDiff_linear
      { toFun := fun p : GainModParams A I G S dIn dOut => p.1.2 ℓ x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }) (x₀ := ((0, fun _ _ => 1), 0)) one_ne_zero
  -- the reads
  have h3 : Generically fun p : GainModParams A I G S dIn dOut => ∀ ℓ i,
      GoodRows (fun j => (p.2 j).1 i) →
        ReadRigid (Y.alg ℓ) (p.1.1.read ℓ) fun j => (p.2 j).1 i :=
    Generically.all fun ℓ => Generically.all fun i => comp_linear (hR ℓ)
      { toFun := fun p : GainModParams A I G S dIn dOut => (p.1.1.read ℓ, fun j => (p.2 j).1 i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun z => ⟨((⟨0, Pi.single (M := fun ℓ => Matrix d (A.r ℓ) ℝ) ℓ z.1, 0, 0⟩, 0),
        fun j => (fun _ => z.2 j, 0)),
        Prod.ext (Pi.single_eq_same (M := fun ℓ => Matrix d (A.r ℓ) ℝ) ℓ z.1) rfl⟩
  -- the writes, the readout and the scales
  have h4 : Generically fun p : GainModParams A I G S dIn dOut => ∀ ℓ,
      ThreeRows (p.1.1.write ℓ)ᵀ :=
    Generically.all fun ℓ => comp_linear (generically_threeRows (d := d) (n := A.w ℓ)
        (le_trans (by omega) (hw ℓ)))
      { toFun := fun p : GainModParams A I G S dIn dOut => (p.1.1.write ℓ)ᵀ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun W => ⟨((⟨0, 0, Pi.single (M := fun ℓ => Matrix (A.w ℓ) d ℝ) ℓ Wᵀ, 0⟩, 0), 0),
        congrArg Matrix.transpose (Pi.single_eq_same (M := fun ℓ => Matrix (A.w ℓ) d ℝ) ℓ Wᵀ)⟩
  have h5 : Generically fun p : GainModParams A I G S dIn dOut => ThreeRows p.1.1.D :=
    comp_linear (generically_threeRows (d := d) (n := dOut) (by omega))
      { toFun := fun p : GainModParams A I G S dIn dOut => p.1.1.D
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun D => ⟨((⟨0, 0, 0, D⟩, 0), 0), rfl⟩
  have h6 : Generically fun p : GainModParams A I G S dIn dOut => ∀ i,
      ThreeRows (Matrix.of fun a j => (p.2 j).1 i a) :=
    Generically.all fun i => comp_linear (generically_threeRows (d := d) (n := Fin S)
        (by rwa [Fintype.card_fin]))
      { toFun := fun p : GainModParams A I G S dIn dOut => Matrix.of fun a j => (p.2 j).1 i a
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun M => ⟨(0, fun j => (fun _ a => M a j, 0)), rfl⟩
  exact ((((h1.and h2).and h3).and h4).and (h5.and h6)).mono fun p hp =>
    ⟨hp.1.1.1, hp.1.1.2, hp.1.2, hp.2.1, hp.2.2⟩

section Abstract

variable {ε q : ℝ} {U : Matrix d m ℝ}

/-- **The flat directions** at good parameters at which every timestep has only the flat directions
of the narrower network without conditioning: rescalings, layer symmetries and `E ↦ E + v 𝟏^⊤`. -/
private theorem flatOn_eq_range (hε : 0 < ε) (hq : q ≠ 0) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = centering d) (heval : ∀ (θ : GainParams A dIn dOut) (x : Matrix T dIn ℝ),
      A.eval 1 θ x = (A.withWidth m (rmsNorm ε)).eval 1 (narrow U q _ θ) x)
    (N : GainAdmissible (A.withWidth m (rmsNorm ε)) dIn dOut true) (hd : 4 ≤ Fintype.card d)
    {c : Sharing L I G} (hs : ∀ ℓ, ∃ i, c.scale ℓ = some i) (hg : ∀ ℓ, ∃ i, c.gate ℓ = some i)
    [Nontrivial (Fin S)] [Nonempty d] {p : GainModParams A I G S dIn dOut}
    (hp : LnGood c N.syms.toWidth p)
    (h1 : ∀ j, ∀ ξ ∈ flatOn ((A.withWidth m (rmsNorm ε)).eval (stream L m true))
        (narrow U q (rmsNorm ε) (gainFold c j p)), ∃ Ξ ∈ bases m L true, ∃ X y,
          ξ = plainDir N.syms (narrow U q (rmsNorm ε) (gainFold c j p)) Ξ X y) (j₀ : Fin S) :
    flatOn (gainFam A 1 c) p = LinearMap.range (lnDir c N.syms.toWidth p) := by
  have hf : ∀ ℓ, AnalyticOnNhd ℝ
    (fun q : (A.Γ ℓ → ℝ) × Matrix T (A.r ℓ) ℝ => A.f ℓ q.1 q.2) Set.univ := N.analytic
  refine le_antisymm (fun η hη => ?_) ?_
  · have h2 := (mem_flatOn_ln (A := A) hε hf heval c).1 hη
    choose Ξ hΞ X y hX using fun j => h1 j _ (h2 j)
    choose Z hZ using hΞ
    obtain ⟨l, v, h3⟩ := exists_direction hU hP hq hd hs hg hp (Z := fun j => (Z j : Matrix m m ℝ))
      (fun j => (Z j).2) (X := X) (y := y) (fun j => by rw [hX j, ← hZ j]; rfl) j₀
    exact ⟨((l, X j₀, y j₀), v), h3.symm⟩
  · rintro _ ⟨⟨⟨l, X, y⟩, v⟩, rfl⟩
    refine Submodule.add_mem _ ((mem_flatOn_ln (A := A) hε hf heval c).2 fun j => ?_)
      ((mem_flatOn_ln (A := A) hε hf heval c).2 fun j => ?_)
    · -- rescalings cancel, and the layer symmetries are flat
      have h2 := sym_mem_flatOn N (differentiable_eval_withWidth (A := A) hε hf) 1
        (narrow U q (rmsNorm ε) (gainFold c j p)) X y
      have h3 : foldDir c j p.matrices (gainSymLin c N.syms.toWidth p (l, X, y)).matrices
          = inDir (foldAt c j p.matrices) fun ℓ => (X ℓ).1 :=
        foldDir_symDir c N.syms.toWidth.frame p.matrices l X j
      have h4 : ((foldDir c j p.matrices (gainSymLin c N.syms.toWidth p (l, X, y)).matrices,
          (gainSymLin c N.syms.toWidth p (l, X, y)).1.2) : GainParams A dIn dOut)
          = (inDir (foldAt c j p.matrices) fun ℓ => (X ℓ).1,
            fun ℓ => (y ℓ : A.Γ ℓ → ℝ) * p.1.2 ℓ) := Prod.ext h3 rfl
      have h5 := (congrArg (narrow U q (rmsNorm ε)) h4).trans (narrow_inDir U q (rmsNorm ε)
        (gainFold c j p) (fun ℓ => (X ℓ).1) fun ℓ => (y ℓ : A.Γ ℓ → ℝ) * p.1.2 ℓ)
      exact (congrArg (· ∈ _) h5).mpr h2
    · -- the narrower network does not see `v 𝟏^⊤`
      have h2 := narrow_embLin (A := A) (I := I) (G := G) (dOut := dOut) hU hP q (rmsNorm ε) c j p v
      exact (congrArg (· ∈ _) h2).mpr (Submodule.zero_mem _)

/-- **Proposition 16 for abstract layers.** The layers of the narrower network, of the width `m`
under RMSNorm, have the properties `GainAdmissible`, and the matrices that read are rigid in the
sense of `ReadRigid`. -/
private theorem ae_funDimOn_lnNorm (hε : 0 < ε) (hq : q ≠ 0) (hU : Uᵀ * U = 1)
    (hP : U * Uᵀ = centering d) (heval : ∀ (θ : GainParams A dIn dOut) (x : Matrix T dIn ℝ),
      A.eval 1 θ x = (A.withWidth m (rmsNorm ε)).eval 1 (narrow U q _ θ) x)
    (N : GainAdmissible (A.withWidth m (rmsNorm ε)) dIn dOut true) (hd : 4 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hw : ∀ ℓ, Fintype.card d ≤ Fintype.card (A.w ℓ))
    (hr : ∀ ℓ, ∃ W s₁ s₂, Rigid (d := d) (N.syms.alg ℓ) W s₁ s₂) (hS : 3 ≤ S)
    (hR : ∀ ℓ, Generically fun z : Matrix d (A.r ℓ) ℝ × (Fin S → d → ℝ) =>
      GoodRows z.2 → ReadRigid (N.syms.alg ℓ) z.1 z.2)
    (c : Sharing L I G) (hs : ∀ ℓ, ∃ i, c.scale ℓ = some i) (hg : ∀ ℓ, ∃ i, c.gate ℓ = some i)
    (μ : Measure (GainModParams A I G S dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (gainFam A 1 c) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + N.syms.count + Fintype.card dIn)
      = Module.finrank ℝ (GainModParams A I G S dIn dOut) := by
  have hd0 : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hS2 : Nontrivial (Fin S) := Fin.nontrivial_iff_two_le.2 (by omega)
  let j₀ : Fin S := ⟨0, by omega⟩
  -- at almost all parameters the folded weights of every timestep are generic for the narrower
  -- network
  have hplain : ∀ᵐ p ∂μ, ∀ j, (p.2 j).NeZero →
      ∀ ξ ∈ flatOn ((A.withWidth m (rmsNorm ε)).eval (stream L m true))
        (narrow U q (rmsNorm ε) (gainFold c j p)), ∃ Ξ ∈ bases m L true, ∃ X y,
          ξ = plainDir N.syms (narrow U q (rmsNorm ε) (gainFold c j p)) Ξ X y :=
    ae_all_iff.2 fun j => ae_of_submersion Measure.addHaar μ (isOpen_neZero' j)
      (contDiff_narrow_fold (n := 1) U q _ c j).contDiffOn
      (fun _ hp => surjective_fderiv_narrow_fold hU hq _ c j hp)
      (N.ae_exists_plainDir Measure.addHaar)
  filter_upwards [hplain, (generically_lnGood c N.syms.toWidth hd hdIn hdOut hw hr hS hR).ae μ]
    with p h1 hp
  have h2 := funDimOn_add_finrank_flatOn (gainFam A 1 c) p
    fun z => differentiableAt_gainFam_ln (A := A) hε N.analytic heval c p z
  rw [flatOn_eq_range hε hq hU hP heval N hd hs hg hp
    (fun j => h1 j (hp.good.1.ne_zero j)) j₀, finrank_range_lnDir hp.good j₀] at h2
  exact h2

end Abstract

end Narrow
/-! ### The layers of the proposition -/

/-- **The layers of Proposition 16** in a network of width `d`, for the token `t`: MLP layers with
at least `d` hidden units, and attention layers with normalized queries and keys, whose heads have
the width `d_h ≤ d - 2` and the total width `H d_h ≥ d`. In the paper `H d_h = d`, and then `H ≥ 2`
and `d ≥ 4` give `d_h ≤ d - 2`. -/
def GainKind.LayerNormScope {T : Type} (d : Type*) [Fintype d] (t : T) : GainKind T → Prop
  | .plain (@PosBlockSpec.attention _ _ _ _ _ _ _ _ _ _ _) => False
  | .plain s => s.Wide d
  | @GainKind.normalized _ sees _ H dh _ _ _ K _ R ν =>
      (Fintype.card dh + 2 ≤ Fintype.card d ∧ Fintype.card d ≤ Fintype.card H * Fintype.card dh)
        ∧ GainKind.TokenScope sees K R t true ∧ 0 < ν

variable {T : Type} {d dIn dOut : Type} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dIn] [Fintype dOut]
variable {κ : Fin L → GainKind T} {I G : Type*} [Fintype I] [Fintype G] {S : ℕ}

/-- **(F2) for the kinds of layers of a residual network,** as a hypothesis on a width `m`: the
functional dimension without conditioning under pre-RMSNorm, with any constant. -/
def ResidualF2 (κ : Fin L → GainKind T) (m dIn dOut : Type) [Fintype m] [DecidableEq m]
    [Fintype dIn] [Fintype dOut] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ (μ : Measure (GainParams (GainArch.ofKinds (d := m) (rmsNorm ε) κ) dIn dOut))
    [μ.IsAddHaarMeasure],
    ∀ᵐ θ ∂μ, funDimOn ((GainArch.ofKinds (d := m) (rmsNorm ε) κ).eval 1) θ
        + (Fintype.card m * (Fintype.card m - 1) / 2 + ∑ ℓ, (κ ℓ).sym)
      = Module.finrank ℝ (GainParams (GainArch.ofKinds (d := m) (rmsNorm ε) κ) dIn dOut)

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- The layers of the proposition are in the scope of Theorem 2, for hidden states of the width `d`
and for those of the width `d - 1`. -/
theorem GainKind.LayerNormScope.scope {κ : GainKind T} {t : T}
    (hκ : κ.LayerNormScope d t) {m : Type*} [Fintype m]
    (hm : Fintype.card d ≤ Fintype.card m + 2) (hm' : Fintype.card m ≤ Fintype.card d) :
    κ.Scope m t true := by
  cases κ with
  | plain s =>
    cases s with
    | attention sees H dh K b R => exact hκ.elim
    | tanh hid => exact le_trans hm' hκ
    | gelu hid => exact le_trans hm' hκ
    | swiglu hid => exact le_trans hm' hκ
    | geglu hid => exact le_trans hm' hκ
  | normalized sees H dh K b R ν =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hκ
    exact ⟨⟨by omega, by omega⟩, h3, h4⟩

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- Every layer of the proposition writes at least `d` numbers. -/
private theorem GainKind.LayerNormScope.le_width {κ : GainKind T} {t : T}
    (hκ : κ.LayerNormScope d t) : Fintype.card d ≤ Fintype.card κ.w := by
  cases κ with
  | plain s =>
    cases s with
    | attention sees H dh K b R => exact hκ.elim
    | tanh hid => exact hκ
    | gelu hid => exact hκ
    | swiglu hid => exact hκ
    | geglu hid => exact hκ
  | normalized sees H dh K b R ν => exact hκ.1.2.trans (Fintype.card_prod H dh).ge

omit [Fintype T] [DecidableEq T] in
/-- **The generic reads of the layers of the proposition are rigid** in the sense of `ReadRigid`. -/
private theorem GainKind.LayerNormScope.generically_readRigid {κ : GainKind T} {t : T}
    (hκ : κ.LayerNormScope d t) (hd : 4 ≤ Fintype.card d) (hS : 2 ≤ S) :
    Generically fun z : Matrix d κ.r ℝ × (Fin S → d → ℝ) =>
      GoodRows z.2 → ReadRigid κ.alg z.1 z.2 := by
  have : Nontrivial (Fin S) := Fin.nontrivial_iff_two_le.2 hS
  classical
  cases κ with
  | plain s =>
    cases s with
    | attention sees H dh K b R => exact hκ.elim
    | tanh hid =>
      have h : Fintype.card d ≤ Fintype.card hid := hκ
      exact generically_readRigid_bot (r := hid) (w := hid) hd (by omega)
    | gelu hid =>
      have h : Fintype.card d ≤ Fintype.card hid := hκ
      exact generically_readRigid_bot (r := hid) (w := hid) hd (by omega)
    | swiglu hid =>
      have h : Fintype.card d ≤ Fintype.card hid := hκ
      exact @generically_readRigid_unitPair d (Fin S) _ _ _ hid _ (Classical.decEq hid) _ hd
        (by omega)
    | geglu hid =>
      have h : Fintype.card d ≤ Fintype.card hid := hκ
      exact @generically_readRigid_unitPair d (Fin S) _ _ _ hid _ (Classical.decEq hid) _ hd
        (by omega)
  | normalized sees H dh K b R ν =>
    exact @generically_readRigid_valuePair d (Fin S) _ _ _ H dh _ (Classical.decEq H) _ _ hd
      hκ.1.1 hκ.1.2

set_option linter.unusedSectionVars false in
/-- **Proposition 16 (Free modulation under LayerNorm).** Every layer and the readout have a free
scale, every layer a free gate; they may be shared. The hypothesis `hF2` is (F2) for the residual
network of width `d - 1` with the same layers. `Gains/Residual.lean` proves it, and
`Gains/Admissible.lean` puts the two together. -/
theorem ae_funDimOn_layerNorm_of_residualF2 {ε : ℝ} (hε : 0 < ε) (t : T)
    (hκ : ∀ ℓ, (κ ℓ).LayerNormScope d t) (hd : 4 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hF2 : ResidualF2 κ (Fin (Fintype.card d - 1)) dIn dOut) (c : Sharing L I G)
    (hc : c.Enough false) (hS : 3 ≤ S)
    (μ : Measure (GainModParams (GainArch.ofKinds (d := d) (lnNorm ε) κ) I G S dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (gainFam (GainArch.ofKinds (d := d) (lnNorm ε) κ) 1 c) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + ∑ ℓ, (κ ℓ).sym + Fintype.card dIn)
      = Module.finrank ℝ
        (GainModParams (GainArch.ofKinds (d := d) (lnNorm ε) κ) I G S dIn dOut) := by
  -- an orthonormal basis of the rows of mean zero
  obtain ⟨U, hU, hP⟩ := exists_orthonormal_centering d
  have hP' : U * Uᵀ = centering d := hP
  have hm : Fintype.card (Fin (Fintype.card d - 1)) = Fintype.card d - 1 := Fintype.card_fin _
  have hm0 : 0 < Fintype.card (Fin (Fintype.card d - 1)) := by omega
  have hm1 : (0 : ℝ) < Fintype.card (Fin (Fintype.card d - 1)) := Nat.cast_pos.2 hm0
  have hd1 : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 (by omega)
  have hε' := div_pos (mul_pos hε hd1) hm1
  -- the scope, for both widths
  have hκd : ∀ ℓ, (κ ℓ).Scope d t true := fun ℓ => (hκ ℓ).scope (by omega) le_rfl
  have hκm : ∀ ℓ, (κ ℓ).Scope (Fin (Fintype.card d - 1)) t true := fun ℓ =>
    (hκ ℓ).scope (by omega) (by omega)
  -- the properties of the narrower network
  have hcount : (gainSyms (rmsNorm (ε * (Fintype.card d : ℝ)
      / (Fintype.card (Fin (Fintype.card d - 1)) : ℝ))) κ hm0 hκm).count = ∑ ℓ, (κ ℓ).sym :=
    Finset.sum_congr rfl fun ℓ _ => (κ ℓ).finrank_alg_add_finrank_scal hm0 (hκm ℓ)
  let N : GainAdmissible (GainArch.ofKinds (d := Fin (Fintype.card d - 1)) (rmsNorm
      (ε * (Fintype.card d : ℝ) / (Fintype.card (Fin (Fintype.card d - 1)) : ℝ))) κ)
      dIn dOut true :=
    { ε := _
      eps_pos := hε'
      norm := rfl
      analytic := fun ℓ => (κ ℓ).analyticOnNhd_f (hκm ℓ)
      le_dIn := by omega
      le_dOut := by omega
      le_width := fun ℓ => le_trans (by omega) (hκ ℓ).le_width
      syms := gainSyms _ κ hm0 hκm
      rigid := fun ℓ => (κ ℓ).exists_rigid hm0 (hκm ℓ)
      plain := fun ν _ => by
        filter_upwards [hF2 _ hε' ν] with θ hθ
        rw [hcount, basisDim, ite_eq_left rfl, one_mul]
        exact hθ }
  have key := ae_funDimOn_lnNorm (A := GainArch.ofKinds (d := d) (lnNorm ε) κ) (S := S) hε'
    (Real.sqrt_pos.2 (div_pos hd1 hm1)).ne' hU hP' (eval_narrow rfl hU hP' hm0) N hd hdIn hdOut
    (fun ℓ => (hκ ℓ).le_width) (fun ℓ => (κ ℓ).exists_rigid (by omega) (hκd ℓ)) hS
    (fun ℓ => (hκ ℓ).generically_readRigid hd (by omega)) c hc.1 hc.2 μ
  filter_upwards [key] with p hp
  rw [← hcount]
  exact hp

end Diffusion
