import Diffusion.Gains.Defs
import Diffusion.Modulated.Transformer

/-!
# The functional dimension of modulated networks whose layers have gains

Paper, **Theorem 2**, for abstract layers with gains. The proof uses of the layers only what
`GainAdmissible` collects: that they are analytic, (F2) of the paper, the layer symmetries, and a
rigid read for every layer.

"By (F2) the flat directions of (1) at generic weights are those of the changes of basis and of the
layer symmetries". So at every timestep the direction of the folded weights is a sum of these. The
gains have no scale in front of them, so their direction is the same scaling at all timesteps. The
matrices satisfy equations (8) to (11), and `Modulated/Compare.lean` applies to them.

* `GainSyms`: the layer symmetries, to first order. Those of the matrices are pairs `(X, X')` as in
  `LayerSyms`; those of the gains are scalings `γ ↦ γ + y ⊙ γ`. `GainSyms.count`: their number.
* `gainSymLin`: the direction that belongs to rescalings and layer symmetries.
* `GainArch.analyticOnNhd_eval`: the network is analytic in the matrices and the gains.
* `GainRegular.differentiableAt_gainFam`, `GainRegular.gainSymLin_mem_flatOn`: the network at
  `S` timesteps is differentiable, and rescalings and layer symmetries are flat at all parameters.
* `GainRegular`: what the upper bounds use of the layers. `GainRegular.ae_funDimOn_le`: the upper
  bound without conditioning. `GainAdmissible`: the same with (F2).
* `bases`, `plainDir`, `GainAdmissible.ae_exists_plainDir`: the changes of basis to first order, and
  the flat directions without conditioning at almost all weights.
* `GainAdmissible.ae_flatOn`: at two or more timesteps the flat directions at almost all parameters
  are these. `GainAdmissible.ae_funDimOn`: Theorem 2 at two or more timesteps.
* `GainAdmissible.ae_funDimOn_one`: Theorem 2 at one timestep.
-/

namespace Diffusion

open Matrix Skips MeasureTheory
open HyperLatent (Generically)
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {A : GainArch T d L} {I G : Type*} [Fintype I] [Fintype G] {S : ℕ}

/-- The measurable sets of the weights are the Borel sets. -/
instance : BorelSpace (GainParams A dIn dOut) :=
  (Prod.borelSpace : BorelSpace (Params A.frame dIn dOut × ∀ ℓ, A.Γ ℓ → ℝ))

/-- The measurable sets of the parameters are the Borel sets. -/
instance : BorelSpace (GainModParams A I G S dIn dOut) := by
  have : BorelSpace (Fin S → Modulation I G d) :=
    Pi.borelSpace (X := fun _ : Fin S => Modulation I G d)
  exact (Prod.borelSpace : BorelSpace (GainParams A dIn dOut × (Fin S → Modulation I G d)))

/-! ### The layer symmetries -/

/-- **The symmetries inside the layers** of a network with gains, to first order: the pairs `(X, X')
∈ alg ℓ` move `W_read` along `W_read X` and `W_write` along `-X' W_write`, and the rows `y ∈ scal ℓ`
move the gains `γ` along `y ⊙ γ`. -/
structure GainSyms (A : GainArch T d L) where
  alg : ∀ ℓ, Submodule ℝ (Matrix (A.r ℓ) (A.r ℓ) ℝ × Matrix (A.w ℓ) (A.w ℓ) ℝ)
  scal : ∀ ℓ, Submodule ℝ (A.Γ ℓ → ℝ)
  fderiv_f : ∀ ℓ, ∀ X ∈ alg ℓ, ∀ (γ : A.Γ ℓ → ℝ) (N : Matrix T (A.r ℓ) ℝ),
    fderiv ℝ (A.f ℓ γ) N (N * X.1) = A.f ℓ γ N * X.2
  fderiv_γ : ∀ ℓ, ∀ y ∈ scal ℓ, ∀ (γ : A.Γ ℓ → ℝ) (N : Matrix T (A.r ℓ) ℝ),
    fderiv ℝ (fun γ => A.f ℓ γ N) γ (y * γ) = 0

/-- **The number of layer symmetries.** -/
noncomputable def GainSyms.count (Y : GainSyms A) : ℕ :=
  ∑ ℓ, (Module.finrank ℝ (Y.alg ℓ) + Module.finrank ℝ (Y.scal ℓ))

omit [Fintype d] [DecidableEq d] in
/-- The symmetries of the matrices, for the widths alone. -/
def GainSyms.frame (Y : GainSyms A) : LayerSyms A.frame where
  alg := Y.alg
  fderiv_f ℓ X _ N := by
    show fderiv ℝ (fun _ : Matrix T (A.r ℓ) ℝ => (0 : Matrix T (A.w ℓ) ℝ)) N (N * X.1) = 0 * X.2
    rw [fderiv_fun_const, Matrix.zero_mul]
    rfl

/-- **The direction of rescalings and layer symmetries** at the parameters `p`: `symLin` on the
matrices and the modulations, and `y_ℓ ⊙ γ_ℓ` on the gains. It is linear. -/
noncomputable def gainSymLin (c : Sharing L I G) (Y : GainSyms A)
    (p : GainModParams A I G S dIn dOut) :
    (Modulation I G d × (∀ ℓ, Y.alg ℓ) × ∀ ℓ, Y.scal ℓ) →ₗ[ℝ] GainModParams A I G S dIn dOut where
  toFun q := (((symLin c Y.frame p.matrices (q.1, q.2.1)).1,
    fun ℓ => (q.2.2 ℓ : A.Γ ℓ → ℝ) * p.1.2 ℓ), (symLin c Y.frame p.matrices (q.1, q.2.1)).2)
  map_add' q q' := by
    have h := (symLin c Y.frame p.matrices).map_add (q.1, q.2.1) (q'.1, q'.2.1)
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Prod.ext h1 (funext fun ℓ => add_mul _ _ _)) h2
  map_smul' t q := by
    have h := (symLin c Y.frame p.matrices).map_smul t (q.1, q.2.1)
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (Prod.ext h1 (funext fun ℓ => smul_mul_assoc _ _ _)) h2

/-! ### Theorem 2 -/

/-- **What the upper bounds use of the layers of a network with gains,** with or without skips. -/
structure GainRegular (A : GainArch T d L) (dIn dOut : Type*) [Fintype dIn] [Fintype dOut] where
  /-- the constant of the RMSNorm -/
  ε : ℝ
  eps_pos : 0 < ε
  norm : A.χ = rmsNorm ε
  analytic : ∀ ℓ, AnalyticOnNhd ℝ
    (fun q : (A.Γ ℓ → ℝ) × Matrix T (A.r ℓ) ℝ => A.f ℓ q.1 q.2) Set.univ
  le_dIn : Fintype.card d ≤ Fintype.card dIn
  le_dOut : Fintype.card d ≤ Fintype.card dOut
  le_width : ∀ ℓ, Fintype.card d ≤ Fintype.card (A.w ℓ)
  /-- the layer symmetries -/
  syms : GainSyms A
  rigid : ∀ ℓ, ∃ W s₁ s₂, Rigid (d := d) (syms.alg ℓ) W s₁ s₂

/-- **What the theorems use of the layers of a network with gains,** with or without skips. -/
structure GainAdmissible (A : GainArch T d L) (dIn dOut : Type*) [Fintype dIn] [Fintype dOut]
    (skips : Bool) extends GainRegular A dIn dOut where
  /-- (F2): the functional dimension without conditioning -/
  plain : ∀ (ν : Measure (GainParams A dIn dOut)) [ν.IsAddHaarMeasure],
    ∀ᵐ θ ∂ν, funDimOn (A.eval (stream L d skips)) θ
        + (basisDim L (Fintype.card d) skips + syms.count)
      = Module.finrank ℝ (GainParams A dIn dOut)

/-- **The generic conditions on the parameters:** those on the matrices and the modulations
(`GoodAt`), and that no gain is zero. -/
def GainGood (c : Sharing L I G) (Y : GainSyms A) (p : GainModParams A I G S dIn dOut) : Prop :=
  GoodAt c Y.frame p.matrices ∧ ∀ ℓ x, p.1.2 ℓ x ≠ 0

omit [Fintype T] [Fintype dIn] [Fintype I] [Fintype G] in
/-- Rescalings and layer symmetries are independent at good parameters. -/
theorem gainSymLin_injective {c : Sharing L I G} {Y : GainSyms A}
    {p : GainModParams A I G S dIn dOut} (hp : GainGood c Y p) (j₀ : Fin S) :
    Function.Injective (gainSymLin c Y p) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  have h : gainSymLin c Y p q = 0 := LinearMap.mem_ker.1 hq
  -- the matrices and the modulations
  have h1 : symLin c Y.frame p.matrices (q.1, q.2.1) = 0 :=
    Prod.ext (congrArg (fun z : GainModParams A I G S dIn dOut => z.1.1) h)
      (congrArg (fun z : GainModParams A I G S dIn dOut => z.2) h)
  have h2 : (q.1, q.2.1) = 0 := symLin_injective hp.1 j₀ (h1.trans (map_zero _).symm)
  have h2l : q.1 = 0 := congrArg Prod.fst h2
  have h2r : q.2.1 = 0 := congrArg Prod.snd h2
  -- the gains are not zero
  have h3 : q.2.2 = 0 := by
    refine funext fun ℓ => Subtype.ext (funext fun x => ?_)
    have h4 : (q.2.2 ℓ : A.Γ ℓ → ℝ) x * p.1.2 ℓ x = 0 :=
      congrFun (congrFun (congrArg (fun z : GainModParams A I G S dIn dOut => z.1.2) h) ℓ) x
    exact (mul_eq_zero.1 h4).resolve_right (hp.2 ℓ x)
  exact Prod.ext h2l (Prod.ext h2r h3)

/-! ### The network is analytic in its parameters -/

omit [DecidableEq d] in
/-- **The outputs are analytic in the matrices and the gains,** if the layers and the normalization
are analytic. -/
theorem GainArch.analyticOnNhd_eval (hf : ∀ ℓ, AnalyticOnNhd ℝ
      (fun q : (A.Γ ℓ → ℝ) × Matrix T (A.r ℓ) ℝ => A.f ℓ q.1 q.2) Set.univ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (M : Fin L → Matrix d d ℝ) (x : Matrix T dIn ℝ) :
    AnalyticOnNhd ℝ (fun θ : GainParams A dIn dOut => A.eval M θ x) Set.univ := by
  -- the components of the weights
  have hE : AnalyticOnNhd ℝ (fun θ : GainParams A dIn dOut => θ.1.E) Set.univ :=
    (contDiff_linear (n := ⊤)
      { toFun := fun θ : GainParams A dIn dOut => θ.1.E
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).analyticOnNhd
  have hr : ∀ ℓ, AnalyticOnNhd ℝ (fun θ : GainParams A dIn dOut => θ.1.read ℓ) Set.univ :=
    fun ℓ => (contDiff_linear (n := ⊤)
      { toFun := fun θ : GainParams A dIn dOut => θ.1.read ℓ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).analyticOnNhd
  have hw : ∀ ℓ, AnalyticOnNhd ℝ (fun θ : GainParams A dIn dOut => θ.1.write ℓ) Set.univ :=
    fun ℓ => (contDiff_linear (n := ⊤)
      { toFun := fun θ : GainParams A dIn dOut => θ.1.write ℓ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).analyticOnNhd
  have hD : AnalyticOnNhd ℝ (fun θ : GainParams A dIn dOut => θ.1.D) Set.univ :=
    (contDiff_linear (n := ⊤)
      { toFun := fun θ : GainParams A dIn dOut => θ.1.D
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).analyticOnNhd
  have hγ : ∀ ℓ, AnalyticOnNhd ℝ (fun θ : GainParams A dIn dOut => θ.2 ℓ) Set.univ :=
    fun ℓ => (contDiff_linear (n := ⊤)
      { toFun := fun θ : GainParams A dIn dOut => θ.2 ℓ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).analyticOnNhd
  -- the hidden states, one after the other
  have hh : ∀ ℓ : Fin (L + 1),
      AnalyticOnNhd ℝ (fun θ : GainParams A dIn dOut => A.hidden M θ x ℓ) Set.univ := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      simp only [GainArch.hidden_zero]
      exact analyticOnNhd_matrix_mul analyticOnNhd_const hE
    | succ ℓ ih =>
      simp only [GainArch.hidden_succ]
      have h1 : AnalyticOnNhd ℝ (fun θ : GainParams A dIn dOut =>
          (θ.2 ℓ, A.χ (A.hidden M θ x ℓ.castSucc) * θ.1.read ℓ)) Set.univ :=
        (hγ ℓ).prod (analyticOnNhd_matrix_mul (hχ.comp ih (Set.mapsTo_univ _ _)) (hr ℓ))
      exact (analyticOnNhd_matrix_mul ih analyticOnNhd_const).add
        (analyticOnNhd_matrix_mul ((hf ℓ).comp h1 (Set.mapsTo_univ _ _)) (hw ℓ))
  exact analyticOnNhd_matrix_mul (hχ.comp (hh _) (Set.mapsTo_univ _ _)) hD

/-! ### The network at fixed gains -/

/-- The network at the fixed gains `γ`, as an architecture without gains. -/
private def atGains (A : GainArch T d L) (γ : ∀ ℓ, A.Γ ℓ → ℝ) : Arch T d L where
  r := A.r
  w := A.w
  f ℓ := A.f ℓ (γ ℓ)
  χ := A.χ

/-- The matrices of the network are the weights of the network at fixed gains. -/
private def toGains (A : GainArch T d L) (γ : ∀ ℓ, A.Γ ℓ → ℝ) :
    Params A.frame dIn dOut ≃ₗ[ℝ] Params (atGains A γ) dIn dOut where
  toFun θ := ⟨θ.E, θ.read, θ.write, θ.D⟩
  invFun θ := ⟨θ.E, θ.read, θ.write, θ.D⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype T] [DecidableEq d] [Fintype dOut] in
/-- The two networks are the same function. -/
private theorem eval_atGains (M : Fin L → Matrix d d ℝ) (θ : GainParams A dIn dOut)
    (x : Matrix T dIn ℝ) : A.eval M θ x = eval (atGains A θ.2) M (toGains A θ.2 θ.1) x :=
  rfl

/-- The line through `a` along `b`. -/
private theorem hasDerivAt_line_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a b : V) : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a

section Flat

variable (hf : ∀ ℓ, AnalyticOnNhd ℝ
    (fun q : (A.Γ ℓ → ℝ) × Matrix T (A.r ℓ) ℝ => A.f ℓ q.1 q.2) Set.univ)
  (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
include hf hχ

omit hχ [Fintype d] [DecidableEq d] in
/-- At fixed gains the maps of the layers are differentiable. -/
private theorem differentiable_f_atGains (γ : ∀ ℓ, A.Γ ℓ → ℝ) (ℓ : Fin L) :
    Differentiable ℝ ((atGains A γ).f ℓ) := fun N =>
  ((hf ℓ) (γ ℓ, N) trivial).differentiableAt.comp N
    ((differentiableAt_const (γ ℓ)).prodMk differentiableAt_id)

omit [DecidableEq d] in
/-- **Along the matrices alone** the network moves as the one at fixed gains. -/
private theorem fderiv_eval_matrices (M : Fin L → Matrix d d ℝ) (θ : GainParams A dIn dOut)
    (η : Params A.frame dIn dOut) (x : Matrix T dIn ℝ) :
    fderiv ℝ (fun θ : GainParams A dIn dOut => A.eval M θ x) θ (η, 0)
      = fderiv ℝ (fun ξ : Params (atGains A θ.2) dIn dOut => eval (atGains A θ.2) M ξ x)
        (toGains A θ.2 θ.1) (toGains A θ.2 η) := by
  have h1 := (GainArch.analyticOnNhd_eval (dOut := dOut) hf hχ M x θ
    trivial).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_line_smul θ (η, 0)) (by rw [zero_smul, add_zero])
  have h2 := (differentiable_eval (S := M) (dOut := dOut) (differentiable_f_atGains hf θ.2)
    (fun h => (hχ h trivial).differentiableAt) x
    (toGains A θ.2 θ.1)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_line_smul (toGains A θ.2 θ.1) (toGains A θ.2 η)) (by rw [zero_smul, add_zero])
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  have h3 : θ + t • ((η, 0) : GainParams A dIn dOut) = (θ.1 + t • η, θ.2) :=
    Prod.ext rfl (by simp)
  show A.eval M (θ + t • ((η, 0) : GainParams A dIn dOut)) x = _
  rw [h3]
  rfl

omit [DecidableEq d] in
/-- **The layer symmetries of the matrices are flat.** -/
private theorem inDir_mem_flatOn (Y : GainSyms A) (M : Fin L → Matrix d d ℝ)
    (θ : GainParams A dIn dOut) (X : ∀ ℓ, Y.frame.alg ℓ) :
    ((inDir θ.1 fun ℓ => (X ℓ).1, 0) : GainParams A dIn dOut) ∈ flatOn (A.eval M) θ := by
  refine mem_flatOn.2 fun x => (fderiv_eval_matrices hf hχ M θ _ x).trans ?_
  -- the symmetries of the network at fixed gains
  let Y' : LayerSyms (atGains A θ.2) :=
    { alg := Y.alg
      fderiv_f := fun ℓ X hX N => Y.fderiv_f ℓ X hX (θ.2 ℓ) N }
  have h := inDir_mem_flat (differentiable_f_atGains hf θ.2)
    (fun h => (hχ h trivial).differentiableAt) Y' M (toGains A θ.2 θ.1)
    (X := fun ℓ => (X ℓ).1) fun ℓ => (X ℓ).2
  rw [flat_eq_flatOn, mem_flatOn] at h
  exact h x

omit [DecidableEq d] in
/-- **The scalings of the gains are flat:** along them no hidden state moves. -/
private theorem scal_mem_flatOn (Y : GainSyms A) (M : Fin L → Matrix d d ℝ)
    (θ : GainParams A dIn dOut) (y : ∀ ℓ, Y.scal ℓ) :
    ((0, fun ℓ => (y ℓ : A.Γ ℓ → ℝ) * θ.2 ℓ) : GainParams A dIn dOut) ∈ flatOn (A.eval M) θ := by
  refine mem_flatOn.2 fun x => ?_
  set v : ∀ ℓ, A.Γ ℓ → ℝ := fun ℓ => (y ℓ : A.Γ ℓ → ℝ) * θ.2 ℓ with hv
  -- the matrices do not move
  have hline : ∀ t : ℝ, θ + t • ((0, v) : GainParams A dIn dOut) = (θ.1, θ.2 + t • v) :=
    fun t => Prod.ext (by simp) rfl
  have hχ' : ∀ {h : ℝ → Matrix T d ℝ}, HasDerivAt h 0 0 →
      HasDerivAt (fun t => A.χ (h t)) 0 0 := fun hh =>
    ((hχ _ trivial).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hh).congr_deriv
      (map_zero _)
  -- the hidden states do not move to first order
  have hh : ∀ ℓ : Fin (L + 1), HasDerivAt
      (fun t : ℝ => A.hidden M ((θ.1, θ.2 + t • v) : GainParams A dIn dOut) x ℓ) 0 0 := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      simp only [GainArch.hidden_zero]
      exact hasDerivAt_const _ _
    | succ ℓ ih =>
      simp only [GainArch.hidden_succ]
      -- the input `N = χ(h) W_read` of the map of the layer does not move
      have hN := (hasDerivAt_matrix_mul (hχ' ih) (hasDerivAt_const (0 : ℝ) (θ.1.read ℓ)))
      rw [Matrix.zero_mul, Matrix.mul_zero, add_zero] at hN
      -- the gains move along `y ⊙ γ`
      have hγ : HasDerivAt (fun t : ℝ => (θ.2 + t • v) ℓ) (v ℓ) 0 :=
        hasDerivAt_line_smul (θ.2 ℓ) (v ℓ)
      set N := A.χ (A.hidden M ((θ.1, θ.2 + (0 : ℝ) • v) : GainParams A dIn dOut) x ℓ.castSucc)
        * θ.1.read ℓ with hNdef
      have hF := ((hf ℓ) (θ.2 ℓ, N) trivial).differentiableAt
      -- so the numbers of the layer do not move
      have h0 : fderiv ℝ (fun q : (A.Γ ℓ → ℝ) × Matrix T (A.r ℓ) ℝ => A.f ℓ q.1 q.2) (θ.2 ℓ, N)
          (v ℓ, 0) = 0 := by
        have h1 : HasDerivAt (fun t : ℝ => A.f ℓ (θ.2 ℓ + t • v ℓ) N) _ 0 :=
          hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
            ((hasDerivAt_line_smul (θ.2 ℓ) (v ℓ)).prodMk (hasDerivAt_const (0 : ℝ) N))
            (Prod.ext (by simp) rfl)
        have h2 : DifferentiableAt ℝ (fun γ => A.f ℓ γ N) (θ.2 ℓ) :=
          DifferentiableAt.comp (g := fun q : (A.Γ ℓ → ℝ) × Matrix T (A.r ℓ) ℝ => A.f ℓ q.1 q.2)
            (f := fun γ => (γ, N)) (θ.2 ℓ) hF
            (differentiableAt_id.prodMk (differentiableAt_const N))
        have h3 := h2.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
          (hasDerivAt_line_smul (θ.2 ℓ) (v ℓ)) (by simp)
        exact (h1.unique h3).trans (Y.fderiv_γ ℓ _ (y ℓ).2 (θ.2 ℓ) N)
      have hfr := (hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hγ.prodMk hN)
        (Prod.ext (by simp) hNdef)).congr_deriv h0
      have hs := (hasDerivAt_matrix_mul ih (hasDerivAt_const (0 : ℝ) (M ℓ))).add
        (hasDerivAt_matrix_mul hfr (hasDerivAt_const (0 : ℝ) (θ.1.write ℓ)))
      refine hs.congr_deriv ?_
      simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero]
  -- nor does the output
  have ho := hasDerivAt_matrix_mul (hχ' (hh (Fin.last L))) (hasDerivAt_const (0 : ℝ) θ.1.D)
  rw [Matrix.zero_mul, Matrix.mul_zero, add_zero] at ho
  have h1 := (GainArch.analyticOnNhd_eval (dOut := dOut) hf hχ M x θ
    trivial).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hasDerivAt_line_smul θ (0, v)) (by rw [zero_smul, add_zero])
  refine h1.unique (ho.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
  show A.eval M (θ + t • ((0, v) : GainParams A dIn dOut)) x = _
  rw [hline]
  rfl

end Flat

/-! ### Flat directions of the network without conditioning -/

/-- The first-order changes of basis of a network: one antisymmetric matrix for all hidden states
with skips, and one for every hidden state without. -/
noncomputable def bases (d : Type*) [Fintype d] (L : ℕ) (skips : Bool) :
    Submodule ℝ (Fin (L + 1) → Matrix d d ℝ) :=
  if skips then antiConst d L else antiFamilies d L

/-- Their number. -/
private theorem finrank_bases (skips : Bool) :
    Module.finrank ℝ (bases d L skips) = basisDim L (Fintype.card d) skips := by
  cases skips with
  | false => exact finrank_antiFamilies
  | true => exact finrank_antiConst.trans (one_mul _).symm

/-- **The direction of changes of basis `Ξ`, layer symmetries `X` and scalings `y` of the gains** at
the weights `θ`. -/
def plainDir (Y : GainSyms A) (θ : GainParams A dIn dOut) (Ξ : Fin (L + 1) → Matrix d d ℝ)
    (X : ∀ ℓ, Y.alg ℓ) (y : ∀ ℓ, Y.scal ℓ) : GainParams A dIn dOut :=
  (cobDir θ.1 Ξ + inDir θ.1 (fun ℓ => (X ℓ).1), fun ℓ => (y ℓ : A.Γ ℓ → ℝ) * θ.2 ℓ)

/-- The weights at which these directions are independent. -/
private def PlainGood (Y : GainSyms A) (θ : GainParams A dIn dOut) : Prop :=
  ((θ.1.E.rank = Fintype.card d ∧ ∀ ℓ, (θ.1.write ℓ).rank = Fintype.card d)
    ∧ ∀ ℓ, Rigid₀ (Y.alg ℓ) (θ.1.read ℓ)) ∧ ∀ ℓ x, θ.2 ℓ x ≠ 0

omit [Fintype T] [Fintype dOut] in
/-- At these weights the directions are independent. -/
private theorem eq_zero_of_plainDir {Y : GainSyms A} {θ : GainParams A dIn dOut}
    (hθ : PlainGood Y θ) {Ξ : Fin (L + 1) → Matrix d d ℝ} {X : ∀ ℓ, Y.alg ℓ} {y : ∀ ℓ, Y.scal ℓ}
    (h : plainDir Y θ Ξ X y = 0) : Ξ = 0 ∧ X = 0 ∧ y = 0 := by
  obtain ⟨⟨⟨hE, hw⟩, hr⟩, hγ⟩ := hθ
  have hm : cobDir θ.1 Ξ + inDir θ.1 (fun ℓ => (X ℓ).1) = 0 := congrArg Prod.fst h
  -- behind a hidden state without a change of basis there is no layer symmetry
  have hX : ∀ ℓ, Ξ ℓ.castSucc = 0 → X ℓ = 0 := by
    intro ℓ h0
    refine Subtype.ext (hr ℓ 0 _ (X ℓ).2 fun a k => ?_).2
    have h1 : -(Ξ ℓ.castSucc * θ.1.read ℓ) + θ.1.read ℓ * (X ℓ).1.1 = 0 :=
      congrArg (fun z : Params A.frame dIn dOut => z.read ℓ) hm
    rw [h0, Matrix.zero_mul, neg_zero, zero_add] at h1
    rw [h1, Pi.zero_apply, zero_mul, Matrix.zero_apply]
  -- no change of basis at one hidden state after the other
  have key : ∀ ℓ : Fin (L + 1), Ξ ℓ = 0 := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      obtain ⟨B, hB⟩ : ∃ B : Matrix d dIn ℝ, B * θ.1.E = 1 :=
        Matrix.vecMul_surjective_iff_exists_left_inverse.1
          (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
      have h1 : θ.1.E * Ξ 0 + 0 = 0 := congrArg Params.E hm
      rw [add_zero] at h1
      rw [← Matrix.one_mul (Ξ 0), ← hB, Matrix.mul_assoc, h1, Matrix.mul_zero]
    | succ ℓ ih =>
      obtain ⟨B, hB⟩ : ∃ B : Matrix d (A.w ℓ) ℝ, B * θ.1.write ℓ = 1 :=
        Matrix.vecMul_surjective_iff_exists_left_inverse.1
          (Matrix.vecMul_surjective_iff_rank_eq_card.2 (hw ℓ))
      have h1 : θ.1.write ℓ * Ξ ℓ.succ + -((X ℓ).1.2 * θ.1.write ℓ) = 0 :=
        congrArg (fun z : Params A.frame dIn dOut => z.write ℓ) hm
      have h2 : ((X ℓ).1.2 : Matrix (A.w ℓ) (A.w ℓ) ℝ) = 0 := by rw [hX ℓ ih]; rfl
      rw [h2, Matrix.zero_mul, neg_zero, add_zero] at h1
      rw [← Matrix.one_mul (Ξ ℓ.succ), ← hB, Matrix.mul_assoc, h1, Matrix.mul_zero]
  refine ⟨funext key, funext fun ℓ => hX ℓ (key ℓ.castSucc), funext fun ℓ => Subtype.ext
    (funext fun x => ?_)⟩
  -- no gain is zero
  have h1 : (y ℓ : A.Γ ℓ → ℝ) x * θ.2 ℓ x = 0 := congrFun (congrFun (congrArg Prod.snd h) ℓ) x
  exact (mul_eq_zero.1 h1).resolve_right (hγ ℓ x)

omit [Fintype T] in
/-- Generic weights are good. -/
private theorem generically_plainGood (Y : GainSyms A)
    (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hw : ∀ ℓ, Fintype.card d ≤ Fintype.card (A.w ℓ))
    (hr : ∀ ℓ, ∃ W s₁ s₂, Rigid (d := d) (Y.alg ℓ) W s₁ s₂) :
    Generically fun θ : GainParams A dIn dOut => PlainGood Y θ := by
  refine ((Generically.and ?_ (Generically.all fun ℓ => ?_)).and (Generically.all fun ℓ => ?_)).and
    (Generically.all fun ℓ => Generically.all fun x => ?_)
  · exact comp_linear (generically_rank_cols hdIn)
      { toFun := fun θ : GainParams A dIn dOut => θ.1.E
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun E => ⟨(⟨E, 0, 0, 0⟩, 0), rfl⟩
  · exact comp_linear (generically_rank_cols (hw ℓ))
      { toFun := fun θ : GainParams A dIn dOut => θ.1.write ℓ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun W => ⟨(⟨0, 0, Pi.single (M := fun ℓ => Matrix (A.w ℓ) d ℝ) ℓ W, 0⟩, 0),
        Pi.single_eq_same (M := fun ℓ => Matrix (A.w ℓ) d ℝ) ℓ W⟩
  · exact comp_linear
      (generically_rigid₀ (Y.alg ℓ) (by obtain ⟨W, s₁, s₂, h⟩ := hr ℓ; exact ⟨W, h.rigid₀⟩))
      { toFun := fun θ : GainParams A dIn dOut => θ.1.read ℓ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun W => ⟨(⟨0, Pi.single (M := fun ℓ => Matrix d (A.r ℓ) ℝ) ℓ W, 0, 0⟩, 0),
        Pi.single_eq_same (M := fun ℓ => Matrix d (A.r ℓ) ℝ) ℓ W⟩
  · exact generically_ne_zero (contDiff_linear
      { toFun := fun θ : GainParams A dIn dOut => θ.2 ℓ x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }) (x₀ := (0, fun _ _ => 1)) one_ne_zero

/-! ### The folded weights -/

/-- The matrices and the modulations, as a linear map. -/
private def matricesLin :
    GainModParams A I G S dIn dOut →ₗ[ℝ] ModParams A.frame I G S dIn dOut where
  toFun := GainModParams.matrices
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The gains, as a linear map. -/
private def gainsLin : GainModParams A I G S dIn dOut →ₗ[ℝ] ∀ ℓ, A.Γ ℓ → ℝ where
  toFun p := p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype T] in
/-- The folded weights are a smooth function of the parameters. -/
private theorem contDiff_gainFold {n : WithTop ℕ∞} (c : Sharing L I G) (j : Fin S) :
    ContDiff ℝ n (gainFold (A := A) (dIn := dIn) (dOut := dOut) c j) := by
  have h0 : ContDiff ℝ n fun p : GainModParams A I G S dIn dOut => p.matrices :=
    contDiff_linear (matricesLin (A := A) (I := I) (G := G) (S := S) (dIn := dIn) (dOut := dOut))
  have h1 : ContDiff ℝ n fun p : GainModParams A I G S dIn dOut => foldAt c j p.matrices :=
    (contDiff_foldAt c j).comp h0
  have h2 : ContDiff ℝ n fun p : GainModParams A I G S dIn dOut => p.1.2 :=
    contDiff_linear (gainsLin (A := A) (I := I) (G := G) (S := S) (dIn := dIn) (dOut := dOut))
  exact h1.prodMk h2

omit [Fintype T] in
/-- **The derivative of the folded weights:** the gains stay as they are. -/
private theorem fderiv_gainFold (c : Sharing L I G) (j : Fin S)
    (p η : GainModParams A I G S dIn dOut) :
    fderiv ℝ (gainFold c j) p η = (foldDir c j p.matrices η.matrices, η.1.2) := by
  have h1 := (((contDiff_foldAt (A := A.frame) (dIn := dIn) (dOut := dOut) (n := 1) c
    j).differentiable one_ne_zero) p.matrices).hasFDerivAt.comp p
    (LinearMap.toContinuousLinearMap (matricesLin (A := A) (I := I) (G := G) (S := S)
      (dIn := dIn) (dOut := dOut))).hasFDerivAt
  have h2 : HasFDerivAt (gainFold (A := A) (dIn := dIn) (dOut := dOut) c j) _ p :=
    h1.prodMk (LinearMap.toContinuousLinearMap (gainsLin (A := A) (I := I) (G := G) (S := S)
      (dIn := dIn) (dOut := dOut))).hasFDerivAt
  rw [h2.fderiv]
  exact Prod.ext (fderiv_foldAt c j p.matrices η.matrices) rfl

omit [Fintype T] in
/-- The folded weights are a submersion where the modulation has no zero entry. -/
private theorem surjective_fderiv_gainFold (c : Sharing L I G) (j : Fin S)
    {p : GainModParams A I G S dIn dOut} (hp : (p.2 j).NeZero) :
    Function.Surjective (fderiv ℝ (gainFold c j) p) := by
  intro ξ
  obtain ⟨η, hη⟩ := foldDir_surjective (p := p.matrices) c j hp ξ.1
  exact ⟨((η.1, ξ.2), η.2), (fderiv_gainFold c j p _).trans (Prod.ext hη rfl)⟩

omit [Fintype T] [DecidableEq d] in
/-- The modulations without a zero entry at a timestep are an open set. -/
private theorem isOpen_neZero (j : Fin S) :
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

omit [Fintype T] [Fintype dIn] in
/-- **The number of rescalings and layer symmetries.** -/
private theorem finrank_range_gainSymLin {c : Sharing L I G} {Y : GainSyms A}
    {p : GainModParams A I G S dIn dOut} (hp : GainGood c Y p) (j₀ : Fin S) :
    Module.finrank ℝ (LinearMap.range (gainSymLin c Y p))
      = Fintype.card d * (Fintype.card I + Fintype.card G) + Y.count := by
  have h1 : Module.finrank ℝ (∀ ℓ, Y.alg ℓ) = ∑ ℓ, Module.finrank ℝ (Y.alg ℓ) :=
    Module.finrank_pi_fintype ℝ
  have h2 : Module.finrank ℝ (∀ ℓ, Y.scal ℓ) = ∑ ℓ, Module.finrank ℝ (Y.scal ℓ) :=
    Module.finrank_pi_fintype ℝ
  have h3 : Module.finrank ℝ (Modulation I G d × (∀ ℓ, Y.alg ℓ) × ∀ ℓ, Y.scal ℓ)
      = Module.finrank ℝ (Modulation I G d) + (Module.finrank ℝ (∀ ℓ, Y.alg ℓ)
        + Module.finrank ℝ (∀ ℓ, Y.scal ℓ)) :=
    Module.finrank_prod.trans (congrArg _ Module.finrank_prod)
  rw [LinearMap.finrank_range_of_inj (gainSymLin_injective hp j₀), h3, finrank_modulation, h1, h2,
    GainSyms.count, Finset.sum_add_distrib]

namespace GainRegular

variable {skips : Bool} (N : GainRegular A dIn dOut)

/-! #### The flat directions without conditioning -/

include N in
/-- The normalization is analytic. -/
private theorem analytic_χ : AnalyticOnNhd ℝ A.χ Set.univ := by
  rw [N.norm]
  exact analyticOnNhd_rmsNorm N.eps_pos

include N in
/-- The outputs of the network without conditioning are differentiable in the weights. -/
private theorem differentiable_eval_gains (M : Fin L → Matrix d d ℝ) (x : Matrix T dIn ℝ) :
    Differentiable ℝ fun θ : GainParams A dIn dOut => A.eval M θ x := fun θ =>
  (GainArch.analyticOnNhd_eval N.analytic N.analytic_χ M x θ trivial).differentiableAt

include N in
/-- **The changes of basis are flat:** at fixed gains the network is one without gains. -/
private theorem cobDir_mem_flatOn (θ : GainParams A dIn dOut) {Ξ : Fin (L + 1) → Matrix d d ℝ}
    (hΞ : Ξ ∈ bases d L skips) :
    ((cobDir θ.1 Ξ, 0) : GainParams A dIn dOut) ∈ flatOn (A.eval (stream L d skips)) θ := by
  refine mem_flatOn.2 fun x =>
    (fderiv_eval_matrices N.analytic N.analytic_χ _ θ _ x).trans ?_
  have hχ : (atGains A θ.2).χ = rmsNorm N.ε := N.norm
  have h : cobDir (toGains A θ.2 θ.1) Ξ
      ∈ flat (atGains A θ.2) (stream L d skips) (toGains A θ.2 θ.1) := by
    cases skips with
    | false =>
      obtain ⟨Z, rfl⟩ := hΞ
      exact cobDir_mem_flat_skipless_rmsNorm' _ N.ε hχ _ fun ℓ => (Z ℓ).2
    | true =>
      obtain ⟨Z, rfl⟩ := hΞ
      exact cobDir_const_mem_flat_residual_rmsNorm' _ N.ε hχ (Z : Matrix d d ℝ) Z.2
  rw [flat_eq_flatOn, mem_flatOn] at h
  exact h x

include N in
/-- **The layer symmetries are flat,** those of the matrices and those of the gains. -/
private theorem inDir_scal_mem_flatOn (M : Fin L → Matrix d d ℝ) (θ : GainParams A dIn dOut)
    (X : ∀ ℓ, N.syms.alg ℓ) (y : ∀ ℓ, N.syms.scal ℓ) :
    ((inDir θ.1 (fun ℓ => (X ℓ).1), fun ℓ => (y ℓ : A.Γ ℓ → ℝ) * θ.2 ℓ) : GainParams A dIn dOut)
      ∈ flatOn (A.eval M) θ := by
  have h := Submodule.add_mem _ (inDir_mem_flatOn N.analytic N.analytic_χ N.syms M θ X)
    (scal_mem_flatOn N.analytic N.analytic_χ N.syms M θ y)
  have h1 : ((inDir θ.1 (fun ℓ => (X ℓ).1), 0) : GainParams A dIn dOut)
      + ((0, fun ℓ => (y ℓ : A.Γ ℓ → ℝ) * θ.2 ℓ) : GainParams A dIn dOut)
      = (inDir θ.1 (fun ℓ => (X ℓ).1), fun ℓ => (y ℓ : A.Γ ℓ → ℝ) * θ.2 ℓ) :=
    Prod.ext (add_zero _) (zero_add _)
  rw [h1] at h
  exact h

include N in
/-- **The changes of basis and the layer symmetries** at good weights: a space of flat directions
with the dimension of their number. -/
private theorem exists_plainSpace (skips : Bool) {θ : GainParams A dIn dOut}
    (hθ : PlainGood N.syms θ) : ∃ W ≤ flatOn (A.eval (stream L d skips)) θ,
      Module.finrank ℝ W = basisDim L (Fintype.card d) skips + N.syms.count
        ∧ ∀ ξ ∈ W, ∃ Ξ ∈ bases d L skips, ∃ X y, ξ = plainDir N.syms θ Ξ X y := by
  -- the linear map from the changes of basis and the symmetries to the directions
  let Φ₁ : (bases d L skips × ∀ ℓ, N.syms.frame.alg ℓ) →ₗ[ℝ] Params A.frame dIn dOut :=
    ((cobLin θ.1).comp (bases d L skips).subtype).coprod (inLin θ.1 N.syms.frame)
  let Φ₂ : (∀ ℓ, N.syms.scal ℓ) →ₗ[ℝ] ∀ ℓ, A.Γ ℓ → ℝ :=
    { toFun := fun y ℓ => (y ℓ : A.Γ ℓ → ℝ) * θ.2 ℓ
      map_add' := fun _ _ => funext fun _ => add_mul _ _ _
      map_smul' := fun _ _ => funext fun _ => smul_mul_assoc _ _ _ }
  let Φ : ((bases d L skips × ∀ ℓ, N.syms.frame.alg ℓ) × ∀ ℓ, N.syms.scal ℓ)
      →ₗ[ℝ] GainParams A dIn dOut := Φ₁.prodMap Φ₂
  have hΦ : ∀ q, Φ q = plainDir N.syms θ q.1.1 q.1.2 q.2 := fun q =>
    Prod.ext (LinearMap.coprod_apply _ _ _) rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨h1, h2, h3⟩ := eq_zero_of_plainDir hθ ((hΦ q).symm.trans (LinearMap.mem_ker.1 hq))
    exact Prod.ext (Prod.ext (Subtype.ext h1) h2) h3
  refine ⟨LinearMap.range Φ, ?_, ?_, ?_⟩
  · -- its range is flat
    rintro _ ⟨q, rfl⟩
    have h := Submodule.add_mem _ (N.cobDir_mem_flatOn θ q.1.1.2)
      (N.inDir_scal_mem_flatOn (stream L d skips) θ q.1.2 q.2)
    have h1 : ((cobDir θ.1 (q.1.1 : Fin (L + 1) → Matrix d d ℝ), 0) : GainParams A dIn dOut)
        + (inDir θ.1 (fun ℓ => (q.1.2 ℓ).1), fun ℓ => (q.2 ℓ : A.Γ ℓ → ℝ) * θ.2 ℓ) = Φ q := by
      rw [hΦ]
      exact Prod.ext rfl (zero_add _)
    rw [h1] at h
    exact h
  · -- the dimensions
    have h2 : Module.finrank ℝ (∀ ℓ, N.syms.frame.alg ℓ)
        = ∑ ℓ, Module.finrank ℝ (N.syms.alg ℓ) := Module.finrank_pi_fintype ℝ
    have h3 : Module.finrank ℝ (∀ ℓ, N.syms.scal ℓ) = ∑ ℓ, Module.finrank ℝ (N.syms.scal ℓ) :=
      Module.finrank_pi_fintype ℝ
    have h4 : N.syms.count = ∑ ℓ, Module.finrank ℝ (N.syms.alg ℓ)
        + ∑ ℓ, Module.finrank ℝ (N.syms.scal ℓ) := Finset.sum_add_distrib
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_prod,
      finrank_bases, h2, h3]
    omega
  · rintro _ ⟨q, rfl⟩
    exact ⟨_, q.1.1.2, q.1.2, q.2, hΦ q⟩

include N in
/-- **There are no other flat directions** at good weights at which the functional dimension is that
of (F2). -/
private theorem exists_plainDir {θ : GainParams A dIn dOut} (hθ : PlainGood N.syms θ)
    (hdim : funDimOn (A.eval (stream L d skips)) θ
      + (basisDim L (Fintype.card d) skips + N.syms.count)
      = Module.finrank ℝ (GainParams A dIn dOut)) {ξ : GainParams A dIn dOut}
    (hξ : ξ ∈ flatOn (A.eval (stream L d skips)) θ) :
    ∃ Ξ ∈ bases d L skips, ∃ X y, ξ = plainDir N.syms θ Ξ X y := by
  obtain ⟨W, hW, hfin, h⟩ := N.exists_plainSpace skips hθ
  have h1 := funDimOn_add_finrank_flatOn (A.eval (stream L d skips)) θ
    fun x => N.differentiable_eval_gains _ x θ
  refine h ξ ?_
  rw [Submodule.eq_of_le_of_finrank_eq hW (by omega)]
  exact hξ

/-! #### The network at several timesteps -/

include N in
/-- The outputs of the network at `S` timesteps are differentiable in the parameters. -/
theorem differentiableAt_gainFam (M : Fin L → Matrix d d ℝ) (c : Sharing L I G)
    (p : GainModParams A I G S dIn dOut) (z : Fin S × Matrix T dIn ℝ) :
    DifferentiableAt ℝ (fun q => gainFam A M c q z) p := by
  have h : (fun q : GainModParams A I G S dIn dOut => gainFam A M c q z)
      = (fun θ : GainParams A dIn dOut => A.eval M θ z.2) ∘ gainFold c z.1 :=
    funext fun q => gainFam_eq A M c q z
  rw [h]
  exact (N.differentiable_eval_gains M z.2 _).comp p
    (((contDiff_gainFold (n := 1) c z.1).differentiable one_ne_zero) p)

include N in
/-- **Flat at `S` timesteps means flat at every timestep.** The direction of the gains is the same
at all of them. -/
private theorem mem_flatOn_gainFam {M : Fin L → Matrix d d ℝ} (c : Sharing L I G)
    {p η : GainModParams A I G S dIn dOut} : η ∈ flatOn (gainFam A M c) p ↔ ∀ j,
      ((foldDir c j p.matrices η.matrices, η.1.2) : GainParams A dIn dOut)
        ∈ flatOn (A.eval M) (gainFold c j p) := by
  have key : ∀ (j : Fin S) (x : Matrix T dIn ℝ), fderiv ℝ (fun q => gainFam A M c q (j, x)) p η
      = fderiv ℝ (fun θ : GainParams A dIn dOut => A.eval M θ x) (gainFold c j p)
        (foldDir c j p.matrices η.matrices, η.1.2) := by
    intro j x
    have h : (fun q : GainModParams A I G S dIn dOut => gainFam A M c q (j, x))
        = (fun θ : GainParams A dIn dOut => A.eval M θ x) ∘ gainFold c j :=
      funext fun q => gainFam_eq A M c q (j, x)
    rw [h, fderiv_comp p (N.differentiable_eval_gains M x _)
      (((contDiff_gainFold (n := 1) c j).differentiable one_ne_zero) p),
      ContinuousLinearMap.comp_apply, fderiv_gainFold]
  rw [mem_flatOn]
  exact ⟨fun h j => mem_flatOn.2 fun x => (key j x).symm.trans (h (j, x)),
    fun h z => (key z.1 z.2).trans (mem_flatOn.1 (h z.1) z.2)⟩

/-- **Rescalings and layer symmetries are flat,** at all parameters. -/
theorem gainSymLin_mem_flatOn (M : Fin L → Matrix d d ℝ) (c : Sharing L I G)
    (p : GainModParams A I G S dIn dOut)
    (q : Modulation I G d × (∀ ℓ, N.syms.alg ℓ) × ∀ ℓ, N.syms.scal ℓ) :
    gainSymLin c N.syms p q ∈ flatOn (gainFam A M c) p := by
  refine (N.mem_flatOn_gainFam c).2 fun j => ?_
  have h := N.inDir_scal_mem_flatOn M (gainFold c j p) q.2.1 q.2.2
  have h1 : foldDir c j p.matrices (gainSymLin c N.syms p q).matrices
      = inDir (foldAt c j p.matrices) fun ℓ => (q.2.1 ℓ).1 :=
    foldDir_symDir c N.syms.frame p.matrices q.1 q.2.1 j
  rw [h1]
  exact h

/-- The generic conditions hold at almost all parameters. -/
private theorem ae_gainGood (c : Sharing L I G)
    (μ : Measure (GainModParams A I G S dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, GainGood c N.syms p := by
  have h1 : Generically fun p : GainModParams A I G S dIn dOut =>
      GoodAt c N.syms.frame p.matrices :=
    comp_linear (generically_goodAt c N.syms.frame N.le_dIn N.le_dOut N.le_width N.rigid)
      matricesLin fun q => ⟨((q.1, 0), q.2), rfl⟩
  have h2 : Generically fun p : GainModParams A I G S dIn dOut => ∀ ℓ x, p.1.2 ℓ x ≠ 0 :=
    Generically.all fun ℓ => Generically.all fun x => generically_ne_zero (contDiff_linear
      { toFun := fun p : GainModParams A I G S dIn dOut => p.1.2 ℓ x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }) (x₀ := ((0, fun _ _ => 1), 0)) one_ne_zero
  exact (h1.and h2).ae μ

omit [Fintype I] [Fintype G] in
/-- **The step that excludes the changes of basis:** at two or more timesteps equations (8) to (11)
leave none. -/
private theorem bases_eq_zero {c : Sharing L I G} (hc : c.Enough skips) (hS : 2 ≤ S)
    {p η : ModParams A.frame I G S dIn dOut} (hp : GoodAt c N.syms.frame p)
    {Ξ : Fin S → Fin (L + 1) → Matrix d d ℝ} {X : Fin S → ∀ ℓ, N.syms.frame.alg ℓ}
    (hΞ : ∀ j, Ξ j ∈ bases d L skips) (h : ∀ j, foldDir c j p η
      = cobDir (foldAt c j p) (Ξ j) + inDir (foldAt c j p) fun ℓ => (X j ℓ).1) (ℓ : Fin (L + 1))
    (j : Fin S) : Ξ j ℓ = 0 := by
  have hj : ∀ j : Fin S, ∃ j', j ≠ j' := fun j => by
    have : Nontrivial (Fin S) := Fin.nontrivial_iff_two_le.2 hS
    obtain ⟨j', h⟩ := exists_ne j
    exact ⟨j', h.symm⟩
  cases skips with
  | false =>
    refine eq_zero_skipless hp h (fun j ℓ => ?_) hc.1 hc.2 hj ℓ j
    obtain ⟨Z, hZ⟩ := hΞ j
    rw [← hZ]
    exact (Z ℓ).2
  | true =>
    refine eq_zero_residual hp h (fun j ℓ => ?_) (fun j ℓ => ?_) hc hj ℓ j
    · obtain ⟨Z, hZ⟩ := hΞ j
      rw [← hZ]
      exact Z.2
    · obtain ⟨Z, hZ⟩ := hΞ j
      rw [← hZ]
      rfl

/-- **The upper bound without conditioning:** the changes of basis and the layer symmetries are flat
and, at almost all weights, independent. -/
theorem ae_funDimOn_le (skips : Bool) (ν : Measure (GainParams A dIn dOut)) [ν.IsAddHaarMeasure] :
    ∀ᵐ θ ∂ν, funDimOn (A.eval (stream L d skips)) θ
        + (basisDim L (Fintype.card d) skips + N.syms.count)
      ≤ Module.finrank ℝ (GainParams A dIn dOut) := by
  filter_upwards [(generically_plainGood N.syms N.le_dIn N.le_width N.rigid).ae ν] with θ hθ
  have h1 := funDimOn_add_finrank_flatOn (A.eval (stream L d skips)) θ
    fun x => N.differentiable_eval_gains _ x θ
  obtain ⟨W, hW, hfin, -⟩ := N.exists_plainSpace skips hθ
  have h2 := Submodule.finrank_mono hW
  omega

end GainRegular

namespace GainAdmissible

variable {skips : Bool} (N : GainAdmissible A dIn dOut skips)

/-- **"By (F2) the flat directions of (1) at generic weights are those of the changes of basis and
of the layer symmetries."** -/
theorem ae_exists_plainDir (ν : Measure (GainParams A dIn dOut)) [ν.IsAddHaarMeasure] :
    ∀ᵐ θ ∂ν, ∀ ξ ∈ flatOn (A.eval (stream L d skips)) θ, ∃ Ξ ∈ bases d L skips, ∃ X y,
      ξ = plainDir N.syms θ Ξ X y := by
  filter_upwards [N.plain ν, (generically_plainGood N.syms N.le_dIn N.le_width N.rigid).ae ν]
    with θ h1 h2 ξ hξ
  exact N.exists_plainDir h2 h1 hξ

/-- **"The weights at every `t_j` are generic for (1)":** at almost all parameters the flat
directions of the network without conditioning at the folded weights of every timestep are those of
the changes of basis and of the layer symmetries. -/
private theorem ae_plainDir (c : Sharing L I G)
    (μ : Measure (GainModParams A I G S dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ j, (p.2 j).NeZero →
      ∀ ξ ∈ flatOn (A.eval (stream L d skips)) (gainFold c j p), ∃ Ξ ∈ bases d L skips, ∃ X y,
        ξ = plainDir N.syms (gainFold c j p) Ξ X y :=
  ae_all_iff.2 fun j => ae_of_submersion Measure.addHaar μ (isOpen_neZero j)
    (contDiff_gainFold (n := 1) c j).contDiffOn
    (fun _ hp => surjective_fderiv_gainFold c j hp) (N.ae_exists_plainDir Measure.addHaar)

/-- **At two or more timesteps, with and without skips,** the flat directions at almost all
parameters are the rescalings and the layer symmetries. -/
theorem ae_flatOn (c : Sharing L I G) (hc : c.Enough skips) (hS : 2 ≤ S)
    (μ : Measure (GainModParams A I G S dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, GainGood c N.syms p ∧ flatOn (gainFam A (stream L d skips) c) p
      = LinearMap.range (gainSymLin c N.syms p) := by
  filter_upwards [N.ae_gainGood c μ, N.ae_plainDir c μ] with p hp hplain
  refine ⟨hp, le_antisymm (fun η hη => ?_) ?_⟩
  · -- at every timestep the direction of the folded weights is one of a change of basis and of
    -- layer symmetries
    have h1 := (N.mem_flatOn_gainFam c).1 hη
    choose Ξ hΞ X y hX using fun j => hplain j (hp.1.ne_zero j) _ (h1 j)
    -- the matrices: there is no change of basis
    have h2 : ∀ j, foldDir c j p.matrices η.matrices = cobDir (foldAt c j p.matrices) (Ξ j)
        + inDir (foldAt c j p.matrices) fun ℓ => (X j ℓ).1 := fun j => congrArg Prod.fst (hX j)
    let j₀ : Fin S := ⟨0, by omega⟩
    obtain ⟨l, X', h3⟩ := exists_symDir_of_zero (Y := N.syms.frame) hp.1 h2
      (N.bases_eq_zero hc hS hp.1 hΞ h2) j₀
    -- the gains: the scaling at the first timestep
    have h4 : η.1.2 = fun ℓ => (y j₀ ℓ : A.Γ ℓ → ℝ) * p.1.2 ℓ := congrArg Prod.snd (hX j₀)
    refine ⟨(l, X', y j₀), Prod.ext (Prod.ext ?_ h4.symm) ?_⟩
    · exact (congrArg (fun z : ModParams A.frame I G S dIn dOut => z.1) h3).symm
    · exact (congrArg (fun z : ModParams A.frame I G S dIn dOut => z.2) h3).symm
  · rintro _ ⟨q, rfl⟩
    exact N.gainSymLin_mem_flatOn _ c p q

/-- **Theorem 2 at two or more timesteps:** `Params - K - layer symmetries`, with and without skips.
-/
theorem ae_funDimOn (c : Sharing L I G) (hc : c.Enough skips) (hS : 2 ≤ S)
    (μ : Measure (GainModParams A I G S dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (gainFam A (stream L d skips) c) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + N.syms.count)
      = Module.finrank ℝ (GainModParams A I G S dIn dOut) := by
  filter_upwards [N.ae_flatOn c hc hS μ] with p hp
  have h1 := funDimOn_add_finrank_flatOn (gainFam A (stream L d skips) c) p
    fun z => N.differentiableAt_gainFam _ c p z
  rw [hp.2, finrank_range_gainSymLin hp.1 ⟨0, by omega⟩] at h1
  exact h1

/-- **Theorem 2 at one timestep:** `d (d - 1)/2` further parameters are redundant with skips, and
`(L + 1) d (d - 1)/2` without. Any sharing of the scales and gates is allowed. -/
theorem ae_funDimOn_one (c : Sharing L I G)
    (μ : Measure (GainModParams A I G 1 dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (gainFam A (stream L d skips) c) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G)
          + (basisDim L (Fintype.card d) skips + N.syms.count))
      = Module.finrank ℝ (GainModParams A I G 1 dIn dOut) := by
  -- the functional dimension at `p` is that of the network without conditioning at the folded
  -- weights
  have key : ∀ p : GainModParams A I G 1 dIn dOut, (p.2 0).NeZero →
      funDimOn (gainFam A (stream L d skips) c) p
        = funDimOn (A.eval (stream L d skips)) (gainFold c 0 p) := by
    intro p hp
    have h1 := funDimOn_comp (A.eval (stream L d skips)) (M := gainFold c 0) (q := p)
      (fun x => N.differentiable_eval_gains _ x _)
      (((contDiff_gainFold (n := 1) c 0).differentiable one_ne_zero) p)
      (surjective_fderiv_gainFold c 0 hp)
    rw [← h1]
    -- an input is a matrix, since there is one timestep
    unfold funDimOn
    refine congrArg sSup (Set.ext fun r => ⟨?_, ?_⟩)
    · rintro ⟨n, x, rfl⟩
      refine ⟨n, fun i => (x i).2, ?_⟩
      have h2 : (fun q : GainModParams A I G 1 dIn dOut => fun i : Fin n =>
          gainFam A (stream L d skips) c q (x i))
          = fun q => fun i : Fin n => A.eval (stream L d skips) (gainFold c 0 q) (x i).2 := by
        funext q i
        rw [gainFam_eq, Subsingleton.elim (x i).1 0]
      rw [h2]
    · rintro ⟨n, x, rfl⟩
      refine ⟨n, fun i => (0, x i), ?_⟩
      have h2 : (fun q : GainModParams A I G 1 dIn dOut => fun i : Fin n =>
          gainFam A (stream L d skips) c q (0, x i))
          = fun q => fun i : Fin n => A.eval (stream L d skips) (gainFold c 0 q) (x i) := by
        funext q i
        rw [gainFam_eq]
      rw [h2]
  -- almost all folded weights are generic
  have h1 := ae_of_submersion Measure.addHaar μ (isOpen_neZero 0)
    (contDiff_gainFold (A := A) (dIn := dIn) (dOut := dOut) (n := 1) c 0).contDiffOn
    (fun p hp => surjective_fderiv_gainFold c 0 hp) (N.plain Measure.addHaar)
  filter_upwards [h1, N.ae_gainGood c μ] with p hp hgood
  have hne := hgood.1.ne_zero 0
  have h3 := hp hne
  -- the number of parameters
  have h4 : Module.finrank ℝ (GainModParams A I G 1 dIn dOut)
      = Module.finrank ℝ (GainParams A dIn dOut)
        + Module.finrank ℝ (Fin 1 → Modulation I G d) := Module.finrank_prod
  have h5 : Module.finrank ℝ (Fin 1 → Modulation I G d)
      = Fintype.card d * (Fintype.card I + Fintype.card G) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
      finrank_modulation]
  rw [key p hne, h4, h5]
  omega

end GainAdmissible

end Diffusion
