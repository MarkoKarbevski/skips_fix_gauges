import LinearHybrid.General.Chained
import LinearHybrid.General.GenericKernel

/-!
# Networks without skips

Paper, Section 2: "A *skipless* network has `h_ℓ = 𝓛_ℓ(χ(h_{ℓ-1}))`", with `h_0 = x E` and
`y = χ(h_L) D` as in equation (1).

* `skiplessHidden`, `skiplessEval`, `skiplessFam`: these networks, in the same form as the residual
  networks of `HyperLatent`, with the same parameters.
* `analyticOnNhd_skiplessFam`: they are analytic in their parameters.
* `ae_funDimOf_skiplessFam_of_chained`: **Theorem 4 for abstract layers:** if every layer has at
  least `sym ℓ` symmetries (`LayerSpec.HasSymmetries`) and is `Chained` up to `sym ℓ` symmetries,
  then at almost all weights the functional dimension is `Params - (L + 1) dim 𝔤 - ∑ sym ℓ`.
-/

namespace LinearHybrid

open Matrix MeasureTheory HyperLatent
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {L : ℕ}

/-- **The hidden states of a network without skips:** `h_ℓ = 𝓛_ℓ(χ(h_{ℓ-1}))`. -/
def skiplessHidden (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ) (u : Matrix T d ℝ) :
    Fin (L + 1) → Matrix T d ℝ :=
  Fin.induction u fun ℓ h => Lyr ℓ (χ ℓ.castSucc h)

/-- **The function of a network without skips:** `y = χ(h_L) D`, with `h_0 = x E`. -/
def skiplessEval (Lyr : Fin L → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ) (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ)
    (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  χ (Fin.last L) (skiplessHidden Lyr χ (x * E) (Fin.last L)) * D

/-- **The network without skips** as a family of functions of its parameters. -/
noncomputable def skiplessFam (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L)
    (θ : NetParams d dIn dOut (LayerWts κ)) (x : Matrix T dIn ℝ) : Matrix T dOut ℝ :=
  skiplessEval (lyr κ θ.2.1) χ.map θ.1 θ.2.2 x

/-! ### Helpers: the part of the network after the first hidden state -/

/-- The hidden states are analytic in a parameter `p`, if the weights and the input are. -/
private theorem analyticOnNhd_skiplessHidden {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : Fin (L + 1) → Normalization} (hχ : ∀ ℓ, (χ ℓ).Pos) {w : P → LayerWts κ}
    (hw : ∀ ℓ, AnalyticOnNhd ℝ (fun p => w p ℓ) Set.univ) {u : P → Matrix T d ℝ}
    (hu : AnalyticOnNhd ℝ u Set.univ) (ℓ : Fin (L + 1)) :
    AnalyticOnNhd ℝ
      (fun p => skiplessHidden (lyr κ (w p)) (fun ℓ => (χ ℓ).map) (u p) ℓ) Set.univ := by
  induction ℓ using Fin.induction with
  | zero => exact hu
  | succ ℓ ih =>
    have hin := (Normalization.analyticOnNhd_map (hχ ℓ.castSucc)).comp ih (Set.mapsTo_univ _ _)
    have hc := (hκ ℓ).comp ((hw ℓ).prod hin) (Set.mapsTo_univ _ _)
    exact hc

/-- The output of the network as a function of the first hidden state `h`, with the weights of the
layers and the readout as parameters. -/
private noncomputable def tailEval (κ : Fin L → LayerSpec T d) (χ : Fin (L + 1) → Normalization)
    (p : LayerWts κ × Matrix d dOut ℝ) (h : Matrix T d ℝ) : Matrix T dOut ℝ :=
  (χ (Fin.last L)).map (skiplessHidden (lyr κ p.1) (fun ℓ => (χ ℓ).map) h (Fin.last L)) * p.2

/-- The output is analytic in the weights and the first hidden state together. -/
private theorem analyticOnNhd_tailEval {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : Fin (L + 1) → Normalization} (hχ : ∀ ℓ, (χ ℓ).Pos) :
    AnalyticOnNhd ℝ (fun z : (LayerWts κ × Matrix d dOut ℝ) × Matrix T d ℝ =>
      tailEval κ χ z.1 z.2) Set.univ := by
  have hw : ∀ ℓ, AnalyticOnNhd ℝ
      (fun z : (LayerWts κ × Matrix d dOut ℝ) × Matrix T d ℝ => z.1.1 ℓ) Set.univ := fun ℓ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (κ ℓ).Wt) ℓ).analyticOnNhd _).comp
      (analyticOnNhd_fst.comp analyticOnNhd_fst (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)
  exact Skips.analyticOnNhd_matrix_mul ((Normalization.analyticOnNhd_map (hχ (Fin.last L))).comp
    (analyticOnNhd_skiplessHidden hκ hχ hw analyticOnNhd_snd (Fin.last L)) (Set.mapsTo_univ _ _))
    (analyticOnNhd_snd.comp analyticOnNhd_fst (Set.mapsTo_univ _ _))

/-- The network without skips is analytic in its parameters, for every input. -/
theorem analyticOnNhd_skiplessFam {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (x : Matrix T dIn ℝ) :
    AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (LayerWts κ) => skiplessFam κ χ θ x)
      Set.univ := by
  -- the network is `tailEval` at the first hidden state `x E`
  have h : AnalyticOnNhd ℝ (fun θ : NetParams d dIn dOut (LayerWts κ) =>
      (((θ.2.1, θ.2.2), x * θ.1) : (LayerWts κ × Matrix d dOut ℝ) × Matrix T d ℝ)) Set.univ :=
    (analyticOnNhd_netMid.prod analyticOnNhd_netD).prod
      (Skips.analyticOnNhd_matrix_mul analyticOnNhd_const analyticOnNhd_netE)
  have h1 := (analyticOnNhd_tailEval (dOut := dOut) hκ (χ := χ.get) hχ).comp h
    (Set.mapsTo_univ _ _)
  exact h1

/-- The chain rule for a map of two arguments along a curve: the sum of the two partial
derivatives. -/
private theorem hasDerivAt_comp_prod_skl {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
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
private theorem hasDerivAt_line_skl {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (p v : P) : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  rw [one_smul] at h
  exact h

/-- The derivative of a differentiable map along the line through `p` along `v`. -/
private theorem hasDerivAt_comp_line_skl {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {F : P → Q} {p : P} (hF : DifferentiableAt ℝ F p)
    (v : P) : HasDerivAt (fun s : ℝ => F (p + s • v)) (fderiv ℝ F p v) 0 :=
  hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line_skl p v)
    (by rw [zero_smul, add_zero])

/-- The product rule for matrices along a curve. -/
private theorem hasDerivAt_matrix_mul_skl {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : ℝ → Matrix m n ℝ} {g : ℝ → Matrix n p ℝ} {f' : Matrix m n ℝ} {g' : Matrix n p ℝ} {r : ℝ}
    (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r) :
    HasDerivAt (fun s => f s * g s) (f' * g r + f r * g') r := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hf i) k).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hg k) j)

/-- The derivative of an analytic map along a fixed vector is analytic. -/
private theorem analyticOnNhd_fderiv_apply_skl {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : E → F}
    (hf : AnalyticOnNhd ℝ f Set.univ) (p : E) :
    AnalyticOnNhd ℝ (fun u => fderiv ℝ f u p) Set.univ := fun u _ =>
  ((ContinuousLinearMap.apply ℝ F p).analyticAt _).comp_of_eq (hf.fderiv u (Set.mem_univ u)) rfl

omit [Fintype T] in
/-- A matrix that every matrix with rows in `T` multiplies to zero is zero. -/
private theorem eq_zero_of_forall_mul_eq_zero_skl [Nonempty T] {m n : Type*} [Fintype m]
    {M : Matrix m n ℝ} (h : ∀ w : Matrix T m ℝ, w * M = 0) : M = 0 := by
  classical
  obtain ⟨t₀⟩ := ‹Nonempty T›
  refine Matrix.ext_of_single_vecMul fun i => ?_
  rw [Matrix.vecMul_zero]
  exact congrFun (h (Matrix.of fun _ => Pi.single i 1)) t₀

/-- **The part of the network after the first hidden state,** with the weights of the layers and the
readout as its weights. -/
private noncomputable def tailRest (κ : Fin L → LayerSpec T d) (χ : Fin (L + 1) → Normalization)
    (p : LayerWts κ × Matrix d dOut ℝ) : Rest T d where
  Y := Matrix T dOut ℝ
  U := LayerWts κ × Matrix d dOut ℝ
  B := tailEval κ χ p
  R h := (fderiv ℝ (fun p' => tailEval κ χ p' h) p).toLinearMap

/-- The derivative of an analytic map of two arguments in the first one, along a fixed direction, is
analytic in the second one. -/
private theorem analyticOnNhd_fderiv_left {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [CompleteSpace C] {F : A × B → C} (hF : AnalyticOnNhd ℝ F Set.univ) (a u : A) :
    AnalyticOnNhd ℝ (fun b => fderiv ℝ (fun a' => F (a', b)) a u) Set.univ := by
  -- it is the derivative in both arguments, along `(u, 0)`
  have h1 : ∀ b, fderiv ℝ (fun a' => F (a', b)) a u = fderiv ℝ F (a, b) (u, 0) := by
    intro b
    have h2 : HasFDerivAt (fun a' => F (a', b))
        ((fderiv ℝ F (a, b)).comp (ContinuousLinearMap.inl ℝ A B)) a :=
      HasFDerivAt.comp (g := F) a (hF (a, b) (Set.mem_univ _)).differentiableAt.hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) a b)
    rw [h2.fderiv]
    rfl
  simp only [h1]
  exact (analyticOnNhd_fderiv_apply_skl hF (u, 0)).comp
    (analyticOnNhd_const.prod analyticOnNhd_id) (Set.mapsTo_univ _ _)

/-- The part of the network after the first hidden state is analytic. -/
private theorem analytic_tailRest {κ : Fin L → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : Fin (L + 1) → Normalization} (hχ : ∀ ℓ, (χ ℓ).Pos) (p : LayerWts κ × Matrix d dOut ℝ) :
    (tailRest κ χ p).Analytic := by
  have hF := analyticOnNhd_tailEval (dOut := dOut) hκ hχ
  have hp : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => (p, h)) Set.univ :=
    analyticOnNhd_const.prod analyticOnNhd_id
  have h1 : AnalyticOnNhd ℝ (fun h => tailEval κ χ p h) Set.univ := by
    have h := hF.comp hp (Set.mapsTo_univ _ _)
    exact h
  have h2 : ∀ u : LayerWts κ × Matrix d dOut ℝ,
      AnalyticOnNhd ℝ (fun h => fderiv ℝ (fun p' => tailEval κ χ p' h) p u) Set.univ :=
    fun u => analyticOnNhd_fderiv_left hF p u
  exact ⟨h1, h2⟩

omit [Fintype T] [Fintype d] in
/-- With `L + 1` layers, the hidden states after the first layer are those of the network without
the first layer, started at the output of the first layer. -/
private theorem skiplessHidden_succ_skl (Lyr : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ)
    (χ : Fin (L + 1 + 1) → Matrix T d ℝ → Matrix T d ℝ) (u : Matrix T d ℝ) (k : Fin (L + 1)) :
    skiplessHidden Lyr χ u k.succ
      = skiplessHidden (fun ℓ => Lyr ℓ.succ) (fun ℓ => χ ℓ.succ) (Lyr 0 (χ 0 u)) k := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k ih => exact congrArg (fun h => Lyr k.succ (χ k.castSucc.succ h)) ih

omit [Fintype T] [Fintype dOut] in
/-- The output with `L + 1` layers is that of the network without the first layer, at the output of
the first layer. -/
private theorem tailEval_succ (κ : Fin (L + 1) → LayerSpec T d)
    (χ : Fin (L + 1 + 1) → Normalization) (p : LayerWts κ × Matrix d dOut ℝ) (h : Matrix T d ℝ) :
    tailEval κ χ p h = tailEval (fun ℓ => κ ℓ.succ) (fun ℓ => χ ℓ.succ)
      (fun ℓ => p.1 ℓ.succ, p.2) ((κ 0).out (p.1 0) ((χ 0).map h)) :=
  congrArg (fun h => (χ (Fin.last (L + 1))).map h * p.2)
    (skiplessHidden_succ_skl (lyr κ p.1) (fun ℓ => (χ ℓ).map) h (Fin.last L))

/-- The motion of the output with `L + 1` layers: that of the first layer, passed on by the other
layers, and that of the other layers. -/
private theorem tailRest_succ_R {κ : Fin (L + 1) → LayerSpec T d}
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : Fin (L + 1 + 1) → Normalization} (hχ : ∀ ℓ, (χ ℓ).Pos)
    (p η : LayerWts κ × Matrix d dOut ℝ) (h : Matrix T d ℝ) :
    fderiv ℝ (fun p' => tailEval κ χ p' h) p η
      = fderiv ℝ (tailEval (fun ℓ => κ ℓ.succ) (fun ℓ => χ ℓ.succ) (fun ℓ => p.1 ℓ.succ, p.2))
          ((κ 0).out (p.1 0) ((χ 0).map h)) (motion (κ 0) (χ 0) (p.1 0) h (η.1 0))
        + fderiv ℝ (fun p' => tailEval (fun ℓ => κ ℓ.succ) (fun ℓ => χ ℓ.succ) p'
            ((κ 0).out (p.1 0) ((χ 0).map h))) (fun ℓ => p.1 ℓ.succ, p.2)
              (fun ℓ => η.1 ℓ.succ, η.2) := by
  -- the output of the network along the line through `p` along `η`
  have h1 : HasDerivAt (fun s : ℝ => tailEval κ χ (p + s • η) h) _ 0 :=
    hasDerivAt_comp_line_skl (F := fun p' => tailEval κ χ p' h)
      (((analyticOnNhd_tailEval hκ hχ) (p, h) (Set.mem_univ _)).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl).differentiableAt η
  -- the same with the first layer apart
  let p₁ : LayerWts (fun ℓ : Fin L => κ ℓ.succ) × Matrix d dOut ℝ := (fun ℓ => p.1 ℓ.succ, p.2)
  let η₁ : LayerWts (fun ℓ : Fin L => κ ℓ.succ) × Matrix d dOut ℝ := (fun ℓ => η.1 ℓ.succ, η.2)
  have ha : HasDerivAt (fun s : ℝ => p₁ + s • η₁) η₁ 0 := hasDerivAt_line_skl p₁ η₁
  have hb : HasDerivAt (fun s : ℝ => (κ 0).out (p.1 0 + s • η.1 0) ((χ 0).map h))
      (motion (κ 0) (χ 0) (p.1 0) h (η.1 0)) 0 :=
    hasDerivAt_comp_line_skl (F := fun q => (κ 0).out q ((χ 0).map h))
      (((hκ 0) (p.1 0, (χ 0).map h) (Set.mem_univ _)).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl).differentiableAt (η.1 0)
  have h2 := hasDerivAt_comp_prod_skl
    (F := fun z : (LayerWts (fun ℓ : Fin L => κ ℓ.succ) × Matrix d dOut ℝ) × Matrix T d ℝ =>
      tailEval (fun ℓ => κ ℓ.succ) (fun ℓ => χ ℓ.succ) z.1 z.2)
    ((analyticOnNhd_tailEval (fun ℓ => hκ ℓ.succ) (fun ℓ => hχ ℓ.succ)) _
      (Set.mem_univ _)).differentiableAt ha hb
  simp only [zero_smul, add_zero] at h2
  have h3 := h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
    tailEval_succ κ χ (p + s • η) h))
  exact h3.trans (add_comm _ _)

/-! ### Helpers: the flat directions at some weights -/

omit [Fintype T] in
/-- An injective linear map of the later weights that carries the pairs of equation (13) to such
pairs gives a bound for the dimension. -/
private theorem finrank_pairs_le {r r' : Rest T d} (g : r.U →ₗ[ℝ] r'.U) (hg : Function.Injective g)
    (h : ∀ x ∈ r.pairs, (x.1, g x.2) ∈ r'.pairs) :
    Module.finrank ℝ r.pairs ≤ Module.finrank ℝ r'.pairs := by
  let l : r.pairs →ₗ[ℝ] r'.pairs :=
    LinearMap.restrict ((LinearMap.id : Matrix d d ℝ →ₗ[ℝ] Matrix d d ℝ).prodMap g) h
  refine LinearMap.finrank_le_finrank_of_injective (f := l) fun x y hxy => ?_
  have h1 : (x : Matrix d d ℝ × r.U).1 = (y : Matrix d d ℝ × r.U).1 := congrArg (fun z => z.1.1) hxy
  have h2 : g (x : Matrix d d ℝ × r.U).2 = g (y : Matrix d d ℝ × r.U).2 :=
    congrArg (fun z => z.1.2) hxy
  exact Subtype.ext (Prod.ext h1 (hg h2))

/-- **The start of the induction, no layers:** if the readout has rank `d`, the derivative of
`h ↦ χ(h) D` is injective, and the space of equation (13) has at most the dimension of `𝔤`. -/
private theorem tailRest_zero [Nonempty T] (κ : Fin 0 → LayerSpec T d)
    (χ : Fin (0 + 1) → Normalization) (hχ : ∀ ℓ, (χ ℓ).Pos) {D : Matrix d dOut ℝ}
    (hD : D.rank = Fintype.card d) (w : LayerWts κ) :
    (tailRest κ χ (w, D)).Regular ∧ Module.finrank ℝ (tailRest κ χ (w, D)).pairs
      ≤ (χ 0).dim (Fintype.card d) := by
  classical
  have hχa : AnalyticOnNhd ℝ ((χ 0).map : Matrix T d ℝ → Matrix T d ℝ) Set.univ :=
    Normalization.analyticOnNhd_map (hχ 0)
  obtain ⟨Dp, hDp⟩ : ∃ Dp : Matrix dOut d ℝ, D * Dp = 1 :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.1
      (Matrix.mulVec_surjective_iff_rank_eq_card.2 hD)
  -- the derivative of the output in the hidden state
  have hB : ∀ h k : Matrix T d ℝ, fderiv ℝ (tailEval κ χ (w, D)) h k
      = fderiv ℝ ((χ 0).map : Matrix T d ℝ → Matrix T d ℝ) h k * D := by
    intro h k
    have h1 : HasDerivAt (fun s : ℝ => tailEval κ χ (w, D) (h + s • k)) _ 0 :=
      hasDerivAt_comp_line_skl (F := tailEval κ χ (w, D))
        (((analyticOnNhd_tailEval (fun ℓ => ℓ.elim0) hχ) ((w, D), h) (Set.mem_univ _)).comp_of_eq
          (analyticAt_const.prod analyticAt_id) rfl).differentiableAt k
    have h2 := hasDerivAt_matrix_mul_skl (hasDerivAt_comp_line_skl
      (hχa h (Set.mem_univ _)).differentiableAt k) (hasDerivAt_const (0 : ℝ) D)
    rw [Matrix.mul_zero, add_zero] at h2
    exact h1.unique h2
  -- the motion along a direction of the readout
  have hR : ∀ (h : Matrix T d ℝ) (η : LayerWts κ × Matrix d dOut ℝ),
      fderiv ℝ (fun p => tailEval κ χ p h) (w, D) η = (χ 0).map h * η.2 := by
    intro h η
    have h1 : HasDerivAt (fun s : ℝ => tailEval κ χ ((w, D) + s • η) h) _ 0 :=
      hasDerivAt_comp_line_skl (F := fun p => tailEval κ χ p h)
        (((analyticOnNhd_tailEval (fun ℓ => ℓ.elim0) hχ) ((w, D), h) (Set.mem_univ _)).comp_of_eq
          (analyticAt_id.prod analyticAt_const) rfl).differentiableAt η
    have h2 := (hasDerivAt_matrix_mul_skl (hasDerivAt_const (0 : ℝ) ((χ 0).map h))
      (hasDerivAt_line_skl D η.2)).congr_deriv (g' := (χ 0).map h * η.2) (by
        rw [Matrix.zero_mul]
        exact zero_add _)
    exact h1.unique h2
  refine ⟨⟨0, ?_⟩, ?_⟩
  · -- `Dχ(0)` is injective, and `D` has a right inverse
    have hinj : Function.Injective
        (fderiv ℝ ((χ 0).map : Matrix T d ℝ → Matrix T d ℝ) 0) := by
      cases hc : χ 0 with
      | none =>
        have e : fderiv ℝ (fun h : Matrix T d ℝ => h) 0 = ContinuousLinearMap.id ℝ _ :=
          fderiv_fun_id
        intro k k' hk
        exact ((DFunLike.congr_fun e k).symm.trans hk).trans (DFunLike.congr_fun e k')
      | rms ε => exact Skips.injective_fderiv_rmsNorm (by have := hχ 0; rwa [hc] at this) 0
    intro k k' hk
    have h1 : fderiv ℝ (tailEval κ χ (w, D)) 0 k = fderiv ℝ (tailEval κ χ (w, D)) 0 k' := hk
    rw [hB, hB] at h1
    refine hinj ?_
    have h2 := congrArg (· * Dp) h1
    simpa only [Matrix.mul_assoc, hDp, Matrix.mul_one] using h2
  · -- Lemma 7 of the library, with `E = 1` and no layers
    let Ψ : Matrix T d ℝ → LayerWts κ →ₗ[ℝ] Matrix T d ℝ := fun _ => 0
    have h1 := finrank_ends_le (hχ 0) (E := (1 : Matrix d d ℝ)) (D := D) Matrix.rank_one hD
      one_pos Ψ (fun _ _ => ⟨0, fun _ => norm_zero.le⟩) (tailRest κ χ (w, D)).pairs
      (fun η hη x => ?_)
    · refine h1.trans ?_
      have h2 : Module.finrank ℝ (layerSolutions (χ 0) Ψ) = 0 := by
        have h3 : Module.finrank ℝ (LayerWts κ) = 0 := by
          rw [Module.finrank_pi_fintype, Finset.univ_eq_empty, Finset.sum_empty]
        exact Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans h3.le)
      rw [h2, add_zero]
    · have h2 : fderiv ℝ (tailEval κ χ (w, D)) x (x * η.1)
          + fderiv ℝ (fun p => tailEval κ χ p x) (w, D) η.2 = 0 := hη x
      rw [hB, hR] at h2
      simp only [one_smul, Matrix.mul_one, Ψ, LinearMap.zero_apply, add_zero]
      exact h2

/-- **The induction over the layers,** from the last to the first: there are weights at which the
derivative of the output in the first hidden state is injective somewhere, and at which the space of
equation (13) has at most the dimension `(L + 1) dim 𝔤 + ∑ sym ℓ`. -/
private theorem exists_tailRest [Nonempty T] (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ)
    (χ : Fin (L + 1) → Normalization) (hχ : ∀ ℓ, (χ ℓ).Pos)
    (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hch : ∀ ℓ, Chained (κ ℓ) (sym ℓ)) :
    ∃ p : LayerWts κ × Matrix d dOut ℝ, (tailRest κ χ p).Regular ∧
      Module.finrank ℝ (tailRest κ χ p).pairs
        ≤ ∑ ℓ, (χ ℓ).dim (Fintype.card d) + ∑ ℓ, sym ℓ := by
  induction L with
  | zero =>
    obtain ⟨D', hD'⟩ := (generically_rank_eq_card hOut).exists_mem
    have h := tailRest_zero κ χ hχ (D := D'ᵀ) (by rw [Matrix.rank_transpose, hD'])
      (fun ℓ => ℓ.elim0)
    refine ⟨_, h.1, h.2.trans ?_⟩
    rw [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty]
    exact le_rfl
  | succ L ih =>
    obtain ⟨p', hreg, hdim⟩ := ih (fun ℓ => κ ℓ.succ) (fun ℓ => sym ℓ.succ) (fun ℓ => χ ℓ.succ)
      (fun ℓ => hχ ℓ.succ) (fun ℓ => hκ ℓ.succ) (fun ℓ => hch ℓ.succ)
    -- the first layer in front of the others
    obtain ⟨q, hq, hqdim⟩ := hch 0 (χ 0) (hχ 0) _
      (analytic_tailRest (fun ℓ => hκ ℓ.succ) (fun ℓ => hχ ℓ.succ) p') hreg
    let p : LayerWts κ × Matrix d dOut ℝ := (Fin.cons q p'.1, p'.2)
    have hB : tailEval κ χ p = fun h => tailEval (fun ℓ => κ ℓ.succ) (fun ℓ => χ ℓ.succ) p'
        ((κ 0).out q ((χ 0).map h)) := funext fun h => tailEval_succ κ χ p h
    refine ⟨p, ?_, ?_⟩
    · obtain ⟨h, hh⟩ := hq
      refine ⟨h, ?_⟩
      show Function.Injective (fderiv ℝ (tailEval κ χ p) h)
      rw [hB]
      exact hh
    · -- the same pairs, with the first layer apart from the others
      let g : (LayerWts κ × Matrix d dOut ℝ) →ₗ[ℝ]
          ((κ 0).Wt × (LayerWts (fun ℓ : Fin L => κ ℓ.succ) × Matrix d dOut ℝ)) :=
        { toFun := fun x => (x.1 0, (fun ℓ => x.1 ℓ.succ, x.2))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hg : Function.Injective g := by
        intro x y h
        have h1 : x.1 0 = y.1 0 := congrArg (fun z => z.1) h
        have h2 : ∀ ℓ : Fin L, x.1 ℓ.succ = y.1 ℓ.succ := fun ℓ => congrArg (fun z => z.2.1 ℓ) h
        have h3 : x.2 = y.2 := congrArg (fun z => z.2.2) h
        exact Prod.ext (funext fun ℓ => Fin.cases h1 h2 ℓ) h3
      have h1 := finrank_pairs_le (r := tailRest κ χ p) (r' := (tailRest (fun ℓ => κ ℓ.succ)
        (fun ℓ => χ ℓ.succ) p').before (κ 0) (χ 0) q) g hg fun x hx h => by
          have h2 : fderiv ℝ (tailEval κ χ p) h (h * x.1)
              + fderiv ℝ (fun p' => tailEval κ χ p' h) p x.2 = 0 := hx h
          have h3 := tailRest_succ_R hκ hχ p x.2 h
          rw [hB] at h2
          have h4 := (congrArg (fun z : Matrix T dOut ℝ => fderiv ℝ (fun h => tailEval
            (fun ℓ => κ ℓ.succ) (fun ℓ => χ ℓ.succ) p' ((κ 0).out q ((χ 0).map h))) h (h * x.1)
              + z) h3).symm.trans h2
          exact h4
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := sym)]
      omega

/-- **From the first hidden state to the embedding:** if `E` has rank `d` and the derivative of the
output in the first hidden state is injective somewhere, the flat directions of the network are
given by the pairs of equation (13). -/
private theorem finrank_flatOf_skiplessFam_le [Nonempty T] (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (θ : NetParams d dIn dOut (LayerWts κ))
    (hE : θ.1.rank = Fintype.card d) (hreg : (tailRest κ χ.get θ.2).Regular) :
    Module.finrank ℝ (flatOf (skiplessFam κ χ) θ)
      ≤ Module.finrank ℝ (tailRest κ χ.get θ.2).pairs := by
  classical
  obtain ⟨Ep, hEp⟩ : ∃ Ep : Matrix d dIn ℝ, Ep * θ.1 = 1 :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.1
      (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
  -- the equation of a flat direction, by the chain rule
  have hflat : ∀ η ∈ flatOf (skiplessFam κ χ) θ,
      ∀ x : Matrix T dIn ℝ, fderiv ℝ (tailEval κ χ.get θ.2) (x * θ.1) (x * η.1)
        + fderiv ℝ (fun p' => tailEval κ χ.get p' (x * θ.1)) θ.2 η.2 = 0 := by
    intro η hη x
    have h1 : HasDerivAt (fun s : ℝ => skiplessFam κ χ (θ + s • η) x) _ 0 :=
      hasDerivAt_comp_line_skl (F := fun θ => skiplessFam κ χ θ x)
        ((analyticOnNhd_skiplessFam hκ hχ x) _ (Set.mem_univ _)).differentiableAt η
    have h1' := h1.congr_deriv (mem_flatOf.1 hη x)
    have hb := hasDerivAt_matrix_mul_skl (hasDerivAt_const (0 : ℝ) x) (hasDerivAt_line_skl θ.1 η.1)
    rw [Matrix.zero_mul, zero_add] at hb
    have h2 := hasDerivAt_comp_prod_skl
      (F := fun z : (LayerWts κ × Matrix d dOut ℝ) × Matrix T d ℝ => tailEval κ χ.get z.1 z.2)
      ((analyticOnNhd_tailEval hκ hχ) _ (Set.mem_univ _)).differentiableAt
      (hasDerivAt_line_skl θ.2 η.2) hb
    simp only [zero_smul, add_zero] at h2
    rw [add_comm]
    exact (h1'.unique h2).symm
  -- `Ė = E Z` with `Z = E⁺ Ė`
  have hEZ : ∀ η ∈ flatOf (skiplessFam κ χ) θ,
      η.1 = θ.1 * (Ep * η.1) := by
    intro η hη
    obtain ⟨h, hh⟩ := hreg
    refine sub_eq_zero.1 (eq_zero_of_forall_mul_eq_zero_skl (T := T) fun y => ?_)
    -- the input `x₀ = y - y E E⁺` does not change the first hidden state
    have h0 : (y - y * θ.1 * Ep) * θ.1 = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (y * θ.1), hEp, Matrix.mul_one, sub_self]
    have h1 := hflat η hη (h * Ep)
    have h2 := hflat η hη (h * Ep + (y - y * θ.1 * Ep))
    have h3 : h * Ep * θ.1 = h := by rw [Matrix.mul_assoc, hEp, Matrix.mul_one]
    rw [Matrix.add_mul (h * Ep) _ θ.1, h0, add_zero, h3, Matrix.add_mul, map_add] at h2
    rw [h3] at h1
    have h4 : fderiv ℝ (tailEval κ χ.get θ.2) h ((y - y * θ.1 * Ep) * η.1) = 0 := by
      rw [add_right_comm, h1, zero_add] at h2
      exact h2
    have h5 : (y - y * θ.1 * Ep) * η.1 = 0 :=
      (injective_iff_map_eq_zero (fderiv ℝ (tailEval κ χ.get θ.2) h)).1 hh _ h4
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul]
    exact h5
  -- the linear map `(Ė, η) ↦ (E⁺ Ė, η)`
  let l : flatOf (skiplessFam κ χ) θ →ₗ[ℝ]
      (tailRest κ χ.get θ.2).pairs :=
    { toFun := fun η => ⟨(Ep * (η : NetParams d dIn dOut (LayerWts κ)).1,
          (η : NetParams d dIn dOut (LayerWts κ)).2), fun h => by
        have h1 := hflat η η.2 (h * Ep)
        have h3 : h * Ep * θ.1 = h := by rw [Matrix.mul_assoc, hEp, Matrix.mul_one]
        rw [h3, Matrix.mul_assoc] at h1
        exact h1⟩
      map_add' := fun η η' => Subtype.ext (Prod.ext (Matrix.mul_add _ _ _) rfl)
      map_smul' := fun c η => Subtype.ext (Prod.ext (Matrix.mul_smul _ _ _) rfl) }
  refine LinearMap.finrank_le_finrank_of_injective (f := l) fun η η' h => ?_
  have h1 : Ep * (η : NetParams d dIn dOut (LayerWts κ)).1
      = Ep * (η' : NetParams d dIn dOut (LayerWts κ)).1 := congrArg (fun z => z.1.1) h
  have h2 : (η : NetParams d dIn dOut (LayerWts κ)).2
      = (η' : NetParams d dIn dOut (LayerWts κ)).2 := congrArg (fun z => z.1.2) h
  refine Subtype.ext (Prod.ext ?_ h2)
  exact (hEZ η η.2).trans ((congrArg (θ.1 * ·) h1).trans (hEZ η' η'.2).symm)

/-! ### Helpers: the directions of the symmetries -/

/-- **At generic weights no change of basis of the output of a layer has no effect:** if
`𝓛(v) Y = 0` for all inputs `v`, then `Y = 0`. -/
private theorem generically_out_mul_eq_zero [Nonempty T] {s : LayerSpec T d} {sym : ℕ}
    (hs : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ)
    (hch : Chained s sym) : Generically fun q : s.Wt =>
      ∀ Y : Matrix d d ℝ, (∀ v, s.out q v * Y = 0) → Y = 0 := by
  classical
  let J : s.Wt → Matrix T d ℝ → Matrix d d ℝ →ₗ[ℝ] Matrix T d ℝ := fun q v =>
    { toFun := fun Y => s.out q v * Y
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  have hJ : ∀ v Y, AnalyticOnNhd ℝ (fun q => J q v Y) Set.univ := fun v Y =>
    Skips.analyticOnNhd_matrix_mul (hs.comp (analyticOnNhd_id.prod analyticOnNhd_const)
      (Set.mapsTo_univ _ _)) analyticOnNhd_const
  -- the end of a network whose output is the hidden state
  let r : Rest T d := { Y := Matrix T d ℝ, U := Fin 0 → ℝ, B := fun h => h, R := fun _ => 0 }
  have hreg : r.Regular := by
    refine ⟨0, ?_⟩
    have e : fderiv ℝ (fun h : Matrix T d ℝ => h) 0 = ContinuousLinearMap.id ℝ _ := fderiv_fun_id
    intro k k' hk
    exact ((DFunLike.congr_fun e k).symm.trans hk).trans (DFunLike.congr_fun e k')
  obtain ⟨q₀, ⟨h, hh⟩, -⟩ := hch .none trivial r
    ⟨analyticOnNhd_id, fun _ => analyticOnNhd_const⟩ hreg
  have hh' : Function.Injective (fderiv ℝ (s.out q₀) h) := hh
  have hsurj : Function.Surjective (fderiv ℝ (s.out q₀) h).toLinearMap :=
    LinearMap.injective_iff_surjective.1 hh'
  -- at the weights `q₀` the derivative of `v ↦ 𝓛(v)` is onto, so `X Y = 0` for all `X`
  have h0 : commonKer (J q₀) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun Y hY => ?_
    have hY' : ∀ v, s.out q₀ v * Y = 0 := mem_commonKer.1 hY
    refine eq_zero_of_forall_mul_eq_zero_skl (T := T) fun X => ?_
    obtain ⟨k, rfl⟩ := hsurj X
    have h1 := hasDerivAt_matrix_mul_skl (hasDerivAt_comp_line_skl (F := s.out q₀)
      ((hs (q₀, h) (Set.mem_univ _)).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt k)
      (hasDerivAt_const (0 : ℝ) Y)
    rw [Matrix.mul_zero, add_zero] at h1
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : Matrix T d ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => hY' _))
  refine (generically_finrank_commonKer_le J hJ q₀).mono fun q hq Y hY => ?_
  rw [h0, finrank_bot] at hq
  have h1 : commonKer (J q) = ⊥ := Submodule.finrank_eq_zero.1 (Nat.eq_zero_of_le_zero hq)
  exact (Submodule.mem_bot ℝ).1 (h1 ▸ mem_commonKer.2 hY)

/-- **The hidden states move with changes of basis of their own:** if the input `u` moves along
`u Y_0` and every layer turns the change of basis `Y_{ℓ-1}` of its input into the change of basis
`Y_ℓ` of its output to first order, every hidden state `h_ℓ` moves along `h_ℓ Y_ℓ`. -/
private theorem hasDerivAt_skiplessHidden (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) {Y : Fin (L + 1) → Matrix d d ℝ} (hY : ∀ ℓ, Y ℓ ∈ χ.lie d)
    {w : ℝ → LayerWts κ} {w' : LayerWts κ} {u : ℝ → Matrix T d ℝ}
    (hw : ∀ ℓ, HasDerivAt (fun s => w s ℓ) (w' ℓ) 0) (hu : HasDerivAt u (u 0 * Y 0) 0)
    (hstep : ∀ ℓ (v : Matrix T d ℝ), fderiv ℝ (fun q => (κ ℓ).out q v) (w 0 ℓ) (w' ℓ)
      + fderiv ℝ ((κ ℓ).out (w 0 ℓ)) v (v * Y ℓ.castSucc) = (κ ℓ).out (w 0 ℓ) v * Y ℓ.succ)
    (ℓ : Fin (L + 1)) :
    HasDerivAt (fun s => skiplessHidden (lyr κ (w s)) χ.map (u s) ℓ)
      (skiplessHidden (lyr κ (w 0)) χ.map (u 0) ℓ * Y ℓ) 0 := by
  induction ℓ using Fin.induction with
  | zero => exact hu
  | succ ℓ ih =>
    -- the input `v = χ(h)` of the layer moves along `v Y`
    have hv : HasDerivAt
        (fun s => (χ ℓ.castSucc).map (skiplessHidden (lyr κ (w s)) χ.map (u s) ℓ.castSucc))
        ((χ ℓ.castSucc).map (skiplessHidden (lyr κ (w 0)) χ.map (u 0) ℓ.castSucc)
          * Y ℓ.castSucc) 0 := by
      have h1 := ((Normalization.analyticOnNhd_map (T := T) (d := d) (hχ ℓ.castSucc)) _
        (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ih
      exact h1.congr_deriv (Normalization.fderiv_map_mul_of_mem_lie (hχ ℓ.castSucc) _
        ((χ.lie_get d _).symm ▸ hY _))
    -- so its output `o` moves along `o Y'`
    have ho := hasDerivAt_comp_prod_skl ((hκ ℓ) _ (Set.mem_univ _)).differentiableAt (hw ℓ) hv
    exact ho.congr_deriv (hstep ℓ _)

/-- **The directions of the symmetries are flat:** one change of basis `Y_ℓ ∈ 𝔤` for every hidden
state, with `Ė = E Y_0`, `Ḋ = -Y_L D` and weights of the layers that turn `Y_{ℓ-1}` into `Y_ℓ`. -/
private theorem fderiv_skiplessFam_eq_zero (κ : Fin L → LayerSpec T d)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    {χ : HiddenNorm L} (hχ : χ.Pos) (θ η : NetParams d dIn dOut (LayerWts κ))
    {Y : Fin (L + 1) → Matrix d d ℝ} (hY : ∀ ℓ, Y ℓ ∈ χ.lie d) (hE : η.1 = θ.1 * Y 0)
    (hD : η.2.2 = -(Y (Fin.last L) * θ.2.2))
    (hstep : ∀ ℓ (v : Matrix T d ℝ), fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1 ℓ) (η.2.1 ℓ)
      + fderiv ℝ ((κ ℓ).out (θ.2.1 ℓ)) v (v * Y ℓ.castSucc) = (κ ℓ).out (θ.2.1 ℓ) v * Y ℓ.succ)
    (x : Matrix T dIn ℝ) : fderiv ℝ (fun θ => skiplessFam κ χ θ x) θ η = 0 := by
  -- the line `γ` through `θ` along the direction, and its coordinates
  obtain ⟨γ, hγ0, hγ, hγE, hγw, hγD⟩ : ∃ γ : ℝ → NetParams d dIn dOut (LayerWts κ), γ 0 = θ
      ∧ HasDerivAt γ η 0 ∧ HasDerivAt (fun s => (γ s).1) η.1 0
      ∧ (∀ ℓ, HasDerivAt (fun s => (γ s).2.1 ℓ) (η.2.1 ℓ) 0)
      ∧ HasDerivAt (fun s => (γ s).2.2) η.2.2 0 :=
    ⟨fun s => θ + s • η, by simp only [zero_smul, add_zero], hasDerivAt_line_skl θ η,
      hasDerivAt_line_skl θ.1 η.1, fun ℓ => hasDerivAt_line_skl (θ.2.1 ℓ) (η.2.1 ℓ),
      hasDerivAt_line_skl θ.2.2 η.2.2⟩
  -- the input `u = x E` moves along `u Y_0`
  have hu : HasDerivAt (fun s => x * (γ s).1) (x * (γ 0).1 * Y 0) 0 := by
    have h := hasDerivAt_matrix_mul_skl (hasDerivAt_const (0 : ℝ) x) hγE
    refine h.congr_deriv ?_
    rw [Matrix.zero_mul, zero_add, hE, hγ0, Matrix.mul_assoc]
  -- so the last hidden state `h_L` moves along `h_L Y_L`, and `χ(h_L)` along `χ(h_L) Y_L`
  have hh := hasDerivAt_skiplessHidden κ hκ hχ hY hγw hu (by rw [hγ0]; exact hstep) (Fin.last L)
  have hv := ((Normalization.analyticOnNhd_map (T := T) (d := d) (hχ (Fin.last L))) _
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hh
  have hv' := hv.congr_deriv (Normalization.fderiv_map_mul_of_mem_lie (hχ (Fin.last L)) _
    ((χ.lie_get d _).symm ▸ hY _))
  -- the output does not move: `χ(h_L) Y_L D - χ(h_L) Y_L D = 0`
  have ho := (hasDerivAt_matrix_mul_skl hv' hγD).congr_deriv (g' := 0) (by
    rw [hD, Function.comp_apply, hγ0, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel])
  have hF := ((analyticOnNhd_skiplessFam hκ hχ x) (γ 0)
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  rw [hγ0] at hF
  exact hF.unique ho

/-- The motion of a layer along the direction `(0, W Z)` of its write `W` is `𝓛(v) Z`. -/
private theorem fderiv_out_write {s : LayerSpec T d}
    (hs : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ) (q : s.Wt)
    (v : Matrix T d ℝ) (Z : Matrix d d ℝ) :
    fderiv ℝ (fun q' => s.out q' v) q ((0, q.2 * Z) : s.Wt) = s.out q v * Z := by
  have h1 : HasDerivAt (fun r : ℝ => s.out (q + r • ((0, q.2 * Z) : s.Wt)) v) _ 0 :=
    hasDerivAt_comp_line_skl (F := fun q' => s.out q' v)
      ((hs (q, v) (Set.mem_univ _)).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl).differentiableAt _
  have h2 := hasDerivAt_matrix_mul_skl (hasDerivAt_const (0 : ℝ) (s.f q.1 v))
    (hasDerivAt_line_skl q.2 (q.2 * Z))
  rw [Matrix.zero_mul, zero_add, ← Matrix.mul_assoc] at h2
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_))
  show s.f (q.1 + r • (0 : s.In)) v * (q.2 + r • (q.2 * Z)) = _
  rw [smul_zero, add_zero]

/-- The embedding, as a linear map of the parameters. -/
private noncomputable def netE_skl (κ : Fin L → LayerSpec T d) :
    NetParams d dIn dOut (LayerWts κ) →L[ℝ] Matrix dIn d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- The weights of the layer `ℓ`, as a linear map of the parameters. -/
private noncomputable def netWt_skl (κ : Fin L → LayerSpec T d) (ℓ : Fin L) :
    NetParams d dIn dOut (LayerWts κ) →L[ℝ] (κ ℓ).Wt :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.2.1 ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

omit [Fintype T] in
/-- Every weight of the layer `ℓ` occurs. -/
private theorem netWt_surjective_skl (κ : Fin L → LayerSpec T d) (ℓ : Fin L) :
    Function.Surjective (netWt_skl (dIn := dIn) (dOut := dOut) κ ℓ) := by
  classical
  exact fun q => ⟨(0, Pi.single (M := fun ℓ => (κ ℓ).Wt) ℓ q, 0),
    Pi.single_eq_same (M := fun ℓ => (κ ℓ).Wt) ℓ q⟩

/-- **The upper bound:** at almost all weights the directions of the symmetries, one change of basis
for every hidden state and the symmetries inside the layers, are flat and independent. -/
private theorem ae_funDimOf_skiplessFam_le [Nonempty T] (κ : Fin L → LayerSpec T d)
    (sym : Fin L → ℕ) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (hch : ∀ ℓ, Chained (κ ℓ) (sym ℓ))
    (μ : Measure (NetParams d dIn dOut (LayerWts κ))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (skiplessFam κ χ) θ
        + ((L + 1) * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
      ≤ Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ)) := by
  classical
  have hκ := fun ℓ => (hsym ℓ).analytic
  -- for almost all weights `E` has rank `d`, every layer has its space of flat directions, and no
  -- change of basis of the output of a layer is without effect
  have hgE : Generically fun θ : NetParams d dIn dOut (LayerWts κ) =>
      θ.1.rank = Fintype.card d :=
    (generically_rank_eq_card hIn).comp_linearMap (netE_skl κ) fun E => ⟨(E, 0, 0), rfl⟩
  have hgw : Generically fun θ : NetParams d dIn dOut (LayerWts κ) =>
      ∀ ℓ, ∃ V : Submodule ℝ (κ ℓ).Wt, sym ℓ ≤ Module.finrank ℝ V
        ∧ ∀ η ∈ V, ∀ v, fderiv ℝ (fun q' => (κ ℓ).out q' v) (θ.2.1 ℓ) η = 0 :=
    Generically.all fun ℓ => (hsym ℓ).generic_flat.comp_linearMap (netWt_skl κ ℓ)
      (netWt_surjective_skl κ ℓ)
  have hgo : Generically fun θ : NetParams d dIn dOut (LayerWts κ) =>
      ∀ ℓ, ∀ Y : Matrix d d ℝ, (∀ v, (κ ℓ).out (θ.2.1 ℓ) v * Y = 0) → Y = 0 :=
    Generically.all fun ℓ => (generically_out_mul_eq_zero (hκ ℓ) (hch ℓ)).comp_linearMap
      (netWt_skl κ ℓ) (netWt_surjective_skl κ ℓ)
  filter_upwards [((hgE.and hgw).and hgo).ae μ] with θ hθ
  obtain ⟨⟨hE, hV⟩, hO⟩ := hθ
  choose V hVdim hVflat using hV
  choose ρ hρ using fun ℓ => (hsym ℓ).changeOfBasis (θ.2.1 ℓ)
  -- the directions with one `Y_ℓ ∈ 𝔤` for every hidden state and `σ_ℓ ∈ V_ℓ`
  let Wd : ∀ ℓ : Fin L, Matrix d d ℝ →ₗ[ℝ] (κ ℓ).Wt := fun ℓ =>
    { toFun := fun Z => (0, (θ.2.1 ℓ).2 * Z)
      map_add' := fun Z Z' => Prod.ext (add_zero 0).symm (Matrix.mul_add _ _ _)
      map_smul' := fun c Z => Prod.ext (smul_zero c).symm (Matrix.mul_smul _ _ _) }
  let Φ : ((Fin (L + 1) → χ.lie d) × ∀ ℓ, V ℓ) →ₗ[ℝ] NetParams d dIn dOut (LayerWts κ) :=
    { toFun := fun p => (θ.1 * (p.1 0 : Matrix d d ℝ),
        fun ℓ => ρ ℓ (p.1 ℓ.castSucc : Matrix d d ℝ)
          + Wd ℓ ((p.1 ℓ.succ : Matrix d d ℝ) - (p.1 ℓ.castSucc : Matrix d d ℝ))
          + (p.2 ℓ : (κ ℓ).Wt), -((p.1 (Fin.last L) : Matrix d d ℝ) * θ.2.2))
      map_add' := fun p p' => by
        refine Prod.ext (Matrix.mul_add _ _ _) (Prod.ext (funext fun ℓ => ?_) ?_)
        · show ρ ℓ ((p.1 ℓ.castSucc : Matrix d d ℝ) + (p'.1 ℓ.castSucc : Matrix d d ℝ))
            + Wd ℓ (((p.1 ℓ.succ : Matrix d d ℝ) + (p'.1 ℓ.succ : Matrix d d ℝ))
              - ((p.1 ℓ.castSucc : Matrix d d ℝ) + (p'.1 ℓ.castSucc : Matrix d d ℝ)))
            + ((p.2 ℓ : (κ ℓ).Wt) + (p'.2 ℓ : (κ ℓ).Wt))
            = (ρ ℓ (p.1 ℓ.castSucc : Matrix d d ℝ)
                + Wd ℓ ((p.1 ℓ.succ : Matrix d d ℝ) - (p.1 ℓ.castSucc : Matrix d d ℝ))
                + (p.2 ℓ : (κ ℓ).Wt))
              + (ρ ℓ (p'.1 ℓ.castSucc : Matrix d d ℝ)
                + Wd ℓ ((p'.1 ℓ.succ : Matrix d d ℝ) - (p'.1 ℓ.castSucc : Matrix d d ℝ))
                + (p'.2 ℓ : (κ ℓ).Wt))
          rw [add_sub_add_comm, map_add, map_add]
          abel
        · exact (congrArg Neg.neg (Matrix.add_mul _ _ _)).trans (neg_add _ _)
      map_smul' := fun c p => by
        refine Prod.ext (Matrix.mul_smul _ _ _) (Prod.ext (funext fun ℓ => ?_) ?_)
        · show ρ ℓ (c • (p.1 ℓ.castSucc : Matrix d d ℝ))
            + Wd ℓ (c • (p.1 ℓ.succ : Matrix d d ℝ) - c • (p.1 ℓ.castSucc : Matrix d d ℝ))
            + c • (p.2 ℓ : (κ ℓ).Wt)
            = c • (ρ ℓ (p.1 ℓ.castSucc : Matrix d d ℝ)
                + Wd ℓ ((p.1 ℓ.succ : Matrix d d ℝ) - (p.1 ℓ.castSucc : Matrix d d ℝ))
                + (p.2 ℓ : (κ ℓ).Wt))
          rw [← smul_sub, map_smul, map_smul, smul_add, smul_add]
        · exact (congrArg Neg.neg (Matrix.smul_mul _ _ _)).trans (smul_neg _ _).symm }
  -- the motion of the layer `ℓ` along these directions
  have hmove : ∀ p ℓ v, fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1 ℓ) ((Φ p).2.1 ℓ)
      + fderiv ℝ ((κ ℓ).out (θ.2.1 ℓ)) v (v * (p.1 ℓ.castSucc : Matrix d d ℝ))
        = (κ ℓ).out (θ.2.1 ℓ) v * (p.1 ℓ.succ : Matrix d d ℝ) := by
    intro p ℓ v
    show fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1 ℓ) (ρ ℓ (p.1 ℓ.castSucc : Matrix d d ℝ)
      + Wd ℓ ((p.1 ℓ.succ : Matrix d d ℝ) - (p.1 ℓ.castSucc : Matrix d d ℝ))
      + (p.2 ℓ : (κ ℓ).Wt)) + _ = _
    have h1 := hρ ℓ (p.1 ℓ.castSucc : Matrix d d ℝ) v
    have h2 : fderiv ℝ (fun q => (κ ℓ).out q v) (θ.2.1 ℓ)
        (Wd ℓ ((p.1 ℓ.succ : Matrix d d ℝ) - (p.1 ℓ.castSucc : Matrix d d ℝ)))
          = (κ ℓ).out (θ.2.1 ℓ) v
            * ((p.1 ℓ.succ : Matrix d d ℝ) - (p.1 ℓ.castSucc : Matrix d d ℝ)) :=
      fderiv_out_write (hκ ℓ) _ _ _
    rw [map_add, map_add, hVflat ℓ _ (p.2 ℓ).2 v, add_zero, h2, add_right_comm, h1,
      ← Matrix.mul_add, add_sub_cancel]
  -- they are independent
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    have e : Φ p = 0 := LinearMap.mem_ker.1 hp
    obtain ⟨Ep, hEp⟩ : ∃ Ep : Matrix d dIn ℝ, Ep * θ.1 = 1 :=
      Matrix.vecMul_surjective_iff_exists_left_inverse.1
        (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
    have e1 : θ.1 * (p.1 0 : Matrix d d ℝ) = 0 :=
      congrArg (fun η : NetParams d dIn dOut (LayerWts κ) => η.1) e
    have e2 : ∀ ℓ, (Φ p).2.1 ℓ = 0 := fun ℓ =>
      congrArg (fun η : NetParams d dIn dOut (LayerWts κ) => η.2.1 ℓ) e
    -- `Y_ℓ = 0`, one hidden state after the other
    have hY : ∀ ℓ, (p.1 ℓ : Matrix d d ℝ) = 0 := by
      intro ℓ
      induction ℓ using Fin.induction with
      | zero =>
        rw [← Matrix.one_mul (p.1 0 : Matrix d d ℝ), ← hEp, Matrix.mul_assoc, e1, Matrix.mul_zero]
      | succ ℓ ih =>
        refine hO ℓ _ fun v => ?_
        rw [← hmove p ℓ v, e2 ℓ, ih, Matrix.mul_zero, map_zero, map_zero, add_zero]
    refine Prod.ext (funext fun ℓ => Subtype.ext (hY ℓ)) (funext fun ℓ => Subtype.ext ?_)
    have h : ρ ℓ (p.1 ℓ.castSucc : Matrix d d ℝ)
      + Wd ℓ ((p.1 ℓ.succ : Matrix d d ℝ) - (p.1 ℓ.castSucc : Matrix d d ℝ))
      + (p.2 ℓ : (κ ℓ).Wt) = 0 := e2 ℓ
    rw [hY, hY, sub_zero, map_zero, map_zero, zero_add, zero_add] at h
    exact h
  -- they are flat
  have hflat : ∀ η ∈ LinearMap.range Φ, ∀ x : Matrix T dIn ℝ,
      fderiv ℝ (fun θ' => skiplessFam κ χ θ' x) θ η = 0 := by
    rintro _ ⟨p, rfl⟩ x
    exact fderiv_skiplessFam_eq_zero κ hκ hχ θ (Φ p) (Y := fun ℓ => (p.1 ℓ : Matrix d d ℝ))
      (fun ℓ => (p.1 ℓ).2) rfl rfl (hmove p) x
  -- the count of the directions
  have hdim : (L + 1) * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ
      ≤ Module.finrank ℝ (LinearMap.range Φ) := by
    rw [LinearMap.finrank_range_of_inj hΦ, Module.finrank_prod, Module.finrank_pi_fintype,
      Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      HiddenNorm.finrank_lie, smul_eq_mul]
    exact Nat.add_le_add_left (Finset.sum_le_sum fun ℓ _ => hVdim ℓ) _
  have h := funDimOf_add_finrank_le (skiplessFam κ χ) θ (fun x =>
    (analyticOnNhd_skiplessFam hκ hχ x θ (Set.mem_univ _)).differentiableAt) _ hflat
  omega

/-- **Theorem 4 for abstract layers** (see the header). -/
theorem ae_funDimOf_skiplessFam_of_chained [Nonempty T] (κ : Fin L → LayerSpec T d)
    (sym : Fin L → ℕ) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hIn : Fintype.card d ≤ Fintype.card dIn) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hsym : ∀ ℓ, (κ ℓ).HasSymmetries (sym ℓ)) (hch : ∀ ℓ, Chained (κ ℓ) (sym ℓ))
    (μ : Measure (NetParams d dIn dOut (LayerWts κ))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (skiplessFam κ χ) θ
        + ((L + 1) * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ)) := by
  have hκ := fun ℓ => (hsym ℓ).analytic
  -- weights at which the flat directions form a space of at most the claimed dimension
  obtain ⟨p, hreg, hdim⟩ := exists_tailRest (dOut := dOut) κ sym χ.get hχ hOut hκ hch
  obtain ⟨E, hE⟩ := (generically_rank_eq_card hIn).exists_mem
  let θ₀ : NetParams d dIn dOut (LayerWts κ) := (E, p)
  have h0 := (finrank_flatOf_skiplessFam_le κ hκ hχ θ₀ hE hreg).trans hdim
  simp only [HiddenNorm.dim_get, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h0
  have h1 := funDimOf_add_finrank_flatOf (skiplessFam κ χ) θ₀ fun x =>
    (analyticOnNhd_skiplessFam hκ hχ x _ (Set.mem_univ _)).differentiableAt
  -- the outputs are analytic in the weights, so the same bound holds for almost all weights
  filter_upwards [ae_funDimOf_skiplessFam_le κ sym χ hχ hIn hsym hch μ,
    ae_funDimOf_ge μ (skiplessFam κ χ) (analyticOnNhd_skiplessFam hκ hχ) θ₀] with θ h2 h3
  omega

end LinearHybrid
