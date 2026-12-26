import HyperLatent.Layers.Inside
import HyperLatent.General.Identifiable
import SkipsLean.Dimension.ExpOrbit

/-!
# Local identifiability: residual networks and static hyper-connections

Paper, Section 5: "The networks are also locally identifiable: nearby weights with the same function
differ only by the changes that we have named (Appendix E)." Appendix E: "[…] near almost all
weights `θ` the weights with the function of `θ` form a submanifold whose dimension is `Params`
minus the functional dimension. The maps of this paper near the identity, with all changes of the
static connections that keep `C`, already give a submanifold of this dimension. So no other weights
near `θ` have the same function."

* `ResidualNamed θ θ'`: `θ'` is the image of the weights `θ` of a residual network under the
  symmetries inside its layers and a change of basis (2).
* `StaticNamed θ θ'`: the same for static hyper-connections, with the rescalings of Appendix C.4 and
  with any connections that have the rescaled connection numbers `C`, equation (13).
* `ResidualNamed.residualFam_eq`, `StaticNamed.staticFam_eq`: these changes preserve the function.
* `ae_identifiable_residual`, `ae_identifiable_static`: for almost all weights `θ`, the weights near
  `θ` with the function of `θ` are exactly the images of `θ` under these changes.

mHC is treated in `HyperLatent/Manifold/Identifiable.lean`.
-/

namespace HyperLatent

open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut] {n L : ℕ}

/-! ### Families of weights with strict derivatives -/

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The determinant of a matrix of analytic functions is analytic. -/
private theorem analyticAt_det_idn {m : Type*} [Fintype m] [DecidableEq m] {g : X → Matrix m m ℝ}
    {x : X} (hg : ∀ a b, AnalyticAt ℝ (fun y => g y a b) x) :
    AnalyticAt ℝ (fun y => (g y).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => hg _ _)

/-- The inverse of an analytic matrix is analytic where the matrix is invertible: its entries are
`det(A)⁻¹` times determinants. -/
private theorem analyticAt_inv_idn {m : Type*} [Fintype m] [DecidableEq m] {g : X → Matrix m m ℝ}
    {x : X} (hg : AnalyticAt ℝ g x) (hx : IsUnit (g x).det) :
    AnalyticAt ℝ (fun y => (g y)⁻¹) x := by
  have hent : ∀ a b, AnalyticAt ℝ (fun y => g y a b) x := fun a b =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hg a) b
  refine analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.2 fun b => ?_
  simp only [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv,
    smul_eq_mul]
  refine ((analyticAt_det_idn hent).inv hx.ne_zero).mul (analyticAt_det_idn fun i j => ?_)
  -- the matrix of the adjugate entry: row `b` replaced by a unit row
  rcases eq_or_ne i b with rfl | h
  · simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne h]
    exact hent i j

/-- A product of analytic matrices is analytic. -/
private theorem analyticAt_mul_idn {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : X → Matrix m n ℝ} {g : X → Matrix n p ℝ} {x : X} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) : AnalyticAt ℝ (fun y => f y * g y) x :=
  Skips.analyticOnNhd_matrix_mul (s := {x}) (fun _ hy => hy ▸ hf) (fun _ hy => hy ▸ hg) x rfl

omit [DecidableEq T] in
/-- **The change of basis of a layer is analytic** in the matrix `G` and the weights. -/
private theorem analyticAt_changeBasis_idn (κ : LayerKind T) (q : (κ.spec d).Wt) :
    AnalyticAt ℝ (fun p : Matrix d d ℝ × (κ.spec d).Wt => κ.changeBasis p.1 p.2) (1, q) := by
  have hG : AnalyticAt ℝ (fun p : Matrix d d ℝ × (κ.spec d).Wt => p.1) (1, q) := analyticAt_fst
  have hGi : AnalyticAt ℝ (fun p : Matrix d d ℝ × (κ.spec d).Wt => p.1⁻¹) (1, q) :=
    analyticAt_inv_idn hG (by rw [Matrix.det_one]; exact isUnit_one)
  have hR : AnalyticAt ℝ (fun p : Matrix d d ℝ × (κ.spec d).Wt => p.2.1) (1, q) :=
    analyticAt_fst.comp analyticAt_snd
  have hW : AnalyticAt ℝ (fun p : Matrix d d ℝ × (κ.spec d).Wt => p.2.2 * p.1) (1, q) :=
    analyticAt_mul_idn (analyticAt_snd.comp analyticAt_snd) hG
  cases κ with
  | attention sees H dh K b Rot =>
    refine AnalyticAt.prod (AnalyticAt.prod ?_ (AnalyticAt.prod ?_ ?_)) hW
    all_goals refine analyticAt_pi_iff.2 fun i => analyticAt_mul_idn hGi ?_
    · exact analyticAt_pi_iff.1 (analyticAt_fst.comp hR) i
    · exact analyticAt_pi_iff.1 (analyticAt_fst.comp (analyticAt_snd.comp hR)) i
    · exact analyticAt_pi_iff.1 (analyticAt_snd.comp (analyticAt_snd.comp hR)) i
  | tanh hid => exact AnalyticAt.prod (analyticAt_mul_idn hGi hR) hW
  | gelu hid => exact AnalyticAt.prod (analyticAt_mul_idn hGi hR) hW
  | swiglu hid =>
    exact AnalyticAt.prod (AnalyticAt.prod (analyticAt_mul_idn hGi (analyticAt_fst.comp hR))
      (analyticAt_mul_idn hGi (analyticAt_snd.comp hR))) hW
  | geglu hid =>
    exact AnalyticAt.prod (AnalyticAt.prod (analyticAt_mul_idn hGi (analyticAt_fst.comp hR))
      (analyticAt_mul_idn hGi (analyticAt_snd.comp hR))) hW
  | mla sees H dh dc dq dR K Rot ν ν' =>
    have h1 := analyticAt_snd.comp hR
    have h2 := analyticAt_snd.comp h1
    exact AnalyticAt.prod (AnalyticAt.prod (analyticAt_mul_idn hGi (analyticAt_fst.comp hR))
      (AnalyticAt.prod (analyticAt_mul_idn hGi (analyticAt_fst.comp h1))
        (AnalyticAt.prod (analyticAt_mul_idn hGi (analyticAt_fst.comp h2))
          (analyticAt_snd.comp h2)))) hW
  | mlaDirect sees H dh dc dR K Rot ν =>
    have h1 := analyticAt_snd.comp hR
    have h2 := analyticAt_snd.comp h1
    have h3 := analyticAt_snd.comp h2
    have h4 := analyticAt_snd.comp h3
    exact AnalyticAt.prod (AnalyticAt.prod (analyticAt_mul_idn hGi (analyticAt_fst.comp hR))
      (AnalyticAt.prod (analyticAt_mul_idn hGi (analyticAt_fst.comp h1))
        (AnalyticAt.prod (analyticAt_pi_iff.2 fun i => analyticAt_mul_idn hGi
            (analyticAt_pi_iff.1 (analyticAt_fst.comp h2) i))
          (AnalyticAt.prod (analyticAt_fst.comp h3)
            (AnalyticAt.prod (analyticAt_fst.comp h4)
              (analyticAt_pi_iff.2 fun i => analyticAt_mul_idn hGi
                (analyticAt_pi_iff.1 (analyticAt_snd.comp h4) i))))))) hW

omit [DecidableEq T] in
/-- The change of basis with the matrix `1` keeps the weights. -/
private theorem changeBasis_one_idn (κ : LayerKind T) (q : (κ.spec d).Wt) :
    κ.changeBasis 1 q = q := by
  have h1 : ∀ {m : Type} (W : Matrix d m ℝ), (1 : Matrix d d ℝ)⁻¹ * W = W := fun W => by
    rw [inv_one, Matrix.one_mul]
  cases κ with
  | attention sees H dh K b Rot =>
    exact Prod.ext (Prod.ext (funext fun i => h1 _) (Prod.ext (funext fun i => h1 _)
      (funext fun i => h1 _))) (Matrix.mul_one _)
  | tanh hid => exact Prod.ext (h1 _) (Matrix.mul_one _)
  | gelu hid => exact Prod.ext (h1 _) (Matrix.mul_one _)
  | swiglu hid => exact Prod.ext (Prod.ext (h1 _) (h1 _)) (Matrix.mul_one _)
  | geglu hid => exact Prod.ext (Prod.ext (h1 _) (h1 _)) (Matrix.mul_one _)
  | mla sees H dh dc dq dR K Rot ν ν' =>
    exact Prod.ext (Prod.ext (h1 _) (Prod.ext (h1 _) (Prod.ext (h1 _) rfl))) (Matrix.mul_one _)
  | mlaDirect sees H dh dc dR K Rot ν =>
    exact Prod.ext (Prod.ext (h1 _) (Prod.ext (h1 _) (Prod.ext (funext fun i => h1 _)
      (Prod.ext rfl (Prod.ext rfl (funext fun i => h1 _)))))) (Matrix.mul_one _)

/-- Maps `F (g m, w m)` near `m = 0`, where `F (a, ·)` is the identity for `a = g 0`: along the
directions in which `g` does not move, the derivative is that of `w`. -/
private theorem hasStrictFDerivAt_comp_idn {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {F : A × B → B} {F' : A × B →L[ℝ] B} {a : A} {q : B}
    (hF : HasStrictFDerivAt F F' (a, q)) (hF1 : ∀ v, F (a, v) = v) {g : X → A} {g' : X →L[ℝ] A}
    {w : X → B} {w' : X →L[ℝ] B} (hg : HasStrictFDerivAt g g' 0) (hg0 : g 0 = a)
    (hw : HasStrictFDerivAt w w' 0) (hw0 : w 0 = q) :
    HasStrictFDerivAt (fun m => F (g m, w m)) (F'.comp (g'.prod w')) 0
      ∧ ∀ v, g' v = 0 → F'.comp (g'.prod w') v = w' v := by
  -- the derivative `F'` is the identity on the second coordinate
  have h0 : ∀ v, F' (0, v) = v := by
    have h1 : HasFDerivAt (fun v : B => F (a, v)) (F'.comp (ContinuousLinearMap.inr ℝ A B)) q :=
      HasFDerivAt.comp (g := F) q hF.hasFDerivAt (hasFDerivAt_prodMk_right a q)
    simp only [hF1] at h1
    exact fun v => DFunLike.congr_fun (h1.unique (hasFDerivAt_id q)) v
  subst hg0 hw0
  refine ⟨HasStrictFDerivAt.comp (g := F) (0 : X) hF (hg.prodMk hw), fun v hv => ?_⟩
  show F' (g' v, w' v) = w' v
  rw [hv, h0]

omit [DecidableEq T] in
/-- **A family of changes of basis of a layer near the identity:** if `g 0 = 1` and `w 0 = q`, the
weights `changeBasis (g m) (w m)` have a strict derivative at `0`, and along the directions in which
`g` does not move it is that of `w`. -/
private theorem hasStrictFDerivAt_changeBasis_idn (κ : LayerKind T) {q : (κ.spec d).Wt}
    {g : X → Matrix d d ℝ} {g' : X →L[ℝ] Matrix d d ℝ} {w : X → (κ.spec d).Wt}
    {w' : X →L[ℝ] (κ.spec d).Wt} (hg : HasStrictFDerivAt g g' 0) (hg0 : g 0 = 1)
    (hw : HasStrictFDerivAt w w' 0) (hw0 : w 0 = q) :
    ∃ B : X →L[ℝ] (κ.spec d).Wt,
      HasStrictFDerivAt (fun m => κ.changeBasis (g m) (w m)) B 0 ∧ ∀ v, g' v = 0 → B v = w' v :=
  ⟨_, hasStrictFDerivAt_comp_idn (analyticAt_changeBasis_idn κ q).hasStrictFDerivAt
    (changeBasis_one_idn κ) hg hg0 hw hw0⟩

omit [DecidableEq T] in
/-- **The same with a rescaling** of the reads by `a m` and of the write by `b m`, where
`a 0 = b 0 = 1`. -/
private theorem hasStrictFDerivAt_rescale_idn (κ : LayerKind T) {q : (κ.spec d).Wt}
    {g : X → Matrix d d ℝ} {g' : X →L[ℝ] Matrix d d ℝ} {a b : X → ℝ} {a' b' : X →L[ℝ] ℝ}
    {w : X → (κ.spec d).Wt} {w' : X →L[ℝ] (κ.spec d).Wt} (hg : HasStrictFDerivAt g g' 0)
    (hg0 : g 0 = 1) (ha : HasStrictFDerivAt a a' 0) (ha0 : a 0 = 1)
    (hb : HasStrictFDerivAt b b' 0) (hb0 : b 0 = 1) (hw : HasStrictFDerivAt w w' 0)
    (hw0 : w 0 = q) :
    ∃ B : X →L[ℝ] (κ.spec d).Wt,
      HasStrictFDerivAt (fun m => κ.changeBasis (g m) (κ.rescale (a m) (b m) (w m))) B 0
        ∧ ∀ v, g' v = 0 → a' v = 0 → b' v = 0 → B v = w' v := by
  -- the matrix `a⁻¹ I` whose change of basis rescales the reads
  have hi : HasStrictFDerivAt (fun m => (a m)⁻¹ • (1 : Matrix d d ℝ))
      ((-(a 0 ^ 2)⁻¹ • a').smulRight (1 : Matrix d d ℝ)) 0 := by
    have h1 := (hasStrictDerivAt_inv (𝕜 := ℝ) (x := a 0)
      (by rw [ha0]; exact one_ne_zero)).comp_hasStrictFDerivAt (0 : X) ha
    exact h1.smul_const (1 : Matrix d d ℝ)
  obtain ⟨B₁, hB₁, hB₁'⟩ := hasStrictFDerivAt_changeBasis_idn κ hi
    (by rw [ha0, inv_one, one_smul]) hw hw0
  -- the rescaled weights
  have hr : HasStrictFDerivAt (fun m => κ.rescale (a m) (b m) (w m))
      (((ContinuousLinearMap.fst ℝ (κ.spec d).In (Matrix (κ.spec d).w d ℝ)).comp B₁).prod
        (b 0 • (ContinuousLinearMap.snd ℝ (κ.spec d).In (Matrix (κ.spec d).w d ℝ)).comp w'
          + b'.smulRight (w 0).2)) 0 :=
    (hB₁.fst).prodMk (hb.smul hw.snd)
  obtain ⟨B, hB, hB'⟩ := hasStrictFDerivAt_changeBasis_idn κ hg hg0 hr rfl
  refine ⟨B, hB, fun v h1 h2 h3 => (hB' v h1).trans ?_⟩
  have h4 : B₁ v = w' v := hB₁' v (by
    show (-(a 0 ^ 2)⁻¹ • a' v) • (1 : Matrix d d ℝ) = 0
    rw [h2, smul_zero, zero_smul])
  show ((B₁ v).1, b 0 • (w' v).2 + b' v • (w 0).2) = w' v
  rw [h3, h4, hb0, one_smul, zero_smul, add_zero]

/-- `E` times a moving matrix. -/
private theorem hasStrictFDerivAt_mulLeft_idn {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (E : Matrix m n ℝ) {g : X → Matrix n p ℝ} {g' : X →L[ℝ] Matrix n p ℝ} {x : X}
    (hg : HasStrictFDerivAt g g' x) :
    ∃ E' : X →L[ℝ] Matrix m p ℝ, HasStrictFDerivAt (fun y => E * g y) E' x
      ∧ ∀ v, E' v = E * g' v := by
  let l : Matrix n p ℝ →L[ℝ] Matrix m p ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => E * M, map_add' := Matrix.mul_add E, map_smul' := fun c M =>
        Matrix.mul_smul E c M }
  exact ⟨l.comp g', l.hasStrictFDerivAt.comp x hg, fun v => rfl⟩

/-- The readout in the moving basis. -/
private theorem hasStrictFDerivAt_inv_mul_idn {m : Type*} [Fintype m] (D : Matrix d m ℝ)
    {g : X → Matrix d d ℝ} {g' : X →L[ℝ] Matrix d d ℝ} (hg : HasStrictFDerivAt g g' 0)
    (hg0 : g 0 = 1) :
    ∃ D' : X →L[ℝ] Matrix d m ℝ, HasStrictFDerivAt (fun y => (g y)⁻¹ * D) D' 0 := by
  have h1 : AnalyticAt ℝ (fun G : Matrix d d ℝ => G⁻¹ * D) (g 0) :=
    analyticAt_mul_idn (analyticAt_inv_idn analyticAt_id (by
      rw [hg0, Matrix.det_one]; exact isUnit_one)) analyticAt_const
  exact ⟨_, HasStrictFDerivAt.comp (g := fun G : Matrix d d ℝ => G⁻¹ * D) (0 : X)
    h1.hasStrictFDerivAt hg⟩

end Smooth

/-! ### Changes of basis near the identity -/

/-- The matrices `exp Y`, `Y ∈ 𝔤`, are changes of basis of the network. -/
private theorem passes_exp_idn (χ : HiddenNorm L) {Y : Matrix d d ℝ} (hY : Y ∈ χ.lie d) :
    χ.Passes (NormedSpace.exp Y) := by
  cases χ with
  | none => exact (Matrix.isUnit_iff_isUnit_det _).1 (Skips.expGL Y).isUnit
  | rms ε => exact Skips.exp_mem_orthogonalGroup_of_transpose_eq_neg hY

/-- `exp` on `𝔤` as a function of parameters `m` with a component `Y = l m` in `𝔤`: the derivative
at `0` is `l`. -/
private theorem hasStrictFDerivAt_exp_idn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (l : X →L[ℝ] Matrix d d ℝ) :
    HasStrictFDerivAt (fun m => NormedSpace.exp (l m)) l 0 := by
  have h1 : HasStrictFDerivAt (fun Y : Matrix d d ℝ => NormedSpace.exp Y)
      (ContinuousLinearMap.id ℝ (Matrix d d ℝ)) (l 0) := by
    rw [map_zero]
    exact Skips.hasStrictFDerivAt_matrix_exp_zero
  exact HasStrictFDerivAt.comp (g := fun Y : Matrix d d ℝ => NormedSpace.exp Y) (0 : X) h1
    l.hasStrictFDerivAt

omit [Fintype T] [DecidableEq T] in
/-- For generic weights `E` has independent columns: `E Y = 0` only for `Y = 0`. -/
private theorem generically_mul_left_injective_idn {Mid : Type} [NormedAddCommGroup Mid]
    [NormedSpace ℝ Mid] [FiniteDimensional ℝ Mid] (hIn : Fintype.card d ≤ Fintype.card dIn) :
    Generically fun θ : NetParams d dIn dOut Mid => ∀ Y : Matrix d d ℝ, θ.1 * Y = 0 → Y = 0 := by
  let l : NetParams d dIn dOut Mid →ₗ[ℝ] Matrix dIn d ℝ :=
    { toFun := fun θ => θ.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine ((generically_rank_eq_card hIn).comp_linearMap (LinearMap.toContinuousLinearMap l)
    fun E => ⟨(E, 0, 0), rfl⟩).mono fun θ hθ Y hY => ?_
  -- a left inverse of `E`
  obtain ⟨B, hB⟩ : ∃ B : Matrix d dIn ℝ, B * θ.1 = 1 :=
    Matrix.vecMul_surjective_iff_exists_left_inverse.1
      (Matrix.vecMul_surjective_iff_rank_eq_card.2 hθ)
  rw [← Matrix.one_mul Y, ← hB, Matrix.mul_assoc, hY, Matrix.mul_zero]

/-! ### Residual networks -/

/-- **The named changes of the weights of a residual network:** symmetries inside the layers, which
turn the weights of the layer `ℓ` into `w ℓ`, and then a change of basis (2) with a matrix `G`. -/
def ResidualNamed (κ : Fin L → LayerKind T) (χ : HiddenNorm L)
    (θ θ' : NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d)) : Prop :=
  ∃ (G : Matrix d d ℝ) (w : LayerWts fun ℓ => (κ ℓ).spec d), χ.Passes G
    ∧ (∀ ℓ, (κ ℓ).Inside (θ.2.1 ℓ) (w ℓ))
    ∧ θ' = (θ.1 * G, fun ℓ => (κ ℓ).changeBasis G (w ℓ), G⁻¹ * θ.2.2)

omit [DecidableEq T] in
/-- The named changes preserve the function. -/
theorem ResidualNamed.residualFam_eq {κ : Fin L → LayerKind T} {χ : HiddenNorm L} {t : T}
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) {θ θ' : NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d)}
    (h : ResidualNamed κ χ θ θ') :
    residualFam (fun ℓ => (κ ℓ).spec d) χ θ' = residualFam (fun ℓ => (κ ℓ).spec d) χ θ := by
  obtain ⟨G, w, hG, hw, rfl⟩ := h
  funext x
  -- the change of basis preserves the function of the weights `(E, w, D)`
  refine (residualFam_changeBasis κ χ hG
    ((θ.1, w, θ.2.2) : NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d)) x).trans ?_
  -- and the layers are the same maps at `w`
  have h1 : lyr (fun ℓ => (κ ℓ).spec d) w = lyr (fun ℓ => (κ ℓ).spec d) θ.2.1 :=
    funext fun ℓ => funext fun v => (hw ℓ).out_eq (hκ ℓ) v
  show residualEval (lyr (fun ℓ => (κ ℓ).spec d) w) χ.map θ.1 θ.2.2 x = _
  rw [h1]
  rfl

/-- **Residual networks are locally identifiable:** for almost all weights `θ`, the weights near `θ`
with the function of `θ` are the images of `θ` under the named changes. -/
theorem ae_identifiable_residual (κ : Fin L → LayerKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (μ : Measure (NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᶠ θ' in 𝓝 θ,
      residualFam (fun ℓ => (κ ℓ).spec d) χ θ' = residualFam (fun ℓ => (κ ℓ).spec d) χ θ
        ↔ ResidualNamed κ χ θ θ' := by
  have han := fun ℓ => ((κ ℓ).hasSymmetries hd t (hκ ℓ)).analytic
  -- at almost all weights `E` has rank `d`, and the symmetries of every layer have their family
  have hgw : Generically fun θ : NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d) => ∀ ℓ,
      ∃ (φ : (Fin (κ ℓ).sym → ℝ) → ((κ ℓ).spec d).Wt)
        (φ' : (Fin (κ ℓ).sym → ℝ) →L[ℝ] ((κ ℓ).spec d).Wt), HasStrictFDerivAt φ φ' 0
        ∧ φ 0 = θ.2.1 ℓ ∧ Function.Injective φ' ∧ ∀ m, (κ ℓ).Inside (θ.2.1 ℓ) (φ m) :=
    Generically.all fun ℓ => ((κ ℓ).generically_exists_chart hd t (hκ ℓ)).comp_linearMap
      (LinearMap.toContinuousLinearMap
        { toFun := fun θ : NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d) => θ.2.1 ℓ,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
      fun q => ⟨(0, Pi.single (M := fun ℓ => ((κ ℓ).spec d).Wt) ℓ q, 0),
        Pi.single_eq_same (M := fun ℓ => ((κ ℓ).spec d).Wt) ℓ q⟩
  filter_upwards [functionalDimension_residual κ χ hχ hd hIn hOut t hκ μ,
    ((generically_mul_left_injective_idn hIn).and hgw).ae μ] with θ hdim hgen
  obtain ⟨hE, hw⟩ := hgen
  choose φ φ' hφ hφ0 hφinj hφin using hw
  -- the family `(E G, G⁻¹ φ_ℓ(m_ℓ) G, G⁻¹ D)` with `G = exp Y`, `Y ∈ 𝔤`
  let M := (χ.lie d) × (∀ ℓ, Fin (κ ℓ).sym → ℝ)
  let l : M →L[ℝ] Matrix d d ℝ := (χ.lie d).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  have hG := hasStrictFDerivAt_exp_idn l
  have hG0 : NormedSpace.exp (l 0) = 1 := by rw [map_zero, NormedSpace.exp_zero]
  let Φ : M → NetParams d dIn dOut (LayerWts fun ℓ => (κ ℓ).spec d) := fun m =>
    (θ.1 * NormedSpace.exp (l m),
      fun ℓ => (κ ℓ).changeBasis (NormedSpace.exp (l m)) (φ ℓ (m.2 ℓ)),
      (NormedSpace.exp (l m))⁻¹ * θ.2.2)
  have hnamed : ∀ m, ResidualNamed κ χ θ (Φ m) := fun m =>
    ⟨_, fun ℓ => φ ℓ (m.2 ℓ), passes_exp_idn χ m.1.2, fun ℓ => hφin ℓ _, rfl⟩
  -- its components are strictly differentiable
  obtain ⟨E', hE', hE'v⟩ := hasStrictFDerivAt_mulLeft_idn θ.1 hG
  obtain ⟨D', hD'⟩ := hasStrictFDerivAt_inv_mul_idn θ.2.2 hG hG0
  have hlay : ∀ ℓ, ∃ B : M →L[ℝ] ((κ ℓ).spec d).Wt,
      HasStrictFDerivAt (fun m : M => (κ ℓ).changeBasis (NormedSpace.exp (l m)) (φ ℓ (m.2 ℓ))) B 0
        ∧ ∀ v, l v = 0 → B v = φ' ℓ (v.2 ℓ) := fun ℓ => by
    let r : M →L[ℝ] (Fin (κ ℓ).sym → ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => Fin (κ ℓ).sym → ℝ) ℓ).comp
        (ContinuousLinearMap.snd ℝ _ _)
    exact hasStrictFDerivAt_changeBasis_idn (κ ℓ) hG hG0
      (HasStrictFDerivAt.comp (g := φ ℓ) (0 : M) (f := r) (hφ ℓ) r.hasStrictFDerivAt) (hφ0 ℓ)
  choose B hB hBv using hlay
  have hΦ : HasStrictFDerivAt Φ (E'.prod ((ContinuousLinearMap.pi B).prod D')) 0 :=
    hE'.prodMk ((hasStrictFDerivAt_pi.2 hB).prodMk hD')
  have hΦ0 : Φ 0 = θ := by
    refine Prod.ext ?_ (Prod.ext (funext fun ℓ => ?_) ?_)
    · show θ.1 * NormedSpace.exp (l 0) = θ.1
      rw [hG0, Matrix.mul_one]
    · show (κ ℓ).changeBasis (NormedSpace.exp (l 0)) (φ ℓ 0) = θ.2.1 ℓ
      rw [hG0, changeBasis_one_idn, hφ0]
    · show (NormedSpace.exp (l 0))⁻¹ * θ.2.2 = θ.2.2
      rw [hG0, inv_one, Matrix.one_mul]
  -- `E Y = 0` gives `Y = 0`, and then the layers give `m = 0`
  have hinj : Function.Injective (E'.prod ((ContinuousLinearMap.pi B).prod D')) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : l v = 0 := hE _ ((hE'v v).symm.trans (congrArg (fun p => p.1) hv))
    have h2 : ∀ ℓ, v.2 ℓ = 0 := fun ℓ => (map_eq_zero_iff (φ' ℓ) (hφinj ℓ)).1
      ((hBv ℓ v h1).symm.trans (congrArg (fun p => p.2.1 ℓ) hv))
    exact Prod.ext (Subtype.ext h1) (funext h2)
  -- the number of its parameters is that of the network minus the functional dimension
  have hfin : Module.finrank ℝ M = χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym := by
    rw [Module.finrank_prod, HiddenNorm.finrank_lie, Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun]
  -- "So no other weights near `θ` have the same function"
  have h := exists_mem_orbit_of_fam_eq (analyticOnNhd_residualFam han hχ) hΦ hΦ0 hinj
    (Eventually.of_forall fun m => (hnamed m).residualFam_eq hκ) (by rw [hfin, hdim]) univ_mem
  filter_upwards [h] with θ' hθ'
  refine ⟨fun hF => ?_, fun hN => hN.residualFam_eq hκ⟩
  obtain ⟨m, -, rfl⟩ := hθ' hF
  exact hnamed m

/-! ### The dense network under the named changes -/

omit [Fintype T] [DecidableEq T] [Fintype dOut] in
/-- **The dense network with a change of basis and with rescaled connections:** the connections are
`C'_kj = λ_j C_kj / λ'_k`, and the new layers and normalizations undo the rescaling of what they
read. Then the output `o_j` is replaced by `λ_j⁻¹ o_j G`, a row reads `λ'_k⁻¹ r_k G` instead of
`r_k`, and the function is the same. -/
private theorem denseEval_named_idn {Lyr Lyr' : Fin L → Matrix T d ℝ → Matrix T d ℝ}
    {χ : Fin (L + 1) → Matrix T d ℝ → Matrix T d ℝ} {C C' : Matrix (Fin (L + 1)) (Fin (L + 1)) ℝ}
    {lam lam' : Fin (L + 1) → ℝ} {G : Matrix d d ℝ} (hG : IsUnit G.det) (hlam : ∀ j, lam j ≠ 0)
    (hlam' : ∀ k, lam' k ≠ 0)
    (hL : ∀ ℓ v, Lyr' ℓ ((lam' ℓ.castSucc)⁻¹ • (v * G)) = (lam ℓ.succ)⁻¹ • (Lyr ℓ v * G))
    (hχ : ∀ k h, χ k ((lam' k)⁻¹ • (h * G)) = (lam' k)⁻¹ • (χ k h * G))
    (hC : ∀ k j, j ≤ k → C' k j = lam j * C k j / lam' k)
    (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) (x : Matrix T dIn ℝ) :
    denseEval Lyr' χ C' ((lam 0)⁻¹ • (E * G)) (lam' (Fin.last L) • (G⁻¹ * D)) x
      = denseEval Lyr χ C E D x := by
  -- what a row reads
  have hread : ∀ (o : Fin (L + 1) → Matrix T d ℝ) k,
      connRead C' (fun j => (lam j)⁻¹ • (o j * G)) k = (lam' k)⁻¹ • (connRead C o k * G) := by
    intro o k
    unfold connRead
    rw [Matrix.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hC k j (Finset.mem_filter.1 hj).2, Matrix.smul_mul, smul_smul, smul_smul]
    congr 1
    have := hlam j
    field_simp
  -- the outputs, layer by layer
  have hout : ∀ ℓ, denseOut Lyr' χ C' ((lam 0)⁻¹ • (x * E * G)) ℓ
      = fun j => (lam j)⁻¹ • (denseOut Lyr χ C (x * E) ℓ j * G) := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      funext j
      rw [denseOut_zero_dns, denseOut_zero_dns]
      rcases eq_or_ne j 0 with rfl | hj
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact ((congrArg _ (Matrix.zero_mul G)).trans (smul_zero _)).symm
    | succ ℓ ih =>
      funext j
      rw [denseOut_succ_dns, denseOut_succ_dns, ih, hread, hχ, hL]
      rcases eq_or_ne j ℓ.succ with rfl | hj
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  have hu : x * ((lam 0)⁻¹ • (E * G)) = (lam 0)⁻¹ • (x * E * G) := by
    rw [Matrix.mul_smul, Matrix.mul_assoc]
  unfold denseEval
  rw [hu, hout, hread, hχ, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ (hlam' _), one_smul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left G D hG]

/-- The entries of a family in the places `j ≤ k`. -/
private theorem connExtend_apply_idn (C : ConnIdx L → ℝ) {k j : Fin (L + 1)} (h : j ≤ k) :
    connExtend C k j = C ⟨(k, j), h⟩ := by
  rw [connExtend, Matrix.of_apply, dite_eq_left h]

omit [DecidableEq T] [Fintype dOut] in
/-- **The named changes preserve the function of the dense network.** -/
private theorem denseFam_named_idn {κ : Fin L → LayerKind T} {χ : HiddenNorm L} {t : T}
    (hκ : ∀ ℓ, (κ ℓ).Scope d t) {G : Matrix d d ℝ} (hG : χ.Passes G)
    (E : Matrix dIn d ℝ) (D : Matrix d dOut ℝ) {w₀ w : LayerWts fun ℓ => (κ ℓ).spec d}
    (hw : ∀ ℓ, (κ ℓ).Inside (w₀ ℓ) (w ℓ)) {lam lam' : Fin (L + 1) → ℝ} (hlam : ∀ j, lam j ≠ 0)
    (hlam' : ∀ k, lam' k ≠ 0) (hN : χ ≠ .none → ∀ k, lam' k = 1) {C C' : ConnIdx L → ℝ}
    (hC : ∀ q : ConnIdx L, C' q = lam q.1.2 * C q / lam' q.1.1) (x : Matrix T dIn ℝ) :
    denseFam (fun ℓ => (κ ℓ).spec d) χ (((lam 0)⁻¹ • (E * G),
        (fun ℓ => (κ ℓ).changeBasis G ((κ ℓ).rescale (lam' ℓ.castSucc) (lam ℓ.succ)⁻¹ (w ℓ)), C'),
        lam' (Fin.last L) • (G⁻¹ * D)) :
          NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (ConnIdx L → ℝ))) x
      = denseFam (fun ℓ => (κ ℓ).spec d) χ ((E, (w₀, C), D) :
          NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (ConnIdx L → ℝ))) x := by
  have hdet : IsUnit G.det := (hG.get 0).isUnit_det
  refine denseEval_named_idn hdet hlam hlam' (fun ℓ v => ?_) (fun k h => ?_) (fun k j hj => ?_)
    E D x
  · -- the layer `ℓ` in the new basis, with its reads and its write rescaled
    show ((κ ℓ).spec d).out ((κ ℓ).changeBasis G _) ((lam' ℓ.castSucc)⁻¹ • (v * G))
      = (lam ℓ.succ)⁻¹ • (((κ ℓ).spec d).out (w₀ ℓ) v * G)
    rw [← Matrix.smul_mul, (κ ℓ).out_changeBasis hdet, LayerKind.out_rescale (hlam' _), smul_smul,
      mul_inv_cancel₀ (hlam' _), one_smul, (hw ℓ).out_eq (hκ ℓ), Matrix.smul_mul]
  · -- the normalization: none, or no rescaling of the rows
    by_cases h0 : χ = .none
    · subst h0
      rfl
    · rw [hN h0, inv_one, one_smul, one_smul]
      exact Normalization.map_mul (hG.get k) h
  · show connExtend C' k j = lam j * connExtend C k j / lam' k
    rw [connExtend_apply_idn C hj, connExtend_apply_idn C' hj]
    exact hC _

/-! ### Connections with `C = (1, …, 1)` -/

/-- **Static connections with `C_kj = 1` for all `j < k`:** only the first stream is read, mixed
and written: `a_ℓ = e₁^⊤`, `A_ℓ = e₁ e₁^⊤`, `b_ℓ = e₁`. There is at least one layer, so the readout
reads the embedding only through a mixing matrix. -/
private theorem exists_staticConnFamily_one_idn (hn : 0 < n) (hL : 0 < L) :
    ∃ c : StaticConn n L, staticConnFamily c = 1 := by
  let e : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  let A : Fin L → Matrix (Fin n) (Fin n) ℝ := fun _ => Matrix.vecMulVec e e
  have he1 : e ⬝ᵥ (1 : Fin n → ℝ) = 1 := by
    rw [single_dotProduct, Pi.one_apply, one_mul]
  have h1e : (1 : Fin n → ℝ) ⬝ᵥ e = 1 := by rw [dotProduct_comm, he1]
  have hee : e ⬝ᵥ e = 1 := by
    rw [single_dotProduct, one_mul]
    exact Pi.single_eq_same (M := fun _ : Fin n => ℝ) _ _
  -- a write column is `𝟏` or `e₁`
  have hb : ∀ j, e ⬝ᵥ writeCols (fun _ : Fin L => e) j = 1 := by
    intro j
    refine Fin.cases ?_ (fun ℓ => ?_) j
    · rw [writeCols, Fin.cons_zero, he1]
    · rw [writeCols, Fin.cons_succ, hee]
  -- the factor of a layer
  have hA : ∀ (ℓ : Fin L) (y : Fin n → ℝ), e ⬝ᵥ y = 1 → A ℓ *ᵥ y = e := by
    intro ℓ y hy
    rw [Matrix.vecMulVec_mulVec, hy, MulOpposite.op_one, one_smul]
  -- after a layer the weights are `e₁`, and always their first entry is `1`
  have hsucc : ∀ (ℓ : Fin L), (∀ j, j ≤ ℓ.castSucc →
      e ⬝ᵥ (mixing A j ℓ.castSucc *ᵥ writeCols (fun _ : Fin L => e) j) = 1) →
      ∀ j, j ≤ ℓ.succ → mixing A j ℓ.succ *ᵥ writeCols (fun _ : Fin L => e) j = e := by
    intro ℓ ih j hj
    by_cases h : j ≤ ℓ.castSucc
    · have h1 : mixing A j ℓ.succ = A ℓ * mixing A j ℓ.castSucc := by
        simp only [mixing, Fin.induction_succ, ite_eq_left h]
      rw [h1, ← Matrix.mulVec_mulVec, hA ℓ _ (ih j h)]
    · have h1 : mixing A j ℓ.succ = 1 := by
        simp only [mixing, Fin.induction_succ, ite_eq_right h]
      have h2 : j = ℓ.succ := le_antisymm hj (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h))
      rw [h1, Matrix.one_mulVec, h2, writeCols, Fin.cons_succ]
  have hfirst : ∀ (k j : Fin (L + 1)), j ≤ k →
      e ⬝ᵥ (mixing A j k *ᵥ writeCols (fun _ : Fin L => e) j) = 1 := by
    intro k
    induction k using Fin.induction with
    | zero =>
      intro j _
      have h1 : mixing A j 0 = 1 := rfl
      rw [h1, Matrix.one_mulVec, hb]
    | succ ℓ ih =>
      intro j hj
      rw [hsucc ℓ ih j hj, hee]
  refine ⟨(fun _ => e, A, fun _ => e), funext fun q => ?_⟩
  obtain ⟨⟨k, j⟩, hq⟩ := q
  have hq' : j ≤ k := hq
  show readRows (fun _ : Fin L => e) k ⬝ᵥ (mixing A j k *ᵥ writeCols (fun _ : Fin L => e) j) = 1
  clear hq
  revert hq'
  refine Fin.lastCases (fun hq' => ?_) (fun ℓ hq' => ?_) k
  · -- the readout reads the sum of the streams, after at least one layer
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [readRows, Fin.snoc_last]
    rw [← Fin.succ_last] at hq' ⊢
    rw [hsucc _ (hfirst _) j hq', h1e]
  · rw [readRows, Fin.snoc_castSucc, hfirst _ j hq']

/-! ### The flat directions at generic points of a family of parameters -/

/-- **The largest rank of an analytic family of linear maps is the generic one:** the rank of `J x`
at generic `x` is at least the rank of `J x₀`. -/
private theorem generically_finrank_range_ge_idn {X E F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J : X → E →L[ℝ] F}
    (hJ : AnalyticOnNhd ℝ J Set.univ) (x₀ : X) :
    Generically fun x => Module.finrank ℝ (LinearMap.range (J x₀).toLinearMap)
      ≤ Module.finrank ℝ (LinearMap.range (J x).toLinearMap) := by
  -- a complement `C` of the kernel of `J x₀`, on which `J x₀` has a left inverse `K`
  obtain ⟨C, hC⟩ := (LinearMap.ker (J x₀).toLinearMap).exists_isCompl
  have hinj₀ : LinearMap.ker ((J x₀ : E →ₗ[ℝ] F) ∘ₗ C.subtype) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    exact Subtype.ext (Submodule.disjoint_def.1 hC.disjoint _ hv v.2)
  obtain ⟨K, hK⟩ := ((J x₀ : E →ₗ[ℝ] F) ∘ₗ C.subtype).exists_leftInverse_of_injective hinj₀
  -- the determinant of `K ∘ J x` on `C` is analytic in `x` and `1` at `x₀`
  let b := Module.finBasis ℝ C
  let Ψ : (E →L[ℝ] F) →ₗ[ℝ]
      Matrix (Fin (Module.finrank ℝ C)) (Fin (Module.finrank ℝ C)) ℝ :=
    (LinearMap.toMatrix b b).toLinearMap ∘ₗ (LinearMap.llcomp ℝ C F C K) ∘ₗ
      (LinearMap.lcomp ℝ F C.subtype) ∘ₗ (ContinuousLinearMap.coeLM ℝ)
  have hΨ : ∀ x, Ψ (J x) = LinearMap.toMatrix b b (K ∘ₗ ((J x : E →ₗ[ℝ] F) ∘ₗ C.subtype)) :=
    fun x => rfl
  have hentry : ∀ i j, AnalyticOnNhd ℝ (fun x => Ψ (J x) i j) Set.univ := fun i j =>
    ((LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap ℝ ℝ i j) ∘ₗ Ψ)).analyticOnNhd
      _).comp hJ (Set.mapsTo_univ _ _)
  refine ⟨fun x => (Ψ (J x)).det, ?_, ⟨x₀, ?_⟩, fun x hx => ?_⟩
  · simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => hentry (σ i) i)
  · dsimp only
    rw [hΨ, hK, LinearMap.toMatrix_id, Matrix.det_one]
    exact one_ne_zero
  · -- where it does not vanish, `J x` is injective on `C`
    have hdet : LinearMap.det (K ∘ₗ ((J x : E →ₗ[ℝ] F) ∘ₗ C.subtype)) ≠ 0 := by
      rw [← LinearMap.det_toMatrix b]
      exact hx
    have hinj := ((Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))).1
    rw [LinearMap.coe_comp] at hinj
    have hinj' : Function.Injective ((J x : E →ₗ[ℝ] F) ∘ₗ C.subtype) := hinj.of_comp
    -- so its rank is at least the dimension of `C`, the rank of `J x₀`
    have h1 : Module.finrank ℝ C ≤ Module.finrank ℝ (LinearMap.range (J x).toLinearMap) := by
      rw [← LinearMap.finrank_range_of_inj hinj']
      exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    have h2 := Submodule.finrank_add_eq_of_isCompl hC
    have h3 := LinearMap.finrank_range_add_finrank_ker (J x₀).toLinearMap
    omega

omit [DecidableEq T] [Fintype dIn] in
/-- **The least number of flat directions along a family `ι` of parameters is the generic one:** if
`ι` is analytic, then at generic `x` the flat directions at `ι x` form a space of at most the
dimension at `ι x₀`. -/
private theorem generically_finrank_flatOf_le_idn {X P : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {F : P → Matrix T dIn ℝ → Matrix T dOut ℝ}
    (hF : ∀ x, AnalyticOnNhd ℝ (fun q => F q x) Set.univ) {ι : X → P}
    (hι : AnalyticOnNhd ℝ ι Set.univ) (x₀ : X) :
    Generically fun x =>
      Module.finrank ℝ (flatOf F (ι x)) ≤ Module.finrank ℝ (flatOf F (ι x₀)) := by
  -- the ranks in the definition of the functional dimension are bounded
  have hb : ∀ p, BddAbove {r : ℕ | ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      r = Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) p).toLinearMap)} := by
    intro p
    refine ⟨Module.finrank ℝ P, ?_⟩
    rintro _ ⟨n, X, rfl⟩
    exact LinearMap.finrank_range_le _
  -- a batch `Y` on which the rank at `ι x₀` is the functional dimension
  obtain ⟨n, Y, hY⟩ : ∃ (n : ℕ) (Y : Fin n → Matrix T dIn ℝ), Skips.funDimOf F (ι x₀)
      = Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun q : P => fun i : Fin n => F q (Y i)) (ι x₀)).toLinearMap) :=
    Nat.sSup_mem (s := {r : ℕ | ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ),
      r = Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun q : P => fun i : Fin n => F q (X i)) (ι x₀)).toLinearMap)})
      ⟨_, 0, fun i => i.elim0, rfl⟩ (hb _)
  -- the Jacobian on this batch at `ι x` is analytic in `x`, so its rank is generically no smaller
  have hG : AnalyticOnNhd ℝ (fun q : P => fun i : Fin n => F q (Y i)) Set.univ :=
    fun q hq => AnalyticAt.pi fun i => hF (Y i) q hq
  have h0 := generically_finrank_range_ge_idn (hG.fderiv.comp hι (Set.mapsTo_univ _ _)) x₀
  refine h0.mono fun x hx => ?_
  have h1 : Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun q : P => fun i : Fin n => F q (Y i)) (ι x)).toLinearMap)
        ≤ Skips.funDimOf F (ι x) := le_csSup (hb _) ⟨n, Y, rfl⟩
  have h2 : Skips.funDimOf F (ι x₀) ≤ Skips.funDimOf F (ι x) := by
    rw [hY]
    exact le_trans hx h1
  have h3 := funDimOf_add_finrank_flatOf F (ι x) fun y =>
    (hF y _ (Set.mem_univ _)).differentiableAt
  have h4 := funDimOf_add_finrank_flatOf F (ι x₀) fun y =>
    (hF y _ (Set.mem_univ _)).differentiableAt
  omega

/-! ### The rescalings near the identity -/

/-- The exponential of a linear function `l` with values in `ℝ`: the derivative at `0` is `l`. -/
private theorem hasStrictFDerivAt_rexp_idn {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (l : X →L[ℝ] ℝ) : HasStrictFDerivAt (fun m => Real.exp (l m)) l 0 := by
  refine l.hasStrictFDerivAt.exp.congr_fderiv ?_
  rw [map_zero, Real.exp_zero, one_smul]

/-- **The rates of the rows** that are left when the readout row stays: `L` of them without
normalization, none under RMSNorm. -/
private theorem exists_rowRates_idn (χ : HiddenNorm L) :
    ∃ (m : ℕ) (i : (Fin m → ℝ) →ₗ[ℝ] (Fin (L + 1) → ℝ)), Function.Injective i
      ∧ (∀ s, i s (Fin.last L) = 0) ∧ (χ ≠ .none → ∀ s, i s = 0) ∧ L + 1 + m = connRho χ := by
  cases χ with
  | none =>
    refine ⟨L, LinearMap.pi (Fin.lastCases 0 fun ℓ => LinearMap.proj ℓ), fun s s' h =>
      funext fun ℓ => ?_, fun s => ?_, fun h => absurd rfl h, ?_⟩
    · have h1 := congrFun h ℓ.castSucc
      simpa only [LinearMap.pi_apply, Fin.lastCases_castSucc, LinearMap.proj_apply] using h1
    · simp only [LinearMap.pi_apply, Fin.lastCases_last, LinearMap.zero_apply]
    · rw [connRho]
      ring
  | rms ε =>
    exact ⟨0, 0, fun _ _ _ => Subsingleton.elim _ _, fun _ => rfl, fun _ _ => rfl, rfl⟩

/-- The dense network of a network with static hyper-connections: the same weights, and the
connections (13). -/
private def toDense_idn (κ : Fin L → LayerKind T)
    (θ : NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L)) :
    NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (ConnIdx L → ℝ)) :=
  (θ.1, (θ.2.1.1, staticConnFamily θ.2.1.2), θ.2.2)

omit [DecidableEq T] [DecidableEq d] in
/-- Its parameters are analytic functions of those of the network. -/
private theorem analyticOnNhd_toDense_idn (κ : Fin L → LayerKind T) :
    AnalyticOnNhd ℝ (toDense_idn (d := d) (dIn := dIn) (dOut := dOut) (n := n) κ) Set.univ :=
  analyticOnNhd_netE.prod (((analyticOnNhd_fst.comp analyticOnNhd_netMid (Set.mapsTo_univ _ _)).prod
    (analyticOnNhd_staticConnFamily.comp
      (analyticOnNhd_snd.comp analyticOnNhd_netMid (Set.mapsTo_univ _ _))
      (Set.mapsTo_univ _ _))).prod analyticOnNhd_netD)

/-- **The dense network is locally identifiable** at a point where `E Y = 0` only for `Y = 0`, no
`C_kj` vanishes, the symmetries of every layer have their family `φ_ℓ`, and the flat directions form
a space of dimension at most `dim 𝔤 + layer symmetries + ϱ`: the weights near `θ` with the function
of `θ` are images of `θ` under the named changes. -/
private theorem eventually_dense_named_idn {κ : Fin L → LayerKind T} {χ : HiddenNorm L}
    (hχ : χ.Pos) (hd : 2 ≤ Fintype.card d) {t : T} (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (θ : NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (ConnIdx L → ℝ)))
    (hE : ∀ Y : Matrix d d ℝ, θ.1 * Y = 0 → Y = 0) (hC : ∀ q, θ.2.1.2 q ≠ 0)
    (hw : ∀ ℓ, ∃ (φ : (Fin (κ ℓ).sym → ℝ) → ((κ ℓ).spec d).Wt)
        (φ' : (Fin (κ ℓ).sym → ℝ) →L[ℝ] ((κ ℓ).spec d).Wt), HasStrictFDerivAt φ φ' 0
        ∧ φ 0 = θ.2.1.1 ℓ ∧ Function.Injective φ' ∧ ∀ m, (κ ℓ).Inside (θ.2.1.1 ℓ) (φ m))
    (hflat : Module.finrank ℝ (flatOf (denseFam (fun ℓ => (κ ℓ).spec d) χ) θ)
      ≤ χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym + connRho χ) :
    ∀ᶠ θ' in 𝓝 θ, denseFam (fun ℓ => (κ ℓ).spec d) χ θ' = denseFam (fun ℓ => (κ ℓ).spec d) χ θ →
      ∃ (G : Matrix d d ℝ) (w : LayerWts fun ℓ => (κ ℓ).spec d) (lam lam' : Fin (L + 1) → ℝ),
        χ.Passes G ∧ (∀ ℓ, (κ ℓ).Inside (θ.2.1.1 ℓ) (w ℓ)) ∧ (∀ j, lam j ≠ 0)
          ∧ (∀ k, lam' k ≠ 0) ∧ (χ ≠ .none → ∀ k, lam' k = 1)
          ∧ θ' = ((lam 0)⁻¹ • (θ.1 * G), (fun ℓ =>
              (κ ℓ).changeBasis G ((κ ℓ).rescale (lam' ℓ.castSucc) (lam ℓ.succ)⁻¹ (w ℓ)),
              fun q => lam q.1.2 * θ.2.1.2 q / lam' q.1.1),
            lam' (Fin.last L) • (G⁻¹ * θ.2.2)) := by
  have han := fun ℓ => ((κ ℓ).hasSymmetries hd t (hκ ℓ)).analytic
  choose φ φ' hφ hφ0 hφinj hφin using hw
  obtain ⟨m₂, i₂, hi₂, hlast, hN, hm₂⟩ := exists_rowRates_idn χ
  -- the parameters: `Y ∈ 𝔤`, those of the layers, `λ_j = exp x_j` and `λ'_k = exp y_k` with
  -- `y_{L+1} = 0`, as the rescaling with all `λ_j = λ'_k` equal is a change of basis
  let M := (χ.lie d) × (∀ ℓ, Fin (κ ℓ).sym → ℝ) × (Fin (L + 1) → ℝ) × (Fin m₂ → ℝ)
  let l : M →L[ℝ] Matrix d d ℝ := (χ.lie d).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let r : ∀ ℓ, M →L[ℝ] (Fin (κ ℓ).sym → ℝ) := fun ℓ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => Fin (κ ℓ).sym → ℝ) ℓ).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let lx : Fin (L + 1) → M →L[ℝ] ℝ := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (L + 1) => ℝ) j).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _)))
  let ly : Fin (L + 1) → M →L[ℝ] ℝ := fun k =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (L + 1) => ℝ) k).comp
      (LinearMap.toContinuousLinearMap i₂)).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
          (ContinuousLinearMap.snd ℝ _ _)))
  have hG := hasStrictFDerivAt_exp_idn l
  have hG0 : NormedSpace.exp (l 0) = 1 := by rw [map_zero, NormedSpace.exp_zero]
  have hx := fun j => hasStrictFDerivAt_rexp_idn (lx j)
  have hy := fun k => hasStrictFDerivAt_rexp_idn (ly k)
  have hxi : ∀ j, HasStrictFDerivAt (fun m => (Real.exp (lx j m))⁻¹) (-lx j) 0 := fun j => by
    simp only [← Real.exp_neg]
    exact hasStrictFDerivAt_rexp_idn (-lx j)
  have hx0 : ∀ j, Real.exp (lx j 0) = 1 := fun j => by rw [map_zero, Real.exp_zero]
  have hy0 : ∀ k, Real.exp (ly k 0) = 1 := fun k => by rw [map_zero, Real.exp_zero]
  let Φ : M → NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (ConnIdx L → ℝ)) := fun m =>
    ((Real.exp (lx 0 m))⁻¹ • (θ.1 * NormedSpace.exp (l m)),
      (fun ℓ => (κ ℓ).changeBasis (NormedSpace.exp (l m)) ((κ ℓ).rescale
          (Real.exp (ly ℓ.castSucc m)) (Real.exp (lx ℓ.succ m))⁻¹ (φ ℓ (r ℓ m))),
        fun q => Real.exp (lx q.1.2 m) * θ.2.1.2 q / Real.exp (ly q.1.1 m)),
      Real.exp (ly (Fin.last L) m) • ((NormedSpace.exp (l m))⁻¹ * θ.2.2))
  have hN' : χ ≠ .none → ∀ m k, Real.exp (ly k m) = 1 := fun h m k => by
    have h1 : ly k m = 0 := congrFun (hN h m.2.2.2) k
    rw [h1, Real.exp_zero]
  -- its components are strictly differentiable
  obtain ⟨E', hE', hE'v⟩ := hasStrictFDerivAt_mulLeft_idn θ.1 hG
  obtain ⟨D', hD'⟩ := hasStrictFDerivAt_inv_mul_idn θ.2.2 hG hG0
  have hE'' := (hxi 0).smul hE'
  have hD'' := (hy (Fin.last L)).smul hD'
  have hlay : ∀ ℓ, ∃ B : M →L[ℝ] ((κ ℓ).spec d).Wt, HasStrictFDerivAt
      (fun m : M => (κ ℓ).changeBasis (NormedSpace.exp (l m)) ((κ ℓ).rescale
        (Real.exp (ly ℓ.castSucc m)) (Real.exp (lx ℓ.succ m))⁻¹ (φ ℓ (r ℓ m)))) B 0
        ∧ ∀ v, l v = 0 → ly ℓ.castSucc v = 0 → (-lx ℓ.succ) v = 0 → B v = φ' ℓ (r ℓ v) :=
    fun ℓ => hasStrictFDerivAt_rescale_idn (κ ℓ) hG hG0 (hy _) (hy0 _) (hxi _)
      (by rw [hx0, inv_one])
      (HasStrictFDerivAt.comp (g := φ ℓ) (0 : M) (f := r ℓ) (hφ ℓ) (r ℓ).hasStrictFDerivAt) (hφ0 ℓ)
  choose B hB hBv using hlay
  have hconn : ∀ q : ConnIdx L, HasStrictFDerivAt
      (fun m => Real.exp (lx q.1.2 m) * θ.2.1.2 q / Real.exp (ly q.1.1 m))
      (θ.2.1.2 q • (lx q.1.2 - ly q.1.1)) 0 := fun q => by
    have h1 := (hasStrictFDerivAt_rexp_idn (lx q.1.2 - ly q.1.1)).mul_const (θ.2.1.2 q)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun m => ?_)
    show Real.exp (lx q.1.2 m - ly q.1.1 m) * θ.2.1.2 q = _
    rw [Real.exp_sub, div_mul_eq_mul_div]
  -- and `m` is `0` if they do not move
  obtain ⟨Φ', hΦ, hker⟩ : ∃ Φ' : M →L[ℝ]
      NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (ConnIdx L → ℝ)),
      HasStrictFDerivAt Φ Φ' 0 ∧ ∀ v, Φ' v = 0 → v = 0 := by
    refine ⟨_, hE''.prodMk (((hasStrictFDerivAt_pi.2 hB).prodMk
      (hasStrictFDerivAt_pi.2 hconn)).prodMk hD''), fun v hv => ?_⟩
    -- "if no `C_kj` vanishes": `Ċ = 0` gives `x_j = y_k` for all `j ≤ k`
    have h1 : ∀ q : ConnIdx L, lx q.1.2 v = ly q.1.1 v := fun q => by
      have h2 : θ.2.1.2 q * (lx q.1.2 v - ly q.1.1 v) = 0 := congrArg (fun p => p.2.1.2 q) hv
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (hC q))
    -- so all of them are `y_{L+1} = 0`
    have hxv : ∀ j, lx j v = 0 := fun j =>
      (h1 ⟨(Fin.last L, j), Fin.le_last j⟩).trans (hlast v.2.2.2)
    have hyv : ∀ k, ly k v = 0 := fun k => (h1 ⟨(k, 0), Fin.zero_le k⟩).symm.trans (hxv 0)
    -- then `Ė = E Y = 0` gives `Y = 0`
    have hlv : l v = 0 := by
      refine hE _ ?_
      have h2 : (Real.exp (lx 0 0))⁻¹ • E' v + (-lx 0 v) • (θ.1 * NormedSpace.exp (l 0)) = 0 :=
        congrArg (fun p => p.1) hv
      rwa [hx0, hxv, neg_zero, zero_smul, add_zero, inv_one, one_smul, hE'v] at h2
    -- and the layers give the rest
    have hrv : ∀ ℓ, r ℓ v = 0 := fun ℓ => (map_eq_zero_iff (φ' ℓ) (hφinj ℓ)).1
      ((hBv ℓ v hlv (hyv _) (neg_eq_zero.2 (hxv _))).symm.trans
        (congrArg (fun p => p.2.1.1 ℓ) hv))
    have hsv : i₂ v.2.2.2 = 0 := funext hyv
    exact Prod.ext (Subtype.ext hlv) (Prod.ext (funext hrv) (Prod.ext (funext hxv)
      ((map_eq_zero_iff i₂ hi₂).1 hsv)))
  have hΦ0 : Φ 0 = θ := by
    refine Prod.ext ?_ (Prod.ext (Prod.ext (funext fun ℓ => ?_) (funext fun q => ?_)) ?_)
    · show (Real.exp (lx 0 0))⁻¹ • (θ.1 * NormedSpace.exp (l 0)) = θ.1
      rw [hG0, hx0, Matrix.mul_one, inv_one, one_smul]
    · show (κ ℓ).changeBasis (NormedSpace.exp (l 0)) ((κ ℓ).rescale
          (Real.exp (ly ℓ.castSucc 0)) (Real.exp (lx ℓ.succ 0))⁻¹ (φ ℓ 0)) = θ.2.1.1 ℓ
      rw [hG0, hy0, hx0, changeBasis_one_idn, hφ0, LayerKind.rescale, inv_one, one_smul,
        changeBasis_one_idn, one_smul]
    · show Real.exp (lx q.1.2 0) * θ.2.1.2 q / Real.exp (ly q.1.1 0) = θ.2.1.2 q
      rw [hx0, hy0, one_mul, div_one]
    · show Real.exp (ly (Fin.last L) 0) • ((NormedSpace.exp (l 0))⁻¹ * θ.2.2) = θ.2.2
      rw [hG0, hy0, inv_one, Matrix.one_mul, one_smul]
  -- the number of its parameters
  have hfin : Module.finrank ℝ M = χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym + connRho χ := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, HiddenNorm.finrank_lie,
      Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun]
    omega
  have hF := analyticOnNhd_denseFam (dIn := dIn) (dOut := dOut) han hχ
  have hdim := funDimOf_add_finrank_flatOf (denseFam (fun ℓ => (κ ℓ).spec d) χ) θ fun x =>
    (hF x θ (Set.mem_univ _)).differentiableAt
  -- "So no other weights near `θ` have the same function"
  have h := exists_mem_orbit_of_finrank_le hF hΦ hΦ0 ((injective_iff_map_eq_zero Φ').2 hker)
    (Eventually.of_forall fun m => funext fun x =>
      denseFam_named_idn hκ (passes_exp_idn χ m.1.2) θ.1 θ.2.2 (fun ℓ => hφin ℓ (r ℓ m))
        (lam := fun j => Real.exp (lx j m)) (lam' := fun k => Real.exp (ly k m))
        (fun j => (Real.exp_pos _).ne') (fun k => (Real.exp_pos _).ne') (fun h => hN' h m)
        (fun q => rfl) x) (by omega) univ_mem
  filter_upwards [h] with θ' hθ' hFθ'
  obtain ⟨m, -, rfl⟩ := hθ' hFθ'
  exact ⟨NormedSpace.exp (l m), fun ℓ => φ ℓ (r ℓ m), fun j => Real.exp (lx j m),
    fun k => Real.exp (ly k m), passes_exp_idn χ m.1.2, fun ℓ => hφin ℓ _,
    fun j => (Real.exp_pos _).ne', fun k => (Real.exp_pos _).ne', fun h => hN' h m, rfl⟩

/-! ### Static hyper-connections -/

/-- **The named changes of the weights with static hyper-connections:** symmetries inside the
layers, which turn the weights of the layer `ℓ` into `w ℓ`; a change of basis (2) with a matrix `G`;
the rescalings of the connection numbers, "`C_kj ↦ λ_j C_kj`, `E ↦ E/λ_0`,
`W_write^j ↦ W_write^j/λ_j`" and, without normalization, "`C_kj ↦ C_kj/λ'_k`,
`W_read^k ↦ λ'_k W_read^k`, `D ↦ λ'_{L+1} D`"; and any connections whose numbers (13) are the
rescaled ones. Here `lam j` is `λ_j` and `lam' k` is `λ'_{k+1}`. -/
def StaticNamed (κ : Fin L → LayerKind T) (χ : HiddenNorm L)
    (θ θ' : NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L)) : Prop :=
  ∃ (G : Matrix d d ℝ) (w : LayerWts fun ℓ => (κ ℓ).spec d) (lam lam' : Fin (L + 1) → ℝ)
    (c : StaticConn n L), χ.Passes G ∧ (∀ ℓ, (κ ℓ).Inside (θ.2.1.1 ℓ) (w ℓ))
      ∧ (∀ j, lam j ≠ 0) ∧ (∀ k, lam' k ≠ 0) ∧ (χ ≠ .none → ∀ k, lam' k = 1)
      ∧ (∀ q : ConnIdx L, staticConnFamily c q
          = lam q.1.2 * staticConnFamily θ.2.1.2 q / lam' q.1.1)
      ∧ θ' = ((lam 0)⁻¹ • (θ.1 * G),
          (fun ℓ => (κ ℓ).changeBasis G ((κ ℓ).rescale (lam' ℓ.castSucc) (lam ℓ.succ)⁻¹ (w ℓ)), c),
          lam' (Fin.last L) • (G⁻¹ * θ.2.2))

omit [DecidableEq T] [Fintype dOut] in
/-- The named changes preserve the function. -/
theorem StaticNamed.staticFam_eq {κ : Fin L → LayerKind T} {χ : HiddenNorm L} {t : T}
    (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    {θ θ' : NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L)}
    (h : StaticNamed κ χ θ θ') :
    staticFam (fun ℓ => (κ ℓ).spec d) χ n θ' = staticFam (fun ℓ => (κ ℓ).spec d) χ n θ := by
  obtain ⟨G, w, lam, lam', c, hG, hw, hlam, hlam', hN, hC, rfl⟩ := h
  funext x
  -- both networks are dense networks, with the connections `C` and with the rescaled ones
  exact (staticFam_eq_denseFam _ χ _ x).trans
    ((denseFam_named_idn hκ hG θ.1 θ.2.2 hw hlam hlam' hN hC x).trans
      (staticFam_eq_denseFam _ χ θ x).symm)

/-- **Networks with static hyper-connections are locally identifiable:** for almost all weights `θ`,
the weights near `θ` with the function of `θ` are the images of `θ` under the named changes. -/
theorem ae_identifiable_static (κ : Fin L → LayerKind T) (χ : HiddenNorm L) (hχ : χ.Pos)
    (hd : 2 ≤ Fintype.card d) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut) (t : T) (hκ : ∀ ℓ, (κ ℓ).Scope d t)
    (hn : 0 < n) (hL : 0 < L)
    (μ : Measure (NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L)))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᶠ θ' in 𝓝 θ,
      staticFam (fun ℓ => (κ ℓ).spec d) χ n θ' = staticFam (fun ℓ => (κ ℓ).spec d) χ n θ
        ↔ StaticNamed κ χ θ θ' := by
  have han := fun ℓ => ((κ ℓ).hasSymmetries hd t (hκ ℓ)).analytic
  have hι := analyticOnNhd_toDense_idn (d := d) (dIn := dIn) (dOut := dOut) (n := n) κ
  -- Lemma 12 at connections with `C = (1, …, 1)`, and so at almost all weights
  obtain ⟨c₁, hc₁⟩ := exists_staticConnFamily_one_idn hn hL
  obtain ⟨θ₀, hθ₀⟩ := exists_flat_dense_le (dIn := dIn) (dOut := dOut) κ χ hχ hd hIn hOut t hκ
  have hflat : Generically fun θ :
      NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L) =>
      Module.finrank ℝ (flatOf (denseFam (fun ℓ => (κ ℓ).spec d) χ) (toDense_idn κ θ))
        ≤ χ.dim (Fintype.card d) + ∑ ℓ, (κ ℓ).sym + connRho χ := by
    have h1 : Module.finrank ℝ (flatOf (denseFam (fun ℓ => (κ ℓ).spec d) χ)
        (toDense_idn κ (θ₀.1, (θ₀.2.1, c₁), θ₀.2.2))) = _ :=
      congrArg (fun C : ConnIdx L → ℝ => Module.finrank ℝ
        (flatOf (denseFam (fun ℓ => (κ ℓ).spec d) χ) ((θ₀.1, (θ₀.2.1, C), θ₀.2.2) :
          NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × (ConnIdx L → ℝ))))) hc₁
    exact (generically_finrank_flatOf_le_idn (analyticOnNhd_denseFam han hχ) hι
      (θ₀.1, (θ₀.2.1, c₁), θ₀.2.2)).mono fun θ hθ => hθ.trans (h1.trans_le hθ₀)
  -- for almost all weights no `C_kj` vanishes, and the symmetries of every layer have their family
  have hgC : Generically fun θ :
      NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L) =>
      ∀ q, staticConnFamily θ.2.1.2 q ≠ 0 := by
    have h : Generically fun c : StaticConn n L => ∀ q, staticConnFamily c q ≠ 0 :=
      Generically.all fun q => ⟨fun c => staticConnFamily c q,
        analyticOnNhd_pi_iff.1 analyticOnNhd_staticConnFamily q,
        ⟨c₁, by dsimp only; rw [hc₁]; exact one_ne_zero⟩, fun _ h => h⟩
    exact h.comp_linearMap (LinearMap.toContinuousLinearMap
      { toFun := fun θ : NetParams d dIn dOut
          ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L) => θ.2.1.2,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
      fun c => ⟨(0, (0, c), 0), rfl⟩
  have hgw : Generically fun θ :
      NetParams d dIn dOut ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L) => ∀ ℓ,
      ∃ (φ : (Fin (κ ℓ).sym → ℝ) → ((κ ℓ).spec d).Wt)
        (φ' : (Fin (κ ℓ).sym → ℝ) →L[ℝ] ((κ ℓ).spec d).Wt), HasStrictFDerivAt φ φ' 0
        ∧ φ 0 = θ.2.1.1 ℓ ∧ Function.Injective φ' ∧ ∀ m, (κ ℓ).Inside (θ.2.1.1 ℓ) (φ m) :=
    Generically.all fun ℓ => ((κ ℓ).generically_exists_chart hd t (hκ ℓ)).comp_linearMap
      (LinearMap.toContinuousLinearMap
        { toFun := fun θ : NetParams d dIn dOut
            ((LayerWts fun ℓ => (κ ℓ).spec d) × StaticConn n L) => θ.2.1.1 ℓ,
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
      fun q => ⟨(0, (Pi.single (M := fun ℓ => ((κ ℓ).spec d).Wt) ℓ q, 0), 0),
        Pi.single_eq_same (M := fun ℓ => ((κ ℓ).spec d).Wt) ℓ q⟩
  filter_upwards [(((generically_mul_left_injective_idn hIn).and hgw).and (hgC.and hflat)).ae μ]
    with θ hθ
  obtain ⟨⟨hE, hw⟩, hC, hfl⟩ := hθ
  -- the dense network at `(θ, C(c))`, and the weights near `θ` as weights of the dense network
  have h := (hι θ (Set.mem_univ _)).continuousAt.eventually
    (eventually_dense_named_idn hχ hd hκ (toDense_idn κ θ) hE hC hw hfl)
  filter_upwards [h] with θ' hθ'
  refine ⟨fun hF => ?_, fun hN => hN.staticFam_eq hκ⟩
  obtain ⟨G, w, lam, lam', hG, hin, hlam, hlam', hN, he⟩ := hθ' (funext fun x =>
    (staticFam_eq_denseFam _ χ θ' x).symm.trans ((congrFun hF x).trans
      (staticFam_eq_denseFam _ χ θ x)))
  -- the connections of `θ'` have the rescaled numbers `C`
  refine ⟨G, w, lam, lam', θ'.2.1.2, hG, hin, hlam, hlam', hN,
    fun q => congrArg (fun p => p.2.1.2 q) he, ?_⟩
  exact Prod.ext (congrArg (fun p => p.1) he) (Prod.ext (Prod.ext
    (congrArg (fun p => p.2.1.1) he) rfl) (congrArg (fun p => p.2.2) he))

end HyperLatent
