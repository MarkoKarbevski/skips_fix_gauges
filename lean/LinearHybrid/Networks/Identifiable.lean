import HyperLatent.Networks.ChangeOfBasis
import LinearHybrid.General.Surface
import LinearHybrid.Networks.Skipless
import SkipsLean.Dimension.ExpOrbit

/-!
# Local identifiability of networks

Paper, Section 6: "The networks are locally identifiable at almost all weights: nearby weights with
the same function differ only by these changes (Appendix C)." Here the layers are any layers that
come with maps of their weights that keep the function (`LayerMaps`): the maps inside the layer,
which give a surface of dimension `sym` through almost all weights, and the change of basis of the
hidden states.

* `LayerMaps`: these maps.
* `ResidualNamed`, `SkiplessNamed`: "these changes" for a network, a change of basis (2) with one
  matrix `G`, or with one matrix `G_ℓ` for every hidden state without skips, and maps inside the
  layers.
* `ResidualNamed.residualFam_eq`, `SkiplessNamed.skiplessFam_eq`: they keep the function.
* `ae_identifiable_residual`, `ae_identifiable_skipless`: if the functional dimension is the number
  of parameters minus the dimension of these changes, then for almost all weights `θ` the weights
  near `θ` with the function of `θ` are exactly the images of `θ` under these changes.
-/

namespace LinearHybrid

open Matrix MeasureTheory Filter Topology HyperLatent
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut]
  {L : ℕ}

/-- **The maps of the weights of a layer that keep its function.** -/
structure LayerMaps (s : LayerSpec T d) (sym : ℕ) where
  /-- `inside q q'`: the weights `q'` are the image of `q` under the maps inside the layer. -/
  inside : s.Wt → s.Wt → Prop
  /-- All matrices and columns that act on the input, multiplied by `A` from the left. -/
  changeReads : Matrix d d ℝ → s.In → s.In
  /-- The maps inside the layer keep its function. -/
  out_eq : ∀ {q q'}, inside q q' → ∀ v, s.out q' v = s.out q v
  /-- The layer sees `A` as a factor of its input. -/
  f_changeReads : ∀ A R v, s.f (changeReads A R) v = s.f R (v * A)
  changeReads_one : ∀ R, changeReads 1 R = R
  analytic_changeReads :
    AnalyticOnNhd ℝ (fun p : Matrix d d ℝ × s.In => changeReads p.1 p.2) Set.univ
  /-- At almost all weights the maps inside the layer give a surface of dimension `sym`. -/
  surface : Generically fun q : s.Wt => Surface (inside q) sym q

variable {κ : Fin L → LayerSpec T d} {sym : Fin L → ℕ}

/-- **The changes of the weights of a residual network that the paper names:** maps inside the
layers, which turn the weights of the layer `ℓ` into `w ℓ`, and then the change of basis (2) with a
matrix `G`. -/
def ResidualNamed (m : ∀ ℓ, LayerMaps (κ ℓ) (sym ℓ)) (χ : HiddenNorm L)
    (θ θ' : NetParams d dIn dOut (LayerWts κ)) : Prop :=
  ∃ (G : Matrix d d ℝ) (w : LayerWts κ), χ.Passes G ∧ (∀ ℓ, (m ℓ).inside (θ.2.1 ℓ) (w ℓ))
    ∧ θ' = (θ.1 * G, fun ℓ => ((m ℓ).changeReads G⁻¹ (w ℓ).1, (w ℓ).2 * G), G⁻¹ * θ.2.2)

/-- **The changes of the weights of a skipless network that the paper names:** maps inside the
layers, which turn the weights of the layer `ℓ` into `w ℓ`, and then a change of basis `G ℓ` of
every hidden state. -/
def SkiplessNamed (m : ∀ ℓ, LayerMaps (κ ℓ) (sym ℓ)) (χ : HiddenNorm L)
    (θ θ' : NetParams d dIn dOut (LayerWts κ)) : Prop :=
  ∃ (G : Fin (L + 1) → Matrix d d ℝ) (w : LayerWts κ), (∀ k, χ.Passes (G k))
    ∧ (∀ ℓ, (m ℓ).inside (θ.2.1 ℓ) (w ℓ))
    ∧ θ' = (θ.1 * G 0,
        fun ℓ => ((m ℓ).changeReads (G ℓ.castSucc)⁻¹ (w ℓ).1, (w ℓ).2 * G ℓ.succ),
        (G (Fin.last L))⁻¹ * θ.2.2)

/-! ### The named changes keep the function -/

omit [Fintype T] in
/-- A layer in the new bases: with its input `v G` and the weights changed by `G` and `G'`, its
output is `𝓛(v) G'`. -/
private theorem out_change_net {s : LayerSpec T d} {n : ℕ} (m : LayerMaps s n) {q w : s.Wt}
    (hw : m.inside q w) {G : Matrix d d ℝ} (hG : IsUnit G.det) (G' : Matrix d d ℝ)
    (v : Matrix T d ℝ) :
    s.out (m.changeReads G⁻¹ w.1, w.2 * G') (v * G) = s.out q v * G' := by
  rw [← m.out_eq hw v]
  show s.f (m.changeReads G⁻¹ w.1) (v * G) * (w.2 * G') = s.f w.1 v * w.2 * G'
  rw [m.f_changeReads, Matrix.mul_nonsing_inv_cancel_right G v hG, Matrix.mul_assoc]

omit [Fintype T] in
/-- The normalizations of the hidden states in the new basis: `χ(h G) = χ(h) G`. -/
private theorem map_mul_net {χ : HiddenNorm L} {G : Matrix d d ℝ} (hG : χ.Passes G)
    (ℓ : Fin (L + 1)) (h : Matrix T d ℝ) : χ.map ℓ (h * G) = χ.map ℓ h * G :=
  Normalization.map_mul (hG.get ℓ) h

/-- A change of basis of a network is invertible. -/
private theorem isUnit_det_net {χ : HiddenNorm L} {G : Matrix d d ℝ} (hG : χ.Passes G) :
    IsUnit G.det :=
  (hG.get 0).isUnit_det

set_option linter.unusedSectionVars false in
/-- The named changes keep the function of a residual network. -/
theorem ResidualNamed.residualFam_eq {m : ∀ ℓ, LayerMaps (κ ℓ) (sym ℓ)} {χ : HiddenNorm L}
    {θ θ' : NetParams d dIn dOut (LayerWts κ)} (h : ResidualNamed m χ θ θ') :
    residualFam κ χ θ' = residualFam κ χ θ := by
  obtain ⟨G, w, hG, hw, rfl⟩ := h
  have hdet := isUnit_det_net hG
  funext x
  -- the hidden states get the factor `G`
  have hh : ∀ k, residualHidden
      (lyr κ fun ℓ => ((m ℓ).changeReads G⁻¹ (w ℓ).1, (w ℓ).2 * G)) χ.map (x * θ.1 * G) k
      = residualHidden (lyr κ θ.2.1) χ.map (x * θ.1) k * G := by
    intro k
    induction k using Fin.induction with
    | zero => rfl
    | succ ℓ ih =>
      rw [residualHidden_succ, residualHidden_succ, ih, map_mul_net hG, Matrix.add_mul]
      exact congrArg _ (out_change_net (m ℓ) (hw ℓ) hdet G _)
  -- which cancels in the readout
  show χ.map (Fin.last L) (residualHidden _ χ.map (x * (θ.1 * G)) (Fin.last L)) * (G⁻¹ * θ.2.2)
    = χ.map (Fin.last L) (residualHidden (lyr κ θ.2.1) χ.map (x * θ.1) (Fin.last L)) * θ.2.2
  rw [← Matrix.mul_assoc x, hh, map_mul_net hG, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left G _ hdet]

set_option linter.unusedSectionVars false in
/-- The named changes keep the function of a skipless network. -/
theorem SkiplessNamed.skiplessFam_eq {m : ∀ ℓ, LayerMaps (κ ℓ) (sym ℓ)} {χ : HiddenNorm L}
    {θ θ' : NetParams d dIn dOut (LayerWts κ)} (h : SkiplessNamed m χ θ θ') :
    skiplessFam κ χ θ' = skiplessFam κ χ θ := by
  obtain ⟨G, w, hG, hw, rfl⟩ := h
  have hdet := fun k => isUnit_det_net (hG k)
  funext x
  -- the hidden state `k` gets the factor `G k`
  have hh : ∀ k, skiplessHidden
      (lyr κ fun ℓ => ((m ℓ).changeReads (G ℓ.castSucc)⁻¹ (w ℓ).1, (w ℓ).2 * G ℓ.succ)) χ.map
        (x * θ.1 * G 0) k = skiplessHidden (lyr κ θ.2.1) χ.map (x * θ.1) k * G k := by
    intro k
    induction k using Fin.induction with
    | zero => rfl
    | succ ℓ ih =>
      simp only [skiplessHidden, Fin.induction_succ] at ih ⊢
      rw [ih, map_mul_net (hG _)]
      exact out_change_net (m ℓ) (hw ℓ) (hdet _) (G ℓ.succ) _
  -- and the last factor cancels in the readout
  show χ.map (Fin.last L) (skiplessHidden _ χ.map (x * (θ.1 * G 0)) (Fin.last L))
      * ((G (Fin.last L))⁻¹ * θ.2.2)
    = χ.map (Fin.last L) (skiplessHidden (lyr κ θ.2.1) χ.map (x * θ.1) (Fin.last L)) * θ.2.2
  rw [← Matrix.mul_assoc x, hh, map_mul_net (hG _), Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left _ _ (hdet _)]

/-! ### Families of weights with strict derivatives -/

section Smooth

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The determinant of a matrix of analytic functions is analytic. -/
private theorem analyticAt_det_net {m : Type*} [Fintype m] [DecidableEq m] {g : X → Matrix m m ℝ}
    {x : X} (hg : ∀ a b, AnalyticAt ℝ (fun y => g y a b) x) :
    AnalyticAt ℝ (fun y => (g y).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => hg _ _)

/-- The inverse of an analytic matrix is analytic where the matrix is invertible: its entries are
`det(A)⁻¹` times determinants. -/
private theorem analyticAt_inv_net {m : Type*} [Fintype m] [DecidableEq m] {g : X → Matrix m m ℝ}
    {x : X} (hg : AnalyticAt ℝ g x) (hx : IsUnit (g x).det) :
    AnalyticAt ℝ (fun y => (g y)⁻¹) x := by
  have hent : ∀ a b, AnalyticAt ℝ (fun y => g y a b) x := fun a b =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hg a) b
  refine analyticAt_pi_iff.2 fun a => analyticAt_pi_iff.2 fun b => ?_
  simp only [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv,
    smul_eq_mul]
  refine ((analyticAt_det_net hent).inv hx.ne_zero).mul (analyticAt_det_net fun i j => ?_)
  -- the matrix of the adjugate entry: row `b` replaced by a unit row
  rcases eq_or_ne i b with rfl | h
  · simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne h]
    exact hent i j

/-- A product of analytic matrices is analytic. -/
private theorem analyticAt_mul_net {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : X → Matrix m n ℝ} {g : X → Matrix n p ℝ} {x : X} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) : AnalyticAt ℝ (fun y => f y * g y) x :=
  Skips.analyticOnNhd_matrix_mul (s := {x}) (fun _ hy => hy ▸ hf) (fun _ hy => hy ▸ hg) x rfl

/-- Maps `F (g m, w m)` near `m = 0`, where `F (a, ·)` is the identity for `a = g 0`: along the
directions in which `g` does not move, the derivative is that of `w`. -/
private theorem hasStrictFDerivAt_comp_net {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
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

/-- `E` times a moving matrix. -/
private theorem hasStrictFDerivAt_mulLeft_net {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (E : Matrix m n ℝ) {g : X → Matrix n p ℝ} {g' : X →L[ℝ] Matrix n p ℝ} {x : X}
    (hg : HasStrictFDerivAt g g' x) :
    ∃ E' : X →L[ℝ] Matrix m p ℝ, HasStrictFDerivAt (fun y => E * g y) E' x
      ∧ ∀ v, E' v = E * g' v := by
  let l : Matrix n p ℝ →L[ℝ] Matrix m p ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => E * M, map_add' := Matrix.mul_add E, map_smul' := fun c M =>
        Matrix.mul_smul E c M }
  exact ⟨l.comp g', l.hasStrictFDerivAt.comp x hg, fun v => rfl⟩

/-- The readout in the moving basis. -/
private theorem hasStrictFDerivAt_inv_mul_net {m : Type*} [Fintype m] (D : Matrix d m ℝ)
    {g : X → Matrix d d ℝ} {g' : X →L[ℝ] Matrix d d ℝ} (hg : HasStrictFDerivAt g g' 0)
    (hg0 : g 0 = 1) :
    ∃ D' : X →L[ℝ] Matrix d m ℝ, HasStrictFDerivAt (fun y => (g y)⁻¹ * D) D' 0 := by
  have h1 : AnalyticAt ℝ (fun G : Matrix d d ℝ => G⁻¹ * D) (g 0) :=
    analyticAt_mul_net (analyticAt_inv_net analyticAt_id (by
      rw [hg0, Matrix.det_one]; exact isUnit_one)) analyticAt_const
  exact ⟨_, HasStrictFDerivAt.comp (g := fun G : Matrix d d ℝ => G⁻¹ * D) (0 : X)
    h1.hasStrictFDerivAt hg⟩

/-- The product rule for a product of two moving matrices. -/
private theorem hasStrictFDerivAt_mul_net {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : X → Matrix m n ℝ} {f' : X →L[ℝ] Matrix m n ℝ} {g : X → Matrix n p ℝ}
    {g' : X →L[ℝ] Matrix n p ℝ} {x : X} (hf : HasStrictFDerivAt f f' x)
    (hg : HasStrictFDerivAt g g' x) :
    ∃ P : X →L[ℝ] Matrix m p ℝ, HasStrictFDerivAt (fun y => f y * g y) P x
      ∧ ∀ v, P v = f x * g' v + f' v * g x := by
  let B : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun M N => M * N) Matrix.add_mul (fun c M N => Matrix.smul_mul c M N)
        Matrix.mul_add (fun c M N => Matrix.mul_smul M c N))
  exact ⟨_, B.hasStrictFDerivAt_of_bilinear hf hg, fun v => rfl⟩

omit [Fintype T] in
/-- **A family of changes of basis of a layer near the identity:** if `g 0 = g₁ 0 = 1` and
`w 0 = q`, the weights `w` with the reads changed by `g⁻¹` and the write by `g₁` have a strict
derivative at `0`. Along the directions in which `g` does not move it is that of `w`, plus the
motion `W ġ₁` of the write. -/
private theorem hasStrictFDerivAt_layer_net {s : LayerSpec T d} {n : ℕ} (m : LayerMaps s n)
    {q : s.Wt} {g g₁ : X → Matrix d d ℝ} {g' g₁' : X →L[ℝ] Matrix d d ℝ} {w : X → s.Wt}
    {w' : X →L[ℝ] s.Wt} (hg : HasStrictFDerivAt g g' 0) (hg0 : g 0 = 1)
    (hg₁ : HasStrictFDerivAt g₁ g₁' 0) (hg₁0 : g₁ 0 = 1) (hw : HasStrictFDerivAt w w' 0)
    (hw0 : w 0 = q) :
    ∃ B : X →L[ℝ] s.Wt,
      HasStrictFDerivAt (fun x => ((m.changeReads (g x)⁻¹ (w x).1, (w x).2 * g₁ x) : s.Wt)) B 0
        ∧ ∀ v, g' v = 0 → B v = ((w' v).1, (w' v).2 + q.2 * g₁' v) := by
  -- the reads
  have hF : AnalyticAt ℝ (fun p : Matrix d d ℝ × s.In => m.changeReads p.1⁻¹ p.2) (1, q.1) := by
    have h1 : AnalyticAt ℝ (fun p : Matrix d d ℝ × s.In => (p.1⁻¹, p.2)) (1, q.1) :=
      (analyticAt_inv_net analyticAt_fst (by rw [Matrix.det_one]; exact isUnit_one)).prod
        analyticAt_snd
    exact (m.analytic_changeReads _ (Set.mem_univ _)).comp h1
  obtain ⟨hR, hR'⟩ := hasStrictFDerivAt_comp_net hF.hasStrictFDerivAt
    (fun v => by show m.changeReads 1⁻¹ v = v; rw [inv_one, m.changeReads_one]) hg hg0 hw.fst
    (by rw [hw0])
  -- the write
  obtain ⟨P, hP, hP'⟩ := hasStrictFDerivAt_mul_net hw.snd hg₁
  refine ⟨_, hR.prodMk hP, fun v hv => Prod.ext (hR' v hv) ?_⟩
  refine (hP' v).trans ?_
  rw [hw0, hg₁0, Matrix.mul_one, add_comm]
  rfl

end Smooth

/-! ### Changes of basis near the identity -/

/-- The matrices `exp Y`, `Y ∈ 𝔤`, are changes of basis of the network. -/
private theorem passes_exp_net (χ : HiddenNorm L) {Y : Matrix d d ℝ} (hY : Y ∈ χ.lie d) :
    χ.Passes (NormedSpace.exp Y) := by
  cases χ with
  | none => exact (Matrix.isUnit_iff_isUnit_det _).1 (Skips.expGL Y).isUnit
  | rms ε => exact Skips.exp_mem_orthogonalGroup_of_transpose_eq_neg hY

/-- `exp` on `𝔤` as a function of parameters `m` with a component `Y = l m` in `𝔤`: the derivative
at `0` is `l`. -/
private theorem hasStrictFDerivAt_exp_net {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (l : X →L[ℝ] Matrix d d ℝ) :
    HasStrictFDerivAt (fun m => NormedSpace.exp (l m)) l 0 := by
  have h1 : HasStrictFDerivAt (fun Y : Matrix d d ℝ => NormedSpace.exp Y)
      (ContinuousLinearMap.id ℝ (Matrix d d ℝ)) (l 0) := by
    rw [map_zero]
    exact Skips.hasStrictFDerivAt_matrix_exp_zero
  exact HasStrictFDerivAt.comp (g := fun Y : Matrix d d ℝ => NormedSpace.exp Y) (0 : X) h1
    l.hasStrictFDerivAt

/-- For generic weights `E` has independent columns: `E Y = 0` only for `Y = 0`. -/
private theorem generically_mul_left_injective_net {Mid : Type} [NormedAddCommGroup Mid]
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

/-- The weights of the layer `ℓ`, as a linear map of the parameters. -/
private noncomputable def netWt_net (κ : Fin L → LayerSpec T d) (ℓ : Fin L) :
    NetParams d dIn dOut (LayerWts κ) →L[ℝ] (κ ℓ).Wt :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ => θ.2.1 ℓ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

omit [Fintype T] [DecidableEq d] in
/-- All weights of the layer `ℓ` are those of some parameters. -/
private theorem netWt_surj_net (κ : Fin L → LayerSpec T d) (ℓ : Fin L) :
    Function.Surjective (netWt_net (dIn := dIn) (dOut := dOut) κ ℓ) := fun q =>
  ⟨(0, Pi.single (M := fun ℓ => (κ ℓ).Wt) ℓ q, 0),
    Pi.single_eq_same (M := fun ℓ => (κ ℓ).Wt) ℓ q⟩

/-! ### The outputs of a layer along the maps inside it -/

/-- The line through `p` along `v` has the derivative `v`. -/
private theorem hasDerivAt_line_net {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (p v : P) : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  rw [one_smul] at h
  exact h

/-- The derivative of a differentiable map along the line through `p` along `v`. -/
private theorem hasDerivAt_comp_line_net {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {F : P → Q} {p : P} (hF : DifferentiableAt ℝ F p)
    (v : P) : HasDerivAt (fun s : ℝ => F (p + s • v)) (fderiv ℝ F p v) 0 :=
  hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line_net p v)
    (by rw [zero_smul, add_zero])

/-- The product rule for matrices along a curve. -/
private theorem hasDerivAt_matrix_mul_net {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : ℝ → Matrix m n ℝ} {g : ℝ → Matrix n p ℝ} {f' : Matrix m n ℝ} {g' : Matrix n p ℝ} {r : ℝ}
    (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r) :
    HasDerivAt (fun s => f s * g s) (f' * g r + f r * g') r := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hf i) k).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hg k) j)

omit [DecidableEq d] in
/-- The motion of a layer along the direction `(0, W Z)` of its write `W` is `𝓛(v) Z`. -/
private theorem fderiv_out_write_net {s : LayerSpec T d}
    (hs : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ) (q : s.Wt)
    (v : Matrix T d ℝ) (Z : Matrix d d ℝ) :
    fderiv ℝ (fun q' => s.out q' v) q ((0, q.2 * Z) : s.Wt) = s.out q v * Z := by
  have h1 : HasDerivAt (fun r : ℝ => s.out (q + r • ((0, q.2 * Z) : s.Wt)) v) _ 0 :=
    hasDerivAt_comp_line_net (F := fun q' => s.out q' v)
      ((hs (q, v) (Set.mem_univ _)).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl).differentiableAt _
  have h2 := hasDerivAt_matrix_mul_net (hasDerivAt_const (0 : ℝ) (s.f q.1 v))
    (hasDerivAt_line_net q.2 (q.2 * Z))
  rw [Matrix.zero_mul, zero_add, ← Matrix.mul_assoc] at h2
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_))
  show s.f (q.1 + r • (0 : s.In)) v * (q.2 + r • (q.2 * Z)) = _
  rw [smul_zero, add_zero]

/-- **A motion of the write alone:** if the weights `φ x` keep the function of a layer near `x = 0`,
and their motion along `x` is `(0, -W Y)`, then `𝓛(v) Y = 0` for all inputs `v`. -/
private theorem out_mul_eq_zero_net {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s : LayerSpec T d} {n : ℕ} (m : LayerMaps s n)
    (hs : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ) {q : s.Wt}
    {φ : X → s.Wt} {φ' : X →L[ℝ] s.Wt} (hφ : HasStrictFDerivAt φ φ' 0) (hφ0 : φ 0 = q)
    (hin : ∀ᶠ x in 𝓝 0, m.inside q (φ x)) {x : X} {Y : Matrix d d ℝ}
    (hx : φ' x = (0, -(q.2 * Y))) (v : Matrix T d ℝ) : s.out q v * Y = 0 := by
  have hd : DifferentiableAt ℝ (fun q' => s.out q' v) (φ 0) :=
    ((hs (φ 0, v) (Set.mem_univ _)).comp_of_eq (analyticAt_id.prod analyticAt_const)
      rfl).differentiableAt
  have h1 : HasFDerivAt (fun x => s.out (φ x) v) _ 0 :=
    HasFDerivAt.comp (g := fun q' => s.out q' v) (0 : X) hd.hasFDerivAt hφ.hasFDerivAt
  -- the output is constant along `φ`
  have h2 : HasFDerivAt (fun x => s.out (φ x) v) (0 : X →L[ℝ] Matrix T d ℝ) 0 :=
    (hasFDerivAt_const (s.out q v) (0 : X)).congr_of_eventuallyEq
      (hin.mono fun x hx => m.out_eq hx v)
  have h3 : fderiv ℝ (fun q' => s.out q' v) (φ 0) (φ' x) = 0 := DFunLike.congr_fun (h1.unique h2) x
  -- and it moves along `-𝓛(v) Y`
  rw [hφ0, hx, ← Matrix.mul_neg, fderiv_out_write_net hs, Matrix.mul_neg, neg_eq_zero] at h3
  exact h3

/-! ### The family of the named changes -/

omit [Fintype T] in
/-- **The named changes near the identity:** a change of basis `exp (l k x)` for every hidden state
`k`, and maps `φ ℓ` inside the layers. They have a strict derivative at `0`. If it vanishes along
`v`, then `E Y_0 = 0`, and if moreover `Y_ℓ = 0` before a layer, the motion of the weights inside
the layer is `(0, -W Y_{ℓ+1})`. -/
private theorem exists_family_net {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : ∀ ℓ, LayerMaps (κ ℓ) (sym ℓ)) (θ : NetParams d dIn dOut (LayerWts κ))
    (l : Fin (L + 1) → X →L[ℝ] Matrix d d ℝ) {w : ∀ ℓ, X → (κ ℓ).Wt}
    {w' : ∀ ℓ, X →L[ℝ] (κ ℓ).Wt} (hw : ∀ ℓ, HasStrictFDerivAt (w ℓ) (w' ℓ) 0)
    (hw0 : ∀ ℓ, w ℓ 0 = θ.2.1 ℓ) :
    ∃ (Φ : X → NetParams d dIn dOut (LayerWts κ)) (Φ' : X →L[ℝ] NetParams d dIn dOut (LayerWts κ)),
      (∀ x, Φ x = (θ.1 * NormedSpace.exp (l 0 x),
        fun ℓ => ((m ℓ).changeReads (NormedSpace.exp (l ℓ.castSucc x))⁻¹ (w ℓ x).1,
          (w ℓ x).2 * NormedSpace.exp (l ℓ.succ x)),
        (NormedSpace.exp (l (Fin.last L) x))⁻¹ * θ.2.2))
      ∧ HasStrictFDerivAt Φ Φ' 0 ∧ Φ 0 = θ
      ∧ ∀ v, Φ' v = 0 → θ.1 * l 0 v = 0 ∧ ∀ ℓ, l ℓ.castSucc v = 0 →
        w' ℓ v = (0, -((θ.2.1 ℓ).2 * l ℓ.succ v)) := by
  have hG := fun k => hasStrictFDerivAt_exp_net (l k)
  have hG0 : ∀ k, NormedSpace.exp (l k 0) = 1 := fun k => by rw [map_zero, NormedSpace.exp_zero]
  -- the components are strictly differentiable
  obtain ⟨E', hE', hE'v⟩ := hasStrictFDerivAt_mulLeft_net θ.1 (hG 0)
  obtain ⟨D', hD'⟩ := hasStrictFDerivAt_inv_mul_net θ.2.2 (hG (Fin.last L)) (hG0 _)
  choose B hB hBv using fun ℓ => hasStrictFDerivAt_layer_net (m ℓ) (hG ℓ.castSucc) (hG0 _)
    (hG ℓ.succ) (hG0 _) (hw ℓ) (hw0 ℓ)
  refine ⟨_, E'.prod ((ContinuousLinearMap.pi B).prod D'), fun x => rfl,
    hE'.prodMk ((hasStrictFDerivAt_pi.2 hB).prodMk hD'), ?_, fun v hv => ⟨?_, fun ℓ hℓ => ?_⟩⟩
  · refine Prod.ext ?_ (Prod.ext (funext fun ℓ => Prod.ext ?_ ?_) ?_)
    · show θ.1 * NormedSpace.exp (l 0 0) = θ.1
      rw [hG0, Matrix.mul_one]
    · show (m ℓ).changeReads (NormedSpace.exp (l ℓ.castSucc 0))⁻¹ (w ℓ 0).1 = (θ.2.1 ℓ).1
      rw [hG0, inv_one, (m ℓ).changeReads_one, hw0]
    · show (w ℓ 0).2 * NormedSpace.exp (l ℓ.succ 0) = (θ.2.1 ℓ).2
      rw [hG0, Matrix.mul_one, hw0]
    · show (NormedSpace.exp (l (Fin.last L) 0))⁻¹ * θ.2.2 = θ.2.2
      rw [hG0, inv_one, Matrix.one_mul]
  · exact (hE'v v).symm.trans (congrArg (fun p => p.1) hv)
  · have h1 : ((w' ℓ v).1, (w' ℓ v).2 + (θ.2.1 ℓ).2 * l ℓ.succ v) = (0 : (κ ℓ).Wt) :=
      (hBv ℓ v hℓ).symm.trans (congrArg (fun p => p.2.1 ℓ) hv)
    have h2 : (w' ℓ v).1 = 0 := congrArg Prod.fst h1
    have h3 : (w' ℓ v).2 + (θ.2.1 ℓ).2 * l ℓ.succ v = 0 := congrArg Prod.snd h1
    exact Prod.ext h2 (eq_neg_of_add_eq_zero_left h3)

omit [Fintype T] [DecidableEq d] in
/-- The motion `(0, -W Y)` of the weights of a layer is zero for `Y = 0`. -/
private theorem write_eq_zero_net {s : LayerSpec T d} (W : Matrix s.w d ℝ) {Y : Matrix d d ℝ}
    (hY : Y = 0) : ((0, -(W * Y)) : s.Wt) = 0 := by
  rw [hY, Matrix.mul_zero, neg_zero]
  rfl

omit [Fintype T] in
/-- At generic weights of a network, the maps inside every layer give their surfaces. -/
private theorem generically_surface_net (m : ∀ ℓ, LayerMaps (κ ℓ) (sym ℓ)) :
    Generically fun θ : NetParams d dIn dOut (LayerWts κ) => ∀ ℓ,
      Surface ((m ℓ).inside (θ.2.1 ℓ)) (sym ℓ) (θ.2.1 ℓ) :=
  Generically.all fun ℓ => (m ℓ).surface.comp_linearMap (netWt_net κ ℓ) (netWt_surj_net κ ℓ)

omit [Fintype T] in
/-- The parameters of the maps inside the layers, near `0`, give images of the weights. -/
private theorem eventually_inside_net {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ∀ ℓ, LayerMaps (κ ℓ) (sym ℓ)} {q : LayerWts κ}
    {φ : ∀ ℓ, (Fin (sym ℓ) → ℝ) → (κ ℓ).Wt}
    (h : ∀ ℓ, ∀ᶠ x in 𝓝 0, (m ℓ).inside (q ℓ) (φ ℓ x)) (r : ∀ ℓ, X →L[ℝ] (Fin (sym ℓ) → ℝ)) :
    ∀ᶠ x in 𝓝 (0 : X), ∀ ℓ, (m ℓ).inside (q ℓ) (φ ℓ (r ℓ x)) :=
  eventually_all.2 fun ℓ => by
    have hr := (r ℓ).continuous.tendsto 0
    rw [map_zero] at hr
    exact hr.eventually (h ℓ)

/-- **Residual networks are locally identifiable:** if at almost all weights the functional
dimension is the number of parameters minus `dim 𝔤 + ∑ sym ℓ`, then for almost all weights `θ` the
weights near `θ` with the function of `θ` are the images of `θ` under the named changes. -/
theorem ae_identifiable_residual (m : ∀ ℓ, LayerMaps (κ ℓ) (sym ℓ)) (χ : HiddenNorm L)
    (hχ : χ.Pos) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (μ : Measure (NetParams d dIn dOut (LayerWts κ))) [μ.IsAddHaarMeasure]
    (hdim : ∀ᵐ θ ∂μ, Skips.funDimOf (residualFam κ χ) θ
        + (χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ))) :
    ∀ᵐ θ ∂μ, ∀ᶠ θ' in 𝓝 θ,
      residualFam κ χ θ' = residualFam κ χ θ ↔ ResidualNamed m χ θ θ' := by
  filter_upwards [hdim, ((generically_mul_left_injective_net hIn).and
    (generically_surface_net m)).ae μ] with θ hdim hgen
  obtain ⟨hE, hw⟩ := hgen
  choose φ φ' hφ hφ0 hφinj hφin using hw
  -- the parameters: `Y ∈ 𝔤`, and those of the maps inside the layers
  let M := (χ.lie d) × (∀ ℓ, Fin (sym ℓ) → ℝ)
  let l : M →L[ℝ] Matrix d d ℝ := (χ.lie d).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let r : ∀ ℓ, M →L[ℝ] (Fin (sym ℓ) → ℝ) := fun ℓ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => Fin (sym ℓ) → ℝ) ℓ).comp
      (ContinuousLinearMap.snd ℝ _ _)
  obtain ⟨Φ, Φ', hΦe, hΦ, hΦ0, hker⟩ := exists_family_net m θ (fun _ => l)
    (w := fun ℓ x => φ ℓ (r ℓ x)) (w' := fun ℓ => (φ' ℓ).comp (r ℓ))
    (fun ℓ => HasStrictFDerivAt.comp (g := φ ℓ) (0 : M) (f := r ℓ)
      (by rw [map_zero]; exact hφ ℓ) (r ℓ).hasStrictFDerivAt)
    (fun ℓ => by rw [map_zero, hφ0])
  -- near `0` its values are images under the named changes
  have hnamed : ∀ᶠ x in 𝓝 (0 : M), ResidualNamed m χ θ (Φ x) :=
    (eventually_inside_net hφin r).mono fun x hx =>
      ⟨_, fun ℓ => φ ℓ (r ℓ x), passes_exp_net χ x.1.2, hx, hΦe x⟩
  -- `E Y = 0` gives `Y = 0`, and then the layers give `x = 0`
  have hinj : Function.Injective Φ' := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := hker v hv
    have h3 : l v = 0 := hE _ h1
    have h4 : ∀ ℓ, v.2 ℓ = 0 := fun ℓ => (map_eq_zero_iff (φ' ℓ) (hφinj ℓ)).1
      ((h2 ℓ h3).trans (write_eq_zero_net _ h3))
    exact Prod.ext (Subtype.ext h3) (funext h4)
  -- the number of its parameters is that of the network minus the functional dimension
  have hfin : Module.finrank ℝ M = χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ := by
    rw [Module.finrank_prod, HiddenNorm.finrank_lie, Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun]
  -- so no other weights near `θ` have the same function
  have h := exists_mem_orbit_of_fam_eq (analyticOnNhd_residualFam hκ hχ) hΦ hΦ0 hinj
    (hnamed.mono fun x hx => hx.residualFam_eq) (by rw [hfin, hdim]) hnamed
  filter_upwards [h] with θ' hθ'
  refine ⟨fun hF => ?_, fun hN => hN.residualFam_eq⟩
  obtain ⟨x, hx, rfl⟩ := hθ' hF
  exact hx

/-- **Skipless networks are locally identifiable:** if at almost all weights the functional
dimension is the number of parameters minus `(L + 1) dim 𝔤 + ∑ sym ℓ`, and if at generic weights the
outputs of every layer span the space of the hidden states, then for almost all weights `θ` the
weights near `θ` with the function of `θ` are the images of `θ` under the named changes. -/
theorem ae_identifiable_skipless (m : ∀ ℓ, LayerMaps (κ ℓ) (sym ℓ)) (χ : HiddenNorm L)
    (hχ : χ.Pos) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hspan : ∀ ℓ, Generically fun q : (κ ℓ).Wt =>
      ∀ Y : Matrix d d ℝ, (∀ v, (κ ℓ).out q v * Y = 0) → Y = 0)
    (μ : Measure (NetParams d dIn dOut (LayerWts κ))) [μ.IsAddHaarMeasure]
    (hdim : ∀ᵐ θ ∂μ, Skips.funDimOf (skiplessFam κ χ) θ
        + ((L + 1) * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ)
      = Module.finrank ℝ (NetParams d dIn dOut (LayerWts κ))) :
    ∀ᵐ θ ∂μ, ∀ᶠ θ' in 𝓝 θ,
      skiplessFam κ χ θ' = skiplessFam κ χ θ ↔ SkiplessNamed m χ θ θ' := by
  have hgs : Generically fun θ : NetParams d dIn dOut (LayerWts κ) => ∀ ℓ,
      ∀ Y : Matrix d d ℝ, (∀ v, (κ ℓ).out (θ.2.1 ℓ) v * Y = 0) → Y = 0 :=
    Generically.all fun ℓ => (hspan ℓ).comp_linearMap (netWt_net κ ℓ) (netWt_surj_net κ ℓ)
  filter_upwards [hdim, (((generically_mul_left_injective_net hIn).and
    (generically_surface_net m)).and hgs).ae μ] with θ hdim hgen
  obtain ⟨⟨hE, hw⟩, hsp⟩ := hgen
  choose φ φ' hφ hφ0 hφinj hφin using hw
  -- the parameters: `Y_k ∈ 𝔤` for every hidden state, and those of the maps inside the layers
  let M := (Fin (L + 1) → χ.lie d) × (∀ ℓ, Fin (sym ℓ) → ℝ)
  let l : Fin (L + 1) → M →L[ℝ] Matrix d d ℝ := fun k => (χ.lie d).subtypeL.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (L + 1) => χ.lie d) k).comp
      (ContinuousLinearMap.fst ℝ _ _))
  let r : ∀ ℓ, M →L[ℝ] (Fin (sym ℓ) → ℝ) := fun ℓ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => Fin (sym ℓ) → ℝ) ℓ).comp
      (ContinuousLinearMap.snd ℝ _ _)
  obtain ⟨Φ, Φ', hΦe, hΦ, hΦ0, hker⟩ := exists_family_net m θ l
    (w := fun ℓ x => φ ℓ (r ℓ x)) (w' := fun ℓ => (φ' ℓ).comp (r ℓ))
    (fun ℓ => HasStrictFDerivAt.comp (g := φ ℓ) (0 : M) (f := r ℓ)
      (by rw [map_zero]; exact hφ ℓ) (r ℓ).hasStrictFDerivAt)
    (fun ℓ => by rw [map_zero, hφ0])
  -- near `0` its values are images under the named changes
  have hnamed : ∀ᶠ x in 𝓝 (0 : M), SkiplessNamed m χ θ (Φ x) :=
    (eventually_inside_net hφin r).mono fun x hx =>
      ⟨fun k => NormedSpace.exp (l k x), fun ℓ => φ ℓ (r ℓ x),
        fun k => passes_exp_net χ (x.1 k).2, hx, hΦe x⟩
  have hinj : Function.Injective Φ' := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h1, h2⟩ := hker v hv
    -- `E Y_0 = 0` gives `Y_0 = 0`, and `Y_ℓ = 0` gives `𝓛(v) Y_{ℓ+1} = 0`, so `Y_{ℓ+1} = 0`
    have h3 : ∀ k, l k v = 0 := by
      intro k
      induction k using Fin.induction with
      | zero => exact hE _ h1
      | succ ℓ ih =>
        exact hsp ℓ _ (out_mul_eq_zero_net (m ℓ) (hκ ℓ) (hφ ℓ) (hφ0 ℓ) (hφin ℓ) (h2 ℓ ih))
    -- then the layers give `x = 0`
    have h4 : ∀ ℓ, v.2 ℓ = 0 := fun ℓ => (map_eq_zero_iff (φ' ℓ) (hφinj ℓ)).1
      ((h2 ℓ (h3 _)).trans (write_eq_zero_net _ (h3 _)))
    exact Prod.ext (funext fun k => Subtype.ext (h3 k)) (funext h4)
  -- the number of its parameters is that of the network minus the functional dimension
  have hfin : Module.finrank ℝ M = (L + 1) * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, HiddenNorm.finrank_lie, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- so no other weights near `θ` have the same function
  have h := exists_mem_orbit_of_fam_eq (analyticOnNhd_skiplessFam hκ hχ) hΦ hΦ0 hinj
    (hnamed.mono fun x hx => hx.skiplessFam_eq) (by rw [hfin, hdim]) hnamed
  filter_upwards [h] with θ' hθ'
  refine ⟨fun hF => ?_, fun hN => hN.skiplessFam_eq⟩
  obtain ⟨x, hx, rfl⟩ := hθ' hF
  exact hx

end LinearHybrid
