import Diffusion.Modulated.Defs

/-!
# The derivative of the folded weights

Paper, Appendix B.3 ("Reduction to one timestep"): "At `t_j` the network is (1) with the weights
`E`, `diag(u^j) W_read^ℓ`, `W_write^ℓ diag(g^j)` and `diag(u^j) D`. [...] the map from the
parameters to these weights is a submersion wherever the modulation has no zero entry".

* `foldDir c j p η`: the derivative of the folded weights at the timestep `j` along the direction
  `η`, the left sides of equations (8) to (11); `fderiv_foldAt`.
* `foldDir_surjective`: it is onto where the modulation has no zero entry.
* `mem_flatOn_modFam`: a direction is flat for the network at `S` timesteps if and only if at every
  timestep the direction of the folded weights is flat.
-/

namespace Diffusion

open Matrix Skips
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {A : Arch T d L} {I G : Type*} [Fintype I] [Fintype G] {S : ℕ}

/-! ### Curves and smooth maps into the parameters -/

omit [Fintype T] [DecidableEq d] in
/-- A curve in the parameters is differentiable if its four components are. -/
theorem hasDerivAt_params {f : ℝ → Params A dIn dOut} {f' : Params A dIn dOut} {t : ℝ}
    (hE : HasDerivAt (fun t => (f t).E) f'.E t)
    (hr : ∀ ℓ, HasDerivAt (fun t => (f t).read ℓ) (f'.read ℓ) t)
    (hw : ∀ ℓ, HasDerivAt (fun t => (f t).write ℓ) (f'.write ℓ) t)
    (hD : HasDerivAt (fun t => (f t).D) f'.D t) : HasDerivAt f f' t := by
  let e : Params A dIn dOut ≃L[ℝ] Params.Prod A dIn dOut :=
    Params.linearEquivProd.toContinuousLinearEquiv
  have key : HasDerivAt (fun t => e (f t)) (e f') t :=
    HasDerivAt.prodMk hE (HasDerivAt.prodMk (hasDerivAt_pi.2 hr)
      (HasDerivAt.prodMk (hasDerivAt_pi.2 hw) hD))
  exact e.symm.hasFDerivAt.comp_hasDerivAt t key

omit [Fintype T] [DecidableEq d] in
/-- A map into the parameters is smooth if its four components are. -/
theorem contDiff_params {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    {f : X → Params A dIn dOut} (hE : ContDiff ℝ n fun x => (f x).E)
    (hr : ∀ ℓ, ContDiff ℝ n fun x => (f x).read ℓ) (hw : ∀ ℓ, ContDiff ℝ n fun x => (f x).write ℓ)
    (hD : ContDiff ℝ n fun x => (f x).D) : ContDiff ℝ n f := by
  let e : Params A dIn dOut ≃L[ℝ] Params.Prod A dIn dOut :=
    Params.linearEquivProd.toContinuousLinearEquiv
  have key : ContDiff ℝ n (fun x => e (f x)) :=
    hE.prodMk ((contDiff_pi.2 hr).prodMk ((contDiff_pi.2 hw).prodMk hD))
  exact e.symm.contDiff.comp key

/-- A linear map on a space of finite dimension is smooth. -/
theorem contDiff_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞}
    (l : E →ₗ[ℝ] F) : ContDiff ℝ n l := by
  rw [← LinearMap.coe_toContinuousLinearMap' l]
  exact (LinearMap.toContinuousLinearMap l).contDiff

/-! ### The derivative -/

namespace Sharing

/-- The derivative of the scales along a direction `m` of the modulation: a fixed scale does not
move. -/
def scalesDir (c : Sharing L I G) (m : Modulation I G d) : Fin (L + 1) → d → ℝ :=
  fun ℓ => (c.scale ℓ).elim 0 m.1

/-- The derivative of the gates along a direction `m` of the modulation: a fixed gate does not move.
-/
def gatesDir (c : Sharing L I G) (m : Modulation I G d) : Fin L → d → ℝ :=
  fun ℓ => (c.gate ℓ).elim 0 m.2

omit [Fintype d] [DecidableEq d] [Fintype I] [Fintype G] in
theorem scales_add_smul (c : Sharing L I G) (m m' : Modulation I G d) (t : ℝ) (ℓ : Fin (L + 1)) :
    c.scales (m + t • m') ℓ = c.scales m ℓ + t • c.scalesDir m' ℓ := by
  unfold scales scalesDir
  cases c.scale ℓ with
  | none => simp only [Option.elim_none, smul_zero, add_zero]
  | some i => rfl

omit [Fintype d] [DecidableEq d] [Fintype I] [Fintype G] in
theorem gates_add_smul (c : Sharing L I G) (m m' : Modulation I G d) (t : ℝ) (ℓ : Fin L) :
    c.gates (m + t • m') ℓ = c.gates m ℓ + t • c.gatesDir m' ℓ := by
  unfold gates gatesDir
  cases c.gate ℓ with
  | none => simp only [Option.elim_none, smul_zero, add_zero]
  | some i => rfl

omit [DecidableEq d] in
/-- Every entry of a scale is a smooth function of the modulation. -/
theorem contDiff_scales {n : WithTop ℕ∞} (c : Sharing L I G) (ℓ : Fin (L + 1))
    (i : d) : ContDiff ℝ n fun m : Modulation I G d => c.scales m ℓ i := by
  unfold scales
  cases c.scale ℓ with
  | none => exact contDiff_const
  | some k =>
    exact contDiff_linear
      { toFun := fun m : Modulation I G d => m.1 k i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }

omit [DecidableEq d] in
/-- Every entry of a gate is a smooth function of the modulation. -/
theorem contDiff_gates {n : WithTop ℕ∞} (c : Sharing L I G) (ℓ : Fin L) (i : d) :
    ContDiff ℝ n fun m : Modulation I G d => c.gates m ℓ i := by
  unfold gates
  cases c.gate ℓ with
  | none => exact contDiff_const
  | some k =>
    exact contDiff_linear
      { toFun := fun m : Modulation I G d => m.2 k i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }

end Sharing

/-- **The derivative of the folded weights** at the timestep `j`, along the direction `η`: the left
sides of equations (8) to (11) of the paper. -/
def foldDir (c : Sharing L I G) (j : Fin S) (p η : ModParams A I G S dIn dOut) :
    Params A dIn dOut where
  E := η.1.E
  read ℓ := diagonal (c.scalesDir (η.2 j) ℓ.castSucc) * p.1.read ℓ
    + diagonal (c.scales (p.2 j) ℓ.castSucc) * η.1.read ℓ
  write ℓ := η.1.write ℓ * diagonal (c.gates (p.2 j) ℓ)
    + p.1.write ℓ * diagonal (c.gatesDir (η.2 j) ℓ)
  D := diagonal (c.scalesDir (η.2 j) (Fin.last L)) * p.1.D
    + diagonal (c.scales (p.2 j) (Fin.last L)) * η.1.D

omit [Fintype T] in
/-- The folded weights are a smooth function of the parameters: their entries are products of two
entries. -/
theorem contDiff_foldAt {n : WithTop ℕ∞} (c : Sharing L I G) (j : Fin S) :
    ContDiff ℝ n (foldAt (A := A) (dIn := dIn) (dOut := dOut) c j) := by
  have hm : ContDiff ℝ n fun p : ModParams A I G S dIn dOut => p.2 j :=
    contDiff_linear
      { toFun := fun p : ModParams A I G S dIn dOut => p.2 j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hs : ∀ ℓ i, ContDiff ℝ n fun p : ModParams A I G S dIn dOut => c.scales (p.2 j) ℓ i :=
    fun ℓ i => (c.contDiff_scales ℓ i).comp hm
  have hg : ∀ ℓ i, ContDiff ℝ n fun p : ModParams A I G S dIn dOut => c.gates (p.2 j) ℓ i :=
    fun ℓ i => (c.contDiff_gates ℓ i).comp hm
  refine contDiff_params ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_
  · exact contDiff_linear
      { toFun := fun p : ModParams A I G S dIn dOut => p.1.E
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  · refine contDiff_pi.2 fun i => contDiff_pi.2 fun k => ?_
    simp only [foldAt, fold, Matrix.diagonal_mul]
    exact (hs _ i).mul (contDiff_linear
      { toFun := fun p : ModParams A I G S dIn dOut => p.1.read ℓ i k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })
  · refine contDiff_pi.2 fun i => contDiff_pi.2 fun k => ?_
    simp only [foldAt, fold, Matrix.mul_diagonal]
    exact ContDiff.mul (contDiff_linear
      { toFun := fun p : ModParams A I G S dIn dOut => p.1.write ℓ i k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }) (hg _ k)
  · refine contDiff_pi.2 fun i => contDiff_pi.2 fun k => ?_
    simp only [foldAt, fold, Matrix.diagonal_mul]
    exact (hs _ i).mul (contDiff_linear
      { toFun := fun p : ModParams A I G S dIn dOut => p.1.D i k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })

/-- The line `t ↦ a + t b` has the derivative `b`. -/
private theorem hasDerivAt_line (a b : ℝ) : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a

/-- The product of two lines has the derivative `a' b + a b'` at `0`. -/
private theorem hasDerivAt_line_mul (a a' b b' : ℝ) :
    HasDerivAt (fun t : ℝ => (a + t * a') * (b + t * b')) (a' * b + a * b') 0 := by
  have h := (hasDerivAt_line a a').fun_mul (hasDerivAt_line b b')
  simpa using h

omit [Fintype T] in
/-- **`foldDir` is the derivative of the folded weights.** -/
theorem fderiv_foldAt (c : Sharing L I G) (j : Fin S) (p η : ModParams A I G S dIn dOut) :
    fderiv ℝ (foldAt c j) p η = foldDir c j p η := by
  -- along the line through `p` in the direction `η`
  have hd : DifferentiableAt ℝ (foldAt (A := A) (dIn := dIn) (dOut := dOut) c j) p :=
    ((contDiff_foldAt (n := 1) c j).differentiable one_ne_zero) p
  have hl : HasDerivAt (fun t : ℝ => p + t • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add p
  have h1 : HasDerivAt (fun t : ℝ => foldAt c j (p + t • η)) (fderiv ℝ (foldAt c j) p η) 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  refine h1.unique (hasDerivAt_params ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_)
  · -- `E`
    refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun k => ?_
    exact hasDerivAt_line (p.1.E i k) (η.1.E i k)
  · -- the reads
    refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun k => ?_
    have h := hasDerivAt_line_mul (c.scales (p.2 j) ℓ.castSucc i) (c.scalesDir (η.2 j) ℓ.castSucc i)
      (p.1.read ℓ i k) (η.1.read ℓ i k)
    simp only [foldDir, Matrix.add_apply, Matrix.diagonal_mul]
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    show (diagonal (c.scales (p.2 j + t • η.2 j) ℓ.castSucc)
      * (p.1.read ℓ + t • η.1.read ℓ)) i k = _
    rw [Matrix.diagonal_mul, c.scales_add_smul]
    rfl
  · -- the writes
    refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun k => ?_
    have h := hasDerivAt_line_mul (p.1.write ℓ i k) (η.1.write ℓ i k) (c.gates (p.2 j) ℓ k)
      (c.gatesDir (η.2 j) ℓ k)
    simp only [foldDir, Matrix.add_apply, Matrix.mul_diagonal]
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    show ((p.1.write ℓ + t • η.1.write ℓ) * diagonal (c.gates (p.2 j + t • η.2 j) ℓ)) i k = _
    rw [Matrix.mul_diagonal, c.gates_add_smul]
    rfl
  · -- the readout
    refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun k => ?_
    have h := hasDerivAt_line_mul (c.scales (p.2 j) (Fin.last L) i)
      (c.scalesDir (η.2 j) (Fin.last L) i) (p.1.D i k) (η.1.D i k)
    simp only [foldDir, Matrix.add_apply, Matrix.diagonal_mul]
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    show (diagonal (c.scales (p.2 j + t • η.2 j) (Fin.last L)) * (p.1.D + t • η.1.D)) i k = _
    rw [Matrix.diagonal_mul, c.scales_add_smul]
    rfl

/-- The modulation `m` has no zero entry. -/
def Modulation.NeZero (m : Modulation I G d) : Prop :=
  (∀ i k, m.1 i k ≠ 0) ∧ ∀ i k, m.2 i k ≠ 0

omit [Fintype d] [DecidableEq d] [Fintype I] [Fintype G] in
theorem Sharing.scales_ne_zero (c : Sharing L I G) {m : Modulation I G d} (hm : m.NeZero)
    (ℓ : Fin (L + 1)) (k : d) : c.scales m ℓ k ≠ 0 := by
  unfold Sharing.scales
  cases c.scale ℓ with
  | none => exact one_ne_zero
  | some i => exact hm.1 i k

omit [Fintype d] [DecidableEq d] [Fintype I] [Fintype G] in
theorem Sharing.gates_ne_zero (c : Sharing L I G) {m : Modulation I G d} (hm : m.NeZero)
    (ℓ : Fin L) (k : d) : c.gates m ℓ k ≠ 0 := by
  unfold Sharing.gates
  cases c.gate ℓ with
  | none => exact one_ne_zero
  | some i => exact hm.2 i k

omit [Fintype T] [Fintype dIn] [Fintype dOut] [Fintype I] [Fintype G] in
/-- **The folded weights are a submersion** "wherever the modulation has no zero entry": the weights
alone reach every direction. -/
theorem foldDir_surjective (c : Sharing L I G) (j : Fin S) {p : ModParams A I G S dIn dOut}
    (hp : (p.2 j).NeZero) : Function.Surjective (foldDir c j p) := by
  intro ξ
  refine ⟨(⟨ξ.E, fun ℓ => diagonal (fun k => (c.scales (p.2 j) ℓ.castSucc k)⁻¹) * ξ.read ℓ,
    fun ℓ => ξ.write ℓ * diagonal (fun k => (c.gates (p.2 j) ℓ k)⁻¹),
    diagonal (fun k => (c.scales (p.2 j) (Fin.last L) k)⁻¹) * ξ.D⟩, 0), ?_⟩
  have hs0 : ∀ ℓ, c.scalesDir (0 : Modulation I G d) ℓ = 0 := fun ℓ => by
    unfold Sharing.scalesDir; cases c.scale ℓ <;> rfl
  have hg0 : ∀ ℓ, c.gatesDir (0 : Modulation I G d) ℓ = 0 := fun ℓ => by
    unfold Sharing.gatesDir; cases c.gate ℓ <;> rfl
  refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) ?_
  · show diagonal (c.scalesDir (0 : Modulation I G d) ℓ.castSucc) * _
      + diagonal (c.scales (p.2 j) ℓ.castSucc) * (diagonal _ * ξ.read ℓ) = _
    rw [hs0, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    ext i k
    simp [Matrix.diagonal_mul, mul_inv_cancel₀ (c.scales_ne_zero hp ℓ.castSucc i)]
  · show (ξ.write ℓ * diagonal _) * diagonal (c.gates (p.2 j) ℓ)
      + _ * diagonal (c.gatesDir (0 : Modulation I G d) ℓ) = _
    rw [hg0, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    ext i k
    simp [Matrix.mul_diagonal, inv_mul_cancel₀ (c.gates_ne_zero hp ℓ k)]
  · show diagonal (c.scalesDir (0 : Modulation I G d) (Fin.last L)) * _
      + diagonal (c.scales (p.2 j) (Fin.last L)) * (diagonal _ * ξ.D) = _
    rw [hs0, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    ext i k
    simp [Matrix.diagonal_mul, mul_inv_cancel₀ (c.scales_ne_zero hp (Fin.last L) i)]

/-! ### Flat directions -/

/-- **Flat at `S` timesteps means flat at every timestep:** a direction `η` is flat for the network
at `S` timesteps if and only if for every `j` the direction of the folded weights is flat for the
network without conditioning. -/
theorem mem_flatOn_modFam {M : Fin L → Matrix d d ℝ} (c : Sharing L I G)
    (hA : ∀ (x : Matrix T dIn ℝ), Differentiable ℝ (fun θ : Params A dIn dOut => eval A M θ x))
    {p η : ModParams A I G S dIn dOut} :
    η ∈ flatOn (modFam A M c) p ↔ ∀ j, foldDir c j p η ∈ flat A M (foldAt c j p) := by
  have key : ∀ (j : Fin S) (x : Matrix T dIn ℝ), fderiv ℝ (fun q => modFam A M c q (j, x)) p η
      = fderiv ℝ (fun θ : Params A dIn dOut => eval A M θ x) (foldAt c j p) (foldDir c j p η) := by
    intro j x
    have h : (fun q : ModParams A I G S dIn dOut => modFam A M c q (j, x))
        = (fun θ : Params A dIn dOut => eval A M θ x) ∘ foldAt c j :=
      funext fun q => modFam_eq A M c q (j, x)
    rw [h, fderiv_comp p (hA x _)
      (((contDiff_foldAt (n := 1) c j).differentiable one_ne_zero) p),
      ContinuousLinearMap.comp_apply, fderiv_foldAt]
  rw [mem_flatOn]
  constructor
  · intro h j
    rw [flat_eq_flatOn, mem_flatOn]
    exact fun x => (key j x).symm.trans (h (j, x))
  · intro h z
    have hj := h z.1
    rw [flat_eq_flatOn, mem_flatOn] at hj
    exact (key z.1 z.2).trans (hj z.2)

end Diffusion
