import Diffusion.Modulated.Generic

/-!
# The functional dimension of modulated networks, for abstract layers

Paper, **Theorem 2** (Functional dimension of modulated transformers): "Let the layers of (2) be
attention, `tanh`, GELU, SwiGLU or GeGLU layers, in any number `L` and in any order (scope in
Appendix A). For almost all parameters the functional dimension at two or more timesteps is `Params
- K - layer symmetries`, with and without skips. At one timestep, `d (d - 1)/2` further parameters
are redundant with skips, and `(L + 1) d (d - 1)/2` without."

Here the layers are abstract. The proof uses of an architecture `A` with the matrices `M` on the
stream:

* the functional dimension of the network without conditioning at almost all weights, (F2) of the
  paper: the number of weights minus the dimension of a space `𝒳` of changes of basis minus the
  layer symmetries;
* the layer symmetries as linear spaces (`LayerSyms`), and that the read of every layer is rigid at
  one choice of the weights and of two scales (`Rigid`).

The two cases are `skipless` (`M = 0`, `𝒳` all families of antisymmetric matrices) and `residual`
(`M = 1`, `𝒳` the constant families).

* `ae_flatOn_modFam_skipless`, `ae_flatOn_modFam_residual`: at two or more timesteps the flat
  directions are the rescalings and the layer symmetries; `finrank_range_symLin`: their number.
* `ae_funDimOn_modFam_one`: one timestep, both cases.
-/

namespace Diffusion

open Matrix Skips MeasureTheory
open HyperLatent (Generically)
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {A : Arch T d L} {I G : Type*} [Fintype I] [Fintype G] {S : ℕ}

/-! ### The number of parameters -/

omit [DecidableEq d] in
/-- **The number `K` of entries of a modulation.** -/
theorem finrank_modulation : Module.finrank ℝ (Modulation I G d)
    = Fintype.card d * (Fintype.card I + Fintype.card G) := by
  have h : ∀ (J : Type _) [Fintype J], Module.finrank ℝ (J → d → ℝ)
      = Fintype.card J * Fintype.card d := by
    intro J _
    rw [Module.finrank_pi_fintype]
    simp
  have h1 : Module.finrank ℝ (Modulation I G d) = Module.finrank ℝ (I → d → ℝ)
      + Module.finrank ℝ (G → d → ℝ) := Module.finrank_prod
  have h2 : Module.finrank ℝ (G → d → ℝ) = Fintype.card G * Fintype.card d := by
    rw [Module.finrank_pi_fintype]
    simp
  rw [h1, h, h2]
  ring

omit [Fintype T] [DecidableEq d] in
/-- **The number of parameters:** "`Params` then counts the weights and `S · K` further numbers." -/
theorem finrank_modParams : Module.finrank ℝ (ModParams A I G S dIn dOut)
    = Module.finrank ℝ (Params A dIn dOut)
      + S * (Fintype.card d * (Fintype.card I + Fintype.card G)) := by
  have h : Module.finrank ℝ (Fin S → Modulation I G d)
      = S * (Fintype.card d * (Fintype.card I + Fintype.card G)) := by
    rw [Module.finrank_pi_fintype]
    simp only [finrank_modulation, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  rw [← h]
  exact Module.finrank_prod

/-! ### The rescalings and layer symmetries as a space of flat directions -/

omit [Fintype T] [Fintype dIn] [Fintype dOut] [Fintype I] [Fintype G] in
/-- **Folded into the weights of a timestep, rescalings cancel,** and the layer symmetries remain.
-/
theorem foldDir_symDir (c : Sharing L I G) (Y : LayerSyms A) (p : ModParams A I G S dIn dOut)
    (l : Modulation I G d) (X : ∀ ℓ, Y.alg ℓ) (j : Fin S) :
    foldDir c j p (symDir c Y p l X) = inDir (foldAt c j p) fun ℓ => (X ℓ).1 := by
  have hs : ∀ ℓ a, c.scalesDir ((symDir c Y p l X).2 j) ℓ a
      = c.scalesDir l ℓ a * c.scales (p.2 j) ℓ a := by
    intro ℓ a
    unfold Sharing.scalesDir Sharing.scales
    cases c.scale ℓ with
    | none => simp
    | some i => rfl
  have hg : ∀ ℓ a, c.gatesDir ((symDir c Y p l X).2 j) ℓ a
      = c.gatesDir l ℓ a * c.gates (p.2 j) ℓ a := by
    intro ℓ a
    unfold Sharing.gatesDir Sharing.gates
    cases c.gate ℓ with
    | none => simp
    | some i => rfl
  refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) ?_
  · ext a k
    show (diagonal (c.scalesDir ((symDir c Y p l X).2 j) ℓ.castSucc) * p.1.read ℓ
      + diagonal (c.scales (p.2 j) ℓ.castSucc) * (p.1.read ℓ * (X ℓ).1.1
        - diagonal (c.scalesDir l ℓ.castSucc) * p.1.read ℓ)) a k
      = (diagonal (c.scales (p.2 j) ℓ.castSucc) * p.1.read ℓ * (X ℓ).1.1) a k
    rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.sub_apply,
      Matrix.diagonal_mul, Matrix.mul_assoc, Matrix.diagonal_mul, hs]
    ring
  · ext b a
    show ((-((X ℓ).1.2 * p.1.write ℓ) - p.1.write ℓ * diagonal (c.gatesDir l ℓ))
        * diagonal (c.gates (p.2 j) ℓ)
      + p.1.write ℓ * diagonal (c.gatesDir ((symDir c Y p l X).2 j) ℓ)) b a
      = (-((X ℓ).1.2 * (p.1.write ℓ * diagonal (c.gates (p.2 j) ℓ)))) b a
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.sub_apply,
      Matrix.mul_diagonal, Matrix.neg_apply, Matrix.neg_apply, ← Matrix.mul_assoc,
      Matrix.mul_diagonal, hg]
    ring
  · ext a k
    show (diagonal (c.scalesDir ((symDir c Y p l X).2 j) (Fin.last L)) * p.1.D
      + diagonal (c.scales (p.2 j) (Fin.last L))
        * -(diagonal (c.scalesDir l (Fin.last L)) * p.1.D)) a k = 0
    rw [Matrix.add_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.neg_apply,
      Matrix.diagonal_mul, hs]
    ring

/-- The direction `symDir` is linear in the rescalings and layer symmetries. -/
noncomputable def symLin (c : Sharing L I G) (Y : LayerSyms A) (p : ModParams A I G S dIn dOut) :
    (Modulation I G d × ∀ ℓ, Y.alg ℓ) →ₗ[ℝ] ModParams A I G S dIn dOut where
  toFun q := symDir c Y p q.1 q.2
  map_add' q q' := by
    have hs : ∀ ℓ a, c.scalesDir (q.1 + q'.1) ℓ a = c.scalesDir q.1 ℓ a + c.scalesDir q'.1 ℓ a := by
      intro ℓ a
      unfold Sharing.scalesDir
      cases c.scale ℓ with
      | none => simp
      | some i => rfl
    have hg : ∀ ℓ a, c.gatesDir (q.1 + q'.1) ℓ a = c.gatesDir q.1 ℓ a + c.gatesDir q'.1 ℓ a := by
      intro ℓ a
      unfold Sharing.gatesDir
      cases c.gate ℓ with
      | none => simp
      | some i => rfl
    refine Prod.ext (Params.ext' (add_zero _).symm (fun ℓ => ?_) (fun ℓ => ?_) ?_)
      (funext fun j => Prod.ext (funext fun i => funext fun a => ?_)
        (funext fun i => funext fun a => ?_))
    · ext a k
      show (p.1.read ℓ * ((q.2 ℓ).1.1 + (q'.2 ℓ).1.1)
        - diagonal (c.scalesDir (q.1 + q'.1) ℓ.castSucc) * p.1.read ℓ) a k
        = (p.1.read ℓ * (q.2 ℓ).1.1 - diagonal (c.scalesDir q.1 ℓ.castSucc) * p.1.read ℓ) a k
          + (p.1.read ℓ * (q'.2 ℓ).1.1 - diagonal (c.scalesDir q'.1 ℓ.castSucc) * p.1.read ℓ) a k
      simp only [Matrix.sub_apply, Matrix.mul_add, Matrix.add_apply, Matrix.diagonal_mul, hs]
      ring
    · ext b a
      show (-(((q.2 ℓ).1.2 + (q'.2 ℓ).1.2) * p.1.write ℓ)
        - p.1.write ℓ * diagonal (c.gatesDir (q.1 + q'.1) ℓ)) b a
        = (-((q.2 ℓ).1.2 * p.1.write ℓ) - p.1.write ℓ * diagonal (c.gatesDir q.1 ℓ)) b a
          + (-((q'.2 ℓ).1.2 * p.1.write ℓ) - p.1.write ℓ * diagonal (c.gatesDir q'.1 ℓ)) b a
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_mul, Matrix.add_apply,
        Matrix.mul_diagonal, hg]
      ring
    · ext a k
      show (-(diagonal (c.scalesDir (q.1 + q'.1) (Fin.last L)) * p.1.D)) a k
        = (-(diagonal (c.scalesDir q.1 (Fin.last L)) * p.1.D)) a k
          + (-(diagonal (c.scalesDir q'.1 (Fin.last L)) * p.1.D)) a k
      simp only [Matrix.neg_apply, Matrix.diagonal_mul, hs]
      ring
    · exact add_mul _ _ _
    · exact add_mul _ _ _
  map_smul' t q := by
    have hs : ∀ ℓ a, c.scalesDir (t • q.1) ℓ a = t * c.scalesDir q.1 ℓ a := by
      intro ℓ a
      unfold Sharing.scalesDir
      cases c.scale ℓ with
      | none => simp
      | some i => rfl
    have hg : ∀ ℓ a, c.gatesDir (t • q.1) ℓ a = t * c.gatesDir q.1 ℓ a := by
      intro ℓ a
      unfold Sharing.gatesDir
      cases c.gate ℓ with
      | none => simp
      | some i => rfl
    refine Prod.ext (Params.ext' (smul_zero _).symm (fun ℓ => ?_) (fun ℓ => ?_) ?_)
      (funext fun j => Prod.ext (funext fun i => funext fun a => ?_)
        (funext fun i => funext fun a => ?_))
    · ext a k
      show (p.1.read ℓ * (t • (q.2 ℓ).1.1)
        - diagonal (c.scalesDir (t • q.1) ℓ.castSucc) * p.1.read ℓ) a k
        = t * (p.1.read ℓ * (q.2 ℓ).1.1 - diagonal (c.scalesDir q.1 ℓ.castSucc) * p.1.read ℓ) a k
      simp only [Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_apply, Matrix.diagonal_mul, hs,
        smul_eq_mul]
      ring
    · ext b a
      show (-((t • (q.2 ℓ).1.2) * p.1.write ℓ)
        - p.1.write ℓ * diagonal (c.gatesDir (t • q.1) ℓ)) b a
        = t * (-((q.2 ℓ).1.2 * p.1.write ℓ) - p.1.write ℓ * diagonal (c.gatesDir q.1 ℓ)) b a
      simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_mul, Matrix.smul_apply,
        Matrix.mul_diagonal, hg, smul_eq_mul]
      ring
    · ext a k
      show (-(diagonal (c.scalesDir (t • q.1) (Fin.last L)) * p.1.D)) a k
        = t * (-(diagonal (c.scalesDir q.1 (Fin.last L)) * p.1.D)) a k
      simp only [Matrix.neg_apply, Matrix.diagonal_mul, hs]
      ring
    · exact mul_assoc _ _ _
    · exact mul_assoc _ _ _

omit [Fintype T] [Fintype dIn] [Fintype I] [Fintype G] in
/-- "They are independent, since the `K` rescalings are independent at the modulation, where the
layer symmetries vanish." -/
theorem symLin_injective {c : Sharing L I G} {Y : LayerSyms A} {p : ModParams A I G S dIn dOut}
    (hp : GoodAt c Y p) (j₀ : Fin S) : Function.Injective (symLin c Y p) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  have h : symDir c Y p q.1 q.2 = 0 := LinearMap.mem_ker.1 hq
  -- the modulation at the timestep `j₀` moves along `λ ⊙ m`
  have h2 : ((symDir c Y p q.1 q.2).2 j₀) = 0 := by rw [h]; rfl
  have h3 : q.1 = 0 := by
    refine Prod.ext (funext fun i => funext fun a => ?_) (funext fun i => funext fun a => ?_)
    · have h4 : q.1.1 i a * (p.2 j₀).1 i a = 0 :=
        congrFun (congrFun (congrArg Prod.fst h2) i) a
      exact (mul_eq_zero.1 h4).resolve_right ((hp.ne_zero j₀).1 i a)
    · have h4 : q.1.2 i a * (p.2 j₀).2 i a = 0 :=
        congrFun (congrFun (congrArg Prod.snd h2) i) a
      exact (mul_eq_zero.1 h4).resolve_right ((hp.ne_zero j₀).2 i a)
  refine Prod.ext h3 (funext fun ℓ => ?_)
  -- so the read of layer `ℓ` moves along `W_read X`
  have h5 : p.1.read ℓ * (q.2 ℓ).1.1 - diagonal (c.scalesDir q.1 ℓ.castSucc) * p.1.read ℓ = 0 :=
    congrArg (fun z : ModParams A I G S dIn dOut => z.1.read ℓ) h
  have h6 : c.scalesDir q.1 ℓ.castSucc = 0 := by
    rw [h3]; unfold Sharing.scalesDir; cases c.scale ℓ.castSucc <;> rfl
  refine Subtype.ext (hp.rigid₀ ℓ 0 _ (q.2 ℓ).2 fun a k => ?_).2
  have h7 := congrFun (congrFun h5 a) k
  rw [Matrix.sub_apply, Matrix.diagonal_mul, h6] at h7
  simp only [Pi.zero_apply, zero_mul, sub_zero] at h7 ⊢
  exact h7.symm

/-- **The flat directions** at good parameters, for two or more timesteps, are the sums of
rescalings and layer symmetries. Here `hzero` is the step of the proof that excludes the changes of
basis. -/
theorem flatOn_modFam_eq (hf : ∀ ℓ, Differentiable ℝ (A.f ℓ)) (hχ : Differentiable ℝ A.χ)
    {M : Fin L → Matrix d d ℝ} {c : Sharing L I G} {Y : LayerSyms A}
    {p : ModParams A I G S dIn dOut} (hp : GoodAt c Y p)
    (𝒳 : Submodule ℝ (Fin (L + 1) → Matrix d d ℝ))
    (hplain : ∀ j, ∀ ξ ∈ flat A M (foldAt c j p), ∃ Ξ ∈ 𝒳, ∃ X : ∀ ℓ, Y.alg ℓ,
      ξ = cobDir (foldAt c j p) Ξ + inDir (foldAt c j p) fun ℓ => (X ℓ).1)
    (hzero : ∀ (η : ModParams A I G S dIn dOut) (Ξ : Fin S → Fin (L + 1) → Matrix d d ℝ)
      (X : Fin S → ∀ ℓ, Y.alg ℓ), (∀ j, Ξ j ∈ 𝒳) → (∀ j, foldDir c j p η
        = cobDir (foldAt c j p) (Ξ j) + inDir (foldAt c j p) fun ℓ => (X j ℓ).1) →
      ∀ ℓ j, Ξ j ℓ = 0) (j₀ : Fin S) :
    flatOn (modFam A M c) p = LinearMap.range (symLin c Y p) := by
  have hA := fun x : Matrix T dIn ℝ => differentiable_eval (S := M) (dOut := dOut) hf hχ x
  refine le_antisymm (fun η hη => ?_) ?_
  · -- a flat direction is a rescaling and a layer symmetry
    have h1 := (mem_flatOn_modFam c hA).1 hη
    choose Ξ hΞ X hX using fun j => hplain j _ (h1 j)
    obtain ⟨l, X', h2⟩ := exists_symDir_of_zero hp hX (hzero η Ξ X hΞ hX) j₀
    exact ⟨(l, X'), h2.symm⟩
  · rintro _ ⟨q, rfl⟩
    refine (mem_flatOn_modFam c hA).2 fun j => ?_
    show foldDir c j p (symDir c Y p q.1 q.2) ∈ _
    rw [foldDir_symDir]
    exact inDir_mem_flat hf hχ Y M _ fun ℓ => (q.2 ℓ).2

omit [Fintype T] [Fintype dIn] in
/-- **Their dimension** is `K` plus that of the layer symmetries. -/
theorem finrank_range_symLin {c : Sharing L I G} {Y : LayerSyms A} {p : ModParams A I G S dIn dOut}
    (hp : GoodAt c Y p) (j₀ : Fin S) : Module.finrank ℝ (LinearMap.range (symLin c Y p))
      = Fintype.card d * (Fintype.card I + Fintype.card G)
        + ∑ ℓ, Module.finrank ℝ (Y.alg ℓ) := by
  have h1 : Module.finrank ℝ (∀ ℓ, Y.alg ℓ) = ∑ ℓ, Module.finrank ℝ (Y.alg ℓ) :=
    Module.finrank_pi_fintype ℝ
  have h2 : Module.finrank ℝ (Modulation I G d × ∀ ℓ, Y.alg ℓ)
      = Module.finrank ℝ (Modulation I G d) + Module.finrank ℝ (∀ ℓ, Y.alg ℓ) := Module.finrank_prod
  rw [LinearMap.finrank_range_of_inj (symLin_injective hp j₀), h2, finrank_modulation, h1]

/-- The outputs of the modulated network are differentiable in the parameters. -/
theorem differentiableAt_modFam (hf : ∀ ℓ, Differentiable ℝ (A.f ℓ)) (hχ : Differentiable ℝ A.χ)
    (M : Fin L → Matrix d d ℝ) (c : Sharing L I G) (p : ModParams A I G S dIn dOut)
    (z : Fin S × Matrix T dIn ℝ) : DifferentiableAt ℝ (fun q => modFam A M c q z) p := by
  have h4 : (fun q : ModParams A I G S dIn dOut => modFam A M c q z)
      = (fun θ : Params A dIn dOut => eval A M θ z.2) ∘ foldAt c z.1 :=
    funext fun q => modFam_eq A M c q z
  rw [h4]
  exact ((differentiable_eval (S := M) (dOut := dOut) hf hχ z.2) _).comp p
    (((contDiff_foldAt (n := 1) c z.1).differentiable one_ne_zero) p)

/-! ### Almost all parameters -/

omit [Fintype T] [Fintype dOut] in
/-- The conditions at which the directions of the changes of basis and of the layer symmetries are
independent for the network without conditioning. -/
private theorem independent_of_rank {Y : LayerSyms A} {θ : Params A dIn dOut}
    (hE : θ.E.rank = Fintype.card d) (hw : ∀ ℓ, (θ.write ℓ).rank = Fintype.card d)
    (hr : ∀ ℓ, Rigid₀ (Y.alg ℓ) (θ.read ℓ)) (Ξ : Fin (L + 1) → Matrix d d ℝ) (X : ∀ ℓ, Y.alg ℓ)
    (h : cobDir θ Ξ + inDir θ (fun ℓ => (X ℓ).1) = 0) : Ξ = 0 ∧ X = 0 := by
  -- behind a hidden state without a change of basis there is no layer symmetry
  have hX : ∀ ℓ, Ξ ℓ.castSucc = 0 → X ℓ = 0 := by
    intro ℓ h0
    refine Subtype.ext (hr ℓ 0 _ (X ℓ).2 fun a k => ?_).2
    have h1 : -(Ξ ℓ.castSucc * θ.read ℓ) + θ.read ℓ * (X ℓ).1.1 = 0 :=
      congrArg (fun z : Params A dIn dOut => z.read ℓ) h
    rw [h0, Matrix.zero_mul, neg_zero, zero_add] at h1
    rw [h1, Pi.zero_apply, zero_mul, Matrix.zero_apply]
  have key : ∀ ℓ : Fin (L + 1), Ξ ℓ = 0 := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      obtain ⟨B, hB⟩ : ∃ B : Matrix d dIn ℝ, B * θ.E = 1 :=
        Matrix.vecMul_surjective_iff_exists_left_inverse.1
          (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
      have h1 : θ.E * Ξ 0 + 0 = 0 := congrArg Params.E h
      rw [add_zero] at h1
      rw [← Matrix.one_mul (Ξ 0), ← hB, Matrix.mul_assoc, h1, Matrix.mul_zero]
    | succ ℓ ih =>
      obtain ⟨B, hB⟩ : ∃ B : Matrix d (A.w ℓ) ℝ, B * θ.write ℓ = 1 :=
        Matrix.vecMul_surjective_iff_exists_left_inverse.1
          (Matrix.vecMul_surjective_iff_rank_eq_card.2 (hw ℓ))
      have h1 : θ.write ℓ * Ξ ℓ.succ + -((X ℓ).1.2 * θ.write ℓ) = 0 :=
        congrArg (fun z : Params A dIn dOut => z.write ℓ) h
      have h2 : ((X ℓ).1.2 : Matrix (A.w ℓ) (A.w ℓ) ℝ) = 0 := by rw [hX ℓ ih]; rfl
      rw [h2, Matrix.zero_mul, neg_zero, add_zero] at h1
      rw [← Matrix.one_mul (Ξ ℓ.succ), ← hB, Matrix.mul_assoc, h1, Matrix.mul_zero]
  exact ⟨funext key, funext fun ℓ => hX ℓ (key ℓ.castSucc)⟩

/-- The measurable sets of the parameters are the Borel sets. -/
instance : BorelSpace (ModParams A I G S dIn dOut) := by
  have : BorelSpace (Fin S → Modulation I G d) :=
    Pi.borelSpace (X := fun _ : Fin S => Modulation I G d)
  exact (Prod.borelSpace : BorelSpace (Params A dIn dOut × (Fin S → Modulation I G d)))

/-- **"For almost all parameters, the weights at every `t_j` are generic for (1)":** at almost all
parameters the flat directions of the network without conditioning at the folded weights of every
timestep are those of the changes of basis and of the layer symmetries. -/
theorem ae_plain (hf : ∀ ℓ, Differentiable ℝ (A.f ℓ)) (hχ : Differentiable ℝ A.χ)
    (c : Sharing L I G) (Y : LayerSyms A) (M : Fin L → Matrix d d ℝ)
    (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hw : ∀ ℓ, Fintype.card d ≤ Fintype.card (A.w ℓ))
    (hr : ∀ ℓ, ∃ W s₁ s₂, Rigid (d := d) (Y.alg ℓ) W s₁ s₂)
    (𝒳 : Submodule ℝ (Fin (L + 1) → Matrix d d ℝ))
    (h𝒳 : ∀ (θ : Params A dIn dOut), ∀ Ξ ∈ 𝒳, cobDir θ Ξ ∈ flat A M θ)
    (ν : Measure (Params A dIn dOut)) [ν.IsAddHaarMeasure]
    (hF2 : ∀ᵐ θ ∂ν, funDim A M θ + (Module.finrank ℝ 𝒳 + ∑ ℓ, Module.finrank ℝ (Y.alg ℓ))
      = Module.finrank ℝ (Params A dIn dOut))
    (μ : Measure (ModParams A I G S dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, (∀ j, (p.2 j).NeZero) → ∀ j, ∀ ξ ∈ flat A M (foldAt c j p), ∃ Ξ ∈ 𝒳,
      ∃ X : ∀ ℓ, Y.alg ℓ, ξ = cobDir (foldAt c j p) Ξ + inDir (foldAt c j p) fun ℓ => (X ℓ).1 := by
  -- the weights at which the network without conditioning has no other flat directions
  have hE : Generically fun θ : Params A dIn dOut => θ.E.rank = Fintype.card d :=
    comp_linear (generically_rank_cols hdIn)
      { toFun := fun θ : Params A dIn dOut => θ.E
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun E => ⟨⟨E, 0, 0, 0⟩, rfl⟩
  have hW : Generically fun θ : Params A dIn dOut => ∀ ℓ, (θ.write ℓ).rank = Fintype.card d :=
    Generically.all fun ℓ => comp_linear (generically_rank_cols (hw ℓ))
      { toFun := fun θ : Params A dIn dOut => θ.write ℓ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun W => ⟨⟨0, 0, Pi.single (M := fun ℓ => Matrix (A.w ℓ) d ℝ) ℓ W, 0⟩,
        Pi.single_eq_same (M := fun ℓ => Matrix (A.w ℓ) d ℝ) ℓ W⟩
  have hR : Generically fun θ : Params A dIn dOut => ∀ ℓ, Rigid₀ (Y.alg ℓ) (θ.read ℓ) :=
    Generically.all fun ℓ => comp_linear
      (generically_rigid₀ (Y.alg ℓ) (by obtain ⟨W, s₁, s₂, h⟩ := hr ℓ; exact ⟨W, h.rigid₀⟩))
      { toFun := fun θ : Params A dIn dOut => θ.read ℓ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      fun W => ⟨⟨0, Pi.single (M := fun ℓ => Matrix d (A.r ℓ) ℝ) ℓ W, 0, 0⟩,
        Pi.single_eq_same (M := fun ℓ => Matrix d (A.r ℓ) ℝ) ℓ W⟩
  have h1 : ∀ᵐ θ ∂ν, ∀ ξ ∈ flat A M θ, ∃ Ξ ∈ 𝒳, ∃ X : ∀ ℓ, Y.alg ℓ,
      ξ = cobDir θ Ξ + inDir θ fun ℓ => (X ℓ).1 := by
    filter_upwards [hF2, ((hE.and hW).and hR).ae ν] with θ h2 h3 ξ hξ
    exact exists_of_mem_flat hf hχ Y M θ 𝒳 (h𝒳 θ)
      (fun Ξ _ X h => independent_of_rank h3.1.1 h3.1.2 h3.2 Ξ X h) h2 hξ
  -- the folded weights are a submersion where the modulation has no zero entry
  have h2 : ∀ j : Fin S, ∀ᵐ p ∂μ, (p.2 j).NeZero → ∀ ξ ∈ flat A M (foldAt c j p), ∃ Ξ ∈ 𝒳,
      ∃ X : ∀ ℓ, Y.alg ℓ, ξ = cobDir (foldAt c j p) Ξ
        + inDir (foldAt c j p) fun ℓ => (X ℓ).1 := by
    intro j
    have hopen : IsOpen {p : ModParams A I G S dIn dOut | (p.2 j).NeZero} := by
      have h3 : {p : ModParams A I G S dIn dOut | (p.2 j).NeZero}
          = (⋂ i, ⋂ k, {p | (p.2 j).1 i k ≠ 0}) ∩ ⋂ i, ⋂ k, {p | (p.2 j).2 i k ≠ 0} := by
        ext p
        simp only [Modulation.NeZero, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      rw [h3]
      refine IsOpen.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k => ?_)
        (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k => ?_)
      · exact isOpen_ne_fun (by fun_prop) continuous_const
      · exact isOpen_ne_fun (by fun_prop) continuous_const
    exact ae_of_submersion ν μ hopen (contDiff_foldAt (n := 1) c j).contDiffOn
      (fun p hp ξ => by
        obtain ⟨η, hη⟩ := foldDir_surjective c j hp ξ
        exact ⟨η, (fderiv_foldAt c j p η).trans hη⟩) h1
  filter_upwards [ae_all_iff.2 h2] with p hp hne j
  exact hp j (hne j)

/-- **The flat directions at two or more timesteps, with the step that excludes the changes of basis
as a hypothesis:** `hzero` says that at good parameters the matrices `Ξ^j_ℓ` of equations (7) to
(10) vanish. -/
private theorem ae_flatOn_modFam_of_zero (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hχ : Differentiable ℝ A.χ) (c : Sharing L I G) (Y : LayerSyms A) (M : Fin L → Matrix d d ℝ)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hw : ∀ ℓ, Fintype.card d ≤ Fintype.card (A.w ℓ))
    (hr : ∀ ℓ, ∃ W s₁ s₂, Rigid (d := d) (Y.alg ℓ) W s₁ s₂)
    (𝒳 : Submodule ℝ (Fin (L + 1) → Matrix d d ℝ))
    (h𝒳 : ∀ (θ : Params A dIn dOut), ∀ Ξ ∈ 𝒳, cobDir θ Ξ ∈ flat A M θ)
    (hzero : ∀ p : ModParams A I G S dIn dOut, GoodAt c Y p →
      ∀ (η : ModParams A I G S dIn dOut) (Ξ : Fin S → Fin (L + 1) → Matrix d d ℝ)
      (X : Fin S → ∀ ℓ, Y.alg ℓ), (∀ j, Ξ j ∈ 𝒳) → (∀ j, foldDir c j p η
        = cobDir (foldAt c j p) (Ξ j) + inDir (foldAt c j p) fun ℓ => (X j ℓ).1) →
      ∀ ℓ j, Ξ j ℓ = 0) (j₀ : Fin S)
    (ν : Measure (Params A dIn dOut)) [ν.IsAddHaarMeasure]
    (hF2 : ∀ᵐ θ ∂ν, funDim A M θ + (Module.finrank ℝ 𝒳 + ∑ ℓ, Module.finrank ℝ (Y.alg ℓ))
      = Module.finrank ℝ (Params A dIn dOut))
    (μ : Measure (ModParams A I G S dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, GoodAt c Y p ∧ flatOn (modFam A M c) p = LinearMap.range (symLin c Y p) := by
  have hf' : ∀ ℓ, Differentiable ℝ (A.f ℓ) := fun ℓ x => (hf ℓ x trivial).differentiableAt
  filter_upwards [(generically_goodAt c Y hdIn hdOut hw hr).ae μ,
    ae_plain hf' hχ c Y M hdIn hw hr 𝒳 h𝒳 ν hF2 μ] with p hp h1
  exact ⟨hp, flatOn_modFam_eq hf' hχ hp 𝒳 (h1 hp.ne_zero) (hzero p hp) j₀⟩

/-! ### The two cases -/

/-- The families of antisymmetric matrices, the changes of basis of a skipless network under
pre-RMSNorm: one orthogonal matrix for every hidden state. -/
noncomputable def antiFamilies (d : Type*) [Fintype d] (L : ℕ) :
    Submodule ℝ (Fin (L + 1) → Matrix d d ℝ) :=
  LinearMap.range (LinearMap.compLeft (antisymmetric d).subtype (Fin (L + 1)))

/-- The constant families of antisymmetric matrices, the changes of basis of a residual network
under pre-RMSNorm: one orthogonal matrix for all hidden states. -/
noncomputable def antiConst (d : Type*) [Fintype d] (L : ℕ) :
    Submodule ℝ (Fin (L + 1) → Matrix d d ℝ) :=
  LinearMap.range (LinearMap.pi fun _ : Fin (L + 1) => (antisymmetric d).subtype)

omit [DecidableEq d] in
theorem finrank_antiFamilies [DecidableEq d] : Module.finrank ℝ (antiFamilies d L)
    = (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) := by
  have h : Function.Injective (LinearMap.compLeft (antisymmetric d).subtype (Fin (L + 1))) :=
    fun X X' h => funext fun ℓ => Subtype.ext (congrFun h ℓ)
  rw [antiFamilies, LinearMap.finrank_range_of_inj h, Module.finrank_pi_fintype,
    finrank_antisymmetric, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

omit [DecidableEq d] in
theorem finrank_antiConst [DecidableEq d] : Module.finrank ℝ (antiConst d L)
    = Fintype.card d * (Fintype.card d - 1) / 2 := by
  have h : Function.Injective
      (LinearMap.pi fun _ : Fin (L + 1) => (antisymmetric d).subtype) :=
    fun X X' h => Subtype.ext (congrFun h 0)
  rw [antiConst, LinearMap.finrank_range_of_inj h, finrank_antisymmetric]

/-- **Without skips, at two or more timesteps, for abstract layers,** the flat directions at almost
all parameters are the rescalings and the layer symmetries. Every layer has a free scale and a free
gate, and the readout a free scale; they may be shared. -/
theorem ae_flatOn_modFam_skipless {ε : ℝ} (hε : 0 < ε) (hA : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (c : Sharing L I G)
    (hs : ∀ ℓ, ∃ i, c.scale ℓ = some i) (hg : ∀ ℓ, ∃ i, c.gate ℓ = some i) (Y : LayerSyms A)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hw : ∀ ℓ, Fintype.card d ≤ Fintype.card (A.w ℓ))
    (hr : ∀ ℓ, ∃ W s₁ s₂, Rigid (d := d) (Y.alg ℓ) W s₁ s₂) (hS : 2 ≤ S)
    (ν : Measure (Params A dIn dOut)) [ν.IsAddHaarMeasure]
    (hF2 : ∀ᵐ θ ∂ν, funDim A 0 θ + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
        + ∑ ℓ, Module.finrank ℝ (Y.alg ℓ)) = Module.finrank ℝ (Params A dIn dOut))
    (μ : Measure (ModParams A I G S dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, GoodAt c Y p ∧ flatOn (modFam A 0 c) p = LinearMap.range (symLin c Y p) := by
  have hχ : Differentiable ℝ A.χ := by rw [hA]; exact differentiable_rmsNorm hε
  have hj : ∀ j : Fin S, ∃ j', j ≠ j' := fun j => by
    have : Nontrivial (Fin S) := Fin.nontrivial_iff_two_le.2 hS
    obtain ⟨j', h⟩ := exists_ne j
    exact ⟨j', h.symm⟩
  refine ae_flatOn_modFam_of_zero hf hχ c Y 0 hdIn hdOut hw hr (antiFamilies d L) ?_ ?_
    ⟨0, by omega⟩ ν (by simpa only [finrank_antiFamilies] using hF2) μ
  · rintro θ _ ⟨Ξ, rfl⟩
    exact cobDir_mem_flat_skipless_rmsNorm' θ ε hA _ fun ℓ => (Ξ ℓ).2
  · intro p hp η Ξ X hΞ h ℓ j
    refine eq_zero_skipless hp h (fun j ℓ => ?_) hs hg hj ℓ j
    obtain ⟨Z, hZ⟩ := hΞ j
    rw [← hZ]
    exact (Z ℓ).2

/-- **With skips, at two or more timesteps, for abstract layers,** the flat directions at almost all
parameters are the rescalings and the layer symmetries. "It is enough that one scale or gate is
free", which may be shared. -/
theorem ae_flatOn_modFam_residual {ε : ℝ} (hε : 0 < ε) (hA : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (c : Sharing L I G)
    (hfree : Nonempty (I ⊕ G)) (Y : LayerSyms A)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hw : ∀ ℓ, Fintype.card d ≤ Fintype.card (A.w ℓ))
    (hr : ∀ ℓ, ∃ W s₁ s₂, Rigid (d := d) (Y.alg ℓ) W s₁ s₂) (hS : 2 ≤ S)
    (ν : Measure (Params A dIn dOut)) [ν.IsAddHaarMeasure]
    (hF2 : ∀ᵐ θ ∂ν, funDim A 1 θ + (Fintype.card d * (Fintype.card d - 1) / 2
        + ∑ ℓ, Module.finrank ℝ (Y.alg ℓ)) = Module.finrank ℝ (Params A dIn dOut))
    (μ : Measure (ModParams A I G S dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, GoodAt c Y p ∧ flatOn (modFam A 1 c) p = LinearMap.range (symLin c Y p) := by
  have hχ : Differentiable ℝ A.χ := by rw [hA]; exact differentiable_rmsNorm hε
  have hj : ∀ j : Fin S, ∃ j', j ≠ j' := fun j => by
    have : Nontrivial (Fin S) := Fin.nontrivial_iff_two_le.2 hS
    obtain ⟨j', h⟩ := exists_ne j
    exact ⟨j', h.symm⟩
  refine ae_flatOn_modFam_of_zero hf hχ c Y 1 hdIn hdOut hw hr (antiConst d L) ?_ ?_
    ⟨0, by omega⟩ ν (by simpa only [finrank_antiConst] using hF2) μ
  · rintro θ _ ⟨Ξ, rfl⟩
    exact cobDir_const_mem_flat_residual_rmsNorm' θ ε hA (Ξ : Matrix d d ℝ) Ξ.2
  · intro p hp η Ξ X hΞ h ℓ j
    refine eq_zero_residual hp h (fun j ℓ => ?_) (fun j ℓ => ?_) hfree hj ℓ j
    · obtain ⟨Z, hZ⟩ := hΞ j
      rw [← hZ]
      exact Z.2
    · obtain ⟨Z, hZ⟩ := hΞ j
      rw [← hZ]
      rfl

/-! ### One timestep -/

/-- **Theorem 2 at one timestep, for abstract layers:** all redundant parameters of the network
without conditioning, `g` in number, are redundant, and so are the `K` entries of the modulation. -/
theorem ae_funDimOn_modFam_one (hf : ∀ ℓ, Differentiable ℝ (A.f ℓ)) (hχ : Differentiable ℝ A.χ)
    (c : Sharing L I G) (M : Fin L → Matrix d d ℝ) (g : ℕ)
    (ν : Measure (Params A dIn dOut)) [ν.IsAddHaarMeasure]
    (hF2 : ∀ᵐ θ ∂ν, funDim A M θ + g = Module.finrank ℝ (Params A dIn dOut))
    (μ : Measure (ModParams A I G 1 dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (modFam A M c) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + g)
      = Module.finrank ℝ (ModParams A I G 1 dIn dOut) := by
  have hA := fun x : Matrix T dIn ℝ => differentiable_eval (S := M) (dOut := dOut) hf hχ x
  -- the functional dimension at `p` is that of the network without conditioning at the folded
  -- weights
  have key : ∀ p : ModParams A I G 1 dIn dOut, (p.2 0).NeZero →
      funDimOn (modFam A M c) p = funDim A M (foldAt c 0 p) := by
    intro p hp
    have h1 := funDimOn_comp (eval A M) (M := foldAt (dIn := dIn) (dOut := dOut) c 0) (q := p)
      (fun x => hA x _) (((contDiff_foldAt (n := 1) c 0).differentiable one_ne_zero) p)
      (fun ξ => by
        obtain ⟨η, hη⟩ := foldDir_surjective c 0 hp ξ
        exact ⟨η, (fderiv_foldAt c 0 p η).trans hη⟩)
    rw [funDim_eq_funDimOn, ← h1]
    -- there is one timestep only, so an input is a matrix
    unfold funDimOn
    refine congrArg sSup (Set.ext fun r => ⟨?_, ?_⟩)
    · rintro ⟨n, x, rfl⟩
      refine ⟨n, fun i => (x i).2, ?_⟩
      have h2 : (fun q : ModParams A I G 1 dIn dOut => fun i : Fin n => modFam A M c q (x i))
          = fun q => fun i : Fin n => eval A M (foldAt c 0 q) (x i).2 := by
        funext q i
        rw [modFam_eq, Subsingleton.elim (x i).1 0]
      rw [h2]
    · rintro ⟨n, x, rfl⟩
      refine ⟨n, fun i => (0, x i), ?_⟩
      have h2 : (fun q : ModParams A I G 1 dIn dOut => fun i : Fin n => modFam A M c q (0, x i))
          = fun q => fun i : Fin n => eval A M (foldAt c 0 q) (x i) := by
        funext q i
        rw [modFam_eq]
      rw [h2]
  -- almost all folded weights are generic
  have hopen : IsOpen {p : ModParams A I G 1 dIn dOut | (p.2 0).NeZero} := by
    have h3 : {p : ModParams A I G 1 dIn dOut | (p.2 0).NeZero}
        = (⋂ i, ⋂ k, {p | (p.2 0).1 i k ≠ 0}) ∩ ⋂ i, ⋂ k, {p | (p.2 0).2 i k ≠ 0} := by
      ext p
      simp only [Modulation.NeZero, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [h3]
    refine IsOpen.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k => ?_)
      (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k => ?_)
    · exact isOpen_ne_fun (by fun_prop) continuous_const
    · exact isOpen_ne_fun (by fun_prop) continuous_const
  have h1 := ae_of_submersion ν μ hopen
    (contDiff_foldAt (A := A) (dIn := dIn) (dOut := dOut) (n := 1) c 0).contDiffOn
    (fun p hp ξ => by
      obtain ⟨η, hη⟩ := foldDir_surjective c 0 hp ξ
      exact ⟨η, (fderiv_foldAt c 0 p η).trans hη⟩) hF2
  have h2 : Generically fun p : ModParams A I G 1 dIn dOut => (p.2 0).NeZero := by
    refine Generically.and (Generically.all fun i => Generically.all fun k => ?_)
      (Generically.all fun i => Generically.all fun k => ?_)
    · exact generically_ne_zero (contDiff_linear
        { toFun := fun p : ModParams A I G 1 dIn dOut => (p.2 0).1 i k
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }) (x₀ := (0, fun _ => (fun _ _ => 1, fun _ _ => 1)))
          one_ne_zero
    · exact generically_ne_zero (contDiff_linear
        { toFun := fun p : ModParams A I G 1 dIn dOut => (p.2 0).2 i k
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }) (x₀ := (0, fun _ => (fun _ _ => 1, fun _ _ => 1)))
          one_ne_zero
  filter_upwards [h1, h2.ae μ] with p hp hne
  have h3 := hp hne
  rw [key p hne, finrank_modParams]
  omega

end Diffusion
