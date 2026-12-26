import Diffusion.Modulated.Transformer

/-!
# Modulations that are computed from weights

Paper, Appendix B.4, the proof of Theorem 4. The modulation at a timestep `z` is a function `mod w
z` of the weights `w` of a pathway. The network at the timesteps `z ∈ Z` has the parameters `(θ,
w)`.

* `compFam`: the network as a family of functions of `(θ, w)`; `atTimes`: the parameters `θ` and the
  modulations at finitely many timesteps, as parameters of the network of Theorem 2.
* `Admissible.ae_funDimOn_times`: "The map from the weights of the pathway to the `S · K` free
  entries is then a submersion, and the functional dimension is that of Theorem 2."
* `Admissible.ae_funDimOn_comp`: at any set of timesteps, the flat directions are the layer
  symmetries and the directions `ẇ` of the pathway with `ṁ(z) = λ ⊙ m(z)` for all `z`, with one row
  `λ` that does not depend on the timestep, and that the matrices `W_read`, `W_write` and `D` undo.
-/

namespace Diffusion

open Matrix Skips MeasureTheory
open HyperLatent (Generically)
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {A : Arch T d L} {I G : Type*} [Fintype I] [Fintype G]
variable {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The network (2) with a computed modulation:** at the timestep `z` the modulation is `mod w z`.
Its parameters are the weights `θ` of the layers, `E` and `D`, and the weights `w`. An input is a
pair of a timestep and a matrix. -/
def compFam (A : Arch T d L) (M : Fin L → Matrix d d ℝ) (c : Sharing L I G)
    (mod : W → Z → Modulation I G d) (p : Params A dIn dOut × W) (z : Z × Matrix T dIn ℝ) :
    Matrix T dOut ℝ :=
  modEval A M (c.scales (mod p.2 z.1)) (c.gates (mod p.2 z.1)) p.1 z.2

/-- The weights `θ` and the modulations at the timesteps `z_1, …, z_S`. -/
def atTimes (mod : W → Z → Modulation I G d) {S : ℕ} (z : Fin S → Z) (p : Params A dIn dOut × W) :
    ModParams A I G S dIn dOut :=
  (p.1, fun j => mod p.2 (z j))

omit [Fintype T] [Fintype dOut] [Fintype I] [Fintype G] [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- At finitely many timesteps the network is the one with the parameters `atTimes`. -/
theorem compFam_eq (M : Fin L → Matrix d d ℝ) (c : Sharing L I G) (mod : W → Z → Modulation I G d)
    {S : ℕ} (z : Fin S → Z) (p : Params A dIn dOut × W) (j : Fin S) (x : Matrix T dIn ℝ) :
    compFam A M c mod p (z j, x) = modFam A M c (atTimes mod z p) (j, x) := rfl

/-! ### The derivative of the modulations -/

section Derivative

variable {mod : W → Z → Modulation I G d} (hmod : ∀ z, ContDiff ℝ 1 fun w => mod w z)
include hmod

omit [Fintype T] [DecidableEq d] in
theorem contDiff_atTimes {S : ℕ} (z : Fin S → Z) :
    ContDiff ℝ 1 (atTimes (A := A) (dIn := dIn) (dOut := dOut) mod z) :=
  contDiff_fst.prodMk (contDiff_pi.2 fun j => (hmod (z j)).comp contDiff_snd)

omit [Fintype T] [DecidableEq d] in
theorem fderiv_atTimes {S : ℕ} (z : Fin S → Z) (p η : Params A dIn dOut × W) :
    fderiv ℝ (atTimes mod z) p η
      = (η.1, fun j => fderiv ℝ (fun w => mod w (z j)) p.2 η.2) := by
  have h1 : HasFDerivAt (atTimes (A := A) (dIn := dIn) (dOut := dOut) mod z)
      ((ContinuousLinearMap.fst ℝ (Params A dIn dOut) W).prod
        (ContinuousLinearMap.pi fun j => (fderiv ℝ (fun w => mod w (z j)) p.2).comp
          (ContinuousLinearMap.snd ℝ (Params A dIn dOut) W))) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_pi.2 fun j =>
      (((hmod (z j)).differentiable one_ne_zero) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
  rw [h1.fderiv]
  rfl

/-- The outputs are differentiable in the parameters. -/
theorem differentiableAt_compFam (hf : ∀ ℓ, Differentiable ℝ (A.f ℓ)) (hχ : Differentiable ℝ A.χ)
    (M : Fin L → Matrix d d ℝ) (c : Sharing L I G) (p : Params A dIn dOut × W)
    (z : Z × Matrix T dIn ℝ) : DifferentiableAt ℝ (fun q => compFam A M c mod q z) p :=
  (differentiableAt_modFam hf hχ M c (atTimes mod (fun _ : Fin 1 => z.1) p) (0, z.2)).comp p
    ((contDiff_atTimes hmod _).differentiable one_ne_zero p)

/-- **The derivative of an output** is that of the network with free modulations, at the derivative
of the modulations. -/
theorem fderiv_compFam (hf : ∀ ℓ, Differentiable ℝ (A.f ℓ)) (hχ : Differentiable ℝ A.χ)
    (M : Fin L → Matrix d d ℝ) (c : Sharing L I G) {S : ℕ} (z : Fin S → Z)
    (p η : Params A dIn dOut × W) (j : Fin S) (x : Matrix T dIn ℝ) :
    fderiv ℝ (fun q => compFam A M c mod q (z j, x)) p η
      = fderiv ℝ (fun q : ModParams A I G S dIn dOut => modFam A M c q (j, x))
        (atTimes mod z p) (fderiv ℝ (atTimes mod z) p η) := by
  have h : fderiv ℝ (fun q => compFam A M c mod q (z j, x)) p
      = (fderiv ℝ (fun q : ModParams A I G S dIn dOut => modFam A M c q (j, x))
        (atTimes mod z p)).comp (fderiv ℝ (atTimes mod z) p) :=
    fderiv_comp p (differentiableAt_modFam hf hχ M c (atTimes mod z p) (j, x))
      ((contDiff_atTimes hmod z).differentiable one_ne_zero p)
  rw [h]
  rfl

/-- A flat direction is flat for the network with free modulations at any finitely many timesteps.
-/
theorem flat_atTimes (hf : ∀ ℓ, Differentiable ℝ (A.f ℓ)) (hχ : Differentiable ℝ A.χ)
    (M : Fin L → Matrix d d ℝ) (c : Sharing L I G) {S : ℕ} (z : Fin S → Z)
    {p η : Params A dIn dOut × W} (hη : η ∈ flatOn (compFam A M c mod) p) :
    fderiv ℝ (atTimes mod z) p η ∈ flatOn (modFam A M c) (atTimes mod z p) :=
  mem_flatOn.2 fun jx => (fderiv_compFam hmod hf hχ M c z p η jx.1 jx.2).symm.trans
    (mem_flatOn.1 hη (z jx.1, jx.2))

end Derivative

/-! ### Almost all weights -/

section Measure

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [hW : BorelSpace W]
  {mod : W → Z → Modulation I G d}

omit [Fintype T] [DecidableEq d] in
/-- **A property of almost all free modulations holds for almost all computed ones,** at timesteps
at which the pathway can move the modulations in all directions, at generic weights. -/
theorem ae_atTimes (hmod : ∀ z, ContDiff ℝ 1 fun w => mod w z) {S : ℕ} {z : Fin S → Z}
    (hs : Generically fun w => Function.Surjective fun (η : W) (j : Fin S) =>
      fderiv ℝ (fun w => mod w (z j)) w η)
    (μ : Measure (Params A dIn dOut × W)) [μ.IsAddHaarMeasure]
    (ν : Measure (ModParams A I G S dIn dOut)) [ν.IsAddHaarMeasure]
    {P : ModParams A I G S dIn dOut → Prop} (h : ∀ᵐ q ∂ν, P q) :
    ∀ᵐ p ∂μ, P (atTimes mod z p) := by
  have : BorelSpace (Params A dIn dOut × W) := Prod.borelSpace
  obtain ⟨F, hF, hne, hFs⟩ := comp_linear hs (LinearMap.snd ℝ (Params A dIn dOut) W)
    LinearMap.snd_surjective
  have hopen : IsOpen {p : Params A dIn dOut × W | F p ≠ 0} :=
    isOpen_ne_fun (continuousOn_univ.1 hF.continuousOn) continuous_const
  have h1 := ae_of_submersion ν μ hopen (contDiff_atTimes hmod z).contDiffOn
    (fun p hp ξ => by
      obtain ⟨η, hη⟩ := hFs p hp ξ.2
      exact ⟨(ξ.1, η), (fderiv_atTimes hmod z p _).trans (Prod.ext rfl hη)⟩) h
  have h2 : Generically fun p : Params A dIn dOut × W => F p ≠ 0 := ⟨F, hF, hne, fun _ h => h⟩
  filter_upwards [h1, h2.ae μ] with p hp h3
  exact hp h3

variable {skips : Bool} (N : Admissible A dIn dOut skips)
include N

/-- **Theorem 4 (ii), the general form.** At `S ≥ 2` timesteps at which the pathway can move the
modulations in all directions, the functional dimension is that of the network with free
modulations. -/
theorem Admissible.ae_funDimOn_times {S : ℕ} {mod : W → Fin S → Modulation I G d}
    (hmod : ∀ z, ContDiff ℝ 1 fun w => mod w z)
    (hs : Generically fun w => Function.Surjective fun (η : W) (j : Fin S) =>
      fderiv ℝ (fun w => mod w j) w η)
    (c : Sharing L I G) (hc : c.Enough skips) (hS : 2 ≤ S)
    (μ : Measure (Params A dIn dOut × W)) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (compFam A (stream L d skips) c mod) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + N.symCount)
      = Module.finrank ℝ (ModParams A I G S dIn dOut) := by
  have hs' := comp_linear hs (LinearMap.snd ℝ (Params A dIn dOut) W) LinearMap.snd_surjective
  have : BorelSpace (Params A dIn dOut × W) := Prod.borelSpace
  filter_upwards [ae_atTimes (z := id) hmod hs μ Measure.addHaar
    (N.ae_funDimOn c hc hS Measure.addHaar), hs'.ae μ] with p hp h1
  -- the parameters enter only through the weights and the modulations at the timesteps
  have h2 := funDimOn_comp (modFam A (stream L d skips) c) (M := atTimes mod id) (q := p)
    (fun z => differentiableAt_modFam N.differentiable_f N.differentiable_χ _ c _ z)
    ((contDiff_atTimes hmod id).differentiable one_ne_zero p)
    (fun ξ => by
      obtain ⟨η, hη⟩ := h1 ξ.2
      exact ⟨(ξ.1, η), (fderiv_atTimes hmod id p _).trans (Prod.ext rfl hη)⟩)
  rw [← hp, ← h2]
  rfl

/-- **Theorem 4 (i), the general form.** Let `z₀` and `z k`, for `k` in a finite set, be timesteps
such that at each of the pairs `(z₀, z k)` the pathway can move the two modulations in all
directions, at generic weights. Let the pairs `(λ, ẇ)` with `ṁ = λ ⊙ m` at these timesteps form a
space `R w` of dimension `r` at generic weights, and let them satisfy `ṁ = λ ⊙ m` at all timesteps.
Then `r` parameters are redundant besides the layer symmetries. -/
theorem Admissible.ae_funDimOn_comp {mod : W → Z → Modulation I G d}
    (hmod : ∀ z, ContDiff ℝ 1 fun w => mod w z) (c : Sharing L I G) (hc : c.Enough skips)
    {κ : Type*} [Finite κ] (k₀ : κ) (z₀ : Z) (z : κ → Z)
    (hs : ∀ j, Generically fun w => Function.Surjective fun (η : W) (i : Fin 2) =>
      fderiv ℝ (fun w => mod w (![z₀, z j] i)) w η)
    (R : W → Submodule ℝ (Modulation I G d × W)) (r : ℕ)
    (hR : Generically fun w => Module.finrank ℝ (R w) = r
      ∧ (∀ q ∈ R w, ∀ z, fderiv ℝ (fun w => mod w z) w q.2 = q.1 * mod w z)
      ∧ ∀ (l : Modulation I G d) (η : W),
        fderiv ℝ (fun w => mod w z₀) w η = l * mod w z₀ →
        (∀ j, fderiv ℝ (fun w => mod w (z j)) w η = l * mod w (z j)) → (l, η) ∈ R w)
    (μ : Measure (Params A dIn dOut × W)) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (compFam A (stream L d skips) c mod) p + (r + N.symCount)
      = Module.finrank ℝ (Params A dIn dOut × W) := by
  have : BorelSpace (Params A dIn dOut × W) := Prod.borelSpace
  have hR' := comp_linear hR (LinearMap.snd ℝ (Params A dIn dOut) W) LinearMap.snd_surjective
  -- at almost all weights the pairs of timesteps are generic for Theorem 2
  have hpairs : ∀ᵐ p ∂μ, ∀ j : κ,
      GoodAt c N.syms (atTimes mod ![z₀, z j] p)
      ∧ flatOn (modFam A (stream L d skips) c) (atTimes mod ![z₀, z j] p)
        = LinearMap.range (symLin c N.syms (atTimes mod ![z₀, z j] p)) :=
    ae_all_iff.2 fun j => ae_atTimes hmod (hs j) μ Measure.addHaar
      (N.ae_flatOn c hc le_rfl Measure.addHaar)
  filter_upwards [hpairs, hR'.ae μ] with p hp hRp
  obtain ⟨hr, hR1, hR2⟩ := hRp
  have hf := N.differentiable_f
  have hχ := N.differentiable_χ
  -- the direction of the weights of the layers that belongs to rescalings and layer symmetries
  let net : (Modulation I G d × ∀ ℓ, N.syms.alg ℓ) →ₗ[ℝ] Params A dIn dOut :=
    (LinearMap.fst ℝ _ _).comp (symLin c N.syms (atTimes mod ![z₀, z k₀] p))
  let Ψ : (R p.2 × ∀ ℓ, N.syms.alg ℓ) →ₗ[ℝ] Params A dIn dOut × W :=
    (net.comp (((LinearMap.fst ℝ _ _).comp (R p.2).subtype).prodMap LinearMap.id)).prod
      (((LinearMap.snd ℝ _ _).comp (R p.2).subtype).comp (LinearMap.fst ℝ _ _))
  have hΨ : ∀ q, Ψ q = (net (q.1.1.1, q.2), q.1.1.2) := fun _ => rfl
  -- the derivative of the modulations at a timestep, along such a direction
  have hdir : ∀ {S : ℕ} (z' : Fin S → Z) (q : R p.2 × ∀ ℓ, N.syms.alg ℓ),
      fderiv ℝ (atTimes mod z') p (Ψ q) = symLin c N.syms (atTimes mod z' p) (q.1.1.1, q.2) := by
    intro S z' q
    rw [fderiv_atTimes hmod z' p (Ψ q)]
    refine Prod.ext rfl (funext fun j => ?_)
    exact hR1 _ q.1.2 (z' j)
  -- the flat directions are these
  have heq : flatOn (compFam A (stream L d skips) c mod) p = LinearMap.range Ψ := by
    refine le_antisymm (fun η hη => ?_) ?_
    · -- a flat direction is flat for the free modulations at the pairs of timesteps
      have h1 : ∀ j, ∃ q, symLin c N.syms (atTimes mod ![z₀, z j] p) q
          = fderiv ℝ (atTimes mod ![z₀, z j]) p η := by
        intro j
        have h2 := flat_atTimes hmod hf hχ _ c ![z₀, z j] hη
        rw [(hp j).2] at h2
        exact h2
      choose q hq using h1
      have hd : ∀ j, fderiv ℝ (atTimes mod ![z₀, z j]) p η
          = (η.1, fun i => fderiv ℝ (fun w => mod w (![z₀, z j] i)) p.2 η.2) :=
        fun j => fderiv_atTimes hmod _ p η
      have e₀ : ∀ j, fderiv ℝ (fun w => mod w z₀) p.2 η.2 = (q j).1 * mod p.2 z₀ := by
        intro j
        have h2 := congrFun (congrArg Prod.snd ((hq j).trans (hd j))) 0
        exact h2.symm
      have e₁ : ∀ j, fderiv ℝ (fun w => mod w (z j)) p.2 η.2 = (q j).1 * mod p.2 (z j) := by
        intro j
        have h2 := congrFun (congrArg Prod.snd ((hq j).trans (hd j))) 1
        exact h2.symm
      -- the rescaling is the same at all pairs, because the modulation at `z₀` has no zero entry
      have hl : ∀ j, (q j).1 = (q k₀).1 := by
        intro j
        have h2 : (q j).1 * mod p.2 z₀ = (q k₀).1 * mod p.2 z₀ := (e₀ j).symm.trans (e₀ k₀)
        have hne := (hp j).1.ne_zero 0
        refine Prod.ext (funext fun i => funext fun a => ?_) (funext fun i => funext fun a => ?_)
        · exact mul_right_cancel₀ (hne.1 i a) (congrFun (congrFun (congrArg Prod.fst h2) i) a)
        · exact mul_right_cancel₀ (hne.2 i a) (congrFun (congrFun (congrArg Prod.snd h2) i) a)
      have hmem : ((q k₀).1, η.2) ∈ R p.2 :=
        hR2 (q k₀).1 η.2 (e₀ k₀) fun j => (e₁ j).trans (congrArg (· * mod p.2 (z j)) (hl j))
      refine ⟨(⟨((q k₀).1, η.2), hmem⟩, (q k₀).2), ?_⟩
      have h2 : net ((q k₀).1, (q k₀).2) = η.1 :=
        congrArg (fun y : ModParams A I G 2 dIn dOut => y.1) ((hq k₀).trans (hd k₀))
      rw [hΨ]
      exact Prod.ext h2 rfl
    · rintro _ ⟨q, rfl⟩
      refine mem_flatOn.2 fun zx => ?_
      -- at one timestep the direction is a sum of a rescaling and a layer symmetry
      have h1 := fderiv_compFam hmod hf hχ (stream L d skips) c (fun _ : Fin 1 => zx.1) p (Ψ q)
        0 zx.2
      refine h1.trans ?_
      rw [hdir]
      have hA := fun x : Matrix T dIn ℝ =>
        differentiable_eval (S := stream L d skips) (dOut := dOut) hf hχ x
      have h2 : symLin c N.syms (atTimes mod (fun _ : Fin 1 => zx.1) p) (q.1.1.1, q.2)
          ∈ flatOn (modFam A (stream L d skips) c) (atTimes mod (fun _ : Fin 1 => zx.1) p) := by
        refine (mem_flatOn_modFam c hA).2 fun j => ?_
        show foldDir c j _ (symDir c N.syms _ q.1.1.1 q.2) ∈ _
        rw [foldDir_symDir]
        exact inDir_mem_flat hf hχ N.syms _ _ fun ℓ => (q.2 ℓ).2
      exact mem_flatOn.1 h2 (0, zx.2)
  -- and they are independent
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    have h1 : Ψ q = 0 := LinearMap.mem_ker.1 hq
    have h2 := hdir ![z₀, z k₀] q
    rw [h1, map_zero] at h2
    have h3 := symLin_injective (hp k₀).1 (0 : Fin 2) (h2.symm.trans (map_zero _).symm)
    have h4 : q.1.1.1 = 0 :=
      congrArg (fun y : Modulation I G d × ∀ ℓ, N.syms.alg ℓ => y.1) h3
    have h5 : q.2 = 0 := congrArg (fun y : Modulation I G d × ∀ ℓ, N.syms.alg ℓ => y.2) h3
    have h6 : q.1.1.2 = 0 := congrArg (fun y : Params A dIn dOut × W => y.2) h1
    exact Prod.ext (Subtype.ext (Prod.ext h4 h6)) h5
  have h1 := funDimOn_add_finrank_flatOn (compFam A (stream L d skips) c mod) p
    fun zx => differentiableAt_compFam hmod hf hχ _ c p zx
  have h2 : Module.finrank ℝ (∀ ℓ, N.syms.alg ℓ) = N.symCount := Module.finrank_pi_fintype ℝ
  have hr' : Module.finrank ℝ (R p.2) = r := hr
  rw [heq, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, hr', h2] at h1
  exact h1

end Measure

end Diffusion
