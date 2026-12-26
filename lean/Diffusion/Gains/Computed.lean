import Diffusion.Gains.Theorem
import Diffusion.Pathway.Theorem

/-!
# Theorem 4 for networks whose layers have gains

Paper, **Theorem 4** (Computed modulation), for the abstract layers with gains of
`Gains/Theorem.lean`. "`Params` count[s] the weights of the pathway in [the] place" of the
modulations.

* `gainCompFam`: the network as a family of functions of the weights `θ` and of the weights `w` of a
  pathway; at the timestep `z` the modulation is `mod w z`.
* `GainAdmissible.ae_funDimOn_times`, `GainAdmissible.ae_funDimOn_comp`: the two parts of the
  theorem for any modulation that is computed from weights, as in `Modulated/Computed.lean`.
* `GainAdmissible.ae_funDimOn_ada`, `GainAdmissible.ae_funDimOn_qwen`: part (i), for the modulation
  (12) and in the form of Qwen-Image-2.1; `GainAdmissible.ae_funDimOn_ada_times`,
  `GainAdmissible.ae_funDimOn_qwen_times`: part (ii). As in `Pathway/Theorem.lean`.
-/

namespace Diffusion

open Matrix Skips MeasureTheory
open HyperLatent (Generically)
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {A : GainArch T d L} {I G : Type*} [Fintype I] [Fintype G]
variable {W Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The network (2) with a computed modulation:** at the timestep `z` the modulation is `mod w z`.
Its parameters are the weights `θ` of the layers, `E` and `D`, and the weights `w`. An input is a
pair of a timestep and a matrix. -/
def gainCompFam (A : GainArch T d L) (M : Fin L → Matrix d d ℝ) (c : Sharing L I G)
    (mod : W → Z → Modulation I G d) (p : GainParams A dIn dOut × W) (z : Z × Matrix T dIn ℝ) :
    Matrix T dOut ℝ :=
  gainEval A M (c.scales (mod p.2 z.1)) (c.gates (mod p.2 z.1)) p.1 z.2

/-- The weights and the modulations at the timesteps `z_1, …, z_S`. -/
private def gainAtTimes (mod : W → Z → Modulation I G d) {S : ℕ} (z : Fin S → Z)
    (p : GainParams A dIn dOut × W) : GainModParams A I G S dIn dOut :=
  (p.1, fun j => mod p.2 (z j))

/-! ### The derivative of the modulations -/

section Derivative

variable {mod : W → Z → Modulation I G d} (hmod : ∀ z, ContDiff ℝ 1 fun w => mod w z)
include hmod

omit [Fintype T] [DecidableEq d] in
/-- The modulations at the timesteps are a smooth function of the weights. -/
private theorem contDiff_gainAtTimes {S : ℕ} (z : Fin S → Z) :
    ContDiff ℝ 1 (gainAtTimes (A := A) (dIn := dIn) (dOut := dOut) mod z) :=
  contDiff_fst.prodMk (contDiff_pi.2 fun j => (hmod (z j)).comp contDiff_snd)

omit [Fintype T] [DecidableEq d] in
/-- The derivative keeps the weights of the layers and moves every modulation along its own. -/
private theorem fderiv_gainAtTimes {S : ℕ} (z : Fin S → Z) (p η : GainParams A dIn dOut × W) :
    fderiv ℝ (gainAtTimes mod z) p η
      = (η.1, fun j => fderiv ℝ (fun w => mod w (z j)) p.2 η.2) := by
  have h1 : HasFDerivAt (gainAtTimes (A := A) (dIn := dIn) (dOut := dOut) mod z)
      ((ContinuousLinearMap.fst ℝ (GainParams A dIn dOut) W).prod
        (ContinuousLinearMap.pi fun j => (fderiv ℝ (fun w => mod w (z j)) p.2).comp
          (ContinuousLinearMap.snd ℝ (GainParams A dIn dOut) W))) p :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_pi.2 fun j =>
      (((hmod (z j)).differentiable one_ne_zero) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
  rw [h1.fderiv]
  rfl

variable {skips : Bool} (N : GainAdmissible A dIn dOut skips)
include N

/-- The outputs are differentiable in the parameters. -/
private theorem differentiableAt_gainCompFam (M : Fin L → Matrix d d ℝ) (c : Sharing L I G)
    (p : GainParams A dIn dOut × W) (z : Z × Matrix T dIn ℝ) :
    DifferentiableAt ℝ (fun q => gainCompFam A M c mod q z) p :=
  (N.differentiableAt_gainFam M c (gainAtTimes mod (fun _ : Fin 1 => z.1) p) (0, z.2)).comp p
    ((contDiff_gainAtTimes hmod _).differentiable one_ne_zero p)

/-- **The derivative of an output** is that of the network with free modulations, at the derivative
of the modulations. -/
private theorem fderiv_gainCompFam (M : Fin L → Matrix d d ℝ) (c : Sharing L I G) {S : ℕ}
    (z : Fin S → Z) (p η : GainParams A dIn dOut × W) (j : Fin S) (x : Matrix T dIn ℝ) :
    fderiv ℝ (fun q => gainCompFam A M c mod q (z j, x)) p η
      = fderiv ℝ (fun q : GainModParams A I G S dIn dOut => gainFam A M c q (j, x))
        (gainAtTimes mod z p) (fderiv ℝ (gainAtTimes mod z) p η) := by
  have h : fderiv ℝ (fun q => gainCompFam A M c mod q (z j, x)) p
      = (fderiv ℝ (fun q : GainModParams A I G S dIn dOut => gainFam A M c q (j, x))
        (gainAtTimes mod z p)).comp (fderiv ℝ (gainAtTimes mod z) p) :=
    fderiv_comp p (N.differentiableAt_gainFam M c (gainAtTimes mod z p) (j, x))
      ((contDiff_gainAtTimes hmod z).differentiable one_ne_zero p)
  rw [h]
  rfl

/-- A flat direction is flat for the network with free modulations at any finitely many timesteps.
-/
private theorem flat_gainAtTimes (M : Fin L → Matrix d d ℝ) (c : Sharing L I G) {S : ℕ}
    (z : Fin S → Z) {p η : GainParams A dIn dOut × W}
    (hη : η ∈ flatOn (gainCompFam A M c mod) p) :
    fderiv ℝ (gainAtTimes mod z) p η ∈ flatOn (gainFam A M c) (gainAtTimes mod z p) :=
  mem_flatOn.2 fun jx => (fderiv_gainCompFam hmod N M c z p η jx.1 jx.2).symm.trans
    (mem_flatOn.1 hη (z jx.1, jx.2))

end Derivative

/-! ### Any modulation that is computed from weights -/

section General

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [hW : BorelSpace W]

omit [Fintype T] [DecidableEq d] in
/-- **A property of almost all free modulations holds for almost all computed ones,** at timesteps
at which the pathway can move the modulations in all directions, at generic weights. -/
private theorem ae_gainAtTimes {mod : W → Z → Modulation I G d}
    (hmod : ∀ z, ContDiff ℝ 1 fun w => mod w z) {S : ℕ} {z : Fin S → Z}
    (hs : Generically fun w => Function.Surjective fun (η : W) (j : Fin S) =>
      fderiv ℝ (fun w => mod w (z j)) w η)
    (μ : Measure (GainParams A dIn dOut × W)) [μ.IsAddHaarMeasure]
    (ν : Measure (GainModParams A I G S dIn dOut)) [ν.IsAddHaarMeasure]
    {P : GainModParams A I G S dIn dOut → Prop} (h : ∀ᵐ q ∂ν, P q) :
    ∀ᵐ p ∂μ, P (gainAtTimes mod z p) := by
  have : BorelSpace (GainParams A dIn dOut × W) := Prod.borelSpace
  obtain ⟨F, hF, hne, hFs⟩ := comp_linear hs (LinearMap.snd ℝ (GainParams A dIn dOut) W)
    LinearMap.snd_surjective
  have hopen : IsOpen {p : GainParams A dIn dOut × W | F p ≠ 0} :=
    isOpen_ne_fun (continuousOn_univ.1 hF.continuousOn) continuous_const
  have h1 := ae_of_submersion ν μ hopen (contDiff_gainAtTimes hmod z).contDiffOn
    (fun p hp ξ => by
      obtain ⟨η, hη⟩ := hFs p hp ξ.2
      exact ⟨(ξ.1, η), (fderiv_gainAtTimes hmod z p _).trans (Prod.ext rfl hη)⟩) h
  have h2 : Generically fun p : GainParams A dIn dOut × W => F p ≠ 0 := ⟨F, hF, hne, fun _ h => h⟩
  filter_upwards [h1, h2.ae μ] with p hp h3
  exact hp h3

variable {skips : Bool} (N : GainAdmissible A dIn dOut skips)
include N

/-- **Theorem 4 (ii), the general form.** At `S ≥ 2` timesteps at which the pathway can move the
modulations in all directions, the functional dimension is that of the network with free
modulations. -/
theorem GainAdmissible.ae_funDimOn_times {S : ℕ} {mod : W → Fin S → Modulation I G d}
    (hmod : ∀ z, ContDiff ℝ 1 fun w => mod w z)
    (hs : Generically fun w => Function.Surjective fun (η : W) (j : Fin S) =>
      fderiv ℝ (fun w => mod w j) w η)
    (c : Sharing L I G) (hc : c.Enough skips) (hS : 2 ≤ S)
    (μ : Measure (GainParams A dIn dOut × W)) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (gainCompFam A (stream L d skips) c mod) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + N.syms.count)
      = Module.finrank ℝ (GainModParams A I G S dIn dOut) := by
  have hs' := comp_linear hs (LinearMap.snd ℝ (GainParams A dIn dOut) W) LinearMap.snd_surjective
  have : BorelSpace (GainParams A dIn dOut × W) := Prod.borelSpace
  filter_upwards [ae_gainAtTimes (z := id) hmod hs μ Measure.addHaar
    (N.ae_funDimOn c hc hS Measure.addHaar), hs'.ae μ] with p hp h1
  -- the parameters enter only through the weights and the modulations at the timesteps
  have h2 := funDimOn_comp (gainFam A (stream L d skips) c) (M := gainAtTimes mod id) (q := p)
    (fun z => N.differentiableAt_gainFam _ c _ z)
    ((contDiff_gainAtTimes hmod id).differentiable one_ne_zero p)
    (fun ξ => by
      obtain ⟨η, hη⟩ := h1 ξ.2
      exact ⟨(ξ.1, η), (fderiv_gainAtTimes hmod id p _).trans (Prod.ext rfl hη)⟩)
  rw [← hp, ← h2]
  rfl

/-- **Theorem 4 (i), the general form.** Let `z₀` and `z k`, for `k` in a finite set, be timesteps
such that at each of the pairs `(z₀, z k)` the pathway can move the two modulations in all
directions, at generic weights. Let the pairs `(λ, ẇ)` with `ṁ = λ ⊙ m` at these timesteps form a
space `R w` of dimension `r` at generic weights, and let them satisfy `ṁ = λ ⊙ m` at all timesteps.
Then `r` parameters are redundant besides the layer symmetries. -/
theorem GainAdmissible.ae_funDimOn_comp {mod : W → Z → Modulation I G d}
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
    (μ : Measure (GainParams A dIn dOut × W)) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (gainCompFam A (stream L d skips) c mod) p + (r + N.syms.count)
      = Module.finrank ℝ (GainParams A dIn dOut × W) := by
  have : BorelSpace (GainParams A dIn dOut × W) := Prod.borelSpace
  have hR' := comp_linear hR (LinearMap.snd ℝ (GainParams A dIn dOut) W) LinearMap.snd_surjective
  -- at almost all weights the pairs of timesteps are generic for Theorem 2
  have hpairs : ∀ᵐ p ∂μ, ∀ j : κ,
      GainGood c N.syms (gainAtTimes mod ![z₀, z j] p)
      ∧ flatOn (gainFam A (stream L d skips) c) (gainAtTimes mod ![z₀, z j] p)
        = LinearMap.range (gainSymLin c N.syms (gainAtTimes mod ![z₀, z j] p)) :=
    ae_all_iff.2 fun j => ae_gainAtTimes hmod (hs j) μ Measure.addHaar
      (N.ae_flatOn c hc le_rfl Measure.addHaar)
  filter_upwards [hpairs, hR'.ae μ] with p hp hRp
  obtain ⟨hr, hR1, hR2⟩ := hRp
  -- the direction of the weights of the layers that belongs to rescalings and layer symmetries
  let net : (Modulation I G d × (∀ ℓ, N.syms.alg ℓ) × ∀ ℓ, N.syms.scal ℓ)
      →ₗ[ℝ] GainParams A dIn dOut :=
    (LinearMap.fst ℝ _ _).comp (gainSymLin c N.syms (gainAtTimes mod ![z₀, z k₀] p))
  let Ψ : (R p.2 × (∀ ℓ, N.syms.alg ℓ) × ∀ ℓ, N.syms.scal ℓ) →ₗ[ℝ] GainParams A dIn dOut × W :=
    (net.comp (((LinearMap.fst ℝ _ _).comp (R p.2).subtype).prodMap LinearMap.id)).prod
      (((LinearMap.snd ℝ _ _).comp (R p.2).subtype).comp (LinearMap.fst ℝ _ _))
  have hΨ : ∀ q, Ψ q = (net (q.1.1.1, q.2), q.1.1.2) := fun _ => rfl
  -- the derivative of the modulations at a timestep, along such a direction
  have hdir : ∀ {S : ℕ} (z' : Fin S → Z) (q : R p.2 × (∀ ℓ, N.syms.alg ℓ) × ∀ ℓ, N.syms.scal ℓ),
      fderiv ℝ (gainAtTimes mod z') p (Ψ q)
        = gainSymLin c N.syms (gainAtTimes mod z' p) (q.1.1.1, q.2) := by
    intro S z' q
    rw [fderiv_gainAtTimes hmod z' p (Ψ q)]
    refine Prod.ext rfl (funext fun j => ?_)
    exact hR1 _ q.1.2 (z' j)
  -- the flat directions are these
  have heq : flatOn (gainCompFam A (stream L d skips) c mod) p = LinearMap.range Ψ := by
    refine le_antisymm (fun η hη => ?_) ?_
    · -- a flat direction is flat for the free modulations at the pairs of timesteps
      have h1 : ∀ j, ∃ q, gainSymLin c N.syms (gainAtTimes mod ![z₀, z j] p) q
          = fderiv ℝ (gainAtTimes mod ![z₀, z j]) p η := by
        intro j
        have h2 := flat_gainAtTimes hmod N _ c ![z₀, z j] hη
        rw [(hp j).2] at h2
        exact h2
      choose q hq using h1
      have hd : ∀ j, fderiv ℝ (gainAtTimes mod ![z₀, z j]) p η
          = (η.1, fun i => fderiv ℝ (fun w => mod w (![z₀, z j] i)) p.2 η.2) :=
        fun j => fderiv_gainAtTimes hmod _ p η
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
        have hne := (hp j).1.1.ne_zero 0
        refine Prod.ext (funext fun i => funext fun a => ?_) (funext fun i => funext fun a => ?_)
        · exact mul_right_cancel₀ (hne.1 i a) (congrFun (congrFun (congrArg Prod.fst h2) i) a)
        · exact mul_right_cancel₀ (hne.2 i a) (congrFun (congrFun (congrArg Prod.snd h2) i) a)
      have hmem : ((q k₀).1, η.2) ∈ R p.2 :=
        hR2 (q k₀).1 η.2 (e₀ k₀) fun j => (e₁ j).trans (congrArg (· * mod p.2 (z j)) (hl j))
      refine ⟨(⟨((q k₀).1, η.2), hmem⟩, (q k₀).2), ?_⟩
      have h2 : net ((q k₀).1, (q k₀).2) = η.1 :=
        congrArg (fun y : GainModParams A I G 2 dIn dOut => y.1) ((hq k₀).trans (hd k₀))
      rw [hΨ]
      exact Prod.ext h2 rfl
    · rintro _ ⟨q, rfl⟩
      refine mem_flatOn.2 fun zx => ?_
      -- at one timestep the direction is a sum of a rescaling and a layer symmetry
      have h1 := fderiv_gainCompFam hmod N (stream L d skips) c (fun _ : Fin 1 => zx.1) p (Ψ q)
        0 zx.2
      refine h1.trans ?_
      rw [hdir]
      exact mem_flatOn.1 (N.gainSymLin_mem_flatOn (stream L d skips) c
        (gainAtTimes mod (fun _ : Fin 1 => zx.1) p) (q.1.1.1, q.2)) (0, zx.2)
  -- and they are independent
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    have h1 : Ψ q = 0 := LinearMap.mem_ker.1 hq
    have h2 := hdir ![z₀, z k₀] q
    rw [h1, map_zero] at h2
    have h3 := gainSymLin_injective (hp k₀).1 (0 : Fin 2) (h2.symm.trans (map_zero _).symm)
    have h4 : q.1.1.1 = 0 :=
      congrArg (fun y : Modulation I G d × (∀ ℓ, N.syms.alg ℓ) × ∀ ℓ, N.syms.scal ℓ => y.1) h3
    have h5 : q.2 = 0 :=
      congrArg (fun y : Modulation I G d × (∀ ℓ, N.syms.alg ℓ) × ∀ ℓ, N.syms.scal ℓ => y.2) h3
    have h6 : q.1.1.2 = 0 := congrArg (fun y : GainParams A dIn dOut × W => y.2) h1
    exact Prod.ext (Subtype.ext (Prod.ext h4 h6)) h5
  have h1 := funDimOn_add_finrank_flatOn (gainCompFam A (stream L d skips) c mod) p
    fun zx => differentiableAt_gainCompFam hmod N _ c p zx
  have h2 : Module.finrank ℝ ((∀ ℓ, N.syms.alg ℓ) × ∀ ℓ, N.syms.scal ℓ) = N.syms.count := by
    have h3 : Module.finrank ℝ (∀ ℓ, N.syms.alg ℓ) = ∑ ℓ, Module.finrank ℝ (N.syms.alg ℓ) :=
      Module.finrank_pi_fintype ℝ
    have h4 : Module.finrank ℝ (∀ ℓ, N.syms.scal ℓ) = ∑ ℓ, Module.finrank ℝ (N.syms.scal ℓ) :=
      Module.finrank_pi_fintype ℝ
    rw [Module.finrank_prod, h3, h4, GainSyms.count, Finset.sum_add_distrib]
  have hr' : Module.finrank ℝ (R p.2) = r := hr
  rw [heq, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, hr', h2] at h1
  exact h1

end General

/-! ### The timestep pathway -/

section Borel

variable {ι m k d : Type*} [Fintype ι] [Fintype m] [Fintype k] [Fintype d]

/-- The measurable sets are the Borel sets of the topology of the norm. -/
private abbrev NormBorel (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] : Prop :=
  BorelSpace E

/-- For a product of two spaces. -/
private theorem normBorel_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace E]
    [MeasurableSpace F] (hE : NormBorel E) (hF : NormBorel F) : NormBorel (E × F) := by
  have : ProperSpace F := FiniteDimensional.proper_real F
  exact Prod.borelSpace

/-- For a power of a space. -/
private theorem normBorel_pi {n E : Type*} [Fintype n] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (hE : NormBorel E) : NormBorel (n → E) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  exact Pi.borelSpace

/-- For the real numbers. -/
private theorem normBorel_real : NormBorel ℝ := Real.borelSpace

/-- For matrices. -/
private theorem normBorel_matrix {a b : Type*} [Fintype a] [Fintype b] :
    NormBorel (Matrix a b ℝ) :=
  normBorel_pi (n := a) (E := b → ℝ) (normBorel_pi normBorel_real)

/-- For the modulations. -/
private theorem normBorel_modulation : NormBorel (Modulation I G d) :=
  normBorel_prod (normBorel_pi (normBorel_pi normBorel_real))
    (normBorel_pi (normBorel_pi normBorel_real))

/-- For the weights behind the modulation (12). -/
private theorem normBorel_adaWts : NormBorel (AdaWts ι m k I G d) :=
  normBorel_prod (normBorel_prod (normBorel_prod normBorel_matrix (normBorel_pi normBorel_real))
    (normBorel_prod normBorel_matrix (normBorel_pi normBorel_real)))
    (normBorel_prod (normBorel_pi normBorel_modulation) normBorel_modulation)

/-- For the weights behind the modulation of Qwen-Image-2.1. -/
private theorem normBorel_qwenWts : NormBorel (QwenWts ι m k I G d) :=
  normBorel_prod (normBorel_prod normBorel_matrix normBorel_matrix)
    (normBorel_pi normBorel_modulation)

end Borel

/-- For a gate `g = tanh y`, `ġ = λ g` says that `ẏ = ½ λ sinh(2 y)`. -/
private theorem eq_sinh_of_tanh {y y' l : ℝ}
    (h : (1 - Real.tanh y ^ 2) * y' = l * Real.tanh y) : y' = l / 2 * Real.sinh (2 * y) := by
  have hc := (Real.cosh_pos y).ne'
  have h1 := Real.cosh_sq y
  rw [Real.tanh_eq_sinh_div_cosh] at h
  field_simp at h
  rw [h1, add_sub_cancel_left, one_mul] at h
  rw [Real.sinh_two_mul, h]
  ring

section Pathway

variable {skips : Bool} (N : GainAdmissible A dIn dOut skips)
variable {ι m k : Type*} [Fintype ι] [Fintype m] [Fintype k] [Nonempty ι] [Nonempty m]

omit [DecidableEq d] in
/-- The rescaling by `λ` "now multiplies a column of `M` and an entry of `m`". -/
private noncomputable def rescaleLin (w : AdaWts ι m k I G d) :
    Modulation I G d →ₗ[ℝ] Modulation I G d × AdaWts ι m k I G d where
  toFun l := (l, (0, (fun i => l * w.2.1 i, l * w.2.2)))
  map_add' l l' := by
    refine Prod.ext rfl (Prod.ext (add_zero _).symm (Prod.ext (funext fun i => ?_) ?_))
    · exact add_mul _ _ _
    · exact add_mul _ _ _
  map_smul' r l := by
    refine Prod.ext rfl (Prod.ext (smul_zero _).symm (Prod.ext (funext fun i => ?_) ?_))
    · exact smul_mul_assoc _ _ _
    · exact smul_mul_assoc _ _ _

include N

/-- **Theorem 4 (ii), for the modulation (12):** at `S` given timesteps with different `τ(t)`,
`2 ≤ S ≤ d_c`, the functional dimension "is that of Theorem 2 for free modulations". -/
theorem GainAdmissible.ae_funDimOn_ada_times (ω : ι → ℝ) {S : ℕ} (hS : 2 ≤ S)
    (hSk : S ≤ Fintype.card k) {t : Fin S → ℝ} (ht : Function.Injective fun j => timeEmb ω (t j))
    (c : Sharing L I G) (hc : c.Enough skips)
    (μ : Measure (GainParams A dIn dOut × AdaWts ι m k I G d)) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (gainCompFam A (stream L d skips) c fun w j => adaMod ω w (t j)) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + N.syms.count)
      = Module.finrank ℝ (GainModParams A I G S dIn dOut) := by
  exact N.ae_funDimOn_times (hW := normBorel_adaWts) (hμ := hμ)
    (fun j => contDiff_adaMod ω (t j)) (surjective_adaMod ω hSk ht) c hc hS μ

/-- **Theorem 4 (ii), in the form of Qwen-Image-2.1.** -/
theorem GainAdmissible.ae_funDimOn_qwen_times (ω : ι → ℝ) {S : ℕ} (hS : 2 ≤ S)
    (hSk : S ≤ Fintype.card k) {t : Fin S → ℝ} (ht : Function.Injective fun j => timeEmb ω (t j))
    (c : Sharing L I G) (hc : c.Enough skips)
    (μ : Measure (GainParams A dIn dOut × QwenWts ι m k I G d)) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (gainCompFam A (stream L d skips) c fun w j => qwenMod ω w (t j)) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + N.syms.count)
      = Module.finrank ℝ (GainModParams A I G S dIn dOut) := by
  exact N.ae_funDimOn_times (hW := normBorel_qwenWts) (hμ := hμ)
    (fun j => contDiff_qwenMod ω (t j)) (surjective_qwenMod ω hSk ht) c hc hS μ

/-- **Theorem 4 (i), for the modulation (12):** at a set `J` of timesteps that contains an interval,
with and without skips and for almost all weights, "the functional dimension is `Params - K - layer
symmetries`". Here `2 ≤ d_c ≤ K`. -/
theorem GainAdmissible.ae_funDimOn_ada {ω : ι → ℝ} (hω : ∀ i, 0 < ω i)
    (hinj : Function.Injective ω) (h2 : 2 ≤ Fintype.card k)
    (hk : Fintype.card k ≤ Fintype.card d * (Fintype.card I + Fintype.card G)) {J : Set ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hJ : Set.Ioo t₀ t₁ ⊆ J) (c : Sharing L I G) (hc : c.Enough skips)
    (μ : Measure (GainParams A dIn dOut × AdaWts ι m k I G d)) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (gainCompFam A (stream L d skips) c fun w (t : J) => adaMod ω w t) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + N.syms.count)
      = Module.finrank ℝ (GainParams A dIn dOut × AdaWts ι m k I G d) := by
  have hne : Nonempty k := Fintype.card_pos_iff.1 (by omega)
  -- the timesteps
  obtain ⟨t₂, h02, h21, hτ⟩ := exists_injOn_timeEmb hω ht
  obtain ⟨T₀, hT₀, hrigid, -⟩ := exists_times_pathway (m := m) (k := k) hω hinj h02
  obtain ⟨z₀, T₁, ⟨z₁, hz₁⟩, hT, hne'⟩ := exists_timesteps h02 hτ
    ((Set.Ioo_subset_Ioo_right h21).trans hJ) T₀ hT₀
  refine N.ae_funDimOn_comp (hW := normBorel_adaWts) (hμ := hμ) (κ := T₁) (Z := J)
    (mod := fun w (t : J) => adaMod ω w t) (fun t => contDiff_adaMod ω (t : ℝ)) c hc ⟨z₁, hz₁⟩ z₀
    (fun z => (z : J)) (fun z => ?_) (fun w => LinearMap.range (rescaleLin w)) _ ?_ μ
  · -- a pair of timesteps
    exact surjective_adaMod ω h2 (t := fun i => (![z₀, (z : J)] i : J))
      (injective_pair (hne' z z.2))
  · -- the relation at generic weights
    have hP := comp_linear hrigid
      (LinearMap.fst ℝ (PathWts ι m k) ((k → Modulation I G d) × Modulation I G d))
      LinearMap.fst_surjective
    have hM := comp_linear (generically_linearIndependent (k := k) (E := Modulation I G d)
      (by rw [finrank_modulation]; exact hk))
      ((LinearMap.fst ℝ (k → Modulation I G d) (Modulation I G d)).comp
        (LinearMap.snd ℝ (PathWts ι m k) ((k → Modulation I G d) × Modulation I G d)))
      (fun M => ⟨(0, (M, 0)), rfl⟩)
    refine (hP.and hM).mono fun w hw => ⟨?_, ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj fun l l' h => congrArg Prod.fst h, finrank_modulation]
    · -- the rescalings keep the relation at all timesteps
      rintro _ ⟨l, rfl⟩ t
      show fderiv ℝ (fun w : AdaWts ι m k I G d => adaMod ω w t) w
        (0, (fun i => l * w.2.1 i, l * w.2.2)) = l * adaMod ω w t
      rw [fderiv_adaMod, pathwayDir_zero, adaMod, mul_add, Finset.mul_sum]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, mul_smul_comm]
    · -- and there are no others
      intro l η _ he
      have h3 : ∀ t ∈ (T₀ : Set ℝ), ∑ i, pathwayDir ω w.1 η.1 t i • w.2.1 i
          = ∑ i, pathway ω w.1 t i • (l * w.2.1 i - η.2.1 i) + (l * w.2.2 - η.2.2) := by
        intro t ht
        obtain ⟨z, hz, rfl⟩ := hT t ht
        have h4 : fderiv ℝ (fun w : AdaWts ι m k I G d => adaMod ω w z) w η
            = l * adaMod ω w z := he ⟨z, hz⟩
        rw [fderiv_adaMod, adaMod, mul_add, Finset.mul_sum] at h4
        simp only [smul_sub, Finset.sum_sub_distrib, ← mul_smul_comm]
        linear_combination (exp := 1) h4
      obtain ⟨h5, h6, h7⟩ := eq_zero_of_relation hw.1 hw.2 h3
      refine ⟨l, Prod.ext rfl (Prod.ext h5.symm (Prod.ext (funext fun i => ?_) ?_))⟩
      · exact sub_eq_zero.1 (congrFun h6 i)
      · exact sub_eq_zero.1 h7

/-- **Theorem 4 (i), in the form of Qwen-Image-2.1:** at a set `J` of timesteps that contains an
interval, with and without skips and for almost all weights, "with scales of at least `d_c` entries
in total, it is `Params - layer symmetries`". Here `2 ≤ d_c`. -/
theorem GainAdmissible.ae_funDimOn_qwen {ω : ι → ℝ} (hω : ∀ i, 0 < ω i)
    (hinj : Function.Injective ω) (h2 : 2 ≤ Fintype.card k)
    (hk : Fintype.card k ≤ Fintype.card I * Fintype.card d) {J : Set ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hJ : Set.Ioo t₀ t₁ ⊆ J) (c : Sharing L I G) (hc : c.Enough skips)
    (μ : Measure (GainParams A dIn dOut × QwenWts ι m k I G d)) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (gainCompFam A (stream L d skips) c fun w (t : J) => qwenMod ω w t) p
        + N.syms.count
      = Module.finrank ℝ (GainParams A dIn dOut × QwenWts ι m k I G d) := by
  classical
  have hne : Nonempty k := Fintype.card_pos_iff.1 (by omega)
  -- the timesteps
  obtain ⟨t₂, h02, h21, hτ⟩ := exists_injOn_timeEmb hω ht
  obtain ⟨T₀, hT₀, -, hrigid⟩ := exists_times_pathway (m := m) (k := k) hω hinj h02
  obtain ⟨T₁, hT₁, hsinh⟩ := exists_times_sinh (m := m) (k := k) hω hinj h02
  obtain ⟨z₀, T₂, ⟨z₁, hz₁⟩, hT, hne'⟩ := exists_timesteps h02 hτ
    ((Set.Ioo_subset_Ioo_right h21).trans hJ) (T₀ ∪ T₁) (by
      rw [Finset.coe_union]
      exact Set.union_subset hT₀ hT₁)
  have key := N.ae_funDimOn_comp (hW := normBorel_qwenWts) (hμ := hμ) (κ := T₂) (Z := J)
    (mod := fun w (t : J) => qwenMod ω w t) (fun t => contDiff_qwenMod ω (t : ℝ)) c hc ⟨z₁, hz₁⟩ z₀
    (fun z => (z : J)) (fun z => ?_) (fun _ => ⊥) 0 ?_ μ
  · filter_upwards [key] with p hp
    rwa [zero_add] at hp
  · -- a pair of timesteps
    exact surjective_qwenMod ω h2 (t := fun i => (![z₀, (z : J)] i : J))
      (injective_pair (hne' z z.2))
  · -- the relation at generic weights
    have hP := comp_linear hrigid
      (LinearMap.fst ℝ (Matrix (ι ⊕ ι) m ℝ × Matrix m k ℝ) (k → Modulation I G d))
      LinearMap.fst_surjective
    have hM := comp_linear (generically_linearIndependent (k := k) (E := I → d → ℝ)
      (by rw [Module.finrank_pi_fintype]; simpa using hk))
      ({ toFun := fun w l => (w.2 l).1
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : QwenWts ι m k I G d →ₗ[ℝ] (k → I → d → ℝ))
      (fun M => ⟨(0, fun l => (M l, 0)), rfl⟩)
    have hS : ∀ x : G × d, Generically fun w : QwenWts ι m k I G d =>
        SinhRigid ω T₁ (noBias ι m k w.1) fun l => (w.2 l).2 x.1 x.2 := fun x =>
      comp_linear hsinh
        ({ toFun := fun w => (w.1, fun l => (w.2 l).2 x.1 x.2)
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl } :
          QwenWts ι m k I G d →ₗ[ℝ] (Matrix (ι ⊕ ι) m ℝ × Matrix m k ℝ) × (k → ℝ))
        (fun v => ⟨(v.1, fun l => (0, fun _ _ => v.2 l)), rfl⟩)
    refine ((hP.and hM).and (Generically.all hS)).mono fun w hw => ⟨finrank_bot ℝ _, ?_, ?_⟩
    · -- there are no rescalings
      intro q hq t
      rw [(Submodule.mem_bot ℝ).1 hq]
      show fderiv ℝ (fun w : QwenWts ι m k I G d => qwenMod ω w t) w 0 = 0 * qwenMod ω w t
      rw [map_zero, zero_mul]
    · intro l η _ he
      obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hw
      have he' : ∀ t ∈ T₀ ∪ T₁, fderiv ℝ (fun w : QwenWts ι m k I G d => qwenMod ω w t) w η
          = l * qwenMod ω w t := by
        intro t ht
        obtain ⟨z, hz, rfl⟩ := hT t ht
        exact he ⟨z, hz⟩
      -- the scales
      have h3 : ∀ t ∈ (T₀ : Set ℝ),
          ∑ i, pathwayDir ω (noBias ι m k w.1) (noBias ι m k η.1) t i • (w.2 i).1
            = ∑ i, pathway ω (noBias ι m k w.1) t i • (l.1 * (w.2 i).1 - (η.2 i).1) + l.1 := by
        intro t ht
        have h4 := congrArg Prod.fst (he' t (Finset.mem_union_left _ (Finset.mem_coe.1 ht)))
        rw [fderiv_qwenMod] at h4
        have h5 : (pathMulDir ω (noBias ι m k) w η t).1
            = ∑ i, pathway ω (noBias ι m k w.1) t i • (η.2 i).1
              + ∑ i, pathwayDir ω (noBias ι m k w.1) (noBias ι m k η.1) t i • (w.2 i).1 := by
          simp only [pathMulDir, Prod.fst_add, Prod.fst_sum, Prod.smul_fst]
        have h6 : (l * qwenMod ω w t).1 = l.1
            + ∑ i, pathway ω (noBias ι m k w.1) t i • (l.1 * (w.2 i).1) := by
          funext i a
          simp only [qwenMod, Prod.fst_mul, Pi.mul_apply, Pi.add_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, mul_add, mul_one, Finset.mul_sum]
          exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
        have h7 := h5.symm.trans (h4.trans h6)
        simp only [smul_sub, Finset.sum_sub_distrib]
        linear_combination (exp := 1) h7
      obtain ⟨h5, h6, h7⟩ := eq_zero_of_relation hw1 hw2 h3
      -- the gates
      have h8 : ∀ g a, (fun i => (η.2 i).2 g a) = 0 ∧ l.2 g a / 2 = 0 := by
        intro g a
        refine hw3 (g, a) _ _ fun t ht => ?_
        have h9 := congrFun (congrFun (congrArg Prod.snd
          (he' t (Finset.mem_union_right _ (Finset.mem_coe.1 ht)))) g) a
        rw [fderiv_qwenMod] at h9
        have h10 : (pathMulDir ω (noBias ι m k) w η t).2 g a
            = pathway ω (noBias ι m k w.1) t ⬝ᵥ fun i => (η.2 i).2 g a := by
          rw [pathMulDir, h5, map_zero, pathwayDir_zero]
          simp [Prod.snd_sum, Finset.sum_apply, dotProduct]
        have h11 : (pathMul ω (noBias ι m k) w t).2 g a
            = pathway ω (noBias ι m k w.1) t ⬝ᵥ fun i => (w.2 i).2 g a := by
          simp [pathMul, Prod.snd_sum, Finset.sum_apply, dotProduct]
        refine eq_sinh_of_tanh ?_
        rw [← h10, ← h11]
        refine h9.trans ?_
        show l.2 g a * (qwenMod ω w t).2 g a = _
        rw [qwenMod_eq ω w t]
        rfl
      refine (Submodule.mem_bot ℝ).2 (Prod.ext (Prod.ext h7 (funext fun g => funext fun a => ?_))
        (Prod.ext h5 (funext fun i => Prod.ext ?_ (funext fun g => funext fun a => ?_))))
      · have h12 := (h8 g a).2
        show l.2 g a = 0
        linarith
      · have h13 := congrFun h6 i
        simp only [h7, zero_mul, zero_sub, Pi.zero_apply, neg_eq_zero] at h13
        exact h13
      · exact congrFun (h8 g a).1 i

end Pathway

end Diffusion
