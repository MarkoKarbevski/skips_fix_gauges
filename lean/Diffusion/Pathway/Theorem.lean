import Diffusion.Modulated.Computed
import Diffusion.Pathway.Generic

/-!
# Theorem 4 for the timestep pathway

Paper, **Theorem 4** (Computed modulation): "Let the modulation in Theorem 2 be computed by (4)
with `2 ≤ d_c ≤ K`, and let `Params` count the weights of the pathway in its place. (i) At all
timesteps of an interval, with and without skips and for almost all weights, the functional
dimension is `Params - K - layer symmetries`. In the form of Qwen-Image-2.1, with scales of at least
`d_c` entries in total, it is `Params - layer symmetries`. (ii) At `S` given timesteps with
different `τ(t)`, `2 ≤ S ≤ d_c`, it is that of Theorem 2 for free modulations: of all the weights
of the pathway, `(S - 1) K` count."

The theorems here are for any admissible layers (`Modulated/Transformer.lean`).
`Diffusion/Main.lean` has them for the networks of the paper with all widths and counts written out.

* `AdaWts`, `adaMod`: the weights `(A, a, B, b)`, `M` and `m`, and the modulation `φ(t) M + m` of
  equation (4). `QwenWts`, `qwenMod`: "Qwen-Image-2.1 has no biases, the scales `1 + φ(t) M` and
  the gates `tanh(φ(t) M')`."
* `eq_zero_of_relation`: the step of the proof that uses Lemma 9 (i) and (ii).
* `Admissible.ae_funDimOn_ada`, `Admissible.ae_funDimOn_qwen`: part (i).
* `Admissible.ae_funDimOn_ada_times`, `Admissible.ae_funDimOn_qwen_times`: part (ii).
-/

namespace Diffusion

open Matrix Skips MeasureTheory
open HyperLatent (Generically)
open scoped Matrix.Norms.Elementwise

/-! ### Combinations of independent vectors -/

section Independent

variable {k E : Type*} [Fintype k] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coefficients of a combination of independent vectors are a linear function of it: "`M` has a
right inverse". -/
theorem exists_coeffs {v : k → E} (hv : LinearIndependent ℝ v) :
    ∃ ρ : E →ₗ[ℝ] (k → ℝ), ∀ a : k → ℝ, ρ (∑ l, a l • v l) = a := by
  obtain ⟨ρ, hρ⟩ := (Fintype.linearCombination ℝ v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hv))
  exact ⟨ρ, fun a => congrArg (fun f : (k → ℝ) →ₗ[ℝ] (k → ℝ) => f a) hρ⟩

/-- **Independent rows:** "The rows `φ(t_1), …, φ(t_S)` are linearly independent […], so `M` can
give the modulations at the `S` timesteps any values". -/
theorem exists_sum_smul_eq {S : ℕ} {v : Fin S → k → ℝ} (hv : LinearIndependent ℝ v)
    (y : Fin S → E) : ∃ M : k → E, ∀ i, ∑ l, v i l • M l = y i := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_coeffs hv
  have h1 : ∀ i, ρ (v i) = Pi.single i 1 := by
    intro i
    have h := hρ (Pi.single i 1)
    rwa [Finset.sum_eq_single i, Pi.single_eq_same, one_smul] at h
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_smul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  refine ⟨fun l => ∑ i, ρ (Pi.single l 1) i • y i, fun i => ?_⟩
  have h2 : ∀ i', ∑ l, v i l * ρ (Pi.single l 1) i' = (Pi.single i 1 : Fin S → ℝ) i' := by
    intro i'
    have h3 : v i = ∑ l, v i l • (Pi.single l 1 : k → ℝ) := by
      funext l
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← h1 i]
    conv_rhs => rw [h3, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  calc ∑ l, v i l • ∑ i', ρ (Pi.single l 1) i' • y i'
      = ∑ i', (∑ l, v i l * ρ (Pi.single l 1) i') • y i' := by
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
    _ = ∑ i', (Pi.single i 1 : Fin S → ℝ) i' • y i' := by simp only [h2]
    _ = y i := by
        rw [Finset.sum_eq_single i, Pi.single_eq_same, one_smul]
        · intro j _ hj
          rw [Pi.single_eq_of_ne hj, zero_smul]
        · intro h
          exact absurd (Finset.mem_univ i) h

/-- Generic vectors, at most as many as the dimension, are independent: "As `d_c ≤ K`, `M` has a
right inverse for almost all weights". -/
theorem generically_linearIndependent [FiniteDimensional ℝ E]
    (h : Fintype.card k ≤ Module.finrank ℝ E) :
    Generically fun M : k → E => LinearIndependent ℝ M := by
  -- the first vectors of a basis
  obtain ⟨φ⟩ : Nonempty (k ↪ Fin (Module.finrank ℝ E)) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  let b := Module.finBasis ℝ E
  have h0 : LinearIndependent ℝ fun l => b (φ l) := b.linearIndependent.comp _ φ.injective
  refine (generically_injective (fun M : k → E => Fintype.linearCombination ℝ M) (fun a => ?_)
    (x₀ := fun l => b (φ l))
    (linearIndependent_iff_injective_fintypeLinearCombination.1 h0)).mono fun M hM =>
      linearIndependent_iff_injective_fintypeLinearCombination.2 hM
  show ContDiff ℝ ⊤ fun M : k → E => ∑ l, a l • M l
  exact ContDiff.sum fun l _ => contDiff_const.smul (contDiff_pi.1 contDiff_id l)

end Independent

/-! ### The products `φ M` -/

section Combination

variable {ι m k : Type*} [Fintype ι] [Fintype m] [Fintype k]
variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product `φ(t) M` for a matrix `M` with the rows `M l`, and for the weights `j v` of the
pathway: `j` is the identity, or `noBias` without biases. -/
noncomputable def pathMul (ω : ι → ℝ) (j : V →ₗ[ℝ] PathWts ι m k) (w : V × (k → E)) (t : ℝ) : E :=
  ∑ l, pathway ω (j w.1) t l • w.2 l

/-- Its derivative `φ Ṁ + φ̇ M`. -/
noncomputable def pathMulDir (ω : ι → ℝ) (j : V →ₗ[ℝ] PathWts ι m k) (w η : V × (k → E)) (t : ℝ) :
    E :=
  ∑ l, pathway ω (j w.1) t l • η.2 l + ∑ l, pathwayDir ω (j w.1) (j η.1) t l • w.2 l

theorem contDiff_pathMul (ω : ι → ℝ) (j : V →ₗ[ℝ] PathWts ι m k) (t : ℝ) :
    ContDiff ℝ ⊤ fun w : V × (k → E) => pathMul ω j w t := by
  have h1 : ContDiff ℝ ⊤ fun w : V × (k → E) => pathway ω (j w.1) t :=
    (contDiff_pathway ω t).comp ((contDiff_linear j).comp contDiff_fst)
  exact ContDiff.sum fun l _ => (contDiff_pi.1 h1 l).smul (contDiff_pi.1 contDiff_snd l)

theorem fderiv_pathMul (ω : ι → ℝ) (j : V →ₗ[ℝ] PathWts ι m k) (w η : V × (k → E)) (t : ℝ) :
    fderiv ℝ (fun w : V × (k → E) => pathMul ω j w t) w η = pathMulDir ω j w η t := by
  -- the derivative of `φ`
  have h0 : HasFDerivAt (fun w : V × (k → E) => j w.1)
      ((LinearMap.toContinuousLinearMap j).comp (ContinuousLinearMap.fst ℝ V (k → E))) w :=
    ((LinearMap.toContinuousLinearMap j).comp (ContinuousLinearMap.fst ℝ V (k → E))).hasFDerivAt
  have h1 : HasFDerivAt (fun w : V × (k → E) => pathway ω (j w.1) t)
      ((fderiv ℝ (fun q : PathWts ι m k => pathway ω q t) (j w.1)).comp
        ((LinearMap.toContinuousLinearMap j).comp (ContinuousLinearMap.fst ℝ V (k → E)))) w :=
    HasFDerivAt.comp (g := fun q : PathWts ι m k => pathway ω q t) w
      (((contDiff_pathway ω t).differentiable (by simp)) (j w.1)).hasFDerivAt h0
  have h2 : ∀ l, HasFDerivAt (fun w : V × (k → E) => pathway ω (j w.1) t l • w.2 l)
      (pathway ω (j w.1) t l •
          ((ContinuousLinearMap.proj l).comp (ContinuousLinearMap.snd ℝ V (k → E)))
        + ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : k => ℝ) l).comp
          ((fderiv ℝ (fun q : PathWts ι m k => pathway ω q t) (j w.1)).comp
            ((LinearMap.toContinuousLinearMap j).comp
              (ContinuousLinearMap.fst ℝ V (k → E))))).smulRight (w.2 l)) w := fun l =>
    ((hasFDerivAt_pi'.1 h1) l).smul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : k => E) l).hasFDerivAt.comp w
        hasFDerivAt_snd)
  have h3 := (HasFDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) => h2 l).fderiv
  have h4 : fderiv ℝ (fun w : V × (k → E) => pathMul ω j w t) w = _ := h3
  rw [h4, _root_.sum_apply, pathMulDir, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← fderiv_pathway]
  rfl

/-- Along the direction zero the pathway does not move. -/
theorem pathwayDir_zero (ω : ι → ℝ) (q : PathWts ι m k) (t : ℝ) : pathwayDir ω q 0 t = 0 :=
  (pathwayDirLin ω q t).map_zero

omit [FiniteDimensional ℝ V] in
/-- **The step with Lemma 9 (i) and (ii):** "As `d_c ≤ K`, `M` has a right inverse for almost all
weights, so `φ̇ = φ X + x`, and Lemma 9 gives `Ȧ = 0`, `ȧ = 0`, `Ḃ = 0`, `ḃ = 0`", and then "by (i)
of the lemma" the other terms vanish. The relation is `φ̇ M = φ N + n`. -/
theorem eq_zero_of_relation [FiniteDimensional ℝ E] [Nonempty k] {ω : ι → ℝ} {T₀ : Set ℝ}
    {j : V →ₗ[ℝ] PathWts ι m k} {q : PathWts ι m k} (h : PathRigid ω T₀ j q) {M : k → E}
    (hM : LinearIndependent ℝ M) {η : V} {N : k → E} {n : E}
    (he : ∀ t ∈ T₀, ∑ l, pathwayDir ω q (j η) t l • M l = ∑ l, pathway ω q t l • N l + n) :
    η = 0 ∧ N = 0 ∧ n = 0 := by
  obtain ⟨ρ, hρ⟩ := exists_coeffs hM
  have hη : η = 0 := (h η (Matrix.of fun l => ρ (N l)) (ρ n) fun t ht => by
    have h1 := congrArg ρ (he t ht)
    rw [hρ, map_add, map_sum] at h1
    rw [h1]
    congr 1
    funext l'
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]).1
  subst hη
  have h2 : ∀ t ∈ T₀, ∑ l, pathway ω q t l • N l + n = 0 := by
    intro t ht
    rw [← he t ht, map_zero, pathwayDir_zero]
    simp
  -- every linear function of the rows vanishes
  have h3 : ∀ f : Module.Dual ℝ E, (fun l => f (N l)) = 0 ∧ f n = 0 := fun f =>
    h.eq_zero fun t ht => by
      have h4 := congrArg f (h2 t ht)
      rw [map_add, map_sum, map_zero] at h4
      rw [← h4]
      simp [dotProduct]
  exact ⟨rfl, funext fun l => (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun f =>
    congrFun (h3 f).1 l, (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun f => (h3 f).2⟩

end Combination

/-! ### The two forms of the modulation -/

section Forms

variable {ι m k I G d : Type*} [Fintype ι] [Fintype m] [Fintype k] [Fintype I] [Fintype G]
  [Fintype d]

/-- **The weights behind a modulation of the form (4):** the pathway with the weights `(A, a)` and
`(B, b)`, the matrix `M` with the rows `M_1, …, M_{d_c}`, and the row `m`. The rows of `M` and `m`
have `K` entries, one for every entry of a scale or a gate. -/
abbrev AdaWts (ι m k I G d : Type*) : Type _ :=
  PathWts ι m k × ((k → Modulation I G d) × Modulation I G d)

/-- **The modulation (4)** at the timestep `t`: `φ(t) M + m`. -/
noncomputable def adaMod (ω : ι → ℝ) (w : AdaWts ι m k I G d) (t : ℝ) : Modulation I G d :=
  ∑ l, pathway ω w.1 t l • w.2.1 l + w.2.2

/-- **The weights behind the modulation of Qwen-Image-2.1:** `A` and `B`, and the matrices `M` and
`M'`, here one matrix with a column for every entry of a scale or a gate. "Qwen-Image-2.1 has no
biases". -/
abbrev QwenWts (ι m k I G d : Type*) : Type _ :=
  (Matrix (ι ⊕ ι) m ℝ × Matrix m k ℝ) × (k → Modulation I G d)

/-- **The modulation of Qwen-Image-2.1** at the timestep `t`: "the scales `1 + φ(t) M` and the gates
`tanh(φ(t) M')`". -/
noncomputable def qwenMod (ω : ι → ℝ) (w : QwenWts ι m k I G d) (t : ℝ) : Modulation I G d :=
  (fun i a => 1 + ∑ l, pathway ω (noBias ι m k w.1) t l * (w.2 l).1 i a,
    fun g a => Real.tanh (∑ l, pathway ω (noBias ι m k w.1) t l * (w.2 l).2 g a))

/-! #### The Borel sets of the spaces of weights -/

/-- The measurable sets are the Borel sets of the topology of the norm. -/
private abbrev NormBorel (E : Type*) [NormedAddCommGroup E] [MeasurableSpace E] : Prop :=
  BorelSpace E

private theorem normBorel_prod {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace E]
    [MeasurableSpace F] (hE : NormBorel E) (hF : NormBorel F) : NormBorel (E × F) := by
  have : ProperSpace F := FiniteDimensional.proper_real F
  exact Prod.borelSpace

private theorem normBorel_pi {n E : Type*} [Fintype n] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (hE : NormBorel E) : NormBorel (n → E) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  exact Pi.borelSpace

private theorem normBorel_real : NormBorel ℝ := Real.borelSpace

private theorem normBorel_matrix {a b : Type*} [Fintype a] [Fintype b] :
    NormBorel (Matrix a b ℝ) :=
  normBorel_pi (n := a) (E := b → ℝ) (normBorel_pi normBorel_real)

private theorem normBorel_modulation : NormBorel (Modulation I G d) :=
  normBorel_prod (normBorel_pi (normBorel_pi normBorel_real))
    (normBorel_pi (normBorel_pi normBorel_real))

private theorem normBorel_adaWts : NormBorel (AdaWts ι m k I G d) :=
  normBorel_prod (normBorel_prod (normBorel_prod normBorel_matrix (normBorel_pi normBorel_real))
    (normBorel_prod normBorel_matrix (normBorel_pi normBorel_real)))
    (normBorel_prod (normBorel_pi normBorel_modulation) normBorel_modulation)

private theorem normBorel_qwenWts : NormBorel (QwenWts ι m k I G d) :=
  normBorel_prod (normBorel_prod normBorel_matrix normBorel_matrix)
    (normBorel_pi normBorel_modulation)

/-! #### With biases -/

theorem contDiff_adaMod (ω : ι → ℝ) (t : ℝ) :
    ContDiff ℝ 1 fun w : AdaWts ι m k I G d => adaMod ω w t := by
  have h0 := contDiff_pathMul (ι := ι) (m := m) (k := k) (V := PathWts ι m k)
    (E := Modulation I G d) ω LinearMap.id t
  have h1 : ContDiff ℝ ⊤ fun w : AdaWts ι m k I G d =>
      pathMul (V := PathWts ι m k) (E := Modulation I G d) ω LinearMap.id (w.1, w.2.1) t :=
    h0.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  exact (h1.add (contDiff_snd.comp contDiff_snd)).of_le le_top

theorem fderiv_adaMod (ω : ι → ℝ) (w η : AdaWts ι m k I G d) (t : ℝ) :
    fderiv ℝ (fun w : AdaWts ι m k I G d => adaMod ω w t) w η
      = ∑ l, pathway ω w.1 t l • η.2.1 l + ∑ l, pathwayDir ω w.1 η.1 t l • w.2.1 l + η.2.2 := by
  let P : AdaWts ι m k I G d →L[ℝ] PathWts ι m k × (k → Modulation I G d) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let Q : AdaWts ι m k I G d →L[ℝ] Modulation I G d :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let F : PathWts ι m k × (k → Modulation I G d) → Modulation I G d := fun v =>
    pathMul (V := PathWts ι m k) (E := Modulation I G d) ω LinearMap.id v t
  have h0 : ContDiff ℝ ⊤ F := contDiff_pathMul (V := PathWts ι m k) ω LinearMap.id t
  have h1 : HasFDerivAt (fun w : AdaWts ι m k I G d => F (P w))
      ((fderiv ℝ F (P w)).comp P) w :=
    HasFDerivAt.comp (g := F) w ((h0.differentiable (by simp)) (P w)).hasFDerivAt P.hasFDerivAt
  have h2 : HasFDerivAt (fun w : AdaWts ι m k I G d => adaMod ω w t)
      ((fderiv ℝ F (P w)).comp P + Q) w := h1.add Q.hasFDerivAt
  have h3 : fderiv ℝ F (P w) (P η) = pathMulDir (V := PathWts ι m k) ω LinearMap.id (P w) (P η) t :=
    fderiv_pathMul (V := PathWts ι m k) ω LinearMap.id (P w) (P η) t
  rw [h2.fderiv]
  show fderiv ℝ F (P w) (P η) + Q η = _
  rw [h3]
  rfl

/-! #### The form of Qwen-Image-2.1 -/

/-- The map that makes a modulation of `φ(t) M`: `1 + x` for the scales, `tanh x` for the gates. -/
noncomputable def squash (x : Modulation I G d) : Modulation I G d :=
  (fun i a => 1 + x.1 i a, fun g a => Real.tanh (x.2 g a))

theorem qwenMod_eq (ω : ι → ℝ) (w : QwenWts ι m k I G d) (t : ℝ) :
    qwenMod ω w t = squash (pathMul ω (noBias ι m k) w t) := by
  refine Prod.ext (funext fun i => funext fun a => ?_) (funext fun g => funext fun a => ?_)
  · simp [qwenMod, squash, pathMul, Prod.fst_sum, Finset.sum_apply]
  · simp [qwenMod, squash, pathMul, Prod.snd_sum, Finset.sum_apply]

theorem contDiff_squash : ContDiff ℝ ⊤ (squash : Modulation I G d → Modulation I G d) := by
  have h1 : ∀ i a, ContDiff ℝ ⊤ fun x : Modulation I G d => x.1 i a := fun i a =>
    contDiff_linear
      { toFun := fun x : Modulation I G d => x.1 i a
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have h2 : ∀ g a, ContDiff ℝ ⊤ fun x : Modulation I G d => x.2 g a := fun g a =>
    contDiff_linear
      { toFun := fun x : Modulation I G d => x.2 g a
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  exact (contDiff_pi.2 fun i => contDiff_pi.2 fun a => contDiff_const.add (h1 i a)).prodMk
    (contDiff_pi.2 fun g => contDiff_pi.2 fun a => analyticOnNhd_tanh.contDiff.comp (h2 g a))

theorem fderiv_squash (x ξ : Modulation I G d) : fderiv ℝ squash x ξ
    = (ξ.1, fun g a => (1 - Real.tanh (x.2 g a) ^ 2) * ξ.2 g a) := by
  have hline : HasDerivAt (fun s : ℝ => x + s • ξ) ξ 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x).congr_deriv (one_smul ℝ ξ)
  have h0 : x + (0 : ℝ) • ξ = x := by rw [zero_smul, add_zero]
  have h1 := ((contDiff_squash (I := I) (G := G) (d := d)).differentiable (by simp)
    x).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline h0.symm
  refine h1.unique (HasDerivAt.prodMk ?_ ?_)
  · refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun a => ?_
    show HasDerivAt (fun s : ℝ => 1 + (x.1 i a + s * ξ.1 i a)) (ξ.1 i a) 0
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (ξ.1 i a)).const_add (x.1 i a)).const_add 1
  · refine hasDerivAt_pi.2 fun g => hasDerivAt_pi.2 fun a => ?_
    have h2 : HasDerivAt (fun s : ℝ => x.2 g a + s * ξ.2 g a) (ξ.2 g a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ξ.2 g a)).const_add (x.2 g a)
    exact (hasDerivAt_tanh (x.2 g a)).comp_of_eq (0 : ℝ) h2 (by simp)

theorem contDiff_qwenMod (ω : ι → ℝ) (t : ℝ) :
    ContDiff ℝ 1 fun w : QwenWts ι m k I G d => qwenMod ω w t := by
  have h1 : (fun w : QwenWts ι m k I G d => qwenMod ω w t)
      = fun w => squash (pathMul ω (noBias ι m k) w t) := funext fun w => qwenMod_eq ω w t
  rw [h1]
  exact (contDiff_squash.comp (contDiff_pathMul ω (noBias ι m k) t)).of_le le_top

theorem fderiv_qwenMod (ω : ι → ℝ) (w η : QwenWts ι m k I G d) (t : ℝ) :
    fderiv ℝ (fun w : QwenWts ι m k I G d => qwenMod ω w t) w η
      = ((pathMulDir ω (noBias ι m k) w η t).1, fun g a =>
        (1 - Real.tanh ((pathMul ω (noBias ι m k) w t).2 g a) ^ 2)
          * (pathMulDir ω (noBias ι m k) w η t).2 g a) := by
  let F : QwenWts ι m k I G d → Modulation I G d := fun w => pathMul ω (noBias ι m k) w t
  have h0 : ContDiff ℝ ⊤ F := contDiff_pathMul ω (noBias ι m k) t
  have h1 : HasFDerivAt (fun w : QwenWts ι m k I G d => squash (F w))
      ((fderiv ℝ squash (F w)).comp (fderiv ℝ F w)) w :=
    HasFDerivAt.comp (g := squash) w
      ((contDiff_squash.differentiable (by simp)) (F w)).hasFDerivAt
      ((h0.differentiable (by simp)) w).hasFDerivAt
  have h2 : (fun w : QwenWts ι m k I G d => qwenMod ω w t) = fun w => squash (F w) :=
    funext fun w => qwenMod_eq ω w t
  have h3 : fderiv ℝ F w η = pathMulDir ω (noBias ι m k) w η t :=
    fderiv_pathMul ω (noBias ι m k) w η t
  rw [h2, h1.fderiv]
  show fderiv ℝ squash (F w) (fderiv ℝ F w η) = _
  rw [h3, fderiv_squash]

/-! #### The modulations at a few timesteps take all values -/

/-- "the rows `φ(t_1), …, φ(t_S)` are linearly independent for almost all weights by Lemma 9 (iv),
so `M` can give the modulations at the `S` timesteps any values […]. The map from the weights of
the pathway to the `S · K` free entries is then a submersion". -/
theorem surjective_adaMod [Nonempty ι] [Nonempty m] (ω : ι → ℝ) {S : ℕ} (hS : S ≤ Fintype.card k)
    {t : Fin S → ℝ} (ht : Function.Injective fun j => timeEmb ω (t j)) :
    Generically fun w : AdaWts ι m k I G d => Function.Surjective fun (η : AdaWts ι m k I G d)
      (j : Fin S) => fderiv ℝ (fun w : AdaWts ι m k I G d => adaMod ω w (t j)) w η := by
  have h1 := comp_linear (generically_linearIndependent_pathway (m := m) (k := k) ω hS ht)
    (LinearMap.fst ℝ (PathWts ι m k) ((k → Modulation I G d) × Modulation I G d))
    LinearMap.fst_surjective
  refine h1.mono fun w hw y => ?_
  obtain ⟨M, hM⟩ := exists_sum_smul_eq (E := Modulation I G d) hw y
  refine ⟨(0, (M, 0)), funext fun j => ?_⟩
  show fderiv ℝ (fun w : AdaWts ι m k I G d => adaMod ω w (t j)) w (0, (M, 0)) = y j
  rw [fderiv_adaMod, pathwayDir_zero]
  simpa using hM j

/-- The same in the form of Qwen-Image-2.1, "also if they pass through `tanh`". -/
theorem surjective_qwenMod [Nonempty ι] [Nonempty m] (ω : ι → ℝ) {S : ℕ}
    (hS : S ≤ Fintype.card k) {t : Fin S → ℝ}
    (ht : Function.Injective fun j => timeEmb ω (t j)) :
    Generically fun w : QwenWts ι m k I G d => Function.Surjective fun (η : QwenWts ι m k I G d)
      (j : Fin S) => fderiv ℝ (fun w : QwenWts ι m k I G d => qwenMod ω w (t j)) w η := by
  have h1 := comp_linear (generically_linearIndependent_noBias (m := m) (k := k) ω hS ht)
    (LinearMap.fst ℝ (Matrix (ι ⊕ ι) m ℝ × Matrix m k ℝ) (k → Modulation I G d))
    LinearMap.fst_surjective
  refine h1.mono fun w hw y => ?_
  -- undo the derivative of `tanh`, which is not zero
  have hpos : ∀ x : ℝ, 1 - Real.tanh x ^ 2 ≠ 0 := fun x => by
    have h2 := Real.tanh_sq_lt_one x
    exact (sub_pos.2 h2).ne'
  obtain ⟨M, hM⟩ := exists_sum_smul_eq (E := Modulation I G d) hw fun j =>
    ((y j).1, fun g a => (1 - Real.tanh ((pathMul ω (noBias ι m k) w (t j)).2 g a) ^ 2)⁻¹
      * (y j).2 g a)
  refine ⟨(0, M), funext fun j => ?_⟩
  show fderiv ℝ (fun w : QwenWts ι m k I G d => qwenMod ω w (t j)) w (0, M) = y j
  have h2 : pathMulDir ω (noBias ι m k) w (0, M) (t j)
      = ∑ l, pathway ω (noBias ι m k w.1) (t j) l • M l := by
    rw [pathMulDir, map_zero, pathwayDir_zero]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  rw [fderiv_qwenMod, h2.trans (hM j)]
  refine Prod.ext rfl (funext fun g => funext fun a => ?_)
  exact mul_inv_cancel_left₀ (hpos _) _

end Forms

/-! ### The timesteps -/

section Timesteps

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- On short intervals the embedding `τ` takes every value at most once. -/
theorem exists_injOn_timeEmb [Nonempty ι] {ω : ι → ℝ} (hω : ∀ i, 0 < ω i) {t₀ t₁ : ℝ}
    (ht : t₀ < t₁) : ∃ t₂, t₀ < t₂ ∧ t₂ ≤ t₁ ∧ Set.InjOn (timeEmb ω) (Set.Ioo t₀ t₂) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := hω i
  have hpos : 0 < 2 * Real.pi / ω i := div_pos (by positivity) hi
  refine ⟨min t₁ (t₀ + 2 * Real.pi / ω i), lt_min ht (by linarith), min_le_left _ _, ?_⟩
  intro t h t' h' he
  have h1 : Real.cos (ω i * t) = Real.cos (ω i * t') := congrFun he (Sum.inl i)
  have h2 : Real.sin (ω i * t) = Real.sin (ω i * t') := congrFun he (Sum.inr i)
  -- the difference of the two angles is less than a full turn
  have h3 : Real.cos (ω i * (t - t')) = 1 := by
    rw [mul_sub, Real.cos_sub, h1, h2]
    nlinarith [Real.sin_sq_add_cos_sq (ω i * t')]
  have h4 : ω i * (2 * Real.pi / ω i) = 2 * Real.pi := by field_simp
  have h5 : t < t₀ + 2 * Real.pi / ω i := lt_of_lt_of_le h.2 (min_le_right _ _)
  have h6 : t' < t₀ + 2 * Real.pi / ω i := lt_of_lt_of_le h'.2 (min_le_right _ _)
  have h7 : ω i * (t - t') < 2 * Real.pi := by
    rw [← h4]
    exact mul_lt_mul_of_pos_left (by linarith [h'.1]) hi
  have h8 : -(2 * Real.pi) < ω i * (t - t') := by
    rw [← h4, ← mul_neg]
    exact mul_lt_mul_of_pos_left (by linarith [h.1]) hi
  have h9 := (Real.cos_eq_one_iff_of_lt_of_lt h8 h7).1 h3
  rcases mul_eq_zero.1 h9 with h | h
  · exact absurd h hi.ne'
  · linarith

omit [Fintype ι] in
/-- **The timesteps of the proof of (i):** a timestep `z₀` and finitely many others, among them
those of a given finite set `T₀`, such that `τ` differs between `z₀` and each of the others. -/
theorem exists_timesteps {ω : ι → ℝ} {J : Set ℝ} {t₀ t₂ : ℝ} (ht : t₀ < t₂)
    (hinj : Set.InjOn (timeEmb ω) (Set.Ioo t₀ t₂)) (hJ : Set.Ioo t₀ t₂ ⊆ J) (T₀ : Finset ℝ)
    (hT₀ : (T₀ : Set ℝ) ⊆ Set.Ioo t₀ t₂) :
    ∃ (z₀ : J) (T : Finset J), T.Nonempty ∧ (∀ t ∈ T₀, ∃ z ∈ T, (z : ℝ) = t)
      ∧ ∀ z ∈ T, timeEmb ω z₀ ≠ timeEmb ω z := by
  classical
  -- one more timestep, so that there is one, and then `z₀`
  obtain ⟨s, hs, hs'⟩ := (Set.Ioo_infinite ht).exists_notMem_finset T₀
  obtain ⟨z₀, hz, hz'⟩ := (Set.Ioo_infinite ht).exists_notMem_finset (insert s T₀)
  have hmem : ∀ t ∈ insert s T₀, t ∈ Set.Ioo t₀ t₂ := by
    intro t h
    rcases Finset.mem_insert.1 h with rfl | h
    · exact hs
    · exact hT₀ (Finset.mem_coe.2 h)
  refine ⟨⟨z₀, hJ hz⟩, (insert s T₀).subtype (· ∈ J), ?_, ?_, ?_⟩
  · exact ⟨⟨s, hJ hs⟩, Finset.mem_subtype.2 (Finset.mem_insert_self s T₀)⟩
  · intro t h
    exact ⟨⟨t, hJ (hT₀ (Finset.mem_coe.2 h))⟩,
      Finset.mem_subtype.2 (Finset.mem_insert_of_mem h), rfl⟩
  · intro z h he
    have h2 : (z : ℝ) ∈ insert s T₀ := Finset.mem_subtype.1 h
    have h1 : z₀ = (z : ℝ) := hinj hz (hmem z h2) he
    exact hz' (h1 ▸ h2)

omit [Fintype ι] in
/-- A pair of timesteps with different `τ`. -/
theorem injective_pair {ω : ι → ℝ} {J : Set ℝ} {z₀ z : J}
    (h : timeEmb ω z₀ ≠ timeEmb ω z) :
    Function.Injective fun i : Fin 2 => timeEmb ω (![z₀, z] i : J) := by
  intro i i' he
  fin_cases i <;> fin_cases i'
  · rfl
  · exact absurd he h
  · exact absurd he.symm h
  · rfl

end Timesteps

/-! ### Theorem 4 -/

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

section Theorem4

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {A : Arch T d L} {skips : Bool} (N : Admissible A dIn dOut skips)
variable {ι m k I G : Type*} [Fintype ι] [Fintype m] [Fintype k] [Fintype I] [Fintype G]
  [Nonempty ι] [Nonempty m]
include N

/-- **Theorem 4 (ii), for the modulation (4):** at `S` given timesteps with different `τ(t)`,
`2 ≤ S ≤ d_c`, the functional dimension "is that of Theorem 2 for free modulations". -/
theorem Admissible.ae_funDimOn_ada_times (ω : ι → ℝ) {S : ℕ} (hS : 2 ≤ S)
    (hSk : S ≤ Fintype.card k) {t : Fin S → ℝ} (ht : Function.Injective fun j => timeEmb ω (t j))
    (c : Sharing L I G) (hc : c.Enough skips)
    (μ : Measure (Params A dIn dOut × AdaWts ι m k I G d)) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (compFam A (stream L d skips) c fun w j => adaMod ω w (t j)) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + N.symCount)
      = Module.finrank ℝ (ModParams A I G S dIn dOut) := by
  exact N.ae_funDimOn_times (hW := normBorel_adaWts) (hμ := hμ)
    (fun j => contDiff_adaMod ω (t j)) (surjective_adaMod ω hSk ht) c hc hS μ

/-- **Theorem 4 (ii), in the form of Qwen-Image-2.1.** -/
theorem Admissible.ae_funDimOn_qwen_times (ω : ι → ℝ) {S : ℕ} (hS : 2 ≤ S)
    (hSk : S ≤ Fintype.card k) {t : Fin S → ℝ} (ht : Function.Injective fun j => timeEmb ω (t j))
    (c : Sharing L I G) (hc : c.Enough skips)
    (μ : Measure (Params A dIn dOut × QwenWts ι m k I G d)) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (compFam A (stream L d skips) c fun w j => qwenMod ω w (t j)) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + N.symCount)
      = Module.finrank ℝ (ModParams A I G S dIn dOut) := by
  exact N.ae_funDimOn_times (hW := normBorel_qwenWts) (hμ := hμ)
    (fun j => contDiff_qwenMod ω (t j)) (surjective_qwenMod ω hSk ht) c hc hS μ

/-! #### Part (i) -/

omit N [Fintype T] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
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

/-- **Theorem 4 (i), for the modulation (4):** at a set `J` of timesteps that contains an interval,
with and without skips and for almost all weights, "the functional dimension is `Params - K - layer
symmetries`". Here `2 ≤ d_c ≤ K`. -/
theorem Admissible.ae_funDimOn_ada {ω : ι → ℝ} (hω : ∀ i, 0 < ω i)
    (hinj : Function.Injective ω) (h2 : 2 ≤ Fintype.card k)
    (hk : Fintype.card k ≤ Fintype.card d * (Fintype.card I + Fintype.card G)) {J : Set ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hJ : Set.Ioo t₀ t₁ ⊆ J) (c : Sharing L I G) (hc : c.Enough skips)
    (μ : Measure (Params A dIn dOut × AdaWts ι m k I G d)) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (compFam A (stream L d skips) c fun w (t : J) => adaMod ω w t) p
        + (Fintype.card d * (Fintype.card I + Fintype.card G) + N.symCount)
      = Module.finrank ℝ (Params A dIn dOut × AdaWts ι m k I G d) := by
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
theorem Admissible.ae_funDimOn_qwen {ω : ι → ℝ} (hω : ∀ i, 0 < ω i)
    (hinj : Function.Injective ω) (h2 : 2 ≤ Fintype.card k)
    (hk : Fintype.card k ≤ Fintype.card I * Fintype.card d) {J : Set ℝ}
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hJ : Set.Ioo t₀ t₁ ⊆ J) (c : Sharing L I G) (hc : c.Enough skips)
    (μ : Measure (Params A dIn dOut × QwenWts ι m k I G d)) [hμ : μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, funDimOn (compFam A (stream L d skips) c fun w (t : J) => qwenMod ω w t) p
        + N.symCount
      = Module.finrank ℝ (Params A dIn dOut × QwenWts ι m k I G d) := by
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

end Theorem4

end Diffusion
