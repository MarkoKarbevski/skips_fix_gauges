import Diffusion.Pathway.Special
import Diffusion.Pathway.Timesteps
import Diffusion.Modulated.Fold
import SkipsLean.Activations.Analytic
import Mathlib.Topology.Separation.Connected

/-!
# The pathway at almost all weights

Paper, **Lemma 9** (The pathway): "For almost all `A`, `a`, `B` and `b`, and for almost all `A` and
`B` if there are no biases, the following holds on every interval. (i) The functions `1, φ_1, …,
φ_{d_c}` of `t` are linearly independent. (ii) If `φ̇ = φ X + x` for all `t`, with a matrix `X` and
a row `x`, along a direction `(Ȧ, ȧ, Ḃ, ḃ)`, then this direction is zero. (iii) For almost all
columns `w`: if `φ v = κ sinh(2 φ w)` for all `t`, with a column `v` and a number `κ`, then `κ = 0`
and `v = 0`. (iv) Let `τ` take pairwise different values at `t_1, …, t_S`, `S ≤ d_c`. For almost all
`A`, `a`, `B` and `b`, and also without biases, the rows `φ(t_1), …, φ(t_S)` are linearly
independent."

All of them are conditions on the rank of matrices that are analytic in the weights and in `w`, so
one choice of the weights and of `w` suffices (`Pathway/Special.lean`, `Pathway/Timesteps.lean`).
Finitely many timesteps `T₀` of the interval already have the properties (i) to (iii).
`Pathway/Statement.lean` has the lemma in the form of the paper.

* `noBias`: the weights `A` and `B` as weights of a pathway without biases.
* `fderiv_pathway`: the derivative of `φ(t)`.
* `exists_times_pathway`: (i) and (ii) at finitely many timesteps, with and without biases.
* `generically_linearIndependent_pathway`, `generically_linearIndependent_noBias`: (iv).
* `exists_times_sinh_both`: (iii) at finitely many timesteps, with and without biases.
-/

namespace Diffusion

open Matrix Filter Topology
open HyperLatent (Generically)
open Skips (silu siluDeriv)
open scoped Matrix.Norms.Elementwise

variable {ι m k : Type*} [Fintype ι] [Fintype m] [Fintype k]

/-! ### The derivative of the pathway -/

theorem analyticOnNhd_siluDeriv : AnalyticOnNhd ℝ siluDeriv Set.univ := by
  have h : siluDeriv = fun z =>
      (1 + Real.exp (-z) + z * Real.exp (-z)) / (1 + Real.exp (-z)) ^ 2 := rfl
  rw [h]
  have he : AnalyticOnNhd ℝ (fun z : ℝ => Real.exp (-z)) Set.univ := analyticOnNhd_id.neg.rexp
  refine ((analyticOnNhd_const.add he).add (analyticOnNhd_id.mul he)).div
    ((analyticOnNhd_const.add he).pow 2) fun z _ => ?_
  positivity

private theorem contDiff_silu' : ContDiff ℝ ⊤ silu := Skips.analyticOnNhd_silu.contDiff

private theorem contDiff_siluDeriv' : ContDiff ℝ ⊤ siluDeriv := analyticOnNhd_siluDeriv.contDiff

/-- The numbers `z_j` are linear in the weights. -/
private noncomputable def pathInLin (ω : ι → ℝ) (t : ℝ) (j : m) : PathWts ι m k →ₗ[ℝ] ℝ where
  toFun q := pathIn ω q t j
  map_add' q q' := by
    show (timeEmb ω t ᵥ* (q.1.1 + q'.1.1) + (q.1.2 + q'.1.2)) j = _
    rw [Matrix.vecMul_add]
    simp only [pathIn, Pi.add_apply]
    ring
  map_smul' r q := by
    show (timeEmb ω t ᵥ* (r • q.1.1) + r • q.1.2) j = r * _
    rw [Matrix.vecMul_smul]
    simp only [pathIn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem contDiff_pathIn (ω : ι → ℝ) (t : ℝ) (j : m) :
    ContDiff ℝ ⊤ fun q : PathWts ι m k => pathIn ω q t j :=
  contDiff_linear (pathInLin (k := k) ω t j)

theorem contDiff_pathMid (ω : ι → ℝ) (t : ℝ) (l : k) :
    ContDiff ℝ ⊤ fun q : PathWts ι m k => pathMid ω q t l := by
  have h : (fun q : PathWts ι m k => pathMid ω q t l)
      = fun q => ∑ j, silu (pathIn ω q t j) * q.2.1 j l + q.2.2 l := rfl
  rw [h]
  refine (ContDiff.sum fun j _ => (contDiff_silu'.comp (contDiff_pathIn ω t j)).mul ?_).add ?_
  · exact contDiff_linear
      { toFun := fun q : PathWts ι m k => q.2.1 j l
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  · exact contDiff_linear
      { toFun := fun q : PathWts ι m k => q.2.2 l
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }

/-- The pathway is analytic in its weights. -/
theorem contDiff_pathway (ω : ι → ℝ) (t : ℝ) :
    ContDiff ℝ ⊤ fun q : PathWts ι m k => pathway ω q t :=
  contDiff_pi.2 fun l => contDiff_silu'.comp (contDiff_pathMid ω t l)

/-- **The derivative of the pathway** along a direction of its weights is `pathwayDir`. -/
theorem fderiv_pathway (ω : ι → ℝ) (t : ℝ) (q η : PathWts ι m k) :
    fderiv ℝ (fun q : PathWts ι m k => pathway ω q t) q η = pathwayDir ω q η t := by
  -- the derivative along the line through `q`
  have hline : HasDerivAt (fun s : ℝ => q + s • η) η 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const η).const_add q).congr_deriv (one_smul ℝ η)
  have h0 : q + (0 : ℝ) • η = q := by rw [zero_smul, add_zero]
  have h1 := ((contDiff_pathway ω t).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hline h0.symm
  refine h1.unique (hasDerivAt_pi.2 fun l => ?_)
  -- `z` moves along `ż`
  have hz : ∀ j, HasDerivAt (fun s : ℝ => pathIn ω (q + s • η) t j) (pathIn ω η t j) 0 := by
    intro j
    have h2 : (fun s : ℝ => pathIn ω (q + s • η) t j)
        = fun s => pathIn ω q t j + s * pathIn ω η t j := by
      funext s
      have h3 := map_add (pathInLin (k := k) ω t j) q (s • η)
      rw [map_smul] at h3
      exact h3
    rw [h2]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (pathIn ω η t j)).const_add (pathIn ω q t j)
  have hB : ∀ j, HasDerivAt (fun s : ℝ => (q + s • η).2.1 j l) (η.2.1 j l) 0 := by
    intro j
    show HasDerivAt (fun s : ℝ => q.2.1 j l + s * η.2.1 j l) _ 0
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η.2.1 j l)).const_add (q.2.1 j l)
  have hb : HasDerivAt (fun s : ℝ => (q + s • η).2.2 l) (η.2.2 l) 0 := by
    show HasDerivAt (fun s : ℝ => q.2.2 l + s * η.2.2 l) _ 0
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (η.2.2 l)).const_add (q.2.2 l)
  -- `e` moves along `ψ'(z) ż B + ψ(z) Ḃ + ḃ`
  have he : HasDerivAt (fun s : ℝ => pathMid ω (q + s • η) t l)
      (∑ j, (siluDeriv (pathIn ω q t j) * pathIn ω η t j * q.2.1 j l
        + silu (pathIn ω q t j) * η.2.1 j l) + η.2.2 l) 0 := by
    refine (HasDerivAt.fun_sum fun j _ => ?_).add hb
    have h2 := ((Skips.hasDerivAt_silu (pathIn ω q t j)).comp_of_eq (0 : ℝ) (hz j)
      (by rw [h0])).fun_mul (hB j)
    refine h2.congr_deriv ?_
    simp only [Function.comp, h0]
  have h3 := (Skips.hasDerivAt_silu (pathMid ω q t l)).comp_of_eq (0 : ℝ) he (by rw [h0])
  exact h3

/-- The derivative `pathwayDir` is linear in the direction. -/
noncomputable def pathwayDirLin (ω : ι → ℝ) (q : PathWts ι m k) (t : ℝ) :
    PathWts ι m k →ₗ[ℝ] (k → ℝ) where
  toFun η := pathwayDir ω q η t
  map_add' η η' := by rw [← fderiv_pathway, ← fderiv_pathway, ← fderiv_pathway, map_add]
  map_smul' r η := by rw [← fderiv_pathway, ← fderiv_pathway, map_smul, RingHom.id_apply]

/-- The derivative is analytic in the weights. -/
theorem contDiff_pathwayDir (ω : ι → ℝ) (t : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → PathWts ι m k} (hf : ContDiff ℝ ⊤ f) (η : PathWts ι m k) :
    ContDiff ℝ ⊤ fun v => pathwayDir ω (f v) η t := by
  refine contDiff_pi.2 fun l => ?_
  have h1 : ContDiff ℝ ⊤ fun v => pathMid ω (f v) t l := (contDiff_pathMid ω t l).comp hf
  have h2 : ∀ j, ContDiff ℝ ⊤ fun v => pathIn ω (f v) t j :=
    fun j => (contDiff_pathIn ω t j).comp hf
  have h3 : ∀ j, ContDiff ℝ ⊤ fun v => (f v).2.1 j l := fun j =>
    (contDiff_linear
      { toFun := fun q : PathWts ι m k => q.2.1 j l
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }).comp hf
  exact (contDiff_siluDeriv'.comp h1).mul ((ContDiff.sum fun j _ =>
    (((contDiff_siluDeriv'.comp (h2 j)).mul contDiff_const).mul (h3 j)).add
      ((contDiff_silu'.comp (h2 j)).mul contDiff_const)).add contDiff_const)

/-! ### Without biases -/

/-- **The weights `A` and `B`** as weights of a pathway without biases. -/
def noBias (ι m k : Type*) : (Matrix (ι ⊕ ι) m ℝ × Matrix m k ℝ) →ₗ[ℝ] PathWts ι m k where
  toFun q := ((q.1, 0), (q.2, 0))
  map_add' q q' := by simp
  map_smul' r q := by simp

omit [Fintype ι] [Fintype m] [Fintype k] in
theorem noBias_injective : Function.Injective (noBias ι m k) := fun _ _ h =>
  Prod.ext (congrArg (fun q : PathWts ι m k => q.1.1) h)
    (congrArg (fun q : PathWts ι m k => q.2.1) h)

/-! ### Lemma 9 (i) and (ii) -/

/-- **Lemma 9 (i) and (ii) for given weights and timesteps,** and for the directions `η` in the
range of `j`: "If `φ̇ = φ X + x` for all `t` […] along a direction `(Ȧ, ȧ, Ḃ, ḃ)`, then this
direction is zero", and `X = 0`, `x = 0`. For `η = 0` this is the linear independence of `1, φ_1, …,
φ_{d_c}`. -/
def PathRigid (ω : ι → ℝ) (T₀ : Set ℝ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (j : V →ₗ[ℝ] PathWts ι m k) (q : PathWts ι m k) : Prop :=
  ∀ (η : V) (X : Matrix k k ℝ) (x : k → ℝ),
    (∀ t ∈ T₀, pathwayDir ω q (j η) t = pathway ω q t ᵥ* X + x) → η = 0 ∧ X = 0 ∧ x = 0

/-- More timesteps are better. -/
theorem PathRigid.mono {ω : ι → ℝ} {T₀ T₁ : Set ℝ} (hT : T₀ ⊆ T₁) {V : Type*} [AddCommGroup V]
    [Module ℝ V] {j : V →ₗ[ℝ] PathWts ι m k} {q : PathWts ι m k} (h : PathRigid ω T₀ j q) :
    PathRigid ω T₁ j q := fun η X x he => h η X x fun t ht => he t (hT ht)

/-- (i): a combination of `1, φ_1, …, φ_{d_c}` that vanishes at the timesteps is trivial. -/
theorem PathRigid.eq_zero {ω : ι → ℝ} {T₀ : Set ℝ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {j : V →ₗ[ℝ] PathWts ι m k} {q : PathWts ι m k} (h : PathRigid ω T₀ j q) [Nonempty k]
    {v : k → ℝ} {r : ℝ} (hv : ∀ t ∈ T₀, pathway ω q t ⬝ᵥ v + r = 0) : v = 0 ∧ r = 0 := by
  -- a matrix with the column `v` in every place
  obtain ⟨-, h1, h2⟩ := h 0 (Matrix.of fun l _ => -v l) (fun _ => -r) fun t ht => by
    rw [map_zero]
    have h3 : pathwayDir ω q 0 t = 0 := (pathwayDirLin ω q t).map_zero
    rw [h3]
    funext l
    have h4 := hv t ht
    show 0 = ∑ i, pathway ω q t i * -v i + -r
    simp only [mul_neg, Finset.sum_neg_distrib]
    rw [dotProduct] at h4
    linarith
  obtain ⟨l₀⟩ := ‹Nonempty k›
  refine ⟨funext fun l => ?_, ?_⟩
  · have h3 := congrFun (congrFun h1 l) l₀
    exact neg_eq_zero.1 h3
  · exact neg_eq_zero.1 (congrFun h2 l₀)

/-- The differences `φ̇ - (φ X + x)` at one timestep, as a linear function of `(η, X, x)`. -/
private noncomputable def diffLin (ω : ι → ℝ) (q : PathWts ι m k) (t : ℝ) {V : Type*}
    [AddCommGroup V] [Module ℝ V] (j : V →ₗ[ℝ] PathWts ι m k) :
    (V × Matrix k k ℝ × (k → ℝ)) →ₗ[ℝ] (k → ℝ) where
  toFun z := pathwayDir ω q (j z.1) t - (pathway ω q t ᵥ* z.2.1 + z.2.2)
  map_add' z z' := by
    have h := (pathwayDirLin ω q t).map_add (j z.1) (j z'.1)
    have h' : pathwayDir ω q (j (z.1 + z'.1)) t
        = pathwayDir ω q (j z.1) t + pathwayDir ω q (j z'.1) t := by rw [map_add]; exact h
    simp only [Prod.fst_add, Prod.snd_add, h', Matrix.vecMul_add]
    abel
  map_smul' r z := by
    have h := (pathwayDirLin ω q t).map_smul r (j z.1)
    have h' : pathwayDir ω q (j (r • z.1)) t = r • pathwayDir ω q (j z.1) t := by
      rw [map_smul]; exact h
    simp only [Prod.smul_fst, Prod.smul_snd, h', Matrix.vecMul_smul, RingHom.id_apply, smul_sub,
      smul_add]

/-- The differences `φ̇ - (φ X + x)` at finitely many timesteps. -/
private noncomputable def diffFam (ω : ι → ℝ) (T₀ : Finset ℝ) (q : PathWts ι m k) {V : Type*}
    [AddCommGroup V] [Module ℝ V] (j : V →ₗ[ℝ] PathWts ι m k) :
    (V × Matrix k k ℝ × (k → ℝ)) →ₗ[ℝ] (T₀ → k → ℝ) :=
  LinearMap.pi fun t => diffLin ω q t j

/-- (i) and (ii) say that this map is injective. -/
private theorem diffFam_injective_iff (ω : ι → ℝ) (T₀ : Finset ℝ) (q : PathWts ι m k) {V : Type*}
    [AddCommGroup V] [Module ℝ V] (j : V →ₗ[ℝ] PathWts ι m k) :
    Function.Injective (diffFam ω T₀ q j) ↔ PathRigid ω T₀ j q := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h η X x he
    have h1 := h (η, X, x) (funext fun t => sub_eq_zero.2 (he t t.2))
    exact ⟨congrArg Prod.fst h1, congrArg (fun z => z.2.1) h1, congrArg (fun z => z.2.2) h1⟩
  · intro h z hz
    obtain ⟨h1, h2, h3⟩ := h z.1 z.2.1 z.2.2 fun t ht => sub_eq_zero.1 (congrFun hz ⟨t, ht⟩)
    exact Prod.ext h1 (Prod.ext h2 h3)

/-- If (i) and (ii) hold at one choice of the weights and at finitely many timesteps, they hold at
generic weights and at these timesteps. -/
private theorem generically_pathRigid (ω : ι → ℝ) (T₀ : Finset ℝ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (j : V →ₗ[ℝ] PathWts ι m k) {v₀ : V} (h : PathRigid ω T₀ j (j v₀)) :
    Generically fun v : V => PathRigid ω T₀ j (j v) := by
  have hj : ContDiff ℝ ⊤ j := contDiff_linear j
  refine (generically_injective (fun v => diffFam ω T₀ (j v) j) (fun z => ?_) (x₀ := v₀)
    ((diffFam_injective_iff ω T₀ _ j).2 h)).mono fun v hv => (diffFam_injective_iff ω T₀ _ j).1 hv
  refine contDiff_pi.2 fun t => ?_
  show ContDiff ℝ ⊤ fun v => pathwayDir ω (j v) (j z.1) t
    - (pathway ω (j v) t ᵥ* z.2.1 + z.2.2)
  refine (contDiff_pathwayDir ω t hj (j z.1)).sub (ContDiff.add ?_ contDiff_const)
  have h1 : ContDiff ℝ ⊤ fun v => pathway ω (j v) t := (contDiff_pathway ω t).comp hj
  refine contDiff_pi.2 fun l => ?_
  show ContDiff ℝ ⊤ fun v => ∑ i, pathway ω (j v) t i * z.2.1 i l
  exact ContDiff.sum fun i _ => ((contDiff_pi.1 h1) i).mul contDiff_const

/-- **Lemma 9 (i) and (ii), at finitely many timesteps of an interval,** for generic weights, with
biases and without. -/
theorem exists_times_pathway [Nonempty ι] [Nonempty m] [Nonempty k] {ω : ι → ℝ}
    (hω : ∀ i, 0 < ω i) (hinj : Function.Injective ω) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    ∃ T₀ : Finset ℝ, (T₀ : Set ℝ) ⊆ Set.Ioo t₀ t₁
      ∧ (Generically fun q : PathWts ι m k => PathRigid ω T₀ LinearMap.id q)
      ∧ Generically fun q : Matrix (ι ⊕ ι) m ℝ × Matrix m k ℝ =>
        PathRigid ω T₀ (noBias ι m k) (noBias ι m k q) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  -- finitely many timesteps suffice at the special weights
  obtain ⟨n, y, hy⟩ := exists_batch fun t : Set.Ioo t₀ t₁ =>
    diffLin ω (specialWts i₀ : PathWts ι m k) t LinearMap.id
  let T₀ : Finset ℝ := Finset.univ.image fun i => (y i : ℝ)
  have hspecial : PathRigid ω T₀ LinearMap.id (specialWts i₀ : PathWts ι m k) := by
    intro η X x he
    refine eq_zero_of_specialWts hω hinj i₀ ht fun t ht' => ?_
    refine sub_eq_zero.1 (hy (η, X, x) (fun i => ?_) ⟨t, ht'⟩)
    exact sub_eq_zero.2 (he (y i) (Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  refine ⟨T₀, fun t h => ?_, ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
    exact (y i).2
  · have h : Generically fun q : PathWts ι m k => PathRigid ω T₀ LinearMap.id
        ((LinearMap.id : PathWts ι m k →ₗ[ℝ] PathWts ι m k) q) :=
      generically_pathRigid (V := PathWts ι m k) ω T₀ LinearMap.id (v₀ := specialWts i₀) hspecial
    exact h.mono fun q hq => hq
  · -- the special weights have no biases
    refine generically_pathRigid ω T₀ (noBias ι m k)
      (v₀ := ((specialWts i₀ : PathWts ι m k).1.1, (specialWts i₀ : PathWts ι m k).2.1)) ?_
    intro η X x he
    obtain ⟨h1, h2, h3⟩ := hspecial (noBias ι m k η) X x he
    exact ⟨noBias_injective (h1.trans (map_zero _).symm), h2, h3⟩

/-! ### Lemma 9 (iv) -/

/-- The rows `φ(t_1), …, φ(t_S)` are linearly independent at generic weights if they are at one
choice of the weights. -/
private theorem generically_linearIndependent_of (ω : ι → ℝ) {S : ℕ} (t : Fin S → ℝ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (j : V →ₗ[ℝ] PathWts ι m k) {v₀ : V}
    (h : LinearIndependent ℝ fun i => pathway ω (j v₀) (t i)) :
    Generically fun v : V => LinearIndependent ℝ fun i => pathway ω (j v) (t i) := by
  let Λ : V → (Fin S → ℝ) →ₗ[ℝ] (k → ℝ) := fun v =>
    { toFun := fun a => ∑ i, a i • pathway ω (j v) (t i)
      map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hind : ∀ v, Function.Injective (Λ v) ↔
      LinearIndependent ℝ fun i => pathway ω (j v) (t i) := by
    intro v
    rw [Fintype.linearIndependent_iff, injective_iff_map_eq_zero]
    exact ⟨fun h a ha i => congrFun (h a ha) i, fun h a ha => funext (h a ha)⟩
  refine (generically_injective Λ (fun a => ?_) (x₀ := v₀) ((hind v₀).2 h)).mono fun v hv =>
    (hind v).1 hv
  show ContDiff ℝ ⊤ fun v => ∑ i, a i • pathway ω (j v) (t i)
  exact ContDiff.sum fun i _ => ((contDiff_pathway ω (t i)).comp (contDiff_linear j)).const_smul _

/-- **Lemma 9 (iv) without biases:** for generic `A` and `B` the rows `φ(t_1), …, φ(t_S)` are
linearly independent. -/
theorem generically_linearIndependent_noBias [Nonempty ι] [Nonempty m] (ω : ι → ℝ) {S : ℕ}
    (hS : S ≤ Fintype.card k) {t : Fin S → ℝ}
    (ht : Function.Injective fun j => timeEmb ω (t j)) :
    Generically fun q : Matrix (ι ⊕ ι) m ℝ × Matrix m k ℝ =>
      LinearIndependent ℝ fun j => pathway ω (noBias ι m k q) (t j) := by
  obtain ⟨A, B, h⟩ := exists_linearIndependent_pathway (m := m) ω hS ht
  exact generically_linearIndependent_of ω t (noBias ι m k) (v₀ := (A, B)) h

/-- **Lemma 9 (iv) with biases.** -/
theorem generically_linearIndependent_pathway [Nonempty ι] [Nonempty m] (ω : ι → ℝ) {S : ℕ}
    (hS : S ≤ Fintype.card k) {t : Fin S → ℝ}
    (ht : Function.Injective fun j => timeEmb ω (t j)) :
    Generically fun q : PathWts ι m k => LinearIndependent ℝ fun j => pathway ω q (t j) := by
  obtain ⟨A, B, h⟩ := exists_linearIndependent_pathway (m := m) ω hS ht
  have h1 : Generically fun q : PathWts ι m k => LinearIndependent ℝ fun j =>
      pathway ω ((LinearMap.id : PathWts ι m k →ₗ[ℝ] PathWts ι m k) q) (t j) :=
    generically_linearIndependent_of (V := PathWts ι m k) ω t LinearMap.id
      (v₀ := ((A, 0), (B, 0))) h
  exact h1.mono fun q hq => hq

/-! ### Lemma 9 (iii) -/

/-- The functions `sinh(2 s f)`, `s = 1, …, N`, are linearly independent if `f` takes infinitely
many values: a relation between them is a polynomial in `e^{2 f}` with infinitely many roots. -/
private theorem linearIndependent_sinh {X : Type*} {f : X → ℝ} (hf : (Set.range f).Infinite)
    (N : ℕ) : LinearIndependent ℝ fun (s : Fin N) (x : X) =>
      Real.sinh (2 * ((s : ℕ) + 1) * f x) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha s₀
  -- the polynomial `∑_s a_s (X^{N+s} - X^{N-s})`
  let Q : Polynomial ℝ := ∑ s : Fin N, Polynomial.C (a s)
    * (Polynomial.X ^ (N + ((s : ℕ) + 1)) - Polynomial.X ^ (N - ((s : ℕ) + 1)))
  have hroot : ∀ x, Q.eval (Real.exp (2 * f x)) = 0 := by
    intro x
    have h1 := congrFun ha x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    have h2 : Q.eval (Real.exp (2 * f x))
        = 2 * Real.exp (2 * f x) ^ N * ∑ s : Fin N, a s * Real.sinh (2 * ((s : ℕ) + 1) * f x) := by
      rw [Polynomial.eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hs : (s : ℕ) + 1 ≤ N := s.2
      have h3 : Real.exp (2 * f x) ^ (N - ((s : ℕ) + 1))
          = Real.exp (2 * f x) ^ N * Real.exp (-(2 * ((s : ℕ) + 1) * f x)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        rw [Nat.cast_sub hs]
        push_cast
        ring
      have h4 : Real.exp (2 * f x) ^ (N + ((s : ℕ) + 1))
          = Real.exp (2 * f x) ^ N * Real.exp (2 * ((s : ℕ) + 1) * f x) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_pow, Polynomial.eval_X, h3, h4, Real.sinh_eq]
      ring
    rw [h2, h1, mul_zero]
  -- it has infinitely many roots, so it vanishes
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Q (Set.Infinite.mono ?_
      (hf.image (f := fun y => Real.exp (2 * y)) fun y _ y' _ h => ?_))
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact hroot x
    · have := Real.exp_injective h
      linarith
  -- and its coefficient at `N + s₀` is `a_{s₀}`
  have h1 := congrArg (fun P : Polynomial ℝ => P.coeff (N + ((s₀ : ℕ) + 1))) hQ
  simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Polynomial.coeff_zero] at h1
  rw [Finset.sum_eq_single s₀] at h1
  · have h2 : ¬ N + ((s₀ : ℕ) + 1) = N - ((s₀ : ℕ) + 1) := by omega
    rw [ite_eq_left rfl, ite_eq_right h2, sub_zero, mul_one] at h1
    exact h1
  · intro s _ hs
    have h2 : ¬ N + ((s₀ : ℕ) + 1) = N + ((s : ℕ) + 1) := fun h => hs (Fin.ext (by omega))
    have h3 : ¬ N + ((s₀ : ℕ) + 1) = N - ((s : ℕ) + 1) := by omega
    rw [ite_eq_right h2, ite_eq_right h3, sub_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Lemma 9 (iii) for given `A`, `B` and `w`, and given timesteps:** "If `φ v = κ sinh(2 φ w)` for
all `t` […], then `κ = 0` and `v = 0`." -/
def SinhRigid (ω : ι → ℝ) (T₀ : Set ℝ) (q : PathWts ι m k) (w : k → ℝ) : Prop :=
  ∀ (v : k → ℝ) (κ : ℝ),
    (∀ t ∈ T₀, pathway ω q t ⬝ᵥ v = κ * Real.sinh (2 * (pathway ω q t ⬝ᵥ w))) → v = 0 ∧ κ = 0

/-- More timesteps are better. -/
theorem SinhRigid.mono {ω : ι → ℝ} {T₀ T₁ : Set ℝ} (hT : T₀ ⊆ T₁) {q : PathWts ι m k} {w : k → ℝ}
    (h : SinhRigid ω T₀ q w) : SinhRigid ω T₁ q w :=
  fun v κ he => h v κ fun t ht => he t (hT ht)

/-- The difference `φ v - κ sinh(2 φ w)` at one timestep, as a linear function of `(v, κ)`. -/
private noncomputable def sinhLin (ω : ι → ℝ) (q : PathWts ι m k) (w : k → ℝ) (t : ℝ) :
    ((k → ℝ) × ℝ) →ₗ[ℝ] ℝ where
  toFun z := pathway ω q t ⬝ᵥ z.1 - z.2 * Real.sinh (2 * (pathway ω q t ⬝ᵥ w))
  map_add' z z' := by
    simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]
    ring
  map_smul' r z := by
    simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- One choice of `w` at the special weights. -/
private theorem exists_sinhRigid [Nonempty m] [Nonempty k] [DecidableEq ι] {ω : ι → ℝ}
    (hω : ∀ i, 0 < ω i) (hinj : Function.Injective ω) (i₀ : ι) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    ∃ w : k → ℝ, SinhRigid ω (Set.Ioo t₀ t₁) (specialWts i₀ : PathWts ι m k) w := by
  classical
  set q₀ : PathWts ι m k := specialWts i₀
  have hrigid : PathRigid ω (Set.Ioo t₀ t₁) LinearMap.id q₀ := fun η X x he =>
    eq_zero_of_specialWts hω hinj i₀ ht he
  obtain ⟨l₀⟩ := ‹Nonempty k›
  have : Nonempty k := ⟨l₀⟩
  -- the function `φ_{l₀}` takes infinitely many values on the interval
  let f : Set.Ioo t₀ t₁ → ℝ := fun t => pathway ω q₀ t l₀
  have hcont : Continuous fun t : ℝ => pathway ω q₀ t l₀ := by
    have hs : Continuous silu := contDiff_silu'.continuous
    have hz : ∀ j, Continuous fun t : ℝ => pathIn ω q₀ t j := by
      intro j
      show Continuous fun t : ℝ => ∑ i, timeEmb ω t i * q₀.1.1 i j + q₀.1.2 j
      refine (continuous_finsetSum _ fun i _ => ?_).add continuous_const
      refine Continuous.mul ?_ continuous_const
      rcases i with i | i
      · exact Real.continuous_cos.comp (continuous_const.mul continuous_id)
      · exact Real.continuous_sin.comp (continuous_const.mul continuous_id)
    refine hs.comp ?_
    show Continuous fun t : ℝ => ∑ j, silu (pathIn ω q₀ t j) * q₀.2.1 j l₀ + q₀.2.2 l₀
    exact (continuous_finsetSum _ fun j _ => (hs.comp (hz j)).mul continuous_const).add
      continuous_const
  have hf : (Set.range f).Infinite := by
    have hpre : IsPreconnected (Set.range f) := by
      have h1 := (isPreconnected_Ioo (a := t₀) (b := t₁)).image _ hcont.continuousOn
      convert h1 using 1
      ext y
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t, t.2, rfl⟩
      · rintro ⟨t, h, rfl⟩
        exact ⟨⟨t, h⟩, rfl⟩
    refine hpre.infinite_of_nontrivial ?_
    by_contra hfin
    -- otherwise it is constant, against the independence of `1` and `φ_{l₀}`
    have hsub := Set.not_nontrivial_iff.1 hfin
    obtain ⟨tm, htm⟩ := Set.nonempty_Ioo.2 ht
    have h1 := (hrigid.eq_zero (v := Pi.single l₀ 1) (r := -pathway ω q₀ tm l₀) fun t h => by
      rw [dotProduct_single, mul_one]
      have h2 : f ⟨t, h⟩ = f ⟨tm, htm⟩ := hsub ⟨⟨t, h⟩, rfl⟩ ⟨⟨tm, htm⟩, rfl⟩
      show pathway ω q₀ t l₀ + -pathway ω q₀ tm l₀ = 0
      have h3 : pathway ω q₀ t l₀ = pathway ω q₀ tm l₀ := h2
      rw [h3, add_neg_cancel]).1
    have h2 := congrFun h1 l₀
    rw [Pi.single_eq_same] at h2
    exact one_ne_zero h2
  -- not all of `d_c + 1` functions `sinh(2 s φ_{l₀})` are combinations of `φ_1, …, φ_{d_c}`
  let Φ : k → Set.Ioo t₀ t₁ → ℝ := fun l t => pathway ω q₀ t l
  obtain ⟨s, hs⟩ : ∃ s : Fin (Fintype.card k + 1),
      (fun t : Set.Ioo t₀ t₁ => Real.sinh (2 * ((s : ℕ) + 1) * f t))
        ∉ Submodule.span ℝ (Set.range Φ) := by
    by_contra hall
    push Not at hall
    have h1 := linearIndependent_le_span' _ (linearIndependent_sinh hf (Fintype.card k + 1))
      (Set.range Φ) (by rintro _ ⟨s, rfl⟩; exact hall s)
    have h2 : Fintype.card k + 1 ≤ Fintype.card (Set.range Φ) := by
      simpa only [Cardinal.mk_fin, Nat.cast_le] using h1
    have h3 := Fintype.card_range_le Φ
    omega
  refine ⟨Pi.single l₀ ((s : ℕ) + 1), fun v κ he => ?_⟩
  have he' : ∀ t : Set.Ioo t₀ t₁, ∑ l, v l * Φ l t
      = κ * Real.sinh (2 * ((s : ℕ) + 1) * f t) := by
    intro t
    have h1 := he t t.2
    rw [dotProduct_single] at h1
    have h2 : ∑ l, v l * Φ l t = pathway ω q₀ t ⬝ᵥ v :=
      Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [h2, h1]
    congr 2
    show 2 * (pathway ω q₀ t l₀ * (((s : ℕ) : ℝ) + 1)) = _
    ring
  -- so `κ = 0`, since the hyperbolic sine is no combination of the `φ_l`
  have hκ : κ = 0 := by
    by_contra hne
    refine hs ?_
    have h1 : (fun t : Set.Ioo t₀ t₁ => Real.sinh (2 * ((s : ℕ) + 1) * f t))
        = ∑ l, (κ⁻¹ * v l) • Φ l := by
      funext t
      rw [Finset.sum_apply]
      have h2 := he' t
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [h2]
      field_simp
    rw [h1]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  refine ⟨(hrigid.eq_zero (v := v) (r := 0) fun t ht' => ?_).1, hκ⟩
  have h1 := he t ht'
  rw [hκ, zero_mul] at h1
  rw [h1, add_zero]

/-- (iii) holds at generic weights and at the timesteps `T₀` if it holds there at one choice of the
weights and of `w`. The weights of the pathway are `j v`: `j` is the identity, or `noBias` without
biases. -/
private theorem generically_sinhRigid (ω : ι → ℝ) (T₀ : Finset ℝ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (j : V →ₗ[ℝ] PathWts ι m k) {v₀ : V} {w₀ : k → ℝ} (h₀ : SinhRigid ω T₀ (j v₀) w₀) :
    Generically fun q : V × (k → ℝ) => SinhRigid ω T₀ (j q.1) q.2 := by
  -- the family of linear maps whose injectivity is the claim
  let Λ : V × (k → ℝ) → ((k → ℝ) × ℝ) →ₗ[ℝ] (T₀ → ℝ) :=
    fun q => LinearMap.pi fun t => sinhLin ω (j q.1) q.2 t
  have hΛ : ∀ q, Function.Injective (Λ q) ↔ SinhRigid ω T₀ (j q.1) q.2 := by
    intro q
    rw [injective_iff_map_eq_zero]
    constructor
    · intro h v κ he
      have h1 := h (v, κ) (funext fun t => sub_eq_zero.2 (he t t.2))
      exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    · intro h z hz
      obtain ⟨h1, h2⟩ := h z.1 z.2 fun t ht' => sub_eq_zero.1 (congrFun hz ⟨t, ht'⟩)
      exact Prod.ext h1 h2
  refine (generically_injective Λ (fun z => ?_) (x₀ := (v₀, w₀)) ((hΛ _).2 h₀)).mono
    fun q hq => (hΛ q).1 hq
  refine contDiff_pi.2 fun t => ?_
  have h1 : ContDiff ℝ ⊤ fun q : V × (k → ℝ) => pathway ω (j q.1) t :=
    (contDiff_pathway ω t).comp ((contDiff_linear j).comp contDiff_fst)
  have h2 : ∀ l, ContDiff ℝ ⊤ fun q : V × (k → ℝ) => pathway ω (j q.1) t l :=
    fun l => (contDiff_pi.1 h1) l
  show ContDiff ℝ ⊤ fun q : V × (k → ℝ) => ∑ l, pathway ω (j q.1) t l * z.1 l
    - z.2 * Real.sinh (2 * ∑ l, pathway ω (j q.1) t l * q.2 l)
  exact (ContDiff.sum fun l _ => (h2 l).mul contDiff_const).sub
    (contDiff_const.mul (Real.contDiff_sinh.comp (contDiff_const.mul
      (ContDiff.sum fun l _ => (h2 l).mul ((contDiff_pi.1 contDiff_snd) l)))))

/-- **Lemma 9 (iii), at finitely many timesteps of an interval,** for generic weights and generic
`w`, with biases and without. -/
theorem exists_times_sinh_both [Nonempty ι] [Nonempty m] [Nonempty k] {ω : ι → ℝ}
    (hω : ∀ i, 0 < ω i) (hinj : Function.Injective ω) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    ∃ T₀ : Finset ℝ, (T₀ : Set ℝ) ⊆ Set.Ioo t₀ t₁
      ∧ (Generically fun q : PathWts ι m k × (k → ℝ) => SinhRigid ω T₀ q.1 q.2)
      ∧ Generically fun q : (Matrix (ι ⊕ ι) m ℝ × Matrix m k ℝ) × (k → ℝ) =>
        SinhRigid ω T₀ (noBias ι m k q.1) q.2 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨w₀, hw₀⟩ := exists_sinhRigid (m := m) (k := k) hω hinj i₀ ht
  -- finitely many timesteps suffice at the special weights
  obtain ⟨n, y, hy⟩ := exists_batch fun t : Set.Ioo t₀ t₁ =>
    sinhLin ω (specialWts i₀ : PathWts ι m k) w₀ t
  let T₀ : Finset ℝ := Finset.univ.image fun i => (y i : ℝ)
  have hspecial : SinhRigid ω T₀ (specialWts i₀ : PathWts ι m k) w₀ := by
    intro v κ he
    refine hw₀ v κ fun t ht' => ?_
    refine sub_eq_zero.1 (hy (v, κ) (fun i => ?_) ⟨t, ht'⟩)
    exact sub_eq_zero.2 (he (y i) (Finset.mem_coe.2
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  refine ⟨T₀, fun t h => ?_, ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h)
    exact (y i).2
  · exact (generically_sinhRigid (V := PathWts ι m k) ω T₀ LinearMap.id (v₀ := specialWts i₀)
      hspecial).mono fun q hq => hq
  · -- the special weights have no biases
    exact generically_sinhRigid ω T₀ (noBias ι m k)
      (v₀ := ((specialWts i₀ : PathWts ι m k).1.1, (specialWts i₀ : PathWts ι m k).2.1)) hspecial

/-- **Lemma 9 (iii) without biases, at finitely many timesteps of an interval,** for generic `A`,
`B` and `w`. Theorem 4 uses it for a column `w` of the matrix that computes the gates. -/
theorem exists_times_sinh [Nonempty ι] [Nonempty m] [Nonempty k] {ω : ι → ℝ}
    (hω : ∀ i, 0 < ω i) (hinj : Function.Injective ω) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    ∃ T₀ : Finset ℝ, (T₀ : Set ℝ) ⊆ Set.Ioo t₀ t₁
      ∧ Generically fun q : (Matrix (ι ⊕ ι) m ℝ × Matrix m k ℝ) × (k → ℝ) =>
        SinhRigid ω T₀ (noBias ι m k q.1) q.2 := by
  obtain ⟨T₀, h1, -, h2⟩ := exists_times_sinh_both (m := m) (k := k) hω hinj ht
  exact ⟨T₀, h1, h2⟩

end Diffusion
