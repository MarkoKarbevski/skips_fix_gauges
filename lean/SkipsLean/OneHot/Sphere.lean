import SkipsLean.OneHot.FirstBlock
import SkipsLean.OneHot.Table
import SkipsLean.OneHot.WordWeights
import SkipsLean.OneHot.CoreSphere

/-!
# One choice of the weights for one-hot inputs: `ε = 0`, without skips

Paper (extended abstract): the appendix on language models. As `OneHot/Exact.lean`, under
pre-RMSNorm with `ε = 0` and without skips. The network reads only the directions of the words, so
each of the `V` words loses one dimension, and the changes of basis at `h_0` are orthogonal. The
rows of the table can be taken near one row, so no hidden state has a zero row at any context, also
when the tokens are points of the convex hull of the words (`HullNonzero`).
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

universe u

section Helpers

open Filter
open scoped Topology

/-! ### Laurent polynomials in `λ` with analytic coefficients in a normed space

Copied from the private lemmas of `OneHot/Table.lean`. -/

section Laurent

variable {Z G G₁ G₂ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
  [NormedAddCommGroup G₂] [NormedSpace ℝ G₂] {D : Set Z}

/-- Helper: `f(λ, z) = ∑_a λ^a ψ_a(z)` for `λ > 0` and `z ∈ D`, with `ψ_a` analytic on `D`. -/
private def IsLaurent_sph (D : Set Z) (f : ℝ → Z → G) : Prop :=
  ∃ (S : Finset ℤ) (ψ : ℤ → Z → G), (∀ a ∈ S, AnalyticOnNhd ℝ (ψ a) D) ∧
    ∀ lam : ℝ, 0 < lam → ∀ z ∈ D, f lam z = ∑ a ∈ S, lam ^ a • ψ a z

/-- Helper: an analytic function that does not depend on `λ`. -/
private theorem isLaurent_of_analytic_sph {f : Z → G} (hf : AnalyticOnNhd ℝ f D) :
    IsLaurent_sph D fun _ z => f z :=
  ⟨{0}, fun _ => f, fun _ _ => hf, fun lam _ z _ => by simp⟩

/-- Helper: sums of two Laurent polynomials. -/
private theorem IsLaurent_sph.add {f g : ℝ → Z → G} (hf : IsLaurent_sph D f)
    (hg : IsLaurent_sph D g) : IsLaurent_sph D fun lam z => f lam z + g lam z := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  refine ⟨S ∪ S', fun a z => (if a ∈ S then ψ a z else 0) + (if a ∈ S' then ψ' a z else 0),
    fun a _ => AnalyticOnNhd.add ?_ ?_, fun lam hl z hz => ?_⟩
  · by_cases ha : a ∈ S
    · simpa only [ha, ite_true] using hψ a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · by_cases ha : a ∈ S'
    · simpa only [ha, ite_true] using hψ' a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · beta_reduce
    rw [ef lam hl z hz, eg lam hl z hz]
    simp only [smul_add, Finset.sum_add_distrib, smul_ite, smul_zero, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

/-- Helper: a continuous bilinear map of two Laurent polynomials. -/
private theorem IsLaurent_sph.bilin {f : ℝ → Z → G₁} {g : ℝ → Z → G₂} (B : G₁ →L[ℝ] G₂ →L[ℝ] G)
    (hf : IsLaurent_sph D f) (hg : IsLaurent_sph D g) :
    IsLaurent_sph D fun lam z => B (f lam z) (g lam z) := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  -- the coefficient of `λ^c` is the sum of the products over the pairs `(a, b)` with `a + b = c`
  refine ⟨(S ×ˢ S').image fun q => q.1 + q.2,
    fun c z => ∑ q ∈ (S ×ˢ S').filter fun q => q.1 + q.2 = c, B (ψ q.1 z) (ψ' q.2 z),
    fun c _ => Finset.analyticOnNhd_fun_sum _ fun q hq => ?_, fun lam hl z hz => ?_⟩
  · have h1 := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
    intro z hz
    exact (B.analyticAt_bilinear (ψ q.1 z, ψ' q.2 z)).comp₂ (hψ _ h1.1 z hz) (hψ' _ h1.2 z hz)
  · beta_reduce
    have h2 : B (∑ a ∈ S, lam ^ a • ψ a z) (∑ b ∈ S', lam ^ b • ψ' b z)
        = ∑ q ∈ S ×ˢ S', lam ^ (q.1 + q.2) • B (ψ q.1 z) (ψ' q.2 z) := by
      rw [map_sum B, _root_.sum_apply, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, map_smul, _root_.smul_apply, smul_smul, zpow_add₀ hl.ne', mul_comm]
    rw [ef lam hl z hz, eg lam hl z hz, h2,
      ← Finset.sum_fiberwise_of_maps_to (g := fun q : ℤ × ℤ => q.1 + q.2)
        (t := (S ×ˢ S').image fun q => q.1 + q.2) fun q hq => Finset.mem_image_of_mem _ hq]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [(Finset.mem_filter.1 hq).2]

/-- Helper: a continuous linear map of a Laurent polynomial. -/
private theorem IsLaurent_sph.clm {f : ℝ → Z → G₁} (hf : IsLaurent_sph D f) (l : G₁ →L[ℝ] G) :
    IsLaurent_sph D fun lam z => l (f lam z) := by
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  refine ⟨S, fun a z => l (ψ a z), fun a ha =>
    (l.analyticOnNhd Set.univ).comp (hψ a ha) (Set.mapsTo_univ _ _), fun lam hl z hz => ?_⟩
  beta_reduce
  rw [ef lam hl z hz, map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

/-- Helper: finite sums. -/
private theorem isLaurent_sum_sph {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → G}
    (hf : ∀ i ∈ s, IsLaurent_sph D (f i)) : IsLaurent_sph D fun lam z => ∑ i ∈ s, f i lam z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_of_analytic_sph (D := D) (analyticOnNhd_const (v := (0 : G)))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: finite products of numbers. -/
private theorem isLaurent_prod_sph {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLaurent_sph D (f i)) : IsLaurent_sph D fun lam z => ∏ i ∈ s, f i lam z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_of_analytic_sph (D := D) (analyticOnNhd_const (v := (1 : ℝ)))
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).bilin (ContinuousLinearMap.mul ℝ ℝ)
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: a determinant whose entries are Laurent polynomials. -/
private theorem isLaurent_det_sph {n : Type*} [Fintype n] [DecidableEq n] {A : ℝ → Z → Matrix n n ℝ}
    (hA : ∀ i j, IsLaurent_sph D fun lam z => A lam z i j) :
    IsLaurent_sph D fun lam z => (A lam z).det := by
  simp only [Matrix.det_apply']
  refine isLaurent_sum_sph _ fun σ _ => ?_
  exact (isLaurent_of_analytic_sph analyticOnNhd_const).bilin (ContinuousLinearMap.mul ℝ ℝ)
    (isLaurent_prod_sph _ fun i _ => hA _ _)

/-- Helper: the entries of the adjugate. -/
private theorem isLaurent_adjugate_sph {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℝ → Z → Matrix n n ℝ} (hA : ∀ i j, IsLaurent_sph D fun lam z => A lam z i j) (i j : n) :
    IsLaurent_sph D fun lam z => (A lam z).adjugate i j := by
  simp only [Matrix.adjugate_apply]
  refine isLaurent_det_sph fun k l => ?_
  by_cases hk : k = j
  · subst hk
    simp only [Matrix.updateRow_self]
    exact isLaurent_of_analytic_sph analyticOnNhd_const
  · simp only [Matrix.updateRow_ne hk]
    exact hA k l

/-- Helper: the expression `laurentSum`. -/
private theorem isLaurent_laurentSum_sph {S : Finset ℤ} {Φ : ℤ → Z → G}
    (hΦ : ∀ a ∈ S, AnalyticOnNhd ℝ (Φ a) D) : IsLaurent_sph D (laurentSum S Φ) :=
  ⟨S, Φ, hΦ, fun _ _ _ _ => rfl⟩

/-- Helper: two Laurent polynomials written with the same powers. -/
private theorem exists_common_sph {f : ℝ → Z → G₁} {g : ℝ → Z → G₂} (hf : IsLaurent_sph D f)
    (hg : IsLaurent_sph D g) : ∃ (S : Finset ℤ) (ψ : ℤ → Z → G₁) (ψ' : ℤ → Z → G₂),
      (∀ a ∈ S, AnalyticOnNhd ℝ (ψ a) D) ∧ (∀ a ∈ S, AnalyticOnNhd ℝ (ψ' a) D) ∧
      ∀ lam : ℝ, 0 < lam → ∀ z ∈ D, laurentSum S ψ lam z = f lam z ∧
        laurentSum S ψ' lam z = g lam z := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  refine ⟨S ∪ S', fun a z => if a ∈ S then ψ a z else 0, fun a z => if a ∈ S' then ψ' a z else 0,
    fun a _ => ?_, fun a _ => ?_, fun lam hl z hz => ⟨?_, ?_⟩⟩
  · by_cases ha : a ∈ S
    · simpa only [ha, ite_true] using hψ a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · by_cases ha : a ∈ S'
    · simpa only [ha, ite_true] using hψ' a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · rw [ef lam hl z hz]
    simp only [laurentSum, smul_ite, smul_zero, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left]
  · rw [eg lam hl z hz]
    simp only [laurentSum, smul_ite, smul_zero, Finset.sum_ite_mem,
      Finset.union_inter_cancel_right]

end Laurent

/-! ### Elimination of the words -/

section Elimination

variable {Z Q P F F' W₀ : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]

/-- Helper: **elimination.** The equations `N p + M δ = 0`, `C δ = 0` determine `δ` from `p` where
`(M, C)` is injective: `det(A) δ = - adj(A) K (N p, 0)`, with a left inverse `K` of `(M, C)` at one
point and the matrix `A` of `K ∘ (M, C)`. -/
private theorem exists_elim_sph {D : Set Z} {S : Finset ℤ} {M : ℤ → Z → Q →L[ℝ] F}
    {N : ℤ → Z → W₀ →L[ℝ] F} {C : Z → Q →L[ℝ] F'} (hM : ∀ a ∈ S, AnalyticOnNhd ℝ (M a) D)
    (hN : ∀ a ∈ S, AnalyticOnNhd ℝ (N a) D) (hC : AnalyticOnNhd ℝ C D) (π : Q →L[ℝ] P)
    {z₀ : Z} (hz₀ : z₀ ∈ D) {lam₁ : ℝ} (hl : 0 < lam₁)
    (hinj : ∀ δ, laurentSum S M lam₁ z₀ δ = 0 → C z₀ δ = 0 → δ = 0) :
    ∃ (S' : Finset ℤ) (g : ℤ → Z → ℝ) (E : ℤ → Z → W₀ →L[ℝ] P),
      (∀ a ∈ S', AnalyticOnNhd ℝ (g a) D) ∧ (∀ a ∈ S', AnalyticOnNhd ℝ (E a) D) ∧
      (∀ lam : ℝ, 0 < lam → ∀ z ∈ D, ∀ (p : W₀) (δ : Q), C z δ = 0 →
        laurentSum S N lam z p + laurentSum S M lam z δ = 0 →
        laurentSum S' g lam z • π δ = laurentSum S' E lam z p) ∧
      laurentSum S' g lam₁ z₀ ≠ 0 := by
  classical
  -- a left inverse of `(M, C)` at `z₀`
  obtain ⟨K, hK⟩ :=
    ((laurentSum S M lam₁ z₀).prod (C z₀)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun δ hδ =>
      hinj δ (congrArg Prod.fst hδ) (congrArg Prod.snd hδ))
  let Kc : F × F' →L[ℝ] Q := LinearMap.toContinuousLinearMap K
  let b := Module.finBasis ℝ Q
  let c : Fin (Module.finrank ℝ Q) → Q →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  let l1 : Fin (Module.finrank ℝ Q) → F →L[ℝ] ℝ := fun i =>
    (c i).comp (Kc.comp (ContinuousLinearMap.inl ℝ F F'))
  let l2 : Fin (Module.finrank ℝ Q) → F' →L[ℝ] ℝ := fun i =>
    (c i).comp (Kc.comp (ContinuousLinearMap.inr ℝ F F'))
  -- the matrix of `K ∘ (M, C)`
  let A : ℝ → Z → Matrix (Fin (Module.finrank ℝ Q)) (Fin (Module.finrank ℝ Q)) ℝ := fun lam z =>
    Matrix.of fun i j => l1 i (laurentSum S M lam z (b j)) + l2 i (C z (b j))
  have hAL : ∀ i j, IsLaurent_sph D fun lam z => A lam z i j := fun i j =>
    ((isLaurent_laurentSum_sph hM).clm
      ((l1 i).comp (ContinuousLinearMap.apply ℝ F (b j)))).add
      ((isLaurent_of_analytic_sph hC).clm ((l2 i).comp (ContinuousLinearMap.apply ℝ F' (b j))))
  let El : ℝ → Z → W₀ →L[ℝ] P := fun lam z => ∑ i, ∑ j,
    (A lam z).adjugate i j • (-((l1 j).smulRight (π (b i)))).comp (laurentSum S N lam z)
  have hEL : IsLaurent_sph D El := by
    refine isLaurent_sum_sph _ fun i _ => isLaurent_sum_sph _ fun j _ => ?_
    refine (isLaurent_adjugate_sph hAL i j).bilin (ContinuousLinearMap.lsmul ℝ ℝ) ?_
    exact (isLaurent_laurentSum_sph hN).clm
      (ContinuousLinearMap.compL ℝ W₀ F P (-((l1 j).smulRight (π (b i)))))
  obtain ⟨S', g, E, hg, hE, hgE⟩ := exists_common_sph (isLaurent_det_sph hAL) hEL
  refine ⟨S', g, E, hg, hE, fun lam hlam z hz p δ hCδ hδ => ?_, ?_⟩
  · rw [(hgE lam hlam z hz).1, (hgE lam hlam z hz).2]
    -- `A x = y` with the coordinates `x` of `δ` and `y = - K (N p, 0)`
    have hx : δ = ∑ j, b.repr δ j • b j := (b.sum_repr δ).symm
    have hM' : laurentSum S M lam z δ = -laurentSum S N lam z p :=
      eq_neg_of_add_eq_zero_right hδ
    have hy : A lam z *ᵥ (fun j => b.repr δ j) = fun i => l1 i (-laurentSum S N lam z p) := by
      funext i
      have h1 : l1 i (laurentSum S M lam z δ) + l2 i (C z δ)
          = ∑ j, A lam z i j * b.repr δ j := by
        conv_lhs => rw [hx]
        simp only [map_sum, map_smul, smul_eq_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        show _ = (l1 i (laurentSum S M lam z (b j)) + l2 i (C z (b j))) * _
        ring
      rw [hCδ, map_zero, add_zero, hM'] at h1
      exact h1.symm
    have h2 : (A lam z).det • (fun j => b.repr δ j)
        = (A lam z).adjugate *ᵥ fun i => l1 i (-laurentSum S N lam z p) := by
      rw [← hy, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h3 : π δ = ∑ i, b.repr δ i • π (b i) := by
      conv_lhs => rw [hx]
      simp only [map_sum, map_smul]
    rw [h3, Finset.smul_sum]
    show _ = (∑ i, ∑ j, (A lam z).adjugate i j
      • (-((l1 j).smulRight (π (b i)))).comp (laurentSum S N lam z)) p
    simp only [_root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : (A lam z).det * b.repr δ i
        = ∑ j, (A lam z).adjugate i j * l1 j (-laurentSum S N lam z p) := congrFun h2 i
    rw [smul_smul, h4, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    show _ = (A lam z).adjugate i j • -(l1 j (laurentSum S N lam z p) • π (b i))
    rw [map_neg, mul_neg, neg_smul, smul_neg, smul_smul]
  · -- at `z₀` the matrix is the unit matrix
    rw [(hgE lam₁ hl z₀ hz₀).1]
    have h1 : A lam₁ z₀ = 1 := by
      ext i j
      have h2 : l1 i (laurentSum S M lam₁ z₀ (b j)) + l2 i (C z₀ (b j)) = b.coord i (b j) := by
        have h3 := LinearMap.congr_fun hK (b j)
        have h4 : K (laurentSum S M lam₁ z₀ (b j), C z₀ (b j)) = b j := h3
        have h5 : (laurentSum S M lam₁ z₀ (b j), C z₀ (b j))
            = (laurentSum S M lam₁ z₀ (b j), (0 : F')) + ((0 : F), C z₀ (b j)) := by
          rw [Prod.mk_add_mk, add_zero, zero_add]
        rw [h5, map_add] at h4
        have h6 := congrArg (b.coord i) h4
        rw [map_add] at h6
        exact h6
      show l1 i (laurentSum S M lam₁ z₀ (b j)) + l2 i (C z₀ (b j)) = _
      rw [h2, Matrix.one_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply]
      simp only [eq_comm]
    rw [h1, Matrix.det_one]
    exact one_ne_zero

/-- Helper: a family of continuous linear maps on a finite-dimensional space is analytic if its
values are. -/
private theorem analyticAt_clm_sph {f : Z → Q →L[ℝ] P} {z : Z}
    (h : ∀ q, AnalyticAt ℝ (fun z => f z q) z) : AnalyticAt ℝ f z := by
  let b := Module.finBasis ℝ Q
  let c : Fin (Module.finrank ℝ Q) → Q →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  have h1 : f = fun z => ∑ i, ContinuousLinearMap.smulRightL ℝ Q P (c i) (f z (b i)) := by
    funext z
    refine ContinuousLinearMap.ext fun q => ?_
    rw [_root_.sum_apply]
    conv_lhs => rw [← b.sum_repr q, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h1]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ Q P (c i)).analyticAt _).comp (h (b i))

/-- Helper: if `f • g = 0` on a connected open set and `f` is not zero at one point, then `g = 0`,
for analytic `f`, `g`. -/
private theorem eq_zero_of_smul_sph {D : Set Z} (hD : IsOpen D) (hDc : IsPreconnected D) {f : Z → ℝ}
    {g : Z → P} (hf : ContinuousOn f D) (hg : AnalyticOnNhd ℝ g D) (h : ∀ z ∈ D, f z • g z = 0)
    {z₀ : Z} (hz₀ : z₀ ∈ D) (h0 : f z₀ ≠ 0) : ∀ z ∈ D, g z = 0 := by
  have h1 : ∀ᶠ z in 𝓝 z₀, f z ≠ 0 :=
    (hf.continuousAt (hD.mem_nhds hz₀)).eventually_ne h0
  have h2 : g =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [h1, hD.mem_nhds hz₀] with z hz hz'
    exact (smul_eq_zero.1 (h z hz')).resolve_left hz
  exact fun z hz => hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hDc hz₀ h2 hz

end Elimination

/-! ### A count -/

/-- Helper: if every `p ∈ U` satisfies a linear relation with some `a ∈ V₁`, and the `p` that
satisfy it with `a = 0` lie in a space of dimension at most `k`, then `dim U ≤ dim V₁ + k`. -/
private theorem finrank_le_of_relation_sph {V₁ W X : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [FiniteDimensional ℝ V₁] [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup X] [Module ℝ X] (Φ : V₁ × W →ₗ[ℝ] X) (U : Submodule ℝ W)
    (hU : ∀ p ∈ U, ∃ a : V₁, Φ (a, p) = 0) {k : ℕ}
    (hk : Module.finrank ℝ (LinearMap.ker (Φ ∘ₗ LinearMap.inr ℝ V₁ W)) ≤ k) :
    Module.finrank ℝ U ≤ Module.finrank ℝ V₁ + k := by
  -- the graph `ker Φ`, its projection to `W`, and its projection to `V₁`
  have h1 : U ≤ (LinearMap.ker Φ).map (LinearMap.snd ℝ V₁ W) := fun p hp => by
    obtain ⟨a, ha⟩ := hU p hp
    exact ⟨(a, p), ha, rfl⟩
  have h2 := (Submodule.finrank_mono h1).trans (Submodule.finrank_map_le _ _)
  let f : LinearMap.ker Φ →ₗ[ℝ] V₁ := LinearMap.fst ℝ V₁ W ∘ₗ Submodule.subtype _
  have h3 := LinearMap.finrank_range_add_finrank_ker f
  have h4 : Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ V₁ := Submodule.finrank_le _
  have h5 : Module.finrank ℝ (LinearMap.ker f)
      ≤ Module.finrank ℝ (LinearMap.ker (Φ ∘ₗ LinearMap.inr ℝ V₁ W)) := by
    have hq : ∀ q : LinearMap.ker f, q.1.1 = (0, q.1.1.2) := fun q =>
      Prod.ext q.2 rfl
    let j : LinearMap.ker f →ₗ[ℝ] LinearMap.ker (Φ ∘ₗ LinearMap.inr ℝ V₁ W) :=
      (LinearMap.snd ℝ V₁ W ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _).codRestrict _
        fun q => by
          have := q.1.2
          rw [LinearMap.mem_ker, hq q] at this
          exact this
    refine LinearMap.finrank_le_finrank_of_injective (f := j) fun q q' h => ?_
    have h6 : q.1.1.2 = q'.1.1.2 := congrArg Subtype.val h
    refine Subtype.ext (Subtype.ext ?_)
    rw [hq q, hq q', h6]
  omega

/-! ### The derivative of the network after the first block

Copied from the private lemmas of `EqualRows/Step.lean`. -/

section DJ

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

/-- Helper: `h` with its rows multiplied by the numbers `c_t`. -/
private abbrev sc_sph {m : Type*} (c : T → ℝ) (h : Matrix T m ℝ) : Matrix T m ℝ :=
  Matrix.of fun t => c t • h t

/-- Helper: the factors that `chi0 z` does not see: positive ones, and only `1` in the case (n). -/
private def Adm_sph (z : Bool) (c : T → ℝ) : Prop := (∀ t, 0 < c t) ∧ (z = false → c = 1)

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper: `N_0(c w) = N_0(w)` for `c > 0`. -/
private theorem rmsRow_zero_smul_sph {c : ℝ} (hc : 0 < c) (w : d → ℝ) :
    rmsRow 0 (c • w) = rmsRow 0 w := by
  unfold rmsRow
  have hs : Real.sqrt ((c • w ⬝ᵥ c • w) / (Fintype.card d : ℝ) + 0)
      = c * Real.sqrt ((w ⬝ᵥ w) / (Fintype.card d : ℝ) + 0) := by
    have : (c • w ⬝ᵥ c • w) / (Fintype.card d : ℝ) + 0
        = c ^ 2 * ((w ⬝ᵥ w) / (Fintype.card d : ℝ) + 0) := by
      rw [smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, add_zero]
      ring
    rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [hs, mul_inv, smul_smul]
  congr 1
  rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] in
private theorem sc_one_sph (h : Matrix T d ℝ) : sc_sph 1 h = h := by
  ext t i
  exact one_mul _

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper: `chi0 z` forgets the admissible factors. -/
private theorem chi0_sc_sph {z : Bool} {c : T → ℝ} (hc : Adm_sph z c) (h : Matrix T d ℝ) :
    chi0 z (sc_sph c h) = chi0 z h := by
  cases z
  · rw [hc.2 rfl, sc_one_sph]
  · ext t i
    show rmsRow 0 (c t • h t) i = rmsRow 0 (h t) i
    rw [rmsRow_zero_smul_sph (hc.1 t)]

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper: the hidden states after `h_j` vanish in no row, or in some row, independently of
admissible factors of the rows of `h_j`. -/
private theorem nonzeroFrom_sc_sph {A : Arch T d L} {z : Bool} (hχ : A.χ = chi0 z)
    (θ : Params A dIn dOut) {c : T → ℝ} (hc : Adm_sph z c) (j : Fin (L + 1)) {h : Matrix T d ℝ}
    (hh : NonzeroFrom A θ j h) : NonzeroFrom A θ j (sc_sph c h) := by
  induction j using Fin.lastCases with
  | last =>
    rw [nonzeroFrom_last] at hh ⊢
    exact fun t => smul_ne_zero (hc.1 t).ne' (hh t)
  | cast ℓ =>
    rw [nonzeroFrom_castSucc] at hh ⊢
    refine ⟨fun t => smul_ne_zero (hc.1 t).ne' (hh.1 t), ?_⟩
    rw [hχ, chi0_sc_sph hc, ← hχ]
    exact hh.2

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper: no row of `h_j` itself vanishes. -/
private theorem NonzeroFrom.rows_sph {A : Arch T d L} {θ : Params A dIn dOut} {j : Fin (L + 1)}
    {h : Matrix T d ℝ} (hh : NonzeroFrom A θ j h) : ∀ t, h t ≠ 0 := by
  induction j using Fin.lastCases with
  | last => exact (nonzeroFrom_last A θ h).1 hh
  | cast ℓ => exact ((nonzeroFrom_castSucc A θ ℓ h).1 hh).1

/-- Helper: `𝓑_{>j}` does not change under admissible factors of the rows. -/
private theorem suffix_sc_sph [DecidableEq d] {A : Arch T d L} {z : Bool} (hχ : A.χ = chi0 z)
    (θ : Params A dIn dOut) {c : T → ℝ} (hc : Adm_sph z c) (j : Fin (L + 1)) (h : Matrix T d ℝ) :
    suffix A 0 θ j (sc_sph c h) = suffix A 0 θ j h := by
  induction j using Fin.lastCases with
  | last => rw [suffix_last, suffix_last, hχ, chi0_sc_sph hc]
  | cast ℓ =>
    simp only [suffix_castSucc, Pi.zero_apply, Matrix.mul_zero, zero_add, hχ, chi0_sc_sph hc]

/-! ### Helpers: `𝓑_{>j}` is analytic where no later hidden state has a zero row -/

omit [Fintype dIn] [Fintype dOut] in
/-- Helper: `chi0 z` is analytic at every matrix without a zero row. -/
private theorem analyticAt_chi0_sph (z : Bool) (h : Matrix T d ℝ) (hh : ∀ t, h t ≠ 0) :
    AnalyticAt ℝ (chi0 z : Matrix T d ℝ → Matrix T d ℝ) h := by
  cases z
  · exact analyticAt_id
  · exact analyticAt_rmsNorm_zero h hh

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the product of two matrix-valued maps analytic at a point is analytic there. -/
private theorem analyticAt_matrix_mul_sph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y * g y) x := by
  let B : Matrix m n ℝ →ₗ[ℝ] Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
      Matrix.mul_add (fun c a b => Matrix.mul_smul a c b)
  let B' : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap :
        (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ B)
  have hB : (fun y => f y * g y) = fun y => B' (f y) (g y) := rfl
  rw [hB]
  exact (B'.analyticAt_bilinear (f x, g x)).comp₂ hf hg

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- Helper: `x ↦ 𝐃f(a(x)) (b(x))` is analytic. -/
private theorem analyticAt_fderiv_apply_sph {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace F] {f : E → F} {a : G → E} {b : G → E} {x : G}
    (hf : AnalyticAt ℝ f (a x)) (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (fun y => fderiv ℝ f (a y) (b y)) x := by
  have h1 := hf.fderiv.comp ha
  exact ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear _).comp₂ h1 hb

/-- Helper: `(θ', h') ↦ 𝓑_{>j}(h')` is analytic at `(θ, h)` if no row of the hidden states
`h_j = h, h_{j+1}, …, h_L` vanishes. -/
private theorem analyticAt_suffix_prod_sph [DecidableEq d] {A : Arch T d L} {z : Bool}
    (hχ : A.χ = chi0 z) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut)
    (j : Fin (L + 1)) (h : Matrix T d ℝ) (hh : NonzeroFrom A θ j h) :
    AnalyticAt ℝ
      (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 j p.2) (θ, h) := by
  have hD : AnalyticOnNhd ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => p.1.D) Set.univ :=
    ((LinearMap.toContinuousLinearMap
      (Params.linD (A := A) (dIn := dIn) (dOut := dOut))).analyticOnNhd _).comp
      analyticOnNhd_fst (Set.mapsTo_univ _ _)
  have hr : ∀ ℓ, AnalyticOnNhd ℝ
      (fun p : Params A dIn dOut × Matrix T d ℝ => p.1.read ℓ) Set.univ := fun ℓ =>
    ((LinearMap.toContinuousLinearMap
      (Params.linRead (A := A) (dIn := dIn) (dOut := dOut) ℓ)).analyticOnNhd _).comp
      analyticOnNhd_fst (Set.mapsTo_univ _ _)
  have hw : ∀ ℓ, AnalyticOnNhd ℝ
      (fun p : Params A dIn dOut × Matrix T d ℝ => p.1.write ℓ) Set.univ := fun ℓ =>
    ((LinearMap.toContinuousLinearMap
      (Params.linWrite (A := A) (dIn := dIn) (dOut := dOut) ℓ)).analyticOnNhd _).comp
      analyticOnNhd_fst (Set.mapsTo_univ _ _)
  have hN : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) →
      AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => chi0 z p.2) (θ, h) :=
    fun h hh => by
      have hc := (analyticAt_chi0_sph z h hh).comp (analyticAt_snd (𝕜 := ℝ) (p := (θ, h)))
      exact hc
  induction j using Fin.reverseInduction generalizing h with
  | last =>
    simp only [suffix_last, hχ]
    exact analyticAt_matrix_mul_sph (hN h hh.rows_sph) (hD _ (Set.mem_univ _))
  | cast ℓ ih =>
    have hh' := (nonzeroFrom_castSucc A θ ℓ h).1 hh
    simp only [suffix_castSucc, Pi.zero_apply, Matrix.mul_zero, zero_add, hχ]
    rw [hχ] at hh'
    have hg : AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T d ℝ =>
        (p.1, A.f ℓ (chi0 z p.2 * p.1.read ℓ) * p.1.write ℓ)) (θ, h) :=
      analyticAt_fst.prod (analyticAt_matrix_mul_sph
        ((hf ℓ _ (Set.mem_univ _)).comp
          (analyticAt_matrix_mul_sph (hN h hh'.1) (hr ℓ _ (Set.mem_univ _))))
        (hw ℓ _ (Set.mem_univ _)))
    have hc := (ih _ hh'.2).comp_of_eq hg rfl
    exact hc

omit [Fintype dIn] [Fintype dOut] in
/-- Helper: the set of the `h` for which no row of `h_j = h, h_{j+1}, …, h_L` vanishes is open. -/
private theorem isOpen_nonzeroFrom_sph {A : Arch T d L} {z : Bool}
    (hχ : A.χ = chi0 z) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut)
    (j : Fin (L + 1)) : IsOpen {h : Matrix T d ℝ | NonzeroFrom A θ j h} := by
  have h0 : IsOpen {h : Matrix T d ℝ | ∀ t, h t ≠ 0} := by
    have e : {h : Matrix T d ℝ | ∀ t, h t ≠ 0}
        = Set.pi Set.univ fun _ : T => ({0}ᶜ : Set (d → ℝ)) :=
      Set.ext fun h => ⟨fun hh t _ => hh t, fun hh t => hh t (Set.mem_univ t)⟩
    rw [e]
    exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_compl_singleton
  induction j using Fin.reverseInduction with
  | last => simpa only [nonzeroFrom_last] using h0
  | cast ℓ ih =>
    simp only [nonzeroFrom_castSucc]
    rw [isOpen_iff_mem_nhds]
    intro h hh
    have hh' := hh
    simp only [Set.mem_ofPred_eq, hχ] at hh'
    have hc : AnalyticAt ℝ (fun h : Matrix T d ℝ => A.f ℓ (chi0 z h * θ.read ℓ) * θ.write ℓ) h :=
      analyticAt_matrix_mul_sph ((hf ℓ _ (Set.mem_univ _)).comp
        (analyticAt_matrix_mul_sph (analyticAt_chi0_sph z h hh'.1) analyticAt_const))
        analyticAt_const
    filter_upwards [h0.mem_nhds hh'.1, hc.continuousAt.preimage_mem_nhds (ih.mem_nhds hh'.2)]
      with h1 a b
    refine ⟨a, ?_⟩
    rw [hχ]
    exact b

/-! ### Helpers: the derivative of `𝓑_{>j}` in the weights and in the hidden state together -/

/-- Helper: `𝐃𝓑_{>j}(h) u + 𝐃_θ𝓑_{>j}(h) η`, the derivative of `(θ', h') ↦ 𝓑_{>j}(h')`. -/
private noncomputable def dJ_sph [DecidableEq d] (A : Arch T d L) (θ : Params A dIn dOut)
    (j : Fin (L + 1)) (h : Matrix T d ℝ) (η : Params A dIn dOut) (u : Matrix T d ℝ) :
    Matrix T dOut ℝ :=
  fderiv ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 j p.2) (θ, h) (η, u)

variable [DecidableEq d]

omit [Fintype T] in
private theorem dJ_add_sph (A : Arch T d L) (θ : Params A dIn dOut) (j : Fin (L + 1))
    (h : Matrix T d ℝ) (η η' : Params A dIn dOut) (u u' : Matrix T d ℝ) :
    dJ_sph A θ j h (η + η') (u + u') = dJ_sph A θ j h η u + dJ_sph A θ j h η' u' :=
  map_add (fderiv ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 j p.2) (θ, h))
    (η, u) (η', u')

omit [Fintype T] in
private theorem dJ_smul_sph (A : Arch T d L) (θ : Params A dIn dOut) (j : Fin (L + 1))
    (h : Matrix T d ℝ) (a : ℝ) (η : Params A dIn dOut) (u : Matrix T d ℝ) :
    dJ_sph A θ j h (a • η) (a • u) = a • dJ_sph A θ j h η u :=
  map_smul (fderiv ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 j p.2) (θ, h))
    a (η, u)

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: the line `τ ↦ a + τ b` has the velocity `b`. -/
private theorem hasDerivAt_line_sph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : HasDerivAt (fun τ : ℝ => a + τ • b) b 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  rw [one_smul] at h
  exact h

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: the derivatives of the two partial maps add up to the derivative. -/
private theorem fderiv_partial_add_sph {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Φ : E₁ → E₂ → F} {x : E₁} {y : E₂}
    (hΦ : DifferentiableAt ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y)) (a : E₁) (b : E₂) :
    fderiv ℝ (fun y' => Φ x y') y b + fderiv ℝ (fun x' => Φ x' y) x a
      = fderiv ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y) (a, b) := by
  have h1 : HasFDerivAt (fun x' => Φ x' y)
      ((fderiv ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y)).comp
        (ContinuousLinearMap.inl ℝ E₁ E₂)) x := by
    have hc := hΦ.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
    exact hc
  have h2 : HasFDerivAt (fun y' => Φ x y')
      ((fderiv ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y)).comp
        (ContinuousLinearMap.inr ℝ E₁ E₂)) y := by
    have hc := hΦ.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
    exact hc
  rw [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
    zero_add, add_zero]

section Analytic

variable {A : Arch T d L} {z : Bool} (hχ : A.χ = chi0 z)
  (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut)

include hχ hf

/-- Helper: the left side of the note's (1) is `dJ`. -/
private theorem flatLHS_eq_sph (j : Fin (L + 1)) {h : Matrix T d ℝ} (hh : NonzeroFrom A θ j h)
    (p : Matrix d d ℝ × Params A dIn dOut) : flatLHS A θ j h p = dJ_sph A θ j h p.2 (h * p.1) :=
  fderiv_partial_add_sph (Φ := fun θ' h' => suffix A 0 θ' j h')
    (analyticAt_suffix_prod_sph hχ hf θ j h hh).differentiableAt p.2 (h * p.1)

/-- Helper: `𝐃𝓑_{>j}(h) u` is `dJ` with `η = 0`. -/
private theorem fderiv_suffix_eq_sph (j : Fin (L + 1)) {h : Matrix T d ℝ}
    (hh : NonzeroFrom A θ j h) (u : Matrix T d ℝ) :
    fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ j h') h u = dJ_sph A θ j h 0 u := by
  have e := fderiv_partial_add_sph (Φ := fun θ' h' => suffix A 0 θ' j h')
    (analyticAt_suffix_prod_sph hχ hf θ j h hh).differentiableAt 0 u
  rw [map_zero, add_zero] at e
  exact e

/-- Helper: `dJ` is analytic along analytic maps. -/
private theorem analyticAt_dJ_sph {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : Fin (L + 1)) {H U : X → Matrix T d ℝ} {η : X → Params A dIn dOut} {x : X}
    (hh : NonzeroFrom A θ j (H x)) (hH : AnalyticAt ℝ H x) (hη : AnalyticAt ℝ η x)
    (hU : AnalyticAt ℝ U x) : AnalyticAt ℝ (fun y => dJ_sph A θ j (H y) (η y) (U y)) x :=
  analyticAt_fderiv_apply_sph (a := fun y => (θ, H y)) (b := fun y => (η y, U y))
    (analyticAt_suffix_prod_sph hχ hf θ j (H x) hh) (analyticAt_const.prod hH) (hη.prod hU)

/-- Helper: `dJ` along a curve. -/
private theorem hasDerivAt_dJ_sph (j : Fin (L + 1)) {h : Matrix T d ℝ}
    (hh : NonzeroFrom A θ j h) {θc : ℝ → Params A dIn dOut} {hc : ℝ → Matrix T d ℝ}
    {η : Params A dIn dOut} {u : Matrix T d ℝ} (h1 : HasDerivAt θc η 0) (h2 : HasDerivAt hc u 0)
    (e1 : θc 0 = θ) (e2 : hc 0 = h) :
    HasDerivAt (fun τ => suffix A 0 (θc τ) j (hc τ)) (dJ_sph A θ j h η u) 0 := by
  have h0 := (analyticAt_suffix_prod_sph hχ hf θ j h hh).differentiableAt.hasFDerivAt
  have h3 := h0.comp_hasDerivAt_of_eq (0 : ℝ) (h1.prodMk h2) (by rw [e1, e2])
  exact h3

/-- Helper: `𝐃𝓑_{>j}(h)` vanishes on `Rad(h)`. -/
private theorem dJ_rad_sph (j : Fin (L + 1)) {h : Matrix T d ℝ} (hh : NonzeroFrom A θ j h)
    {u : Matrix T d ℝ} (hu : Rad0 z h u) : dJ_sph A θ j h 0 u = 0 := by
  choose a ha ha0 using hu
  -- `𝓑` is constant along `h + τ u`, whose rows are `(1 + τ a_t) h_t`
  have h1 := hasDerivAt_dJ_sph hχ hf θ j hh (hasDerivAt_const (0 : ℝ) θ) (hasDerivAt_line_sph h u)
    rfl (by rw [zero_smul, add_zero])
  refine h1.unique ((hasDerivAt_const (0 : ℝ) (suffix A 0 θ j h)).congr_of_eventuallyEq ?_)
  have hpos : ∀ᶠ τ : ℝ in 𝓝 0, ∀ t, 0 < 1 + τ * a t := by
    refine Filter.eventually_all.2 fun t => ?_
    have hc : Continuous fun τ : ℝ => 1 + τ * a t := by fun_prop
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    show 0 < 1 + 0 * a t
    rw [zero_mul, add_zero]
    exact one_pos
  filter_upwards [hpos] with τ hτ
  have e : h + τ • u = sc_sph (fun t => 1 + τ * a t) h := by
    ext t i
    have := congrFun (ha t) i
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Pi.smul_apply]
      at this ⊢
    rw [this]
    ring
  rw [e]
  refine suffix_sc_sph hχ θ ⟨hτ, fun hz => funext fun t => ?_⟩ j h
  show 1 + τ * a t = 1
  rw [ha0 t hz, mul_zero, add_zero]

/-- Helper: `dJ` at `c h` along `c u` is `dJ` at `h` along `u`, for admissible factors `c`. -/
private theorem dJ_sc_sph (j : Fin (L + 1)) {h : Matrix T d ℝ} (hh : NonzeroFrom A θ j h)
    {c : T → ℝ} (hc : Adm_sph z c) (η : Params A dIn dOut) (u : Matrix T d ℝ) :
    dJ_sph A θ j (sc_sph c h) η (sc_sph c u) = dJ_sph A θ j h η u := by
  have h1 := hasDerivAt_dJ_sph hχ hf θ j hh (hasDerivAt_line_sph θ η) (hasDerivAt_line_sph h u)
    (by rw [zero_smul, add_zero]) (by rw [zero_smul, add_zero])
  have h2 := hasDerivAt_dJ_sph hχ hf θ j (nonzeroFrom_sc_sph hχ θ hc j hh)
    (hasDerivAt_line_sph θ η) (hasDerivAt_line_sph (sc_sph c h) (sc_sph c u))
    (by rw [zero_smul, add_zero]) (by rw [zero_smul, add_zero])
  refine h2.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_))
  have e : sc_sph c h + τ • sc_sph c u = sc_sph c (h + τ • u) := by
    ext t i
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Pi.smul_apply]
    show _ = c t * (h t i + τ * u t i)
    ring
  show suffix A 0 (θ + τ • η) j (sc_sph c h + τ • sc_sph c u) = _
  rw [e, suffix_sc_sph hχ _ hc]

end Analytic

end DJ

/-! ### RMSNorm with `ε = 0` on one row -/

section Row

variable {d : Type*} [Fintype d]

/-- Helper: `ρ(w) = |w| / √d`. -/
private noncomputable def rho_sph (w : d → ℝ) : ℝ :=
  Real.sqrt ((w ⬝ᵥ w) / (Fintype.card d : ℝ) + 0)

private theorem rmsRow_eq_sph (w : d → ℝ) : rmsRow 0 w = (rho_sph w)⁻¹ • w := rfl

private theorem dot_div_pos_sph {w : d → ℝ} (hw : w ≠ 0) :
    0 < (w ⬝ᵥ w) / (Fintype.card d : ℝ) + 0 := by
  have h1 : 0 < w ⬝ᵥ w :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (w j))
      (fun h => hw (dotProduct_self_eq_zero.1 h.symm))
  obtain ⟨j, -⟩ := Function.ne_iff.1 hw
  rw [add_zero]
  exact div_pos h1 (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨j⟩))

private theorem rho_pos_sph {w : d → ℝ} (hw : w ≠ 0) : 0 < rho_sph w :=
  Real.sqrt_pos.2 (dot_div_pos_sph hw)

/-- Helper: `w = ρ(w) N(w)`. -/
private theorem rho_smul_rmsRow_sph {w : d → ℝ} (hw : w ≠ 0) : rho_sph w • rmsRow 0 w = w := by
  rw [rmsRow_eq_sph, smul_smul, mul_inv_cancel₀ (rho_pos_sph hw).ne', one_smul]

/-- Helper: `ρ = 1` on the sphere `|w|² = d`. -/
private theorem rho_eq_one_sph [Nonempty d] {w : d → ℝ} (hw : w ⬝ᵥ w = (Fintype.card d : ℝ)) :
    rho_sph w = 1 := by
  have h : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
  rw [rho_sph, hw, div_self h.ne', add_zero, Real.sqrt_one]

/-- Helper: `N(w) = w` on the sphere. -/
private theorem rmsRow_eq_self_sph [Nonempty d] {w : d → ℝ} (hw : w ⬝ᵥ w = (Fintype.card d : ℝ)) :
    rmsRow 0 w = w := by
  rw [rmsRow_eq_sph, rho_eq_one_sph hw, inv_one, one_smul]

private theorem ne_zero_of_sphere_sph [Nonempty d] {w : d → ℝ} (hw : w ⬝ᵥ w = (Fintype.card d : ℝ))
    :
    w ≠ 0 := by
  rintro rfl
  have h : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
  rw [zero_dotProduct] at hw
  exact h.ne hw

/-- Helper: `|N(w)|² = d`. -/
private theorem rmsRow_dot_self_sph {w : d → ℝ} (hw : w ≠ 0) :
    rmsRow 0 w ⬝ᵥ rmsRow 0 w = (Fintype.card d : ℝ) :=
  rmsNorm_zero_dotProduct_self (T := Unit) (Matrix.of fun _ => w) () hw

/-- Helper: `ρ(c w) = c ρ(w)` for `c > 0`. -/
private theorem rho_smul_sph {c : ℝ} (hc : 0 < c) (w : d → ℝ) : rho_sph (c • w) = c * rho_sph w
    := by
  have : (c • w ⬝ᵥ c • w) / (Fintype.card d : ℝ) + 0
      = c ^ 2 * ((w ⬝ᵥ w) / (Fintype.card d : ℝ) + 0) := by
    rw [smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul, add_zero]
    ring
  rw [rho_sph, rho_sph, this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

/-- Helper: the dot product of two analytic rows. -/
private theorem analyticAt_dot_sph {f g : X → d → ℝ} (hf : AnalyticAt ℝ f x)
    (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y ⬝ᵥ g y) x :=
  Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_pi_iff.1 hf j).mul (analyticAt_pi_iff.1 hg j)

/-- Helper: an analytic row times a matrix. -/
private theorem analyticAt_vecMul_sph {f : X → d → ℝ} (hf : AnalyticAt ℝ f x) (M : Matrix d d ℝ) :
    AnalyticAt ℝ (fun y => f y ᵥ* M) x :=
  AnalyticAt.pi fun j => analyticAt_dot_sph hf (analyticAt_const (v := fun i => M i j))

private theorem analyticAt_rho_sph {f : X → d → ℝ} (hf : AnalyticAt ℝ f x) (h0 : f x ≠ 0) :
    AnalyticAt ℝ (fun y => rho_sph (f y)) x := by
  have hpos := dot_div_pos_sph h0
  have hq : AnalyticAt ℝ (fun y => (f y ⬝ᵥ f y) / (Fintype.card d : ℝ) + 0) x :=
    (analyticAt_dot_sph hf hf).div_const.add analyticAt_const
  exact ((Real.contDiffAt_sqrt (n := ⊤) hpos.ne').analyticAt).comp
    (f := fun y => (f y ⬝ᵥ f y) / (Fintype.card d : ℝ) + 0) hq

private theorem analyticAt_rmsRow_sph {f : X → d → ℝ} (hf : AnalyticAt ℝ f x) (h0 : f x ≠ 0) :
    AnalyticAt ℝ (fun y => rmsRow 0 (f y)) x :=
  ((analyticAt_rho_sph hf h0).inv (rho_pos_sph h0).ne').smul hf

end Row

/-- The continuous linear maps between two normed spaces, with the topologies of the norms. -/
private abbrev CLM_sph (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] : Type _ := E →L[ℝ] F

/-! ### The first block with free attention weights -/

section FirstBlockFree

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut]
variable {A : Arch T d (L + 1)} {sees : T → T → Prop} [DecidableRel sees]
  {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}

/-- Helper: the directions of the products `C_i`. -/
private def Cd_sph (e : d ≃ H × dh) (ρ : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ)
    (w : Matrix (H × dh) d ℝ)
    (i : H) : Matrix d d ℝ :=
  headPart (Sum.inr ∘ Sum.inr) ρ i * (blockVal e i)ᵀ + blockVal e i * headOutPart w i

/-- Helper: the directions of the score matrices. -/
private noncomputable def Gd_sph (K : T → T → Matrix dh dh ℝ) (Q Km : H → Matrix d dh ℝ)
    (ρ : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ) (i : H) (t s : T) : Matrix d d ℝ :=
  kernelProd K (headPart Sum.inl ρ i) (Km i) t s
    + kernelProd K (Q i) (headPart (Sum.inr ∘ Sum.inl) ρ i) t s

/-- Helper: the output of the first block with the free attention weights `z.2` at the words
`z.1`. -/
private noncomputable def out_sph (sees : T → T → Prop) [DecidableRel sees] (e : d ≃ H × dh)
    (n : Matrix T d ℝ) (y : H → OffDiag sees → ℝ) : Matrix T d ℝ :=
  headsOut (blockProj e) (offWeights sees y) n

omit [Fintype dh] [DecidableEq dh] in
private theorem analyticAt_out_sph {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    (e : d ≃ H × dh) {n : X → Matrix T d ℝ} {y : X → H → OffDiag sees → ℝ}
    (hn : AnalyticAt ℝ n x) (hy : AnalyticAt ℝ y x) :
    AnalyticAt ℝ (fun x => out_sph sees e (n x) (y x)) x := by
  have h1 := analyticOnNhd_headsOut_offWeights (T := T) (sees := sees) (blockProj e) (n x, y x)
    (Set.mem_univ _)
  have h2 : AnalyticAt ℝ (fun x => (n x, y x)) x := hn.prod hy
  have h3 := h1.comp (f := fun x => (n x, y x)) h2
  exact h3

omit [DecidableEq T] [DecidableEq d] [Fintype dOut] in
/-- Helper: a family of matrices is analytic if it is analytic as a family of functions. -/
private theorem analyticAt_matrixOf_sph {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {f : X → T → d → ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => (Matrix.of (f y) : Matrix T d ℝ)) x := hf

omit [DecidableEq T] [DecidableEq d] [Fintype dOut] in
/-- Helper: the normalized words of a context are analytic in the words. -/
private theorem analyticAt_words_sph {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}
    {f : X → T → d → ℝ} (hf : AnalyticAt ℝ f x) (h0 : ∀ t, f x t ≠ 0) :
    AnalyticAt ℝ (fun y => rmsNorm 0 (Matrix.of (f y) : Matrix T d ℝ)) x := by
  have h1 := analyticAt_rmsNorm_zero (Matrix.of (f x) : Matrix T d ℝ) h0
  have h2 := h1.comp (f := fun y => (Matrix.of (f y) : Matrix T d ℝ)) (analyticAt_matrixOf_sph hf)
  exact h2

omit [DecidableEq H] in
/-- Helper: `pairWeight` lies in the ball of radius `2` if `|ω_i| < 2`. -/
private theorem pairWeight_mem_sph (t s : T) {ω : H → ℝ} (hω : ω ∈ Metric.ball (0 : H → ℝ) 2) :
    pairWeight sees t s ω ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 := by
  rw [mem_ball_zero_iff] at hω ⊢
  refine (pi_norm_lt_iff two_pos).2 fun i => (pi_norm_lt_iff two_pos).2 fun p => ?_
  have h1 := (pi_norm_lt_iff two_pos).1 hω i
  unfold pairWeight
  split_ifs
  · exact h1
  · rw [norm_zero]; exact two_pos

omit [Fintype T] [Fintype H] [DecidableEq H] [DecidableRel sees] in
private theorem pairWeight_zero_sph (t s : T) :
    pairWeight sees t s (0 : H → ℝ) = (0 : H → OffDiag sees → ℝ) := by
  funext i p
  simp [pairWeight]

/-- Helper: the output when every token attends to itself only. -/
private theorem out_zero_sph (e : d ≃ H × dh) {t s : T} (hts : t ≠ s) (hs : sees t s)
    (n : Matrix T d ℝ) : out_sph sees e n 0 = n := by
  have h := headsOut_pair (sees := sees) (sum_blockProj e) hts hs 0 n
  rw [pairWeight_zero_sph] at h
  refine Matrix.ext fun t' j => congrFun ?_ j
  by_cases ht : t' = t
  · subst ht
    refine h.1.trans ?_
    simp
  · exact h.2 t' ht

variable (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh) (Q Km : H → Matrix d dh ℝ)

/-- Helper: the derivative of the block for `λ = 1`, when token `t` attends to itself and to `s`
and the others to themselves only. -/
private theorem firstDir_pair_sph {t s : T} (hts : t ≠ s) (hs : sees t s) (ω : H → ℝ)
    (n x : Matrix T d ℝ) (ρ : Matrix d (A.r 0) ℝ) (w : Matrix (A.w 0) d ℝ) :
    firstDir hb e Q Km 1 (n, pairWeight sees t s ω) (x, ρ, w) t
        = x t + n t ᵥ* ∑ i, Cd_sph e (ρ.submatrix id hb.er.symm) (w.submatrix hb.ew.symm id) i
          + headsChange (blockProj e)
            (Cd_sph e (ρ.submatrix id hb.er.symm) (w.submatrix hb.ew.symm id))
            (fun i => kernelProd K (Q i) (Km i) t s)
            (fun i => Gd_sph K Q Km (ρ.submatrix id hb.er.symm) i t s)
            (fun i => kernelProd K (Q i) (Km i) t t)
            (fun i => Gd_sph K Q Km (ρ.submatrix id hb.er.symm) i t t) ω (n t) (n s) (x t) (x s)
      ∧ ∀ t', t' ≠ t → firstDir hb e Q Km 1 (n, pairWeight sees t s ω) (x, ρ, w) t'
        = x t' + n t' ᵥ* ∑ i,
          Cd_sph e (ρ.submatrix id hb.er.symm) (w.submatrix hb.ew.symm id) i := by
  have h := pairHeadsDot_pair (sees := sees) (sum_blockProj e)
    (fun i => kernelProd K (Q i) (Km i)) (Gd_sph K Q Km (ρ.submatrix id hb.er.symm))
    (Cd_sph e (ρ.submatrix id hb.er.symm) (w.submatrix hb.ew.symm id)) hts hs ω x n
  have h1 : firstDir hb e Q Km 1 (n, pairWeight sees t s ω) (x, ρ, w)
      = pairHeadsDot (fun i => kernelProd K (Q i) (Km i)) (blockProj e)
        (Gd_sph K Q Km (ρ.submatrix id hb.er.symm))
        (Cd_sph e (ρ.submatrix id hb.er.symm) (w.submatrix hb.ew.symm id))
        (offWeights sees (pairWeight sees t s ω)) x n := by
    unfold firstDir dotAttentionPos
    simp only [one_smul, blockVal_mul_transpose]
    rfl
  rw [h1]
  exact h

/-- Helper: the derivative of the block for `λ = 1`, when every token attends to itself only. -/
private theorem firstDir_zero_sph {t s : T} (hts : t ≠ s) (hs : sees t s)
    (n x : Matrix T d ℝ) (ρ : Matrix d (A.r 0) ℝ) (w : Matrix (A.w 0) d ℝ) (t' : T) :
    firstDir hb e Q Km 1 (n, 0) (x, ρ, w) t'
      = x t' + n t' ᵥ* ∑ i,
        Cd_sph e (ρ.submatrix id hb.er.symm) (w.submatrix hb.ew.symm id) i := by
  have h := firstDir_pair_sph hb e Q Km hts hs 0 n x ρ w
  rw [pairWeight_zero_sph] at h
  by_cases ht : t' = t
  · subst ht
    refine h.1.trans ?_
    simp [headsChange]
  · exact h.2 t' ht

variable (θ' : Params A.tail (Fin 0) dOut)

/-- The space of the directions of the read and of the write of the first block and of the later
weights. -/
private abbrev Dirs_sph (A : Arch T d (L + 1)) (dOut : Type*) : Type _ :=
  Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ × Params A.tail (Fin 0) dOut

/-- Helper: **the conditions of a context,** as Laurent polynomials in `λ`. -/
private theorem exists_NM_sph (hrefl : ∀ t, sees t t) (hχ : A.tail.χ = chi0 true)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.tail.f ℓ) Set.univ) {Ω : Set (d → ℝ)} (hΩ0 : ∀ u ∈ Ω, u ≠ 0)
    {W : Set (H → OffDiag sees → ℝ)}
    (hout : ∀ h : T → d → ℝ, (∀ t, h t ∈ Ω) → ∀ y ∈ W,
      NonzeroFrom A.tail θ' 0 (out_sph sees e (rmsNorm 0 (Matrix.of h)) y)) :
    ∃ (N : ℤ → (T → d → ℝ) × (H → OffDiag sees → ℝ) → CLM_sph (Dirs_sph A dOut) (Matrix T dOut ℝ))
      (M : ℤ → (T → d → ℝ) × (H → OffDiag sees → ℝ) → CLM_sph (T → d → ℝ) (Matrix T dOut ℝ)),
      (∀ a, AnalyticOnNhd ℝ (N a) {z | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W}) ∧
      (∀ a, AnalyticOnNhd ℝ (M a) {z | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W}) ∧
      ∀ (lam : ℝ) (h : T → d → ℝ) (y : H → OffDiag sees → ℝ) (p : Dirs_sph A dOut)
        (δ : T → d → ℝ),
        laurentSum {0, 1} N lam (h, y) p + laurentSum {0, 1} M lam (h, y) δ
          = dJ_sph A.tail θ' 0 (out_sph sees e (rmsNorm 0 (Matrix.of h)) y) p.2.2
            (firstDir hb e Q Km lam (rmsNorm 0 (Matrix.of h), y) (Matrix.of δ, p.1, p.2.1)) := by
  classical
  obtain ⟨Dt, hDa, hDs, -⟩ := exists_firstDot hb hrefl e Q Km
  -- the point `(n, y)` of a context
  let nz : (T → d → ℝ) × (H → OffDiag sees → ℝ) → Matrix T d ℝ × (H → OffDiag sees → ℝ) :=
    fun z => (rmsNorm 0 (Matrix.of z.1), z.2)
  let oz : (T → d → ℝ) × (H → OffDiag sees → ℝ) → Matrix T d ℝ :=
    fun z => out_sph sees e (rmsNorm 0 (Matrix.of z.1)) z.2
  have hnz : ∀ z ∈ {z : (T → d → ℝ) × (H → OffDiag sees → ℝ) | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W},
      AnalyticAt ℝ (fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) =>
        rmsNorm 0 (Matrix.of z.1)) z := by
    intro z hz
    exact analyticAt_words_sph (f := fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) => z.1)
      analyticAt_fst fun t => hΩ0 _ (hz.1 t)
  have hnz' : ∀ z ∈ {z : (T → d → ℝ) × (H → OffDiag sees → ℝ) | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W},
      AnalyticAt ℝ nz z := fun z hz => AnalyticAt.prod (hnz z hz) analyticAt_snd
  have hoz : ∀ z ∈ {z : (T → d → ℝ) × (H → OffDiag sees → ℝ) | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W},
      AnalyticAt ℝ oz z := fun z hz => analyticAt_out_sph e (hnz z hz) analyticAt_snd
  have key : ∀ (η : Params A.tail (Fin 0) dOut) (a : ℤ)
      (q : Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ),
      ∀ z ∈ {z : (T → d → ℝ) × (H → OffDiag sees → ℝ) | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W},
        AnalyticAt ℝ (fun z => dJ_sph A.tail θ' 0 (oz z) η (Dt a (nz z) q)) z := by
    intro η a q z hz
    exact analyticAt_dJ_sph hχ hf θ' 0 (hout z.1 hz.1 z.2 hz.2) (hoz z hz) analyticAt_const
      ((hDa a q (nz z) (Set.mem_univ _)).comp_of_eq (hnz' z hz) rfl)
  have hadd : ∀ (h : Matrix T d ℝ) (η : Params A.tail (Fin 0) dOut) (u u' : Matrix T d ℝ),
      dJ_sph A.tail θ' 0 h η (u + u')
        = dJ_sph A.tail θ' 0 h η u + dJ_sph A.tail θ' 0 h 0 u' := fun h η u u' => by
    rw [← dJ_add_sph, add_zero]
  have hsm : ∀ (h : Matrix T d ℝ) (c : ℝ) (u : Matrix T d ℝ),
      dJ_sph A.tail θ' 0 h 0 (c • u) = c • dJ_sph A.tail θ' 0 h 0 u := fun h c u => by
    rw [← dJ_smul_sph, smul_zero]
  refine ⟨fun a z => LinearMap.toContinuousLinearMap
      { toFun := fun p => dJ_sph A.tail θ' 0 (oz z) (if a = 0 then p.2.2 else 0)
          (Dt a (nz z) (0, p.1, p.2.1))
        map_add' := fun p q => ?_
        map_smul' := fun c p => ?_ },
    fun a z => LinearMap.toContinuousLinearMap
      { toFun := fun δ => dJ_sph A.tail θ' 0 (oz z) 0 (Dt a (nz z) (Matrix.of δ, 0, 0))
        map_add' := fun p q => ?_
        map_smul' := fun c p => ?_ }, fun a z hz => ?_, fun a z hz => ?_, fun lam h y p δ => ?_⟩
  · rw [← dJ_add_sph, ← map_add]
    congr 1
    · split_ifs
      · rfl
      · rw [add_zero]
    · congr 1
      exact Prod.ext (add_zero _).symm rfl
  · rw [RingHom.id_apply, ← dJ_smul_sph, ← map_smul]
    congr 1
    · split_ifs
      · rfl
      · rw [smul_zero]
    · congr 1
      exact Prod.ext (smul_zero _).symm rfl
  · rw [← hadd, ← map_add]
    congr 2
    exact Prod.ext rfl (Prod.ext (add_zero _).symm (add_zero _).symm)
  · rw [RingHom.id_apply, ← hsm, ← map_smul]
    congr 2
    exact Prod.ext rfl (Prod.ext (smul_zero _).symm (smul_zero _).symm)
  · exact analyticAt_clm_sph fun p => key _ a _ z hz
  · exact analyticAt_clm_sph fun δ => key 0 a _ z hz
  · -- the two powers of `λ` add up to `firstDir`
    have h1 : ∀ a, Dt a (rmsNorm 0 (Matrix.of h), y) (Matrix.of δ, p.1, p.2.1)
        = Dt a (rmsNorm 0 (Matrix.of h), y) (0, p.1, p.2.1)
          + Dt a (rmsNorm 0 (Matrix.of h), y) (Matrix.of δ, 0, 0) := fun a => by
      rw [← map_add]
      congr 1
      exact Prod.ext (zero_add _).symm (Prod.ext (add_zero _).symm (add_zero _).symm)
    have h2 := hDs lam (rmsNorm 0 (Matrix.of h), y) (Matrix.of δ, p.1, p.2.1)
    rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), zpow_zero, one_smul, zpow_one] at h2
    have h3 : firstDir hb e Q Km lam (rmsNorm 0 (Matrix.of h), y) (Matrix.of δ, p.1, p.2.1)
        = (Dt 0 (rmsNorm 0 (Matrix.of h), y) (0, p.1, p.2.1)
          + lam • Dt 1 (rmsNorm 0 (Matrix.of h), y) (0, p.1, p.2.1))
          + (Dt 0 (rmsNorm 0 (Matrix.of h), y) (Matrix.of δ, 0, 0)
            + lam • Dt 1 (rmsNorm 0 (Matrix.of h), y) (Matrix.of δ, 0, 0)) := by
      refine h2.symm.trans ?_
      show Dt 0 _ _ + lam • Dt 1 _ _ = _
      rw [h1, h1, smul_add]
      abel
    rw [h3, hadd, hadd, hadd, hsm, hsm]
    simp only [laurentSum, Finset.sum_pair (by decide : (0 : ℤ) ≠ 1), zpow_zero, one_smul,
      zpow_one]
    rfl

end FirstBlockFree

/-! ### The analysis of one direction -/

section Direction

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut]

omit [DecidableEq T] [DecidableEq d] in
/-- Helper: a neighbourhood of a matrix with equal rows contains the matrices with rows near this
row. -/
private theorem exists_rows_sph {n₀ : d → ℝ} {O : Set (Matrix T d ℝ)} (hO : O ∈ 𝓝 (rowsEq T n₀)) :
    ∃ U ∈ 𝓝 n₀, ∀ h : Matrix T d ℝ, (∀ t, h t ∈ U) → h ∈ O := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hO
  refine ⟨Metric.ball n₀ ε, Metric.ball_mem_nhds _ hε, fun h hh => hb ?_⟩
  show dist (h : T → d → ℝ) (fun _ => n₀) < ε
  exact (dist_pi_lt_iff hε).2 hh

omit [DecidableEq d] in
/-- Helper: continuity of `N` at a point of the sphere. -/
private theorem rmsRow_tendsto_sph [Nonempty d] {n₀ : d → ℝ}
    (hn₀ : n₀ ⬝ᵥ n₀ = (Fintype.card d : ℝ)) :
    Tendsto (rmsRow 0 : (d → ℝ) → d → ℝ) (𝓝 n₀) (𝓝 n₀) := by
  have h1 := (analyticAt_rmsRow_sph (analyticAt_id (𝕜 := ℝ) (z := n₀))
    (ne_zero_of_sphere_sph hn₀)).continuousAt
  have h2 : Tendsto (rmsRow 0 : (d → ℝ) → d → ℝ) (𝓝 n₀) (𝓝 (rmsRow 0 n₀)) := h1
  rwa [rmsRow_eq_self_sph hn₀] at h2

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- Helper: `h = ρ N(h)` row by row. -/
private theorem sc_rho_sph {h : Matrix T d ℝ} (hh : ∀ t, h t ≠ 0) :
    sc_sph (fun t => rho_sph (h t)) (rmsNorm 0 h) = h :=
  Matrix.ext fun t i => congrFun (rho_smul_rmsRow_sph (hh t)) i

variable {B : Arch T d L} (hχ : B.χ = chi0 true)
  (hf : ∀ ℓ, AnalyticOnNhd ℝ (B.f ℓ) Set.univ) (θ' : Params B (Fin 0) dOut)

include hχ hf

omit [DecidableEq T] in
/-- Helper: where the kernel of `𝐃𝓑(h)` lies in `Rad(h)`, the derivative at the normalized words is
injective on the directions that are orthogonal to the words. -/
private theorem inj_sph {h : Matrix T d ℝ} (hh : ∀ t, h t ≠ 0)
    (hN : NonzeroFrom B θ' 0 (rmsNorm 0 h))
    (hker : ∀ u : Matrix T d ℝ,
      fderiv ℝ (fun h' : Matrix T d ℝ => suffix B 0 θ' 0 h') h u = 0 → Rad0 true h u)
    {δ : T → d → ℝ} (h1 : dJ_sph B θ' 0 (rmsNorm 0 h) 0 (Matrix.of δ) = 0)
    (h2 : ∀ t, δ t ⬝ᵥ rmsRow 0 (h t) = 0) : δ = 0 := by
  have hc : Adm_sph true fun t => rho_sph (h t) :=
    ⟨fun t => rho_pos_sph (hh t), fun h0 => by cases h0⟩
  have e1 := dJ_sc_sph hχ hf θ' 0 hN hc 0 (Matrix.of δ)
  have e2 := nonzeroFrom_sc_sph hχ θ' hc 0 hN
  rw [sc_rho_sph hh] at e1 e2
  rw [h1, ← fderiv_suffix_eq_sph hχ hf θ' 0 e2] at e1
  funext t
  obtain ⟨a, ha, -⟩ := hker _ e1 t
  have ha' : rho_sph (h t) • δ t = a • h t := ha
  -- `δ_t` is a multiple of `h_t` and orthogonal to it
  have hr := rho_pos_sph (hh t)
  have h5 : δ t ⬝ᵥ h t = 0 := by
    have h6 := h2 t
    rw [rmsRow_eq_sph, dotProduct_smul, smul_eq_mul] at h6
    exact (mul_eq_zero.1 h6).resolve_left (inv_ne_zero hr.ne')
  have h3 : (a • h t) ⬝ᵥ h t = 0 := by
    rw [← ha', smul_dotProduct, h5, smul_zero]
  have h4 : a = 0 := by
    rw [smul_dotProduct, smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_right fun h0 => hh t (dotProduct_self_eq_zero.1 h0)
  rw [h4, zero_smul] at ha'
  exact (smul_eq_zero.1 ha').resolve_left hr.ne'

omit hχ hf in
/-- Helper: the change of the row `w` of `h_1`, homogeneous of degree one. -/
private noncomputable def gam_sph (ν : (d → ℝ) → d → ℝ) (C : Matrix d d ℝ) (w : d → ℝ) : d → ℝ :=
  rho_sph w • (ν (rmsRow 0 w) + rmsRow 0 w ᵥ* C)

omit hχ hf [DecidableEq d] in
private theorem gam_smul_sph (ν : (d → ℝ) → d → ℝ) (C : Matrix d d ℝ) {c : ℝ} (hc : 0 < c)
    (w : d → ℝ) :
    gam_sph ν C (c • w) = c • gam_sph ν C w := by
  unfold gam_sph
  rw [rho_smul_sph hc, rmsRow_zero_smul_sph hc, mul_smul]

omit hχ hf [DecidableEq d] in
private theorem gam_sphere_sph [Nonempty d] (ν : (d → ℝ) → d → ℝ) (C : Matrix d d ℝ) {w : d → ℝ}
    (hw : w ⬝ᵥ w = (Fintype.card d : ℝ)) : gam_sph ν C w = ν w + w ᵥ* C := by
  unfold gam_sph
  rw [rho_eq_one_sph hw, rmsRow_eq_self_sph hw, one_smul]

omit hχ hf [DecidableEq d] in
private theorem analyticAt_gam_sph {ν : (d → ℝ) → d → ℝ} {C : Matrix d d ℝ} {w : d → ℝ} (hw : w ≠ 0)
    (hν : AnalyticAt ℝ ν (rmsRow 0 w)) : AnalyticAt ℝ (gam_sph ν C) w := by
  have h1 := analyticAt_rmsRow_sph (analyticAt_id (𝕜 := ℝ) (z := w)) hw
  have h2 : AnalyticAt ℝ (fun w : d → ℝ => ν (rmsRow 0 w)) w :=
    hν.comp (f := fun w : d → ℝ => rmsRow 0 w) h1
  exact (analyticAt_rho_sph (analyticAt_id (𝕜 := ℝ) (z := w)) hw).smul
    (h2.add (analyticAt_vecMul_sph h1 C))

omit [DecidableEq T] in
/-- Helper: **the identity where every token attends to itself only,** extended from the sphere by
homogeneity. -/
private theorem flat_near_sph [Nonempty d] {𝒢 : Set (Matrix T d ℝ)} (h𝒢 : IsOpen 𝒢)
    (h𝒢0 : ∀ h ∈ 𝒢, NonzeroFrom B θ' 0 h) {n₀ : d → ℝ} (hn₀ : n₀ ⬝ᵥ n₀ = (Fintype.card d : ℝ))
    (hn𝒢 : rowsEq T n₀ ∈ 𝒢) {U : Set (d → ℝ)} (hU : U ∈ 𝓝 n₀) {η : Params B (Fin 0) dOut}
    {ν : (d → ℝ) → d → ℝ} {C : Matrix d d ℝ}
    (heq : ∀ n : T → d → ℝ, (∀ t, n t ∈ U) → (∀ t, n t ⬝ᵥ n t = (Fintype.card d : ℝ)) →
      Matrix.of n ∈ 𝒢 ∧
        dJ_sph B θ' 0 (Matrix.of n) η (Matrix.of fun t => ν (n t) + n t ᵥ* C) = 0) :
    ∃ U₁ ∈ 𝓝 n₀, ∀ h : Matrix T d ℝ, (∀ t, h t ∈ U₁) → h ∈ 𝒢 ∧
      dJ_sph B θ' 0 h η (Matrix.of fun t => gam_sph ν C (h t)) = 0 := by
  obtain ⟨U₂, hU₂, h2⟩ := exists_rows_sph (h𝒢.mem_nhds hn𝒢)
  have h3 : ∀ᶠ w in 𝓝 n₀, w ≠ 0 := eventually_ne_nhds (ne_zero_of_sphere_sph hn₀)
  refine ⟨U₂ ∩ {w | w ≠ 0 ∧ rmsRow 0 w ∈ U}, inter_mem hU₂
    (h3.and ((rmsRow_tendsto_sph hn₀).eventually_mem hU)), fun h hh => ?_⟩
  have hh0 : ∀ t, h t ≠ 0 := fun t => (hh t).2.1
  refine ⟨h2 h fun t => (hh t).1, ?_⟩
  obtain ⟨h4, h5⟩ := heq (fun t => rmsRow 0 (h t)) (fun t => (hh t).2.2)
    fun t => rmsRow_dot_self_sph (hh0 t)
  have hc : Adm_sph true fun t => rho_sph (h t) :=
    ⟨fun t => rho_pos_sph (hh0 t), fun h0 => by cases h0⟩
  have e1 := dJ_sc_sph hχ hf θ' 0 (h𝒢0 _ h4) hc η
    (Matrix.of fun t => ν (rmsRow 0 (h t)) + rmsRow 0 (h t) ᵥ* C)
  have e2 : sc_sph (fun t => rho_sph (h t)) (Matrix.of fun t => rmsRow 0 (h t)) = h :=
    sc_rho_sph hh0
  rw [e2, h5] at e1
  exact e1

omit [DecidableEq T] in
/-- Helper: **from a direction at the rows near `n₀` to `FlatAt` at the row `v`,** by analyticity
on a connected set of hidden states. -/
private theorem flatAt_of_near_sph {𝒢 : Set (Matrix T d ℝ)} (h𝒢 : IsOpen 𝒢)
    (h𝒢c : IsPreconnected 𝒢) (h𝒢0 : ∀ h ∈ 𝒢, NonzeroFrom B θ' 0 h) {n₀ v : d → ℝ}
    (hn𝒢 : rowsEq T n₀ ∈ 𝒢) (hv𝒢 : rowsEq T v ∈ 𝒢) {η : Params B (Fin 0) dOut}
    {γ : (d → ℝ) → d → ℝ} {Z : Matrix d d ℝ} {U₁ : Set (d → ℝ)} (hU₁ : U₁ ∈ 𝓝 n₀)
    (h1 : ∀ h : Matrix T d ℝ, (∀ t, h t ∈ U₁) → h ∈ 𝒢 ∧
      dJ_sph B θ' 0 h η (Matrix.of fun t => γ (h t)) = 0)
    (hZ : ∀ᶠ w in 𝓝 n₀, ∃ a : ℝ, γ w = w ᵥ* Z + a • w) :
    (Z, η) ∈ FlatAt B θ' 0 (rowsEq T v) := by
  -- the identity with `h Z` near the matrix with the rows `n₀`
  have h2 : ∀ᶠ h : Matrix T d ℝ in 𝓝 (rowsEq T n₀), ∀ t, h t ∈ U₁ ∩ {w | ∃ a : ℝ,
      γ w = w ᵥ* Z + a • w} := by
    refine eventually_all.2 fun t => ?_
    exact (continuous_apply (A := fun _ : T => d → ℝ) t).continuousAt.eventually_mem
      (inter_mem hU₁ hZ)
  have h3 : (fun h : Matrix T d ℝ => dJ_sph B θ' 0 h η (h * Z)) =ᶠ[𝓝 (rowsEq T n₀)] 0 := by
    filter_upwards [h2] with h hh
    obtain ⟨h4, h5⟩ := h1 h fun t => (hh t).1
    choose a ha using fun t => (hh t).2
    have h6 : (Matrix.of fun t => γ (h t) : Matrix T d ℝ)
        = h * Z + Matrix.of fun t => a t • h t := Matrix.ext fun t i => congrFun (ha t) i
    have h7 : dJ_sph B θ' 0 h 0 (Matrix.of fun t => a t • h t) = 0 :=
      dJ_rad_sph hχ hf θ' 0 (h𝒢0 h h4) fun t => ⟨a t, rfl, fun h0 => by cases h0⟩
    have h8 := dJ_add_sph B θ' 0 h η 0 (h * Z) (Matrix.of fun t => a t • h t)
    rw [add_zero, ← h6, h5, h7, add_zero] at h8
    exact h8.symm
  have h4 : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => dJ_sph B θ' 0 h η (h * Z)) 𝒢 := by
    intro h hh
    have h5 : AnalyticAt ℝ (fun h : Matrix T d ℝ => h) h := analyticAt_id
    exact analyticAt_dJ_sph hχ hf θ' 0 (h𝒢0 h hh) h5 analyticAt_const
      (analyticAt_matrix_mul_sph h5 analyticAt_const)
  have h5 := h4.eqOn_zero_of_preconnected_of_eventuallyEq_zero h𝒢c hn𝒢 h3
  refine ⟨Subsingleton.elim _ _, fun ℓ hℓ => absurd hℓ (Fin.not_lt_zero _), ?_⟩
  filter_upwards [h𝒢.mem_nhds hv𝒢] with h hh
  rw [flatLHS_eq_sph hχ hf θ' 0 (h𝒢0 h hh)]
  exact h5 hh

end Direction

/-! ### Contexts in which one token attends to one other token -/

section Pair

section Rows

variable {d H dh : Type*} [Fintype d] [DecidableEq d] [Fintype H] [DecidableEq H]

/-- Helper: the row `n + ∑_i ω_i (n' - n) P_i` of `h_1`. -/
private def mix_sph (e : d ≃ H × dh) (n n' : d → ℝ) (ω : H → ℝ) : d → ℝ :=
  n + ∑ i, ω i • ((n' - n) ᵥ* blockProj e i)

/-- Helper: the part of `D` that is orthogonal to `m`. -/
private noncomputable def perp_sph (m D : d → ℝ) : d → ℝ := D - ((D ⬝ᵥ m) / (m ⬝ᵥ m)) • m

omit [DecidableEq d] in
private theorem perp_dot_sph {m : d → ℝ} (hm : m ≠ 0) (D : d → ℝ) : perp_sph m D ⬝ᵥ m = 0 := by
  have h : m ⬝ᵥ m ≠ 0 := fun h => hm (dotProduct_self_eq_zero.1 h)
  rw [perp_sph, sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ h, sub_self]

private theorem mix_self_sph (e : d ≃ H × dh) (n : d → ℝ) (ω : H → ℝ) : mix_sph e n n ω = n := by
  simp [mix_sph]

private theorem mix_zero_sph (e : d ≃ H × dh) (n n' : d → ℝ) : mix_sph e n n' 0 = n := by
  simp [mix_sph]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

private theorem analyticAt_mix_sph (e : d ≃ H × dh) {n n' : X → d → ℝ} {ω : X → H → ℝ}
    (hn : AnalyticAt ℝ n x) (hn' : AnalyticAt ℝ n' x) (hω : AnalyticAt ℝ ω x) :
    AnalyticAt ℝ (fun x => mix_sph e (n x) (n' x) (ω x)) x :=
  hn.add (Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticAt_pi_iff.1 hω i).smul (analyticAt_vecMul_sph (hn'.sub hn) _))

omit [DecidableEq d] in
private theorem analyticAt_perp_sph {m D : X → d → ℝ} (hm : AnalyticAt ℝ m x)
    (hD : AnalyticAt ℝ D x)
    (h0 : m x ≠ 0) : AnalyticAt ℝ (fun x => perp_sph (m x) (D x)) x := by
  have h : m x ⬝ᵥ m x ≠ 0 := fun h => h0 (dotProduct_self_eq_zero.1 h)
  exact hD.sub (((analyticAt_dot_sph hD hm).fun_div (analyticAt_dot_sph hm hm) h).smul hm)

omit [DecidableEq d] in
private theorem analyticAt_scoreChange_sph (Γ Γd Γ0 Γd0 : Matrix d d ℝ) {n n' y y' : X → d → ℝ}
    (hn : AnalyticAt ℝ n x) (hn' : AnalyticAt ℝ n' x) (hy : AnalyticAt ℝ y x)
    (hy' : AnalyticAt ℝ y' x) :
    AnalyticAt ℝ (fun x => scoreChange Γ Γd Γ0 Γd0 (n x) (n' x) (y x) (y' x)) x :=
  (((analyticAt_dot_sph (analyticAt_vecMul_sph hy Γ) hn').add
    (analyticAt_dot_sph (analyticAt_vecMul_sph hn Γ) hy')).add
    (analyticAt_dot_sph (analyticAt_vecMul_sph hn Γd) hn')).sub
  (((analyticAt_dot_sph (analyticAt_vecMul_sph hy Γ0) hn).add
    (analyticAt_dot_sph (analyticAt_vecMul_sph hn Γ0) hy)).add
    (analyticAt_dot_sph (analyticAt_vecMul_sph hn Γd0) hn))

omit [DecidableEq d] [DecidableEq H] in
private theorem analyticAt_headsChange_sph (P Cd Γ Γd Γ0 Γd0 : H → Matrix d d ℝ) {ω : X → H → ℝ}
    {n n' y y' : X → d → ℝ} (hω : AnalyticAt ℝ ω x)
    (hn : AnalyticAt ℝ n x) (hn' : AnalyticAt ℝ n' x) (hy : AnalyticAt ℝ y x)
    (hy' : AnalyticAt ℝ y' x) :
    AnalyticAt ℝ (fun x =>
      headsChange P Cd Γ Γd Γ0 Γd0 (ω x) (n x) (n' x) (y x) (y' x)) x := by
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have h1 := analyticAt_pi_iff.1 hω i
  have h2 := analyticAt_scoreChange_sph (Γ i) (Γd i) (Γ0 i) (Γd0 i) hn hn' hy hy'
  exact (h1.smul ((analyticAt_vecMul_sph (hy'.sub hy) _).add
    (analyticAt_vecMul_sph (hn'.sub hn) _))).add
    (((h1.fun_mul (analyticAt_const.fun_sub h1)).fun_mul h2).smul
      (analyticAt_vecMul_sph (hn'.sub hn) _))

end Rows

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut]
variable {A : Arch T d (L + 1)} {sees : T → T → Prop} [DecidableRel sees]
  {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}
variable (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh) (Q Km : H → Matrix d dh ℝ)

/-- Helper: the change of the row of token `t` minus its value from `γ`, when `t` gives the weights
`ω` to `s`. -/
private noncomputable def dif_sph (p : Dirs_sph A dOut) (t s : T) (ν : (d → ℝ) → d → ℝ)
    (n n' : d → ℝ)
    (ω : H → ℝ) : d → ℝ :=
  ν n + n ᵥ* ∑ i, Cd_sph e (p.1.submatrix id hb.er.symm) (p.2.1.submatrix hb.ew.symm id) i
    + headsChange (blockProj e)
      (Cd_sph e (p.1.submatrix id hb.er.symm) (p.2.1.submatrix hb.ew.symm id))
      (fun i => kernelProd K (Q i) (Km i) t s)
      (fun i => Gd_sph K Q Km (p.1.submatrix id hb.er.symm) i t s)
      (fun i => kernelProd K (Q i) (Km i) t t)
      (fun i => Gd_sph K Q Km (p.1.submatrix id hb.er.symm) i t t) ω n n' (ν n) (ν n')
    - gam_sph ν (∑ i, Cd_sph e (p.1.submatrix id hb.er.symm)
      (p.2.1.submatrix hb.ew.symm id) i) (mix_sph e n n' ω)

variable (hχ : A.tail.χ = chi0 true) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.tail.f ℓ) Set.univ)
  (θ' : Params A.tail (Fin 0) dOut)

include hχ hf

/-- Helper: the identity for one context, seen by the words `w` with the same normalized rows. -/
private theorem pair_point_sph [Nonempty d] {t s : T} (hts : t ≠ s) (hs : sees t s)
    {𝒢 : Set (Matrix T d ℝ)} (h𝒢0 : ∀ h ∈ 𝒢, NonzeroFrom A.tail θ' 0 h) {p : Dirs_sph A dOut}
    {ν : (d → ℝ) → d → ℝ} {n : T → d → ℝ} (hn : ∀ t, n t ⬝ᵥ n t = (Fintype.card d : ℝ))
    {ω : H → ℝ}
    (heq : out_sph sees e (Matrix.of n) (pairWeight sees t s ω) ∈ 𝒢 ∧
      dJ_sph A.tail θ' 0 (out_sph sees e (Matrix.of n) (pairWeight sees t s ω)) p.2.2
        (firstDir hb e Q Km 1 (Matrix.of n, pairWeight sees t s ω)
          (Matrix.of fun t => ν (n t), p.1, p.2.1)) = 0)
    {h₁ : Matrix T d ℝ}
    (hh₁ : h₁ = Matrix.of fun t' => if t' = t then mix_sph e (n t) (n s) ω else n t')
    (hm : mix_sph e (n t) (n s) ω ≠ 0)
    (hflat : dJ_sph A.tail θ' 0 h₁ p.2.2 (Matrix.of fun t => gam_sph ν (∑ i, Cd_sph e
      (p.1.submatrix id hb.er.symm) (p.2.1.submatrix hb.ew.symm id) i) (h₁ t)) = 0)
    {g₁ : ℝ} {w : T → d → ℝ} (hw : ∀ t', rmsRow 0 (w t') = rmsRow 0 (h₁ t'))
    (hga : ∀ δ : T → d → ℝ, (∀ t', δ t' ⬝ᵥ rmsRow 0 (w t') = 0) →
      dJ_sph A.tail θ' 0 (rmsNorm 0 (Matrix.of w)) 0 (Matrix.of δ) = 0 → g₁ • δ t = 0) :
    g₁ • perp_sph (mix_sph e (n t) (n s) ω)
      (dif_sph hb e Q Km p t s ν (n t) (n s) ω) = 0 := by
  -- the output of the block is `h₁`
  have hout : out_sph sees e (Matrix.of n) (pairWeight sees t s ω) = h₁ := by
    have h := headsOut_pair (sees := sees) (sum_blockProj e) hts hs ω (Matrix.of n)
    rw [hh₁]
    refine Matrix.ext fun t' j => congrFun ?_ j
    show _ = if t' = t then _ else _
    by_cases ht : t' = t
    · subst ht
      rw [ite_eq_left rfl]
      exact h.1
    · rw [ite_eq_right ht]
      exact h.2 t' ht
  rw [hout] at heq
  obtain ⟨h1, h2⟩ := heq
  have ht₁ : h₁ t = mix_sph e (n t) (n s) ω := by
    rw [hh₁]
    show (if t = t then _ else _) = _
    rw [ite_eq_left rfl]
  have ht₂ : ∀ t', t' ≠ t → h₁ t' = n t' := fun t' ht => by
    rw [hh₁]
    show (if t' = t then _ else _) = _
    rw [ite_eq_right ht]
  have hh0 : ∀ t', h₁ t' ≠ 0 := (h𝒢0 h₁ h1).rows_sph
  -- the difference of the two identities lives in row `t`
  set D := dif_sph hb e Q Km p t s ν (n t) (n s) ω with hD
  set m := mix_sph e (n t) (n s) ω with hmdef
  have h3 := firstDir_pair_sph hb e Q Km hts hs ω (Matrix.of n) (Matrix.of fun t => ν (n t))
    p.1 p.2.1
  have h4 : firstDir hb e Q Km 1 (Matrix.of n, pairWeight sees t s ω)
      (Matrix.of fun t => ν (n t), p.1, p.2.1)
      = (Matrix.of fun t => gam_sph ν (∑ i, Cd_sph e
          (p.1.submatrix id hb.er.symm) (p.2.1.submatrix hb.ew.symm id) i) (h₁ t))
        + ((Matrix.of fun t' => if t' = t then perp_sph m D else 0)
          + Matrix.of fun t' => (if t' = t then (D ⬝ᵥ m) / (m ⬝ᵥ m) else 0) • h₁ t') := by
    refine Matrix.ext fun t' j => congrFun ?_ j
    show _ = gam_sph ν _ (h₁ t') + ((if t' = t then perp_sph m D else 0)
      + (if t' = t then (D ⬝ᵥ m) / (m ⬝ᵥ m) else 0) • h₁ t')
    by_cases ht : t' = t
    · subst ht
      rw [ite_eq_left rfl, ite_eq_left rfl, ht₁, perp_sph, sub_add_cancel, hD, dif_sph,
        add_sub_cancel]
      exact h3.1
    · rw [ite_eq_right ht, ite_eq_right ht, zero_smul, add_zero, add_zero, ht₂ t' ht,
        gam_sphere_sph _ _ (hn t')]
      exact h3.2 t' ht
  have hadd : ∀ (η : Params A.tail (Fin 0) dOut) (u u' : Matrix T d ℝ),
      dJ_sph A.tail θ' 0 h₁ η (u + u')
        = dJ_sph A.tail θ' 0 h₁ η u + dJ_sph A.tail θ' 0 h₁ 0 u' := fun η u u' => by
    rw [← dJ_add_sph, add_zero]
  rw [h4, hadd, hadd, hflat, zero_add, dJ_rad_sph hχ hf θ' 0 (h𝒢0 h₁ h1) (u := Matrix.of fun t' =>
    (if t' = t then (D ⬝ᵥ m) / (m ⬝ᵥ m) else 0) • h₁ t')
    (fun t' => ⟨_, rfl, fun h0 => by cases h0⟩), add_zero] at h2
  -- the same at the normalized words
  have hc : Adm_sph true fun t => (rho_sph (h₁ t))⁻¹ :=
    ⟨fun t => inv_pos.2 (rho_pos_sph (hh0 t)), fun h0 => by cases h0⟩
  have h5 := dJ_sc_sph hχ hf θ' 0 (h𝒢0 h₁ h1) hc 0
    (Matrix.of fun t' => if t' = t then perp_sph m D else 0)
  have h6 : sc_sph (fun t => (rho_sph (h₁ t))⁻¹) h₁ = rmsNorm 0 (Matrix.of w) :=
    Matrix.ext fun t' j => (congrFun (hw t') j).symm
  rw [h6, h2] at h5
  have h7 := hga (fun t' => (rho_sph (h₁ t'))⁻¹ • if t' = t then perp_sph m D else 0)
    (fun t' => ?_) h5
  · simp only [ite_true] at h7
    rw [smul_comm] at h7
    exact (smul_eq_zero.1 h7).resolve_left (inv_ne_zero (rho_pos_sph (hh0 t)).ne')
  · by_cases ht : t' = t
    · subst ht
      rw [ite_eq_left rfl, hw, ht₁, rmsRow_eq_sph, smul_dotProduct, dotProduct_smul,
        perp_dot_sph hm, smul_zero, smul_zero]
    · rw [ite_eq_right ht, smul_zero, zero_dotProduct]

/-- Helper: **the hypothesis of `core_sphere`,** for the contexts in which token `t` attends to
itself and to `s` and the others to themselves only. -/
private theorem pair_identity_sph [Nonempty d] {t s : T} (hts : t ≠ s) (hs : sees t s)
    {𝒢 : Set (Matrix T d ℝ)} (h𝒢0 : ∀ h ∈ 𝒢, NonzeroFrom A.tail θ' 0 h)
    {n₀ : d → ℝ} (hn₀ : n₀ ⬝ᵥ n₀ = (Fintype.card d : ℝ)) {U : Set (d → ℝ)} (hU : U ∈ 𝓝 n₀)
    {p : Dirs_sph A dOut} {ν : (d → ℝ) → d → ℝ} (hν : AnalyticAt ℝ ν n₀)
    (heq : ∀ n : T → d → ℝ, (∀ t, n t ∈ U) → (∀ t, n t ⬝ᵥ n t = (Fintype.card d : ℝ)) →
      ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2, out_sph sees e (Matrix.of n) y ∈ 𝒢 ∧
        dJ_sph A.tail θ' 0 (out_sph sees e (Matrix.of n) y) p.2.2
          (firstDir hb e Q Km 1 (Matrix.of n, y) (Matrix.of fun t => ν (n t), p.1, p.2.1)) = 0)
    (hflat : ∀ h : Matrix T d ℝ, (∀ t, h t ∈ U) → h ∈ 𝒢 ∧
      dJ_sph A.tail θ' 0 h p.2.2 (Matrix.of fun t => gam_sph ν (∑ i, Cd_sph e
        (p.1.submatrix id hb.er.symm) (p.2.1.submatrix hb.ew.symm id) i) (h t)) = 0)
    {g₁ : (T → d → ℝ) → ℝ}
    (hga : ∀ w : T → d → ℝ, (∀ t, w t ∈ U) → ∀ δ : T → d → ℝ,
      (∀ t', δ t' ⬝ᵥ rmsRow 0 (w t') = 0) →
      dJ_sph A.tail θ' 0 (rmsNorm 0 (Matrix.of w)) 0 (Matrix.of δ) = 0 → g₁ w • δ t = 0)
    (hgb : ∀ w : T → d → ℝ, (∀ t, w t ∈ U) → ContinuousAt g₁ w)
    (hgc : ∀ O ∈ 𝓝 n₀, ∃ q : T → d → ℝ, (∀ t, q t ∈ O) ∧ g₁ q ≠ 0) :
    ∀ᶠ x : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀), x.1 ⬝ᵥ x.1 = (Fintype.card d : ℝ) →
      x.2 ⬝ᵥ x.2 = (Fintype.card d : ℝ) → ∀ ω : H → ℝ, (∀ i, ω i ∈ Set.Icc 0 1) → ∃ a : ℝ,
        dif_sph hb e Q Km p t s ν x.1 x.2 ω = a • mix_sph e x.1 x.2 ω := by
  have hn0 := ne_zero_of_sphere_sph hn₀
  have hN := rmsRow_tendsto_sph hn₀
  -- the rows near `n₀` at which everything is defined
  let U₃ : Set (d → ℝ) := U ∩ {w | w ≠ 0 ∧ AnalyticAt ℝ ν w}
  have hU₃ : U₃ ∈ 𝓝 n₀ :=
    inter_mem hU ((eventually_ne_nhds hn0).and hν.eventually_analyticAt)
  let U₄ : Set (d → ℝ) := U₃ ∩ {w | rmsRow 0 w ∈ U₃}
  have hU₄ : U₄ ∈ 𝓝 n₀ := inter_mem hU₃ (hN.eventually_mem hU₃)
  -- the row of `h₁`, as a function of `x = ((p₁, p₂), ω)`
  let m : ((d → ℝ) × (d → ℝ)) × (H → ℝ) → d → ℝ := fun x =>
    mix_sph e (rmsRow 0 x.1.1) (rmsRow 0 x.1.2) x.2
  have hma : ∀ x : ((d → ℝ) × (d → ℝ)) × (H → ℝ), x.1.1 ≠ 0 → x.1.2 ≠ 0 →
      AnalyticAt ℝ (fun x : ((d → ℝ) × (d → ℝ)) × (H → ℝ) => rmsRow 0 x.1.1) x ∧
      AnalyticAt ℝ (fun x : ((d → ℝ) × (d → ℝ)) × (H → ℝ) => rmsRow 0 x.1.2) x ∧
      AnalyticAt ℝ m x ∧
      AnalyticAt ℝ (fun x : ((d → ℝ) × (d → ℝ)) × (H → ℝ) => rho_sph x.1.1 • m x) x := by
    intro x h1 h2
    have a1 : AnalyticAt ℝ (fun x : ((d → ℝ) × (d → ℝ)) × (H → ℝ) => x.1.1) x :=
      analyticAt_fst.comp analyticAt_fst
    have a2 : AnalyticAt ℝ (fun x : ((d → ℝ) × (d → ℝ)) × (H → ℝ) => x.1.2) x :=
      analyticAt_snd.comp analyticAt_fst
    have a3 := analyticAt_rmsRow_sph a1 h1
    have a4 := analyticAt_rmsRow_sph a2 h2
    have a5 : AnalyticAt ℝ m x := analyticAt_mix_sph e a3 a4 analyticAt_snd
    exact ⟨a3, a4, a5, (analyticAt_rho_sph a1 h1).smul a5⟩
  -- a neighbourhood of `(n₀, n₀)` that works for all `ω` in the ball
  have h1 : ∀ᶠ z : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀), ∀ ω ∈ Metric.closedBall (0 : H → ℝ) 2,
      m (z, ω) ∈ U₄ ∧ rho_sph z.1 • m (z, ω) ∈ U₃ := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun ω _ => ?_
    obtain ⟨-, -, a5, a6⟩ := hma ((n₀, n₀), ω) hn0 hn0
    have e1 : m ((n₀, n₀), ω) = n₀ := by
      show mix_sph e (rmsRow 0 n₀) (rmsRow 0 n₀) ω = n₀
      rw [mix_self_sph, rmsRow_eq_self_sph hn₀]
    have c1 := a5.continuousAt.eventually_mem (s := U₄) (by rw [e1]; exact hU₄)
    have c2 := a6.continuousAt.eventually_mem (s := U₃) (by
      show U₃ ∈ 𝓝 (rho_sph n₀ • m ((n₀, n₀), ω))
      rw [e1, rho_eq_one_sph hn₀, one_smul]; exact hU₃)
    exact c1.and c2
  have h2 : ∀ᶠ z : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀), z.1 ∈ U₄ ∧ z.2 ∈ U₄ :=
    (continuous_fst.continuousAt.eventually_mem hU₄).and
      (continuous_snd.continuousAt.eventually_mem hU₄)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  -- the domain of `x`
  let 𝒳 : Set (((d → ℝ) × (d → ℝ)) × (H → ℝ)) :=
    Metric.ball (n₀, n₀) ε ×ˢ Metric.ball (0 : H → ℝ) 2
  have h𝒳o : IsOpen 𝒳 := Metric.isOpen_ball.prod Metric.isOpen_ball
  have h𝒳c : IsPreconnected 𝒳 :=
    ((convex_ball (n₀, n₀) ε).prod (convex_ball (0 : H → ℝ) 2)).isPreconnected
  have h𝒳 : ∀ x ∈ 𝒳, m x ∈ U₄ ∧ rho_sph x.1.1 • m x ∈ U₃ ∧ x.1.1 ∈ U₄ ∧ x.1.2 ∈ U₄ := by
    intro x hx
    have h4 := h3 x.1 hx.1
    have h5 := h4.1 x.2 (Metric.ball_subset_closedBall hx.2)
    exact ⟨h5.1, h5.2, h4.2.1, h4.2.2⟩
  -- words `q` near `n₀` at which `g₁` is not zero
  obtain ⟨O, hO, hO2⟩ : ∃ O ∈ 𝓝 n₀, ∀ a ∈ O, ∀ b ∈ O, (a, b) ∈ Metric.ball (n₀, n₀) ε := by
    refine ⟨Metric.ball n₀ ε, Metric.ball_mem_nhds _ hε, fun a ha b hb => ?_⟩
    rw [← ball_prod_same]
    exact ⟨ha, hb⟩
  obtain ⟨q, hq, hq0⟩ := hgc (O ∩ U₄) (inter_mem hO hU₄)
  let w : ((d → ℝ) × (d → ℝ)) × (H → ℝ) → T → d → ℝ := fun x t' =>
    if t' = t then rho_sph x.1.1 • m x else if t' = s then x.1.2 else q t'
  let n : ((d → ℝ) × (d → ℝ)) × (H → ℝ) → T → d → ℝ := fun x t' =>
    if t' = t then rmsRow 0 x.1.1 else if t' = s then rmsRow 0 x.1.2 else rmsRow 0 (q t')
  have hwU : ∀ x ∈ 𝒳, ∀ t', w x t' ∈ U := by
    intro x hx t'
    obtain ⟨b1, b2, b3, b4⟩ := h𝒳 x hx
    show (if t' = t then _ else if t' = s then _ else _) ∈ U
    split_ifs
    · exact b2.1
    · exact b4.1.1
    · exact (hq t').2.1.1
  -- the identity at every `x`
  have h6 : ∀ x ∈ 𝒳, g₁ (w x) • perp_sph (m x)
      (dif_sph hb e Q Km p t s ν (rmsRow 0 x.1.1) (rmsRow 0 x.1.2) x.2) = 0 := by
    intro x hx
    obtain ⟨b1, b2, b3, b4⟩ := h𝒳 x hx
    have hnU : ∀ t', n x t' ∈ U₃ ∧ n x t' ⬝ᵥ n x t' = (Fintype.card d : ℝ) := by
      intro t'
      show (if t' = t then _ else if t' = s then _ else _) ∈ U₃ ∧
        (if t' = t then _ else if t' = s then _ else _) ⬝ᵥ
          (if t' = t then _ else if t' = s then _ else _) = _
      split_ifs
      · exact ⟨b3.2, rmsRow_dot_self_sph b3.1.2.1⟩
      · exact ⟨b4.2, rmsRow_dot_self_sph b4.1.2.1⟩
      · exact ⟨(hq t').2.2, rmsRow_dot_self_sph (hq t').2.1.2.1⟩
    have hnt : n x t = rmsRow 0 x.1.1 := ite_eq_left rfl
    have hns : n x s = rmsRow 0 x.1.2 := by
      show (if s = t then _ else if s = s then _ else _) = _
      rw [ite_eq_right hts.symm, ite_eq_left rfl]
    have hmx : mix_sph e (n x t) (n x s) x.2 = m x := by rw [hnt, hns]
    have h7 := pair_point_sph hb e Q Km hχ hf θ' hts hs h𝒢0 (p := p) (ν := ν) (n := n x)
      (fun t' => (hnU t').2) (ω := x.2)
      (heq (n x) (fun t' => (hnU t').1.1) (fun t' => (hnU t').2) _ (pairWeight_mem_sph t s hx.2))
      rfl (by rw [hmx]; exact b1.1.2.1)
      (hflat _ fun t' => by
        show (if t' = t then _ else _) ∈ U
        split_ifs
        · rw [hmx]; exact b1.1.1
        · exact (hnU t').1.1).2
      (g₁ := g₁ (w x)) (w := w x) (fun t' => ?_) (hga (w x) (hwU x hx))
    · rw [hmx, hnt, hns] at h7
      exact h7
    · show rmsRow 0 (if t' = t then _ else if t' = s then _ else _)
        = rmsRow 0 (if t' = t then _ else (if t' = t then _ else if t' = s then _ else _))
      by_cases c1 : t' = t
      · rw [ite_eq_left c1, ite_eq_left c1, hmx, rmsRow_zero_smul_sph (rho_pos_sph b3.1.2.1)]
      · rw [ite_eq_right c1, ite_eq_right c1, ite_eq_right c1]
        by_cases c2 : t' = s
        · rw [ite_eq_left c2, ite_eq_left c2, rmsRow_eq_self_sph (rmsRow_dot_self_sph b4.1.2.1)]
        · rw [ite_eq_right c2, ite_eq_right c2,
            rmsRow_eq_self_sph (rmsRow_dot_self_sph (hq t').2.1.2.1)]
  -- `x ↦ g₁(w x)` is continuous, and not zero at the words `q`
  have h8 : ContinuousOn (fun x => g₁ (w x)) 𝒳 := by
    intro x hx
    obtain ⟨b1, b2, b3, b4⟩ := h𝒳 x hx
    have h9 : ContinuousAt w x := by
      refine continuousAt_pi.2 fun t' => ?_
      show ContinuousAt (fun x : ((d → ℝ) × (d → ℝ)) × (H → ℝ) =>
        if t' = t then rho_sph x.1.1 • m x else if t' = s then x.1.2 else q t') x
      split_ifs
      · exact (hma x b3.1.2.1 b4.1.2.1).2.2.2.continuousAt
      · exact (continuous_snd.comp continuous_fst).continuousAt
      · exact continuousAt_const
    have h10 : ContinuousAt (fun x => g₁ (w x)) x :=
      ContinuousAt.comp (f := w) (hgb (w x) (hwU x hx)) h9
    exact h10.continuousWithinAt
  have hx₀ : ((q t, q s), (0 : H → ℝ)) ∈ 𝒳 :=
    ⟨hO2 _ (hq t).1 _ (hq s).1, Metric.mem_ball_self two_pos⟩
  have hwq : w ((q t, q s), 0) = q := by
    funext t'
    show (if t' = t then rho_sph (q t) • mix_sph e (rmsRow 0 (q t)) (rmsRow 0 (q s)) 0
      else if t' = s then q s else q t') = q t'
    split_ifs with c1 c2
    · rw [mix_zero_sph, rho_smul_rmsRow_sph (hq t).2.1.2.1, c1]
    · rw [c2]
    · rfl
  have h9 := eq_zero_of_smul_sph h𝒳o h𝒳c h8 (g := fun x => perp_sph (m x)
      (dif_sph hb e Q Km p t s ν (rmsRow 0 x.1.1) (rmsRow 0 x.1.2) x.2))
    (fun x hx => by
      obtain ⟨b1, b2, b3, b4⟩ := h𝒳 x hx
      obtain ⟨a3, a4, a5, a6⟩ := hma x b3.1.2.1 b4.1.2.1
      have a7 : AnalyticAt ℝ (fun x : ((d → ℝ) × (d → ℝ)) × (H → ℝ) => ν (rmsRow 0 x.1.1)) x :=
        b3.2.2.2.comp (f := fun x : ((d → ℝ) × (d → ℝ)) × (H → ℝ) => rmsRow 0 x.1.1) a3
      have a8 : AnalyticAt ℝ (fun x : ((d → ℝ) × (d → ℝ)) × (H → ℝ) => ν (rmsRow 0 x.1.2)) x :=
        b4.2.2.2.comp (f := fun x : ((d → ℝ) × (d → ℝ)) × (H → ℝ) => rmsRow 0 x.1.2) a4
      have a9 := (analyticAt_gam_sph (C := ∑ i, Cd_sph e (p.1.submatrix id hb.er.symm)
        (p.2.1.submatrix hb.ew.symm id) i) b1.1.2.1 b1.2.2.2).comp (f := m) a5
      refine analyticAt_perp_sph a5 ?_ b1.1.2.1
      exact ((a7.add (analyticAt_vecMul_sph a3 _)).add
        (analyticAt_headsChange_sph _ _ _ _ _ _ analyticAt_snd a3 a4 a7 a8)).sub a9)
    h6 hx₀ (by rw [hwq]; exact hq0)
  -- back to rows on the sphere
  filter_upwards [Metric.ball_mem_nhds (n₀, n₀) hε] with x hx hx1 hx2 ω hω
  have hω2 : ω ∈ Metric.ball (0 : H → ℝ) 2 := by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) one_lt_two
    rw [Real.norm_eq_abs, abs_of_nonneg (hω i).1]
    exact (hω i).2
  have h10 := h9 (x, ω) ⟨hx, hω2⟩
  have h11 : perp_sph (mix_sph e (rmsRow 0 x.1) (rmsRow 0 x.2) ω)
      (dif_sph hb e Q Km p t s ν (rmsRow 0 x.1) (rmsRow 0 x.2) ω) = 0 := h10
  rw [rmsRow_eq_self_sph hx1, rmsRow_eq_self_sph hx2] at h11
  exact ⟨_, sub_eq_zero.1 h11⟩

end Pair

/-! ### The count with free attention weights -/

/-- Helper: the value at a fixed vector of an analytic family of continuous linear maps. -/
private theorem analyticAt_clm_apply_sph {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → CLM_sph E F} {x : X} (hf : AnalyticAt ℝ f x) (p : E) :
    AnalyticAt ℝ (fun x => f x p) x :=
  ((ContinuousLinearMap.apply ℝ F p).analyticAt _).comp hf

section Count

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut]
variable {A : Arch T d (L + 1)} {sees : T → T → Prop} [DecidableRel sees]
  {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}
variable (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh) (Q Km : H → Matrix d dh ℝ)

/-- Helper: **what a direction of the weights is,** if it is compatible with directions of the words
in all contexts: a change of basis `A'` at the words, a flat direction `(Z, η)` of the network after
the first block, and a symmetry inside the heads. -/
private def Rel_sph (θ' : Params A.tail (Fin 0) dOut) (v : d → ℝ) (t : T) (σ : Bool → T)
    (p : Dirs_sph A dOut) : Prop :=
  ∃ A' Z : Matrix d d ℝ, A' ∈ antisymmetric d ∧ (Z, p.2.2) ∈ FlatAt A.tail θ' 0 (rowsEq T v) ∧
    (∀ i, Cd_sph e (p.1.submatrix id hb.er.symm) (p.2.1.submatrix hb.ew.symm id) i
      = blockProj e i * Z - A' * blockProj e i) ∧
    ∀ s i, Gd_sph K Q Km (p.1.submatrix id hb.er.symm) i t (σ s)
      = -(A' * kernelProd K (Q i) (Km i) t (σ s) + kernelProd K (Q i) (Km i) t (σ s) * A'ᵀ)

variable (hχ : A.tail.χ = chi0 true) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.tail.f ℓ) Set.univ)
  (θ' : Params A.tail (Fin 0) dOut)

include hχ hf

/-- Helper: **one direction,** when the direction `ν` of the words is analytic near `n₀`. -/
private theorem rel_of_near_sph (hd : 2 ≤ Fintype.card d) [Nonempty dh] {t : T} {σ : Bool → T}
    (hts : ∀ s, t ≠ σ s) (hs : ∀ s, sees t (σ s))
    {𝒢 : Set (Matrix T d ℝ)} (h𝒢 : IsOpen 𝒢) (h𝒢c : IsPreconnected 𝒢)
    (h𝒢0 : ∀ h ∈ 𝒢, NonzeroFrom A.tail θ' 0 h) {n₀ v : d → ℝ}
    (hn₀ : n₀ ⬝ᵥ n₀ = (Fintype.card d : ℝ)) (hn𝒢 : rowsEq T n₀ ∈ 𝒢) (hv𝒢 : rowsEq T v ∈ 𝒢)
    {U : Set (d → ℝ)} (hU : U ∈ 𝓝 n₀)
    {p : Dirs_sph A dOut} {ν : (d → ℝ) → d → ℝ} (hν : AnalyticAt ℝ ν n₀)
    (hν0 : ∀ n ∈ U, n ⬝ᵥ n = (Fintype.card d : ℝ) → ν n ⬝ᵥ n = 0)
    (heq : ∀ n : T → d → ℝ, (∀ t, n t ∈ U) → (∀ t, n t ⬝ᵥ n t = (Fintype.card d : ℝ)) →
      ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2, out_sph sees e (Matrix.of n) y ∈ 𝒢 ∧
        dJ_sph A.tail θ' 0 (out_sph sees e (Matrix.of n) y) p.2.2
          (firstDir hb e Q Km 1 (Matrix.of n, y) (Matrix.of fun t => ν (n t), p.1, p.2.1)) = 0)
    {g₁ : (T → d → ℝ) → ℝ}
    (hga : ∀ w : T → d → ℝ, (∀ t, w t ∈ U) → ∀ δ : T → d → ℝ,
      (∀ t', δ t' ⬝ᵥ rmsRow 0 (w t') = 0) →
      dJ_sph A.tail θ' 0 (rmsNorm 0 (Matrix.of w)) 0 (Matrix.of δ) = 0 → g₁ w • δ t = 0)
    (hgb : ∀ w : T → d → ℝ, (∀ t, w t ∈ U) → ContinuousAt g₁ w)
    (hgc : ∀ O ∈ 𝓝 n₀, ∃ q : T → d → ℝ, (∀ t, q t ∈ O) ∧ g₁ q ≠ 0) :
    Rel_sph hb e Q Km θ' v t σ p := by
  have hne : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the identity where every token attends to itself only
  obtain ⟨U₁, hU₁, hflat⟩ := flat_near_sph hχ hf θ' h𝒢 h𝒢0 hn₀ hn𝒢 hU (η := p.2.2) (ν := ν)
    (C := ∑ i, Cd_sph e (p.1.submatrix id hb.er.symm) (p.2.1.submatrix hb.ew.symm id) i)
    (fun n hn hn' => by
      obtain ⟨h1, h2⟩ := heq n hn hn' 0 (Metric.mem_ball_self two_pos)
      rw [out_zero_sph e (hts true) (hs true)] at h1 h2
      refine ⟨h1, ?_⟩
      have h3 : firstDir hb e Q Km 1 (Matrix.of n, 0) (Matrix.of fun t => ν (n t), p.1, p.2.1)
          = Matrix.of fun t => ν (n t) + n t ᵥ* ∑ i, Cd_sph e (p.1.submatrix id hb.er.symm)
            (p.2.1.submatrix hb.ew.symm id) i :=
        Matrix.ext fun t' j => congrFun (firstDir_zero_sph hb e Q Km (hts true) (hs true) _ _ _ _
          t') j
      rw [h3] at h2
      exact h2)
  -- the contexts of the two pairs
  have hU' : U ∩ U₁ ∈ 𝓝 n₀ := inter_mem hU hU₁
  have h1 := fun s => pair_identity_sph hb e Q Km hχ hf θ' (hts s) (hs s) h𝒢0 hn₀ hU' hν
    (fun n hn => heq n fun t => (hn t).1) (fun h hh => hflat h fun t => (hh t).2)
    (fun w hw => hga w fun t => (hw t).1) (fun w hw => hgb w fun t => (hw t).1) hgc
  obtain ⟨A', Z, hA', hνA, hγZ, hCd, hGd⟩ := core_sphere hd hn₀ (sum_blockProj e)
    (blockProj_mul_blockProj e) (blockProj_ne_zero e) hν
    (γ := gam_sph ν (∑ i, Cd_sph e (p.1.submatrix id hb.er.symm)
      (p.2.1.submatrix hb.ew.symm id) i))
    (analyticAt_gam_sph (ne_zero_of_sphere_sph hn₀) (by rw [rmsRow_eq_self_sph hn₀]; exact hν))
    (by filter_upwards [hU] with n hn hn' using hν0 n hn hn')
    (Eventually.of_forall fun w => by
      filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with c hc
      exact ⟨0, by rw [gam_smul_sph _ _ hc, zero_smul, add_zero]⟩)
    (Cd := Cd_sph e (p.1.submatrix id hb.er.symm) (p.2.1.submatrix hb.ew.symm id))
    (Γ := fun s i => kernelProd K (Q i) (Km i) t (σ s))
    (Γd := fun s i => Gd_sph K Q Km (p.1.submatrix id hb.er.symm) i t (σ s))
    (Γ0 := fun i => kernelProd K (Q i) (Km i) t t)
    (Γd0 := fun i => Gd_sph K Q Km (p.1.submatrix id hb.er.symm) i t t) true
    (by
      filter_upwards [eventually_all.2 h1] with x hx hx1 hx2 s ω hω
      obtain ⟨a, ha⟩ := hx s hx1 hx2 ω hω
      refine ⟨-a, ?_⟩
      have h2 := sub_eq_iff_eq_add'.1 ha
      rw [neg_smul, ← sub_eq_add_neg]
      exact (sub_eq_iff_eq_add.2 h2).symm)
  exact ⟨A', Z, hA', flatAt_of_near_sph hχ hf θ' h𝒢 h𝒢c h𝒢0 hn𝒢 hv𝒢 hU₁ hflat hγZ, hCd, hGd⟩

omit hχ hf [Fintype dOut] [DecidableEq T] [Fintype d] [DecidableEq d] in
private theorem Cd_zero_sph (i : H) : Cd_sph e ((0 : Matrix d (A.r 0) ℝ).submatrix id hb.er.symm)
    ((0 : Matrix (A.w 0) d ℝ).submatrix hb.ew.symm id) i = 0 := by
  have h1 : headPart (Sum.inr ∘ Sum.inr) ((0 : Matrix d (A.r 0) ℝ).submatrix id hb.er.symm) i
      = 0 := rfl
  have h2 : headOutPart ((0 : Matrix (A.w 0) d ℝ).submatrix hb.ew.symm id) i = 0 := rfl
  rw [Cd_sph, h1, h2, Matrix.zero_mul, Matrix.mul_zero, add_zero]

omit hχ hf [Fintype dOut] in
/-- Helper: the derivative of the block for `λ = 1` along directions of the words only, when every
token attends to itself only. -/
private theorem firstDir_words_sph {t s : T} (hts : t ≠ s) (hs : sees t s) (n : Matrix T d ℝ)
    (δ : T → d → ℝ) : firstDir hb e Q Km 1 (n, (0 : H → OffDiag sees → ℝ)) (Matrix.of δ,
      (0 : Matrix d (A.r 0) ℝ), (0 : Matrix (A.w 0) d ℝ)) = Matrix.of δ := by
  refine Matrix.ext fun t' j => congrFun ?_ j
  refine (firstDir_zero_sph hb e Q Km hts hs _ _ _ _ t').trans ?_
  have h5 : ∑ i, Cd_sph e ((0 : Matrix d (A.r 0) ℝ).submatrix id hb.er.symm)
      ((0 : Matrix (A.w 0) d ℝ).submatrix hb.ew.symm id) i = 0 :=
    Finset.sum_eq_zero fun i _ => Cd_zero_sph hb e i
  rw [h5, Matrix.vecMul_zero, add_zero]

/-- Helper: `M₀(u) y = y · N(u)`, the condition on the direction of one word. -/
private noncomputable def wordCond_sph (u : d → ℝ) : CLM_sph (d → ℝ) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => y ⬝ᵥ rmsRow 0 u
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => smul_dotProduct _ _ _ }

/-- Helper: **every solution of the conditions with free attention weights** is such a direction.
-/
private theorem rel_of_freeSol_sph (hd : 2 ≤ Fintype.card d) [Nonempty dh] {t : T} {σ : Bool → T}
    (hts : ∀ s, t ≠ σ s) (hs : ∀ s, sees t (σ s))
    {𝒢 : Set (Matrix T d ℝ)} (h𝒢 : IsOpen 𝒢) (h𝒢c : IsPreconnected 𝒢)
    (h𝒢0 : ∀ h ∈ 𝒢, NonzeroFrom A.tail θ' 0 h) {v : d → ℝ} (hv𝒢 : rowsEq T v ∈ 𝒢)
    {Ω : Set (d → ℝ)} (hΩc : Convex ℝ Ω) (hΩ0 : ∀ u ∈ Ω, u ≠ 0)
    (hΩ𝒢 : ∀ h : T → d → ℝ, (∀ t, h t ∈ Ω) →
      ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
        out_sph sees e (rmsNorm 0 (Matrix.of h)) y ∈ 𝒢)
    {N : ℤ → (T → d → ℝ) × (H → OffDiag sees → ℝ) →
      CLM_sph (Dirs_sph A dOut) (Matrix T dOut ℝ)}
    {M : ℤ → (T → d → ℝ) × (H → OffDiag sees → ℝ) → CLM_sph (T → d → ℝ) (Matrix T dOut ℝ)}
    (hNM : ∀ (h : T → d → ℝ) (y : H → OffDiag sees → ℝ) (p : Dirs_sph A dOut) (δ : T → d → ℝ),
      laurentSum {0, 1} N 1 (h, y) p + laurentSum {0, 1} M 1 (h, y) δ
        = dJ_sph A.tail θ' 0 (out_sph sees e (rmsNorm 0 (Matrix.of h)) y) p.2.2
          (firstDir hb e Q Km 1 (rmsNorm 0 (Matrix.of h), y) (Matrix.of δ, p.1, p.2.1)))
    -- the word at token `t` is determined by `p`
    {S' : Finset ℤ} {g : ℤ → (T → d → ℝ) × (H → OffDiag sees → ℝ) → ℝ}
    {E : ℤ → (T → d → ℝ) × (H → OffDiag sees → ℝ) → CLM_sph (Dirs_sph A dOut) (d → ℝ)}
    (hg : ∀ a ∈ S', AnalyticOnNhd ℝ (g a)
      {z | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2})
    (hE : ∀ a ∈ S', AnalyticOnNhd ℝ (E a)
      {z | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2})
    (helim : ∀ h : T → d → ℝ, (∀ t, h t ∈ Ω) → ∀ (p : Dirs_sph A dOut) (δ : T → d → ℝ),
      (∀ t, δ t ⬝ᵥ rmsRow 0 (h t) = 0) →
      laurentSum {0, 1} N 1 (h, 0) p + laurentSum {0, 1} M 1 (h, 0) δ = 0 →
      laurentSum S' g 1 (h, 0) • δ t = laurentSum S' E 1 (h, 0) p)
    (hg0 : ∃ h : T → d → ℝ, (∀ t, h t ∈ Ω) ∧ laurentSum S' g 1 (h, 0) ≠ 0)
    {Ω' : Set (d → ℝ)} (hsub : Ω' ⊆ Ω) (hΩ' : IsOpen Ω') (hΩ'0 : Ω'.Nonempty)
    {p : Dirs_sph A dOut}
    (hp : p ∈ freeSol {0, 1} N M (fun _ => (0 : CLM_sph (Dirs_sph A dOut) ℝ)) wordCond_sph 1 Ω'
      (Metric.ball (0 : H → OffDiag sees → ℝ) 2)) :
    Rel_sph hb e Q Km θ' v t σ p := by
  have hne : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have h0W : (0 : H → OffDiag sees → ℝ) ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 :=
    Metric.mem_ball_self two_pos
  -- the function `g₀(h) = g(1, h, 0)`
  let g₀ : (T → d → ℝ) → ℝ := fun h => laurentSum S' g 1 (h, 0)
  let E₀ : (T → d → ℝ) → d → ℝ := fun h => laurentSum S' E 1 (h, 0) p
  have hz : ∀ h : T → d → ℝ, AnalyticAt ℝ
      (fun h : T → d → ℝ => (h, (0 : H → OffDiag sees → ℝ))) h := fun h =>
    analyticAt_id.prod analyticAt_const
  have hg₀ : ∀ h : T → d → ℝ, (∀ t, h t ∈ Ω) → AnalyticAt ℝ g₀ h := by
    intro h hh
    refine Finset.analyticAt_fun_sum _ fun a ha => ?_
    exact (analyticAt_const (v := (1 : ℝ) ^ a)).smul ((hg a ha (h, 0) ⟨hh, h0W⟩).comp
      (f := fun h : T → d → ℝ => (h, (0 : H → OffDiag sees → ℝ))) (hz h))
  have hE₀ : ∀ h : T → d → ℝ, (∀ t, h t ∈ Ω) → AnalyticAt ℝ E₀ h := by
    intro h hh
    have h1 : AnalyticAt ℝ (fun h : T → d → ℝ => laurentSum S' E 1 (h, 0)) h := by
      refine Finset.analyticAt_fun_sum _ fun a ha => ?_
      exact (analyticAt_const (v := (1 : ℝ) ^ a)).smul ((hE a ha (h, 0) ⟨hh, h0W⟩).comp
        (f := fun h : T → d → ℝ => (h, (0 : H → OffDiag sees → ℝ))) (hz h))
    exact analyticAt_clm_apply_sph h1 p
  have hΩT : IsPreconnected {h : T → d → ℝ | ∀ t, h t ∈ Ω} := by
    have h1 : Convex ℝ {h : T → d → ℝ | ∀ t, h t ∈ Ω} := fun x hx y hy a b ha hb hab k =>
      hΩc (hx k) (hy k) ha hb hab
    exact h1.isPreconnected
  -- `g₀` does not vanish on a nonempty open set of words
  have hnz : ∀ O ⊆ Ω, IsOpen O → O.Nonempty → ∃ q : T → d → ℝ, (∀ t, q t ∈ O) ∧ g₀ q ≠ 0 := by
    intro O hO hOo hO0
    by_contra hcon
    push Not at hcon
    obtain ⟨o, ho⟩ := hO0
    obtain ⟨h, hh, hh0⟩ := hg0
    have h1 : g₀ =ᶠ[𝓝 fun _ => o] 0 := by
      have h2 : ∀ᶠ q : T → d → ℝ in 𝓝 (fun _ => o), ∀ t, q t ∈ O :=
        eventually_all.2 fun t =>
          (continuous_apply t).continuousAt.eventually_mem (hOo.mem_nhds ho)
      filter_upwards [h2] with q hq using hcon q hq
    exact hh0 (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (fun h hh => hg₀ h hh) hΩT (fun _ => hO ho) h1 hh)
  -- a word `u₀` near which the direction is determined
  obtain ⟨h₀, hh₀, hg₀0⟩ := hnz Ω' hsub hΩ' hΩ'0
  obtain ⟨δ, hδ1, hδ2⟩ := hp
  have hu₀ : h₀ t ≠ 0 := hΩ0 _ (hsub (hh₀ t))
  set ρ₀ := rho_sph (h₀ t) with hρ₀
  have hρ : 0 < ρ₀ := rho_pos_sph hu₀
  set n₀ := rmsRow 0 (h₀ t) with hn₀def
  have hρn : ρ₀ • n₀ = h₀ t := rho_smul_rmsRow_sph hu₀
  have hn₀ : n₀ ⬝ᵥ n₀ = (Fintype.card d : ℝ) := rmsRow_dot_self_sph hu₀
  let up : (d → ℝ) → T → d → ℝ := fun w => Function.update h₀ t (ρ₀ • w)
  have hup0 : up n₀ = h₀ := by
    show Function.update h₀ t (ρ₀ • n₀) = h₀
    rw [hρn, Function.update_eq_self]
  have hupa : ∀ w, AnalyticAt ℝ up w := by
    intro w
    refine AnalyticAt.pi fun t' => ?_
    by_cases ht : t' = t
    · subst ht
      have h1 : (fun w => up w t') = fun w : d → ℝ => ρ₀ • w := by
        funext w; exact Function.update_self _ _ _
      rw [h1]
      exact (ρ₀ • ContinuousLinearMap.id ℝ (d → ℝ)).analyticAt w
    · have h1 : (fun w => up w t') = fun _ : d → ℝ => h₀ t' := by
        funext w; exact Function.update_of_ne ht _ _
      rw [h1]
      exact analyticAt_const
  let ν : (d → ℝ) → d → ℝ := fun w => (g₀ (up w))⁻¹ • E₀ (up w)
  have hh₀Ω : ∀ t', up n₀ t' ∈ Ω := fun t' => by rw [hup0]; exact hsub (hh₀ t')
  have hgup : AnalyticAt ℝ (fun w => g₀ (up w)) n₀ := (hg₀ _ hh₀Ω).comp (f := up) (hupa n₀)
  have hν : AnalyticAt ℝ ν n₀ := by
    refine (hgup.inv ?_).smul ((hE₀ _ hh₀Ω).comp (f := up) (hupa n₀))
    rw [hup0]
    exact hg₀0
  -- the rows near `n₀`
  let U : Set (d → ℝ) := {w | ρ₀ • w ∈ Ω' ∧ g₀ (up w) ≠ 0}
  have hU : U ∈ 𝓝 n₀ := by
    have h1 : ContinuousAt (fun w : d → ℝ => ρ₀ • w) n₀ :=
      (continuous_const_smul ρ₀).continuousAt
    exact (h1.eventually_mem (hΩ'.mem_nhds (by rw [hρn]; exact hh₀ t))).and
      (hgup.continuousAt.eventually_ne (by rw [hup0]; exact hg₀0))
  have hδdot : ∀ u ∈ Ω', δ u ⬝ᵥ rmsRow 0 u = 0 := fun u hu => by
    have h1 := hδ1 u hu
    rw [_root_.zero_apply, zero_add] at h1
    exact h1
  -- `ν(w) = δ(ρ₀ w)`
  have hνδ : ∀ w ∈ U, ν w = δ (ρ₀ • w) := by
    intro w hw
    have h1 : ∀ t', up w t' ∈ Ω' := by
      intro t'
      by_cases ht : t' = t
      · subst ht
        show Function.update h₀ t' (ρ₀ • w) t' ∈ Ω'
        rw [Function.update_self]
        exact hw.1
      · show Function.update h₀ t (ρ₀ • w) t' ∈ Ω'
        rw [Function.update_of_ne ht]
        exact hh₀ t'
    have h2 := helim (up w) (fun t' => hsub (h1 t')) p (fun t' => δ (up w t'))
      (fun t' => hδdot _ (h1 t')) (hδ2 (up w) h1 0 h0W)
    have h3 : up w t = ρ₀ • w := Function.update_self _ _ _
    rw [h3] at h2
    show (g₀ (up w))⁻¹ • E₀ (up w) = _
    have h4 : E₀ (up w) = g₀ (up w) • δ (ρ₀ • w) := h2.symm
    rw [h4, smul_smul, inv_mul_cancel₀ hw.2, one_smul]
  have hnorm : ∀ w : T → d → ℝ,
      rmsNorm 0 (Matrix.of fun t' => ρ₀ • w t') = rmsNorm 0 (Matrix.of w) := fun w =>
    Matrix.ext fun t' j => congrFun (rmsRow_zero_smul_sph hρ (w t')) j
  have hself : ∀ n : T → d → ℝ, (∀ t, n t ⬝ᵥ n t = (Fintype.card d : ℝ)) →
      rmsNorm 0 (Matrix.of n) = Matrix.of n := fun n hn =>
    Matrix.ext fun t' j => congrFun (rmsRow_eq_self_sph (hn t')) j
  have hn𝒢 : rowsEq T n₀ ∈ 𝒢 := by
    have h1 := hΩ𝒢 (fun _ => h₀ t) (fun _ => hsub (hh₀ t)) 0 h0W
    rw [out_zero_sph e (hts true) (hs true)] at h1
    exact h1
  refine rel_of_near_sph hb e Q Km hχ hf θ' hd hts hs h𝒢 h𝒢c h𝒢0 hn₀ hn𝒢 hv𝒢 hU hν
    (fun n hn hn' => ?_) (fun n hn hn' y hy => ?_) (g₁ := fun w => g₀ fun t' => ρ₀ • w t')
    (fun w hw δ' h1 h2 => ?_) (fun w hw => ?_) (fun O hO => ?_)
  · rw [hνδ n hn]
    have h1 := hδdot _ hn.1
    rw [rmsRow_zero_smul_sph hρ, rmsRow_eq_self_sph hn'] at h1
    exact h1
  · -- the words `ρ₀ n`
    have h1 := hΩ𝒢 (fun t' => ρ₀ • n t') (fun t' => hsub (hn t').1) y hy
    have h2 := hδ2 (fun t' => ρ₀ • n t') (fun t' => (hn t').1) y hy
    rw [hNM, hnorm, hself n hn'] at h2
    rw [hnorm, hself n hn'] at h1
    refine ⟨h1, ?_⟩
    have h3 : (Matrix.of fun t => ν (n t) : Matrix T d ℝ)
        = Matrix.of fun t' => δ (ρ₀ • n t') :=
      Matrix.ext fun t' j => congrFun (hνδ _ (hn t')) j
    rw [h3]
    exact h2
  · have h3 := helim (fun t' => ρ₀ • w t') (fun t' => hsub (hw t').1) 0 δ'
      (fun t' => by rw [rmsRow_zero_smul_sph hρ]; exact h1 t') (by
        rw [hNM, hnorm, out_zero_sph e (hts true) (hs true)]
        have h4 : firstDir hb e Q Km 1 (rmsNorm 0 (Matrix.of w), 0)
            (Matrix.of δ', (0 : Dirs_sph A dOut).1, (0 : Dirs_sph A dOut).2.1) = Matrix.of δ' :=
          firstDir_words_sph hb e Q Km (hts true) (hs true) _ _
        rw [h4]
        exact h2)
    rw [map_zero] at h3
    exact h3
  · have h1 : ContinuousAt (fun w : T → d → ℝ => fun t' => ρ₀ • w t') w :=
      (continuous_const_smul ρ₀).continuousAt
    exact ContinuousAt.comp (f := fun w : T → d → ℝ => fun t' => ρ₀ • w t')
      (hg₀ _ fun t' => hsub (hw t').1).continuousAt h1
  · -- words near `n₀` at which `g₁` is not zero
    obtain ⟨O', hO', hO'o, hO'0⟩ := mem_nhds_iff.1 hO
    have h1 : IsOpen (Ω' ∩ {u | ρ₀⁻¹ • u ∈ O'}) :=
      hΩ'.inter (hO'o.preimage (continuous_const_smul ρ₀⁻¹))
    obtain ⟨q, hq, hq0⟩ := hnz (Ω' ∩ {u | ρ₀⁻¹ • u ∈ O'}) (fun u hu => hsub hu.1) h1
      ⟨h₀ t, hh₀ t, by
        show ρ₀⁻¹ • h₀ t ∈ O'
        rw [← hρn, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
        exact hO'0⟩
    refine ⟨fun t' => ρ₀⁻¹ • q t', fun t' => hO' (hq t').2, ?_⟩
    have h2 : (fun t' => ρ₀ • ρ₀⁻¹ • q t') = q := funext fun t' => by
      rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    show g₀ (fun t' => ρ₀ • ρ₀⁻¹ • q t') ≠ 0
    rw [h2]
    exact hq0

end Count

/-! ### The dimension of these directions -/

section Dimension

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut]
variable {A : Arch T d (L + 1)} {sees : T → T → Prop} [DecidableRel sees]
  {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}

omit [DecidableEq T] [Fintype T] [Fintype d] [DecidableEq d] [DecidableEq dh] in
private theorem kernelProd_add_left_sph (K : T → T → Matrix dh dh ℝ) (X X' Y : Matrix d dh ℝ)
    (t s : T) :
    kernelProd K (X + X') Y t s = kernelProd K X Y t s + kernelProd K X' Y t s := by
  simp only [kernelProd, Matrix.add_mul, smul_add]

omit [DecidableEq T] [Fintype T] [Fintype d] [DecidableEq d] [DecidableEq dh] in
private theorem kernelProd_add_right_sph (K : T → T → Matrix dh dh ℝ) (X Y Y' : Matrix d dh ℝ)
    (t s : T) : kernelProd K X (Y + Y') t s = kernelProd K X Y t s + kernelProd K X Y' t s := by
  simp only [kernelProd, Matrix.transpose_add, Matrix.mul_add, smul_add]

omit [DecidableEq T] [Fintype T] [Fintype d] [DecidableEq d] [DecidableEq dh] in
private theorem kernelProd_smul_left_sph (K : T → T → Matrix dh dh ℝ) (c : ℝ) (X Y : Matrix d dh ℝ)
    (t s : T) : kernelProd K (c • X) Y t s = c • kernelProd K X Y t s := by
  simp only [kernelProd, Matrix.smul_mul, smul_comm c]

omit [DecidableEq T] [Fintype T] [Fintype d] [DecidableEq d] [DecidableEq dh] in
private theorem kernelProd_smul_right_sph (K : T → T → Matrix dh dh ℝ) (c : ℝ) (X Y : Matrix d dh ℝ)
    (t s : T) : kernelProd K X (c • Y) t s = c • kernelProd K X Y t s := by
  simp only [kernelProd, Matrix.transpose_smul, Matrix.mul_smul, smul_comm c]

omit [Fintype d] [Fintype H] [DecidableEq d] in
private theorem Cd_add_sph (e : d ≃ H × dh) (ρ ρ' : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ)
    (w w' : Matrix (H × dh) d ℝ) (i : H) :
    Cd_sph e (ρ + ρ') (w + w') i = Cd_sph e ρ w i + Cd_sph e ρ' w' i := by
  have h1 : headPart (Sum.inr ∘ Sum.inr) (ρ + ρ') i
      = headPart (Sum.inr ∘ Sum.inr) ρ i + headPart (Sum.inr ∘ Sum.inr) ρ' i := rfl
  have h2 : headOutPart (w + w') i = headOutPart w i + headOutPart w' i := rfl
  simp only [Cd_sph, h1, h2, Matrix.add_mul, Matrix.mul_add]
  abel

omit [Fintype d] [Fintype H] [DecidableEq d] in
private theorem Cd_smul_sph (e : d ≃ H × dh) (c : ℝ) (ρ : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ)
    (w : Matrix (H × dh) d ℝ) (i : H) :
    Cd_sph e (c • ρ) (c • w) i = c • Cd_sph e ρ w i := by
  have h1 : headPart (Sum.inr ∘ Sum.inr) (c • ρ) i
      = c • headPart (Sum.inr ∘ Sum.inr) ρ i := rfl
  have h2 : headOutPart (c • w) i = c • headOutPart w i := rfl
  simp only [Cd_sph, h1, h2, Matrix.smul_mul, Matrix.mul_smul, smul_add]

omit [DecidableEq T] [Fintype T] [Fintype d] [DecidableEq d] [DecidableEq dh] [Fintype H]
  [DecidableEq H] in
private theorem Gd_add_sph (K : T → T → Matrix dh dh ℝ) (Q Km : H → Matrix d dh ℝ)
    (ρ ρ' : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ) (i : H) (t s : T) :
    Gd_sph K Q Km (ρ + ρ') i t s = Gd_sph K Q Km ρ i t s + Gd_sph K Q Km ρ' i t s := by
  have h1 : headPart Sum.inl (ρ + ρ') i = headPart Sum.inl ρ i + headPart Sum.inl ρ' i := rfl
  have h2 : headPart (Sum.inr ∘ Sum.inl) (ρ + ρ') i
      = headPart (Sum.inr ∘ Sum.inl) ρ i + headPart (Sum.inr ∘ Sum.inl) ρ' i := rfl
  simp only [Gd_sph, h1, h2, kernelProd_add_left_sph, kernelProd_add_right_sph]
  abel

omit [DecidableEq T] [Fintype T] [Fintype d] [DecidableEq d] [DecidableEq dh] [Fintype H]
  [DecidableEq H] in
private theorem Gd_smul_sph (K : T → T → Matrix dh dh ℝ) (Q Km : H → Matrix d dh ℝ) (c : ℝ)
    (ρ : Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ) (i : H) (t s : T) :
    Gd_sph K Q Km (c • ρ) i t s = c • Gd_sph K Q Km ρ i t s := by
  have h1 : headPart Sum.inl (c • ρ) i = c • headPart Sum.inl ρ i := rfl
  have h2 : headPart (Sum.inr ∘ Sum.inl) (c • ρ) i
      = c • headPart (Sum.inr ∘ Sum.inl) ρ i := rfl
  simp only [Gd_sph, h1, h2, kernelProd_smul_left_sph, kernelProd_smul_right_sph, smul_add]

variable (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh) (Q Km : H → Matrix d dh ℝ)
  (θ' : Params A.tail (Fin 0) dOut)

/-- Helper: the relation of `Rel_sph` as a linear map. -/
private noncomputable def relMap_sph (v : d → ℝ) (t : T) (σ : Bool → T) :
    ((antisymmetric d × FlatAt A.tail θ' 0 (rowsEq T v)) × Dirs_sph A dOut) →ₗ[ℝ]
      (Params A.tail (Fin 0) dOut × (H → Matrix d d ℝ) × (Bool → H → Matrix d d ℝ)) where
  toFun x := (x.2.2.2 - x.1.2.1.2,
    fun i => Cd_sph e (x.2.1.submatrix id hb.er.symm) (x.2.2.1.submatrix hb.ew.symm id) i
      - (blockProj e i * x.1.2.1.1 - x.1.1.1 * blockProj e i),
    fun s i => Gd_sph K Q Km (x.2.1.submatrix id hb.er.symm) i t (σ s)
      + (x.1.1.1 * kernelProd K (Q i) (Km i) t (σ s)
        + kernelProd K (Q i) (Km i) t (σ s) * x.1.1.1ᵀ))
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun s => funext fun i => ?_))
    · show x.2.2.2 + y.2.2.2 - (x.1.2.1.2 + y.1.2.1.2)
        = (x.2.2.2 - x.1.2.1.2) + (y.2.2.2 - y.1.2.1.2)
      abel
    · show Cd_sph e (x.2.1.submatrix id hb.er.symm + y.2.1.submatrix id hb.er.symm)
          (x.2.2.1.submatrix hb.ew.symm id + y.2.2.1.submatrix hb.ew.symm id) i
          - (blockProj e i * (x.1.2.1.1 + y.1.2.1.1)
            - (x.1.1.1 + y.1.1.1) * blockProj e i)
        = (Cd_sph e (x.2.1.submatrix id hb.er.symm) (x.2.2.1.submatrix hb.ew.symm id) i
            - (blockProj e i * x.1.2.1.1 - x.1.1.1 * blockProj e i))
          + (Cd_sph e (y.2.1.submatrix id hb.er.symm) (y.2.2.1.submatrix hb.ew.symm id) i
            - (blockProj e i * y.1.2.1.1 - y.1.1.1 * blockProj e i))
      rw [Cd_add_sph, Matrix.mul_add, Matrix.add_mul]
      abel
    · show Gd_sph K Q Km (x.2.1.submatrix id hb.er.symm + y.2.1.submatrix id hb.er.symm) i t (σ s)
          + ((x.1.1.1 + y.1.1.1) * kernelProd K (Q i) (Km i) t (σ s)
            + kernelProd K (Q i) (Km i) t (σ s) * (x.1.1.1 + y.1.1.1)ᵀ)
        = (Gd_sph K Q Km (x.2.1.submatrix id hb.er.symm) i t (σ s)
            + (x.1.1.1 * kernelProd K (Q i) (Km i) t (σ s)
              + kernelProd K (Q i) (Km i) t (σ s) * x.1.1.1ᵀ))
          + (Gd_sph K Q Km (y.2.1.submatrix id hb.er.symm) i t (σ s)
            + (y.1.1.1 * kernelProd K (Q i) (Km i) t (σ s)
              + kernelProd K (Q i) (Km i) t (σ s) * y.1.1.1ᵀ))
      rw [Gd_add_sph, Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add]
      abel
  map_smul' c x := by
    refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun s => funext fun i => ?_))
    · exact (smul_sub c x.2.2.2 x.1.2.1.2).symm
    · show Cd_sph e (c • x.2.1.submatrix id hb.er.symm)
          (c • x.2.2.1.submatrix hb.ew.symm id) i
          - (blockProj e i * (c • x.1.2.1.1) - (c • x.1.1.1) * blockProj e i)
        = c • (Cd_sph e (x.2.1.submatrix id hb.er.symm) (x.2.2.1.submatrix hb.ew.symm id) i
            - (blockProj e i * x.1.2.1.1 - x.1.1.1 * blockProj e i))
      rw [Cd_smul_sph, Matrix.mul_smul, Matrix.smul_mul, smul_sub, smul_sub]
    · show Gd_sph K Q Km (c • x.2.1.submatrix id hb.er.symm) i t (σ s)
          + ((c • x.1.1.1) * kernelProd K (Q i) (Km i) t (σ s)
            + kernelProd K (Q i) (Km i) t (σ s) * (c • x.1.1.1)ᵀ)
        = c • (Gd_sph K Q Km (x.2.1.submatrix id hb.er.symm) i t (σ s)
            + (x.1.1.1 * kernelProd K (Q i) (Km i) t (σ s)
              + kernelProd K (Q i) (Km i) t (σ s) * x.1.1.1ᵀ))
      rw [Gd_smul_sph, Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, smul_add, smul_add]

omit [DecidableEq T] in
/-- Helper: **the count.** -/
private theorem finrank_rel_sph (v : d → ℝ) (t : T) (σ : Bool → T) {R : Matrix dh dh ℝ}
    (hR : IsUnit R.det) (hK1 : K t (σ true) = R) (hK2 : K t (σ false) = R * R)
    (hQ : ∀ i, (Q i).rank = Fintype.card dh) (hKm : ∀ i, (Km i).rank = Fintype.card dh) {r : ℕ}
    (hr : Module.finrank ℝ (FlatAt A.tail θ' 0 (rowsEq T v)) ≤ r)
    (U : Submodule ℝ (Dirs_sph A dOut)) (hU : ∀ p ∈ U, Rel_sph hb e Q Km θ' v t σ p) :
    Module.finrank ℝ U ≤ Fintype.card d * (Fintype.card d - 1) / 2 + r
      + Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2) := by
  have h1 := finrank_le_of_relation_sph (relMap_sph hb e Q Km θ' v t σ) U (fun p hp => by
    obtain ⟨A', Z, hA', hZ, hCd, hGd⟩ := hU p hp
    refine ⟨(⟨A', hA'⟩, ⟨(Z, p.2.2), hZ⟩), ?_⟩
    refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun s => funext fun i => ?_))
    · exact sub_self p.2.2
    · exact sub_eq_zero.2 (hCd i)
    · show Gd_sph K Q Km (p.1.submatrix id hb.er.symm) i t (σ s) + _ = 0
      rw [hGd s i]
      exact neg_add_cancel _)
    (k := Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2)) (by
      -- the directions with `A' = 0`, `Z = 0`, `η = 0` are the symmetries inside the heads
      let N := LinearMap.ker (relMap_sph hb e Q Km θ' v t σ ∘ₗ LinearMap.inr ℝ
        (antisymmetric d × FlatAt A.tail θ' 0 (rowsEq T v)) (Dirs_sph A dOut))
      let j : N →ₗ[ℝ] Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ :=
        { toFun := fun q => (q.1.1.submatrix id hb.er.symm, q.1.2.1.submatrix hb.ew.symm id)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hN : ∀ q : N, q.1.2.2 = 0 ∧
          (∀ i, Cd_sph e (q.1.1.submatrix id hb.er.symm) (q.1.2.1.submatrix hb.ew.symm id) i = 0) ∧
          ∀ s i, Gd_sph K Q Km (q.1.1.submatrix id hb.er.symm) i t (σ s) = 0 := by
        intro q
        have h2 : (q.1.2.2 - 0,
            (fun i => Cd_sph e (q.1.1.submatrix id hb.er.symm)
              (q.1.2.1.submatrix hb.ew.symm id) i
              - (blockProj e i * (0 : Matrix d d ℝ) - (0 : Matrix d d ℝ) * blockProj e i)),
            fun s i => Gd_sph K Q Km (q.1.1.submatrix id hb.er.symm) i t (σ s)
              + ((0 : Matrix d d ℝ) * kernelProd K (Q i) (Km i) t (σ s)
                + kernelProd K (Q i) (Km i) t (σ s) * (0 : Matrix d d ℝ)ᵀ))
            = (0 : Params A.tail (Fin 0) dOut × (H → Matrix d d ℝ) × (Bool → H → Matrix d d ℝ)) :=
          q.2
        obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
        obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h4
        refine ⟨by simpa using h3, fun i => ?_, fun s i => ?_⟩
        · have h7 := congrFun h5 i
          simpa using h7
        · have h7 := congrFun (congrFun h6 s) i
          simpa using h7
      have hj : Function.Injective j := by
        intro q q' h
        have h2 : q.1.1.submatrix id hb.er.symm = q'.1.1.submatrix id hb.er.symm :=
          congrArg Prod.fst h
        have h3 : q.1.2.1.submatrix hb.ew.symm id = q'.1.2.1.submatrix hb.ew.symm id :=
          congrArg Prod.snd h
        refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
        · ext a c
          have h4 := congrFun (congrFun h2 a) (hb.er c)
          simpa using h4
        · ext a c
          have h4 := congrFun (congrFun h3 (hb.ew a)) c
          simpa using h4
        · rw [(hN q).1, (hN q').1]
      rw [← LinearMap.finrank_range_of_inj hj]
      refine finrank_headDirections_le e K t (σ true) (σ false) R hR hK1 hK2 Q Km hQ hKm _ ?_
      rintro _ ⟨q, rfl⟩ i
      obtain ⟨-, h2, h3⟩ := hN q
      refine ⟨fun s hs => ?_, h2 i⟩
      rcases hs with rfl | rfl
      · exact h3 true i
      · exact h3 false i)
  rw [Module.finrank_prod, finrank_antisymmetric] at h1
  omega

end Dimension

/-! ### From the table to the network -/

/-- Helper: a direction that the derivative of a family kills is killed by the derivative of every
member. -/
private theorem fderiv_member_sph {ι E F : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ι → F} {x : E}
    (hf : ∀ i, DifferentiableAt ℝ (fun y => f y i) x) {η : E} (h0 : fderiv ℝ f x η = 0) (i : ι) :
    fderiv ℝ (fun y => f y i) x η = 0 := by
  have h1 : HasFDerivAt f (ContinuousLinearMap.pi fun i => fderiv ℝ (fun y => f y i) x) x :=
    hasFDerivAt_pi.2 fun i => (hf i).hasFDerivAt
  rw [h1.fderiv] at h0
  exact congrFun h0 i

section Tangent

variable {d : Type*} [Fintype d]

/-- Helper: the derivative of `N` at the row `u`, along `w`. -/
private noncomputable def tan_sph (u : d → ℝ) : (d → ℝ) →ₗ[ℝ] d → ℝ where
  toFun w := (Real.sqrt ((u ⬝ᵥ u) / (Fintype.card d : ℝ)))⁻¹ • w
    - ((u ⬝ᵥ w) / (Fintype.card d : ℝ)
      * (Real.sqrt ((u ⬝ᵥ u) / (Fintype.card d : ℝ)))⁻¹ ^ 3) • u
  map_add' w w' := by
    rw [dotProduct_add, add_div, add_mul, add_smul, smul_add]
    abel
  map_smul' c w := by
    rw [dotProduct_smul, smul_eq_mul, mul_div_assoc, mul_assoc, mul_smul, RingHom.id_apply,
      smul_sub, smul_comm c, smul_comm c (Real.sqrt ((u ⬝ᵥ u) / (Fintype.card d : ℝ)))⁻¹ w]

private theorem tan_dot_sph {u : d → ℝ} (hu : u ≠ 0) (w : d → ℝ) :
    tan_sph u w ⬝ᵥ rmsRow 0 u = 0 := by
  have h1 := dot_div_pos_sph hu
  rw [add_zero] at h1
  have h2 := Real.sqrt_pos.2 h1
  have h3 := Real.mul_self_sqrt h1.le
  set s := Real.sqrt ((u ⬝ᵥ u) / (Fintype.card d : ℝ)) with hs
  have h4 : tan_sph u w ⬝ᵥ u = 0 := by
    show (s⁻¹ • w - ((u ⬝ᵥ w) / (Fintype.card d : ℝ) * s⁻¹ ^ 3) • u) ⬝ᵥ u = 0
    rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      dotProduct_comm w u]
    have h5 : (u ⬝ᵥ w) / (Fintype.card d : ℝ) * s⁻¹ ^ 3 * (u ⬝ᵥ u)
        = (u ⬝ᵥ w) * s⁻¹ ^ 3 * ((u ⬝ᵥ u) / (Fintype.card d : ℝ)) := by ring
    rw [h5, ← h3]
    field_simp
    ring
  rw [rmsRow_eq_sph, dotProduct_smul, h4, smul_zero]

private theorem tan_eq_zero_sph {u : d → ℝ} (hu : u ≠ 0) {w : d → ℝ} (h : tan_sph u w = 0) :
    ∃ a : ℝ, w = a • u := by
  have h1 := dot_div_pos_sph hu
  rw [add_zero] at h1
  have h2 := Real.sqrt_pos.2 h1
  set s := Real.sqrt ((u ⬝ᵥ u) / (Fintype.card d : ℝ)) with hs
  have h3 : s⁻¹ • w - ((u ⬝ᵥ w) / (Fintype.card d : ℝ) * s⁻¹ ^ 3) • u = 0 := h
  refine ⟨s * ((u ⬝ᵥ w) / (Fintype.card d : ℝ) * s⁻¹ ^ 3), ?_⟩
  rw [mul_smul, ← sub_eq_zero.1 h3, smul_smul, mul_inv_cancel₀ h2.ne', one_smul]

end Tangent

section Network

variable {T : Type u} {d dOut V : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut] [Fintype V] [DecidableEq V]
variable {A : Arch T d (L + 1)} {sees : T → T → Prop} [DecidableRel sees]
  {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}

omit [Fintype T] [DecidableEq T] [DecidableEq d] [Fintype dOut] [Fintype V] [DecidableEq V] in
/-- Helper: the hidden states of the network after the first block. -/
private theorem nonzeroFrom_tail_sph (θ : Params A V dOut) (k : Fin (L + 1)) (h : Matrix T d ℝ) :
    NonzeroFrom A.tail θ.tail k h ↔ NonzeroFrom A θ k.succ h := by
  induction k using Fin.reverseInduction generalizing h with
  | last => rw [nonzeroFrom_last, Fin.succ_last, nonzeroFrom_last]
  | cast ℓ ih =>
    rw [nonzeroFrom_castSucc, Fin.succ_castSucc, nonzeroFrom_castSucc]
    exact and_congr_right fun _ => ih _

/-- Helper: the network with the table `x`, the chosen first block and the later weights `θ'`. -/
private def net_sph (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh)
    (Q Km : H → Matrix d dh ℝ) (lam : ℝ) (θ' : Params A.tail (Fin 0) dOut) (x : V → d → ℝ) :
    Params A V dOut where
  E := Matrix.of x
  read := Fin.cons (α := fun ℓ => Matrix d (A.r ℓ) ℝ) (firstRead hb e Q Km lam) θ'.read
  write := Fin.cons (α := fun ℓ => Matrix (A.w ℓ) d ℝ) (firstWrite hb e) θ'.write
  D := θ'.D

variable (hb : IsAttentionPosBlock A 0 sees H dh K b) (e : d ≃ H × dh) (Q Km : H → Matrix d dh ℝ)
  (lam : ℝ) (θ' : Params A.tail (Fin 0) dOut) {x : V → d → ℝ}

omit [DecidableEq T] [Fintype d] [DecidableEq d] [Fintype dOut] [Fintype V] [DecidableEq V] in
private theorem net_tail_sph : (net_sph hb e Q Km lam θ' x).tail = θ' :=
  Params.ext' (Subsingleton.elim _ _) (fun _ => rfl) (fun _ => rfl) rfl

/-- Helper: the derivative of the block at the chosen weights. -/
private theorem fderiv_first_sph (hrefl : ∀ t, sees t t) (n : Matrix T d ℝ)
    (q : Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ) :
    fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ =>
        A.f 0 (q.1 * q.2.1) * q.2.2) (n, firstRead hb e Q Km lam, firstWrite hb e) q
      = firstDir hb e Q Km lam (n, firstWeights sees K b Q Km lam n) q := by
  obtain ⟨Dt, -, hDs, hDf⟩ := exists_firstDot hb hrefl e Q Km
  exact (DFunLike.congr_fun (hDf lam n) q).trans (hDs lam _ q)

variable (hχ : A.χ = rmsNorm 0) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
include hχ

omit [Fintype dOut] [Fintype V] [DecidableEq V] in
/-- Helper: no hidden state has a zero row while the tokens stay in `Ω`. -/
private theorem nonzeroFrom_net_sph (hrefl : ∀ t, sees t t) {𝒢 : Set (Matrix T d ℝ)}
    (h𝒢0 : ∀ h ∈ 𝒢, NonzeroFrom A.tail θ' 0 h) {Ω : Set (d → ℝ)} (hΩ0 : ∀ u ∈ Ω, u ≠ 0)
    (hΩ𝒢 : ∀ h : T → d → ℝ, (∀ t, h t ∈ Ω) →
      ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
        out_sph sees e (rmsNorm 0 (Matrix.of h)) y ∈ 𝒢)
    (h : Matrix T d ℝ) (hh : ∀ t, h t ∈ Ω) :
    NonzeroFrom A (net_sph hb e Q Km lam θ' x) 0 h := by
  refine (nonzeroFrom_castSucc A (net_sph hb e Q Km lam θ' x) 0 h).2
    ⟨fun t => hΩ0 _ (hh t), ?_⟩
  refine (nonzeroFrom_tail_sph (net_sph hb e Q Km lam θ' x) 0 _).1 ?_
  rw [net_tail_sph, hχ]
  have h1 := firstBlock_eq hb hrefl e Q Km lam (rmsNorm 0 h)
  have h2 := h𝒢0 _ (hΩ𝒢 h hh _ (firstWeights_mem_ball K b Q Km lam (rmsNorm 0 h)))
  have h3 : A.f 0 (rmsNorm 0 h * (net_sph hb e Q Km lam θ' x).read 0)
      * (net_sph hb e Q Km lam θ' x).write 0
      = out_sph sees e (rmsNorm 0 (Matrix.of h)) (firstWeights sees K b Q Km lam (rmsNorm 0 h)) :=
    h1
  rw [h3]
  exact h2

include hf

/-- Helper: a direction that no context sees satisfies the conditions of the table. -/
private theorem flat_context_sph (hrefl : ∀ t, sees t t) {𝒢 : Set (Matrix T d ℝ)}
    (h𝒢0 : ∀ h ∈ 𝒢, NonzeroFrom A.tail θ' 0 h) {Ω : Set (d → ℝ)} (hΩ0 : ∀ u ∈ Ω, u ≠ 0)
    (hΩ𝒢 : ∀ h : T → d → ℝ, (∀ t, h t ∈ Ω) →
      ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
        out_sph sees e (rmsNorm 0 (Matrix.of h)) y ∈ 𝒢)
    (hx : ∀ v, x v ∈ Ω) {η : Params A V dOut}
    (hη : fderiv ℝ (evalContexts A 0) (net_sph hb e Q Km lam θ' x) η = 0) (c : T → V) :
    dJ_sph A.tail θ' 0 (out_sph sees e (rmsNorm 0 (Matrix.of fun t => x (c t)))
        (firstWeights sees K b Q Km lam (rmsNorm 0 (Matrix.of fun t => x (c t))))) η.tail
      (firstDir hb e Q Km lam (rmsNorm 0 (Matrix.of fun t => x (c t)),
          firstWeights sees K b Q Km lam (rmsNorm 0 (Matrix.of fun t => x (c t))))
        (Matrix.of fun t => tan_sph (x (c t)) (η.E (c t)), η.read 0, η.write 0)) = 0 := by
  set θ := net_sph hb e Q Km lam θ' x with hθ
  have hχ' : A.χ = chi0 true := hχ
  have hχt : A.tail.χ = chi0 true := hχ
  have hft : ∀ ℓ, AnalyticOnNhd ℝ (A.tail.f ℓ) Set.univ := fun ℓ => hf ℓ.succ
  have hN : ∀ c : T → V, NonzeroFrom A θ 0 (oneHot c * θ.E) := by
    intro c
    refine nonzeroFrom_net_sph hb e Q Km lam θ' hχ hrefl h𝒢0 hΩ0 hΩ𝒢 _ fun t => ?_
    have h1 : (oneHot c * θ.E) t = x (c t) := by
      funext j
      show ∑ v, (if v = c t then (1 : ℝ) else 0) * x v j = x (c t) j
      simp
    rw [h1]
    exact hx _
  -- the outputs are differentiable
  have hdiff : ∀ c : T → V, DifferentiableAt ℝ
      (fun θ'' : Params A V dOut => eval A 0 θ'' (oneHot c)) θ := by
    intro c
    have h1 := analyticAt_suffix_prod_sph hχ' hf θ 0 _ (hN c)
    have h2 : AnalyticAt ℝ (fun θ'' : Params A V dOut => θ''.E) θ :=
      (LinearMap.toContinuousLinearMap (Params.linE (A := A) (dIn := V) (dOut := dOut))).analyticAt
        θ
    have h3 : AnalyticAt ℝ (fun θ'' : Params A V dOut => (θ'', oneHot c * θ''.E)) θ :=
      AnalyticAt.prod analyticAt_id (analyticAt_matrix_mul_sph analyticAt_const h2)
    have h4 := (h1.comp (f := fun θ'' : Params A V dOut => (θ'', oneHot c * θ''.E))
      h3).differentiableAt
    have h5 : (fun θ'' : Params A V dOut => eval A 0 θ'' (oneHot c))
        = fun θ'' => suffix A 0 θ'' 0 (oneHot c * θ''.E) :=
      funext fun θ'' => eval_eq_suffix_zero A 0 θ'' (oneHot c)
    rw [h5]
    exact h4
  have h1 : fderiv ℝ (fun θ'' : Params A V dOut => eval A 0 θ'' (oneHot c)) θ η = 0 :=
    fderiv_member_sph (f := fun θ'' : Params A V dOut => evalContexts A 0 θ'') hdiff hη c
  -- the derivative of the network on the context
  set h : Matrix T d ℝ := Matrix.of fun t => x (c t) with hh
  have hh0 : ∀ t, h t ≠ 0 := fun t => hΩ0 _ (hx (c t))
  set h₁ := out_sph sees e (rmsNorm 0 h) (firstWeights sees K b Q Km lam (rmsNorm 0 h)) with hh₁
  have hN₁ : NonzeroFrom A.tail θ' 0 h₁ := h𝒢0 _ (hΩ𝒢 (fun t => x (c t)) (fun t => hx (c t)) _
    (firstWeights_mem_ball K b Q Km lam (rmsNorm 0 h)))
  have hb1 : A.f 0 (A.χ h * θ.read 0) * θ.write 0 = h₁ := by
    rw [hχ]
    exact firstBlock_eq hb hrefl e Q Km lam (rmsNorm 0 h)
  have htail : θ.tail = θ' := net_tail_sph hb e Q Km lam θ'
  have hs := (analyticAt_suffix_prod_sph hχt hft θ' 0 h₁ hN₁).differentiableAt
  have h2 := fderiv_eval_oneHot A 0 hf θ η c (h := h) (h₁ := h₁) rfl
    (by rw [hb1, Pi.zero_apply, Matrix.mul_zero, zero_add])
    (by rw [hχ]; exact (analyticAt_rmsNorm_zero h hh0).differentiableAt)
    (by rw [htail]; exact hs)
  rw [h1, htail, Pi.zero_apply, Matrix.mul_zero, zero_add] at h2
  have h3 : fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ =>
        A.f 0 (q.1 * q.2.1) * q.2.2) (A.χ h, θ.read 0, θ.write 0)
        (fderiv ℝ A.χ h (Matrix.of fun t => η.E (c t)), η.read 0, η.write 0)
      = firstDir hb e Q Km lam (rmsNorm 0 h, firstWeights sees K b Q Km lam (rmsNorm 0 h))
        (Matrix.of fun t => tan_sph (x (c t)) (η.E (c t)), η.read 0, η.write 0) := by
    rw [hχ, fderiv_rmsNorm_zero_apply h _ hh0]
    exact fderiv_first_sph hb e Q Km lam hrefl (rmsNorm 0 h) _
  rw [h3] at h2
  have h4 := fderiv_partial_add_sph (Φ := fun (θ'' : Params A.tail (Fin 0) dOut)
    (h' : Matrix T d ℝ) => suffix A.tail 0 θ'' 0 h') hs η.tail
    (firstDir hb e Q Km lam (rmsNorm 0 h, firstWeights sees K b Q Km lam (rmsNorm 0 h))
        (Matrix.of fun t => tan_sph (x (c t)) (η.E (c t)), η.read 0, η.write 0))
  exact h4.symm.trans h2.symm

/-- Helper: **from the table to the network:** the directions that no context sees have at most
`V` dimensions more than the solutions for the table. -/
private theorem finrank_ker_sph (hrefl : ∀ t, sees t t) {𝒢 : Set (Matrix T d ℝ)}
    (h𝒢0 : ∀ h ∈ 𝒢, NonzeroFrom A.tail θ' 0 h) {Ω : Set (d → ℝ)} (hΩ0 : ∀ u ∈ Ω, u ≠ 0)
    (hΩ𝒢 : ∀ h : T → d → ℝ, (∀ t, h t ∈ Ω) →
      ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
        out_sph sees e (rmsNorm 0 (Matrix.of h)) y ∈ 𝒢)
    (hx : ∀ v, x v ∈ Ω)
    {N : ℤ → (T → d → ℝ) × (H → OffDiag sees → ℝ) →
      CLM_sph (Dirs_sph A dOut) (Matrix T dOut ℝ)}
    {M : ℤ → (T → d → ℝ) × (H → OffDiag sees → ℝ) → CLM_sph (T → d → ℝ) (Matrix T dOut ℝ)}
    (hNM : ∀ (h : T → d → ℝ) (y : H → OffDiag sees → ℝ) (p : Dirs_sph A dOut) (δ : T → d → ℝ),
      laurentSum {0, 1} N lam (h, y) p + laurentSum {0, 1} M lam (h, y) δ
        = dJ_sph A.tail θ' 0 (out_sph sees e (rmsNorm 0 (Matrix.of h)) y) p.2.2
          (firstDir hb e Q Km lam (rmsNorm 0 (Matrix.of h), y) (Matrix.of δ, p.1, p.2.1)))
    {wf : ℝ → (T → d → ℝ) → H → OffDiag sees → ℝ}
    (hwf : ∀ h, wf lam h = firstWeights sees K b Q Km lam (rmsNorm 0 (Matrix.of h))) :
    Module.finrank ℝ (LinearMap.ker
        (fderiv ℝ (evalContexts A 0) (net_sph hb e Q Km lam θ' x)).toLinearMap)
      ≤ Fintype.card V + Module.finrank ℝ (tableSol {0, 1} N M
        (fun _ => (0 : CLM_sph (Dirs_sph A dOut) ℝ)) wordCond_sph wf lam x) := by
  set 𝒦 := LinearMap.ker (fderiv ℝ (evalContexts A 0) (net_sph hb e Q Km lam θ' x)).toLinearMap
  -- the map from the directions of the weights to those of the table
  let Φ : Params A V dOut →ₗ[ℝ] Dirs_sph A dOut × (V → d → ℝ) :=
    { toFun := fun η => ((η.read 0, η.write 0, η.tail), fun v => tan_sph (x v) (η.E v))
      map_add' := fun η η' => by
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (funext fun v => ?_)
        · exact Params.ext' (Subsingleton.elim _ _) (fun _ => rfl) (fun _ => rfl) rfl
        · exact map_add (tan_sph (x v)) (η.E v) (η'.E v)
      map_smul' := fun c η => by
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (funext fun v => ?_)
        · exact Params.ext' (Subsingleton.elim _ _) (fun _ => rfl) (fun _ => rfl) rfl
        · exact map_smul (tan_sph (x v)) c (η.E v) }
  have hmem : ∀ η : 𝒦, (Φ ∘ₗ 𝒦.subtype) η ∈ tableSol {0, 1} N M
      (fun _ => (0 : CLM_sph (Dirs_sph A dOut) ℝ)) wordCond_sph wf lam x := by
    intro η
    refine ⟨fun v => ?_, fun c => ?_⟩
    · rw [_root_.zero_apply, zero_add]
      exact tan_dot_sph (hΩ0 _ (hx v)) (η.1.E v)
    · rw [hNM, hwf]
      exact flat_context_sph hb e Q Km lam θ' hχ hf hrefl h𝒢0 hΩ0 hΩ𝒢 hx η.2 c
  let Ψ := (Φ ∘ₗ 𝒦.subtype).codRestrict _ hmem
  have h1 := LinearMap.finrank_range_add_finrank_ker Ψ
  have h2 := Submodule.finrank_le (LinearMap.range Ψ)
  -- the kernel: every word moves along itself
  have h3 : Module.finrank ℝ (LinearMap.ker Ψ) ≤ Fintype.card V := by
    let j : LinearMap.ker Ψ →ₗ[ℝ] V → ℝ :=
      { toFun := fun η v => η.1.1.E v ⬝ᵥ x v
        map_add' := fun η η' => funext fun v => add_dotProduct _ _ _
        map_smul' := fun c η => funext fun v => by
          show (c • η.1.1.E v) ⬝ᵥ x v = c * (η.1.1.E v ⬝ᵥ x v)
          rw [smul_dotProduct, smul_eq_mul] }
    rw [← Module.finrank_fintype_fun_eq_card ℝ (η := V)]
    refine LinearMap.finrank_le_finrank_of_injective (f := j)
      ((injective_iff_map_eq_zero j).2 fun η hη => ?_)
    have h4 : Φ η.1.1 = 0 := congrArg Subtype.val η.2
    obtain ⟨h5, h6⟩ := Prod.ext_iff.1 h4
    obtain ⟨h7, h8⟩ := Prod.ext_iff.1 h5
    obtain ⟨h9, h10⟩ := Prod.ext_iff.1 h8
    have hE : η.1.1.E = 0 := by
      refine Matrix.ext fun v k => congrFun (?_ : η.1.1.E v = 0) k
      have hv := hΩ0 _ (hx v)
      obtain ⟨a, ha⟩ := tan_eq_zero_sph hv (congrFun h6 v)
      have h11 : η.1.1.E v ⬝ᵥ x v = 0 := congrFun hη v
      rw [ha, smul_dotProduct, smul_eq_mul] at h11
      rw [ha, (mul_eq_zero.1 h11).resolve_right fun h0 => hv (dotProduct_self_eq_zero.1 h0),
        zero_smul]
    have h12 : η.1.1.tail = (0 : Params A.tail (Fin 0) dOut) := h10
    refine Subtype.ext (Subtype.ext (Params.ext' hE (fun ℓ => ?_) (fun ℓ => ?_) ?_))
    · refine Fin.cases ?_ (fun ℓ => ?_) ℓ
      · exact h7
      · exact congrFun (congrArg Params.read h12) ℓ
    · refine Fin.cases ?_ (fun ℓ => ?_) ℓ
      · exact h9
      · exact congrFun (congrArg Params.write h12) ℓ
    · have h13 := congrArg Params.D h12
      exact h13
  omega

end Network

end Helpers

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut]

/-- **Without skips, for `ε = 0`:** if the network after the first block has weights that are good
at a row `v` with `|v|² = d`, with the number `r`, then for every large enough vocabulary there are
weights at which no hidden state has a zero row and the Jacobian on all contexts has at least the
rank `P - V - d (d - 1) / 2 - r - H (c + d_h²)`. -/
theorem exists_weights_oneHot_skipless_zero (A : Arch T d (L + 1)) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (sees : T → T → Prop) [DecidableRel sees] (hrefl : ∀ t, sees t t) {H dh : Type} [Fintype H]
    [Fintype dh] [DecidableEq dh] (hH : Fintype.card H * Fintype.card dh = Fintype.card d)
    {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ} (hb : IsAttentionPosBlock A 0 sees H dh K b)
    {t s₁ s₂ : T} (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    {R : Matrix dh dh ℝ} (hR : IsUnit R.det) (hK1 : K t s₁ = R) (hK2 : K t s₂ = R * R)
    (hK0 : ∀ t' s', t' ≠ s' → K t' s' ≠ 0) {r : ℕ} (θ' : Params A.tail (Fin 0) dOut) {v : d → ℝ}
    (hv : v ⬝ᵥ v = (Fintype.card d : ℝ)) (hgood : GoodAt A.tail true θ' 0 v r) :
    ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], m₀ ≤ Fintype.card V →
      ∃ θ : Params A V dOut, HullNonzero A θ ∧
        Module.finrank ℝ (Params A V dOut) ≤ funDimOneHot A 0 θ
          + (Fintype.card V + Fintype.card d * (Fintype.card d - 1) / 2 + r
            + Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2)) := by
  classical
  have hne : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have hdh0 : Fintype.card dh ≠ 0 := by
    intro h
    rw [h, mul_zero] at hH
    omega
  have hdh : Nonempty dh := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hdh0)
  have hT : Nonempty T := ⟨t⟩
  -- the choice of the first block
  let e : d ≃ H × dh := Fintype.equivOfCardEq (by rw [Fintype.card_prod, hH])
  obtain ⟨Q, Km, hQ, hKm, -, -, hlin⟩ := exists_queries_keys (H := H) hd hH K hK0 t s₁
    (by rw [hK1]; exact hR)
  have hχt : A.tail.χ = chi0 true := hχ
  have hft : ∀ ℓ, AnalyticOnNhd ℝ (A.tail.f ℓ) Set.univ := fun ℓ => hf ℓ.succ
  -- the two tokens that `t` sees
  let σ : Bool → T := fun s => bif s then s₁ else s₂
  have hts : ∀ s, t ≠ σ s := by
    intro s
    cases s
    · exact h2.symm
    · exact h1.symm
  have hs : ∀ s, sees t (σ s) := by
    intro s
    cases s
    · exact ht2
    · exact ht1
  have hv0 : v ≠ 0 := ne_zero_of_sphere_sph hv
  have h0W : (0 : H → OffDiag sees → ℝ) ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 :=
    Metric.mem_ball_self two_pos
  -- a ball `𝒢` of hidden states `h_1` around `1 v` after which no row vanishes
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 (isOpen_nonzeroFrom_sph hχt hft θ' 0) (rowsEq T v)
    hgood.nonzero
  let 𝒢 : Set (Matrix T d ℝ) := Metric.ball (rowsEq T v) ε₀
  have h𝒢 : IsOpen 𝒢 := Metric.isOpen_ball
  have h𝒢c : IsPreconnected 𝒢 := (convex_ball (rowsEq T v) ε₀).isPreconnected
  have h𝒢0 : ∀ h ∈ 𝒢, NonzeroFrom A.tail θ' 0 h := fun h hh => hball hh
  have hv𝒢 : rowsEq T v ∈ 𝒢 := Metric.mem_ball_self hε₀
  -- a ball `Ω` of words around `v`: for all attention weights the output of the block is in `𝒢`
  have hcomp : ∀ᶠ h : T → d → ℝ in nhds (fun _ => v),
      ∀ y ∈ Metric.closedBall (0 : H → OffDiag sees → ℝ) 2,
        out_sph sees e (rmsNorm 0 (Matrix.of h)) y ∈ 𝒢 := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ => ?_
    have h3 : AnalyticAt ℝ (fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) =>
        out_sph sees e (rmsNorm 0 (Matrix.of z.1)) z.2) (fun _ => v, y) :=
      analyticAt_out_sph e (analyticAt_words_sph
        (f := fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) => z.1) analyticAt_fst fun _ => hv0)
        analyticAt_snd
    have h4 : (rmsNorm 0 (Matrix.of fun _ => v) : Matrix T d ℝ) = rowsEq T v :=
      Matrix.ext fun _ j => congrFun (rmsRow_eq_self_sph hv) j
    have h5 : out_sph sees e (rmsNorm 0 (Matrix.of fun _ => v)) y = rowsEq T v := by
      rw [h4]
      exact headsOut_rowsEq (sum_blockProj e) y v
    exact h3.continuousAt.eventually_mem (s := 𝒢) (by
      show 𝒢 ∈ nhds (out_sph sees e (rmsNorm 0 (Matrix.of fun _ => v)) y)
      rw [h5]
      exact h𝒢.mem_nhds hv𝒢)
  obtain ⟨ε₁, hε₁, hΩ1⟩ := Metric.eventually_nhds_iff_ball.1 hcomp
  let Ω : Set (d → ℝ) := Metric.ball v (min ε₁ (dist v 0))
  have hΩr : 0 < min ε₁ (dist v 0) := lt_min hε₁ (dist_pos.2 hv0)
  have hΩo : IsOpen Ω := Metric.isOpen_ball
  have hΩc : Convex ℝ Ω := convex_ball _ _
  have hvΩ : v ∈ Ω := Metric.mem_ball_self hΩr
  have hΩ0 : ∀ u ∈ Ω, u ≠ 0 := by
    rintro u hu rfl
    have h3 : dist (0 : d → ℝ) v < dist v 0 := (Metric.mem_ball.1 hu).trans_le (min_le_right _ _)
    rw [dist_comm] at h3
    exact lt_irrefl _ h3
  have hΩ𝒢 : ∀ h : T → d → ℝ, (∀ t, h t ∈ Ω) →
      ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
        out_sph sees e (rmsNorm 0 (Matrix.of h)) y ∈ 𝒢 := by
    intro h hh y hy
    refine hΩ1 h ?_ y (Metric.ball_subset_closedBall hy)
    exact (dist_pi_lt_iff hε₁).2 fun t => (Metric.mem_ball.1 (hh t)).trans_le (min_le_left _ _)
  -- the conditions of the contexts
  obtain ⟨N, M, hN, hM, hNM⟩ := exists_NM_sph hb e Q Km θ' hrefl hχt hft hΩ0
    (W := Metric.ball (0 : H → OffDiag sees → ℝ) 2) fun h hh y hy => h𝒢0 _ (hΩ𝒢 h hh y hy)
  -- words at which the derivative of the later network is injective up to the rows
  have hnear : ∀ᶠ h : Matrix T d ℝ in nhds (rowsEq T v), ∀ t, h t ∈ Ω :=
    Filter.eventually_all.2 fun t =>
      (continuous_apply (A := fun _ : T => d → ℝ) t).continuousAt.eventually_mem
        (hΩo.mem_nhds hvΩ)
  obtain ⟨h₀, hker, hh₀⟩ := (hgood.deriv.and_eventually hnear).exists
  let C : (T → d → ℝ) × (H → OffDiag sees → ℝ) → CLM_sph (T → d → ℝ) (T → ℝ) := fun z =>
    ContinuousLinearMap.pi fun t' => (wordCond_sph (z.1 t')).comp (ContinuousLinearMap.proj t')
  have hC : AnalyticOnNhd ℝ C
      {z | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2} := by
    intro z hz
    refine analyticAt_clm_sph fun δ => AnalyticAt.pi fun t' => ?_
    have h3 : AnalyticAt ℝ (fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) => z.1 t') z :=
      analyticAt_pi_iff.1 analyticAt_fst t'
    exact analyticAt_dot_sph analyticAt_const (analyticAt_rmsRow_sph h3 (hΩ0 _ (hz.1 t')))
  -- elimination of the word at the token `t`
  obtain ⟨S', g, E, hg, hE, helim, hg0⟩ := exists_elim_sph (S := {0, 1}) (fun a _ => hM a)
    (fun a _ => hN a) hC (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) t)
    (z₀ := ((h₀ : T → d → ℝ), 0)) ⟨hh₀, h0W⟩ one_pos (fun δ hδ1 hδ2 => by
      have h3 := hNM 1 h₀ 0 0 δ
      rw [map_zero, zero_add, hδ1] at h3
      have h4 := h𝒢0 _ (hΩ𝒢 h₀ hh₀ 0 h0W)
      rw [out_zero_sph e (hts true) (hs true)] at h3 h4
      have h5 := firstDir_words_sph hb e Q Km (hts true) (hs true) (rmsNorm 0 (Matrix.of h₀)) δ
      refine inj_sph hχt hft θ' (h := h₀) (fun t => hΩ0 _ (hh₀ t)) h4 hker ?_
        fun t' => congrFun hδ2 t'
      rw [← h5]
      exact h3.symm)
  -- the finite table
  obtain ⟨lam, m₀, htab⟩ := (exists_table hΩo hΩc ⟨v, hvΩ⟩ Metric.isOpen_ball
    (convex_ball (0 : H → OffDiag sees → ℝ) 2) ⟨0, h0W⟩
    (wf := fun lam h => firstWeights sees K b Q Km lam (rmsNorm 0 (Matrix.of h)))
    (Filter.Eventually.of_forall fun lam h _ => firstWeights_mem_ball K b Q Km lam _)
    (Filter.Eventually.of_forall fun lam h hh =>
      (analyticOnNhd_firstWeights K b Q Km lam _ (Set.mem_univ _)).comp
        (f := fun h : T → d → ℝ => rmsNorm 0 (Matrix.of h))
        (analyticAt_words_sph analyticAt_id fun t => hΩ0 _ (hh t)))
    (fun m 𝒱 _ c hinj hpair => freeFamily_wordWeights true hd sees hrefl
      (fun i => kernelProd K (Q i) (Km i)) b hlin hΩo hΩ0 m 𝒱 c hinj hpair)
    (S := {0, 1}) (fun a _ => hN a) (fun a _ => hM a)
    (N₀ := fun _ => (0 : CLM_sph (Dirs_sph A dOut) ℝ)) (M₀ := wordCond_sph)
    analyticOnNhd_const
    (fun u hu => analyticAt_clm_sph fun y => analyticAt_dot_sph analyticAt_const
      (analyticAt_rmsRow_sph analyticAt_id (hΩ0 u hu)))
    t hg hE
    (fun lam hlam h hh y hy p δ h3 h4 => helim lam hlam (h, y) ⟨hh, hy⟩ p δ
      (funext fun t' => by
        have h5 := h3 t'
        rw [_root_.zero_apply, zero_add] at h5
        exact h5) h4)
    one_pos ⟨h₀, 0, hh₀, h0W, hg0⟩
    (r := Fintype.card d * (Fintype.card d - 1) / 2 + r
      + Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2))
    (fun Ω' hsub hΩ' hΩ'0 => finrank_rel_sph hb e Q Km θ' v t σ hR hK1 hK2 hQ hKm
      hgood.finrank_le _ fun p hp => rel_of_freeSol_sph hb e Q Km hχt hft θ' hd hts hs h𝒢 h𝒢c h𝒢0
        hv𝒢 hΩc hΩ0 hΩ𝒢 (hNM 1) hg hE
        (fun h hh p δ h3 h4 => helim 1 one_pos (h, 0) ⟨hh, h0W⟩ p δ (funext fun t' => h3 t') h4)
        ⟨h₀, hh₀, hg0⟩ hsub hΩ' hΩ'0 hp)).exists
  refine ⟨m₀, fun V _ _ hm => ?_⟩
  obtain ⟨x, hx, hr⟩ := htab V hm
  refine ⟨net_sph hb e Q Km lam θ' x, fun h hh => ?_, ?_⟩
  · -- the convex hull of the words lies in `Ω`
    refine nonzeroFrom_net_sph hb e Q Km lam θ' hχ hrefl h𝒢0 hΩ0 hΩ𝒢 h fun t => ?_
    refine convexHull_min ?_ hΩc (hh t)
    rintro _ ⟨u, rfl⟩
    exact hx u
  · -- rank and nullity of the Jacobian
    have h3 := finrank_ker_sph hb e Q Km lam θ' hχ hf hrefl h𝒢0 hΩ0 hΩ𝒢 hx (hNM lam)
      (wf := fun lam h => firstWeights sees K b Q Km lam (rmsNorm 0 (Matrix.of h))) fun _ => rfl
    have h4 := LinearMap.finrank_range_add_finrank_ker
      (fderiv ℝ (evalContexts A 0) (net_sph hb e Q Km lam θ' x)).toLinearMap
    unfold funDimOneHot
    omega

end Skips
