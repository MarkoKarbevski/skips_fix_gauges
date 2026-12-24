import SkipsLean.OneHot.FirstBlock
import SkipsLean.OneHot.Table
import SkipsLean.OneHot.WordWeights
import SkipsLean.OneHot.CoreExact

/-!
# One choice of the weights for one-hot inputs: no normalization, and `ε > 0`

Paper (extended abstract): the appendix on language models. A network whose first block is an
attention block with `H d_h = d`, in which every token sees itself and the token `t` sees two other
tokens as in `KernelAt`. If the network after the first block has weights that are good for real
inputs with the number `r` (`TailGood`), then for every large enough vocabulary there are weights at
which the Jacobian on all contexts has at least the rank

* `P - r - H (c + d_h²)` with identity skips (the change of basis at `h_0` is the one at `h_1`,
  which `r` counts);
* `P - d² - r - H (c + d_h²)` without skips.

`c` is the dimension of the matrices that commute with `R`.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

universe u

section Helpers

open Filter
open scoped Topology

/-! ### Laurent polynomials in `λ` with analytic coefficients -/

section Laurent

variable {Z E F G : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {D : Set Z}

/-- `f(λ, z) = ∑_a λ^a ψ_a(z)` for `λ > 0` and `z ∈ D`, with `ψ_a` analytic on `D`. -/
private def IsLau_exa (D : Set Z) (f : ℝ → Z → E) : Prop :=
  ∃ (S : Finset ℤ) (ψ : ℤ → Z → E), (∀ a, AnalyticOnNhd ℝ (ψ a) D) ∧ (∀ a ∉ S, ψ a = 0) ∧
    ∀ lam : ℝ, 0 < lam → ∀ z ∈ D, f lam z = laurentSum S ψ lam z

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
/-- The index set of a Laurent polynomial may be enlarged. -/
private lemma laurentSum_mono_exa {S S' : Finset ℤ} (h : S ⊆ S') {ψ : ℤ → Z → E}
    (h0 : ∀ a ∉ S, ψ a = 0) (lam : ℝ) (z : Z) :
    laurentSum S' ψ lam z = laurentSum S ψ lam z := by
  refine (Finset.sum_subset h fun a _ ha => ?_).symm
  rw [h0 a ha, Pi.zero_apply, smul_zero]

/-- One term `λ^a ψ(z)`. -/
private lemma isLau_term_exa (a : ℤ) {ψ : Z → E} (hψ : AnalyticOnNhd ℝ ψ D) :
    IsLau_exa D fun lam z => lam ^ a • ψ z := by
  classical
  refine ⟨{a}, fun b => if b = a then ψ else 0, fun b => ?_, fun b hb => ?_,
    fun lam _ z _ => ?_⟩
  · by_cases h : b = a
    · simpa only [h, ite_true] using hψ
    · simp only [h, ite_false]
      exact analyticOnNhd_const
  · exact ite_eq_right fun h => hb (Finset.mem_singleton.2 h)
  · simp [laurentSum]

/-- A function that does not depend on `λ`. -/
private lemma isLau_const_exa {ψ : Z → E} (hψ : AnalyticOnNhd ℝ ψ D) :
    IsLau_exa D fun _ z => ψ z := by
  have h := isLau_term_exa (D := D) 0 hψ
  simpa only [zpow_zero, one_smul] using h

/-- Sums of two Laurent polynomials. -/
private lemma IsLau_exa.add {f g : ℝ → Z → E} (hf : IsLau_exa D f) (hg : IsLau_exa D g) :
    IsLau_exa D fun lam z => f lam z + g lam z := by
  classical
  obtain ⟨S, ψ, h1, h2, h3⟩ := hf
  obtain ⟨S', ψ', h1', h2', h3'⟩ := hg
  refine ⟨S ∪ S', fun a z => ψ a z + ψ' a z, fun a => (h1 a).add (h1' a), fun a ha => ?_,
    fun lam hl z hz => ?_⟩
  · funext z
    beta_reduce
    rw [h2 a fun h => ha (Finset.mem_union_left _ h),
      h2' a fun h => ha (Finset.mem_union_right _ h)]
    simp
  · beta_reduce
    rw [h3 lam hl z hz, h3' lam hl z hz,
      ← laurentSum_mono_exa (Finset.subset_union_left (s₂ := S')) h2,
      ← laurentSum_mono_exa (Finset.subset_union_right (s₁ := S)) h2']
    simp only [laurentSum, smul_add, Finset.sum_add_distrib]

/-- Finite sums. -/
private lemma isLau_sum_exa {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → E}
    (hf : ∀ i ∈ s, IsLau_exa D (f i)) : IsLau_exa D fun lam z => ∑ i ∈ s, f i lam z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isLau_const_exa analyticOnNhd_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- A Laurent polynomial may be replaced by a function that agrees with it. -/
private lemma IsLau_exa.congr {f g : ℝ → Z → E} (hf : IsLau_exa D f)
    (h : ∀ lam : ℝ, 0 < lam → ∀ z ∈ D, g lam z = f lam z) : IsLau_exa D g := by
  obtain ⟨S, ψ, h1, h2, h3⟩ := hf
  exact ⟨S, ψ, h1, h2, fun lam hl z hz => (h lam hl z hz).trans (h3 lam hl z hz)⟩

/-- A continuous bilinear map of two Laurent polynomials. -/
private lemma IsLau_exa.bilin (B : E →L[ℝ] F →L[ℝ] G) {f : ℝ → Z → E} {g : ℝ → Z → F}
    (hf : IsLau_exa D f) (hg : IsLau_exa D g) : IsLau_exa D fun lam z => B (f lam z) (g lam z) := by
  obtain ⟨S, ψ, h1, -, h3⟩ := hf
  obtain ⟨S', ψ', h1', -, h3'⟩ := hg
  have h : IsLau_exa D fun lam z =>
      ∑ a ∈ S, ∑ b ∈ S', lam ^ (a + b) • B (ψ a z) (ψ' b z) :=
    isLau_sum_exa S fun a _ => isLau_sum_exa S' fun b _ => isLau_term_exa (a + b)
      fun z hz => (B.analyticAt_bilinear (ψ a z, ψ' b z)).comp₂ (h1 a z hz) (h1' b z hz)
  refine h.congr fun lam hl z hz => ?_
  rw [h3 lam hl z hz, h3' lam hl z hz]
  simp only [laurentSum, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul, zpow_add₀ hl.ne', mul_comm (lam ^ a)]

/-- A continuous linear map of a Laurent polynomial. -/
private lemma IsLau_exa.clm (l : E →L[ℝ] F) {f : ℝ → Z → E} (hf : IsLau_exa D f) :
    IsLau_exa D fun lam z => l (f lam z) := by
  obtain ⟨S, ψ, h1, h2, h3⟩ := hf
  refine ⟨S, fun a z => l (ψ a z), fun a z hz => (l.analyticAt _).comp (h1 a z hz),
    fun a ha => ?_, fun lam hl z hz => ?_⟩
  · funext z
    beta_reduce
    rw [h2 a ha]
    exact map_zero l
  · beta_reduce
    rw [h3 lam hl z hz]
    simp only [laurentSum, map_sum, map_smul]

/-- Products of real Laurent polynomials. -/
private lemma isLau_prod_exa {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLau_exa D (f i)) : IsLau_exa D fun lam z => ∏ i ∈ s, f i lam z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact isLau_const_exa analyticOnNhd_const
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).bilin (ContinuousLinearMap.mul ℝ ℝ)
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- The determinant of a matrix of Laurent polynomials. -/
private lemma isLau_det_exa {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : ℝ → Z → Matrix ι ι ℝ}
    (hQ : ∀ i j, IsLau_exa D fun lam z => Q lam z i j) :
    IsLau_exa D fun lam z => (Q lam z).det := by
  simp only [Matrix.det_apply']
  refine isLau_sum_exa _ fun σ _ => ?_
  exact (isLau_const_exa analyticOnNhd_const).bilin (ContinuousLinearMap.mul ℝ ℝ)
    (isLau_prod_exa _ fun i _ => hQ (σ i) i)

/-- The entries of the adjugate of a matrix of Laurent polynomials. -/
private lemma isLau_adjugate_exa {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : ℝ → Z → Matrix ι ι ℝ} (hQ : ∀ i j, IsLau_exa D fun lam z => Q lam z i j) (i j : ι) :
    IsLau_exa D fun lam z => (Q lam z).adjugate i j := by
  simp only [Matrix.adjugate_apply]
  refine isLau_det_exa fun k l => ?_
  by_cases h : k = j
  · subst h
    simp only [Matrix.updateRow_self]
    exact isLau_const_exa analyticOnNhd_const
  · simp only [Matrix.updateRow_ne h]
    exact hQ k l

end Laurent

/-! ### The theorem on tables, for functions that are Laurent polynomials in `λ` -/

section TableForm

variable {T : Type u} {d : Type*} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
  {Y W₀ F : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Elimination.** If `N p + M δ = 0` determines `δ` from `p` at one point, the row `δ t₁` is
given by `g δ t₁ = E p`, with Laurent polynomials `g` and `E` (Cramer's rule). -/
private lemma exists_elim_exa {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : Set Z}
    {Nf : ℝ → Z → W₀ →L[ℝ] F} {Mf : ℝ → Z → (T → d → ℝ) →L[ℝ] F} (hN : IsLau_exa D Nf)
    (hM : IsLau_exa D Mf) [FiniteDimensional ℝ F] (t₁ : T) {z₁ : Z}
    (hinj : Function.Injective (Mf 1 z₁)) :
    ∃ (g : ℝ → Z → ℝ) (E : ℝ → Z → W₀ →L[ℝ] (d → ℝ)), IsLau_exa D g ∧ IsLau_exa D E ∧
      g 1 z₁ ≠ 0 ∧ ∀ lam z p δ, Nf lam z p + Mf lam z δ = 0 → g lam z • δ t₁ = E lam z p := by
  -- a left inverse of `M` at the point `z₁`
  obtain ⟨B, hB⟩ := (Mf 1 z₁).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  set BC : F →L[ℝ] (T → d → ℝ) := LinearMap.toContinuousLinearMap B with hBC
  -- the entry `(t, i)` of `B y`
  let co : T × d → F →L[ℝ] ℝ := fun b =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) b.2).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) b.1).comp BC)
  have hco : ∀ b y, co b y = B y b.1 b.2 := fun _ _ => rfl
  let eb : T × d → T → d → ℝ := fun b => Pi.single b.1 (Pi.single b.2 1)
  -- the matrix of `B M`
  let Q : ℝ → Z → Matrix (T × d) (T × d) ℝ := fun lam z =>
    Matrix.of fun a b => co a (Mf lam z (eb b))
  have hQ : ∀ a b, IsLau_exa D fun lam z => Q lam z a b := fun a b =>
    hM.clm ((co a).comp (ContinuousLinearMap.apply ℝ F (eb b)))
  have hδ : ∀ δ : T → d → ℝ, δ = ∑ b : T × d, δ b.1 b.2 • eb b := by
    intro δ
    funext t i
    simp only [Finset.sum_apply, Pi.smul_apply, eb, Fintype.sum_prod_type, smul_eq_mul]
    rw [Finset.sum_eq_single t (fun s _ hs => ?_) fun h => absurd (Finset.mem_univ _) h]
    · rw [Finset.sum_eq_single i (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ _) h]
      · simp
      · simp [Pi.single_eq_of_ne hk.symm]
    · simp [Pi.single_eq_of_ne hs.symm]
  have hQv : ∀ lam z (δ : T → d → ℝ),
      Q lam z *ᵥ (fun b => δ b.1 b.2) = fun a => co a (Mf lam z δ) := by
    intro lam z δ
    funext a
    conv_rhs => rw [hδ δ]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Q, Matrix.of_apply]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  let Cb : d → T × d → F →L[ℝ] (d → ℝ) := fun i b => (co b).smulRight (Pi.single i (1 : ℝ))
  refine ⟨fun lam z => (Q lam z).det,
    fun lam z => ∑ i, ∑ b, (-(Q lam z).adjugate (t₁, i) b) • (Cb i b).comp (Nf lam z),
    isLau_det_exa hQ, ?_, ?_, ?_⟩
  · refine isLau_sum_exa _ fun i _ => isLau_sum_exa _ fun b _ => ?_
    have h1 := (isLau_adjugate_exa hQ (t₁, i) b).clm (-ContinuousLinearMap.id ℝ ℝ)
    have h2 := hN.clm (ContinuousLinearMap.compL ℝ W₀ F (d → ℝ) (Cb i b))
    exact h1.bilin (ContinuousLinearMap.lsmul ℝ ℝ) h2
  · -- at `z₁` the matrix is the identity
    have h1 : Q 1 z₁ = 1 := by
      ext a b
      have h2 : B (Mf 1 z₁ (eb b)) = eb b := LinearMap.congr_fun hB (eb b)
      show B (Mf 1 z₁ (eb b)) a.1 a.2 = _
      rw [h2, Matrix.one_apply]
      simp only [eb, Pi.single_apply, Prod.ext_iff]
      by_cases h3 : a.1 = b.1
      · simp [h3, Pi.single_apply]
      · simp [h3]
    beta_reduce
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · intro lam z p δ h
    have h1 : Mf lam z δ = -Nf lam z p := (neg_eq_of_add_eq_zero_right h).symm
    have h2 := congrArg (fun v => (Q lam z).adjugate *ᵥ v) (hQv lam z δ)
    beta_reduce at h2
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, h1] at h2
    funext i
    have h3 := congrFun h2 (t₁, i)
    simp only [Pi.smul_apply, smul_eq_mul] at h3 ⊢
    rw [h3]
    simp only [Matrix.mulVec, dotProduct, map_neg, _root_.sum_apply, Finset.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply, Cb, ContinuousLinearMap.smulRight_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single i (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ _) h]
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp
    · refine Finset.sum_eq_zero fun b _ => ?_
      simp [Ne.symm hk]

variable [FiniteDimensional ℝ Y] [FiniteDimensional ℝ W₀] [FiniteDimensional ℝ F]

/-- **`exists_table` for functions.** The conditions `N p + M (δ ∘ h) = 0` of a context are given
by two Laurent polynomials in `λ`; `M` is injective at one point for `λ = 1`. -/
private lemma exists_table_fun_exa [Nonempty T] {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω)
    (hΩc : Convex ℝ Ω) (hΩ0 : Ω.Nonempty) {W : Set Y} (hW : IsOpen W) (hWc : Convex ℝ W)
    {wf : ℝ → (T → d → ℝ) → Y}
    (hmem : ∀ lam : ℝ, ∀ h : T → d → ℝ, wf lam h ∈ W)
    (hwf : ∀ lam : ℝ, AnalyticOnNhd ℝ (wf lam) Set.univ)
    (hfree : ∀ (m : ℕ) (𝒱 : Type) [Fintype 𝒱] (c : Fin m → T → 𝒱),
      (∀ k, Function.Injective (c k)) →
      (∀ k l t s t' s', k ≠ l → t ≠ s → c k t = c l t' → c k s = c l s' → False) →
      FreeFamily {x : 𝒱 → d → ℝ | ∀ v, x v ∈ Ω} {y : Fin m → Y | ∀ k, y k ∈ W}
        (fun lam x k => wf lam (x ∘ c k)))
    {Nf : ℝ → (T → d → ℝ) × Y → W₀ →L[ℝ] F} {Mf : ℝ → (T → d → ℝ) × Y → (T → d → ℝ) →L[ℝ] F}
    (hN : IsLau_exa {z : (T → d → ℝ) × Y | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W} Nf)
    (hM : IsLau_exa {z : (T → d → ℝ) × Y | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W} Mf)
    (hinj : ∃ (h : T → d → ℝ) (y : Y), (∀ t, h t ∈ Ω) ∧ y ∈ W ∧
      Function.Injective (Mf 1 (h, y)))
    {r : ℕ} (hcount : ∀ Ω' ⊆ Ω, IsOpen Ω' → Ω'.Nonempty → ∀ U : Submodule ℝ W₀,
      (∀ p ∈ U, ∃ δ : (d → ℝ) → (d → ℝ), ∀ h : T → d → ℝ, (∀ t, h t ∈ Ω') → ∀ y ∈ W,
        Nf 1 (h, y) p + Mf 1 (h, y) (fun t => δ (h t)) = 0) → Module.finrank ℝ U ≤ r) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V], m₀ ≤ Fintype.card V →
      ∃ x : V → d → ℝ, (∀ v, x v ∈ Ω) ∧ ∀ U : Submodule ℝ (W₀ × (V → d → ℝ)),
        (∀ q ∈ U, ∀ c : T → V, Nf lam (x ∘ c, wf lam (x ∘ c)) q.1
          + Mf lam (x ∘ c, wf lam (x ∘ c)) (q.2 ∘ c) = 0) → Module.finrank ℝ U ≤ r := by
  classical
  obtain ⟨t₁⟩ := ‹Nonempty T›
  obtain ⟨h₁, y₁, hh₁, hy₁, hinj₁⟩ := hinj
  obtain ⟨g, E, hg, hE, hg1, helim⟩ := exists_elim_exa hN hM t₁ hinj₁
  have hz₁ : (h₁, y₁) ∈ {z : (T → d → ℝ) × Y | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W} := ⟨hh₁, hy₁⟩
  -- the coefficients, with common index sets
  obtain ⟨S, N, N1, N2, N3⟩ := hN
  obtain ⟨S₂, M, M1, M2, M3⟩ := hM
  obtain ⟨S₃, g', g1, g2, g3⟩ := hg
  obtain ⟨S₄, E', E1, E2, E3⟩ := hE
  have eN : ∀ lam : ℝ, 0 < lam → ∀ z ∈ {z : (T → d → ℝ) × Y | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W},
      laurentSum (S ∪ S₂) N lam z = Nf lam z := fun lam hl z hz =>
    (laurentSum_mono_exa Finset.subset_union_left N2 lam z).trans (N3 lam hl z hz).symm
  have eM : ∀ lam : ℝ, 0 < lam → ∀ z ∈ {z : (T → d → ℝ) × Y | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W},
      laurentSum (S ∪ S₂) M lam z = Mf lam z := fun lam hl z hz =>
    (laurentSum_mono_exa Finset.subset_union_right M2 lam z).trans (M3 lam hl z hz).symm
  have eg : ∀ lam : ℝ, 0 < lam → ∀ z ∈ {z : (T → d → ℝ) × Y | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W},
      laurentSum (S₃ ∪ S₄) g' lam z = g lam z := fun lam hl z hz =>
    (laurentSum_mono_exa Finset.subset_union_left g2 lam z).trans (g3 lam hl z hz).symm
  have eE : ∀ lam : ℝ, 0 < lam → ∀ z ∈ {z : (T → d → ℝ) × Y | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ W},
      laurentSum (S₃ ∪ S₄) E' lam z = E lam z := fun lam hl z hz =>
    (laurentSum_mono_exa Finset.subset_union_right E2 lam z).trans (E3 lam hl z hz).symm
  have key := exists_table (F₀ := ℝ) hΩ hΩc hΩ0 hW hWc ⟨y₁, hy₁⟩ (wf := wf)
    (Eventually.of_forall fun lam h _ => hmem lam h)
    (Eventually.of_forall fun lam => (hwf lam).mono (Set.subset_univ _)) hfree
    (S := S ∪ S₂) (N := N) (M := M) (fun a _ => N1 a) (fun a _ => M1 a)
    (N₀ := fun _ => 0) (M₀ := fun _ => 0) analyticOnNhd_const analyticOnNhd_const t₁
    (S' := S₃ ∪ S₄) (g := g') (E := E') (fun a _ => g1 a) (fun a _ => E1 a)
    (fun lam hl h hh y hy p δ _ e => by
      rw [eN lam hl _ ⟨hh, hy⟩, eM lam hl _ ⟨hh, hy⟩] at e
      rw [eg lam hl _ ⟨hh, hy⟩, eE lam hl _ ⟨hh, hy⟩]
      exact helim lam _ p δ e)
    one_pos ⟨h₁, y₁, hh₁, hy₁, by rw [eg 1 one_pos _ hz₁]; exact hg1⟩ (r := r)
    (fun Ω' hs ho hne => hcount Ω' hs ho hne _ fun p hp => by
      obtain ⟨δ, -, hδ⟩ := hp
      refine ⟨δ, fun h hh y hy => ?_⟩
      have e := hδ h hh y hy
      rwa [eN 1 one_pos _ ⟨fun t => hs (hh t), hy⟩, eM 1 one_pos _ ⟨fun t => hs (hh t), hy⟩] at e)
  obtain ⟨lam, ⟨m₀, hm⟩, hl⟩ := (key.and_eventually (eventually_gt_atTop 0)).exists
  refine ⟨lam, hl, m₀, fun V _ hV => ?_⟩
  obtain ⟨x, hx, hr⟩ := hm V hV
  refine ⟨x, hx, fun U hU => le_trans (Submodule.finrank_mono fun q hq => ?_) hr⟩
  refine ⟨fun v => by simp, fun c => ?_⟩
  rw [eN lam hl _ ⟨fun t => hx _, hmem _ _⟩, eM lam hl _ ⟨fun t => hx _, hmem _ _⟩]
  exact hU q hq c

end TableForm

/-! ### The normalization and its inverse on one row -/

section Activation

variable {d : Type*} [Fintype d]

/-- `χr` is the normalization of a row, and `jj` its inverse on `Ω`: `χr (jj n) = n`. The derivative
of `jj` is positive semidefinite. -/
private structure ActPair_exa (χr jj : (d → ℝ) → (d → ℝ)) (Ω : Set (d → ℝ)) : Prop where
  chi : AnalyticOnNhd ℝ χr Set.univ
  inv : AnalyticOnNhd ℝ jj Ω
  left : ∀ n ∈ Ω, χr (jj n) = n
  pos : ∀ n ∈ Ω, ∀ x : d → ℝ, 0 ≤ x ⬝ᵥ fderiv ℝ jj n x

/-- `√` is analytic at a positive number, where it agrees with `x ↦ exp (log x / 2)`. -/
private theorem analyticAt_sqrt_exa {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have h : AnalyticAt ℝ (Real.exp ∘ fun y => Real.log y * (1 / 2)) x :=
    ((analyticAt_log hx).mul analyticAt_const).rexp
  refine h.congr ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  show Real.exp (Real.log y * (1 / 2)) = Real.sqrt y
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]

private lemma dotProduct_self_nonneg_exa (x : d → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- No normalization. -/
private lemma actPair_id_exa (Ω : Set (d → ℝ)) : ActPair_exa (d := d) id id Ω where
  chi := analyticOnNhd_id
  inv := analyticOnNhd_id
  left := fun _ _ => rfl
  pos := fun n _ x => by
    rw [fderiv_id]
    exact dotProduct_self_nonneg_exa x

/-- The factor of `rmsInv ε` as a function of `s = |n|²`: its derivative is not negative. -/
private lemma hasDerivAt_factor_exa {ε D s : ℝ} (hε : 0 < ε) (hD : 0 < D) (hs : s < D) :
    ∃ c : ℝ, 0 ≤ c ∧ HasDerivAt (fun s => Real.sqrt (ε / (1 - s / D))) c s := by
  have h1 : 0 < 1 - s / D := sub_pos.2 ((div_lt_one hD).2 hs)
  have h2 : HasDerivAt (fun s : ℝ => 1 - s / D) (-(1 / D)) s := by
    simpa using ((hasDerivAt_id s).div_const D).const_sub 1
  have h3 := ((hasDerivAt_const s ε).fun_div h2 h1.ne').sqrt (div_pos hε h1).ne'
  refine ⟨_, ?_, h3⟩
  refine div_nonneg (div_nonneg ?_ (sq_nonneg _)) (by positivity)
  have : 0 ≤ ε * (1 / D) := by positivity
  linarith

/-- RMSNorm with `ε > 0`, on the open ball of radius `√d`. -/
private lemma actPair_rms_exa {ε : ℝ} (hε : 0 < ε) [Nonempty d] {Ω : Set (d → ℝ)}
    (hΩ : ∀ n ∈ Ω, n ⬝ᵥ n < (Fintype.card d : ℝ)) :
    ActPair_exa (d := d) (rmsRow ε) (rmsInv ε) Ω := by
  have hD : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 Fintype.card_pos
  have hent : ∀ (n : d → ℝ) (i : d), AnalyticAt ℝ (fun n : d → ℝ => n i) n := fun n i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) i).analyticAt n
  have hdot : ∀ n : d → ℝ, AnalyticAt ℝ (fun n : d → ℝ => n ⬝ᵥ n) n := fun n =>
    Finset.analyticAt_fun_sum _ fun i _ => (hent n i).mul (hent n i)
  have hinv : AnalyticOnNhd ℝ (rmsInv (d := d) ε) Ω := by
    intro n hn
    have h1 : 0 < 1 - n ⬝ᵥ n / (Fintype.card d : ℝ) := sub_pos.2 ((div_lt_one hD).2 (hΩ n hn))
    have h2 : AnalyticAt ℝ (fun n : d → ℝ => ε / (1 - n ⬝ᵥ n / (Fintype.card d : ℝ))) n :=
      analyticAt_const.fun_div (analyticAt_const.fun_sub (hdot n).div_const) h1.ne'
    have h3 : AnalyticAt ℝ
        (fun n : d → ℝ => Real.sqrt (ε / (1 - n ⬝ᵥ n / (Fintype.card d : ℝ)))) n :=
      (analyticAt_sqrt_exa (div_pos hε h1)).comp
        (f := fun n : d → ℝ => ε / (1 - n ⬝ᵥ n / (Fintype.card d : ℝ))) h2
    exact h3.fun_smul analyticAt_id
  refine ⟨?_, hinv, ?_, ?_⟩
  · -- `rmsRow ε` is analytic
    intro n _
    have h1 : 0 < n ⬝ᵥ n / (Fintype.card d : ℝ) + ε :=
      add_pos_of_nonneg_of_pos (div_nonneg (dotProduct_self_nonneg_exa n) hD.le) hε
    have h2 : AnalyticAt ℝ (fun n : d → ℝ => n ⬝ᵥ n / (Fintype.card d : ℝ) + ε) n :=
      (hdot n).div_const.fun_add analyticAt_const
    have h3 : AnalyticAt ℝ (fun n : d → ℝ => Real.sqrt (n ⬝ᵥ n / (Fintype.card d : ℝ) + ε)) n :=
      (analyticAt_sqrt_exa h1).comp
        (f := fun n : d → ℝ => n ⬝ᵥ n / (Fintype.card d : ℝ) + ε) h2
    exact (h3.fun_inv (Real.sqrt_pos.2 h1).ne').fun_smul analyticAt_id
  · -- `rmsRow ε (rmsInv ε n) = n`
    intro n hn
    have h1 : 0 < 1 - n ⬝ᵥ n / (Fintype.card d : ℝ) := sub_pos.2 ((div_lt_one hD).2 (hΩ n hn))
    have h2 := div_pos hε h1
    have h3 := Real.sq_sqrt h2.le
    have h4 : (rmsInv ε n ⬝ᵥ rmsInv ε n) / (Fintype.card d : ℝ) + ε
        = ε / (1 - n ⬝ᵥ n / (Fintype.card d : ℝ)) := by
      simp only [rmsInv, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [← mul_assoc, ← sq, h3, mul_div_assoc]
      have h5 := h1.ne'
      generalize n ⬝ᵥ n / (Fintype.card d : ℝ) = q at h5 ⊢
      field_simp
      ring
    unfold rmsRow
    rw [h4]
    simp only [rmsInv]
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 h2).ne', one_smul]
  · -- the derivative along `x`, times `x`
    intro n hn x
    obtain ⟨c, hc, hc'⟩ := hasDerivAt_factor_exa hε hD (hΩ n hn)
    have h1 : HasDerivAt (fun s : ℝ => n + s • x) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add n
    have h2 : HasDerivAt (fun s : ℝ => rmsInv ε (n + s • x)) (fderiv ℝ (rmsInv ε) n x) 0 :=
      (hinv n hn).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    have h3 : HasDerivAt (fun s : ℝ => x ⬝ᵥ rmsInv ε (n + s • x))
        (x ⬝ᵥ fderiv ℝ (rmsInv ε) n x) 0 :=
      HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 h2 i).const_mul (x i)
    -- the same function, written with the factor
    have h4 : HasDerivAt (fun s : ℝ => n ⬝ᵥ n + 2 * s * (n ⬝ᵥ x) + s ^ 2 * (x ⬝ᵥ x))
        (2 * (n ⬝ᵥ x)) 0 := by
      have e1 := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (n ⬝ᵥ x)).const_add (n ⬝ᵥ n)
      have e2 := ((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const (x ⬝ᵥ x)
      simpa using e1.fun_add e2
    have h5 : HasDerivAt (fun s : ℝ => x ⬝ᵥ n + s * (x ⬝ᵥ x)) (x ⬝ᵥ x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (x ⬝ᵥ x)).const_add (x ⬝ᵥ n)
    have h6 := (hc'.comp_of_eq (0 : ℝ) h4 (by simp)).fun_mul h5
    have h7 : (fun s : ℝ => x ⬝ᵥ rmsInv ε (n + s • x)) = fun s : ℝ =>
        ((fun s => Real.sqrt (ε / (1 - s / (Fintype.card d : ℝ)))) ∘ fun s : ℝ =>
          n ⬝ᵥ n + 2 * s * (n ⬝ᵥ x) + s ^ 2 * (x ⬝ᵥ x)) s * (x ⬝ᵥ n + s * (x ⬝ᵥ x)) := by
      funext s
      have e : (n + s • x) ⬝ᵥ (n + s • x)
          = n ⬝ᵥ n + 2 * s * (n ⬝ᵥ x) + s ^ 2 * (x ⬝ᵥ x) := by
        simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_comm x n]
        ring
      simp only [rmsInv, dotProduct_smul, dotProduct_add, smul_eq_mul, e, Function.comp_apply]
    rw [h7] at h3
    rw [h3.unique h6]
    have h8 : 0 ≤ c * (2 * (n ⬝ᵥ x)) * (x ⬝ᵥ n) := by
      rw [dotProduct_comm x n]
      nlinarith [mul_nonneg hc (mul_self_nonneg (n ⬝ᵥ x))]
    simp only [Function.comp_apply, zero_mul, add_zero]
    exact add_nonneg h8 (mul_nonneg (Real.sqrt_nonneg _) (dotProduct_self_nonneg_exa x))

/-- A small ball of words, which avoids `0` and lies in the ball `|n|² < d`. -/
private lemma exists_ball_exa [Nonempty d] : ∃ Ω : Set (d → ℝ), IsOpen Ω ∧ Convex ℝ Ω ∧
    Ω.Nonempty ∧ (∀ u ∈ Ω, u ≠ 0) ∧ ∀ n ∈ Ω, n ⬝ᵥ n < (Fintype.card d : ℝ) := by
  have h0 : ∀ n ∈ Metric.ball (fun _ : d => (1 / 2 : ℝ)) (1 / 4), ∀ i, 0 < n i ∧ n i < 1 := by
    intro n hn i
    have h1 := (dist_le_pi_dist n (fun _ : d => (1 / 2 : ℝ)) i).trans_lt (Metric.mem_ball.1 hn)
    rw [Real.dist_eq, abs_lt] at h1
    constructor <;> linarith [h1.1, h1.2]
  refine ⟨Metric.ball (fun _ => 1 / 2) (1 / 4), Metric.isOpen_ball, convex_ball _ _,
    ⟨_, Metric.mem_ball_self (by norm_num)⟩, fun u hu h => ?_, fun n hn => ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty d›
    have h1 := (h0 u hu i).1
    rw [h] at h1
    exact lt_irrefl _ h1
  · have h1 : n ⬝ᵥ n < ∑ _i : d, (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by
        nlinarith [(h0 n hn i).1, (h0 n hn i).2]
    simpa using h1

/-- The derivative of `jj` is the inverse of the derivative of `χr`. -/
private lemma ActPair_exa.fderiv_inv {χr jj : (d → ℝ) → (d → ℝ)} {Ω : Set (d → ℝ)}
    (h : ActPair_exa χr jj Ω) (hΩ : IsOpen Ω) {n : d → ℝ} (hn : n ∈ Ω) (x : d → ℝ) :
    fderiv ℝ jj n (fderiv ℝ χr (jj n) x) = x := by
  have h1 : HasFDerivAt (fun n => χr (jj n)) ((fderiv ℝ χr (jj n)).comp (fderiv ℝ jj n)) n :=
    (h.chi _ (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp n
      (h.inv n hn).differentiableAt.hasFDerivAt
  have h2 : HasFDerivAt (fun n => χr (jj n)) (ContinuousLinearMap.id ℝ (d → ℝ)) n :=
    (hasFDerivAt_id n).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ.mem_nhds hn) fun m hm => h.left m hm)
  have h3 := congrArg ContinuousLinearMap.toLinearMap (h1.unique h2)
  have h4 : (fderiv ℝ jj n).toLinearMap * (fderiv ℝ χr (jj n)).toLinearMap = 1 :=
    mul_eq_one_comm.1 h3
  exact LinearMap.congr_fun h4 x

end Activation

/-! ### The directions that are flat for free attention weights -/

section Flat

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- An analytic family of linear maps that is injective at one point is injective on a dense
set. -/
private lemma dense_injective_exa {DR : X → X →L[ℝ] F} (hDR : AnalyticOnNhd ℝ DR Set.univ)
    (hinj : ∃ h, Function.Injective (DR h)) : Dense {h | Function.Injective (DR h)} := by
  obtain ⟨h₀, hh₀⟩ := hinj
  obtain ⟨B, hB⟩ := (DR h₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hh₀)
  let b := Module.finBasis ℝ X
  -- the determinant of `B DR(h)`
  let f : X → ℝ := fun h => (LinearMap.toMatrix b b (B ∘ₗ (DR h).toLinearMap)).det
  have hf : AnalyticOnNhd ℝ f Set.univ := by
    simp only [f, Matrix.det_apply']
    refine Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => ?_)
    have h1 : (fun h => LinearMap.toMatrix b b (B ∘ₗ (DR h).toLinearMap) (σ i) i)
        = fun h => (((LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (σ i)) ∘ₗ b.equivFun.toLinearMap
          ∘ₗ B).toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ F (b i))) (DR h) := by
      funext h
      rw [LinearMap.toMatrix_apply]
      rfl
    rw [h1]
    exact (ContinuousLinearMap.analyticOnNhd _ _).comp hDR (Set.mapsTo_univ _ _)
  have hf0 : f h₀ = 1 := by
    show (LinearMap.toMatrix b b (B ∘ₗ (DR h₀).toLinearMap)).det = 1
    rw [hB, LinearMap.toMatrix_id, Matrix.det_one]
  intro h₁
  rw [mem_closure_iff_frequently]
  intro hev
  have h2 : f =ᶠ[𝓝 h₁] 0 := by
    filter_upwards [hev] with h hh
    by_contra hne
    refine hh fun x y hxy => ?_
    have h3 : IsUnit (B ∘ₗ (DR h).toLinearMap) := by
      rw [LinearMap.isUnit_iff_isUnit_det, ← LinearMap.det_toMatrix b]
      exact isUnit_iff_ne_zero.2 hne
    have h4 := ((Module.End.isUnit_iff _).1 h3).1
    exact h4 (congrArg B hxy)
  have h3 := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ h₁) h2 (Set.mem_univ h₀)
  rw [hf0] at h3
  exact one_ne_zero h3

/-- An analytic map with an injective derivative is open near the point. -/
private lemma map_nhds_exa {g : X → X} {x : X} (hg : AnalyticAt ℝ g x)
    (hinj : Function.Injective (fderiv ℝ g x)) : map g (𝓝 x) = 𝓝 (g x) := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  refine hg.hasStrictFDerivAt.map_nhds_eq_of_surj ?_
  exact LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hinj)

/-- The solution of a linear system that depends analytically on a point. -/
private lemma exists_solution_exa {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {M : Z → X →L[ℝ] X} {r : Z → X} {z₀ : Z} (hM : AnalyticAt ℝ M z₀) (hr : AnalyticAt ℝ r z₀)
    (hinj : Function.Injective (M z₀)) :
    ∃ w : Z → X, AnalyticAt ℝ w z₀ ∧ ∀ᶠ z in 𝓝 z₀, ∀ x, M z x = r z → x = w z := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  have hu : IsUnit (M z₀) := ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (M z₀).toLinearMap)).1 hinj⟩
  obtain ⟨m, hm⟩ := hu
  have h1 : AnalyticAt ℝ (fun z => Ring.inverse (M z)) z₀ := by
    have h2 := analyticAt_inverse (𝕜 := ℝ) m
    rw [hm] at h2
    exact h2.comp (g := Ring.inverse) (f := M) hM
  refine ⟨fun z => Ring.inverse (M z) (r z),
    ((ContinuousLinearMap.id ℝ (X →L[ℝ] X)).analyticAt_bilinear
      (Ring.inverse (M z₀), r z₀)).comp₂ h1 hr, ?_⟩
  have h3 : ∀ᶠ z in 𝓝 z₀, IsUnit (M z) :=
    hM.continuousAt.eventually (hm ▸ Units.nhds m)
  filter_upwards [h3] with z hz x hx
  rw [← hx]
  exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ hz) x).symm

variable {T : Type u} {d : Type*} [Fintype T] [DecidableEq T] [Fintype d]

omit [DecidableEq T] [Fintype d] in
/-- A map that acts on every row and is open near every row is open. -/
private lemma map_nhds_rows_exa {φ : (d → ℝ) → (d → ℝ)} {h : T → d → ℝ}
    (hφ : ∀ t, map φ (𝓝 (h t)) = 𝓝 (φ (h t))) :
    map (fun (k : T → d → ℝ) t => φ (k t)) (𝓝 h) = 𝓝 fun t => φ (h t) := by
  rw [nhds_pi, nhds_pi, ← funext hφ]
  exact map_piMap_pi_finite (fun _ => φ) fun t => 𝓝 (h t)

/-- **The change of a row of `h₁` is a function `γ` of the row,** analytic near one row: from the
contexts in which every token attends to itself only. -/
private lemma exists_change_exa {DR : (T → d → ℝ) → (T → d → ℝ) →L[ℝ] F}
    {PR : (T → d → ℝ) → F} (hDR : AnalyticOnNhd ℝ DR Set.univ)
    (hPR : AnalyticOnNhd ℝ PR Set.univ) (hinj : ∃ h, Function.Injective (DR h))
    {φ φd : (d → ℝ) → (d → ℝ)} {Ω' : Set (d → ℝ)} (hΩ' : IsOpen Ω') (hne : Ω'.Nonempty)
    (hφ : AnalyticOnNhd ℝ φ Ω') (hφ' : ∀ n ∈ Ω', Function.Injective (fderiv ℝ φ n))
    (hid : ∀ h : T → d → ℝ, (∀ t, h t ∈ Ω') →
      DR (fun t => φ (h t)) (fun t => φd (h t)) + PR (fun t => φ (h t)) = 0) (t : T) :
    ∃ n₀ ∈ Ω', ∃ γ : (d → ℝ) → (d → ℝ), AnalyticAt ℝ γ (φ n₀) ∧
      ∀ᶠ n in 𝓝 n₀, γ (φ n) = φd n := by
  obtain ⟨n₁, hn₁⟩ := hne
  -- a context at which `DR` is injective
  obtain ⟨h, hh, hhΩ⟩ : ∃ h : T → d → ℝ, Function.Injective (DR fun t => φ (h t)) ∧
      ∀ t, h t ∈ Ω' := by
    have h1 := mem_closure_iff_frequently.1 (dense_injective_exa hDR hinj fun _ : T => φ n₁)
    rw [← map_nhds_rows_exa (h := fun _ : T => n₁)
      fun _ => map_nhds_exa (hφ n₁ hn₁) (hφ' n₁ hn₁), frequently_map] at h1
    have h2 : ∀ᶠ h : T → d → ℝ in 𝓝 fun _ => n₁, ∀ t, h t ∈ Ω' :=
      eventually_all.2 fun t =>
        (continuous_apply t).continuousAt.eventually (hΩ'.mem_nhds hn₁)
    exact (h1.and_eventually h2).exists
  set k₀ : T → d → ℝ := fun t => φ (h t) with hk₀
  -- near it the change `ḣ₁` is an analytic function of `h₁`
  obtain ⟨B, hB⟩ := (DR k₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hh)
  set BC : F →L[ℝ] (T → d → ℝ) := LinearMap.toContinuousLinearMap B with hBC
  obtain ⟨w, hw, hw'⟩ := exists_solution_exa (M := fun k => BC.comp (DR k))
    (r := fun k => -BC (PR k)) (z₀ := k₀)
    (((ContinuousLinearMap.compL ℝ (T → d → ℝ) F (T → d → ℝ) BC).analyticAt _).comp
      (hDR k₀ (Set.mem_univ _)))
    ((BC.analyticAt _).comp (hPR k₀ (Set.mem_univ _))).neg
    (fun x y hxy => by
      have e1 : B (DR k₀ x) = x := LinearMap.congr_fun hB x
      have e2 : B (DR k₀ y) = y := LinearMap.congr_fun hB y
      rw [← e1, ← e2]
      exact hxy)
  -- the row `t` varies, the other rows are fixed
  have hup : ∀ v, AnalyticAt ℝ (fun v : d → ℝ => Function.update k₀ t v) v := by
    intro v
    refine analyticAt_pi_iff.2 fun t' => ?_
    by_cases ht : t' = t
    · subst ht
      simp only [Function.update_self]
      exact analyticAt_id
    · simp only [Function.update_of_ne ht]
      exact analyticAt_const
  have hk : Function.update k₀ t (φ (h t)) = k₀ := Function.update_eq_self t k₀
  have hcw : AnalyticAt ℝ (fun v => w (Function.update k₀ t v)) (φ (h t)) :=
    AnalyticAt.comp_of_eq hw (hup _) hk
  refine ⟨h t, hhΩ t, fun v => w (Function.update k₀ t v) t, analyticAt_pi_iff.1 hcw t, ?_⟩
  have hcont : Tendsto (fun n => Function.update k₀ t (φ n)) (𝓝 (h t)) (𝓝 k₀) := by
    have h1 : ContinuousAt (fun n => Function.update k₀ t (φ n)) (h t) :=
      (hup _).continuousAt.comp (hφ _ (hhΩ t)).continuousAt
    have h2 := h1.tendsto
    rwa [hk] at h2
  filter_upwards [hcont.eventually hw', hΩ'.mem_nhds (hhΩ t)] with n hn hnΩ
  -- the context `h` with the word `n` at the token `t`
  have e1 : (fun t' => φ (Function.update h t n t')) = Function.update k₀ t (φ n) := by
    funext t'
    by_cases ht : t' = t
    · subst ht; simp
    · simp [Function.update_of_ne ht, hk₀]
  have e2 := hid (Function.update h t n) fun t' => by
    by_cases ht : t' = t
    · subst ht; simpa using hnΩ
    · simpa [Function.update_of_ne ht] using hhΩ t'
  rw [e1] at e2
  have e3 := hn (fun t' => φd (Function.update h t n t')) (by
    show BC (DR _ _) = -BC (PR _)
    rw [← map_neg, eq_neg_of_add_eq_zero_left e2])
  have e4 := congrFun e3 t
  simp only [Function.update_self] at e4
  exact e4.symm

end Flat

/-! ### Two tokens -/

section Pair

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {T : Type u} {d : Type*} [Fintype T] [DecidableEq T] [Fintype d]

private lemma eq_zero_of_dotProduct_self_exa {x : d → ℝ} (h : x ⬝ᵥ x ≤ 0) : x = 0 :=
  dotProduct_self_eq_zero.1 (le_antisymm h (dotProduct_self_nonneg_exa x))

/-- The rows of `h₁` when the token `t` moves by `L (h s - h t)`: an open map. -/
private lemma map_nhds_pair_exa {φ : (d → ℝ) → (d → ℝ)} {L : (d → ℝ) →L[ℝ] (d → ℝ)}
    (hL : ∀ x : d → ℝ, x ⬝ᵥ x ≤ x ⬝ᵥ L x → x = 0) {t s : T} (hts : s ≠ t) {h : T → d → ℝ}
    (hφ : ∀ t, AnalyticAt ℝ φ (h t))
    (hφ' : ∀ t, ∀ x : d → ℝ, x ⬝ᵥ x ≤ x ⬝ᵥ fderiv ℝ φ (h t) x) :
    map (fun (h : T → d → ℝ) => Function.update (fun t' => φ (h t')) t
      (φ (h t) + L (h s - h t))) (𝓝 h)
      = 𝓝 (Function.update (fun t' => φ (h t')) t (φ (h t) + L (h s - h t))) := by
  have hpr : ∀ t', AnalyticAt ℝ (fun h : T → d → ℝ => h t') h := fun t' =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) t').analyticAt h
  have hφp : ∀ t', AnalyticAt ℝ (fun h : T → d → ℝ => φ (h t')) h := fun t' =>
    AnalyticAt.comp (g := φ) (f := fun h : T → d → ℝ => h t') (hφ t') (hpr t')
  have hLp : AnalyticAt ℝ (fun h : T → d → ℝ => L (h s - h t)) h :=
    AnalyticAt.comp (g := L) (f := fun h : T → d → ℝ => h s - h t) (L.analyticAt _)
      ((hpr s).sub (hpr t))
  have hΦ : AnalyticAt ℝ (fun (h : T → d → ℝ) => Function.update (fun t' => φ (h t')) t
      (φ (h t) + L (h s - h t))) h := by
    refine analyticAt_pi_iff.2 fun t' => ?_
    by_cases ht : t' = t
    · subst ht
      simp only [Function.update_self]
      exact (hφp t').add hLp
    · simp only [Function.update_of_ne ht]
      exact hφp t'
  refine map_nhds_exa hΦ ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
  -- the derivative along `x`, row by row
  have h1 : HasDerivAt (fun r : ℝ => h + r • x) x 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add h
  have h2 := hΦ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  rw [hx] at h2
  have h3 := hasDerivAt_pi.1 h2
  have h4 : ∀ t', HasDerivAt (fun r : ℝ => φ (h t' + r • x t'))
      (fderiv ℝ φ (h t') (x t')) 0 := fun t' => by
    have e1 : HasDerivAt (fun r : ℝ => h t' + r • x t') (x t') 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x t')).const_add (h t')
    exact (hφ t').differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) e1 (by simp)
  have h5 : ∀ t', t' ≠ t → x t' = 0 := by
    intro t' ht
    have e1 := h3 t'
    simp only [Function.comp_def, Function.update_of_ne ht] at e1
    have e2 := (h4 t').unique e1
    have e3 := hφ' t' (x t')
    rw [e2] at e3
    exact eq_zero_of_dotProduct_self_exa (e3.trans (by simp))
  have h6 : x t = 0 := by
    have e1 := h3 t
    simp only [Function.comp_def, Function.update_self] at e1
    have e2 : HasDerivAt (fun r : ℝ => L ((h s + r • x s) - (h t + r • x t)))
        (L (x s - x t)) 0 := by
      have e3 : HasDerivAt (fun r : ℝ => (h s + r • x s) - (h t + r • x t)) (x s - x t) 0 := by
        have e4 := ((hasDerivAt_id (0 : ℝ)).smul_const (x s)).const_add (h s)
        have e5 := ((hasDerivAt_id (0 : ℝ)).smul_const (x t)).const_add (h t)
        simpa using e4.fun_sub e5
      exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) e3
    have e3 := ((h4 t).fun_add e2).unique e1
    rw [h5 s hts, zero_sub, map_neg] at e3
    have e4 : fderiv ℝ φ (h t) (x t) = L (x t) := by
      simpa [← sub_eq_add_neg, sub_eq_zero] using e3
    have e5 := hφ' t (x t)
    rw [e4] at e5
    exact hL _ e5
  funext t'
  by_cases ht : t' = t
  · subst ht; exact h6
  · exact h5 t' ht

/-- **The change of the token `t`** that attends to another token is `γ` of its row. -/
private lemma pair_change_exa {DR : (T → d → ℝ) → (T → d → ℝ) →L[ℝ] F}
    {PR : (T → d → ℝ) → F} (hDR : AnalyticOnNhd ℝ DR Set.univ)
    (hinj : ∃ h, Function.Injective (DR h)) {φ : (d → ℝ) → (d → ℝ)} {O : Set (d → ℝ)}
    (hO : IsOpen O) (hφ : AnalyticOnNhd ℝ φ O)
    (hφ' : ∀ n ∈ O, ∀ x : d → ℝ, x ⬝ᵥ x ≤ x ⬝ᵥ fderiv ℝ φ n x)
    {L : (d → ℝ) →L[ℝ] (d → ℝ)} (hL : ∀ x : d → ℝ, x ⬝ᵥ x ≤ x ⬝ᵥ L x → x = 0) {t s : T}
    (hts : s ≠ t) {V : Set (d → ℝ)} (hV : IsOpen V) {γ φd : (d → ℝ) → (d → ℝ)}
    (hγ : ContinuousOn γ V)
    (hR : ∀ k : T → d → ℝ, (∀ t, k t ∈ V) → DR k (fun t => γ (k t)) + PR k = 0)
    (hφV : ∀ n ∈ O, φ n ∈ V) (hpt : ∀ n ∈ O, ∀ n' ∈ O, φ n + L (n' - n) ∈ V)
    (hφd : ∀ n ∈ O, γ (φ n) = φd n) {hc : (d → ℝ) → (d → ℝ) → (d → ℝ)}
    (hcc : ∀ n ∈ O, ∀ n' ∈ O, ContinuousAt (fun p : (d → ℝ) × (d → ℝ) => hc p.1 p.2) (n, n'))
    (hid : ∀ h : T → d → ℝ, (∀ t, h t ∈ O) →
      DR (Function.update (fun t' => φ (h t')) t (φ (h t) + L (h s - h t)))
          (Function.update (fun t' => φd (h t')) t (φd (h t) + hc (h t) (h s)))
        + PR (Function.update (fun t' => φ (h t')) t (φ (h t) + L (h s - h t))) = 0)
    {h : T → d → ℝ} (hh : ∀ t, h t ∈ O) :
    γ (φ (h t) + L (h s - h t)) = γ (φ (h t)) + hc (h t) (h s) := by
  have h1 := mem_closure_iff_frequently.1 (dense_injective_exa hDR hinj
    (Function.update (fun t' => φ (h t')) t (φ (h t) + L (h s - h t))))
  rw [← map_nhds_pair_exa hL hts (fun t => hφ _ (hh t)) (fun t => hφ' _ (hh t)),
    frequently_map] at h1
  have h2 : ∀ᶠ k : T → d → ℝ in 𝓝 h, ∀ t, k t ∈ O := eventually_all.2 fun t =>
    (continuous_apply t).continuousAt.eventually (hO.mem_nhds (hh t))
  -- where `DR` is injective the two changes agree
  have h3 : ∃ᶠ k : T → d → ℝ in 𝓝 h, γ (φ (k t) + L (k s - k t))
      - (γ (φ (k t)) + hc (k t) (k s)) ∈ ({0} : Set (d → ℝ)) := by
    refine (h1.and_eventually h2).mono fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := hk
    have e1 := hR (Function.update (fun t' => φ (k t')) t (φ (k t) + L (k s - k t))) fun t' => by
      by_cases ht : t' = t
      · subst ht; simpa using hpt _ (hk2 t') _ (hk2 s)
      · simpa [Function.update_of_ne ht] using hφV _ (hk2 t')
    have e2 := congrFun (hk1 (add_right_cancel (e1.trans (hid k hk2).symm))) t
    simp only [Function.update_self] at e2
    rw [Set.mem_singleton_iff, sub_eq_zero, e2, hφd _ (hk2 t)]
  -- both are continuous
  have hpr : ∀ t', ContinuousAt (fun h : T → d → ℝ => h t') h := fun t' =>
    (continuous_apply t').continuousAt
  have hφc : ContinuousAt (fun h : T → d → ℝ => φ (h t)) h :=
    ContinuousAt.comp (g := φ) (f := fun h : T → d → ℝ => h t) (hφ _ (hh t)).continuousAt (hpr t)
  have hLc : ContinuousAt (fun h : T → d → ℝ => L (h s - h t)) h :=
    ContinuousAt.comp (g := L) (f := fun h : T → d → ℝ => h s - h t) L.continuous.continuousAt
      ((hpr s).sub (hpr t))
  have c1 : ContinuousAt (fun h : T → d → ℝ => γ (φ (h t) + L (h s - h t))) h :=
    ContinuousAt.comp (g := γ) (f := fun h : T → d → ℝ => φ (h t) + L (h s - h t))
      (hγ.continuousAt (hV.mem_nhds (hpt _ (hh t) _ (hh s)))) (hφc.add hLc)
  have c2 : ContinuousAt (fun h : T → d → ℝ => γ (φ (h t))) h :=
    ContinuousAt.comp (g := γ) (f := fun h : T → d → ℝ => φ (h t))
      (hγ.continuousAt (hV.mem_nhds (hφV _ (hh t)))) hφc
  have c3 : ContinuousAt (fun h : T → d → ℝ => hc (h t) (h s)) h :=
    ContinuousAt.comp (g := fun p : (d → ℝ) × (d → ℝ) => hc p.1 p.2)
      (f := fun h : T → d → ℝ => (h t, h s)) (hcc _ (hh t) _ (hh s)) ((hpr t).prodMk (hpr s))
  exact sub_eq_zero.1 (Set.mem_singleton_iff.1
    (isClosed_singleton.mem_of_frequently_of_tendsto h3 (c1.sub (c2.add c3)).tendsto))

/-- The change of the heads is continuous in the weights, the words and their changes. -/
private lemma continuous_headsChange_exa {H : Type*} [Fintype H]
    (P Cd Γ Γd Γ0 Γd0 : H → Matrix d d ℝ) :
    Continuous fun q : (H → ℝ) × (d → ℝ) × (d → ℝ) × (d → ℝ) × (d → ℝ) =>
      headsChange P Cd Γ Γd Γ0 Γd0 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  unfold headsChange scoreChange
  fun_prop

variable {H dh : Type*} [DecidableEq d] [Fintype H] [DecidableEq H]

omit [Fintype H] in
private lemma vecMul_blockProj_exa (e : d ≃ H × dh) (x : d → ℝ) (i : H) (k : d) :
    (x ᵥ* blockProj e i) k = if (e k).1 = i then x k else 0 := by
  rw [blockProj, Matrix.vecMul_diagonal]
  split_ifs <;> simp

/-- With weights less than `1` the token keeps a part of its own row. -/
private lemma eq_zero_of_weights_exa (e : d ≃ H × dh) {ω : H → ℝ} (hω : ∀ i, ω i < 1)
    {x : d → ℝ} (h : x ⬝ᵥ x ≤ x ⬝ᵥ ∑ i, ω i • (x ᵥ* blockProj e i)) : x = 0 := by
  have h1 : ∀ k, (∑ i, ω i • (x ᵥ* blockProj e i)) k = ω (e k).1 * x k := by
    intro k
    simp only [Finset.sum_apply, Pi.smul_apply, vecMul_blockProj_exa, smul_eq_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h2 : ∑ k, (1 - ω (e k).1) * (x k * x k) ≤ 0 := by
    have e1 : ∑ k, (1 - ω (e k).1) * (x k * x k)
        = x ⬝ᵥ x - x ⬝ᵥ ∑ i, ω i • (x ᵥ* blockProj e i) := by
      simp only [dotProduct, h1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e1]
    exact sub_nonpos.2 h
  have h3 : ∀ k ∈ Finset.univ, 0 ≤ (1 - ω (e k).1) * (x k * x k) := fun k _ =>
    mul_nonneg (sub_nonneg.2 (hω _).le) (mul_self_nonneg _)
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg h3).1 (le_antisymm h2 (Finset.sum_nonneg h3))
  funext k
  have h5 := (mul_eq_zero.1 (h4 k (Finset.mem_univ k))).resolve_left (sub_pos.2 (hω _)).ne'
  exact mul_self_eq_zero.1 h5

end Pair

/-! ### One flat direction: a change of basis before and after the first block -/

section Direction

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {T : Type u} {d : Type*} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]
  {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {sees : T → T → Prop} [DecidableRel sees]

omit [DecidableEq T] [Fintype d] [DecidableEq d] in
/-- A property that holds near a row holds for all rows near a matrix with this row. -/
private lemma eventually_rows_exa {p : (d → ℝ) → Prop} {n₀ : d → ℝ} (hp : ∀ᶠ n in 𝓝 n₀, p n) :
    ∀ᶠ k : T → d → ℝ in 𝓝 fun _ => n₀, ∀ t, p (k t) := by
  refine eventually_all.2 fun t => ?_
  have h1 : ContinuousAt (fun k : T → d → ℝ => k t) fun _ => n₀ :=
    (continuous_apply t).continuousAt
  exact h1.eventually hp

omit [DecidableEq H] in
/-- The free weights of a pair of tokens lie in the ball of radius `2`. -/
private lemma pairWeight_mem_ball_exa (t s : T) {ω : H → ℝ} (hω : ∀ i, ω i ∈ Set.Icc (0 : ℝ) 1) :
    pairWeight sees t s ω ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2 := by
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => ?_) one_lt_two
  unfold pairWeight
  split_ifs
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(hω i).1], (hω i).2⟩
  · rw [norm_zero]; exact zero_le_one

/-- **A direction that is flat for all contexts with words in `Ω'` and all attention weights.** Here
`sk n` is what the skip adds at the word `n`, `δ` is the change of the words, `Cd` and `Γd` those of
the products and of the score matrices, and `DR h`, `PR h` are the derivatives of the network after
the first block, in `h` and along the direction of its weights. -/
private lemma flat_direction_exa [Nonempty dh] (e : d ≃ H × dh) {sk : (d → ℝ) → (d → ℝ)}
    {Ω' : Set (d → ℝ)} (hΩ' : IsOpen Ω') (hne : Ω'.Nonempty) (hsk : AnalyticOnNhd ℝ sk Ω')
    (hpos : ∀ n ∈ Ω', ∀ x : d → ℝ, 0 ≤ x ⬝ᵥ fderiv ℝ sk n x)
    (hj : sk = (fun _ => 0) ∨ sk = id ∨ ∃ ε : ℝ, 0 < ε ∧
      (∀ n ∈ Ω', n ⬝ᵥ n < (Fintype.card d : ℝ)) ∧ sk = rmsInv ε)
    {DR : (T → d → ℝ) → (T → d → ℝ) →L[ℝ] F} {PR : (T → d → ℝ) → F}
    (hDR : AnalyticOnNhd ℝ DR Set.univ) (hPR : AnalyticOnNhd ℝ PR Set.univ)
    (hinj : ∃ h, Function.Injective (DR h)) {Γ Γd : H → T → T → Matrix d d ℝ}
    {Cd : H → Matrix d d ℝ} {t : T} {S : Set T} (hS : ∀ s ∈ S, s ≠ t ∧ sees t s) {s₁ : T}
    (hs₁ : s₁ ∈ S) (hQ : ∀ g : d → ℝ, (∀ i, g ᵥ* Γ i t s₁ = 0) → g = 0)
    (hK : ∀ y : d → ℝ, (∀ i, Γ i t s₁ *ᵥ y = 0) → y = 0) {δ : (d → ℝ) → (d → ℝ)}
    (hflat : ∀ h : T → d → ℝ, (∀ t, h t ∈ Ω') → ∀ y ∈ Metric.ball (0 : H → OffDiag sees → ℝ) 2,
      DR (fun t' => sk (h t') + headsOut (blockProj e) (offWeights sees y) h t')
          (fun t' => fderiv ℝ sk (h t') (δ (h t'))
            + pairHeadsDot Γ (blockProj e) Γd Cd (offWeights sees y) (fun t => δ (h t)) h t')
        + PR (fun t' => sk (h t') + headsOut (blockProj e) (offWeights sees y) h t') = 0) :
    ∃ A Z : Matrix d d ℝ, (∀ h : T → d → ℝ, DR h (fun t => h t ᵥ* Z) + PR h = 0) ∧
      (∀ i, Cd i = blockProj e i * Z - A * blockProj e i) ∧
      (∀ s ∈ S, ∀ i, Γd i t s = -(A * Γ i t s + Γ i t s * Aᵀ)) ∧ (sk = (fun _ => 0) ∨ Z = A) := by
  have hP := sum_blockProj e
  let φ : (d → ℝ) → (d → ℝ) := fun n => sk n + n
  let φd : (d → ℝ) → (d → ℝ) := fun n => fderiv ℝ sk n (δ n) + δ n + n ᵥ* ∑ i, Cd i
  let hc : T → (H → ℝ) → (d → ℝ) → (d → ℝ) → (d → ℝ) := fun s ω n n' =>
    headsChange (blockProj e) Cd (fun i => Γ i t s) (fun i => Γd i t s) (fun i => Γ i t t)
      (fun i => Γd i t t) ω n n' (δ n) (δ n')
  have hφ : AnalyticOnNhd ℝ φ Ω' := fun n hn => (hsk n hn).fun_add analyticAt_id
  have hφ' : ∀ n ∈ Ω', ∀ x : d → ℝ, x ⬝ᵥ x ≤ x ⬝ᵥ fderiv ℝ φ n x := by
    intro n hn x
    have e1 : HasFDerivAt φ (fderiv ℝ sk n + ContinuousLinearMap.id ℝ (d → ℝ)) n :=
      (hsk n hn).differentiableAt.hasFDerivAt.add (hasFDerivAt_id n)
    rw [e1.fderiv]
    show x ⬝ᵥ x ≤ x ⬝ᵥ (fderiv ℝ sk n x + x)
    rw [dotProduct_add]
    linarith [hpos n hn x]
  have hφi : ∀ n ∈ Ω', Function.Injective (fderiv ℝ φ n) := fun n hn =>
    (injective_iff_map_eq_zero _).2 fun x hx => by
      have e1 := hφ' n hn x
      rw [hx, dotProduct_zero] at e1
      exact eq_zero_of_dotProduct_self_exa e1
  -- the identity for the contexts in which `t` attends to itself and to `s`
  have hpair : ∀ h : T → d → ℝ, (∀ t, h t ∈ Ω') → ∀ s ∈ S, ∀ ω : H → ℝ,
      (∀ i, ω i ∈ Set.Icc (0 : ℝ) 1) →
      DR (Function.update (fun t' => φ (h t')) t
            (φ (h t) + ∑ i, ω i • ((h s - h t) ᵥ* blockProj e i)))
          (Function.update (fun t' => φd (h t')) t (φd (h t) + hc s ω (h t) (h s)))
        + PR (Function.update (fun t' => φ (h t')) t
            (φ (h t) + ∑ i, ω i • ((h s - h t) ᵥ* blockProj e i))) = 0 := by
    intro h hh s hs ω hω
    have e1 := hflat h hh _ (pairWeight_mem_ball_exa (sees := sees) t s hω)
    have e2 := headsOut_pair hP (hS s hs).1.symm (hS s hs).2 ω h
    have e3 := pairHeadsDot_pair hP Γ Γd Cd (hS s hs).1.symm (hS s hs).2 ω (fun t => δ (h t)) h
    have e4 : (fun t' => sk (h t') + headsOut (blockProj e)
        (offWeights sees (pairWeight sees t s ω)) h t') = Function.update (fun t' => φ (h t')) t
          (φ (h t) + ∑ i, ω i • ((h s - h t) ᵥ* blockProj e i)) := by
      funext t'
      by_cases ht : t' = t
      · subst ht
        rw [Function.update_self, e2.1]
        exact (add_assoc _ _ _).symm
      · rw [Function.update_of_ne ht, e2.2 t' ht]
    have e5 : (fun t' => fderiv ℝ sk (h t') (δ (h t')) + pairHeadsDot Γ (blockProj e) Γd Cd
        (offWeights sees (pairWeight sees t s ω)) (fun t => δ (h t)) h t')
          = Function.update (fun t' => φd (h t')) t (φd (h t) + hc s ω (h t) (h s)) := by
      funext t'
      by_cases ht : t' = t
      · subst ht
        rw [Function.update_self, e3.1]
        simp only [φd, hc, add_assoc]
      · rw [Function.update_of_ne ht, e3.2 t' ht]
        simp only [φd, add_assoc]
    rwa [e4, e5] at e1
  -- every token attends to itself only
  have hself : ∀ h : T → d → ℝ, (∀ t, h t ∈ Ω') →
      DR (fun t => φ (h t)) (fun t => φd (h t)) + PR (fun t => φ (h t)) = 0 := by
    intro h hh
    have e1 := hpair h hh s₁ hs₁ (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩
    have e2 : hc s₁ (fun _ => 0) (h t) (h s₁) = 0 := by simp [hc, headsChange]
    have e3 : ∑ i, (0 : ℝ) • ((h s₁ - h t) ᵥ* blockProj e i) = 0 := by simp
    rw [e2, e3, add_zero, add_zero] at e1
    rwa [Function.update_eq_self t fun t' => φ (h t'),
      Function.update_eq_self t fun t' => φd (h t')] at e1
  obtain ⟨n₀, hn₀, γ, hγ, hγφ⟩ := exists_change_exa hDR hPR hinj hΩ' hne hφ hφi hself t
  -- `δ` is analytic near `n₀`
  have hδ : AnalyticAt ℝ δ n₀ := by
    have h1 : AnalyticAt ℝ (fun n : d → ℝ => n ᵥ* ∑ i, Cd i) n₀ :=
      (LinearMap.toContinuousLinearMap (Matrix.vecMulLinear (∑ i, Cd i))).analyticAt n₀
    obtain ⟨w, hw, hw'⟩ := exists_solution_exa
      (M := fun n => fderiv ℝ sk n + ContinuousLinearMap.id ℝ (d → ℝ))
      (r := fun n => γ (φ n) - n ᵥ* ∑ i, Cd i) (z₀ := n₀)
      ((hsk n₀ hn₀).fderiv.fun_add analyticAt_const)
      ((AnalyticAt.comp (g := γ) (f := φ) hγ (hφ n₀ hn₀)).fun_sub h1)
      ((injective_iff_map_eq_zero _).2 fun x hx => by
        have e1 : x ⬝ᵥ (fderiv ℝ sk n₀ x + x) = 0 := by
          have : fderiv ℝ sk n₀ x + x = 0 := hx
          rw [this, dotProduct_zero]
        rw [dotProduct_add] at e1
        exact eq_zero_of_dotProduct_self_exa (by linarith [hpos n₀ hn₀ x]))
    refine hw.congr ?_
    filter_upwards [hw', hγφ] with n h2 h3
    refine (h2 (δ n) ?_).symm
    show fderiv ℝ sk n (δ n) + δ n = γ (φ n) - n ᵥ* ∑ i, Cd i
    rw [h3]
    exact (add_sub_cancel_right _ _).symm
  -- the identity with `γ`, for all rows near `φ n₀`
  have hR : ∀ᶠ k : T → d → ℝ in 𝓝 fun _ => φ n₀, DR k (fun t => γ (k t)) + PR k = 0 := by
    rw [← map_nhds_rows_exa (h := fun _ : T => n₀)
      fun _ => map_nhds_exa (hφ n₀ hn₀) (hφi n₀ hn₀), eventually_map]
    have h1 : ∀ᶠ h : T → d → ℝ in 𝓝 fun _ => n₀, ∀ t, γ (φ (h t)) = φd (h t) ∧ h t ∈ Ω' :=
      eventually_rows_exa (hγφ.and (hΩ'.mem_nhds hn₀))
    filter_upwards [h1] with h hh
    have e1 : (fun t => γ (φ (h t))) = fun t => φd (h t) := funext fun t => (hh t).1
    rw [e1]
    exact hself h fun t => (hh t).2
  -- small neighbourhoods `V` of `φ n₀` and `O` of `n₀`
  obtain ⟨r₁, hr₁, hR₁⟩ := Metric.eventually_nhds_iff_ball.1 hR
  obtain ⟨r₂, hr₂, hγ₂⟩ := Metric.eventually_nhds_iff_ball.1 hγ.eventually_analyticAt
  set r := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  let V : Set (d → ℝ) := Metric.ball (φ n₀) r
  have hVR : ∀ k : T → d → ℝ, (∀ t, k t ∈ V) → DR k (fun t => γ (k t)) + PR k = 0 := by
    intro k hk
    refine hR₁ k (Metric.mem_ball.2 ((dist_pi_lt_iff hr₁).2 fun t => ?_))
    exact (Metric.mem_ball.1 (hk t)).trans_le (min_le_left _ _)
  have hVγ : ContinuousOn γ V := fun v hv =>
    (hγ₂ v (Metric.ball_subset_ball (min_le_right _ _) hv)).continuousAt.continuousWithinAt
  have hO₁ : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 n₀ ×ˢ 𝓝 n₀,
      dist (φ p.1) (φ n₀) < r / 2 ∧ ∑ i, ‖(p.2 - p.1) ᵥ* blockProj e i‖ < r / 2 := by
    rw [← nhds_prod_eq]
    refine Eventually.and ?_ ?_
    · have h1 : ContinuousAt (fun p : (d → ℝ) × (d → ℝ) => φ p.1) (n₀, n₀) :=
        ContinuousAt.comp (g := φ) (f := fun p : (d → ℝ) × (d → ℝ) => p.1)
          (hφ n₀ hn₀).continuousAt continuous_fst.continuousAt
      exact h1.eventually (Metric.ball_mem_nhds _ (half_pos hr0))
    · have h1 : Continuous fun p : (d → ℝ) × (d → ℝ) =>
          ∑ i, ‖(p.2 - p.1) ᵥ* blockProj e i‖ := by fun_prop
      have h2 : ∑ i, ‖(((n₀, n₀) : (d → ℝ) × (d → ℝ)).2 - ((n₀, n₀) : (d → ℝ) × (d → ℝ)).1)
          ᵥ* blockProj e i‖ < r / 2 := by simpa using hr0
      exact h1.continuousAt.eventually (gt_mem_nhds h2)
  obtain ⟨O₁, hO₁n, hO₁'⟩ := (eventually_prod_self_iff (r := fun n n' =>
    dist (φ n) (φ n₀) < r / 2 ∧ ∑ i, ‖(n' - n) ᵥ* blockProj e i‖ < r / 2)).1 hO₁
  obtain ⟨O, hOs, hOo, hOn⟩ := mem_nhds_iff.1 (inter_mem hO₁n
    (inter_mem (hΩ'.mem_nhds hn₀) (inter_mem hδ.eventually_analyticAt hγφ)))
  have hOV : ∀ n ∈ O, ∀ n' ∈ O, ∀ ω : H → ℝ, (∀ i, ω i ∈ Set.Icc (0 : ℝ) 1) →
      φ n + ∑ i, ω i • ((n' - n) ᵥ* blockProj e i) ∈ V := by
    intro n hn n' hn' ω hω
    obtain ⟨h1, h2⟩ := hO₁' n (hOs hn).1 n' (hOs hn').1
    have h3 : ‖∑ i, ω i • ((n' - n) ᵥ* blockProj e i)‖
        ≤ ∑ i, ‖(n' - n) ᵥ* blockProj e i‖ := by
      refine norm_sum_le_of_le _ fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hω i).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hω i).2
    refine Metric.mem_ball.2 (lt_of_le_of_lt (dist_triangle _ (φ n) _) ?_)
    rw [dist_eq_norm, add_sub_cancel_left]
    linarith
  -- the identity for the pair, first with weights less than `1`
  have hlt : ∀ s ∈ S, ∀ ω : H → ℝ, (∀ i, ω i ∈ Set.Ico (0 : ℝ) 1) → ∀ n ∈ O, ∀ n' ∈ O,
      γ (φ n + ∑ i, ω i • ((n' - n) ᵥ* blockProj e i)) = γ (φ n) + hc s ω n n' := by
    intro s hs ω hω n hn n' hn'
    have hω' : ∀ i, ω i ∈ Set.Icc (0 : ℝ) 1 := fun i => ⟨(hω i).1, (hω i).2.le⟩
    let L : (d → ℝ) →L[ℝ] (d → ℝ) :=
      LinearMap.toContinuousLinearMap (∑ i, ω i • (blockProj e i).vecMulLinear)
    have hLx : ∀ x, L x = ∑ i, ω i • (x ᵥ* blockProj e i) := fun x => by
      show (∑ i, ω i • (blockProj e i).vecMulLinear : (d → ℝ) →ₗ[ℝ] (d → ℝ)) x = _
      rw [LinearMap.sum_apply]
      rfl
    have h1 := pair_change_exa (φd := φd) (hc := hc s ω) (L := L) (γ := γ) (PR := PR) hDR hinj hOo
      (hφ.mono fun m hm => (hOs hm).2.1) (fun m hm => hφ' m (hOs hm).2.1)
      (fun x hx => eq_zero_of_weights_exa e (fun i => (hω i).2) (by rwa [hLx] at hx))
      (hS s hs).1 Metric.isOpen_ball hVγ hVR
      (fun m hm => by
        have h2 := hOV m hm m hm (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩
        have h3 : ∑ i, (0 : ℝ) • ((m - m) ᵥ* blockProj e i) = 0 := by simp
        rwa [h3, add_zero] at h2)
      (fun m hm m' hm' => by rw [hLx]; exact hOV m hm m' hm' ω hω')
      (fun m hm => (hOs hm).2.2.2)
      (fun m hm m' hm' => by
        have h2 : ContinuousAt (fun p : (d → ℝ) × (d → ℝ) => (ω, p.1, p.2, δ p.1, δ p.2))
            (m, m') := by
          have h3 : ContinuousAt (fun p : (d → ℝ) × (d → ℝ) => δ p.1) (m, m') :=
            ContinuousAt.comp (g := δ) (f := fun p : (d → ℝ) × (d → ℝ) => p.1)
              (hOs hm).2.2.1.continuousAt continuous_fst.continuousAt
          have h4 : ContinuousAt (fun p : (d → ℝ) × (d → ℝ) => δ p.2) (m, m') :=
            ContinuousAt.comp (g := δ) (f := fun p : (d → ℝ) × (d → ℝ) => p.2)
              (hOs hm').2.2.1.continuousAt continuous_snd.continuousAt
          exact continuousAt_const.prodMk (continuous_fst.continuousAt.prodMk
            (continuous_snd.continuousAt.prodMk (h3.prodMk h4)))
        exact ContinuousAt.comp (f := fun p : (d → ℝ) × (d → ℝ) => (ω, p.1, p.2, δ p.1, δ p.2))
          (continuous_headsChange_exa (blockProj e) Cd (fun i => Γ i t s) (fun i => Γd i t s)
            (fun i => Γ i t t) (fun i => Γd i t t)).continuousAt h2)
      (fun h hh => by
        have h2 := hpair h (fun t => (hOs (hh t)).2.1) s hs ω hω'
        rwa [← hLx] at h2)
      (h := Function.update (fun _ => n) s n') (fun t' => by
        by_cases ht : t' = s
        · subst ht; simpa using hn'
        · simpa [Function.update_of_ne ht] using hn)
    rwa [Function.update_self, Function.update_of_ne (hS s hs).1.symm, hLx] at h1
  -- then in the limit for all weights in `[0, 1]`
  have hle : ∀ s ∈ S, ∀ ω : H → ℝ, (∀ i, ω i ∈ Set.Icc (0 : ℝ) 1) → ∀ n ∈ O, ∀ n' ∈ O,
      γ (φ n + ∑ i, ω i • ((n' - n) ᵥ* blockProj e i)) = γ (φ n) + hc s ω n n' := by
    intro s hs ω hω n hn n' hn'
    let ωt : ℝ → H → ℝ := fun τ i => (1 - τ) * ω i
    have hω0 : ωt 0 = ω := by funext i; simp [ωt]
    have hωc : Continuous ωt := by fun_prop
    have h1 : ContinuousAt (fun τ => γ (φ n + ∑ i, ωt τ i • ((n' - n) ᵥ* blockProj e i))) 0 := by
      have h2 : Continuous fun τ => φ n + ∑ i, ωt τ i • ((n' - n) ᵥ* blockProj e i) := by fun_prop
      refine ContinuousAt.comp (g := γ)
        (f := fun τ => φ n + ∑ i, ωt τ i • ((n' - n) ᵥ* blockProj e i)) ?_ h2.continuousAt
      refine hVγ.continuousAt (Metric.isOpen_ball.mem_nhds ?_)
      rw [hω0]
      exact hOV n hn n' hn' ω hω
    have h3 : ContinuousAt (fun τ => γ (φ n) + hc s (ωt τ) n n') 0 := by
      have h4 := (continuous_headsChange_exa (blockProj e) Cd (fun i => Γ i t s)
        (fun i => Γd i t s) (fun i => Γ i t t) (fun i => Γd i t t)).comp
          (hωc.prodMk (continuous_const (y := (n, n', δ n, δ n'))))
      exact continuousAt_const.add h4.continuousAt
    have h5 : ∀ᶠ τ : ℝ in 𝓝[>] 0, γ (φ n + ∑ i, ωt τ i • ((n' - n) ᵥ* blockProj e i))
        = γ (φ n) + hc s (ωt τ) n n' := by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with τ hτ
      refine hlt s hs _ (fun i => ⟨mul_nonneg (by linarith [hτ.2]) (hω i).1, ?_⟩) n hn n' hn'
      show (1 - τ) * ω i < 1
      nlinarith [hτ.1, hτ.2, (hω i).1, (hω i).2]
    have h6 := tendsto_nhds_unique_of_eventuallyEq (h1.tendsto.mono_left nhdsWithin_le_nhds)
      (h3.tendsto.mono_left nhdsWithin_le_nhds) h5
    rwa [hω0] at h6
  -- the theorem on free attention weights
  obtain ⟨A, Z, -, hZ, hC, hΓ, hAZ⟩ := core_exact (S := S) (n₀ := n₀) (j := sk)
    (hj.imp_right fun h => h.imp_right fun ⟨ε, h1, h2, h3⟩ => ⟨ε, h1, h2 n₀ hn₀, h3⟩)
    hP (blockProj_ne_zero e) hδ hγ (Cd := Cd)
    (Γ := fun s i => Γ i t s) (Γd := fun s i => Γd i t s) (Γ0 := fun i => Γ i t t)
    (Γd0 := fun i => Γd i t t) ⟨s₁, hs₁⟩ hQ hK hγφ (by
      have h1 : ∀ᶠ p : (d → ℝ) × (d → ℝ) in 𝓝 (n₀, n₀), p.1 ∈ O ∧ p.2 ∈ O := by
        rw [nhds_prod_eq]
        exact prod_mem_prod (hOo.mem_nhds hOn) (hOo.mem_nhds hOn)
      filter_upwards [h1] with p hp s ω hω
      exact hle s s.2 ω hω p.1 hp.1 p.2 hp.2)
  refine ⟨A, Z, ?_, hC, fun s hs i => hΓ ⟨s, hs⟩ i, hAZ⟩
  -- the identity with `γ v = v Z` holds near one point, so it holds everywhere
  let l : (T → d → ℝ) →L[ℝ] (T → d → ℝ) := LinearMap.toContinuousLinearMap
    (LinearMap.pi fun t => Z.vecMulLinear ∘ₗ LinearMap.proj (R := ℝ) (φ := fun _ => d → ℝ) t)
  have ha : AnalyticOnNhd ℝ (fun h : T → d → ℝ => DR h (l h) + PR h) Set.univ := fun h _ =>
    (((ContinuousLinearMap.id ℝ ((T → d → ℝ) →L[ℝ] F)).analyticAt_bilinear (DR h, l h)).comp₂
      (hDR h (Set.mem_univ _)) (l.analyticAt h)).fun_add (hPR h (Set.mem_univ _))
  have h0 : (fun h : T → d → ℝ => DR h (l h) + PR h) =ᶠ[𝓝 fun _ => φ n₀] 0 := by
    have h1 : ∀ᶠ k : T → d → ℝ in 𝓝 fun _ => φ n₀, ∀ t, γ (k t) = k t ᵥ* Z :=
      eventually_rows_exa hZ
    filter_upwards [hR, h1] with k h2 h3
    have e1 : (fun t => γ (k t)) = l k := funext h3
    rwa [e1] at h2
  intro h
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ _) h0
    (Set.mem_univ h)

end Direction

/-! ### The count -/

section Count

/-- The dimension of a subspace of a product, from its image in the first factor and its part over
`0`. -/
private lemma finrank_prod_le_exa {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] [FiniteDimensional ℝ N]
    {U : Submodule ℝ (M × N)} {G : Submodule ℝ M} {K : Submodule ℝ N} (hG : ∀ q ∈ U, q.1 ∈ G)
    (hK : ∀ n, ((0, n) : M × N) ∈ U → n ∈ K) :
    Module.finrank ℝ U ≤ Module.finrank ℝ G + Module.finrank ℝ K := by
  let f : U →ₗ[ℝ] M := (LinearMap.fst ℝ M N).comp U.subtype
  rw [← LinearMap.finrank_range_add_finrank_ker f]
  refine add_le_add (Submodule.finrank_mono ?_) ?_
  · rintro _ ⟨q, rfl⟩
    exact hG q q.2
  · -- over `0` a point is given by its second component
    have h0 : ∀ q : LinearMap.ker f, q.1.1 = ((0, q.1.1.2) : M × N) := fun q =>
      Prod.ext (LinearMap.mem_ker.1 q.2) rfl
    let g : LinearMap.ker f →ₗ[ℝ] K := LinearMap.codRestrict K
      ((LinearMap.snd ℝ M N).comp (U.subtype.comp (LinearMap.ker f).subtype))
      fun q => hK _ (show ((0, q.1.1.2) : M × N) ∈ U by rw [← h0 q]; exact q.1.2)
    refine LinearMap.finrank_le_finrank_of_injective (f := g) fun q q' hq => ?_
    have h1 : q.1.1.2 = q'.1.1.2 := congrArg Subtype.val hq
    exact Subtype.ext (Subtype.ext ((h0 q).trans (by rw [h1]; exact (h0 q').symm)))

variable {T : Type u} {d : Type*} [Fintype d] [DecidableEq d]
  {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]

/-- The changes of the products `C_i` and of the score matrices at the pairs `(t, s)`, `s ∈ S`,
as a linear function of the directions of the read and of the write. -/
private noncomputable def moveLin_exa (e : d ≃ H × dh) (K : T → T → Matrix dh dh ℝ)
    (Q Km : H → Matrix d dh ℝ) (t : T) (S : Set T) :
    (Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ) →ₗ[ℝ]
      (H → Matrix d d ℝ) × (S → H → Matrix d d ℝ) where
  toFun p := (fun i => headPart (Sum.inr ∘ Sum.inr) p.1 i * (blockVal e i)ᵀ
      + blockVal e i * headOutPart p.2 i,
    fun s i => kernelProd K (headPart Sum.inl p.1 i) (Km i) t s
      + kernelProd K (Q i) (headPart (Sum.inr ∘ Sum.inl) p.1 i) t s)
  map_add' p q := by
    have h1 : ∀ (f : dh → dh ⊕ (dh ⊕ dh)) i,
        headPart f (p.1 + q.1) i = headPart f p.1 i + headPart f q.1 i := fun _ _ => rfl
    have h2 : ∀ i, headOutPart (p.2 + q.2) i = headOutPart p.2 i + headOutPart q.2 i :=
      fun _ => rfl
    refine Prod.ext (funext fun i => ?_) (funext fun s => funext fun i => ?_)
    · simp only [h1, h2, Matrix.add_mul, Matrix.mul_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      abel
    · simp only [h1, kernelProd, Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, smul_add,
        Prod.fst_add, Prod.snd_add, Pi.add_apply]
      abel
  map_smul' c p := by
    have h1 : ∀ (f : dh → dh ⊕ (dh ⊕ dh)) i,
        headPart f (c • p.1) i = c • headPart f p.1 i := fun _ _ => rfl
    have h2 : ∀ i, headOutPart (c • p.2) i = c • headOutPart p.2 i := fun _ => rfl
    refine Prod.ext (funext fun i => ?_) (funext fun s => funext fun i => ?_)
    · simp only [h1, h2, Matrix.smul_mul, Matrix.mul_smul, Prod.smul_fst, Prod.smul_snd,
        Pi.smul_apply, smul_add, RingHom.id_apply]
    · simp only [h1, kernelProd, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul,
        Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_add, RingHom.id_apply, smul_comm c]

/-- The same changes for a change of basis `A` before and `Z` after the block. -/
private noncomputable def cobLin_exa (P : H → Matrix d d ℝ) (Γ : H → T → T → Matrix d d ℝ) (t : T)
    (S : Set T) : (Matrix d d ℝ × Matrix d d ℝ) →ₗ[ℝ]
      (H → Matrix d d ℝ) × (S → H → Matrix d d ℝ) where
  toFun p := (fun i => P i * p.2 - p.1 * P i, fun s i => -(p.1 * Γ i t s + Γ i t s * p.1ᵀ))
  map_add' p q := by
    refine Prod.ext (funext fun i => ?_) (funext fun s => funext fun i => ?_)
    · simp only [Matrix.add_mul, Matrix.mul_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      abel
    · simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, Prod.fst_add, Prod.snd_add,
        Pi.add_apply]
      abel
  map_smul' c p := by
    refine Prod.ext (funext fun i => ?_) (funext fun s => funext fun i => ?_)
    · simp only [Matrix.smul_mul, Matrix.mul_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_sub, RingHom.id_apply]
    · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Prod.smul_fst,
        Prod.smul_snd, Pi.smul_apply, smul_add, smul_neg, RingHom.id_apply]

/-- **The count.** Every direction is given by `(A, Z, η) ∈ G` up to the symmetries inside the
heads. -/
private lemma finrank_flat_le_exa (e : d ≃ H × dh) (K : T → T → Matrix dh dh ℝ) (t s₁ s₂ : T)
    (R : Matrix dh dh ℝ) (hR : IsUnit R.det) (hK1 : K t s₁ = R) (hK2 : K t s₂ = R * R)
    (Q Km : H → Matrix d dh ℝ) (hQ : ∀ i, (Q i).rank = Fintype.card dh)
    (hKm : ∀ i, (Km i).rank = Fintype.card dh) {ιr ιw : Type} [Fintype ιr] [Fintype ιw]
    (er : ιr ≃ H × (dh ⊕ (dh ⊕ dh))) (ew : ιw ≃ H × dh) {W₁ : Type*} [AddCommGroup W₁]
    [Module ℝ W₁] [FiniteDimensional ℝ W₁]
    (G : Submodule ℝ (Matrix d d ℝ × (Matrix d d ℝ × W₁)))
    (U : Submodule ℝ (Matrix d ιr ℝ × Matrix ιw d ℝ × W₁))
    (hU : ∀ p ∈ U, ∃ A Z : Matrix d d ℝ, (A, (Z, p.2.2)) ∈ G ∧
      (∀ i, headPart (Sum.inr ∘ Sum.inr) (p.1.submatrix id er.symm) i * (blockVal e i)ᵀ
        + blockVal e i * headOutPart (p.2.1.submatrix ew.symm id) i
          = blockProj e i * Z - A * blockProj e i) ∧
      ∀ s ∈ ({s₁, s₂} : Set T), ∀ i,
        kernelProd K (headPart Sum.inl (p.1.submatrix id er.symm) i) (Km i) t s
          + kernelProd K (Q i) (headPart (Sum.inr ∘ Sum.inl) (p.1.submatrix id er.symm) i) t s
          = -(A * kernelProd K (Q i) (Km i) t s + kernelProd K (Q i) (Km i) t s * Aᵀ)) :
    Module.finrank ℝ U ≤ Module.finrank ℝ G
      + Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2) := by
  set S : Set T := {s₁, s₂} with hS
  let mv := moveLin_exa e K Q Km t S
  let cb := cobLin_exa (blockProj e) (fun i => kernelProd K (Q i) (Km i)) t S
  -- all `(A, Z, η)` and directions of the block that belong together
  let M := Matrix d d ℝ × (Matrix d d ℝ × W₁)
  let N := Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ
  let pr : M →ₗ[ℝ] Matrix d d ℝ × Matrix d d ℝ :=
    (LinearMap.fst ℝ _ _).prod ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
  let E : Submodule ℝ (M × N) := G.comap (LinearMap.fst ℝ M N) ⊓
    LinearMap.ker (mv.comp (LinearMap.snd ℝ M N) - (cb.comp pr).comp (LinearMap.fst ℝ M N))
  have hE : ∀ (m : M) (n : N), (m, n) ∈ E ↔ m ∈ G ∧ mv n = cb (m.1, m.2.1) := fun m n => by
    show m ∈ G ∧ _ ↔ _
    refine and_congr_right fun _ => ?_
    exact sub_eq_zero
  let F : M × N →ₗ[ℝ] Matrix d ιr ℝ × Matrix ιw d ℝ × W₁ :=
    { toFun := fun q => (q.2.1.submatrix id er, q.2.2.submatrix ew id, q.1.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 : U ≤ E.map F := by
    intro p hp
    obtain ⟨A, Z, hG, hC, hΓ⟩ := hU p hp
    refine ⟨((A, (Z, p.2.2)), (p.1.submatrix id er.symm, p.2.1.submatrix ew.symm id)), ?_, ?_⟩
    · refine (hE _ _).2 ⟨hG, ?_⟩
      exact Prod.ext (funext hC) (funext fun s => funext fun i => hΓ s s.2 i)
    · refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · show (p.1.submatrix id er.symm).submatrix id er = p.1
        rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self]
        rfl
      · show (p.2.1.submatrix ew.symm id).submatrix ew id = p.2.1
        rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self]
        rfl
  have h2 : Module.finrank ℝ E ≤ Module.finrank ℝ G + Module.finrank ℝ (LinearMap.ker mv) := by
    refine finrank_prod_le_exa (fun q hq => ((hE q.1 q.2).1 hq).1) fun n hn => ?_
    have h3 := ((hE 0 n).1 hn).2
    rw [LinearMap.mem_ker, h3]
    exact map_zero cb
  refine (Submodule.finrank_mono h1).trans ((Submodule.finrank_map_le F E).trans (h2.trans ?_))
  refine Nat.add_le_add_left ?_ _
  refine finrank_headDirections_le e K t s₁ s₂ R hR hK1 hK2 Q Km hQ hKm _ fun p hp i => ?_
  have h3 : mv p = 0 := hp
  refine ⟨fun s hs => ?_, congrFun (congrArg Prod.fst h3) i⟩
  exact congrFun (congrFun (congrArg Prod.snd h3) ⟨s, hs⟩) i

omit [DecidableEq d] in
/-- The triples `(A, Z, η)` with skips: `A = Z`. -/
private lemma finrank_gauge_residual_exa {W₁ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [FiniteDimensional ℝ W₁] (Tf : Submodule ℝ (Matrix d d ℝ × W₁)) :
    ∃ G : Submodule ℝ (Matrix d d ℝ × (Matrix d d ℝ × W₁)),
      (∀ q, q.2 ∈ Tf → q.1 = q.2.1 → q ∈ G) ∧ Module.finrank ℝ G ≤ Module.finrank ℝ Tf := by
  refine ⟨Tf.map ((LinearMap.fst ℝ _ _).prod LinearMap.id), fun q h1 h2 => ⟨q.2, h1, ?_⟩,
    Submodule.finrank_map_le _ _⟩
  exact Prod.ext h2.symm rfl

omit [DecidableEq d] in
/-- The triples `(A, Z, η)` without skips: `A` is free. -/
private lemma finrank_gauge_skipless_exa {W₁ : Type*} [AddCommGroup W₁] [Module ℝ W₁]
    [FiniteDimensional ℝ W₁] (Tf : Submodule ℝ (Matrix d d ℝ × W₁)) :
    ∃ G : Submodule ℝ (Matrix d d ℝ × (Matrix d d ℝ × W₁)),
      (∀ q, q.2 ∈ Tf → q ∈ G) ∧
        Module.finrank ℝ G ≤ Fintype.card d ^ 2 + Module.finrank ℝ Tf := by
  refine ⟨Submodule.prod ⊤ Tf, fun q h1 => ⟨trivial, h1⟩, ?_⟩
  refine (finrank_prod_le_exa (U := Submodule.prod ⊤ Tf) (G := ⊤) (K := Tf)
    (fun _ _ => trivial) fun n hn => hn.2).trans ?_
  rw [finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one, sq]

end Count

/-! ### The linear system of the network -/

section System

/-- An operator-valued map is analytic if its values at every vector are. -/
private lemma analyticOnNhd_clm_exa {Z E G : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : Z → E →L[ℝ] G} {s : Set Z}
    (hf : ∀ v, AnalyticOnNhd ℝ (fun z => f z v) s) : AnalyticOnNhd ℝ f s := by
  let b := Module.finBasis ℝ E
  let co : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ := fun i =>
    LinearMap.toContinuousLinearMap (b.coord i)
  have h1 : f = fun z => ∑ i, ContinuousLinearMap.smulRightL ℝ E G (co i) (f z (b i)) := by
    funext z
    refine ContinuousLinearMap.ext fun v => ?_
    rw [_root_.sum_apply]
    show f z v = ∑ i, b.repr v i • f z (b i)
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h1]
  exact Finset.analyticOnNhd_fun_sum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ E G (co i)).analyticOnNhd Set.univ).comp (hf (b i))
      (Set.mapsTo_univ _ _)

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dOut]

/-- The network after a hidden state is analytic in the weights and the hidden state together, for
any stream matrices (`analyticOnNhd_suffix_prod_of_analytic` is for the network without skips). -/
private lemma analyticOnNhd_suffix_prod_exa [DecidableEq d] {dIn : Type*} [Fintype dIn]
    (A : Arch T d L) (S : Fin L → Matrix d d ℝ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (k : Fin (L + 1)) :
    AnalyticOnNhd ℝ
      (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A S p.1 k p.2) Set.univ := by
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
  have hχ' : AnalyticOnNhd ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => A.χ p.2) Set.univ :=
    hχ.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  induction k using Fin.reverseInduction with
  | last =>
    simp only [suffix_last]
    exact analyticOnNhd_matrix_mul hχ' hD
  | cast ℓ ih =>
    simp only [suffix_castSucc]
    have h1 : AnalyticOnNhd ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => p.2 * S ℓ) Set.univ :=
      analyticOnNhd_matrix_mul analyticOnNhd_snd analyticOnNhd_const
    have h2 : AnalyticOnNhd ℝ (fun p : Params A dIn dOut × Matrix T d ℝ =>
        A.f ℓ (A.χ p.2 * p.1.read ℓ) * p.1.write ℓ) Set.univ :=
      analyticOnNhd_matrix_mul
        ((hf ℓ).comp (analyticOnNhd_matrix_mul hχ' (hr ℓ)) (Set.mapsTo_univ _ _)) (hw ℓ)
    have hg : AnalyticOnNhd ℝ (fun p : Params A dIn dOut × Matrix T d ℝ =>
        (p.1, p.2 * S ℓ + A.f ℓ (A.χ p.2 * p.1.read ℓ) * p.1.write ℓ)) Set.univ :=
      analyticOnNhd_fst.prod (h1.add h2)
    have hc := ih.comp hg (Set.mapsTo_univ _ _)
    exact hc

/-- The derivatives of the network after the first block, in the hidden state and in the weights, as
analytic functions of the hidden state. -/
private lemma exists_tail_maps_exa [DecidableEq d] (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (θ' : Params A (Fin 0) dOut) :
    ∃ (DR : (T → d → ℝ) → (T → d → ℝ) →L[ℝ] (T → dOut → ℝ))
      (PR : (T → d → ℝ) → Params A (Fin 0) dOut →L[ℝ] (T → dOut → ℝ)),
      AnalyticOnNhd ℝ DR Set.univ ∧ AnalyticOnNhd ℝ PR Set.univ ∧
      (∀ h x : Matrix T d ℝ,
        fderiv ℝ (fun h' : Matrix T d ℝ => suffix A S θ' 0 h') h x = DR h x) ∧
      (∀ (h : Matrix T d ℝ) (η : Params A (Fin 0) dOut),
        fderiv ℝ (fun θ'' : Params A (Fin 0) dOut => suffix A S θ'' 0 h) θ' η = PR h η) ∧
      ∀ h : Matrix T d ℝ, DifferentiableAt ℝ (fun p : Params A (Fin 0) dOut × Matrix T d ℝ =>
        suffix A S p.1 0 p.2) (θ', h) := by
  let G : Params A (Fin 0) dOut × (T → d → ℝ) → (T → dOut → ℝ) := fun p => suffix A S p.1 0 p.2
  have hG : AnalyticOnNhd ℝ G Set.univ := analyticOnNhd_suffix_prod_exa A S hχ hf 0
  have hG' : AnalyticOnNhd ℝ (fun h : T → d → ℝ => fderiv ℝ G (θ', h)) Set.univ :=
    hG.fderiv.comp (analyticOnNhd_const.prod analyticOnNhd_id) (Set.mapsTo_univ _ _)
  have hd : ∀ h : T → d → ℝ, HasFDerivAt G (fderiv ℝ G (θ', h)) (θ', h) := fun h =>
    (hG _ (Set.mem_univ _)).differentiableAt.hasFDerivAt
  refine ⟨fun h => (fderiv ℝ G (θ', h)).comp (ContinuousLinearMap.inr ℝ _ _),
    fun h => (fderiv ℝ G (θ', h)).comp (ContinuousLinearMap.inl ℝ _ _), ?_, ?_, ?_, ?_, ?_⟩
  · refine analyticOnNhd_clm_exa fun v => ?_
    exact ((ContinuousLinearMap.apply ℝ (T → dOut → ℝ) ((0, v) :
      Params A (Fin 0) dOut × (T → d → ℝ))).analyticOnNhd Set.univ).comp hG' (Set.mapsTo_univ _ _)
  · refine analyticOnNhd_clm_exa fun v => ?_
    exact ((ContinuousLinearMap.apply ℝ (T → dOut → ℝ) ((v, 0) :
      Params A (Fin 0) dOut × (T → d → ℝ))).analyticOnNhd Set.univ).comp hG' (Set.mapsTo_univ _ _)
  · intro h x
    have h1 : HasFDerivAt (fun h' : T → d → ℝ => G (θ', h'))
        ((fderiv ℝ G (θ', h)).comp (ContinuousLinearMap.inr ℝ _ _)) h :=
      HasFDerivAt.comp (g := G) (f := fun h' : T → d → ℝ => (θ', h')) h (hd h)
        (hasFDerivAt_prodMk_right θ' h)
    exact DFunLike.congr_fun h1.fderiv x
  · intro h η
    have h1 : HasFDerivAt (fun θ'' : Params A (Fin 0) dOut => G (θ'', h))
        ((fderiv ℝ G (θ', h)).comp (ContinuousLinearMap.inl ℝ _ _)) θ' :=
      HasFDerivAt.comp (g := G) (f := fun θ'' => ((θ'', h) : Params A (Fin 0) dOut × (T → d → ℝ)))
        θ' (hd h) (hasFDerivAt_prodMk_left (𝕜 := ℝ) θ' (show T → d → ℝ from h))
    exact DFunLike.congr_fun h1.fderiv η
  · exact fun h => (hG _ (Set.mem_univ _)).differentiableAt

variable [DecidableEq T] [DecidableEq d] {A : Arch T d L} {k : Fin L} {sees : T → T → Prop}
  [DecidableRel sees] {H dh : Type} [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh]
  {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ}

/-- The output of the first block and its skip, at the rows `z.1` and with the weights `z.2`. -/
private noncomputable def outRows_exa (sees : T → T → Prop) [DecidableRel sees] (e : d ≃ H × dh)
    (sk : (d → ℝ) → (d → ℝ)) (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)) : T → d → ℝ :=
  fun t => sk (z.1 t) + headsOut (blockProj e) (offWeights sees z.2) z.1 t

/-- The change of `outRows_exa`, when the rows, the read and the write move along `δ`, `ρ`, `ω`. -/
private noncomputable def outDir_exa (hb : IsAttentionPosBlock A k sees H dh K b) (e : d ≃ H × dh)
    (Q Km : H → Matrix d dh ℝ) (sk : (d → ℝ) → (d → ℝ)) (lam : ℝ)
    (z : (T → d → ℝ) × (H → OffDiag sees → ℝ)) (δ : T → d → ℝ) (ρ : Matrix d (A.r k) ℝ)
    (ω : Matrix (A.w k) d ℝ) : T → d → ℝ :=
  fun t => fderiv ℝ sk (z.1 t) (δ t) + firstDir hb e Q Km lam z (δ, ρ, ω) t

/-- **The linear system:** its two parts are Laurent polynomials in `λ`. -/
private lemma exists_system_exa (hb : IsAttentionPosBlock A k sees H dh K b)
    (hrefl : ∀ t, sees t t) (e : d ≃ H × dh) (Q Km : H → Matrix d dh ℝ)
    {sk : (d → ℝ) → (d → ℝ)} {Ω : Set (d → ℝ)} (hsk : AnalyticOnNhd ℝ sk Ω) {W₁ F : Type*}
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {DR : (T → d → ℝ) → (T → d → ℝ) →L[ℝ] F} {PR : (T → d → ℝ) → W₁ →L[ℝ] F}
    (hDR : AnalyticOnNhd ℝ DR Set.univ) (hPR : AnalyticOnNhd ℝ PR Set.univ) :
    ∃ (Nf : ℝ → (T → d → ℝ) × (H → OffDiag sees → ℝ) →
          ((d → A.r k → ℝ) × (A.w k → d → ℝ) × W₁) →L[ℝ] F)
      (Mf : ℝ → (T → d → ℝ) × (H → OffDiag sees → ℝ) → (T → d → ℝ) →L[ℝ] F),
      IsLau_exa {z | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ Metric.ball 0 2} Nf ∧
      IsLau_exa {z | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ Metric.ball 0 2} Mf ∧
      ∀ lam z p δ, Nf lam z p + Mf lam z δ
        = DR (outRows_exa sees e sk z) (outDir_exa hb e Q Km sk lam z δ p.1 p.2.1)
          + PR (outRows_exa sees e sk z) p.2.2 := by
  obtain ⟨Dt, hDt, hDt', -⟩ := exists_firstDot hb hrefl e Q Km
  -- the derivative of the block, with values in functions
  let Du : ℤ → (T → d → ℝ) × (H → OffDiag sees → ℝ) →
      ((T → d → ℝ) × (d → A.r k → ℝ) × (A.w k → d → ℝ)) →L[ℝ] (T → d → ℝ) := Dt
  have hDu : ∀ a, AnalyticOnNhd ℝ (Du a) Set.univ := fun a =>
    analyticOnNhd_clm_exa fun q => hDt a q
  let bl : ℝ → (T → d → ℝ) × (H → OffDiag sees → ℝ) →
      ((T → d → ℝ) × (d → A.r k → ℝ) × (A.w k → d → ℝ)) →L[ℝ] (T → d → ℝ) :=
    fun lam z => ∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • Du a z
  let D : Set ((T → d → ℝ) × (H → OffDiag sees → ℝ)) :=
    {z | (∀ t, z.1 t ∈ Ω) ∧ z.2 ∈ Metric.ball 0 2}
  have hbl : IsLau_exa D bl :=
    isLau_sum_exa _ fun a _ => isLau_term_exa a ((hDu a).mono (Set.subset_univ _))
  have hbl' : ∀ lam z q, bl lam z q = firstDir hb e Q Km lam z q := hDt'
  -- the rows of `h₁`
  have hrow : ∀ t, AnalyticOnNhd ℝ
      (fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) => z.1 t) D := fun t =>
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) t).comp
      (ContinuousLinearMap.fst ℝ (T → d → ℝ) (H → OffDiag sees → ℝ))).analyticOnNhd D)
  have hout : AnalyticOnNhd ℝ (outRows_exa sees e sk) D := by
    have h1 : AnalyticOnNhd ℝ (fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) =>
        (headsOut (blockProj e) (offWeights sees z.2) z.1 : T → d → ℝ)) Set.univ :=
      analyticOnNhd_headsOut_offWeights (blockProj e)
    intro z hz
    refine analyticAt_pi_iff.2 fun t => ?_
    exact (AnalyticAt.comp (g := sk) (f := fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) => z.1 t)
      (hsk _ (hz.1 t)) (hrow t z hz)).fun_add
      (analyticAt_pi_iff.1 (h1 z (Set.mem_univ _)) t)
  have hDR' : IsLau_exa D fun _ z => DR (outRows_exa sees e sk z) :=
    isLau_const_exa (hDR.comp hout (Set.mapsTo_univ _ _))
  have hPR' : IsLau_exa D fun _ z => PR (outRows_exa sees e sk z) :=
    isLau_const_exa (hPR.comp hout (Set.mapsTo_univ _ _))
  -- the derivative of the skip
  let Ds : (T → d → ℝ) × (H → OffDiag sees → ℝ) → (T → d → ℝ) →L[ℝ] (T → d → ℝ) := fun z =>
    ContinuousLinearMap.pi fun t => (fderiv ℝ sk (z.1 t)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) t)
  have hDs : IsLau_exa D fun _ z => Ds z := by
    refine isLau_const_exa (analyticOnNhd_clm_exa fun v z hz => analyticAt_pi_iff.2 fun t => ?_)
    have h1 : AnalyticAt ℝ (fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) =>
        fderiv ℝ sk (z.1 t)) z :=
      AnalyticAt.comp (g := fderiv ℝ sk)
        (f := fun z : (T → d → ℝ) × (H → OffDiag sees → ℝ) => z.1 t)
        (hsk _ (hz.1 t)).fderiv (hrow t z hz)
    exact ((ContinuousLinearMap.apply ℝ (d → ℝ) (v t)).analyticAt _).comp h1
  let i₁ : (T → d → ℝ) →L[ℝ] (T → d → ℝ) × (d → A.r k → ℝ) × (A.w k → d → ℝ) :=
    ContinuousLinearMap.inl ℝ _ _
  let i₂ : ((d → A.r k → ℝ) × (A.w k → d → ℝ) × W₁) →L[ℝ]
      (T → d → ℝ) × (d → A.r k → ℝ) × (A.w k → d → ℝ) :=
    (ContinuousLinearMap.inr ℝ _ _).comp ((ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  let p₂ : ((d → A.r k → ℝ) × (A.w k → d → ℝ) × W₁) →L[ℝ] W₁ :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  refine ⟨fun lam z => (DR (outRows_exa sees e sk z)).comp ((bl lam z).comp i₂)
      + (PR (outRows_exa sees e sk z)).comp p₂,
    fun lam z => (DR (outRows_exa sees e sk z)).comp (Ds z + (bl lam z).comp i₁), ?_, ?_, ?_⟩
  · exact (hDR'.bilin (ContinuousLinearMap.compL ℝ _ _ _)
      (hbl.bilin (ContinuousLinearMap.compL ℝ _ _ _)
        (isLau_const_exa (ψ := fun _ => i₂) analyticOnNhd_const))).add
      (hPR'.bilin (ContinuousLinearMap.compL ℝ _ _ _)
        (isLau_const_exa (ψ := fun _ => p₂) analyticOnNhd_const))
  · exact hDR'.bilin (ContinuousLinearMap.compL ℝ _ _ _)
      (hDs.add (hbl.bilin (ContinuousLinearMap.compL ℝ _ _ _)
        (isLau_const_exa (ψ := fun _ => i₁) analyticOnNhd_const)))
  · intro lam z p δ
    show DR _ (bl lam z (0, p.1, p.2.1)) + PR _ p.2.2 + DR _ (Ds z δ + bl lam z (δ, 0, 0)) = _
    rw [add_right_comm, ← map_add]
    congr 2
    have h1 : ((δ, p.1, p.2.1) : (T → d → ℝ) × (d → A.r k → ℝ) × (A.w k → d → ℝ))
        = (0, p.1, p.2.1) + (δ, 0, 0) := by simp
    funext t
    have h2 : (bl lam z (0, p.1, p.2.1) + (Ds z δ + bl lam z (δ, 0, 0))) t
        = fderiv ℝ sk (z.1 t) (δ t) + bl lam z (δ, p.1, p.2.1) t := by
      rw [h1, map_add, add_left_comm]
      rfl
    exact h2.trans (congrArg (fun v : T → d → ℝ => fderiv ℝ sk (z.1 t) (δ t) + v t)
      (hbl' lam z (δ, p.1, p.2.1)))

end System

/-! ### The network on the contexts of a table -/

section Network

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut] {sees : T → T → Prop} [DecidableRel sees] {H dh : Type}
  [Fintype H] [DecidableEq H] [Fintype dh] [DecidableEq dh] {K : T → T → Matrix dh dh ℝ}
  {b : H → T → T → ℝ}

/-- The derivative of the first block for `λ = 1`, with the changes of the score matrices and of the
products that belong to a direction of the read and the write. -/
private lemma outDir_one_exa {A : Arch T d L} {k : Fin L}
    (hb : IsAttentionPosBlock A k sees H dh K b) (e : d ≃ H × dh) (Q Km : H → Matrix d dh ℝ)
    (sk : (d → ℝ) → (d → ℝ)) (h : T → d → ℝ) (y : H → OffDiag sees → ℝ) (δ : T → d → ℝ)
    (ρ : Matrix d (A.r k) ℝ) (ω : Matrix (A.w k) d ℝ) :
    outDir_exa hb e Q Km sk 1 (h, y) δ ρ ω = fun t => fderiv ℝ sk (h t) (δ t)
      + pairHeadsDot (fun i => kernelProd K (Q i) (Km i)) (blockProj e)
          (fun i t s => kernelProd K (headPart Sum.inl (ρ.submatrix id hb.er.symm) i) (Km i) t s
            + kernelProd K (Q i)
                (headPart (Sum.inr ∘ Sum.inl) (ρ.submatrix id hb.er.symm) i) t s)
          (fun i => headPart (Sum.inr ∘ Sum.inr) (ρ.submatrix id hb.er.symm) i * (blockVal e i)ᵀ
            + blockVal e i * headOutPart (ω.submatrix hb.ew.symm id) i)
          (offWeights sees y) δ h t := by
  funext t
  simp only [outDir_exa, firstDir, dotAttentionPos, one_smul, blockVal_mul_transpose]

/-- At some context the changes of the words are determined, if every token attends to itself
only. -/
private lemma exists_injective_exa {A : Arch T d L} {k : Fin L}
    (hb : IsAttentionPosBlock A k sees H dh K b) (e : d ≃ H × dh) (Q Km : H → Matrix d dh ℝ)
    {t s : T} (hts : s ≠ t) (hs : sees t s) {sk : (d → ℝ) → (d → ℝ)} {Ω : Set (d → ℝ)}
    (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hsk : AnalyticOnNhd ℝ sk Ω)
    (hpos : ∀ n ∈ Ω, ∀ x : d → ℝ, 0 ≤ x ⬝ᵥ fderiv ℝ sk n x) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {DR : (T → d → ℝ) → (T → d → ℝ) →L[ℝ] F}
    (hDR : AnalyticOnNhd ℝ DR Set.univ) (hinj : ∃ h, Function.Injective (DR h)) :
    ∃ h : T → d → ℝ, (∀ t, h t ∈ Ω) ∧ ∀ δ : T → d → ℝ,
      DR (outRows_exa sees e sk (h, 0)) (outDir_exa hb e Q Km sk 1 (h, 0) δ 0 0) = 0 → δ = 0 := by
  have hP := sum_blockProj e
  have h0 : ∀ n ∈ Ω, ∀ x : d → ℝ, fderiv ℝ sk n x + x = 0 → x = 0 := fun n hn x hx => by
    have e1 : x ⬝ᵥ (fderiv ℝ sk n x + x) = 0 := by rw [hx, dotProduct_zero]
    rw [dotProduct_add] at e1
    exact eq_zero_of_dotProduct_self_exa (by linarith [hpos n hn x])
  -- a context at which `DR` is injective
  obtain ⟨h, hh, hhΩ⟩ : ∃ h : T → d → ℝ, Function.Injective (DR fun t => sk (h t) + h t) ∧
      ∀ t, h t ∈ Ω := by
    obtain ⟨n₁, hn₁⟩ := hne
    have hφ : AnalyticAt ℝ (fun n => sk n + n) n₁ := (hsk n₁ hn₁).fun_add analyticAt_id
    have hφi : Function.Injective (fderiv ℝ (fun n => sk n + n) n₁) :=
      (injective_iff_map_eq_zero _).2 fun x hx => by
        have e1 : HasFDerivAt (fun n => sk n + n)
            (fderiv ℝ sk n₁ + ContinuousLinearMap.id ℝ (d → ℝ)) n₁ :=
          (hsk n₁ hn₁).differentiableAt.hasFDerivAt.fun_add (hasFDerivAt_id n₁)
        rw [e1.fderiv] at hx
        exact h0 n₁ hn₁ x hx
    have h1 := mem_closure_iff_frequently.1
      (dense_injective_exa hDR hinj fun _ : T => sk n₁ + n₁)
    rw [← map_nhds_rows_exa (φ := fun n => sk n + n) (h := fun _ : T => n₁)
      fun _ => map_nhds_exa hφ hφi, frequently_map] at h1
    exact (h1.and_eventually (eventually_rows_exa (hΩ.mem_nhds hn₁))).exists
  have hw : (0 : H → OffDiag sees → ℝ) = pairWeight sees t s fun _ => 0 := by
    funext i p
    simp [pairWeight]
  have e1 := headsOut_pair hP hts.symm hs (fun _ => 0) h
  have e2 : outRows_exa sees e sk (h, 0) = fun t => sk (h t) + h t := by
    funext t'
    show sk (h t') + headsOut (blockProj e) (offWeights sees 0) h t' = _
    rw [hw]
    by_cases ht : t' = t
    · subst ht; rw [e1.1]; simp
    · rw [e1.2 t' ht]
  refine ⟨h, hhΩ, fun δ hδ => ?_⟩
  rw [e2, outDir_one_exa, ← map_zero (DR fun t => sk (h t) + h t)] at hδ
  have hδ' := hh hδ
  have e0 : ∀ i, (headPart (Sum.inr ∘ Sum.inr) ((0 : Matrix d (A.r k) ℝ).submatrix id hb.er.symm) i
      * (blockVal e i)ᵀ + blockVal e i * headOutPart
        ((0 : Matrix (A.w k) d ℝ).submatrix hb.ew.symm id) i : Matrix d d ℝ) = 0 := fun i => by
    have e3 : headPart (Sum.inr ∘ Sum.inr) ((0 : Matrix d (A.r k) ℝ).submatrix id hb.er.symm) i
        = 0 := rfl
    have e4 : headOutPart ((0 : Matrix (A.w k) d ℝ).submatrix hb.ew.symm id) i = 0 := rfl
    rw [e3, e4, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  simp only [e0] at hδ'
  funext t'
  refine h0 _ (hhΩ t') _ ?_
  have e3 := congrFun hδ' t'
  beta_reduce at e3
  rw [hw] at e3
  have e4 := pairHeadsDot_pair hP (fun i => kernelProd K (Q i) (Km i))
    (fun i t s => kernelProd K (headPart Sum.inl
      ((0 : Matrix d (A.r k) ℝ).submatrix id hb.er.symm) i) (Km i) t s
      + kernelProd K (Q i) (headPart (Sum.inr ∘ Sum.inl)
        ((0 : Matrix d (A.r k) ℝ).submatrix id hb.er.symm) i) t s)
    (fun _ => 0) hts.symm hs (fun _ => 0) δ h
  by_cases ht : t' = t
  · subst ht
    rw [e4.1] at e3
    simpa [headsChange] using e3
  · rw [e4.2 t' ht] at e3
    simpa using e3

/-- **The derivative of the network on a context of the table** is the linear system. -/
private lemma fderiv_network_exa {A : Arch T d (L + 1)} {S : Fin (L + 1) → Matrix d d ℝ}
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) {χr jj sk : (d → ℝ) → (d → ℝ)}
    {Ω : Set (d → ℝ)} (hΩ : IsOpen Ω) (hact : ActPair_exa χr jj Ω)
    (hχr : ∀ h : Matrix T d ℝ, A.χ h = Matrix.of fun t => χr (h t))
    (hsk : sk = fun n => jj n ᵥ* S 0) (hb : IsAttentionPosBlock A 0 sees H dh K b)
    (hrefl : ∀ t, sees t t) (e : d ≃ H × dh) (Q Km : H → Matrix d dh ℝ) (lam : ℝ)
    {V : Type*} [Fintype V] [DecidableEq V] {θ : Params A V dOut}
    {DR : (T → d → ℝ) → (T → d → ℝ) →L[ℝ] (T → dOut → ℝ)}
    {PR : (T → d → ℝ) → Params A.tail (Fin 0) dOut →L[ℝ] (T → dOut → ℝ)}
    (hDR : ∀ h x : Matrix T d ℝ, fderiv ℝ (fun h' : Matrix T d ℝ =>
      suffix A.tail (fun ℓ => S ℓ.succ) θ.tail 0 h') h x = DR h x)
    (hPR : ∀ (h : Matrix T d ℝ) (η : Params A.tail (Fin 0) dOut),
      fderiv ℝ (fun θ'' : Params A.tail (Fin 0) dOut =>
        suffix A.tail (fun ℓ => S ℓ.succ) θ'' 0 h) θ.tail η = PR h η)
    (hdiff : ∀ h : Matrix T d ℝ, DifferentiableAt ℝ
      (fun p : Params A.tail (Fin 0) dOut × Matrix T d ℝ =>
        suffix A.tail (fun ℓ => S ℓ.succ) p.1 0 p.2) (θ.tail, h))
    {x : V → d → ℝ} (hx : ∀ v, x v ∈ Ω) (hE : ∀ v, θ.E v = jj (x v))
    (hr : θ.read 0 = firstRead hb e Q Km lam) (hw : θ.write 0 = firstWrite hb e)
    (η : Params A V dOut) (c : T → V) :
    fderiv ℝ (fun θ'' : Params A V dOut => eval A S θ'' (oneHot c)) θ η
      = DR (outRows_exa sees e sk (x ∘ c, firstWeights sees K b Q Km lam (x ∘ c)))
          (outDir_exa hb e Q Km sk lam (x ∘ c, firstWeights sees K b Q Km lam (x ∘ c))
            (fun t => fderiv ℝ χr (jj (x (c t))) (η.E (c t))) (η.read 0) (η.write 0))
        + PR (outRows_exa sees e sk (x ∘ c, firstWeights sees K b Q Km lam (x ∘ c))) η.tail := by
  -- the rows that the first block reads
  have e1 : A.χ (Matrix.of fun t => θ.E (c t)) = Matrix.of fun t => x (c t) := by
    rw [hχr]
    funext t
    show χr (θ.E (c t)) = x (c t)
    rw [hE, hact.left _ (hx _)]
  -- the output of the first block and its skip
  have e2 : outRows_exa sees e sk (x ∘ c, firstWeights sees K b Q Km lam (x ∘ c))
      = (Matrix.of fun t => θ.E (c t)) * S 0
        + A.f 0 (A.χ (Matrix.of fun t => θ.E (c t)) * θ.read 0) * θ.write 0 := by
    rw [e1, hr, hw, firstBlock_eq hb hrefl e Q Km lam (Matrix.of fun t => x (c t))]
    funext t
    show sk (x (c t)) + _ = θ.E (c t) ᵥ* S 0 + _
    rw [hE, hsk]
    rfl
  -- the derivative of the normalization, row by row
  have hrow : ∀ (h : Matrix T d ℝ) t, HasFDerivAt (fun h : T → d → ℝ => χr (h t))
      ((fderiv ℝ χr (h t)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) t))
      h := fun h t =>
    HasFDerivAt.comp (g := χr) (f := fun h : T → d → ℝ => h t) h
      (hact.chi _ (Set.mem_univ _)).differentiableAt.hasFDerivAt
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) t).hasFDerivAt
  have hχ' : ∀ h : Matrix T d ℝ, HasFDerivAt (𝕜 := ℝ) (E := T → d → ℝ) (F := T → d → ℝ) A.χ
      (ContinuousLinearMap.pi fun t => (fderiv ℝ χr (h t)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : T => d → ℝ) t)) h := fun h => by
    have h1 : A.χ = fun h : T → d → ℝ => fun t => χr (h t) := funext hχr
    rw [h1]
    exact hasFDerivAt_pi.2 fun t => hrow h t
  have hs : ∀ n ∈ Ω, ∀ y, fderiv ℝ sk n y = fderiv ℝ jj n y ᵥ* S 0 := by
    intro n hn y
    have h1 : HasFDerivAt sk ((LinearMap.toContinuousLinearMap (S 0).vecMulLinear).comp
        (fderiv ℝ jj n)) n := by
      rw [hsk]
      exact HasFDerivAt.comp (g := LinearMap.toContinuousLinearMap (S 0).vecMulLinear) (f := jj) n
        (ContinuousLinearMap.hasFDerivAt _) (hact.inv n hn).differentiableAt.hasFDerivAt
    rw [h1.fderiv]
    rfl
  have e3 : fderiv ℝ A.χ (Matrix.of fun t => θ.E (c t)) (Matrix.of fun t => η.E (c t))
      = Matrix.of fun t => fderiv ℝ χr (jj (x (c t))) (η.E (c t)) := by
    refine (DFunLike.congr_fun (hχ' (Matrix.of fun t => θ.E (c t))).fderiv _).trans ?_
    funext t
    show fderiv ℝ χr (θ.E (c t)) (η.E (c t)) = _
    rw [hE]
    rfl
  -- the derivative of the block
  have e4 : ∀ q, fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ =>
      A.f 0 (q.1 * q.2.1) * q.2.2)
      (Matrix.of fun t => x (c t), firstRead hb e Q Km lam, firstWrite hb e) q
        = firstDir hb e Q Km lam (Matrix.of fun t => x (c t),
            firstWeights sees K b Q Km lam (Matrix.of fun t => x (c t))) q := by
    obtain ⟨Dt, -, hDt, hDt'⟩ := exists_firstDot hb hrefl e Q Km
    intro q
    rw [hDt', hDt]
  refine (fderiv_eval_oneHot A S hf θ η c rfl e2 (hχ' _).differentiableAt (hdiff _)).trans ?_
  refine (congrArg₂ (· + ·) (hDR _ _) (hPR _ _)).trans ?_
  refine congrArg (fun v : T → d → ℝ => DR _ v + PR _ _) (funext fun t => ?_)
  have e5 : η.E (c t) ᵥ* S 0 = fderiv ℝ sk (x (c t)) (fderiv ℝ χr (jj (x (c t))) (η.E (c t))) := by
    rw [hs _ (hx _), hact.fderiv_inv hΩ (hx _)]
  rw [e1, e3, hr, hw, e4]
  exact congrArg₂ (· + ·) e5 rfl

end Network

/-! ### The common statement for both networks -/

section Common

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut]

private lemma eq_zero_of_add_exa {G : Type*} [AddCommGroup G] {a b : G} (h : a + b = 0)
    (hb : b = 0) : a = 0 := by rwa [hb, add_zero] at h

omit [DecidableEq T] [DecidableEq d] in
/-- The normalization of the network and its inverse on a small ball of words. -/
private lemma exists_activation_exa [Nonempty d] (A : Arch T d L)
    (hχ : A.χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ A.χ = rmsNorm ε) :
    ∃ (χr jj : (d → ℝ) → (d → ℝ)) (Ω : Set (d → ℝ)), IsOpen Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧
      (∀ u ∈ Ω, u ≠ 0) ∧ ActPair_exa χr jj Ω ∧
      (∀ h : Matrix T d ℝ, A.χ h = Matrix.of fun t => χr (h t)) ∧
      AnalyticOnNhd ℝ A.χ Set.univ ∧
      (jj = id ∨ ∃ ε : ℝ, 0 < ε ∧ (∀ n ∈ Ω, n ⬝ᵥ n < (Fintype.card d : ℝ)) ∧ jj = rmsInv ε) := by
  obtain ⟨Ω, h1, h2, h3, h4, h5⟩ := exists_ball_exa (d := d)
  rcases hχ with hχ | ⟨ε, hε, hχ⟩
  · refine ⟨id, id, Ω, h1, h2, h3, h4, actPair_id_exa Ω, fun h => by rw [hχ]; rfl, ?_, Or.inl rfl⟩
    rw [hχ]
    exact analyticOnNhd_id
  · refine ⟨rmsRow ε, rmsInv ε, Ω, h1, h2, h3, h4, actPair_rms_exa hε h5,
      fun h => by rw [hχ]; rfl, ?_, Or.inr ⟨ε, hε, h5, rfl⟩⟩
    rw [hχ]
    exact analyticOnNhd_rmsNorm hε

/-- **One choice of the weights, for both networks:** `m = 0` with identity skips and `m = d²`
without skips. -/
private lemma exists_weights_exa (A : Arch T d (L + 1)) (S : Fin (L + 1) → Matrix d d ℝ)
    (hχ : A.χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (sees : T → T → Prop) [DecidableRel sees] (hrefl : ∀ t, sees t t) {H dh : Type} [Fintype H]
    [Fintype dh] [DecidableEq dh] (hH : Fintype.card H * Fintype.card dh = Fintype.card d)
    {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ} (hb : IsAttentionPosBlock A 0 sees H dh K b)
    {t s₁ s₂ : T} (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    {R : Matrix dh dh ℝ} (hR : IsUnit R.det) (hK1 : K t s₁ = R) (hK2 : K t s₂ = R * R)
    (hK0 : ∀ t' s', t' ≠ s' → K t' s' ≠ 0) {r m : ℕ} (θ' : Params A.tail (Fin 0) dOut)
    (hgood : TailGood A.tail (fun ℓ => S ℓ.succ) θ' r)
    (hS : S 0 = 1 ∨ S 0 = 0 ∧ Fintype.card d ^ 2 ≤ m) :
    ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], m₀ ≤ Fintype.card V →
      ∃ θ : Params A V dOut, Module.finrank ℝ (Params A V dOut) ≤ funDimOneHot A S θ
        + (m + r + Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2)) := by
  classical
  have hd0 : 0 < Fintype.card H * Fintype.card dh := by omega
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty H := Fintype.card_pos_iff.1 (Nat.pos_of_mul_pos_right hd0)
  have : Nonempty dh := Fintype.card_pos_iff.1 (Nat.pos_of_mul_pos_left hd0)
  have : Nonempty T := ⟨t⟩
  obtain ⟨e⟩ : Nonempty (d ≃ H × dh) :=
    Fintype.card_eq.1 (by rw [Fintype.card_prod, hH])
  -- the queries and the keys, and the normalization
  obtain ⟨Q, Km, hQr, hKr, hQ, hK, hind⟩ := exists_queries_keys (H := H) hd hH K hK0 t s₁
    (by rw [hK1]; exact hR)
  obtain ⟨χr, jj, Ω, hΩ, hΩc, hΩn, hΩ0, hact, hχr, hχa, hjj⟩ := exists_activation_exa A hχ
  -- the network after the first block
  obtain ⟨DR, PR, hDR, hPR, hDR', hPR', hdiff⟩ := exists_tail_maps_exa (dOut := dOut) A.tail
    (fun ℓ => S ℓ.succ) hχa (fun ℓ => hf ℓ.succ) θ'
  have hinj : ∃ h, Function.Injective (DR h) := by
    obtain ⟨h, hh⟩ := hgood.injective
    refine ⟨h, fun x y hxy => hh ?_⟩
    exact (hDR' h x).trans (hxy.trans (hDR' h y).symm)
  -- what the skip adds
  let sk : (d → ℝ) → (d → ℝ) := fun n => jj n ᵥ* S 0
  have hsk01 : sk = jj ∨ sk = fun _ => 0 := by
    rcases hS with hS | ⟨hS, -⟩
    · exact Or.inl (funext fun n => by simp [sk, hS])
    · exact Or.inr (funext fun n => by simp [sk, hS])
  have hsk : AnalyticOnNhd ℝ sk Ω := by
    rcases hsk01 with h | h <;> rw [h]
    · exact hact.inv
    · exact analyticOnNhd_const
  have hpos : ∀ n ∈ Ω, ∀ x : d → ℝ, 0 ≤ x ⬝ᵥ fderiv ℝ sk n x := by
    rcases hsk01 with h | h <;> rw [h]
    · exact hact.pos
    · intro n _ x
      have h3 : fderiv ℝ (fun _ : d → ℝ => (0 : d → ℝ)) n = 0 := by simp
      rw [h3]
      simp
  have hj : sk = (fun _ => 0) ∨ sk = id ∨ ∃ ε : ℝ, 0 < ε ∧
      (∀ n ∈ Ω, n ⬝ᵥ n < (Fintype.card d : ℝ)) ∧ sk = rmsInv ε := by
    rcases hsk01 with h | h
    · rw [h]; exact Or.inr hjj
    · exact Or.inl h
  -- the space of the `(A, Z, η)`
  obtain ⟨G, hG, hGr⟩ : ∃ G : Submodule ℝ
      (Matrix d d ℝ × (Matrix d d ℝ × Params A.tail (Fin 0) dOut)),
      (∀ B Z η, (Z, η) ∈ tailFlat A.tail (fun ℓ => S ℓ.succ) θ' → (sk = (fun _ => 0) ∨ Z = B) →
        (B, (Z, η)) ∈ G) ∧ Module.finrank ℝ G ≤ m + r := by
    rcases hS with hS | ⟨hS, hm⟩
    · obtain ⟨G, hG, hGr⟩ := finrank_gauge_residual_exa (tailFlat A.tail (fun ℓ => S ℓ.succ) θ')
      refine ⟨G, fun B Z η h3 h4 => hG _ h3 ?_,
        (hGr.trans hgood.finrank_le).trans (Nat.le_add_left _ _)⟩
      rcases h4 with h4 | h4
      · -- the skip is not zero
        obtain ⟨n, hn⟩ := hΩn
        have h5 : jj n = 0 := by
          have h6 := congrFun h4 n
          simpa [sk, hS] using h6
        have h6 := hact.left n hn
        have h7 : χr 0 = 0 := by
          have h8 := congrFun (hχr 0) t
          rcases hχ with hχ | ⟨ε, -, hχ⟩
          · rw [hχ] at h8; exact h8.symm
          · rw [hχ] at h8
            refine h8.symm.trans ?_
            show rmsRow ε 0 = 0
            simp [rmsRow]
        rw [h5, h7] at h6
        exact absurd h6.symm (hΩ0 n hn)
      · exact h4.symm
    · obtain ⟨G, hG, hGr⟩ := finrank_gauge_skipless_exa (tailFlat A.tail (fun ℓ => S ℓ.succ) θ')
      exact ⟨G, fun B Z η h3 _ => hG _ h3, hGr.trans (add_le_add hm hgood.finrank_le)⟩
  -- the linear system, and a table of words
  obtain ⟨Nf, Mf, hN, hM, hNM⟩ := exists_system_exa hb hrefl e Q Km hsk hDR hPR
  obtain ⟨lam, -, m₀, hm₀⟩ := exists_table_fun_exa (wf := firstWeights sees K b Q Km)
    (r := m + r + Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2))
    hΩ hΩc hΩn Metric.isOpen_ball (convex_ball _ _)
    (fun lam h => firstWeights_mem_ball K b Q Km lam h)
    (fun lam => analyticOnNhd_firstWeights K b Q Km lam)
    (fun n 𝒱 _ c hc hc' => freeFamily_wordWeights false hd sees hrefl
      (fun i => kernelProd K (Q i) (Km i)) b hind hΩ hΩ0 n 𝒱 c hc hc') hN hM
    (by
      obtain ⟨h, hh, hh'⟩ := exists_injective_exa hb e Q Km h1 ht1 hΩ hΩn hsk hpos hDR hinj
      refine ⟨h, 0, hh, Metric.mem_ball_self two_pos, ?_⟩
      refine (injective_iff_map_eq_zero _).2 fun δ hδ => hh' δ ?_
      have h3 := hNM 1 (h, 0) 0 δ
      rw [hδ, map_zero, add_zero] at h3
      exact eq_zero_of_add_exa h3.symm (map_zero _))
    (by
      intro Ω' hΩ's hΩ'o hΩ'n U hU
      refine (finrank_flat_le_exa e K t s₁ s₂ R hR hK1 hK2 Q Km hQr hKr hb.er hb.ew G U ?_).trans
        (Nat.add_le_add_right hGr _)
      intro p hp
      obtain ⟨δ, hδ⟩ := hU p hp
      obtain ⟨B, Z, h3, h4, h5, h6⟩ := flat_direction_exa (sees := sees) (S := {s₁, s₂})
        (PR := fun h => PR h p.2.2) e hΩ'o hΩ'n (hsk.mono hΩ's) (fun n hn => hpos n (hΩ's hn))
        (hj.imp_right fun h => h.imp_right fun ⟨ε, h3, h4, h5⟩ =>
          ⟨ε, h3, fun n hn => h4 n (hΩ's hn), h5⟩) hDR
        (((ContinuousLinearMap.apply ℝ (T → dOut → ℝ) p.2.2).analyticOnNhd Set.univ).comp hPR
          (Set.mapsTo_univ _ _)) hinj (t := t)
        (by rintro s (rfl | rfl); exacts [⟨h1, ht1⟩, ⟨h2, ht2⟩]) (Or.inl rfl) hQ hK (δ := δ)
        (fun h hh y hy => by
          have h3 := (hNM 1 (h, y) p fun t => δ (h t)).symm.trans (hδ h hh y hy)
          exact (congrArg (fun v => DR (outRows_exa sees e sk (h, y)) v
            + PR (outRows_exa sees e sk (h, y)) p.2.2)
              (outDir_one_exa hb e Q Km sk h y (fun t => δ (h t)) p.1 p.2.1)).symm.trans h3)
      refine ⟨B, Z, hG B Z _ ⟨?_, fun h => ?_⟩ h6, h4, h5⟩
      · funext i
        exact i.elim0
      · rw [hDR', hPR']
        exact h3 h)
  refine ⟨m₀, fun V _ _ hV => ?_⟩
  obtain ⟨x, hx, hxU⟩ := hm₀ V hV
  -- the weights
  let θ : Params A V dOut :=
    { E := Matrix.of fun v => jj (x v)
      read := Fin.cons (firstRead hb e Q Km lam) θ'.read
      write := Fin.cons (firstWrite hb e) θ'.write
      D := θ'.D }
  have hθ : θ.tail = θ' := Params.ext' (funext fun i => i.elim0) (fun _ => rfl) (fun _ => rfl) rfl
  refine ⟨θ, ?_⟩
  -- the kernel of the Jacobian lies in the space of the solutions on the table
  let J := (fderiv ℝ (evalContexts A S) θ).toLinearMap
  let Ψ : Params A V dOut →ₗ[ℝ]
      ((d → A.r 0 → ℝ) × (A.w 0 → d → ℝ) × Params A.tail (Fin 0) dOut) × (V → d → ℝ) :=
    { toFun := fun η => ((η.read 0, η.write 0, η.tail), fun v => fderiv ℝ χr (jj (x v)) (η.E v))
      map_add' := fun η η' => by
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (funext fun v => map_add _ _ _)
        exact Params.ext' (add_zero _).symm (fun _ => rfl) (fun _ => rfl) rfl
      map_smul' := fun c η => by
        refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (funext fun v =>
          (fderiv ℝ χr (jj (x v))).map_smul c (η.E v))
        exact Params.ext' (smul_zero _).symm (fun _ => rfl) (fun _ => rfl) rfl }
  have hΨ : Function.Injective Ψ := (injective_iff_map_eq_zero _).2 fun η hη => by
    have h3 : η.read 0 = 0 := congrArg (fun q => q.1.1) hη
    have h4 : η.write 0 = 0 := congrArg (fun q => q.1.2.1) hη
    have h5 : η.tail = 0 := congrArg (fun q => q.1.2.2) hη
    have h6 : ∀ v, fderiv ℝ χr (jj (x v)) (η.E v) = 0 := fun v =>
      congrFun (congrArg (fun q => q.2) hη) v
    have h8 := congrArg Params.D h5
    refine Params.ext' (funext fun v => ?_) (fun ℓ => ?_) (fun ℓ => ?_) h8
    · have h7 := hact.fderiv_inv hΩ (hx v) (η.E v)
      rw [h6, map_zero] at h7
      exact h7.symm
    · refine Fin.cases h3 (fun ℓ => ?_) ℓ
      exact congrFun (congrArg Params.read h5) ℓ
    · refine Fin.cases h4 (fun ℓ => ?_) ℓ
      exact congrFun (congrArg Params.write h5) ℓ
  have hJ : ∀ η c, J η c = fderiv ℝ (fun θ'' : Params A V dOut => eval A S θ'' (oneHot c)) θ η := by
    intro η c
    have h3 : ∀ c : T → V, HasFDerivAt (fun θ'' : Params A V dOut => eval A S θ'' (oneHot c))
        (fderiv ℝ (fun θ'' : Params A V dOut => eval A S θ'' (oneHot c)) θ) θ := fun c =>
      (differentiable_eval (fun ℓ y => (hf ℓ y (Set.mem_univ _)).differentiableAt)
        (fun y => (hχa y (Set.mem_univ _)).differentiableAt) (oneHot c) θ).hasFDerivAt
    exact congrFun (DFunLike.congr_fun (hasFDerivAt_pi.2 h3).fderiv η) c
  have hker : Module.finrank ℝ (LinearMap.ker J)
      ≤ m + r + Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2) := by
    rw [(Submodule.equivMapOfInjective Ψ hΨ (LinearMap.ker J)).finrank_eq]
    refine hxU _ ?_
    rintro _ ⟨η, hη, rfl⟩ c
    have h3 := hJ η c
    rw [LinearMap.mem_ker.1 hη, fderiv_network_exa hf hΩ hact hχr rfl hb hrefl e Q Km lam
      (θ := θ) (by rw [hθ]; exact hDR') (by rw [hθ]; exact hPR') (by rw [hθ]; exact hdiff) hx
      (fun _ => rfl) rfl rfl η c] at h3
    exact (hNM lam _ _ _).trans h3.symm
  have h3 : Module.finrank ℝ (Params A V dOut)
      = funDimOneHot A S θ + Module.finrank ℝ (LinearMap.ker J) :=
    (LinearMap.finrank_range_add_finrank_ker J).symm
  rw [h3]
  exact Nat.add_le_add_left hker _

end Common

end Helpers

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut]

/-- **With identity skips.** -/
theorem exists_weights_oneHot_residual (A : Arch T d (L + 1))
    (hχ : A.χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (sees : T → T → Prop) [DecidableRel sees] (hrefl : ∀ t, sees t t) {H dh : Type} [Fintype H]
    [Fintype dh] [DecidableEq dh] (hH : Fintype.card H * Fintype.card dh = Fintype.card d)
    {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ} (hb : IsAttentionPosBlock A 0 sees H dh K b)
    {t s₁ s₂ : T} (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    {R : Matrix dh dh ℝ} (hR : IsUnit R.det) (hK1 : K t s₁ = R) (hK2 : K t s₂ = R * R)
    (hK0 : ∀ t' s', t' ≠ s' → K t' s' ≠ 0) {r : ℕ} (θ' : Params A.tail (Fin 0) dOut)
    (hgood : TailGood A.tail 1 θ' r) :
    ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], m₀ ≤ Fintype.card V →
      ∃ θ : Params A V dOut, Module.finrank ℝ (Params A V dOut) ≤ funDimOneHot A 1 θ
        + (r + Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2)) := by
  obtain ⟨m₀, h⟩ := exists_weights_exa (m := 0) A 1 hχ hf hd sees hrefl hH hb h1 h2 ht1 ht2 hR hK1
    hK2 hK0 θ' hgood (Or.inl rfl)
  refine ⟨m₀, fun V _ _ hV => ?_⟩
  obtain ⟨θ, hθ⟩ := h V hV
  exact ⟨θ, by rwa [zero_add] at hθ⟩

/-- **Without skips.** -/
theorem exists_weights_oneHot_skipless (A : Arch T d (L + 1))
    (hχ : A.χ = id ∨ ∃ ε : ℝ, 0 < ε ∧ A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (sees : T → T → Prop) [DecidableRel sees] (hrefl : ∀ t, sees t t) {H dh : Type} [Fintype H]
    [Fintype dh] [DecidableEq dh] (hH : Fintype.card H * Fintype.card dh = Fintype.card d)
    {K : T → T → Matrix dh dh ℝ} {b : H → T → T → ℝ} (hb : IsAttentionPosBlock A 0 sees H dh K b)
    {t s₁ s₂ : T} (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    {R : Matrix dh dh ℝ} (hR : IsUnit R.det) (hK1 : K t s₁ = R) (hK2 : K t s₂ = R * R)
    (hK0 : ∀ t' s', t' ≠ s' → K t' s' ≠ 0) {r : ℕ} (θ' : Params A.tail (Fin 0) dOut)
    (hgood : TailGood A.tail 0 θ' r) :
    ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], m₀ ≤ Fintype.card V →
      ∃ θ : Params A V dOut, Module.finrank ℝ (Params A V dOut) ≤ funDimOneHot A 0 θ
        + (Fintype.card d ^ 2 + r
          + Fintype.card H * (Module.finrank ℝ (commutant R) + Fintype.card dh ^ 2)) :=
  exists_weights_exa A 0 hχ hf hd sees hrefl hH hb h1 h2 ht1 ht2 hR hK1 hK2 hK0 θ' hgood
    (Or.inr ⟨rfl, le_rfl⟩)

end Skips
