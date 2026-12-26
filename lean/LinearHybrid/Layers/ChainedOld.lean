import LinearHybrid.General.Chained
import LinearHybrid.General.GenericKernel
import LinearHybrid.Layers.Attention
import SkipsLean.EqualRows.DataMlp
import SkipsLean.EqualRows.DataMlpRMS
import SkipsLean.EqualRows.DataGated
import SkipsLean.EqualRows.DataGatedRMS
import SkipsLean.PositionDepth.DataAttention
import SkipsLean.PositionDepth.DataAttentionRMS

/-!
# Networks without skips: the layers of the companion paper

Paper, proof of Theorem 4: "[The companion paper] shows that […] weights that are good at `k+1` can
be completed to good weights at `k` if layer `k+1` is a softmax attention layer without an output
gate or an MLP layer." In the companion's library this step is in `SkipsLean/EqualRows/Step.lean`
and `StepRMS.lean`, from the data `BlockData` and `BlockDataRMS` of a layer. Here the same data give
the property `Chained`, in which any later part of the network is allowed.

* `mlpLayer_tanh_chained`, `mlpLayer_gelu_chained`, `gatedLayer_silu_chained`,
  `gatedLayer_gelu_chained`: the MLP layers with at least `d` hidden units.
* `softmaxLayer_chained`: softmax attention without an output gate, with `d_h ≤ d ≤ H d_h`.
-/

namespace LinearHybrid

open Matrix HyperLatent Filter Topology
open scoped Matrix.Norms.Elementwise

variable {T d : Type} [Fintype T] [Fintype d]

/-! ### Helpers: analytic maps -/

/-- Helper: `x ↦ 𝐃f(a(x)) (b(x))` is analytic. -/
private theorem analyticAt_fderiv_apply_co {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace F] {f : E → F} {a : G → E} {b : G → E} {x : G}
    (hf : AnalyticAt ℝ f (a x)) (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (fun y => fderiv ℝ f (a y) (b y)) x := by
  have h1 := hf.fderiv.comp ha
  exact ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear _).comp₂ h1 hb

/-- Helper: a family of linear maps that is analytic at every vector, applied to an analytic
vector. -/
private theorem analyticAt_clm_apply_co {X X' E F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : X' → E →L[ℝ] F} {a : X → X'} {b : X → E} {x : X}
    (hD : ∀ q, AnalyticAt ℝ (fun p => D p q) (a x)) (ha : AnalyticAt ℝ a x)
    (hb : AnalyticAt ℝ b x) : AnalyticAt ℝ (fun y => D (a y) (b y)) x := by
  let e := Module.finBasis ℝ E
  have h1 : (fun y => D (a y) (b y))
      = fun y => ∑ i, LinearMap.toContinuousLinearMap (e.coord i) (b y) • D (a y) (e i) := by
    funext y
    conv_lhs => rw [← e.sum_repr (b y), map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h1]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (((LinearMap.toContinuousLinearMap (e.coord i)).analyticAt _).comp hb).smul
      ((hD (e i)).comp ha)

/-- Helper: a family of linear maps on a finite-dimensional space is analytic if its values at
every vector are. -/
private theorem analyticAt_clm_of_apply_co {X E F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : X → E →L[ℝ] F} {x : X} (hD : ∀ q, AnalyticAt ℝ (fun p => D p q) x) :
    AnalyticAt ℝ D x := by
  let e := Module.finBasis ℝ E
  have h1 : D = fun y => ∑ i, ContinuousLinearMap.smulRightL ℝ E F
      (LinearMap.toContinuousLinearMap (e.coord i)) (D y (e i)) := by
    funext y
    refine ContinuousLinearMap.ext fun q => ?_
    rw [_root_.sum_apply]
    conv_lhs => rw [← e.sum_repr q, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h1]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    ((ContinuousLinearMap.smulRightL ℝ E F
      (LinearMap.toContinuousLinearMap (e.coord i))).analyticAt _).comp (hD (e i))

/-- Helper: a finite sum `∑_a c_a D_a` of linear maps at a vector. -/
private theorem sum_smul_clm_apply_co {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousConstSMul ℝ F] (S : Finset ℤ) (c : ℤ → ℝ)
    (D : ℤ → E →L[ℝ] F) (q : E) : (∑ a ∈ S, c a • D a) q = ∑ a ∈ S, c a • D a q := by
  rw [_root_.sum_apply]
  rfl

/-- Helper: a generic property holds somewhere in every nonempty open set. -/
private theorem exists_mem_of_generically_co {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → Prop} (h : Generically P) {O : Set E} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ x ∈ O, P x := by
  obtain ⟨G, hG, ⟨x, hx⟩, hP⟩ := h
  by_contra hall
  push Not at hall
  -- otherwise `G` vanishes on `O`, hence everywhere
  obtain ⟨y, hy⟩ := hne
  refine hx (hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ y) (Filter.eventually_of_mem (hO.mem_nhds hy) fun z hz => ?_) (Set.mem_univ x))
  by_contra hGz
  exact hall z hz (hP z hGz)

/-! ### Helpers: Laurent polynomials in `λ` with analytic coefficients

Copied from `SkipsLean/EqualRows/FreeFamily.lean`, where they are private. -/

/-- Helper: `f(λ, p) = ∑_a λ^a ψ_a(p)` for `λ > 0` and `p ∈ D`, with `ψ_a` analytic on `D`. -/
private def IsLaurent_co {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : Set Z)
    (f : ℝ → Z → ℝ) : Prop :=
  ∃ (S : Finset ℤ) (ψ : ℤ → Z → ℝ), (∀ a ∈ S, AnalyticOnNhd ℝ (ψ a) D) ∧
    ∀ lam : ℝ, 0 < lam → ∀ p ∈ D, f lam p = ∑ a ∈ S, lam ^ a * ψ a p

section Laurent

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : Set Z}

/-- Helper: constants are Laurent polynomials. -/
private theorem isLaurent_const_co (c : ℝ) : IsLaurent_co D fun _ _ => c :=
  ⟨{0}, fun _ _ => c, fun _ _ => analyticOnNhd_const, fun lam _ p _ => by simp⟩

/-- Helper: sums of two Laurent polynomials. -/
private theorem IsLaurent_co.add {f g : ℝ → Z → ℝ} (hf : IsLaurent_co D f)
    (hg : IsLaurent_co D g) : IsLaurent_co D fun lam p => f lam p + g lam p := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  refine ⟨S ∪ S', fun a p => (if a ∈ S then ψ a p else 0) + (if a ∈ S' then ψ' a p else 0),
    fun a _ => AnalyticOnNhd.add ?_ ?_, fun lam hl p hp => ?_⟩
  · by_cases ha : a ∈ S
    · simpa only [ha, ite_true] using hψ a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · by_cases ha : a ∈ S'
    · simpa only [ha, ite_true] using hψ' a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · beta_reduce
    rw [ef lam hl p hp, eg lam hl p hp]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

/-- Helper: products of two Laurent polynomials. -/
private theorem IsLaurent_co.mul {f g : ℝ → Z → ℝ} (hf : IsLaurent_co D f)
    (hg : IsLaurent_co D g) : IsLaurent_co D fun lam p => f lam p * g lam p := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  -- the coefficient of `λ^c` is the sum of the products over the pairs `(a, b)` with `a + b = c`
  refine ⟨(S ×ˢ S').image fun q => q.1 + q.2,
    fun c p => ∑ q ∈ (S ×ˢ S').filter fun q => q.1 + q.2 = c, ψ q.1 p * ψ' q.2 p,
    fun c _ => Finset.analyticOnNhd_fun_sum _ fun q hq => ?_, fun lam hl p hp => ?_⟩
  · have h1 := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
    exact (hψ _ h1.1).mul (hψ' _ h1.2)
  · beta_reduce
    rw [ef lam hl p hp, eg lam hl p hp, Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to (g := fun q : ℤ × ℤ => q.1 + q.2)
        (t := (S ×ˢ S').image fun q => q.1 + q.2) fun q hq => Finset.mem_image_of_mem _ hq]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← (Finset.mem_filter.1 hq).2, zpow_add₀ hl.ne']
    ring

/-- Helper: finite sums of Laurent polynomials. -/
private theorem isLaurent_sum_co {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLaurent_co D (f i)) : IsLaurent_co D fun lam p => ∑ i ∈ s, f i lam p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_const_co (D := D) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: finite products of Laurent polynomials. -/
private theorem isLaurent_prod_co {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLaurent_co D (f i)) : IsLaurent_co D fun lam p => ∏ i ∈ s, f i lam p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_const_co (D := D) 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: the determinant of a matrix of Laurent polynomials. -/
private theorem isLaurent_det_co {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Z → Matrix n n ℝ} (hM : ∀ i j, IsLaurent_co D fun lam p => M lam p i j) :
    IsLaurent_co D fun lam p => (M lam p).det := by
  simp only [Matrix.det_apply']
  exact isLaurent_sum_co _ fun σ _ => (isLaurent_const_co _).mul
    (isLaurent_prod_co _ fun i _ => hM (σ i) i)

end Laurent

/-! ### The data of the step

`StepCount` and `StepData` are `FreeCount` and `BlockData` of `SkipsLean/EqualRows/Step.lean`
(`FreeCountRMS` and `BlockDataRMS` for RMSNorm), for a layer `s` that reads the hidden state through
`χ`, and with all hidden states as the set `O` in which the outputs of the layer lie. -/

/-- **The count, without the network after the layer.** Let `p = (Z, η)` be a matrix `Z` and a
direction `η` of the weights. If the derivative of the output of the layer along `p` is a function
`F` of the output, where the output lies in an open dense set `U`, then it is `out Z'` everywhere,
for a matrix `Z' = Zp p` that is linear in `p`, and the `p` with `Zp p = 0` lie in a space `K` of
dimension at most `N`. -/
private def StepCount (s : LayerSpec T d) (χ : Normalization) {Y : Type} (B : Set (Matrix T d ℝ))
    (W : Set Y) (out : Matrix T d ℝ × Y → Matrix T d ℝ)
    (dotl : Matrix T d ℝ × Y → Matrix T d ℝ × s.Wt → Matrix T d ℝ) (N : ℕ) : Prop :=
  ∃ (Zp : (Matrix d d ℝ × s.Wt) →ₗ[ℝ] Matrix d d ℝ) (K : Submodule ℝ (Matrix d d ℝ × s.Wt)),
    Module.finrank ℝ K ≤ N ∧
    ∀ (p : Matrix d d ℝ × s.Wt) (U : Set (Matrix T d ℝ)) (F : Matrix T d ℝ → Matrix T d ℝ),
      IsOpen U → Dense U →
      (∀ h ∈ B, ∀ y ∈ W, out (χ.map h, y) ∈ U →
        dotl (χ.map h, y) (fderiv ℝ χ.map h (h * p.1), p.2) = F (out (χ.map h, y))) →
      (∀ h ∈ B, ∀ y ∈ W, dotl (χ.map h, y) (fderiv ℝ χ.map h (h * p.1), p.2)
        = out (χ.map h, y) * Zp p) ∧ (Zp p = 0 → p ∈ K)

/-- **What the step needs of the layer `s` behind the normalization `χ`:** weights `q_λ`; a free
family `w_λ` on `B × W`; the output of the layer and its derivative `∑_a λ^a dot_a(n, w)` in the
input and the weights, at `n = χ(h)` and `w = w_λ(h)`; the outputs with free `w` contain an open
set; for some `λ > 0` and some free `w` the derivative in the hidden state is injective; and the
count for some `λ > 0`. -/
private structure StepData (s : LayerSpec T d) (χ : Normalization) (N : ℕ) where
  /-- the space of the free variables -/
  Y : Type
  [normedY : NormedAddCommGroup Y]
  [spaceY : NormedSpace ℝ Y]
  B : Set (Matrix T d ℝ)
  isOpen_B : IsOpen B
  W : Set Y
  isOpen_W : IsOpen W
  /-- the weights of the layer -/
  q : ℝ → s.Wt
  /-- the free family -/
  wf : ℝ → Matrix T d ℝ → Y
  isFree : Skips.FreeFamily B W wf
  /-- the output of the layer, written with the free variables -/
  out : Matrix T d ℝ × Y → Matrix T d ℝ
  analytic_out : AnalyticOnNhd ℝ out Set.univ
  /-- the powers of `λ` in the derivative of the output -/
  S : Finset ℤ
  /-- the coefficients of the derivative of the output, written with the free variables -/
  dot : ℤ → Matrix T d ℝ × Y → (Matrix T d ℝ × s.Wt) →L[ℝ] Matrix T d ℝ
  analytic_dot : ∀ a ∈ S, ∀ q, AnalyticOnNhd ℝ (fun p => dot a p q) Set.univ
  out_eq : ∀ᶠ lam : ℝ in atTop, ∀ h ∈ B, s.out (q lam) (χ.map h) = out (χ.map h, wf lam h)
  dot_eq : ∀ᶠ lam : ℝ in atTop, ∀ h ∈ B,
    fderiv ℝ (fun p : Matrix T d ℝ × s.Wt => s.out p.2 p.1) (χ.map h, q lam)
      = ∑ a ∈ S, lam ^ a • dot a (χ.map h, wf lam h)
  out_open : (interior {h' : Matrix T d ℝ | ∃ h ∈ B, ∃ y ∈ W, h' = out (χ.map h, y)}).Nonempty
  injective : ∃ lam : ℝ, 0 < lam ∧ ∃ h ∈ B, ∃ y ∈ W, ∀ u : Matrix T d ℝ,
    (∑ a ∈ S, lam ^ a • dot a (χ.map h, y)) (fderiv ℝ χ.map h u, 0) = 0 → u = 0
  count : ∃ lam : ℝ, 0 < lam ∧
    StepCount s χ B W out (fun p q => (∑ a ∈ S, lam ^ a • dot a p) q) N

attribute [instance] StepData.normedY StepData.spaceY

/-! ### The step -/

/-- **Helper: the count with the rest of the network.** With `StepCount`, the `(Z, (η, u))` that do
not move the output of the network with free variables form a space of dimension at most
`N + dim r.pairs`. -/
private theorem finrank_le_of_stepCount_co {s : LayerSpec T d} {χ : Normalization} {r : Rest T d}
    (hr : r.Analytic) {N : ℕ} {Y : Type} {B U : Set (Matrix T d ℝ)} {W : Set Y} (hUo : IsOpen U)
    (hUd : Dense U) (hU : ∀ h ∈ U, Function.Injective (fderiv ℝ r.B h))
    {out : Matrix T d ℝ × Y → Matrix T d ℝ}
    {dotl : Matrix T d ℝ × Y → Matrix T d ℝ × s.Wt → Matrix T d ℝ}
    (hopen : (interior {h' : Matrix T d ℝ |
      ∃ h ∈ B, ∃ y ∈ W, h' = out (χ.map h, y)}).Nonempty)
    (hcount : StepCount s χ B W out dotl N) (P : Submodule ℝ (Matrix d d ℝ × (s.Wt × r.U)))
    (hP : ∀ p ∈ P, ∀ h ∈ B, ∀ y ∈ W, fderiv ℝ r.B (out (χ.map h, y))
      (dotl (χ.map h, y) (fderiv ℝ χ.map h (h * p.1), p.2.1)) + r.R (out (χ.map h, y)) p.2.2 = 0) :
    Module.finrank ℝ P ≤ N + Module.finrank ℝ r.pairs := by
  classical
  obtain ⟨Zp, K, hK, H⟩ := hcount
  -- `(Z, (η, u)) ↦ (Z, η)`
  let β : (Matrix d d ℝ × (s.Wt × r.U)) →ₗ[ℝ] Matrix d d ℝ × s.Wt :=
    LinearMap.prodMap LinearMap.id (LinearMap.fst ℝ s.Wt r.U)
  -- `StepCount` with `U`, and `F` a solution of `𝐃B(h) x = -R(h) u`
  have key : ∀ p ∈ P, (∀ h ∈ B, ∀ y ∈ W,
      dotl (χ.map h, y) (fderiv ℝ χ.map h (h * p.1), p.2.1) = out (χ.map h, y) * Zp (β p))
      ∧ (Zp (β p) = 0 → β p ∈ K) := by
    intro p hp
    have hsol : ∀ h, ∃ x', (∃ x, fderiv ℝ r.B h x + r.R h p.2.2 = 0) →
        fderiv ℝ r.B h x' + r.R h p.2.2 = 0 := fun h => by
      by_cases H : ∃ x, fderiv ℝ r.B h x + r.R h p.2.2 = 0
      · exact ⟨H.choose, fun _ => H.choose_spec⟩
      · exact ⟨0, fun H' => absurd H' H⟩
    choose F hF using hsol
    refine H (β p) U F hUo hUd fun h hh y hy hhU => ?_
    have e := hP p hp h hh y hy
    exact hU _ hhU (add_right_cancel (e.trans (hF _ ⟨_, e⟩).symm))
  -- `(Z', u)` lies in `r.pairs`: the identity holds at the outputs of the layer, so everywhere
  have hflat : ∀ p ∈ P, (Zp (β p), p.2.2) ∈ r.pairs := by
    intro p hp
    let G : Matrix T d ℝ → r.Y := fun h => fderiv ℝ r.B h (h * Zp (β p)) + r.R h p.2.2
    have hG : AnalyticOnNhd ℝ G Set.univ := fun h hh =>
      (analyticAt_fderiv_apply_co (hr.output h hh) analyticAt_id
        ((Skips.analyticOnNhd_matrix_mul analyticOnNhd_id analyticOnNhd_const) h hh)).add
        (hr.motion p.2.2 h hh)
    obtain ⟨h₀, hh₀⟩ := hopen
    have hzero : ∀ h' ∈ {h' : Matrix T d ℝ | ∃ h ∈ B, ∃ y ∈ W, h' = out (χ.map h, y)},
        G h' = 0 := by
      rintro _ ⟨h, hh, y, hy, rfl⟩
      show fderiv ℝ r.B (out (χ.map h, y)) (out (χ.map h, y) * Zp (β p))
        + r.R (out (χ.map h, y)) p.2.2 = 0
      rw [← (key p hp).1 h hh y hy]
      exact hP p hp h hh y hy
    exact fun h => hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ h₀) (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 hh₀) hzero)
      (Set.mem_univ h)
  -- the linear map `(Z, (η, u)) ↦ (Z', u)`; its kernel lies in `K × 0`
  let Λ : P →ₗ[ℝ] r.pairs :=
    (((Zp ∘ₗ β).prod (LinearMap.snd ℝ s.Wt r.U ∘ₗ LinearMap.snd ℝ _ _)) ∘ₗ P.subtype).codRestrict _
      fun p => hflat p.1 p.2
  have hΛ : ∀ p : P, Λ p = 0 → Zp (β p.1) = 0 ∧ p.1.2.2 = 0 := fun p hp =>
    ⟨congrArg (fun q => q.1.1) hp, congrArg (fun q => q.1.2) hp⟩
  let κ : LinearMap.ker Λ →ₗ[ℝ] K :=
    (β ∘ₗ P.subtype ∘ₗ (LinearMap.ker Λ).subtype).codRestrict K fun p =>
      (key p.1.1 p.1.2).2 (hΛ p.1 (LinearMap.mem_ker.1 p.2)).1
  have hκ : Function.Injective κ := by
    intro p q hpq
    have h1 : β p.1.1 = β q.1.1 := congrArg Subtype.val hpq
    have h2 := (hΛ p.1 (LinearMap.mem_ker.1 p.2)).2
    have h3 := (hΛ q.1 (LinearMap.mem_ker.1 q.2)).2
    have h4 : p.1.1.1 = q.1.1.1 := congrArg (fun z => z.1) h1
    have h5 : p.1.1.2.1 = q.1.1.2.1 := congrArg (fun z => z.2) h1
    exact Subtype.ext (Subtype.ext (Prod.ext h4 (Prod.ext h5 (h2.trans h3.symm))))
  have h1 := LinearMap.finrank_range_add_finrank_ker Λ
  have h2 := Submodule.finrank_le (LinearMap.range Λ)
  have h3 := (LinearMap.finrank_le_finrank_of_injective hκ).trans hK
  omega

/-- Helper: the lemma "Dimension" of the companion for linear maps that are analytic at every
vector. -/
private theorem freeFamily_finrank_co {X Y V E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Set X} {W : Set Y} {wf : ℝ → X → Y} (hfree : Skips.FreeFamily B W wf) (S : Finset ℤ)
    (Φ : ℤ → X × Y → V →ₗ[ℝ] E)
    (hΦ : ∀ a ∈ S, ∀ q, AnalyticOnNhd ℝ (fun x => Φ a x q) (B ×ˢ W)) (r : ℕ)
    (lam₁ : ℝ) (hlam₁ : 0 < lam₁)
    (hr : Module.finrank ℝ (⨅ p : (B ×ˢ W : Set (X × Y)),
      LinearMap.ker (∑ a ∈ S, lam₁ ^ a • Φ a p) : Submodule ℝ V) ≤ r)
    (S' : Finset ℤ) (g : ℤ → X × Y → ℝ) (hg : ∀ a ∈ S', AnalyticOnNhd ℝ (g a) (B ×ˢ W))
    (lam₂ : ℝ) (hlam₂ : 0 < lam₂) (p₂ : X × Y) (hp₂ : p₂ ∈ B ×ˢ W)
    (hg₂ : ∑ a ∈ S', lam₂ ^ a * g a p₂ ≠ 0) :
    ∃ᶠ lam : ℝ in atTop,
      Module.finrank ℝ (⨅ h : B, LinearMap.ker (∑ a ∈ S, lam ^ a • Φ a (h, wf lam h)) :
          Submodule ℝ V) ≤ r ∧
      ∃ h ∈ B, ∑ a ∈ S', lam ^ a * g a (h, wf lam h) ≠ 0 := by
  have e : ∀ (lam : ℝ) (x : X × Y),
      (∑ a ∈ S, lam ^ a • LinearMap.toContinuousLinearMap (Φ a x)).toLinearMap
        = ∑ a ∈ S, lam ^ a • Φ a x := by
    intro lam x
    ext q
    refine (sum_smul_clm_apply_co S (fun a => lam ^ a) _ q).trans ?_
    rw [LinearMap.sum_apply]
    rfl
  have h1 := hfree.exists_finrank_iInf_ker_le S
    (fun a x => LinearMap.toContinuousLinearMap (Φ a x))
    (fun a ha x hx => analyticAt_clm_of_apply_co fun q => hΦ a ha q x hx) r lam₁ hlam₁
    ((congrArg (fun N : Submodule ℝ V => Module.finrank ℝ N)
      (iInf_congr fun p : (B ×ˢ W : Set (X × Y)) =>
        congrArg LinearMap.ker (e lam₁ p))).trans_le hr)
    S' g hg lam₂ hlam₂ p₂ hp₂ hg₂
  refine h1.mono fun lam h2 => ⟨?_, h2.2⟩
  exact (congrArg (fun N : Submodule ℝ V => Module.finrank ℝ N)
    (iInf_congr fun h : B => congrArg LinearMap.ker (e lam (h, wf lam h)))).symm.trans_le h2.1

/-- Helper: the derivative of a function of two variables at `(x, y)` along `(a, b)` is the sum of
the two partial derivatives. -/
private theorem fderiv_partial_add_co {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Φ : E₁ × E₂ → F} {x : E₁} {y : E₂}
    (hΦ : DifferentiableAt ℝ Φ (x, y)) (a : E₁) (b : E₂) :
    fderiv ℝ Φ (x, y) (a, b) = fderiv ℝ Φ (x, y) (a, 0) + fderiv ℝ (fun y' => Φ (x, y')) y b := by
  have h2 : HasFDerivAt (fun y' => Φ (x, y'))
      ((fderiv ℝ Φ (x, y)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) y := by
    have hc := hΦ.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
    exact hc
  rw [h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add,
    Prod.mk_add_mk, zero_add, add_zero]

/-- Helper: **the chain rule for the network before a layer.** -/
private theorem fderiv_before_co {s : LayerSpec T d}
    (hs : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × s.Wt => s.out p.2 p.1) Set.univ)
    {χ : Normalization} (hχ : χ.Pos) {r : Rest T d} (hr : r.Analytic) (q : s.Wt)
    (h u : Matrix T d ℝ) (η : s.Wt) (x : r.U) :
    fderiv ℝ (r.before s χ q).B h u + (r.before s χ q).R h ((η, x) : s.Wt × r.U)
      = fderiv ℝ r.B (s.out q (χ.map h))
          (fderiv ℝ (fun p : Matrix T d ℝ × s.Wt => s.out p.2 p.1) (χ.map h, q)
            (fderiv ℝ χ.map h u, η)) + r.R (s.out q (χ.map h)) x := by
  have hsd := (hs (χ.map h, q) (Set.mem_univ _)).differentiableAt
  -- the derivative in the hidden state
  have h1 : HasFDerivAt (fun h' : Matrix T d ℝ => ((χ.map h', q) : Matrix T d ℝ × s.Wt))
      ((fderiv ℝ χ.map h).prod 0) h :=
    (Normalization.analyticOnNhd_map hχ h (Set.mem_univ _)).differentiableAt.hasFDerivAt.prodMk
      (hasFDerivAt_const q h)
  have h2 : HasFDerivAt (fun h' : Matrix T d ℝ => s.out q (χ.map h'))
      ((fderiv ℝ (fun p : Matrix T d ℝ × s.Wt => s.out p.2 p.1) (χ.map h, q)).comp
        ((fderiv ℝ χ.map h).prod 0)) h :=
    HasFDerivAt.comp (g := fun p : Matrix T d ℝ × s.Wt => s.out p.2 p.1) h hsd.hasFDerivAt h1
  have h3 : HasFDerivAt (fun h' : Matrix T d ℝ => r.B (s.out q (χ.map h')))
      ((fderiv ℝ r.B (s.out q (χ.map h))).comp
        ((fderiv ℝ (fun p : Matrix T d ℝ × s.Wt => s.out p.2 p.1) (χ.map h, q)).comp
          ((fderiv ℝ χ.map h).prod 0))) h :=
    HasFDerivAt.comp (g := r.B) h
      (hr.output _ (Set.mem_univ _)).differentiableAt.hasFDerivAt h2
  have e1 : fderiv ℝ (r.before s χ q).B h u = fderiv ℝ r.B (s.out q (χ.map h))
      (fderiv ℝ (fun p : Matrix T d ℝ × s.Wt => s.out p.2 p.1) (χ.map h, q)
        (fderiv ℝ χ.map h u, 0)) := congrArg (fun L => L u) h3.fderiv
  -- the motion along the weights
  have e2 : (r.before s χ q).R h ((η, x) : s.Wt × r.U)
      = fderiv ℝ r.B (s.out q (χ.map h)) (fderiv ℝ (fun q' => s.out q' (χ.map h)) q η)
        + r.R (s.out q (χ.map h)) x := rfl
  refine (congrArg₂ (fun a b : r.Y => a + b) e1 e2).trans ?_
  have e3 := fderiv_partial_add_co hsd (fderiv ℝ χ.map h u) η
  rw [← add_assoc, ← map_add]
  exact congrArg (fun z => fderiv ℝ r.B (s.out q (χ.map h)) z + r.R (s.out q (χ.map h)) x)
    e3.symm

/-- **The step of the induction** for a layer with the data `StepData`: the proof of `goodAt_step`
of the companion, for any network after the layer. -/
private theorem chained_of_stepData_co {s : LayerSpec T d} {sym : ℕ}
    (hs : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × s.Wt => s.out p.2 p.1) Set.univ)
    (hD : ∀ χ : Normalization, χ.Pos →
      Nonempty (StepData s χ (χ.dim (Fintype.card d) + sym))) : Chained s sym := by
  classical
  intro χ hχ r hr hreg
  obtain ⟨D⟩ := hD χ hχ
  generalize χ.dim (Fintype.card d) + sym = N at D ⊢
  have hNa : AnalyticOnNhd ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) Set.univ :=
    Normalization.analyticOnNhd_map hχ
  -- the open dense set `U` where `𝐃B` is injective
  obtain ⟨U, hUo, hUd, hU⟩ : ∃ U : Set (Matrix T d ℝ), IsOpen U ∧ Dense U ∧
      ∀ h ∈ U, Function.Injective (fderiv ℝ r.B h) := by
    obtain ⟨h₀, hh₀⟩ := hreg
    obtain ⟨G, hG, hG0, hGP⟩ := generically_injective
      (fun h : Matrix T d ℝ => (fderiv ℝ r.B h).toLinearMap)
      (fun u h hh => analyticAt_fderiv_apply_co (hr.output h hh) analyticAt_id analyticAt_const) hh₀
    refine ⟨{h | G h ≠ 0}, isOpen_ne_fun (continuousOn_univ.1 hG.continuousOn) continuous_const,
      dense_iff_inter_open.2 fun O hO hne => ?_, fun h hh => hGP h hh⟩
    exact exists_mem_of_generically_co ⟨G, hG, hG0, fun _ h => h⟩ hO hne
  -- the maps of `x = (h, w)`: the arguments of `out`, `out` itself, the derivative of the layer
  let o : Matrix T d ℝ × D.Y → Matrix T d ℝ := fun x => D.out (χ.map x.1, x.2)
  have hNp : ∀ x, AnalyticAt ℝ (fun x : Matrix T d ℝ × D.Y => (χ.map x.1, x.2)) x := fun x =>
    ((hNa x.1 (Set.mem_univ _)).comp (analyticAt_fst (𝕜 := ℝ) (p := x))).prod analyticAt_snd
  have hoa : ∀ x, AnalyticAt ℝ o x := fun x => (D.analytic_out _ (Set.mem_univ _)).comp (hNp x)
  have hDN : ∀ {b : Matrix T d ℝ × D.Y → Matrix T d ℝ} (x), AnalyticAt ℝ b x →
      AnalyticAt ℝ (fun x : Matrix T d ℝ × D.Y => fderiv ℝ χ.map x.1 (b x)) x :=
    fun x hb => analyticAt_fderiv_apply_co (hNa x.1 (Set.mem_univ _)) analyticAt_fst hb
  have hdq : ∀ a ∈ D.S, ∀ {q : Matrix T d ℝ × D.Y → Matrix T d ℝ × s.Wt} (x), AnalyticAt ℝ q x →
      AnalyticAt ℝ (fun x => D.dot a (χ.map x.1, x.2) (q x)) x := fun a ha q x hq =>
    analyticAt_clm_apply_co (fun q => D.analytic_dot a ha q _ (Set.mem_univ _)) (hNp x) hq
  have hDB : ∀ {b : Matrix T d ℝ × D.Y → Matrix T d ℝ} (x), AnalyticAt ℝ b x →
      AnalyticAt ℝ (fun x => fderiv ℝ r.B (o x) (b x)) x := fun x hb =>
    analyticAt_fderiv_apply_co (hr.output _ (Set.mem_univ _)) (hoa x) hb
  -- `(Z, (η, u)) ↦ (𝐃χ(h)[h Z], η)`
  let δ : Matrix T d ℝ → (Matrix d d ℝ × (s.Wt × r.U)) →ₗ[ℝ] Matrix T d ℝ × s.Wt := fun h =>
    { toFun := fun p => (fderiv ℝ χ.map h (h * p.1), p.2.1)
      map_add' := fun p p' => Prod.ext (by
        show fderiv ℝ χ.map h (h * (p.1 + p'.1)) = _
        rw [Matrix.mul_add, map_add]
        rfl) rfl
      map_smul' := fun c p => Prod.ext (by
        show fderiv ℝ χ.map h (h * (c • p.1)) = _
        rw [Matrix.mul_smul, map_smul]
        rfl) rfl }
  -- the coefficients `Φ_a` of the left side of the identity
  let Φ : ℤ → Matrix T d ℝ × D.Y → (Matrix d d ℝ × (s.Wt × r.U)) →ₗ[ℝ] r.Y := fun a x =>
    (if a ∈ D.S then (fderiv ℝ r.B (o x)).toLinearMap ∘ₗ
        (D.dot a (χ.map x.1, x.2)).toLinearMap ∘ₗ δ x.1 else 0)
      + (if a = 0 then r.R (o x) ∘ₗ LinearMap.snd ℝ s.Wt r.U ∘ₗ LinearMap.snd ℝ _ _ else 0)
  have hΦ : ∀ a ∈ insert 0 D.S, ∀ p, AnalyticOnNhd ℝ (fun x => Φ a x p) (D.B ×ˢ D.W) := by
    intro a _ p x _
    have h1 : AnalyticAt ℝ (fun x => (if a ∈ D.S then (fderiv ℝ r.B (o x)).toLinearMap ∘ₗ
        (D.dot a (χ.map x.1, x.2)).toLinearMap ∘ₗ δ x.1 else 0) p) x := by
      by_cases ha : a ∈ D.S
      · simp only [ha, ite_true]
        refine hDB x (hdq a ha x (AnalyticAt.prod (hDN x ?_) analyticAt_const))
        exact Skips.analyticOnNhd_matrix_mul analyticOnNhd_fst analyticOnNhd_const x
          (Set.mem_univ x)
      · simp only [ha, ite_false]
        exact analyticAt_const
    have h2 : AnalyticAt ℝ (fun x => (if a = 0 then r.R (o x) ∘ₗ LinearMap.snd ℝ s.Wt r.U ∘ₗ
        LinearMap.snd ℝ (Matrix d d ℝ) _ else 0) p) x := by
      by_cases ha : a = 0
      · simp only [ha, ite_true]
        have hc := (hr.motion p.2.2 (o x) (Set.mem_univ _)).comp (hoa x)
        exact hc
      · simp only [ha, ite_false]
        exact analyticAt_const
    exact h1.add h2
  -- their sum is the left side of the identity
  have hΦs : ∀ (lam : ℝ) (x : Matrix T d ℝ × D.Y) (p : Matrix d d ℝ × (s.Wt × r.U)),
      (∑ a ∈ insert 0 D.S, lam ^ a • Φ a x) p
        = fderiv ℝ r.B (o x) ((∑ a ∈ D.S, lam ^ a • D.dot a (χ.map x.1, x.2)) (δ x.1 p))
          + r.R (o x) p.2.2 := by
    intro lam x p
    have e1 : ∀ a, (lam ^ a • Φ a x) p
        = (if a ∈ D.S then lam ^ a • fderiv ℝ r.B (o x) (D.dot a (χ.map x.1, x.2) (δ x.1 p)) else 0)
          + (if a = 0 then lam ^ a • r.R (o x) p.2.2 else 0) := by
      intro a
      show lam ^ a • ((if a ∈ D.S then (fderiv ℝ r.B (o x)).toLinearMap ∘ₗ
        (D.dot a (χ.map x.1, x.2)).toLinearMap ∘ₗ δ x.1 else 0) p
        + (if a = 0 then r.R (o x) ∘ₗ LinearMap.snd ℝ s.Wt r.U ∘ₗ LinearMap.snd ℝ _ _ else 0) p) = _
      rw [smul_add]
      congr 1
      · by_cases ha : a ∈ D.S
        · simp only [ha, ite_true]
          rfl
        · simp only [ha, ite_false]
          exact smul_zero _
      · by_cases ha : a = 0
        · simp only [ha, ite_true]
          rfl
        · simp only [ha, ite_false]
          exact smul_zero _
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun a _ => e1 a, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (Finset.subset_insert 0 D.S),
        sum_smul_clm_apply_co, map_sum]
      exact Finset.sum_congr rfl fun a _ => (map_smul _ _ _).symm
    · rw [Finset.sum_ite_eq' (insert 0 D.S) 0, ite_eq_left (Finset.mem_insert_self 0 D.S),
        _root_.zpow_zero, one_smul]
  -- the common kernel with free variables
  obtain ⟨lam₁, hlam₁, hcount⟩ := D.count
  have hker : Module.finrank ℝ (⨅ p : (D.B ×ˢ D.W : Set (Matrix T d ℝ × D.Y)),
      LinearMap.ker (∑ a ∈ insert 0 D.S, lam₁ ^ a • Φ a p) :
        Submodule ℝ (Matrix d d ℝ × (s.Wt × r.U))) ≤ N + Module.finrank ℝ r.pairs := by
    refine finrank_le_of_stepCount_co hr hUo hUd hU D.out_open hcount _ fun p hp h hh y hy => ?_
    have e : (∑ a ∈ insert 0 D.S, lam₁ ^ a • Φ a (h, y)) p = 0 :=
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hp ⟨(h, y), hh, hy⟩)
    rw [hΦs] at e
    exact e
  -- (G1) with free variables: `M(λ, x)` is injective at `λ₂` and some `x₄`
  let J : ℝ → Matrix T d ℝ × D.Y → Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ := fun lam x =>
    (∑ a ∈ D.S, lam ^ a • D.dot a (χ.map x.1, x.2)).toLinearMap ∘ₗ
      LinearMap.inl ℝ _ _ ∘ₗ (fderiv ℝ χ.map x.1).toLinearMap
  let M : ℝ → Matrix T d ℝ × D.Y → Matrix T d ℝ →ₗ[ℝ] r.Y := fun lam x =>
    (fderiv ℝ r.B (o x)).toLinearMap ∘ₗ J lam x
  obtain ⟨lam₂, hlam₂, h₂, hh₂, y₂, hy₂, hinj⟩ := D.injective
  obtain ⟨x₄, hx₄, hM₄⟩ : ∃ x ∈ D.B ×ˢ D.W, Function.Injective (M lam₂ x) := by
    -- the derivative of the layer is injective at generic `x`
    have hgen := generically_injective (J lam₂) (fun u x _ => by
        show AnalyticAt ℝ (fun x : Matrix T d ℝ × D.Y =>
          (∑ a ∈ D.S, lam₂ ^ a • D.dot a (χ.map x.1, x.2)) (fderiv ℝ χ.map x.1 u, 0)) x
        simp only [sum_smul_clm_apply_co]
        exact Finset.analyticAt_fun_sum _ fun a ha => analyticAt_const.fun_smul
          (hdq a ha x (AnalyticAt.prod (hDN x analyticAt_const) analyticAt_const)))
      (p₀ := (h₂, y₂)) ((injective_iff_map_eq_zero _).2 fun u hu => hinj u hu)
    -- some output lies in `U`, and so do the outputs near it
    obtain ⟨h₃, hh₃, hU₃⟩ := hUd.inter_open_nonempty _ isOpen_interior D.out_open
    obtain ⟨h, hh, y, hy, rfl⟩ := interior_subset hh₃
    have hcont : Continuous o := continuous_iff_continuousAt.2 fun x => (hoa x).continuousAt
    obtain ⟨x, ⟨hx1, hx2⟩, hx3⟩ := exists_mem_of_generically_co hgen
      ((D.isOpen_B.prod D.isOpen_W).inter (hUo.preimage hcont)) ⟨(h, y), ⟨hh, hy⟩, hU₃⟩
    exact ⟨x, hx1, (hU _ hx2).comp hx3⟩
  -- with a left inverse `Q`, the determinant of `Q ∘ M(λ, x)`: the second expression
  obtain ⟨Q, hQ⟩ := (M lam₂ x₄).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hM₄)
  let b := Module.finBasis ℝ (Matrix T d ℝ)
  have hdetL : IsLaurent_co (D.B ×ˢ D.W)
      fun lam x => (LinearMap.toMatrix b b (Q ∘ₗ M lam x)).det := by
    refine isLaurent_det_co fun i j => ?_
    let l := LinearMap.toContinuousLinearMap (b.coord i ∘ₗ Q)
    refine ⟨D.S, fun a x => l (fderiv ℝ r.B (o x)
      (D.dot a (χ.map x.1, x.2) (fderiv ℝ χ.map x.1 (b j), 0))), fun a ha x _ => ?_,
      fun lam _ x _ => ?_⟩
    · exact (l.analyticAt _).comp (hDB x
        (hdq a ha x (AnalyticAt.prod (hDN x analyticAt_const) analyticAt_const)))
    · beta_reduce
      rw [LinearMap.toMatrix_apply]
      show l (fderiv ℝ r.B (o x) ((∑ a ∈ D.S, lam ^ a • D.dot a (χ.map x.1, x.2))
        (fderiv ℝ χ.map x.1 (b j), 0))) = _
      rw [sum_smul_clm_apply_co, map_sum, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, map_smul, smul_eq_mul]
  obtain ⟨S', g, hg, eg⟩ := hdetL
  have hg₂ : ∑ a ∈ S', lam₂ ^ a * g a x₄ ≠ 0 := by
    rw [← eg lam₂ hlam₂ x₄ hx₄]
    beta_reduce
    rw [hQ, LinearMap.toMatrix_id, Matrix.det_one]
    exact one_ne_zero
  -- the lemma on the common kernel: one large `λ` for (G1) and (G2)
  have hfreq := freeFamily_finrank_co D.isFree (insert 0 D.S) Φ hΦ _ lam₁ hlam₁ hker S' g hg
    lam₂ hlam₂ x₄ hx₄ hg₂
  obtain ⟨lam, ⟨hfin, h₅, hh₅, hne₅⟩, eout, edot, hwf, hlam⟩ := (hfreq.and_eventually
    (D.out_eq.and (D.dot_eq.and (D.isFree.mem.and (eventually_gt_atTop 0))))).exists
  -- the chain rule, with the free variables at `w_λ(h)`
  have hchain : ∀ h ∈ D.B, ∀ (u : Matrix T d ℝ) (η : s.Wt) (x : r.U),
      fderiv ℝ (r.before s χ (D.q lam)).B h u
          + (r.before s χ (D.q lam)).R h ((η, x) : s.Wt × r.U)
        = fderiv ℝ r.B (o (h, D.wf lam h))
            ((∑ a ∈ D.S, lam ^ a • D.dot a (χ.map h, D.wf lam h)) (fderiv ℝ χ.map h u, η))
          + r.R (o (h, D.wf lam h)) x := by
    intro h hh u η x
    have e1 := fderiv_before_co hs hχ hr (D.q lam) h u η x
    rw [eout h hh, edot h hh] at e1
    exact e1
  refine ⟨D.q lam, ⟨h₅, ?_⟩, ?_⟩
  · -- (G1): the derivative is injective at `h₅`
    have hM₅ : Function.Injective (M lam (h₅, D.wf lam h₅)) := by
      have hdet : LinearMap.det (Q ∘ₗ M lam (h₅, D.wf lam h₅)) ≠ 0 := by
        rw [← LinearMap.det_toMatrix b]
        have e1 := eg lam hlam (h₅, D.wf lam h₅) ⟨hh₅, hwf h₅ hh₅⟩
        exact fun h0 => hne₅ (e1.symm.trans h0)
      have h1 := ((Module.End.isUnit_iff _).1
        ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))).1
      rw [LinearMap.coe_comp] at h1
      exact h1.of_comp
    have e1 : ∀ u, fderiv ℝ (r.before s χ (D.q lam)).B h₅ u = M lam (h₅, D.wf lam h₅) u := by
      intro u
      have e2 := hchain h₅ hh₅ u 0 0
      have e3 : (r.before s χ (D.q lam)).R h₅ ((0, 0) : s.Wt × r.U) = 0 := map_zero _
      rw [e3, map_zero, add_zero, add_zero] at e2
      exact e2
    intro u u' huu
    exact hM₅ ((e1 u).symm.trans (huu.trans (e1 u')))
  · -- (G2): the pairs lie in the common kernel
    let P : Submodule ℝ (Matrix d d ℝ × (s.Wt × r.U)) := (r.before s χ (D.q lam)).pairs
    refine le_trans (Submodule.finrank_mono (s := P) fun p hp => ?_) hfin
    refine (Submodule.mem_iInf _).2 fun h => LinearMap.mem_ker.2 ?_
    exact (hΦs lam (h.1, D.wf lam h.1) p).trans
      ((hchain h.1 h.2 (h.1 * p.1) p.2.1 p.2.2).symm.trans (hp h.1))

/-! ### From the blocks of the companion to layers -/

/-- The first block of an architecture as a layer: the read `R` and the write `V` are its weights,
and `𝓛(v) = f(v R) V`. -/
private noncomputable def archLayer_co (A : Skips.Arch T d 1) : LayerSpec T d where
  In := Matrix d (A.r 0) ℝ
  w := A.w 0
  f R v := A.f 0 (v * R)

/-- Helper: the data of the step without normalization. -/
private theorem stepData_none_co {A : Skips.Arch T d 1} {N : ℕ}
    (D : Skips.BlockData A 0 false N Set.univ) : Nonempty (StepData (archLayer_co A) .none N) := by
  have hrad : ∀ h u : Matrix T d ℝ, Skips.Rad0 false h u → u = 0 := fun h u hu => funext fun t => by
    obtain ⟨a, ha, ha0⟩ := hu t
    rw [ha, ha0 rfl, zero_smul]
    rfl
  have hrad0 : ∀ h u : Matrix T d ℝ, u = 0 → Skips.Rad0 false h u := fun h u hu t =>
    ⟨0, (congrFun hu t).trans (zero_smul ℝ (h t)).symm, fun _ => rfl⟩
  have hid : ∀ h u : Matrix T d ℝ,
      fderiv ℝ (Normalization.none.map : Matrix T d ℝ → Matrix T d ℝ) h u = u := fun h u => by
    have e : fderiv ℝ (Normalization.none.map : Matrix T d ℝ → Matrix T d ℝ) h
      = ContinuousLinearMap.id ℝ _ := fderiv_id
    rw [e]
    rfl
  let _ := D.normedY
  let _ := D.spaceY
  refine ⟨{
    Y := D.Y
    B := D.B
    isOpen_B := D.isOpen_B
    W := D.W
    isOpen_W := D.isOpen_W
    q := fun lam => (D.R lam, D.V lam)
    wf := D.wf
    isFree := D.isFree
    out := D.out
    analytic_out := D.analytic_out
    S := D.S
    dot := D.dot
    analytic_dot := D.analytic_dot
    out_eq := D.out_eq
    dot_eq := D.dot_eq
    out_open := ?_
    injective := ?_
    count := ?_ }⟩
  · -- the outputs, with the factors `1` of the rows
    refine D.out_open.mono (interior_mono ?_)
    rintro _ ⟨c, -, hc, h, hh, y, hy, rfl⟩
    refine ⟨h, hh, y, hy, ?_⟩
    rw [hc rfl]
    exact funext fun t => one_smul ℝ _
  · obtain ⟨lam, hlam, h, hh, y, hy, H⟩ := D.injective
    refine ⟨lam, hlam, h, hh, y, hy, fun u hu => hrad h u (H u (hrad0 _ _ hu))⟩
  · obtain ⟨lam, hlam, Zp, K, hK, H⟩ := D.count
    refine ⟨lam, hlam, Zp, K, hK, fun p U F hU hUd hF => ?_⟩
    obtain ⟨h1, h2⟩ := H p U F hU (fun x _ => hUd x) (fun h0 => absurd h0 Bool.false_ne_true)
      fun h hh y hy hhU => by
        have e := hF h hh y hy hhU
        rw [hid] at e
        exact hrad0 _ _ (sub_eq_zero.2 e)
    refine ⟨fun h hh y hy => ?_, h2⟩
    rw [hid]
    exact sub_eq_zero.1 (hrad _ _ (h1 h hh y hy))

/-- Helper: the data of the step for RMSNorm. -/
private theorem stepData_rms_co {A : Skips.Arch T d 1} {ε : ℝ} (hε : 0 < ε) {N : ℕ}
    (D : Skips.BlockDataRMS A 0 ε N Set.univ) :
    Nonempty (StepData (archLayer_co A) (.rms ε) N) := by
  let _ := D.normedY
  let _ := D.spaceY
  refine ⟨{
    Y := D.Y
    B := D.B
    isOpen_B := D.isOpen_B
    W := D.W
    isOpen_W := D.isOpen_W
    q := fun lam => (D.R lam, D.V lam)
    wf := D.wf
    isFree := D.isFree
    out := D.out
    analytic_out := D.analytic_out
    S := D.S
    dot := D.dot
    analytic_dot := D.analytic_dot
    out_eq := D.out_eq
    dot_eq := D.dot_eq
    out_open := D.out_open
    injective := D.injective
    count := ?_ }⟩
  obtain ⟨lam, hlam, Zp, K, hK, H⟩ := D.count
  have hN : ∀ (h : Matrix T d ℝ) (Z : Matrix d d ℝ),
      fderiv ℝ ((Normalization.rms ε).map : Matrix T d ℝ → Matrix T d ℝ) h (h * Z)
        = Skips.tangentRMS Z (Skips.rmsNorm ε h) := fun h Z => Skips.fderiv_rmsNorm_mul hε Z h
  refine ⟨lam, hlam, Zp, K, hK, fun p U F hU hUd hF => ?_⟩
  obtain ⟨h1, h2⟩ := H p U F hU (fun x _ => hUd x) fun h hh y hy hhU => by
    have e := hF h hh y hy hhU
    rw [hN] at e
    exact e
  refine ⟨fun h hh y hy => ?_, h2⟩
  rw [hN]
  exact h1 h hh y hy

/-- Helper: the property `Chained` does not depend on the names of the weights. -/
private theorem Chained.of_equiv_co {s s' : LayerSpec T d} {sym : ℕ} (h : Chained s' sym)
    (e : s.Wt ≃ₗ[ℝ] s'.Wt) (he : ∀ q v, s.out q v = s'.out (e q) v) : Chained s sym := by
  intro χ hχ r hr hreg
  obtain ⟨q', ⟨h₀, hh₀⟩, hq'⟩ := h χ hχ r hr hreg
  obtain ⟨q, rfl⟩ := e.surjective q'
  -- the same function of the hidden state
  have hB : ∀ h, r.B (s.out q (χ.map h)) = r.B (s'.out (e q) (χ.map h)) := fun h =>
    congrArg r.B (he q _)
  have hB' : (r.before s χ q).B = (r.before s' χ (e q)).B := funext hB
  -- the same motions
  have hmot : ∀ h η, motion s χ q h η = motion s' χ (e q) h (e η) := by
    intro h η
    have e1 : (fun p => s.out p (χ.map h)) = (fun p => s'.out p (χ.map h)) ∘
        e.toContinuousLinearEquiv := funext fun p => he p _
    show fderiv ℝ (fun p => s.out p (χ.map h)) q η
      = fderiv ℝ (fun p => s'.out p (χ.map h)) (e q) (e η)
    have e2 : fderiv ℝ ((fun p => s'.out p (χ.map h)) ∘ e.toContinuousLinearEquiv) q
      = (fderiv ℝ (fun p => s'.out p (χ.map h)) (e q)).comp
        (e.toContinuousLinearEquiv : s.Wt →L[ℝ] s'.Wt) :=
      e.toContinuousLinearEquiv.comp_right_fderiv
    rw [e1, e2]
    rfl
  refine ⟨q, ⟨h₀, ?_⟩, le_trans ?_ hq'⟩
  · have h1 : fderiv ℝ (r.before s χ q).B h₀ = fderiv ℝ (r.before s' χ (e q)).B h₀ :=
      congrArg (fun B : Matrix T d ℝ → r.Y => fderiv ℝ B h₀) hB'
    exact fun u u' huu => hh₀ (by rw [← h1]; exact huu)
  · -- `(Z, (η, u)) ↦ (Z, (e η, u))` maps the pairs to pairs
    let P : Submodule ℝ (Matrix d d ℝ × (s.Wt × r.U)) := (r.before s χ q).pairs
    let P' : Submodule ℝ (Matrix d d ℝ × (s'.Wt × r.U)) := (r.before s' χ (e q)).pairs
    let g : (Matrix d d ℝ × (s.Wt × r.U)) →ₗ[ℝ] Matrix d d ℝ × (s'.Wt × r.U) :=
      LinearMap.prodMap LinearMap.id (LinearMap.prodMap e.toLinearMap LinearMap.id)
    have hg : Function.Injective g := by
      intro x y hxy
      have h1 : x.1 = y.1 := congrArg (fun z => z.1) hxy
      have h2 : e x.2.1 = e y.2.1 := congrArg (fun z => z.2.1) hxy
      have h3 : x.2.2 = y.2.2 := congrArg (fun z => z.2.2) hxy
      exact Prod.ext h1 (Prod.ext (e.injective h2) h3)
    show Module.finrank ℝ P ≤ Module.finrank ℝ P'
    rw [(Submodule.equivMapOfInjective g hg P).finrank_eq]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨x, hx, rfl⟩ h
    have h1 : fderiv ℝ (fun h => r.B (s.out q (χ.map h))) h (h * x.1)
      + (fderiv ℝ r.B (s.out q (χ.map h)) (motion s χ q h x.2.1)
        + r.R (s.out q (χ.map h)) x.2.2) = 0 := hx h
    show fderiv ℝ (fun h => r.B (s'.out (e q) (χ.map h))) h (h * x.1)
      + (fderiv ℝ r.B (s'.out (e q) (χ.map h)) (motion s' χ (e q) h (e x.2.1))
        + r.R (s'.out (e q) (χ.map h)) x.2.2) = 0
    rw [← hmot, ← he, ← funext hB]
    exact h1

/-- **The step for a layer that is a block of the companion,** up to the names of its weights, with
the data `BlockData` without normalization and `BlockDataRMS` for RMSNorm. -/
private theorem chained_of_blockData_co {s : LayerSpec T d} {sym : ℕ} (A : Skips.Arch T d 1)
    (e : s.Wt ≃ₗ[ℝ] Matrix d (A.r 0) ℝ × Matrix (A.w 0) d ℝ)
    (he : ∀ q v, s.out q v = A.f 0 (v * (e q).1) * (e q).2)
    (hs : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ)
    (h0 : Nonempty (Skips.BlockData A 0 false (Fintype.card d ^ 2 + sym) Set.univ))
    (h1 : ∀ ε : ℝ, 0 < ε → Nonempty (Skips.BlockDataRMS A 0 ε
      (Fintype.card d * (Fintype.card d - 1) / 2 + sym) Set.univ)) : Chained s sym := by
  refine Chained.of_equiv_co (s' := archLayer_co A) (chained_of_stepData_co ?_ ?_) e he
  · -- the block is analytic, as the layer is
    let l : (Matrix T d ℝ × (archLayer_co A).Wt) →L[ℝ] s.Wt × Matrix T d ℝ :=
      ((e.symm.toLinearMap ∘ₗ LinearMap.snd ℝ (Matrix T d ℝ) (archLayer_co A).Wt).prod
        (LinearMap.fst ℝ (Matrix T d ℝ) (archLayer_co A).Wt)).toContinuousLinearMap
    have h2 : (fun p : Matrix T d ℝ × (archLayer_co A).Wt => (archLayer_co A).out p.2 p.1)
        = fun p => s.out (l p).1 (l p).2 := by
      funext p
      have h3 := he (e.symm p.2) p.1
      have h4 : e (e.symm p.2) = p.2 := e.apply_symm_apply _
      rw [h4] at h3
      exact h3.symm
    rw [h2]
    exact hs.comp (l.analyticOnNhd _) (Set.mapsTo_univ _ _)
  · intro χ hχ
    cases χ with
    | none => exact h0.elim stepData_none_co
    | rms ε => exact (h1 ε hχ).elim (stepData_rms_co hχ)

/-- Helper: a row that is not zero, for the hidden states near which the data of a block lie. -/
private theorem one_ne_zero_co (hd : 2 ≤ Fintype.card d) : (1 : d → ℝ) ≠ 0 := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  exact one_ne_zero

/-- Helper: the architecture with one MLP block. -/
private noncomputable def mlpArch_co (T d : Type) (σ : ℝ → ℝ) (m : Type) [Fintype m] :
    Skips.Arch T d 1 where
  r _ := m
  w _ := m
  f _ M := Matrix.of fun t j => σ (M t j)
  χ := id

/-- Helper: the architecture with one gated block; its read has the gates and then the values. -/
private noncomputable def gatedArch_co (T d : Type) (σ : ℝ → ℝ) (m : Type) [Fintype m] :
    Skips.Arch T d 1 where
  r _ := m ⊕ m
  w _ := m
  f _ M := Matrix.of fun t j => σ (M t (.inl j)) * M t (.inr j)
  χ := id

/-- Helper: the weights of a gated layer as a read and a write. -/
private def gatedEquiv_co (d m : Type) : ((Matrix d m ℝ × Matrix d m ℝ) × Matrix m d ℝ)
    ≃ₗ[ℝ] Matrix d (m ⊕ m) ℝ × Matrix m d ℝ where
  toFun q := (Matrix.of fun j x => Sum.elim (q.1.1 j) (q.1.2 j) x, q.2)
  invFun p := ((Matrix.of fun j x => p.1 j (.inl x), Matrix.of fun j x => p.1 j (.inr x)), p.2)
  left_inv _ := rfl
  right_inv p := Prod.ext (Matrix.ext fun j x => by cases x <;> rfl) rfl
  map_add' _ _ := Prod.ext (Matrix.ext fun j x => by cases x <;> rfl) rfl
  map_smul' _ _ := Prod.ext (Matrix.ext fun j x => by cases x <;> rfl) rfl

/-- Helper: an MLP layer from the data of its block. -/
private theorem mlpLayer_chained_co {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {m : Type}
    [Fintype m] {sym : ℕ}
    (h0 : Skips.IsMlpBlock (mlpArch_co T d σ m) 0 σ m →
      Nonempty (Skips.BlockData (mlpArch_co T d σ m) 0 false (Fintype.card d ^ 2 + sym) Set.univ))
    (h1 : Skips.IsMlpBlock (mlpArch_co T d σ m) 0 σ m → ∀ ε : ℝ, 0 < ε →
      Nonempty (Skips.BlockDataRMS (mlpArch_co T d σ m) 0 ε
        (Fintype.card d * (Fintype.card d - 1) / 2 + sym) Set.univ)) :
    Chained (mlpLayer T d σ m) sym := by
  have hb : Skips.IsMlpBlock (mlpArch_co T d σ m) 0 σ m :=
    ⟨Equiv.refl m, Equiv.refl m, fun _ _ _ => rfl⟩
  exact chained_of_blockData_co (mlpArch_co T d σ m)
    (LinearEquiv.refl ℝ (Matrix d m ℝ × Matrix m d ℝ)) (fun _ _ => rfl)
    (hasSymmetries_mlp σ hσ m).analytic (h0 hb) (h1 hb)

/-- Helper: a gated layer from the data of its block. -/
private theorem gatedLayer_chained_co {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {m : Type}
    [Nonempty d] [Fintype m] {sym : ℕ}
    (h0 : Skips.IsGatedBlock (gatedArch_co T d σ m) 0 σ m →
      Nonempty (Skips.BlockData (gatedArch_co T d σ m) 0 false (Fintype.card d ^ 2 + sym) Set.univ))
    (h1 : Skips.IsGatedBlock (gatedArch_co T d σ m) 0 σ m → ∀ ε : ℝ, 0 < ε →
      Nonempty (Skips.BlockDataRMS (gatedArch_co T d σ m) 0 ε
        (Fintype.card d * (Fintype.card d - 1) / 2 + sym) Set.univ)) :
    Chained (gatedLayer T d σ m) sym := by
  have hb : Skips.IsGatedBlock (gatedArch_co T d σ m) 0 σ m :=
    ⟨Equiv.refl (m ⊕ m), Equiv.refl m, fun _ _ _ => rfl⟩
  exact chained_of_blockData_co (gatedArch_co T d σ m) (gatedEquiv_co d m) (fun _ _ => rfl)
    (hasSymmetries_gated σ hσ m).analytic (h0 hb) (h1 hb)

/-- Helper: the weights of an attention layer as a read, with the queries, the keys and the values
of all heads, and a write. -/
private def attentionEquiv_co (d H dh : Type) :
    (((H → Matrix d dh ℝ) × (H → Matrix d dh ℝ) × (H → Matrix d dh ℝ)) × Matrix (H × dh) d ℝ)
    ≃ₗ[ℝ] Matrix d (H × (dh ⊕ (dh ⊕ dh))) ℝ × Matrix (H × dh) d ℝ where
  toFun q := (Matrix.of fun j x =>
    Sum.elim (q.1.1 x.1 j) (Sum.elim (q.1.2.1 x.1 j) (q.1.2.2 x.1 j)) x.2, q.2)
  invFun p := ((fun i => Matrix.of fun j k => p.1 j (i, .inl k),
    fun i => Matrix.of fun j k => p.1 j (i, .inr (.inl k)),
    fun i => Matrix.of fun j k => p.1 j (i, .inr (.inr k))), p.2)
  left_inv _ := rfl
  right_inv p := Prod.ext (Matrix.ext fun j x => by rcases x with ⟨i, k | k | k⟩ <;> rfl) rfl
  map_add' _ _ := Prod.ext (Matrix.ext fun j x => by rcases x with ⟨i, k | k | k⟩ <;> rfl) rfl
  map_smul' _ _ := Prod.ext (Matrix.ext fun j x => by rcases x with ⟨i, k | k | k⟩ <;> rfl) rfl

/-- Helper: an attention layer is a block of the companion's attention architecture. -/
private theorem attentionLayer_out_co (sees : T → T → Prop) [DecidableRel sees] (H dh : Type)
    [Fintype H] [Fintype dh] (K : T → T → Matrix dh dh ℝ) (b : H → T → T → ℝ)
    (q : (attentionLayer d sees H dh K b).Wt) (v : Matrix T d ℝ) :
    (attentionLayer d sees H dh K b).out q v
      = (Skips.Arch.attentionPos (L := 1) sees (id : Matrix T d ℝ → Matrix T d ℝ) (fun _ => H)
          (fun _ => dh) (fun _ => K) fun _ => b).f 0 (v * (attentionEquiv_co d H dh q).1)
        * (attentionEquiv_co d H dh q).2 := by
  -- the scores of head `i`
  have hs : ∀ i, Skips.posScores (Real.sqrt (Fintype.card dh))⁻¹ K (b i) (v * q.1.1 i)
        (v * q.1.2.1 i)
      = Matrix.of fun t s => (Real.sqrt (Fintype.card dh))⁻¹
        * (∑ k, ∑ k', (v * q.1.1 i) t k * K t s k k' * (v * q.1.2.1 i) s k') + b i t s := by
    intro i
    ext t s
    simp only [Skips.posScores, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
      mul_assoc]
  have hf : attentionMap sees K b q.1 v
      = (Skips.Arch.attentionPos (L := 1) sees (id : Matrix T d ℝ → Matrix T d ℝ) (fun _ => H)
          (fun _ => dh) (fun _ => K) fun _ => b).f 0 (v * (attentionEquiv_co d H dh q).1) := by
    ext t p
    show ∑ s, Skips.attnWeights sees (Skips.posScores (Real.sqrt (Fintype.card dh))⁻¹ K (b p.1)
      (v * q.1.1 p.1) (v * q.1.2.1 p.1)) t s * (v * q.1.2.2 p.1) s p.2 = _
    rw [hs]
    rfl
  let V : Matrix (H × dh) d ℝ := q.2
  exact congrArg (fun M : Matrix T (H × dh) ℝ => M * V) hf

/-! ### The layers -/

/-- **A `tanh` layer** with at least `d` hidden units. -/
theorem mlpLayer_tanh_chained [Nonempty T] (hd : 2 ≤ Fintype.card d) (m : Type) [Fintype m]
    (hm : Fintype.card d ≤ Fintype.card m) : Chained (mlpLayer T d Real.tanh m) 0 := by
  classical
  exact mlpLayer_chained_co Skips.analyticOnNhd_tanh
    (fun hb => Skips.nonempty_blockData_tanh false m hb hd hm 1 (one_ne_zero_co hd) Set.univ
      Filter.univ_mem)
    fun hb ε hε => Skips.nonempty_blockDataRMS_tanh hε m hb hd hm 1 (one_ne_zero_co hd) Set.univ
      Filter.univ_mem

/-- **A GELU layer** with at least `d` hidden units. -/
theorem mlpLayer_gelu_chained [Nonempty T] (hd : 2 ≤ Fintype.card d) (m : Type) [Fintype m]
    (hm : Fintype.card d ≤ Fintype.card m) : Chained (mlpLayer T d Skips.gelu m) 0 := by
  classical
  exact mlpLayer_chained_co Skips.analyticOnNhd_gelu
    (fun hb => Skips.nonempty_blockData_gelu false m hb hd hm 1 (one_ne_zero_co hd) Set.univ
      Filter.univ_mem)
    fun hb ε hε => Skips.nonempty_blockDataRMS_gelu hε m hb hd hm 1 (one_ne_zero_co hd) Set.univ
      Filter.univ_mem

/-- **A SwiGLU layer** with at least `d` hidden units. -/
theorem gatedLayer_silu_chained [Nonempty T] (hd : 2 ≤ Fintype.card d) (m : Type) [Fintype m]
    (hm : Fintype.card d ≤ Fintype.card m) :
    Chained (gatedLayer T d Skips.silu m) (Fintype.card m) := by
  classical
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  exact gatedLayer_chained_co Skips.analyticOnNhd_silu
    (fun hb => Skips.nonempty_blockData_swiglu false m hb hd hm 1 (one_ne_zero_co hd) Set.univ
      Filter.univ_mem)
    fun hb ε hε => Skips.nonempty_blockDataRMS_swiglu hε m hb hd hm 1 (one_ne_zero_co hd) Set.univ
      Filter.univ_mem

/-- **A GeGLU layer** with at least `d` hidden units. -/
theorem gatedLayer_gelu_chained [Nonempty T] (hd : 2 ≤ Fintype.card d) (m : Type) [Fintype m]
    (hm : Fintype.card d ≤ Fintype.card m) :
    Chained (gatedLayer T d Skips.gelu m) (Fintype.card m) := by
  classical
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  exact gatedLayer_chained_co Skips.analyticOnNhd_gelu
    (fun hb => Skips.nonempty_blockData_geglu false m hb hd hm 1 (one_ne_zero_co hd) Set.univ
      Filter.univ_mem)
    fun hb ε hε => Skips.nonempty_blockDataRMS_geglu hε m hb hd hm 1 (one_ne_zero_co hd) Set.univ
      Filter.univ_mem

/-- **Softmax attention without an output gate,** if the sequences have at least two tokens, and
three with rotary embeddings, and `d_h ≤ d ≤ H d_h`. -/
theorem softmaxLayer_chained {n : ℕ} {H R U : Type} [Fintype H] [Fintype R] [Fintype U]
    [DecidableEq R] [DecidableEq U] {ϑ : R → ℝ} (hd : 2 ≤ Fintype.card d) (hn : 2 ≤ n)
    (hnR : Nonempty R → 3 ≤ n) (hϑ : HyperLatent.Angles ϑ)
    (hdh : 2 * Fintype.card R + Fintype.card U ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card H * (2 * Fintype.card R + Fintype.card U)) :
    Chained (softmaxLayer n d H R U ϑ) (Fintype.card H * (Fintype.card U ^ 2
      + 2 * Fintype.card R + (2 * Fintype.card R + Fintype.card U) ^ 2)) := by
  classical
  have hc : Fintype.card (RotChan R U) = 2 * Fintype.card R + Fintype.card U := card_rotChan R U
  have hne : Nonempty (RotChan R U) := by
    refine Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero fun h0 => ?_)
    rw [← hc, h0, Nat.mul_zero] at hH
    omega
  let sees : Fin n → Fin n → Prop := fun t s => s ≤ t
  let K : Fin n → Fin n → Matrix (RotChan R U) (RotChan R U) ℝ := fun t s =>
    rot fun m => ((t : ℝ) - (s : ℝ)) * ϑ m
  -- the last token sees two tokens before it, or the one before it if there are no rotations
  obtain ⟨t, s₁, s₂, h1, h2, ht1, ht2, hK1, hK2⟩ : ∃ t s₁ s₂ : Fin n, s₁ ≠ t ∧ s₂ ≠ t ∧ sees t s₁
      ∧ sees t s₂ ∧ K t s₁ = rot ϑ ∧ K t s₂ = rot ϑ * rot ϑ := by
    have h1 : (⟨n - 2, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ :=
      Fin.le_def.2 (by dsimp only; omega)
    have e1 : n - 1 - (n - 2) = 1 := by omega
    by_cases hR : Nonempty R
    · have hn3 := hnR hR
      have h2 : (⟨n - 3, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ :=
        Fin.le_def.2 (by dsimp only; omega)
      have e2 : n - 1 - (n - 3) = 2 := by omega
      refine ⟨⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 3, by omega⟩, ?_, ?_, h1, h2, ?_, ?_⟩
      · exact fun h => by have := Fin.ext_iff.1 h; dsimp only at this; omega
      · exact fun h => by have := Fin.ext_iff.1 h; dsimp only at this; omega
      · dsimp only [K]
        rw [kernel_eq_pow ϑ h1, e1, pow_one]
      · dsimp only [K]
        rw [kernel_eq_pow ϑ h2, e2, pow_two]
    · -- without rotations the kernel is `1`
      have hR' : IsEmpty R := not_nonempty_iff.1 hR
      refine ⟨⟨n - 1, by omega⟩, ⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩, ?_, ?_, h1, h1, ?_, ?_⟩
      · exact fun h => by have := Fin.ext_iff.1 h; dsimp only at this; omega
      · exact fun h => by have := Fin.ext_iff.1 h; dsimp only at this; omega
      · dsimp only [K]
        rw [SoftmaxHead.rot_eq_one, SoftmaxHead.rot_eq_one]
      · dsimp only [K]
        rw [SoftmaxHead.rot_eq_one, SoftmaxHead.rot_eq_one, Matrix.one_mul]
  -- the kernel does not vanish
  have hK0 : ∀ t' s', t' ≠ s' → K t' s' ≠ 0 := fun r s _ h => by
    have h2 := isUnit_rot (R := R) (U := U) fun m => ((r : ℝ) - (s : ℝ)) * ϑ m
    rw [show (rot fun m => ((r : ℝ) - (s : ℝ)) * ϑ m : Matrix (RotChan R U) (RotChan R U) ℝ) = 0
      from h, Matrix.det_zero] at h2
    exact not_isUnit_zero h2
  -- the block of the companion
  let A : Skips.Arch (Fin n) d 1 := Skips.Arch.attentionPos (L := 1) sees
    (id : Matrix (Fin n) d ℝ → Matrix (Fin n) d ℝ) (fun _ => H) (fun _ => RotChan R U)
    (fun _ => K) fun _ => 0
  have hb : Skips.IsAttentionPosBlock A 0 sees H (RotChan R U) K 0 :=
    ⟨Equiv.refl _, Equiv.refl _, fun _ _ _ => rfl⟩
  have hdh' : Fintype.card (RotChan R U) ≤ Fintype.card d := hc.trans_le hdh
  have hH' : Fintype.card d ≤ Fintype.card H * Fintype.card (RotChan R U) := by rwa [hc]
  have h0 := Skips.nonempty_blockData_attentionPos (A := A) (k := 0) false sees (fun _ => le_rfl) H
    (RotChan R U) K 0 hb t s₁ s₂ h1 h2 ht1 ht2 (rot ϑ) (isUnit_rot ϑ) hK1 hK2 hK0 hd hdh' hH' 1
    (one_ne_zero_co hd) Set.univ Filter.univ_mem
  have h3 := fun (ε : ℝ) (hε : 0 < ε) => Skips.nonempty_blockDataRMS_attentionPos (A := A) (k := 0)
    hε sees (fun _ => le_rfl) H (RotChan R U) K 0 hb t s₁ s₂ h1 h2 ht1 ht2 (rot ϑ) (isUnit_rot ϑ)
    hK1 hK2 hK0 hd hdh' hH' 1 (one_ne_zero_co hd) Set.univ Filter.univ_mem
  rw [finrank_commute_rot_fixed hϑ, hc] at h0
  simp only [finrank_commute_rot_fixed hϑ, hc] at h3
  exact chained_of_blockData_co A (attentionEquiv_co d H (RotChan R U))
    (attentionLayer_out_co sees H (RotChan R U) K 0) (softmaxLayer_hasSymmetries hϑ hdh).analytic
    h0 h3

end LinearHybrid
