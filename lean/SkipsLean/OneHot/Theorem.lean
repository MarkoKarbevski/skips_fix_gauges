import SkipsLean.OneHot.Exact
import SkipsLean.OneHot.Sphere
import SkipsLean.OneHot.SphereResidual
import SkipsLean.OneHot.Tail
import SkipsLean.OneHot.Rank
import SkipsLean.OneHot.UpperBound
import SkipsLean.OneHot.Softmax

/-!
# The functional dimension on one-hot inputs

Paper (extended abstract): the appendix on language models, the theorem on one-hot inputs. The
network reads one word of a vocabulary `V` per token, through a table with one row per word. It has
`L + 1` blocks: attention blocks with a position kernel and a position bias, in any order with MLP
blocks (all `tanh`, all GELU, all SwiGLU or all GeGLU). The first block is an attention block with
`H d_h = d`, every token sees itself, and the kernels satisfy `KernelAt`. For every vocabulary with
at least `V₀` words, where `V₀` depends on the other data of the network, and for almost all weights
the functional dimension on one-hot inputs is `P - m`, minus the dimension of the symmetries inside
the blocks, with

* `m = g` with identity skips, as for real inputs, where `g = d²`, `d (d - 1) / 2` and
  `d (d - 1) / 2 + 1` without normalization, for `ε > 0` and for `ε = 0`;
* `m = d² + (L + 1) g` without skips, without normalization and for `ε > 0`;
* `m = V + d (d - 1) / 2 + (L + 1) g` without skips and for `ε = 0`. Here "almost all weights" means
  almost all weights that can be joined to weights with a table of equal words without a zero row in
  a hidden state (`JoinedToEqualWords`). They form an open set (`isOpen_joinedToEqualWords`), which
  is not empty (`nonempty_joinedToEqualWords_…`).

With a softmax at the end and one output more, `d` more dimensions are lost
(`…_softmax`).
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

/-! ### Helpers: the domain of the network without skips, for `ε = 0` -/

section Domain

variable {T d dIn dOut V : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]

/-- Helper: the product of two matrix-valued maps analytic at a point is analytic there. -/
private theorem analyticAt_matMul_oht {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

omit [Fintype T] in
/-- Helper: a linear map of the parameters is analytic. -/
private theorem analyticAt_lin_oht {A : Arch T d L} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (l : Params A dIn dOut →ₗ[ℝ] F) (θ : Params A dIn dOut) :
    AnalyticAt ℝ l θ := by
  rw [← LinearMap.coe_toContinuousLinearMap' l]
  exact (LinearMap.toContinuousLinearMap l).analyticAt θ

/-- Helper: in the network without skips `h_j` is analytic in the weights where no earlier hidden
state has a zero row. -/
private theorem analyticAt_hidden_oht (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (x : Matrix T dIn ℝ)
    (j : Fin (L + 1)) (h : ∀ i, i < j → ∀ t, hidden A 0 θ x i t ≠ 0) :
    AnalyticAt ℝ (fun θ' : Params A dIn dOut => hidden A 0 θ' x j) θ := by
  classical
  have hχa : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) → AnalyticAt ℝ A.χ h := by
    rw [hχ]; exact analyticAt_rmsNorm_zero
  induction j using Fin.induction with
  | zero =>
    -- `h_0 = x E` is linear in `E`
    simp only [hidden_zero]
    exact analyticAt_matMul_oht analyticAt_const
      (analyticAt_lin_oht (Params.linE (A := A) (dIn := dIn) (dOut := dOut)) θ)
  | succ ℓ ih =>
    -- `h_{ℓ+1} = f_ℓ (N_0(h_ℓ) W) V`, and `N_0` is analytic at `h_ℓ`
    have hlt : ℓ.castSucc < ℓ.succ := Fin.castSucc_lt_succ
    have hh := ih fun i hi t => h i (hi.trans hlt) t
    have hN : AnalyticAt ℝ (fun θ' : Params A dIn dOut => A.χ (hidden A 0 θ' x ℓ.castSucc)) θ :=
      AnalyticAt.comp (f := fun θ' : Params A dIn dOut => hidden A 0 θ' x ℓ.castSucc) (x := θ)
        (hχa _ (h ℓ.castSucc hlt)) hh
    simp only [hidden_succ, Pi.zero_apply, Matrix.mul_zero, zero_add]
    exact analyticAt_matMul_oht ((hf ℓ _ (Set.mem_univ _)).comp (analyticAt_matMul_oht hN
      (analyticAt_lin_oht (Params.linRead (A := A) (dIn := dIn) (dOut := dOut) ℓ) θ)))
      (analyticAt_lin_oht (Params.linWrite (A := A) (dIn := dIn) (dOut := dOut) ℓ) θ)

/-- Helper: the weights at which no hidden state of a context has a zero row form an open set. -/
private theorem isOpen_nonzeroContexts_oht [DecidableEq T] [Fintype V] [DecidableEq V]
    (A : Arch T d L) (hχ : A.χ = rmsNorm 0) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) :
    IsOpen (nonzeroContexts A : Set (Params A V dOut)) := by
  -- finitely many conditions, each of which holds near `θ`: `h_j` is continuous at `θ`
  refine isOpen_iff_mem_nhds.2 fun θ hθ => ?_
  have key : ∀ (c : T → V) (j : Fin (L + 1)) (t : T), ∀ᶠ θ' in nhds θ,
      hidden A 0 θ' (oneHot c) j t ≠ 0 := by
    intro c j t
    have ha := analyticAt_pi_iff.1 (analyticAt_hidden_oht A hχ hf θ (oneHot c) j
      fun i _ => hθ c i) t
    exact ha.continuousAt.eventually_ne (hθ c j t)
  filter_upwards [Filter.eventually_all.2 fun c => Filter.eventually_all.2 fun j =>
    Filter.eventually_all.2 fun t => key c j t] with θ' h
  exact h

omit [Fintype T] in
/-- Helper: one output less, as a continuous map. -/
private theorem continuous_subLogit_oht (A : Arch T d L) (o : dOut) [DecidableEq dOut] :
    Continuous fun θ : Params A dIn dOut => θ.subLogit o := by
  let l : Params A dIn dOut →ₗ[ℝ] Params A dIn {j : dOut // j ≠ o} :=
    { toFun := fun θ => θ.subLogit o
      map_add' := fun a c => by
        show Params.mk _ _ _ _ = Params.mk _ _ _ _
        congr 1
        ext i j
        exact add_sub_add_comm (a.D i j) (c.D i j) (a.D i o) (c.D i o)
      map_smul' := fun r a => by
        show Params.mk _ _ _ _ = Params.mk _ _ _ _
        congr 1
        ext i j
        exact (mul_sub r (a.D i j) (a.D i o)).symm }
  exact l.continuous_of_finiteDimensional

omit [Fintype T] in
/-- Helper: weights that can be joined to weights with equal words stay so when an output is
removed: the hidden states do not read `D`. -/
private theorem joinedToEqualWords_subLogit_oht [DecidableEq T] [Fintype V] [DecidableEq V]
    [DecidableEq dOut] {A : Arch T d L} (o : dOut) {θ : Params A V dOut}
    (h : JoinedToEqualWords A θ) : JoinedToEqualWords A (θ.subLogit o) := by
  obtain ⟨θ₀, hE, hθ⟩ := h
  have h₀ : θ₀ ∈ nonzeroContexts A := connectedComponentIn_nonempty_iff.1 ⟨θ, hθ⟩
  have hsub : (fun θ : Params A V dOut => θ.subLogit o) ''
      connectedComponentIn (nonzeroContexts A) θ₀
      ⊆ nonzeroContexts A := by
    rintro _ ⟨θ', hθ', rfl⟩
    have h1 : θ' ∈ nonzeroContexts A := connectedComponentIn_subset _ _ hθ'
    exact h1
  -- the image of the component is connected and contains `θ₀.subLogit o`
  exact ⟨θ₀.subLogit o, hE, (isPreconnected_connectedComponentIn.image _
    (continuous_subLogit_oht A o).continuousOn).subset_connectedComponentIn
      ⟨θ₀, mem_connectedComponentIn h₀, rfl⟩ hsub ⟨θ, hθ, rfl⟩⟩

/-- Helper: a network that is defined on equal rows `v` can be given a table of equal words `v`. -/
private theorem exists_joinedToEqualWords_oht [DecidableEq T] [Fintype V] [DecidableEq V]
    [Nonempty T] [Nonempty V] {A : Arch T d L} (θ : Params A V dOut) {v : d → ℝ}
    (h : NonzeroFrom A θ 0 (rowsEq T v)) : ∃ θ : Params A V dOut, JoinedToEqualWords A θ := by
  refine ⟨{ θ with E := Matrix.of fun _ => v }, HullNonzero.joinedToEqualWords fun g hg => ?_⟩
  -- the convex hull of the words is the point `v`
  have hr : Set.range (Matrix.of fun _ : V => v) = {v} := Set.range_const
  have hgv : g = rowsEq T v := by
    funext t
    have h1 := hg t
    rw [show Set.range ({ θ with E := Matrix.of fun _ => v } : Params A V dOut).E = {v} from hr,
      convexHull_singleton] at h1
    exact h1
  rw [hgv]
  exact h

end Domain

/-- For `ε = 0` the weights that can be joined to weights with equal words form an open set. -/
theorem isOpen_joinedToEqualWords {T d dOut V : Type*} {L : ℕ} [Fintype T] [DecidableEq T]
    [Fintype d] [DecidableEq d] [Fintype dOut] [Fintype V] [DecidableEq V] (A : Arch T d L)
    (hχ : A.χ = rmsNorm 0) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) :
    IsOpen {θ : Params A V dOut | JoinedToEqualWords A θ} := by
  classical
  -- a union of components of an open set of a normed space
  have h : {θ : Params A V dOut | JoinedToEqualWords A θ}
      = ⋃ θ₀ ∈ {θ₀ : Params A V dOut | ∀ v v', θ₀.E v = θ₀.E v'},
        connectedComponentIn (nonzeroContexts A) θ₀ := by
    ext θ
    simp only [Set.mem_iUnion, exists_prop]
    exact Iff.rfl
  rw [h]
  exact isOpen_biUnion fun θ₀ _ => (isOpen_nonzeroContexts_oht A hχ hf).connectedComponentIn

/-! ### Helpers: from one choice of the weights to the value at almost all weights -/

section General

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut]

omit [DecidableEq d] in
/-- Helper: the rows of a one-hot matrix are not zero. -/
private theorem contextBatch_ne_zero_oht {V : Type*} [Fintype V] [DecidableEq V]
    (i : Fin (Fintype.card (T → V))) (t : T) : contextBatch T V i t ≠ 0 := by
  intro h
  have h1 := congrFun h ((Fintype.equivFin (T → V)).symm i t)
  have h2 : contextBatch T V i t ((Fintype.equivFin (T → V)).symm i t) = 1 := by
    simp [contextBatch, oneHot]
  rw [h2] at h1
  exact one_ne_zero h1

omit [DecidableEq d] in
/-- Helper: **without normalization, and for `ε > 0`,** one choice of weights with at most `m`
flat directions for every large vocabulary, and the upper bound with `m`, give the value. -/
private theorem exists_ae_eq_oht (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ) {m m' : ℕ}
    (h1 : ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], m₀ ≤ Fintype.card V →
      ∃ θ : Params A V dOut, Module.finrank ℝ (Params A V dOut) ≤ funDimOneHot A S θ + m')
    (hm : m' = m)
    (h2 : ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card d ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot A S θ + m ≤ Module.finrank ℝ (Params A V dOut)) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot A S θ + m = Module.finrank ℝ (Params A V dOut) := by
  subst hm
  obtain ⟨m₀, h1⟩ := h1
  refine ⟨max m₀ (Fintype.card d), fun V _ _ hV μ _ => ?_⟩
  obtain ⟨θ₀, h₀⟩ := h1 V ((le_max_left _ _).trans hV)
  filter_upwards [ae_funDimOneHot_ge A S hf hχ μ θ₀, h2 V ((le_max_right _ _).trans hV) μ]
    with θ h3 h4
  omega

/-- Helper: **with identity skips, for `ε = 0`.** -/
private theorem exists_ae_eq_residual_zero_oht [Nonempty T] (A : Arch T d L)
    (hχ : A.χ = rmsNorm 0) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hd : 2 ≤ Fintype.card d) {m m' : ℕ}
    (h1 : ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], m₀ ≤ Fintype.card V →
      ∃ θ : Params A V dOut, NonzeroOn A (contextBatch T V) θ ∧
        Module.finrank ℝ (Params A V dOut) ≤ funDimOneHot A 1 θ + m')
    (hm : m' = m)
    (h2 : ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card d ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot A 1 θ + m ≤ Module.finrank ℝ (Params A V dOut)) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        NonzeroOn A (contextBatch T V) θ ∧
        funDimOneHot A 1 θ + m = Module.finrank ℝ (Params A V dOut) := by
  subst hm
  obtain ⟨m₀, h1⟩ := h1
  refine ⟨max m₀ (Fintype.card d), fun V _ _ hV μ _ => ?_⟩
  obtain ⟨θ₀, hn, h₀⟩ := h1 V ((le_max_left _ _).trans hV)
  have h5 : ∀ᵐ θ ∂μ, NonzeroOn A (contextBatch T V) θ :=
    ae_iff.2 (measure_compl_nonzeroOn hχ hf hd (contextBatch T V) contextBatch_ne_zero_oht μ)
  filter_upwards [ae_funDimOneHot_ge_residual_zero A hχ hf hd μ θ₀ hn,
    h2 V ((le_max_right _ _).trans hV) μ, h5] with θ h3 h4 h5
  exact ⟨h5, by omega⟩

/-- Helper: **without skips, for `ε = 0`.** The number `m` may depend on the number of words. -/
private theorem exists_ae_eq_skipless_zero_oht [Nonempty T] (A : Arch T d L)
    (hχ : A.χ = rmsNorm 0) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (hd : 2 ≤ Fintype.card d) (hrow : ∀ ℓ, KeepsEqualRows A ℓ) {m m' : ℕ → ℕ}
    (h1 : ∃ m₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], m₀ ≤ Fintype.card V →
      ∃ θ : Params A V dOut, HullNonzero A θ ∧
        Module.finrank ℝ (Params A V dOut) ≤ funDimOneHot A 0 θ + m' (Fintype.card V))
    (hm : ∀ v, m' v = m v)
    (h2 : ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card d ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot A 0 θ + m (Fintype.card V) ≤ Module.finrank ℝ (Params A V dOut)) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        JoinedToEqualWords A θ →
        funDimOneHot A 0 θ + m (Fintype.card V) = Module.finrank ℝ (Params A V dOut) := by
  obtain ⟨m₀, h1⟩ := h1
  refine ⟨max m₀ (Fintype.card d), fun V _ _ hV μ _ => ?_⟩
  have hV2 := (le_max_right _ _).trans hV
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨θ₀, hn, h₀⟩ := h1 V ((le_max_left _ _).trans hV)
  rw [hm] at h₀
  filter_upwards [ae_funDimOneHot_ge_skipless_zero A hχ hf hd hrow μ θ₀ hn.joinedToEqualWords,
    h2 V hV2 μ] with θ h3 h4 h5
  have h6 := h3 h5
  omega

omit [DecidableEq d] in
/-- Helper: **a softmax at the end,** from the value with one output less. -/
private theorem exists_ae_eq_softmax_oht [DecidableEq dOut] (A : Arch T d L)
    (S : Fin L → Matrix d d ℝ) (o : dOut) {m : ℕ}
    (h : ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V {j : dOut // j ≠ o})) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot A S θ + m = Module.finrank ℝ (Params A V {j : dOut // j ≠ o})) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax A S θ + (Fintype.card d + m)
          = Module.finrank ℝ (Params A V dOut) := by
  obtain ⟨V₀, h⟩ := h
  exact ⟨V₀, fun V _ _ hV μ _ => ae_funDimOneHotSoftmax A S o μ Measure.addHaar
    (h V hV Measure.addHaar)⟩

omit [DecidableEq d] in
/-- Helper: a softmax at the end, without skips and for `ε = 0`. -/
private theorem exists_ae_eq_softmax_zero_oht [DecidableEq dOut] (A : Arch T d L) (o : dOut)
    {m : ℕ → ℕ}
    (h : ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V {j : dOut // j ≠ o})) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        JoinedToEqualWords A θ → funDimOneHot A 0 θ + m (Fintype.card V)
          = Module.finrank ℝ (Params A V {j : dOut // j ≠ o})) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params A V dOut)) [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        JoinedToEqualWords A θ → funDimOneHotSoftmax A 0 θ
          + (Fintype.card d + m (Fintype.card V)) = Module.finrank ℝ (Params A V dOut) := by
  obtain ⟨V₀, h⟩ := h
  refine ⟨V₀, fun V _ _ hV μ _ => ?_⟩
  filter_upwards [ae_subLogit A o μ Measure.addHaar (h V hV Measure.addHaar)] with θ hθ hj
  have h1 := hθ (joinedToEqualWords_subLogit_oht o hj)
  rw [funDimOneHotSoftmax_eq A 0 o θ, finrank_params_subLogit A o]
  omega

/-- Helper: one output less leaves at least `d` outputs. -/
private theorem exists_output_oht (dOut : Type*) [Fintype dOut] [DecidableEq dOut] {n : ℕ}
    (h : n < Fintype.card dOut) : ∃ o : dOut, n ≤ Fintype.card {j : dOut // j ≠ o} := by
  obtain ⟨o⟩ : Nonempty dOut := Fintype.card_pos_iff.1 (by omega)
  have hc : Fintype.card dOut = Fintype.card {j : dOut // j ≠ o} + 1 := by
    rw [← Fintype.card_option]
    exact (Fintype.card_congr (Equiv.optionSubtypeNe o)).symm
  exact ⟨o, by omega⟩

end General

variable {T : Type u} {d dOut : Type*} {L : ℕ} [Fintype T] [DecidableEq T] [Fintype d]
  [DecidableEq d] [Fintype dOut]
variable {H dh hid : Fin (L + 1) → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {ε : ℝ} {σ : ℝ → ℝ}
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
  {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ}

/-! ### Helpers: the blocks after the first one, the activations, the count -/

omit [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the blocks after the first one are attention blocks and MLP blocks. -/
private theorem attentionOrMlp_succ_oht (hk : AttentionOrMlp d H dh hid) :
    AttentionOrMlp d (fun ℓ : Fin L => H ℓ.succ) (fun ℓ => dh ℓ.succ) fun ℓ => hid ℓ.succ :=
  ⟨fun ℓ => hk.width_head ℓ.succ, fun ℓ => hk.kind ℓ.succ⟩

omit [Fintype T] [DecidableEq T] [DecidableRel sees] in
/-- Helper: their kernels satisfy `KernelAt`. -/
private theorem kernelAt_succ_oht {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    KernelAt sees (fun ℓ : Fin L => K ℓ.succ) (fun ℓ => R ℓ.succ) t s₁ s₂ :=
  ⟨hK.ne₁, hK.ne₂, hK.sees₁, hK.sees₂, fun ℓ => hK.isUnit ℓ.succ, fun ℓ => hK.eq₁ ℓ.succ,
    fun ℓ => hK.eq₂ ℓ.succ, fun ℓ => hK.ne_zero ℓ.succ, fun ℓ => hK.comm ℓ.succ⟩

omit [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: heads of total width `d ≥ 2` do not have width `0`. -/
private theorem nonempty_width_oht (hd : 2 ≤ Fintype.card d)
    (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d) : Nonempty (dh 0) := by
  by_contra h
  rw [not_nonempty_iff] at h
  rw [Fintype.card_eq_zero (α := dh 0), mul_zero] at hH
  omega

private theorem analytic_mlp_act_oht (hσ : σ = Real.tanh ∨ σ = gelu) :
    AnalyticOnNhd ℝ σ Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_tanh
  · exact analyticOnNhd_gelu

private theorem analytic_gated_act_oht (hσ : σ = silu ∨ σ = gelu) :
    AnalyticOnNhd ℝ σ Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_silu
  · exact analyticOnNhd_gelu

omit [DecidableEq T] [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the maps of the blocks are analytic. -/
private theorem analytic_mlp_oht (hσ : σ = Real.tanh ∨ σ = gelu)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin (L + 1)) :
    AnalyticOnNhd ℝ ((Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b).f ℓ)
      Set.univ :=
  analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
    (analyticOnNhd_f_mlp (analytic_mlp_act_oht hσ) ℓ)

omit [DecidableEq T] [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
private theorem analytic_gated_oht (hσ : σ = silu ∨ σ = gelu)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin (L + 1)) :
    AnalyticOnNhd ℝ ((Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b).f ℓ)
      Set.univ :=
  analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
    (analyticOnNhd_f_gated (analytic_gated_act_oht hσ) ℓ)

private theorem gelu_zero_oht (z : ℝ) (h : gelu z = 0) : z = 0 :=
  (mul_eq_zero.1 h).resolve_right (gaussCdf_pos z).ne'

/-- Helper: the activations vanish only at `0`. -/
private theorem mlp_act_zero_oht (hσ : σ = Real.tanh ∨ σ = gelu) (z : ℝ) (h : σ z = 0) :
    z = 0 := by
  rcases hσ with rfl | rfl
  · rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Real.sinh_eq_zero] at h
    exact h.resolve_right (Real.cosh_pos z).ne'
  · exact gelu_zero_oht z h

private theorem gated_act_zero_oht (hσ : σ = silu ∨ σ = gelu) (z : ℝ) (h : σ z = 0) :
    z = 0 := by
  rcases hσ with rfl | rfl
  · exact (div_eq_zero_iff.1 h).resolve_right (by positivity)
  · exact gelu_zero_oht z h

/-- Helper: the symmetries inside block `0` and inside the other blocks are those inside all
blocks. -/
private theorem count_oht (a : Fin (L + 1) → ℕ) :
    ∑ ℓ, a ℓ = ∑ ℓ : Fin L, a ℓ.succ + a 0 := by
  rw [Fin.sum_univ_succ, add_comm]

/-- Helper: the first block has no hidden units. -/
private theorem count_hid_oht (h0 : IsEmpty (hid 0)) :
    ∑ ℓ, Fintype.card (hid ℓ) = ∑ ℓ : Fin L, Fintype.card (hid ℓ.succ) := by
  rw [Fin.sum_univ_succ, Fintype.card_eq_zero (α := hid 0), zero_add]

/-! ### A linear readout at the end -/

/-- Identity skips, no normalization, `tanh` or GELU. -/
theorem exists_ae_funDimOneHot_attentionPosMlp_residual
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot (Arch.attentionPosMlp sees σ id H dh hid K b) 1 θ
            + (Fintype.card d ^ 2
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut) := by
  have hw := nonempty_width_oht hd hH
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights of the blocks after the first one
  obtain ⟨θ', hg⟩ := exists_tailGood_attentionPosMlp_residual (dIn := Fin 0)
    (dOut := dOut) (hid := fun ℓ : Fin L => hid ℓ.succ)
    (b := fun ℓ : Fin L => b ℓ.succ) hσ hd hdOut (attentionOrMlp_succ_oht hk) hrefl
    (kernelAt_succ_oht hK)
  -- one choice of the weights for every large vocabulary
  have h1 := exists_weights_oneHot_residual
    (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b)
    (Or.inl rfl) (analytic_mlp_oht hσ _) hd sees hrefl hH
    (isAttentionPosBlock_sum K b _ 0 h0 h0) hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂
    (hK.isUnit 0) (hK.eq₁ 0) (hK.eq₂ 0) (hK.ne_zero 0 hw) θ' hg
  refine exists_ae_eq_oht
    (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b)
    1 (analytic_mlp_oht hσ _) analyticOnNhd_id h1 ?_
    fun V _ _ hV μ _ => ?_
  · -- the count
    rw [count_oht fun ℓ => Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)]
    ring
  · -- the upper bound
    filter_upwards [ae_funDim_add_le_residual_attentionPosMlp (sees := sees)
      (σ := σ) K b R hK.comm μ hV hk.width_head] with θ hθ
    exact (Nat.add_le_add_right (funDimOneHot_le_funDim _ _ θ) _).trans hθ

/-- Identity skips, no normalization, SwiGLU or GeGLU. -/
theorem exists_ae_funDimOneHot_attentionPosGated_residual
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ
            + (Fintype.card d ^ 2
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut) := by
  have hw := nonempty_width_oht hd hH
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights of the blocks after the first one
  obtain ⟨θ', hg⟩ := exists_tailGood_attentionPosGated_residual (dIn := Fin 0)
    (dOut := dOut) (hid := fun ℓ : Fin L => hid ℓ.succ)
    (b := fun ℓ : Fin L => b ℓ.succ) hσ hd hdOut (attentionOrMlp_succ_oht hk) hrefl
    (kernelAt_succ_oht hK)
  -- one choice of the weights for every large vocabulary
  have h1 := exists_weights_oneHot_residual
    (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
    (Or.inl rfl) (analytic_gated_oht hσ _) hd sees hrefl hH
    (isAttentionPosBlock_sum K b _ 0 (isEmpty_sum.2 ⟨h0, h0⟩) h0) hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂
    (hK.isUnit 0) (hK.eq₁ 0) (hK.eq₂ 0) (hK.ne_zero 0 hw) θ' hg
  refine exists_ae_eq_oht
    (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
    1 (analytic_gated_oht hσ _) analyticOnNhd_id h1 ?_
    fun V _ _ hV μ _ => ?_
  · -- the count
    rw [count_oht fun ℓ => Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2), count_hid_oht h0]
    ring
  · -- the upper bound
    filter_upwards [ae_funDim_add_le_residual_attentionPosGated (sees := sees)
      (σ := σ) K b R hK.comm μ hV hk.width_head] with θ hθ
    exact (Nat.add_le_add_right (funDimOneHot_le_funDim _ _ θ) _).trans hθ

/-- Identity skips, `ε > 0`, `tanh` or GELU. -/
theorem exists_ae_funDimOneHot_attentionPosMlp_residual_rmsNorm
    (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 1 θ
            + (Fintype.card d * (Fintype.card d - 1) / 2
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut) := by
  have hw := nonempty_width_oht hd hH
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights of the blocks after the first one
  obtain ⟨θ', hg⟩ := exists_tailGood_attentionPosMlp_residual_rmsNorm (dIn := Fin 0)
    (dOut := dOut) (hid := fun ℓ : Fin L => hid ℓ.succ)
    (b := fun ℓ : Fin L => b ℓ.succ) hε hσ hd hdOut (attentionOrMlp_succ_oht hk) hrefl
    (kernelAt_succ_oht hK)
  -- one choice of the weights for every large vocabulary
  have h1 := exists_weights_oneHot_residual
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
    (Or.inr ⟨ε, hε, rfl⟩) (analytic_mlp_oht hσ _) hd sees hrefl hH
    (isAttentionPosBlock_sum K b _ 0 h0 h0) hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂
    (hK.isUnit 0) (hK.eq₁ 0) (hK.eq₂ 0) (hK.ne_zero 0 hw) θ' hg
  refine exists_ae_eq_oht
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
    1 (analytic_mlp_oht hσ _) (analyticOnNhd_rmsNorm hε) h1 ?_
    fun V _ _ hV μ _ => ?_
  · -- the count
    rw [count_oht fun ℓ => Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)]
    ring
  · -- the upper bound
    filter_upwards [ae_funDim_add_le_residual_attentionPosMlp_rmsNorm (sees := sees)
      (σ := σ) K b R ε hK.comm μ hV hk.width_head] with θ hθ
    exact (Nat.add_le_add_right (funDimOneHot_le_funDim _ _ θ) _).trans hθ

/-- Identity skips, `ε > 0`, SwiGLU or GeGLU. -/
theorem exists_ae_funDimOneHot_attentionPosGated_residual_rmsNorm
    (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ
            + (Fintype.card d * (Fintype.card d - 1) / 2
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
                V dOut) := by
  have hw := nonempty_width_oht hd hH
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights of the blocks after the first one
  obtain ⟨θ', hg⟩ := exists_tailGood_attentionPosGated_residual_rmsNorm (dIn := Fin 0)
    (dOut := dOut) (hid := fun ℓ : Fin L => hid ℓ.succ)
    (b := fun ℓ : Fin L => b ℓ.succ) hε hσ hd hdOut (attentionOrMlp_succ_oht hk) hrefl
    (kernelAt_succ_oht hK)
  -- one choice of the weights for every large vocabulary
  have h1 := exists_weights_oneHot_residual
    (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
    (Or.inr ⟨ε, hε, rfl⟩) (analytic_gated_oht hσ _) hd sees hrefl hH
    (isAttentionPosBlock_sum K b _ 0 (isEmpty_sum.2 ⟨h0, h0⟩) h0) hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂
    (hK.isUnit 0) (hK.eq₁ 0) (hK.eq₂ 0) (hK.ne_zero 0 hw) θ' hg
  refine exists_ae_eq_oht
    (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
    1 (analytic_gated_oht hσ _) (analyticOnNhd_rmsNorm hε) h1 ?_
    fun V _ _ hV μ _ => ?_
  · -- the count
    rw [count_oht fun ℓ => Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2), count_hid_oht h0]
    ring
  · -- the upper bound
    filter_upwards [ae_funDim_add_le_residual_attentionPosGated_rmsNorm (sees := sees)
      (σ := σ) K b R ε hK.comm μ hV hk.width_head] with θ hθ
    exact (Nat.add_le_add_right (funDimOneHot_le_funDim _ _ θ) _).trans hθ

/-- Identity skips, `ε = 0`, `tanh` or GELU. -/
theorem exists_ae_funDimOneHot_attentionPosMlp_residual_rmsNorm_zero
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        NonzeroOn (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b)
          (contextBatch T V) θ ∧
        funDimOneHot (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1 θ
            + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut) := by
  have hw := nonempty_width_oht hd hH
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights of the blocks after the first one
  obtain ⟨θ', hg⟩ := exists_sphereDirs_attentionPosMlp_le (dIn := Fin 0)
    (dOut := dOut) (hid := fun ℓ : Fin L => hid ℓ.succ)
    (b := fun ℓ : Fin L => b ℓ.succ) hσ hd (fun ℓ => hk.width_head ℓ.succ) (hrefl t)
    (kernelAt_succ_oht hK) (rmsNorm 0)
  -- one choice of the weights for every large vocabulary
  have h1 := exists_weights_oneHot_residual_zero
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
    rfl (analytic_mlp_oht hσ _) hd hdOut sees hrefl hH
    (isAttentionPosBlock_sum K b _ 0 h0 h0) hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂
    (hK.isUnit 0) (hK.eq₁ 0) (hK.eq₂ 0) (hK.ne_zero 0 hw) θ' hg
  refine exists_ae_eq_residual_zero_oht
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
    rfl (analytic_mlp_oht hσ _) hd h1 ?_
    fun V _ _ hV μ _ => ?_
  · -- the count
    rw [count_oht fun ℓ => Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)]
    ring
  · -- the upper bound
    filter_upwards [ae_funDim_add_le_residual_attentionPosMlp_rmsNorm_zero (sees := sees)
      (σ := σ) K b R hK.comm μ hV hk.width_head] with θ hθ
    exact (Nat.add_le_add_right (funDimOneHot_le_funDim _ _ θ) _).trans hθ

/-- Identity skips, `ε = 0`, SwiGLU or GeGLU. -/
theorem exists_ae_funDimOneHot_attentionPosGated_residual_rmsNorm_zero
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        NonzeroOn (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b)
          (contextBatch T V) θ ∧
        funDimOneHot (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1 θ
            + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
                V dOut) := by
  have hw := nonempty_width_oht hd hH
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights of the blocks after the first one
  obtain ⟨θ', hg⟩ := exists_sphereDirs_attentionPosGated_le (dIn := Fin 0)
    (dOut := dOut) (hid := fun ℓ : Fin L => hid ℓ.succ)
    (b := fun ℓ : Fin L => b ℓ.succ) hσ hd (fun ℓ => hk.width_head ℓ.succ) (hrefl t)
    (kernelAt_succ_oht hK) (rmsNorm 0)
  -- one choice of the weights for every large vocabulary
  have h1 := exists_weights_oneHot_residual_zero
    (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
    rfl (analytic_gated_oht hσ _) hd hdOut sees hrefl hH
    (isAttentionPosBlock_sum K b _ 0 (isEmpty_sum.2 ⟨h0, h0⟩) h0) hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂
    (hK.isUnit 0) (hK.eq₁ 0) (hK.eq₂ 0) (hK.ne_zero 0 hw) θ' hg
  refine exists_ae_eq_residual_zero_oht
    (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
    rfl (analytic_gated_oht hσ _) hd h1 ?_
    fun V _ _ hV μ _ => ?_
  · -- the count
    rw [count_oht fun ℓ => Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2), count_hid_oht h0]
    ring
  · -- the upper bound
    filter_upwards [ae_funDim_add_le_residual_attentionPosGated_rmsNorm_zero (sees := sees)
      (σ := σ) K b R hK.comm μ hV hk.width_head] with θ hθ
    exact (Nat.add_le_add_right (funDimOneHot_le_funDim _ _ θ) _).trans hθ

/-- No skips, no normalization, `tanh` or GELU. -/
theorem exists_ae_funDimOneHot_attentionPosMlp_skipless
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot (Arch.attentionPosMlp sees σ id H dh hid K b) 0 θ
            + ((Fintype.card d ^ 2 + (L + 1) * Fintype.card d ^ 2)
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut) := by
  have hw := nonempty_width_oht hd hH
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights of the blocks after the first one
  obtain ⟨θ', hg⟩ := exists_tailGood_attentionPosMlp_skipless (dIn := Fin 0)
    (dOut := dOut) (hid := fun ℓ : Fin L => hid ℓ.succ)
    (b := fun ℓ : Fin L => b ℓ.succ) hσ hd hdOut (attentionOrMlp_succ_oht hk) hrefl
    (kernelAt_succ_oht hK)
  -- one choice of the weights for every large vocabulary
  have h1 := exists_weights_oneHot_skipless
    (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b)
    (Or.inl rfl) (analytic_mlp_oht hσ _) hd sees hrefl hH
    (isAttentionPosBlock_sum K b _ 0 h0 h0) hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂
    (hK.isUnit 0) (hK.eq₁ 0) (hK.eq₂ 0) (hK.ne_zero 0 hw) θ' hg
  refine exists_ae_eq_oht
    (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b)
    0 (analytic_mlp_oht hσ _) analyticOnNhd_id h1 ?_
    fun V _ _ hV μ _ => ?_
  · -- the count
    rw [count_oht fun ℓ => Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)]
    ring
  · -- the upper bound
    rw [show Fintype.card d ^ 2 + (L + 1) * Fintype.card d ^ 2
      = (L + 1 + 1) * Fintype.card d ^ 2 by ring]
    filter_upwards [ae_funDim_add_le_skipless_attentionPosMlp (sees := sees)
      (σ := σ) K b R hK.comm μ hV hk.width_head hk.width_total] with θ hθ
    exact (Nat.add_le_add_right (funDimOneHot_le_funDim _ _ θ) _).trans hθ

/-- No skips, no normalization, SwiGLU or GeGLU. -/
theorem exists_ae_funDimOneHot_attentionPosGated_skipless
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot (Arch.attentionPosGated sees σ id H dh hid K b) 0 θ
            + ((Fintype.card d ^ 2 + (L + 1) * Fintype.card d ^ 2)
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut) := by
  have hw := nonempty_width_oht hd hH
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights of the blocks after the first one
  obtain ⟨θ', hg⟩ := exists_tailGood_attentionPosGated_skipless (dIn := Fin 0)
    (dOut := dOut) (hid := fun ℓ : Fin L => hid ℓ.succ)
    (b := fun ℓ : Fin L => b ℓ.succ) hσ hd hdOut (attentionOrMlp_succ_oht hk) hrefl
    (kernelAt_succ_oht hK)
  -- one choice of the weights for every large vocabulary
  have h1 := exists_weights_oneHot_skipless
    (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
    (Or.inl rfl) (analytic_gated_oht hσ _) hd sees hrefl hH
    (isAttentionPosBlock_sum K b _ 0 (isEmpty_sum.2 ⟨h0, h0⟩) h0) hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂
    (hK.isUnit 0) (hK.eq₁ 0) (hK.eq₂ 0) (hK.ne_zero 0 hw) θ' hg
  refine exists_ae_eq_oht
    (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b)
    0 (analytic_gated_oht hσ _) analyticOnNhd_id h1 ?_
    fun V _ _ hV μ _ => ?_
  · -- the count
    rw [count_oht fun ℓ => Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2), count_hid_oht h0]
    ring
  · -- the upper bound
    rw [show Fintype.card d ^ 2 + (L + 1) * Fintype.card d ^ 2
      = (L + 1 + 1) * Fintype.card d ^ 2 by ring]
    filter_upwards [ae_funDim_add_le_skipless_attentionPosGated (sees := sees)
      (σ := σ) K b R hK.comm μ hV hk.width_head hk.width_total] with θ hθ
    exact (Nat.add_le_add_right (funDimOneHot_le_funDim _ _ θ) _).trans hθ

/-- No skips, `ε > 0`, `tanh` or GELU. -/
theorem exists_ae_funDimOneHot_attentionPosMlp_skipless_rmsNorm
    (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 0 θ
            + ((Fintype.card d ^ 2 + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2))
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut) := by
  have hw := nonempty_width_oht hd hH
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights of the blocks after the first one
  obtain ⟨θ', hg⟩ := exists_tailGood_attentionPosMlp_skipless_rmsNorm (dIn := Fin 0)
    (dOut := dOut) (hid := fun ℓ : Fin L => hid ℓ.succ)
    (b := fun ℓ : Fin L => b ℓ.succ) hε hσ hd hdOut (attentionOrMlp_succ_oht hk) hrefl
    (kernelAt_succ_oht hK)
  -- one choice of the weights for every large vocabulary
  have h1 := exists_weights_oneHot_skipless
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
    (Or.inr ⟨ε, hε, rfl⟩) (analytic_mlp_oht hσ _) hd sees hrefl hH
    (isAttentionPosBlock_sum K b _ 0 h0 h0) hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂
    (hK.isUnit 0) (hK.eq₁ 0) (hK.eq₂ 0) (hK.ne_zero 0 hw) θ' hg
  refine exists_ae_eq_oht
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
    0 (analytic_mlp_oht hσ _) (analyticOnNhd_rmsNorm hε) h1 ?_
    fun V _ _ hV μ _ => ?_
  · -- the count
    rw [count_oht fun ℓ => Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)]
    ring
  · -- the upper bound
    exact ae_funDimOneHot_add_le_skipless_attentionPosMlp_rmsNorm (sees := sees)
      (σ := σ) K b R hε hd hK.comm μ hV hk.width_head hk.width_total

/-- No skips, `ε > 0`, SwiGLU or GeGLU. -/
theorem exists_ae_funDimOneHot_attentionPosGated_skipless_rmsNorm
    (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHot (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 0 θ
            + ((Fintype.card d ^ 2 + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2))
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
                V dOut) := by
  have hw := nonempty_width_oht hd hH
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights of the blocks after the first one
  obtain ⟨θ', hg⟩ := exists_tailGood_attentionPosGated_skipless_rmsNorm (dIn := Fin 0)
    (dOut := dOut) (hid := fun ℓ : Fin L => hid ℓ.succ)
    (b := fun ℓ : Fin L => b ℓ.succ) hε hσ hd hdOut (attentionOrMlp_succ_oht hk) hrefl
    (kernelAt_succ_oht hK)
  -- one choice of the weights for every large vocabulary
  have h1 := exists_weights_oneHot_skipless
    (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
    (Or.inr ⟨ε, hε, rfl⟩) (analytic_gated_oht hσ _) hd sees hrefl hH
    (isAttentionPosBlock_sum K b _ 0 (isEmpty_sum.2 ⟨h0, h0⟩) h0) hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂
    (hK.isUnit 0) (hK.eq₁ 0) (hK.eq₂ 0) (hK.ne_zero 0 hw) θ' hg
  refine exists_ae_eq_oht
    (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
    0 (analytic_gated_oht hσ _) (analyticOnNhd_rmsNorm hε) h1 ?_
    fun V _ _ hV μ _ => ?_
  · -- the count
    rw [count_oht fun ℓ => Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2), count_hid_oht h0]
    ring
  · -- the upper bound
    exact ae_funDimOneHot_add_le_skipless_attentionPosGated_rmsNorm (sees := sees)
      (σ := σ) K b R hε hd hK.comm μ hV hk.width_head hk.width_total

/-- No skips, `ε = 0`, `tanh` or GELU. -/
theorem exists_ae_funDimOneHot_attentionPosMlp_skipless_rmsNorm_zero
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        JoinedToEqualWords (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) θ →
        funDimOneHot (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0 θ
            + ((Fintype.card V + Fintype.card d * (Fintype.card d - 1) / 2
                  + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1))
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut) := by
  have hw := nonempty_width_oht hd hH
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights of the blocks after the first one
  obtain ⟨θ', v, hv, hg⟩ := exists_goodAt_attentionPosMlp_zero (dIn := Fin 0)
    (dOut := dOut) (hid := fun ℓ : Fin L => hid ℓ.succ)
    (b := fun ℓ : Fin L => b ℓ.succ) hσ hd hdOut (attentionOrMlp_succ_oht hk) hrefl
    (kernelAt_succ_oht hK)
  -- one choice of the weights for every large vocabulary
  have h1 := exists_weights_oneHot_skipless_zero
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
    rfl (analytic_mlp_oht hσ _) hd sees hrefl hH
    (isAttentionPosBlock_sum K b _ 0 h0 h0) hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂
    (hK.isUnit 0) (hK.eq₁ 0) (hK.eq₂ 0) (hK.ne_zero 0 hw) θ' hv hg
  refine exists_ae_eq_skipless_zero_oht
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
    rfl (analytic_mlp_oht hσ _) hd
    (keepsEqualRows_attentionPosMlp (mlp_act_zero_oht hσ) _ hd hk hrefl)
    (m := fun v => (v + Fintype.card d * (Fintype.card d - 1) / 2
      + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)) + ∑ ℓ, Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
    (m' := fun v => v + Fintype.card d * (Fintype.card d - 1) / 2
      + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
      + ∑ ℓ : Fin L, Fintype.card (H ℓ.succ)
      * (Module.finrank ℝ (commutant (R ℓ.succ)) + Fintype.card (dh ℓ.succ) ^ 2))
      + Fintype.card (H 0) * (Module.finrank ℝ (commutant (R 0)) + Fintype.card (dh 0) ^ 2))
    h1 (fun v => ?_) fun V _ _ hV μ _ => ?_
  · -- the count
    rw [count_oht fun ℓ => Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)]
    ring
  · -- the upper bound
    exact ae_funDimOneHot_add_le_skipless_attentionPosMlp_rmsNorm_zero (sees := sees)
      (σ := σ) K b R hd hK.comm μ hV hk.width_head hk.width_total

/-- No skips, `ε = 0`, SwiGLU or GeGLU. -/
theorem exists_ae_funDimOneHot_attentionPosGated_skipless_rmsNorm_zero
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        JoinedToEqualWords (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) θ →
        funDimOneHot (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0 θ
            + ((Fintype.card V + Fintype.card d * (Fintype.card d - 1) / 2
                  + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1))
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
                V dOut) := by
  have hw := nonempty_width_oht hd hH
  have : Nonempty T := ⟨t⟩
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights of the blocks after the first one
  obtain ⟨θ', v, hv, hg⟩ := exists_goodAt_attentionPosGated_zero (dIn := Fin 0)
    (dOut := dOut) (hid := fun ℓ : Fin L => hid ℓ.succ)
    (b := fun ℓ : Fin L => b ℓ.succ) hσ hd hdOut (attentionOrMlp_succ_oht hk) hrefl
    (kernelAt_succ_oht hK)
  -- one choice of the weights for every large vocabulary
  have h1 := exists_weights_oneHot_skipless_zero
    (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
    rfl (analytic_gated_oht hσ _) hd sees hrefl hH
    (isAttentionPosBlock_sum K b _ 0 (isEmpty_sum.2 ⟨h0, h0⟩) h0) hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂
    (hK.isUnit 0) (hK.eq₁ 0) (hK.eq₂ 0) (hK.ne_zero 0 hw) θ' hv hg
  refine exists_ae_eq_skipless_zero_oht
    (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
    rfl (analytic_gated_oht hσ _) hd
    (keepsEqualRows_attentionPosGated (gated_act_zero_oht hσ) _ hd hk hrefl)
    (m := fun v => (v + Fintype.card d * (Fintype.card d - 1) / 2
      + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)) + (∑ ℓ, Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
      + ∑ ℓ, Fintype.card (hid ℓ)))
    (m' := fun v => v + Fintype.card d * (Fintype.card d - 1) / 2
      + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
      + (∑ ℓ : Fin L, Fintype.card (H ℓ.succ)
      * (Module.finrank ℝ (commutant (R ℓ.succ)) + Fintype.card (dh ℓ.succ) ^ 2)
      + ∑ ℓ : Fin L, Fintype.card (hid ℓ.succ)))
      + Fintype.card (H 0) * (Module.finrank ℝ (commutant (R 0)) + Fintype.card (dh 0) ^ 2))
    h1 (fun v => ?_) fun V _ _ hV μ _ => ?_
  · -- the count
    rw [count_oht fun ℓ => Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2), count_hid_oht h0]
    ring
  · -- the upper bound
    exact ae_funDimOneHot_add_le_skipless_attentionPosGated_rmsNorm_zero (sees := sees)
      (σ := σ) K b R hd hK.comm μ hV hk.width_head hk.width_total

/-- Without skips and for `ε = 0` some weights can be joined to weights with equal words,
`tanh` or GELU. -/
theorem nonempty_joinedToEqualWords_attentionPosMlp
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂)
    (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] :
    ∃ θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
        V dOut,
      JoinedToEqualWords (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) θ := by
  have : Nonempty T := ⟨t⟩
  -- weights at which the network is defined on equal rows `v`
  obtain ⟨θ, v, -, hg⟩ := exists_goodAt_attentionPosMlp_zero (dIn := V) (dOut := dOut) (b := b)
    hσ hd hdOut hk hrefl hK
  exact exists_joinedToEqualWords_oht θ hg.nonzero

/-- Without skips and for `ε = 0` some weights can be joined to weights with equal words,
SwiGLU or GeGLU. -/
theorem nonempty_joinedToEqualWords_attentionPosGated
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂)
    (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] :
    ∃ θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
        V dOut,
      JoinedToEqualWords (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) θ := by
  have : Nonempty T := ⟨t⟩
  -- weights at which the network is defined on equal rows `v`
  obtain ⟨θ, v, -, hg⟩ := exists_goodAt_attentionPosGated_zero (dIn := V) (dOut := dOut) (b := b)
    hσ hd hdOut hk hrefl hK
  exact exists_joinedToEqualWords_oht θ hg.nonzero

/-! ### A softmax at the end -/

/-- Identity skips, no normalization, `tanh` or GELU, with a softmax at the end. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosMlp_residual [DecidableEq dOut]
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d < Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosMlp sees σ id H dh hid K b) 1 θ
            + (Fintype.card d + (Fintype.card d ^ 2
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut) := by
  -- the network with one output less
  obtain ⟨o, ho⟩ := exists_output_oht dOut hdOut
  exact exists_ae_eq_softmax_oht _ 1 o
    (exists_ae_funDimOneHot_attentionPosMlp_residual hσ hd ho hk h0 hH hrefl hK)

/-- Identity skips, no normalization, SwiGLU or GeGLU, with a softmax at the end. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosGated_residual [DecidableEq dOut]
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d < Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ
            + (Fintype.card d + (Fintype.card d ^ 2
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ))))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut) := by
  -- the network with one output less
  obtain ⟨o, ho⟩ := exists_output_oht dOut hdOut
  exact exists_ae_eq_softmax_oht _ 1 o
    (exists_ae_funDimOneHot_attentionPosGated_residual hσ hd ho hk h0 hH hrefl hK)

/-- Identity skips, `ε > 0`, `tanh` or GELU, with a softmax at the end. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosMlp_residual_rmsNorm [DecidableEq dOut]
    (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d < Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 1 θ
            + (Fintype.card d + (Fintype.card d * (Fintype.card d - 1) / 2
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut) := by
  -- the network with one output less
  obtain ⟨o, ho⟩ := exists_output_oht dOut hdOut
  exact exists_ae_eq_softmax_oht _ 1 o
    (exists_ae_funDimOneHot_attentionPosMlp_residual_rmsNorm hε hσ hd ho hk h0 hH hrefl hK)

/-- Identity skips, `ε > 0`, SwiGLU or GeGLU, with a softmax at the end. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosGated_residual_rmsNorm [DecidableEq dOut]
    (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d < Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ
            + (Fintype.card d + (Fintype.card d * (Fintype.card d - 1) / 2
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ))))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
                V dOut) := by
  -- the network with one output less
  obtain ⟨o, ho⟩ := exists_output_oht dOut hdOut
  exact exists_ae_eq_softmax_oht _ 1 o
    (exists_ae_funDimOneHot_attentionPosGated_residual_rmsNorm hε hσ hd ho hk h0 hH hrefl hK)

/-- Identity skips, `ε = 0`, `tanh` or GELU, with a softmax at the end. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosMlp_residual_rmsNorm_zero [DecidableEq dOut]
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d < Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 1 θ
            + (Fintype.card d + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut) := by
  -- the network with one output less
  obtain ⟨o, ho⟩ := exists_output_oht dOut hdOut
  obtain ⟨V₀, h⟩ :=
    exists_ae_funDimOneHot_attentionPosMlp_residual_rmsNorm_zero (b := b)
      hσ hd ho hk h0 hH hrefl hK
  exact exists_ae_eq_softmax_oht _ 1 o
    ⟨V₀, fun V _ _ hV μ _ => (h V hV μ).mono fun _ hθ => hθ.2⟩

/-- Identity skips, `ε = 0`, SwiGLU or GeGLU, with a softmax at the end. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosGated_residual_rmsNorm_zero [DecidableEq dOut]
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d < Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 1 θ
            + (Fintype.card d + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1)
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ))))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
                V dOut) := by
  -- the network with one output less
  obtain ⟨o, ho⟩ := exists_output_oht dOut hdOut
  obtain ⟨V₀, h⟩ :=
    exists_ae_funDimOneHot_attentionPosGated_residual_rmsNorm_zero (b := b)
      hσ hd ho hk h0 hH hrefl hK
  exact exists_ae_eq_softmax_oht _ 1 o
    ⟨V₀, fun V _ _ hV μ _ => (h V hV μ).mono fun _ hθ => hθ.2⟩

/-- No skips, no normalization, `tanh` or GELU, with a softmax at the end. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosMlp_skipless [DecidableEq dOut]
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d < Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosMlp sees σ id H dh hid K b) 0 θ
            + (Fintype.card d + ((Fintype.card d ^ 2 + (L + 1) * Fintype.card d ^ 2)
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) V dOut) := by
  -- the network with one output less
  obtain ⟨o, ho⟩ := exists_output_oht dOut hdOut
  exact exists_ae_eq_softmax_oht _ 0 o
    (exists_ae_funDimOneHot_attentionPosMlp_skipless hσ hd ho hk h0 hH hrefl hK)

/-- No skips, no normalization, SwiGLU or GeGLU, with a softmax at the end. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosGated_skipless [DecidableEq dOut]
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d < Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosGated sees σ id H dh hid K b) 0 θ
            + (Fintype.card d + ((Fintype.card d ^ 2 + (L + 1) * Fintype.card d ^ 2)
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ))))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) V dOut) := by
  -- the network with one output less
  obtain ⟨o, ho⟩ := exists_output_oht dOut hdOut
  exact exists_ae_eq_softmax_oht _ 0 o
    (exists_ae_funDimOneHot_attentionPosGated_skipless hσ hd ho hk h0 hH hrefl hK)

/-- No skips, `ε > 0`, `tanh` or GELU, with a softmax at the end. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosMlp_skipless_rmsNorm [DecidableEq dOut]
    (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d < Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 0 θ
            + (Fintype.card d + ((Fintype.card d ^ 2
                                    + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2))
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut) := by
  -- the network with one output less
  obtain ⟨o, ho⟩ := exists_output_oht dOut hdOut
  exact exists_ae_eq_softmax_oht _ 0 o
    (exists_ae_funDimOneHot_attentionPosMlp_skipless_rmsNorm hε hσ hd ho hk h0 hH hrefl hK)

/-- No skips, `ε > 0`, SwiGLU or GeGLU, with a softmax at the end. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosGated_skipless_rmsNorm [DecidableEq dOut]
    (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d < Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        funDimOneHotSoftmax (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 0 θ
            + (Fintype.card d + ((Fintype.card d ^ 2
                                    + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2))
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ))))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b)
                V dOut) := by
  -- the network with one output less
  obtain ⟨o, ho⟩ := exists_output_oht dOut hdOut
  exact exists_ae_eq_softmax_oht _ 0 o
    (exists_ae_funDimOneHot_attentionPosGated_skipless_rmsNorm hε hσ hd ho hk h0 hH hrefl hK)

/-- No skips, `ε = 0`, `tanh` or GELU, with a softmax at the end. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosMlp_skipless_rmsNorm_zero [DecidableEq dOut]
    (hσ : σ = Real.tanh ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d < Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        JoinedToEqualWords (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) θ →
        funDimOneHotSoftmax (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) 0 θ
            + (Fintype.card d + ((Fintype.card V + Fintype.card d * (Fintype.card d - 1) / 2
                                    + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1))
              + ∑ ℓ, Fintype.card (H ℓ)
                  * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)))
          = Module.finrank ℝ (Params
              (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut) := by
  -- the network with one output less
  obtain ⟨o, ho⟩ := exists_output_oht dOut hdOut
  exact exists_ae_eq_softmax_zero_oht _ o
    (m := fun v => (v + Fintype.card d * (Fintype.card d - 1) / 2
      + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)) + ∑ ℓ, Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
    (exists_ae_funDimOneHot_attentionPosMlp_skipless_rmsNorm_zero hσ hd ho hk h0 hH hrefl hK)

/-- No skips, `ε = 0`, SwiGLU or GeGLU, with a softmax at the end. -/
theorem exists_ae_funDimOneHotSoftmax_attentionPosGated_skipless_rmsNorm_zero [DecidableEq dOut]
    (hσ : σ = silu ∨ σ = gelu) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d < Fintype.card dOut) (hk : AttentionOrMlp d H dh hid)
    (h0 : IsEmpty (hid 0)) (hH : Fintype.card (H 0) * Fintype.card (dh 0) = Fintype.card d)
    (hrefl : ∀ t, sees t t) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ V₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], V₀ ≤ Fintype.card V →
      ∀ (μ : Measure (Params
          (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) V dOut))
        [μ.IsAddHaarMeasure], ∀ᵐ θ ∂μ,
        JoinedToEqualWords (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) θ →
        funDimOneHotSoftmax (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) 0 θ
            + (Fintype.card d + ((Fintype.card V + Fintype.card d * (Fintype.card d - 1) / 2
                                    + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1))
              + (∑ ℓ, Fintype.card (H ℓ)
                   * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
                + ∑ ℓ, Fintype.card (hid ℓ))))
          = Module.finrank ℝ (Params
              (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b)
                V dOut) := by
  -- the network with one output less
  obtain ⟨o, ho⟩ := exists_output_oht dOut hdOut
  exact exists_ae_eq_softmax_zero_oht _ o
    (m := fun v => (v + Fintype.card d * (Fintype.card d - 1) / 2
      + (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1)) + (∑ ℓ, Fintype.card (H ℓ)
      * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
      + ∑ ℓ, Fintype.card (hid ℓ)))
    (exists_ae_funDimOneHot_attentionPosGated_skipless_rmsNorm_zero hσ hd ho hk h0 hH hrefl hK)

end Skips
