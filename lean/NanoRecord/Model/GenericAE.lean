import NanoRecord.Model.Independence
import SkipsLean.Generic.AnalyticZeroSet

/-!
# Almost all parameters lie in the set `𝒢`

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1, Step 9.

* `ae_generic`: almost all `θ` lie in `𝒢`. "Almost all" is meant for an additive Haar measure on
  any normed space `E` with a linear bijection onto the space of the parameters; two such spaces
  differ by a linear bijection, which keeps the sets of measure zero. The space of the
  parameters is that of `Params`, which has ten entries more than the `ℝ^Par` of the paper (the
  gains that `forward` does not read, see the head of `Model/Defs.lean`); no condition of `𝒢`
  is about them.
-/

namespace NanoRecord

open Matrix MeasureTheory

variable {P pl hid V NB F cs cg : Type*} [DecidableEq P] [Fintype pl] [DecidableEq pl]

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : Type*} [AddCommGroup A] [Module ℝ A] (e : E ≃ₗ[ℝ] A)

/-- Helper: a real function of the parameters that respects sums and multiples is an analytic
function of the point `x`. -/
private theorem analytic_entry (f : A → ℝ) (ha : ∀ a b, f (a + b) = f a + f b)
    (hs : ∀ (c : ℝ) a, f (c • a) = c * f a) :
    AnalyticOnNhd ℝ (fun x => f (e x)) Set.univ := by
  let l : E →ₗ[ℝ] ℝ := (⟨⟨f, ha⟩, hs⟩ : A →ₗ[ℝ] ℝ) ∘ₗ e.toLinearMap
  rw [show (fun x => f (e x)) = ⇑l from rfl, ← LinearMap.coe_toContinuousLinearMap' l]
  exact (LinearMap.toContinuousLinearMap l).analyticOnNhd _

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Helper: an analytic condition `f ≠ 0` that holds at one parameter holds almost everywhere. -/
private theorem ae_analytic (f : A → ℝ) (hf : AnalyticOnNhd ℝ (fun x => f (e x)) Set.univ)
    (a : A) (h : f a ≠ 0) : ∀ᵐ x ∂μ, f (e x) ≠ 0 := by
  have hnull := Skips.measure_zeroSet_of_analytic μ hf ⟨e.symm a, by simpa using h⟩
  rw [ae_iff]
  simpa only [not_not] using hnull

/-- Helper: an entry of the parameters that is `1` at one parameter is almost nowhere zero. -/
private theorem ae_entry (f : A → ℝ) (ha : ∀ a b, f (a + b) = f a + f b)
    (hs : ∀ (c : ℝ) a, f (c • a) = c * f a) (a : A) (h : f a = 1) :
    ∀ᵐ x ∂μ, f (e x) ≠ 0 :=
  ae_analytic e μ f (analytic_entry e f ha hs) a (by rw [h]; exact one_ne_zero)

/-- Helper: a matrix with an invertible square submatrix of all its columns has full column
rank. -/
private theorem injective_of_det {m q : Type*} [Fintype q] [DecidableEq q] (W : Matrix m q ℝ)
    (ι : q → m) (h : (W.submatrix ι id).det ≠ 0) : Function.Injective W.mulVec := by
  intro x y hxy
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h))
  funext i
  exact congrFun hxy (ι i)

/-- Helper: a matrix of parameters that has, at one parameter, the identity as the submatrix of
the rows `ι` has full column rank almost everywhere. -/
private theorem ae_injective {m q : Type*} [Fintype q] [DecidableEq q] (W : A → Matrix m q ℝ)
    (ha : ∀ a b, W (a + b) = W a + W b) (hs : ∀ (c : ℝ) a, W (c • a) = c • W a)
    (ι : q → m) (a : A) (h : (W a).submatrix ι id = 1) :
    ∀ᵐ x ∂μ, Function.Injective (W (e x)).mulVec := by
  have hf : AnalyticOnNhd ℝ (fun x => ((W (e x)).submatrix ι id).det) Set.univ := by
    simp only [Matrix.det_apply', Matrix.submatrix_apply, id_eq]
    refine Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => ?_)
    exact analytic_entry e (fun a => W a (ι (σ i)) i) (fun a b => by rw [ha]; rfl)
      (fun c a => by rw [hs]; rfl)
  filter_upwards [ae_analytic e μ (fun a => ((W a).submatrix ι id).det) hf a
    (by rw [h, Matrix.det_one]; exact one_ne_zero)] with x hx
  exact injective_of_det _ ι hx

end Helpers

/-- Helper: the matrix whose rows `ι` form the identity matrix. -/
private noncomputable def idRows {m q : Type*} (ι : q → m) : Matrix m q ℝ :=
  open Classical in fun i r => if i = ι r then 1 else 0

private theorem idRows_submatrix {m q : Type*} [DecidableEq q] (ι : q → m)
    (hι : Function.Injective ι) : (idRows ι).submatrix ι id = 1 := by
  ext r s
  simp [idRows, Matrix.one_apply, hι.eq_iff]

/-- Helper: the rows of `ι` for the narrow matrices. -/
private def rowRot (p : P) (r : Rot pl) : Chan P pl := ((0, p), (0, r))

/-- Helper: the rows of `ι` for the wide matrices. -/
private def rowWide (p : P) (w : Wide pl) : Chan P pl := ((0, p), w)

omit [DecidableEq P] [Fintype pl] [DecidableEq pl] in
private theorem rowRot_injective (p : P) : Function.Injective (rowRot (pl := pl) p) := by
  intro r s h
  simpa [rowRot] using h

omit [DecidableEq P] [Fintype pl] [DecidableEq pl] in
private theorem rowWide_injective (p : P) : Function.Injective (rowWide (pl := pl) p) := by
  intro r s h
  simpa [rowWide] using h

omit [DecidableEq P] in
/-- **Step 9.** Almost all `θ` lie in `𝒢`. -/
theorem ae_generic [Fintype P] [Fintype hid] [Fintype V] [Fintype NB] [Fintype F] [Fintype cs]
    [Fintype cg] [Nonempty P] [Nonempty pl] [Nonempty V] [Nonempty F]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    (μ : Measure E) [μ.IsAddHaarMeasure] : ∀ᵐ x ∂μ, Generic (e x) := by
  classical
  obtain ⟨p₀⟩ := ‹Nonempty P›
  obtain ⟨l₀⟩ := ‹Nonempty pl›
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨f₀⟩ := ‹Nonempty F›
  let ch₀ : Chan P pl := ((0, p₀), (0, (l₀, 0)))
  let O : Params P pl hid V NB F cs cg := 0
  have bnu3 : ∀ᵐ x ∂μ, (e x).bnu 3 ≠ 0 :=
    ae_entry e μ (fun θ => θ.bnu 3) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with bnu := fun _ => 1 } rfl
  have a0s0 : ∀ᵐ x ∂μ, (e x).a0.s0 ≠ 0 :=
    ae_entry e μ (fun θ => θ.a0.s0) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with a0 := { O.a0 with s0 := 1 } } rfl
  have a0s1 : ∀ᵐ x ∂μ, (e x).a0.s1 ≠ 0 :=
    ae_entry e μ (fun θ => θ.a0.s1) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with a0 := { O.a0 with s1 := 1 } } rfl
  have a1s0 : ∀ᵐ x ∂μ, (e x).a1.s0 ≠ 0 :=
    ae_entry e μ (fun θ => θ.a1.s0) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with a1 := { O.a1 with s0 := 1 } } rfl
  have a1s1 : ∀ᵐ x ∂μ, (e x).a1.s1 ≠ 0 :=
    ae_entry e μ (fun θ => θ.a1.s1) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with a1 := { O.a1 with s1 := 1 } } rfl
  have a2s0 : ∀ᵐ x ∂μ, (e x).a2.s0 ≠ 0 :=
    ae_entry e μ (fun θ => θ.a2.s0) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with a2 := { O.a2 with s0 := 1 } } rfl
  have a2s1 : ∀ᵐ x ∂μ, (e x).a2.s1 ≠ 0 :=
    ae_entry e μ (fun θ => θ.a2.s1) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with a2 := { O.a2 with s1 := 1 } } rfl
  have a3s0 : ∀ᵐ x ∂μ, (e x).a3.s0 ≠ 0 :=
    ae_entry e μ (fun θ => θ.a3.s0) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with a3 := { O.a3 with s0 := 1 } } rfl
  have a3s1 : ∀ᵐ x ∂μ, (e x).a3.s1 ≠ 0 :=
    ae_entry e μ (fun θ => θ.a3.s1) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with a3 := { O.a3 with s1 := 1 } } rfl
  have a5s0 : ∀ᵐ x ∂μ, (e x).a5.s0 ≠ 0 :=
    ae_entry e μ (fun θ => θ.a5.s0) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with a5 := { O.a5 with s0 := 1 } } rfl
  have a5s1 : ∀ᵐ x ∂μ, (e x).a5.s1 ≠ 0 :=
    ae_entry e μ (fun θ => θ.a5.s1) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with a5 := { O.a5 with s1 := 1 } } rfl
  have a8s0 : ∀ᵐ x ∂μ, (e x).a8.s0 ≠ 0 :=
    ae_entry e μ (fun θ => θ.a8.s0) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with a8 := { O.a8 with s0 := 1 } } rfl
  have a8s1 : ∀ᵐ x ∂μ, (e x).a8.s1 ≠ 0 :=
    ae_entry e μ (fun θ => θ.a8.s1) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with a8 := { O.a8 with s1 := 1 } } rfl
  have a10s0 : ∀ᵐ x ∂μ, (e x).a10.s0 ≠ 0 :=
    ae_entry e μ (fun θ => θ.a10.s0) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with a10 := { O.a10 with s0 := 1 } } rfl
  have a10s1 : ∀ᵐ x ∂μ, (e x).a10.s1 ≠ 0 :=
    ae_entry e μ (fun θ => θ.a10.s1) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with a10 := { O.a10 with s1 := 1 } } rfl
  have pa : ∀ ℓ, ∀ᵐ x ∂μ, (e x).pa ℓ ≠ 0 := fun ℓ =>
    ae_entry e μ (fun θ => θ.pa ℓ) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with pa := fun _ => 1 } rfl
  have rm : ∀ ℓ, ∀ᵐ x ∂μ, (e x).rm ℓ ≠ 0 := fun ℓ =>
    ae_entry e μ (fun θ => θ.rm ℓ) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with rm := fun _ => 1 } rfl
  have pm : ∀ ℓ, ∀ᵐ x ∂μ, (e x).pm ℓ ≠ 0 := fun ℓ =>
    ae_entry e μ (fun θ => θ.pm ℓ) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with pm := fun _ => 1 } rfl
  have γ : ∀ᵐ x ∂μ, (e x).γ ≠ 0 :=
    ae_entry e μ (fun θ => θ.γ) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with γ := 1 } rfl
  have bmu : ∀ k, ∀ᵐ x ∂μ, (e x).bmu k ≠ 0 := fun k =>
    ae_entry e μ (fun θ => θ.bmu k) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with bmu := fun _ => 1 } rfl
  have Ev1 : ∀ᵐ x ∂μ, (e x).Ev1 v₀ ch₀ ≠ 0 :=
    ae_entry e μ (fun θ => θ.Ev1 v₀ ch₀) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with Ev1 := fun _ _ => 1 } rfl
  have Ev2 : ∀ᵐ x ∂μ, (e x).Ev2 v₀ ch₀ ≠ 0 :=
    ae_entry e μ (fun θ => θ.Ev2 v₀ ch₀) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with Ev2 := fun _ _ => 1 } rfl
  have Ev8 : ∀ᵐ x ∂μ, (e x).Ev8 v₀ ch₀ ≠ 0 :=
    ae_entry e μ (fun θ => θ.Ev8 v₀ ch₀) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with Ev8 := fun _ _ => 1 } rfl
  have Ev10 : ∀ᵐ x ∂μ, (e x).Ev10 v₀ ch₀ ≠ 0 :=
    ae_entry e μ (fun θ => θ.Ev10 v₀ ch₀) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with Ev10 := fun _ _ => 1 } rfl
  have Wr : ∀ j i, ∀ᵐ x ∂μ, (e x).Wr j ch₀ i ≠ 0 := fun j i =>
    ae_entry e μ (fun θ => θ.Wr j ch₀ i) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with Wr := fun _ _ _ => 1 } rfl
  have bpre : ∀ k, ∀ᵐ x ∂μ, (e x).bpre k ≠ 0 := fun k =>
    ae_entry e μ (fun θ => θ.bpre k) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with bpre := fun _ => 1 } rfl
  have bpost : ∀ k, ∀ᵐ x ∂μ, (e x).bpost k ≠ 0 := fun k =>
    ae_entry e μ (fun θ => θ.bpost k) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with bpost := fun _ => 1 } rfl
  have WV2 : ∀ i, ∀ᵐ x ∂μ, (e x).a2.WV i ch₀ (1, (l₀, 0)) ≠ 0 := fun i =>
    ae_entry e μ (fun θ => θ.a2.WV i ch₀ (1, (l₀, 0))) (fun _ _ => rfl) (fun _ _ => rfl)
      { O with a2 := { O.a2 with WV := fun _ _ _ => 1 } } rfl
  have a0WQ : ∀ i, ∀ᵐ x ∂μ, Function.Injective ((e x).a0.WQ i).mulVec := fun i =>
    ae_injective e μ (fun θ => θ.a0.WQ i) (fun _ _ => rfl) (fun _ _ => rfl) (rowRot p₀)
      { O with a0 := { O.a0 with WQ := fun _ => idRows (rowRot p₀) } }
      (idRows_submatrix _ (rowRot_injective p₀))
  have a1WQ : ∀ i, ∀ᵐ x ∂μ, Function.Injective ((e x).a1.WQ i).mulVec := fun i =>
    ae_injective e μ (fun θ => θ.a1.WQ i) (fun _ _ => rfl) (fun _ _ => rfl) (rowRot p₀)
      { O with a1 := { O.a1 with WQ := fun _ => idRows (rowRot p₀) } }
      (idRows_submatrix _ (rowRot_injective p₀))
  have a2WQ : ∀ i, ∀ᵐ x ∂μ, Function.Injective ((e x).a2.WQ i).mulVec := fun i =>
    ae_injective e μ (fun θ => θ.a2.WQ i) (fun _ _ => rfl) (fun _ _ => rfl) (rowRot p₀)
      { O with a2 := { O.a2 with WQ := fun _ => idRows (rowRot p₀) } }
      (idRows_submatrix _ (rowRot_injective p₀))
  have a5WQ : ∀ i, ∀ᵐ x ∂μ, Function.Injective ((e x).a5.WQ i).mulVec := fun i =>
    ae_injective e μ (fun θ => θ.a5.WQ i) (fun _ _ => rfl) (fun _ _ => rfl) (rowRot p₀)
      { O with a5 := { O.a5 with WQ := fun _ => idRows (rowRot p₀) } }
      (idRows_submatrix _ (rowRot_injective p₀))
  have a8WQ : ∀ i, ∀ᵐ x ∂μ, Function.Injective ((e x).a8.WQ i).mulVec := fun i =>
    ae_injective e μ (fun θ => θ.a8.WQ i) (fun _ _ => rfl) (fun _ _ => rfl) (rowRot p₀)
      { O with a8 := { O.a8 with WQ := fun _ => idRows (rowRot p₀) } }
      (idRows_submatrix _ (rowRot_injective p₀))
  have a3WQ : ∀ i, ∀ᵐ x ∂μ, Function.Injective ((e x).a3.WQ i).mulVec := fun i =>
    ae_injective e μ (fun θ => θ.a3.WQ i) (fun _ _ => rfl) (fun _ _ => rfl) (rowWide p₀)
      { O with a3 := { O.a3 with WQ := fun _ => idRows (rowWide p₀) } }
      (idRows_submatrix _ (rowWide_injective p₀))
  have a10WQ : ∀ i, ∀ᵐ x ∂μ, Function.Injective ((e x).a10.WQ i).mulVec := fun i =>
    ae_injective e μ (fun θ => θ.a10.WQ i) (fun _ _ => rfl) (fun _ _ => rfl) (rowWide p₀)
      { O with a10 := { O.a10 with WQ := fun _ => idRows (rowWide p₀) } }
      (idRows_submatrix _ (rowWide_injective p₀))
  have a0WV : ∀ i, ∀ᵐ x ∂μ, Function.Injective ((e x).a0.WV i).mulVec := fun i =>
    ae_injective e μ (fun θ => θ.a0.WV i) (fun _ _ => rfl) (fun _ _ => rfl) (rowWide p₀)
      { O with a0 := { O.a0 with WV := fun _ => idRows (rowWide p₀) } }
      (idRows_submatrix _ (rowWide_injective p₀))
  have a3WV : ∀ i, ∀ᵐ x ∂μ, Function.Injective ((e x).a3.WV i).mulVec := fun i =>
    ae_injective e μ (fun θ => θ.a3.WV i) (fun _ _ => rfl) (fun _ _ => rfl) (rowWide p₀)
      { O with a3 := { O.a3 with WV := fun _ => idRows (rowWide p₀) } }
      (idRows_submatrix _ (rowWide_injective p₀))
  have a5WV : ∀ i, ∀ᵐ x ∂μ, Function.Injective ((e x).a5.WV i).mulVec := fun i =>
    ae_injective e μ (fun θ => θ.a5.WV i) (fun _ _ => rfl) (fun _ _ => rfl) (rowWide p₀)
      { O with a5 := { O.a5 with WV := fun _ => idRows (rowWide p₀) } }
      (idRows_submatrix _ (rowWide_injective p₀))
  have what : ∀ i : Head P, ∀ᵐ x ∂μ,
      (e x).bnu 7 * ((e x).Bnu f₀ 3 + (e x).Δ f₀ 3 (i, 1))
        - (e x).bnu 3 * ((e x).Bnu f₀ 7 + (e x).Δ f₀ 7 (i, 1)) ≠ 0 := fun i => by
    have hb : ∀ k, AnalyticOnNhd ℝ (fun x => (e x).bnu k) Set.univ := fun k =>
      analytic_entry e (fun θ => θ.bnu k) (fun _ _ => rfl) (fun _ _ => rfl)
    have hB : ∀ k, AnalyticOnNhd ℝ (fun x => (e x).Bnu f₀ k) Set.univ := fun k =>
      analytic_entry e (fun θ => θ.Bnu f₀ k) (fun _ _ => rfl) (fun _ _ => rfl)
    have hΔ : ∀ k, AnalyticOnNhd ℝ (fun x => (e x).Δ f₀ k (i, 1)) Set.univ := fun k =>
      analytic_entry e (fun θ => θ.Δ f₀ k (i, 1)) (fun _ _ => rfl) (fun _ _ => rfl)
    refine ae_analytic e μ
      (fun θ => θ.bnu 7 * (θ.Bnu f₀ 3 + θ.Δ f₀ 3 (i, 1))
        - θ.bnu 3 * (θ.Bnu f₀ 7 + θ.Δ f₀ 7 (i, 1)))
      (((hb 7).mul ((hB 3).add (hΔ 3))).sub ((hb 3).mul ((hB 7).add (hΔ 7))))
      { O with
        bnu := fun k => if k = 7 then 1 else 0
        Bnu := fun _ _ => 1
        Δ := fun _ _ _ => 0 } ?_
    have h37 : (3 : Fin 10) ≠ 7 := by decide
    simp only [ite_true, ite_eq_right h37, add_zero, mul_one, sub_zero]
    exact one_ne_zero
  filter_upwards [bnu3, a0s0, a0s1, a1s0, a1s1, a2s0, a2s1, a3s0, a3s1, a5s0, a5s1, a8s0, a8s1,
    a10s0, a10s1, γ, Ev1, Ev2, Ev8, Ev10, ae_all_iff.2 pa, ae_all_iff.2 rm, ae_all_iff.2 pm,
    ae_all_iff.2 bmu, ae_all_iff.2 bpre, ae_all_iff.2 bpost, ae_all_iff.2 WV2, ae_all_iff.2 a0WQ,
    ae_all_iff.2 a1WQ, ae_all_iff.2 a2WQ, ae_all_iff.2 a5WQ, ae_all_iff.2 a8WQ, ae_all_iff.2 a3WQ,
    ae_all_iff.2 a10WQ, ae_all_iff.2 a0WV, ae_all_iff.2 a3WV, ae_all_iff.2 a5WV,
    ae_all_iff.2 what, ae_all_iff.2 fun j => ae_all_iff.2 (Wr j)]
    with x hbnu3 ha0s0 ha0s1 ha1s0 ha1s1 ha2s0 ha2s1 ha3s0 ha3s1 ha5s0 ha5s1 ha8s0 ha8s1 ha10s0
    ha10s1 hγ hEv1 hEv2 hEv8 hEv10 hpa hrm hpm hbmu hbpre hbpost hWV2 ha0WQ ha1WQ ha2WQ ha5WQ
    ha8WQ ha3WQ ha10WQ ha0WV ha3WV ha5WV hwhat hWr
  exact
    { bnu3 := hbnu3
      s0 := ⟨ha0s0, ha1s0, ha2s0, ha3s0, ha5s0, ha8s0, ha10s0⟩
      s1 := ⟨ha0s1, ha1s1, ha2s1, ha3s1, ha5s1, ha8s1, ha10s1⟩
      pa := fun ℓ _ => hpa ℓ
      γ := hγ
      rm := fun ℓ _ => hrm ℓ
      mu := fun k _ h => hbmu k (congrArg Prod.snd h)
      Ev10 := fun h => hEv10 (congrFun (congrFun h v₀) ch₀)
      Ev := ⟨⟨v₀, ch₀, rfl, hEv1⟩, ⟨v₀, ch₀, rfl, hEv2⟩, ⟨v₀, ch₀, rfl, hEv8⟩⟩
      Wr := fun j i h => hWr j i (congrFun h ch₀)
      pm := fun ℓ _ => hpm ℓ
      a3w := fun i h => hbpre _ (congrArg Prod.snd h)
      a10w := fun i h => hbpost _ (congrArg Prod.snd h)
      WQ := fun i => ⟨ha1WQ i, ha8WQ i, ha3WQ i, ha10WQ i⟩
      WQp := fun j => ⟨ha0WQ (0, j), ha2WQ (0, j), ha5WQ (0, j)⟩
      WVp := fun j => ⟨ha0WV (0, j), ha5WV (0, j)⟩
      WV3 := fun i => ha3WV i
      WV2 := fun j => ⟨ch₀, (l₀, 0), hWV2 (0, j)⟩
      what := fun i => ⟨f₀, hwhat i⟩ }

end NanoRecord
