import NanoRecord.Model.CurvesMatrix
import NanoRecord.Model.CurvesScaleA
import NanoRecord.Model.CurvesScaleB
import NanoRecord.Model.CurvesAffine
import NanoRecord.Model.IndependenceAE

/-!
# Step 10: the tangent directions lie in the kernel of the Jacobian

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1, Step 10,
the paragraphs "Directions in the kernel" and "Conclusion".

The parameters are read in a linear chart `e : E ≃ₗ[ℝ] Params` from a normed space `E` of finite
dimension, as in `Model/GenericAE.lean`. The Jacobian at `θ = e x` of the map
`θ ↦ (F_θ(z_k))_k`, for finitely many sequences `z_k`, is the Fréchet derivative at `x` of
`y ↦ (forward (c k) (e y) (z k))_k`, and its rank is the dimension of the range of this
derivative.

* `forward_unread`: `forward` does not read ten of the entries of `Params`, the gains `ra 6`,
  `ra 10`, `pa 4`, `pa 6`, `pa 7`, `pa 9`, `pa 10`, `rm 10`, `pm 7` and `pm 10`. They are no
  parameters of the paper, so the number `Par` of the paper is `finrank ℝ E − 10`.
* `Params.HasVelocity.hasDerivAt_chart`: a curve with a velocity entry by entry has this
  velocity in the chart.
* `fderiv_tangent_eq_zero`: for `b_ν[3] ≠ 0` and gates that read leading channels in first
  groups, where `F_θ(z)` is differentiable in `θ` and every value of the layers 1 and 3 has
  `‖v‖² > 10⁻⁸`, the derivative vanishes on all tangent directions of Step 5.
  `fderiv_tangent_eq_zero_of_orthogonal`: without the condition on the values, for the
  directions with `K̇ ∈ so(d_h)` in (S2)(b) and without the family (S2)(d) of layer 1.
* `finrank_range_fderiv_add_le`: for `θ ∈ 𝒢` at which the function is differentiable and the
  values of the layers 1 and 3 are above the threshold on the sequences, the rank of the
  Jacobian is at most `Par − 𝒩`. `finrank_range_fderiv_add_le_of_differentiable`: at most
  `Par − 𝒩 + H + 1` without the condition on the values, where the function is differentiable.
* `ae_finrank_range_fderiv_add_le`: the bound `Par − 𝒩` at almost all `θ` at which the values
  are above the threshold and the function is differentiable.

That `F_θ(z)` is differentiable in `θ` where the values are above the threshold is
`Model/Differentiable.lean`.
-/

namespace NanoRecord

open Matrix MeasureTheory

variable {P pl hid V NB F cs cg : Type*} [Fintype P] [DecidableEq P] [Fintype pl]
  [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype NB] [Fintype F] [Fintype cs] [Fintype cg]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [DecidableEq P] [Fintype NB] in
/-- `forward` does not read the gains `ra 6`, `ra 10`, `pa 4`, `pa 6`, `pa 7`, `pa 9`, `pa 10`,
`rm 10`, `pm 7` and `pm 10`: two parameters that differ only in these give the same function. -/
theorem forward_unread {n : ℕ} (c : Consts n P pl V NB cs cg)
    (θ : Params P pl hid V NB F cs cg) (z : Fin n → V) (ra pa rm pm : Fin 11 → ℝ)
    (hra : ∀ ℓ, ℓ ≠ 6 → ℓ ≠ 10 → ra ℓ = θ.ra ℓ)
    (hpa : ∀ ℓ, ℓ ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)) → pa ℓ = θ.pa ℓ)
    (hrm : ∀ ℓ, ℓ ≠ 10 → rm ℓ = θ.rm ℓ)
    (hpm : ∀ ℓ, ℓ ≠ 7 → ℓ ≠ 10 → pm ℓ = θ.pm ℓ) :
    forward c { θ with ra := ra, pa := pa, rm := rm, pm := pm } z = forward c θ z := by
  generalize hθ : ({ θ with ra := ra, pa := pa, rm := rm, pm := pm } :
    Params P pl hid V NB F cs cg) = θ'
  have hra' : ∀ ℓ, ℓ ≠ 6 → ℓ ≠ 10 → θ'.ra ℓ = θ.ra ℓ := by rw [← hθ]; exact hra
  have hpa' : ∀ ℓ, ℓ ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)) → θ'.pa ℓ = θ.pa ℓ := by
    rw [← hθ]; exact hpa
  have hrm' : ∀ ℓ, ℓ ≠ 10 → θ'.rm ℓ = θ.rm ℓ := by rw [← hθ]; exact hrm
  have hpm' : ∀ ℓ, ℓ ≠ 7 → ℓ ≠ 10 → θ'.pm ℓ = θ.pm ℓ := by rw [← hθ]; exact hpm
  have eE : θ'.E = θ.E := by rw [← hθ]
  have eD : θ'.D = θ.D := by rw [← hθ]
  have eB : θ'.B = θ.B := by rw [← hθ]
  have eEv1 : θ'.Ev1 = θ.Ev1 := by rw [← hθ]
  have eEv2 : θ'.Ev2 = θ.Ev2 := by rw [← hθ]
  have eEv8 : θ'.Ev8 = θ.Ev8 := by rw [← hθ]
  have eEv10 : θ'.Ev10 = θ.Ev10 := by rw [← hθ]
  have ea0 : θ'.a0 = θ.a0 := by rw [← hθ]
  have ea1 : θ'.a1 = θ.a1 := by rw [← hθ]
  have ea2 : θ'.a2 = θ.a2 := by rw [← hθ]
  have ea3 : θ'.a3 = θ.a3 := by rw [← hθ]
  have ea5 : θ'.a5 = θ.a5 := by rw [← hθ]
  have ea8 : θ'.a8 = θ.a8 := by rw [← hθ]
  have ea10 : θ'.a10 = θ.a10 := by rw [← hθ]
  have eWr : θ'.Wr = θ.Wr := by rw [← hθ]
  have eWw : θ'.Ww = θ.Ww := by rw [← hθ]
  have elamS : θ'.lamS = θ.lamS := by rw [← hθ]
  have elamK : θ'.lamK = θ.lamK := by rw [← hθ]
  have ews : θ'.ws = θ.ws := by rw [← hθ]
  have eΓs : θ'.Γs = θ.Γs := by rw [← hθ]
  have eΓu : θ'.Γu = θ.Γu := by rw [← hθ]
  have eγ : θ'.γ = θ.γ := by rw [← hθ]
  have eApre : θ'.Apre = θ.Apre := by rw [← hθ]
  have eBpre : θ'.Bpre = θ.Bpre := by rw [← hθ]
  have ebpre : θ'.bpre = θ.bpre := by rw [← hθ]
  have eApost : θ'.Apost = θ.Apost := by rw [← hθ]
  have eBpost : θ'.Bpost = θ.Bpost := by rw [← hθ]
  have ebpost : θ'.bpost = θ.bpost := by rw [← hθ]
  have eAmu : θ'.Amu = θ.Amu := by rw [← hθ]
  have eBmu : θ'.Bmu = θ.Bmu := by rw [← hθ]
  have ebmu : θ'.bmu = θ.bmu := by rw [← hθ]
  have eAnu : θ'.Anu = θ.Anu := by rw [← hθ]
  have eBnu : θ'.Bnu = θ.Bnu := by rw [← hθ]
  have ebnu : θ'.bnu = θ.bnu := by rw [← hθ]
  have eΔ : θ'.Δ = θ.Δ := by rw [← hθ]
  clear hθ hra hpa hrm hpm
  have hx0 : x0 c θ' z = x0 c θ z := by
    unfold x0; rw [eE, elamS, ews]
  have hng : ngram c θ' z = ngram c θ z := by
    unfold ngram; rw [eB]
  have hpre : gpre c θ' z = gpre c θ z := by
    unfold gpre; rw [hx0, eγ, eApre, eBpre, ebpre]
  have hstep : ∀ (j : Fin 11) (r p : ℝ) (x : Stream n P pl),
      mlpStep c θ' j r p x = mlpStep c θ j r p x := by
    intro j r p x
    unfold mlpStep; rw [eWr, eWw]
  have hc0 : c0 c θ' z = c0 c θ z := by
    unfold c0; rw [hx0, hng, hpre]
  have hb0 : hbar0 c θ' z = hbar0 c θ z := by
    unfold hbar0
    rw [hc0, hx0, hpre, ea0, hra' 0 (by decide) (by decide), hpa' 0 (by decide)]
  have hh0 : h0 c θ' z = h0 c θ z := by
    unfold h0; rw [hb0, hstep, hrm' 0 (by decide), hpm' 0 (by decide) (by decide)]
  have hb1 : hbar1 c θ' z = hbar1 c θ z := by
    unfold hbar1
    rw [hh0, hx0, hng, hpre, ea1, eΓs, eΓu, eEv1, hra' 1 (by decide) (by decide),
      hpa' 1 (by decide)]
  have hh1 : h1 c θ' z = h1 c θ z := by
    unfold h1; rw [hb1, hstep, hrm' 1 (by decide), hpm' 1 (by decide) (by decide)]
  have hb2 : hbar2 c θ' z = hbar2 c θ z := by
    unfold hbar2
    rw [hh1, hx0, hpre, ea2, eΓs, eΓu, eEv2, hra' 2 (by decide) (by decide),
      hpa' 2 (by decide)]
  have hh2 : h2 c θ' z = h2 c θ z := by
    unfold h2; rw [hb2, hstep, hrm' 2 (by decide), hpm' 2 (by decide) (by decide)]
  have hb3 : hbar3 c θ' z = hbar3 c θ z := by
    unfold hbar3
    rw [hh2, hpre, ea3, hra' 3 (by decide) (by decide), hpa' 3 (by decide)]
  have hc3 : c3 c θ' z = c3 c θ z := by
    unfold c3; rw [hb3, hstep, hrm' 3 (by decide), hpm' 3 (by decide) (by decide)]
  have hpost : gpost c θ' z = gpost c θ z := by
    unfold gpost; rw [hc3, eγ, eApost, eBpost, ebpost]
  have hb4 : hbar4 c θ' z = hbar4 c θ z := by
    unfold hbar4; rw [hc3, hx0, hng, hpost, hra' 4 (by decide) (by decide)]
  have hh4 : h4 c θ' z = h4 c θ z := by
    unfold h4; rw [hb4, hstep, hrm' 4 (by decide), hpm' 4 (by decide) (by decide)]
  have hb5 : hbar5 c θ' z = hbar5 c θ z := by
    unfold hbar5
    rw [hh4, hx0, hng, hpost, ea5, hra' 5 (by decide) (by decide), hpa' 5 (by decide)]
  have hh5 : h5 c θ' z = h5 c θ z := by
    unfold h5; rw [hb5, hstep, hrm' 5 (by decide), hpm' 5 (by decide) (by decide)]
  have hb6 : hbar6 c θ' z = hbar6 c θ z := by
    unfold hbar6; rw [hh5, hc3, hpost, elamK]
  have hh6 : h6 c θ' z = h6 c θ z := by
    unfold h6; rw [hb6, hstep, hrm' 6 (by decide), hpm' 6 (by decide) (by decide)]
  have hb7 : hbar7 c θ' z = hbar7 c θ z := by
    unfold hbar7; rw [hh6, hx0, hpost, hra' 7 (by decide) (by decide)]
  have hc7 : c7 c θ' z = c7 c θ z := by
    unfold c7; rw [hb7, hrm' 7 (by decide)]
  have hb8 : hbar8 c θ' z = hbar8 c θ z := by
    unfold hbar8
    rw [hc7, ea8, eΓs, eΓu, eEv8, hra' 8 (by decide) (by decide), hpa' 8 (by decide)]
  have hh8 : h8 c θ' z = h8 c θ z := by
    unfold h8
    rw [hb8, eWr, eWw, hrm' 8 (by decide), hpm' 8 (by decide) (by decide)]
  have hb9 : hbar9 c θ' z = hbar9 c θ z := by
    unfold hbar9; rw [hh8, hng, hpost, hra' 9 (by decide) (by decide)]
  have hc9 : c9 c θ' z = c9 c θ z := by
    unfold c9; rw [hb9, hstep, hrm' 9 (by decide), hpm' 9 (by decide) (by decide)]
  have hmu : muNet c θ' z = muNet c θ z := by
    unfold muNet; rw [hc9, eAmu, eBmu, ebmu]
  have haux : aux10 c θ' z = aux10 c θ z := by
    unfold aux10; rw [hmu, hc0, hc7, hc9, eEv10]
  have hxp : xPrime c θ' z = xPrime c θ z := by
    unfold xPrime; rw [hmu, hc0, hc7, hc9]
  have hxs : xSecond c θ' z = xSecond c θ z := by
    unfold xSecond; rw [hmu, hxp, hc0, hc7, hng, haux, hpost, ea10]
  have hn10 : n10 c θ' z = n10 c θ z := by
    unfold n10; rw [hxs]
  have hh10 : h10 c θ' z = h10 c θ z := by
    unfold h10; rw [hmu, hxs, hn10, eWr, eWw]
  have hsrc : source c θ' z = source c θ z := by
    unfold source
    rw [hc0, hc7, hc9, hc3, hn10, eEv1, eEv2, eEv8, eEv10]
  have hmix : mixWeight c θ' z = mixWeight c θ z := by
    unfold mixWeight; rw [hh10, eAnu, ebnu, eBnu, eΔ]
  have hxf : xFinal c θ' z = xFinal c θ z := by
    unfold xFinal; rw [hh10, hsrc, hmix]
  unfold forward
  rw [hxf, eD]

/-- The curve `σ` of a real vector space `M` has the velocity `w` at `0` after every linear map
to `E`. This needs no topology on `M`. -/
private def LinVel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*}
    [AddCommMonoid M] [Module ℝ M] (σ : ℝ → M) (w : M) : Prop :=
  ∀ T : M →ₗ[ℝ] E, HasDerivAt (fun s => T (σ s)) (T w) 0

section LinVel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M N : Type*} {_ : AddCommMonoid M} {_ : Module ℝ M} {_ : AddCommMonoid N} {_ : Module ℝ N}

private lemma linVel_real {σ : ℝ → ℝ} {w : ℝ} (h : HasDerivAt σ w 0) : LinVel E σ w := by
  intro T
  have hT : ∀ x : ℝ, T x = x • T 1 := fun x => by
    rw [← T.map_smul, smul_eq_mul, mul_one]
  rw [hT w, show (fun s => T (σ s)) = fun s => σ s • T 1 from funext fun s => hT _]
  exact h.smul_const (T 1)

private lemma linVel_prod {σ : ℝ → M × N} {w : M × N} (h1 : LinVel E (fun s => (σ s).1) w.1)
    (h2 : LinVel E (fun s => (σ s).2) w.2) : LinVel E σ w := by
  intro T
  have hT : ∀ x : M × N, T x = (T ∘ₗ LinearMap.inl ℝ M N) x.1 + (T ∘ₗ LinearMap.inr ℝ M N) x.2 := by
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← T.map_add, LinearMap.inl_apply,
      LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  rw [hT w, show (fun s => T (σ s)) = _ from funext fun s => hT (σ s)]
  exact (h1 _).add (h2 _)

private lemma linVel_pi {ι : Type*} [Fintype ι] {σ : ℝ → ι → M} {w : ι → M}
    (h : ∀ i, LinVel E (fun s => σ s i) (w i)) : LinVel E σ w := by
  classical
  intro T
  have hT : ∀ x : ι → M, T x = ∑ i, (T ∘ₗ LinearMap.single ℝ (fun _ => M) i) (x i) := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    rfl
  rw [hT w, show (fun s => T (σ s)) = _ from funext fun s => hT (σ s)]
  exact HasDerivAt.fun_sum fun i _ => h i _

private lemma linVel_pi1 {ι : Type*} [Fintype ι] {σ : ℝ → ι → ℝ} {w : ι → ℝ}
    (h : ∀ i, HasDerivAt (fun s => σ s i) (w i) 0) : LinVel E σ w :=
  linVel_pi fun i => linVel_real (h i)

private lemma linVel_pi2 {ι κ : Type*} [Fintype ι] [Fintype κ] {σ : ℝ → ι → κ → ℝ}
    {w : ι → κ → ℝ} (h : ∀ i j, HasDerivAt (fun s => σ s i j) (w i j) 0) : LinVel E σ w :=
  linVel_pi fun i => linVel_pi1 (h i)

private lemma linVel_matrix {ι κ : Type*} [Fintype ι] [Fintype κ] {σ : ℝ → Matrix ι κ ℝ}
    {w : Matrix ι κ ℝ} (h : ∀ i j, HasDerivAt (fun s => σ s i j) (w i j) 0) : LinVel E σ w :=
  linVel_pi2 h

/-- The curve `σ` read through a bijection `φ` that keeps sums and multiples. -/
private lemma linVel_equiv (φ : M ≃ N) (hadd : ∀ x y, φ (x + y) = φ x + φ y)
    (hsmul : ∀ (c : ℝ) x, φ (c • x) = c • φ x) {σ : ℝ → M} {w : M}
    (h : LinVel E (fun s => φ (σ s)) (φ w)) : LinVel E σ w := by
  intro T
  let φ' : M ≃ₗ[ℝ] N := { φ with map_add' := hadd, map_smul' := hsmul }
  have hT : ∀ x, (T ∘ₗ φ'.symm.toLinearMap) (φ x) = T x := fun x =>
    congrArg T (φ.symm_apply_apply x)
  have := h (T ∘ₗ φ'.symm.toLinearMap)
  rw [hT w] at this
  exact this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => (hT (σ s)).symm)

private lemma linVel_attn {ch hd q v : Type*} [Fintype ch] [Fintype hd] [Fintype q] [Fintype v]
    {σ : ℝ → AttnParams ch hd q v} {w : AttnParams ch hd q v}
    (h : AttnParams.HasVelocity σ w) : LinVel E σ w :=
  linVel_equiv AttnParams.equivProd (fun _ _ => rfl) (fun _ _ => rfl) <|
    linVel_prod (linVel_pi fun i => linVel_matrix (h.WQ i)) <|
    linVel_prod (linVel_pi fun i => linVel_matrix (h.WK i)) <|
    linVel_prod (linVel_pi fun i => linVel_matrix (h.WV i)) <|
    linVel_prod (linVel_pi fun i => linVel_matrix (h.WO i)) <|
    linVel_prod (linVel_real h.s0) (linVel_real h.s1)

omit [DecidableEq P] [DecidableEq pl] in
private lemma linVel_params {σ : ℝ → Params P pl hid V NB F cs cg}
    {w : Params P pl hid V NB F cs cg} (h : Params.HasVelocity σ w) : LinVel E σ w :=
  linVel_equiv Params.equivProd (fun _ _ => rfl) (fun _ _ => rfl) <|
    linVel_prod (linVel_pi2 h.E_vel) <|
    linVel_prod (linVel_matrix h.D_vel) <|
    linVel_prod (linVel_pi2 h.B_vel) <|
    linVel_prod (linVel_pi2 h.Ev1_vel) <|
    linVel_prod (linVel_pi2 h.Ev2_vel) <|
    linVel_prod (linVel_pi2 h.Ev8_vel) <|
    linVel_prod (linVel_pi2 h.Ev10_vel) <|
    linVel_prod (linVel_attn h.a0_vel) <|
    linVel_prod (linVel_attn h.a1_vel) <|
    linVel_prod (linVel_attn h.a2_vel) <|
    linVel_prod (linVel_attn h.a3_vel) <|
    linVel_prod (linVel_attn h.a5_vel) <|
    linVel_prod (linVel_attn h.a8_vel) <|
    linVel_prod (linVel_attn h.a10_vel) <|
    linVel_prod (linVel_pi fun j => linVel_matrix (h.Wr_vel j)) <|
    linVel_prod (linVel_pi fun j => linVel_matrix (h.Ww_vel j)) <|
    linVel_prod (linVel_pi1 h.ra_vel) <|
    linVel_prod (linVel_pi1 h.pa_vel) <|
    linVel_prod (linVel_pi1 h.rm_vel) <|
    linVel_prod (linVel_pi1 h.pm_vel) <|
    linVel_prod (linVel_real h.lamS_vel) <|
    linVel_prod (linVel_real h.lamK_vel) <|
    linVel_prod (linVel_pi1 h.ws_vel) <|
    linVel_prod (linVel_pi fun j => linVel_matrix (h.Γs_vel j)) <|
    linVel_prod (linVel_pi fun j => linVel_matrix (h.Γu_vel j)) <|
    linVel_prod (linVel_real h.γ_vel) <|
    linVel_prod (linVel_matrix h.Apre_vel) <|
    linVel_prod (linVel_matrix h.Bpre_vel) <|
    linVel_prod (linVel_pi1 h.bpre_vel) <|
    linVel_prod (linVel_matrix h.Apost_vel) <|
    linVel_prod (linVel_matrix h.Bpost_vel) <|
    linVel_prod (linVel_pi1 h.bpost_vel) <|
    linVel_prod (linVel_matrix h.Amu_vel) <|
    linVel_prod (linVel_matrix h.Bmu_vel) <|
    linVel_prod (linVel_pi1 h.bmu_vel) <|
    linVel_prod (linVel_matrix h.Anu_vel) <|
    linVel_prod (linVel_matrix h.Bnu_vel) <|
    linVel_prod (linVel_pi1 h.bnu_vel) (linVel_pi fun j => linVel_pi2 (h.Δ_vel j))

end LinVel

omit [DecidableEq P] [DecidableEq pl] [FiniteDimensional ℝ E] in
/-- A curve of parameters that has the velocity `w` at `0` entry by entry has, read in a linear
chart, the derivative `e.symm w` at `0`. -/
theorem Params.HasVelocity.hasDerivAt_chart (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    {σ : ℝ → Params P pl hid V NB F cs cg} {w : Params P pl hid V NB F cs cg}
    (h : Params.HasVelocity σ w) :
    HasDerivAt (fun s => e.symm (σ s)) (e.symm w) 0 := by
  exact linVel_params h e.symm.toLinearMap

omit [DecidableEq P] [DecidableEq pl] [FiniteDimensional ℝ E] in
/-- Along one curve of parameters that keeps the function near `s = 0` and has the velocity `w`,
the derivative of the function vanishes on `w`. -/
private lemma fderiv_curve_eq_zero (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    (θ w : Params P pl hid V NB F cs cg) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : Params P pl hid V NB F cs cg → G)
    (hd : DifferentiableAt ℝ (fun y : E => g (e y)) (e.symm θ))
    (h : ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧ Params.HasVelocity σ w ∧
      ∀ᶠ s in nhds (0 : ℝ), g (σ s) = g θ) :
    fderiv ℝ (fun y : E => g (e y)) (e.symm θ) (e.symm w) = 0 := by
  obtain ⟨σ, h0, hv, hk⟩ := h
  have hd' : HasFDerivAt (fun y : E => g (e y))
      (fderiv ℝ (fun y : E => g (e y)) (e.symm θ)) (e.symm (σ 0)) := by
    rw [h0]; exact hd.hasFDerivAt
  have h1 := hd'.comp_hasDerivAt (0 : ℝ) (hv.hasDerivAt_chart e)
  have h2 : HasDerivAt ((fun y : E => g (e y)) ∘ fun s => e.symm (σ s)) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (g θ)).congr_of_eventuallyEq ?_
    filter_upwards [hk] with s hs
    change g (e (e.symm (σ s))) = g θ
    rw [e.apply_symm_apply, hs]
  exact h1.unique h2

omit [Fintype NB] in
/-- The derivative vanishes on the tangent directions of Step 5, when it does on the summands of
(S2)(b) and (S2)(d), whose curves need a condition. -/
private lemma tangent_eq_zero_of_two {G : Type*} [AddCommMonoid G]
    (θ : Params P pl hid V NB F cs cg) (hb : θ.bnu 3 ≠ 0)
    {n : ℕ} (c : Consts n P pl V NB cs cg) (hlead : ∀ k, (c.leadG k).2.1 = 0) (z : Fin n → V)
    (L : Params P pl hid V NB F cs cg →+ G)
    (hL : ∀ w, (∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧ Params.HasVelocity σ w ∧
      ∀ᶠ s in nhds (0 : ℝ), forward c (σ s) z = forward c θ z) → L w = 0)
    (f : Dirs P pl hid F) (h2b : L (Tan.S2b θ f.v3) = 0) (h2d : L (Tan.S2d θ f.d) = 0) :
    L (tangent θ f) = 0 := by
  have key : ∀ w, (∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧ Params.HasVelocity σ w ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z) → L w = 0 := by
    rintro w ⟨σ, h0, hv, hk⟩
    exact hL w ⟨σ, h0, hv, hk.mono fun s hs => hs n c z⟩
  have key' : ∀ w, (∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧ Params.HasVelocity σ w ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        (∀ k, (c.leadG k).2.1 = 0) → forward c (σ s) z = forward c θ z) → L w = 0 := by
    rintro w ⟨σ, h0, hv, hk⟩
    exact hL w ⟨σ, h0, hv, hk.mono fun s hs => hs n c z hlead⟩
  change L (tangentFun θ f) = 0
  rw [tangentFun_eq_sum]
  iterate 27 rw [L.map_add]
  rw [h2b, h2d, key _ (velocity_S1 θ f.q1 f.q8 f.q3 f.q10 f.q0 f.q2 f.q5),
    key _ (velocity_S2a θ f.v0 f.v5), key' _ (velocity_S2c θ f.c2 hb),
    key _ (velocity_S2e θ f.e), key _ (velocity_S3 θ f.u), key _ (velocity_S4a θ f.m),
    key' _ (velocity_S4b θ f.t), key _ (velocity_L1 θ f.g1), key _ (velocity_L2 θ f.g2),
    key _ (velocity_L3 θ f.g3), key _ (velocity_L4 θ f.g4), key _ (velocity_L5 θ f.g5),
    key _ (velocity_L6 θ f.g6), key _ (velocity_L7a θ f.g7a), key _ (velocity_L7b θ f.g7b),
    key _ (velocity_L8 θ f.g8), key _ (velocity_L9 θ f.g9), key _ (velocity_L10 θ f.g10),
    key _ (velocity_L11 θ f.g11), key _ (velocity_L12 θ f.g12), key _ (velocity_L13 θ f.g13),
    key _ (velocity_L14 θ f.g14), key _ (velocity_L15 θ f.g15), key _ (velocity_L16 θ f.g16),
    key _ (velocity_L17 θ f.g17), key _ (velocity_L18 θ f.g18)]
  iterate 27 rw [add_zero]

omit [FiniteDimensional ℝ E] in
/-- **Step 10, "Directions in the kernel".** Let `b_ν[3] ≠ 0`, let the gates read leading
channels in first groups, and let every value of the layers 1 and 3 have `‖v‖² > 10⁻⁸` at `θ`
on the sequence `z`. If `F_θ(z)` is differentiable in `θ` at `θ`, its derivative vanishes on
every tangent direction of Step 5. -/
theorem fderiv_tangent_eq_zero (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    (θ : Params P pl hid V NB F cs cg) (hb : θ.bnu 3 ≠ 0)
    {n : ℕ} (c : Consts n P pl V NB cs cg) (hlead : ∀ k, (c.leadG k).2.1 = 0) (z : Fin n → V)
    (hv1 : ValuesAbove1 c θ z) (hv3 : ValuesAbove3 c θ z)
    (hd : DifferentiableAt ℝ (fun y : E => forward c (e y) z) (e.symm θ))
    (f : Dirs P pl hid F) :
    fderiv ℝ (fun y : E => forward c (e y) z) (e.symm θ) (e.symm (tangent θ f)) = 0 := by
  have hc := fun w => fderiv_curve_eq_zero e θ w (fun θ' => forward c θ' z) hd
  refine tangent_eq_zero_of_two θ hb c hlead z
    ((fderiv ℝ (fun y : E => forward c (e y) z) (e.symm θ)).toLinearMap ∘ₗ
      e.symm.toLinearMap).toAddMonoidHom hc f (hc _ ?_) (hc _ ?_)
  · obtain ⟨σ, h0, hv, hk⟩ := velocity_S2b θ f.v3
    exact ⟨σ, h0, hv, hk n c z hv3⟩
  · obtain ⟨σ, h0, hv, hk⟩ := velocity_S2d θ f.d
    exact ⟨σ, h0, hv, hk n c z hv1⟩

omit [FiniteDimensional ℝ E] in
/-- **Step 10, "Directions in the kernel", without the condition on the values.** The same for
the directions `f` whose parameter of (S2)(b) is antisymmetric (`ċ = 0`) and whose parameter of
(S2)(d) for the layer 1 is zero. -/
theorem fderiv_tangent_eq_zero_of_orthogonal (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    (θ : Params P pl hid V NB F cs cg) (hb : θ.bnu 3 ≠ 0)
    {n : ℕ} (c : Consts n P pl V NB cs cg) (hlead : ∀ k, (c.leadG k).2.1 = 0) (z : Fin n → V)
    (hd : DifferentiableAt ℝ (fun y : E => forward c (e y) z) (e.symm θ))
    (f : Dirs P pl hid F) (h3 : ∀ i, (f.v3 i).1 = 0) (h1 : f.d 0 = 0) :
    fderiv ℝ (fun y : E => forward c (e y) z) (e.symm θ) (e.symm (tangent θ f)) = 0 := by
  have hc := fun w => fderiv_curve_eq_zero e θ w (fun θ' => forward c θ' z) hd
  refine tangent_eq_zero_of_two θ hb c hlead z
    ((fderiv ℝ (fun y : E => forward c (e y) z) (e.symm θ)).toLinearMap ∘ₗ
      e.symm.toLinearMap).toAddMonoidHom hc f (hc _ ?_) (hc _ ?_)
  · obtain ⟨σ, h0, hv, hk⟩ := velocity_S2b_orthogonal θ f.v3 h3
    exact ⟨σ, h0, hv, hk.mono fun s hs => hs n c z⟩
  · obtain ⟨σ, h0, hv, hk⟩ := velocity_S2d_layers28 θ f.d h1
    exact ⟨σ, h0, hv, hk.mono fun s hs => hs n c z⟩

section Unread

variable {P pl hid V NB F cs cg : Type*}

private lemma params_ext {θ θ' : Params P pl hid V NB F cs cg}
    (hE : θ.E = θ'.E) (hD : θ.D = θ'.D) (hB : θ.B = θ'.B) (hEv1 : θ.Ev1 = θ'.Ev1)
    (hEv2 : θ.Ev2 = θ'.Ev2) (hEv8 : θ.Ev8 = θ'.Ev8) (hEv10 : θ.Ev10 = θ'.Ev10)
    (ha0 : θ.a0 = θ'.a0) (ha1 : θ.a1 = θ'.a1) (ha2 : θ.a2 = θ'.a2) (ha3 : θ.a3 = θ'.a3)
    (ha5 : θ.a5 = θ'.a5) (ha8 : θ.a8 = θ'.a8) (ha10 : θ.a10 = θ'.a10) (hWr : θ.Wr = θ'.Wr)
    (hWw : θ.Ww = θ'.Ww) (hra : θ.ra = θ'.ra) (hpa : θ.pa = θ'.pa) (hrm : θ.rm = θ'.rm)
    (hpm : θ.pm = θ'.pm) (hlamS : θ.lamS = θ'.lamS) (hlamK : θ.lamK = θ'.lamK)
    (hws : θ.ws = θ'.ws) (hΓs : θ.Γs = θ'.Γs) (hΓu : θ.Γu = θ'.Γu) (hγ : θ.γ = θ'.γ)
    (hApre : θ.Apre = θ'.Apre) (hBpre : θ.Bpre = θ'.Bpre) (hbpre : θ.bpre = θ'.bpre)
    (hApost : θ.Apost = θ'.Apost) (hBpost : θ.Bpost = θ'.Bpost) (hbpost : θ.bpost = θ'.bpost)
    (hAmu : θ.Amu = θ'.Amu) (hBmu : θ.Bmu = θ'.Bmu) (hbmu : θ.bmu = θ'.bmu)
    (hAnu : θ.Anu = θ'.Anu) (hBnu : θ.Bnu = θ'.Bnu) (hbnu : θ.bnu = θ'.bnu) (hΔ : θ.Δ = θ'.Δ) :
    θ = θ' := by
  cases θ; cases θ'
  congr

/-- The vector of parameters with the entries `x` at the ten gains that `forward` does not read
and `0` elsewhere. -/
private def unreadFun (x : Fin 10 → ℝ) : Params P pl hid V NB F cs cg :=
  { (0 : Params P pl hid V NB F cs cg) with
    ra := fun ℓ => if ℓ = 6 then x 0 else if ℓ = 10 then x 1 else 0
    pa := fun ℓ => if ℓ = 4 then x 2 else if ℓ = 6 then x 3 else if ℓ = 7 then x 4
      else if ℓ = 9 then x 5 else if ℓ = 10 then x 6 else 0
    rm := fun ℓ => if ℓ = 10 then x 7 else 0
    pm := fun ℓ => if ℓ = 7 then x 8 else if ℓ = 10 then x 9 else 0 }

private lemma ite_add' (p : Prop) [Decidable p] {a b c a' b' c' : ℝ} (h : a = b + c)
    (h' : a' = b' + c') :
    (if p then a else a') = (if p then b else b') + (if p then c else c') := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp, ite_eq_left hp, h]
  · rw [ite_eq_right hp, ite_eq_right hp, ite_eq_right hp, h']

private lemma ite_mul' (p : Prop) [Decidable p] {r a b a' b' : ℝ} (h : a = r * b)
    (h' : a' = r * b') : (if p then a else a') = r * (if p then b else b') := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp, h]
  · rw [ite_eq_right hp, ite_eq_right hp, h']

/-- `unreadFun` as a linear map. -/
private def unread : (Fin 10 → ℝ) →ₗ[ℝ] Params P pl hid V NB F cs cg where
  toFun := unreadFun
  map_add' x y := by
    apply params_ext
    case hra => exact funext fun ℓ => ite_add' _ rfl <| ite_add' _ rfl (add_zero 0).symm
    case hpa =>
      exact funext fun ℓ => ite_add' _ rfl <| ite_add' _ rfl <| ite_add' _ rfl <|
        ite_add' _ rfl <| ite_add' _ rfl (add_zero 0).symm
    case hrm => exact funext fun ℓ => ite_add' _ rfl (add_zero 0).symm
    case hpm => exact funext fun ℓ => ite_add' _ rfl <| ite_add' _ rfl (add_zero 0).symm
    all_goals exact (add_zero _).symm
  map_smul' r x := by
    apply params_ext
    case hra => exact funext fun ℓ => ite_mul' _ rfl <| ite_mul' _ rfl (mul_zero r).symm
    case hpa =>
      exact funext fun ℓ => ite_mul' _ rfl <| ite_mul' _ rfl <| ite_mul' _ rfl <|
        ite_mul' _ rfl <| ite_mul' _ rfl (mul_zero r).symm
    case hrm => exact funext fun ℓ => ite_mul' _ rfl (mul_zero r).symm
    case hpm => exact funext fun ℓ => ite_mul' _ rfl <| ite_mul' _ rfl (mul_zero r).symm
    all_goals exact (smul_zero r).symm

private lemma add_smul_zero' {M : Type*} [AddCommMonoid M] [Module ℝ M] (a : M) (s : ℝ) :
    a + s • (0 : M) = a := by
  rw [smul_zero, add_zero]

/-- `θ + s u`, for a vector `u` at the ten gains, differs from `θ` in the four rows of gains. -/
private lemma add_smul_unread (θ : Params P pl hid V NB F cs cg) (s : ℝ) (x : Fin 10 → ℝ) :
    θ + s • unread x = { θ with
      ra := (θ + s • unread x).ra, pa := (θ + s • unread x).pa, rm := (θ + s • unread x).rm,
      pm := (θ + s • unread x).pm } := by
  apply params_ext
  case hra | hpa | hrm | hpm => rfl
  all_goals exact add_smul_zero' _ s

private lemma gains_add (x y : Params P pl hid V NB F cs cg) :
    (x + y).ra = x.ra + y.ra ∧ (x + y).pa = x.pa + y.pa ∧ (x + y).rm = x.rm + y.rm
      ∧ (x + y).pm = x.pm + y.pm := ⟨rfl, rfl, rfl, rfl⟩

private lemma gains_zero :
    (0 : Params P pl hid V NB F cs cg).ra = 0 ∧ (0 : Params P pl hid V NB F cs cg).pa = 0
      ∧ (0 : Params P pl hid V NB F cs cg).rm = 0 ∧ (0 : Params P pl hid V NB F cs cg).pm = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- No tangent direction moves one of the ten gains that `forward` does not read. -/
private lemma tangentFun_unread [DecidableEq P] [Fintype pl] [DecidableEq pl]
    (θ : Params P pl hid V NB F cs cg) (f : Dirs P pl hid F) :
    ((tangentFun θ f).ra 6 = 0 ∧ (tangentFun θ f).ra 10 = 0)
      ∧ ((tangentFun θ f).pa 4 = 0 ∧ (tangentFun θ f).pa 6 = 0 ∧ (tangentFun θ f).pa 7 = 0
        ∧ (tangentFun θ f).pa 9 = 0 ∧ (tangentFun θ f).pa 10 = 0)
      ∧ (tangentFun θ f).rm 10 = 0
      ∧ ((tangentFun θ f).pm 7 = 0 ∧ (tangentFun θ f).pm 10 = 0) := by
  have hra : (tangentFun θ f).ra = Pi.single 7 (-(f.g10 * θ.ra 7))
      + Pi.single 4 (-(f.g14 * θ.ra 4)) + Pi.single 7 (-(f.g15 * θ.ra 7))
      + Pi.single 9 (-(f.g16 * θ.ra 9)) := by
    unfold tangentFun
    simp only [gains_add, gains_zero, Params.wtPre, Params.wtPost, Params.wtMu, Params.wtNu,
      add_zero, zero_add]
  have hpa : (tangentFun θ f).pa = fun ℓ =>
      (if h : ℓ ∈ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)) then f.g3 ⟨ℓ, h⟩ else 0) * θ.pa ℓ := by
    unfold tangentFun
    simp only [gains_add, gains_zero, Params.wtPre, Params.wtPost, Params.wtMu, Params.wtNu,
      add_zero, zero_add]
  have hrm : (tangentFun θ f).rm =
      Pi.single 7 (f.g10 * θ.rm 7) + Pi.single 3 (f.g14 * θ.rm 3) + Pi.single 6 (f.g15 * θ.rm 6)
        + Pi.single 8 (f.g16 * θ.rm 8) + Pi.single 9 (f.g17 * θ.rm 9) := by
    unfold tangentFun
    simp only [gains_add, gains_zero, Params.wtPre, Params.wtPost, Params.wtMu, Params.wtNu,
      add_zero, zero_add]
  have hpm : (tangentFun θ f).pm =
      (fun ℓ => (if h : ℓ ≠ 7 ∧ ℓ ≠ 10 then f.g5 ⟨ℓ, h⟩ else 0) * θ.pm ℓ)
        + Pi.single 3 (f.g14 * θ.pm 3) + Pi.single 6 (f.g15 * θ.pm 6)
        + Pi.single 8 (f.g16 * θ.pm 8) + Pi.single 9 (f.g17 * θ.pm 9) := by
    unfold tangentFun
    simp only [gains_add, gains_zero, Params.wtPre, Params.wtPost, Params.wtMu, Params.wtNu,
      add_zero, zero_add]
  have hs : ∀ (i j : Fin 11) (a : ℝ), j ≠ i → (Pi.single i a : Fin 11 → ℝ) j = 0 :=
    fun i j a h => by rw [Pi.single_apply, ite_eq_right h]
  have hp : ∀ ℓ : Fin 11, ℓ ∉ ({0, 1, 2, 3, 5, 8} : Finset (Fin 11)) →
      (tangentFun θ f).pa ℓ = 0 := fun ℓ h => by
    rw [hpa]; dsimp only; rw [dite_eq_right h, zero_mul]
  have hra' : ∀ ℓ : Fin 11, ℓ ≠ 7 → ℓ ≠ 4 → ℓ ≠ 9 → (tangentFun θ f).ra ℓ = 0 := by
    intro ℓ h1 h2 h3
    rw [hra]
    simp only [Pi.add_apply, hs _ _ _ h1, hs _ _ _ h2, hs _ _ _ h3, add_zero]
  have hpm' : ∀ ℓ : Fin 11, ¬(ℓ ≠ 7 ∧ ℓ ≠ 10) → ℓ ≠ 3 → ℓ ≠ 6 → ℓ ≠ 8 → ℓ ≠ 9 →
      (tangentFun θ f).pm ℓ = 0 := by
    intro ℓ h0 h1 h2 h3 h4
    rw [hpm]
    simp only [Pi.add_apply, hs _ _ _ h1, hs _ _ _ h2, hs _ _ _ h3, hs _ _ _ h4, add_zero]
    rw [dite_eq_right h0, zero_mul]
  refine ⟨⟨hra' 6 (by decide) (by decide) (by decide), hra' 10 (by decide) (by decide)
    (by decide)⟩, ⟨hp 4 (by decide), hp 6 (by decide), hp 7 (by decide), hp 9 (by decide),
    hp 10 (by decide)⟩, ?_, hpm' 7 (by decide) (by decide) (by decide) (by decide) (by decide),
    hpm' 10 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  rw [hrm]
  simp only [Pi.add_apply, hs 7 10 _ (by decide), hs 3 10 _ (by decide), hs 6 10 _ (by decide),
    hs 8 10 _ (by decide), hs 9 10 _ (by decide), add_zero]

/-- The tangent directions and the ten gains are independent for `θ ∈ 𝒢`. -/
private lemma tangent_unread_injective [DecidableEq P] [Fintype pl] [DecidableEq pl]
    (θ : Params P pl hid V NB F cs cg) (hθ : Generic θ) (f : Dirs P pl hid F) (x : Fin 10 → ℝ)
    (h : tangent θ f + unread x = 0) : f = 0 ∧ x = 0 := by
  obtain ⟨⟨h0, h1⟩, ⟨h2, h3, h4, h5, h6⟩, h7, h8, h9⟩ := tangentFun_unread θ f
  have aux : ∀ {a b : ℝ}, a = 0 → a + b = 0 → b = 0 := fun ha hab => by
    rwa [ha, zero_add] at hab
  have hx : x = 0 := by
    funext i
    fin_cases i
    · exact aux h0 (congrArg (fun θ' => θ'.ra 6) h)
    · exact aux h1 (congrArg (fun θ' => θ'.ra 10) h)
    · exact aux h2 (congrArg (fun θ' => θ'.pa 4) h)
    · exact aux h3 (congrArg (fun θ' => θ'.pa 6) h)
    · exact aux h4 (congrArg (fun θ' => θ'.pa 7) h)
    · exact aux h5 (congrArg (fun θ' => θ'.pa 9) h)
    · exact aux h6 (congrArg (fun θ' => θ'.pa 10) h)
    · exact aux h7 (congrArg (fun θ' => θ'.rm 10) h)
    · exact aux h8 (congrArg (fun θ' => θ'.pm 7) h)
    · exact aux h9 (congrArg (fun θ' => θ'.pm 10) h)
  refine ⟨tangent_injective θ hθ ?_, hx⟩
  rw [hx, map_zero, add_zero] at h
  rw [h, map_zero]

end Unread

omit [DecidableEq P] [Fintype NB] [FiniteDimensional ℝ E] in
/-- The derivative of `y ↦ forward c (e y) z` vanishes at the ten gains that `forward` does not
read. -/
private lemma fderiv_unread_eq_zero (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    (θ : Params P pl hid V NB F cs cg) {n : ℕ} (c : Consts n P pl V NB cs cg) (z : Fin n → V)
    (hd : DifferentiableAt ℝ (fun y : E => forward c (e y) z) (e.symm θ)) (x : Fin 10 → ℝ) :
    fderiv ℝ (fun y : E => forward c (e y) z) (e.symm θ) (e.symm (unread x)) = 0 := by
  have hk : ∀ s : ℝ, forward c (e (e.symm θ + s • e.symm (unread x))) z = forward c θ z := by
    intro s
    rw [e.map_add, e.map_smul, e.apply_symm_apply, e.apply_symm_apply, add_smul_unread θ s x]
    have h0 : ∀ a : ℝ, a + s * 0 = a := fun a => by rw [mul_zero, add_zero]
    refine forward_unread c θ z _ _ _ _ (fun ℓ h h' => ?_) (fun ℓ h => ?_) (fun ℓ h => ?_)
      (fun ℓ h h' => ?_)
    · change θ.ra ℓ + s * (if ℓ = 6 then x 0 else if ℓ = 10 then x 1 else 0) = θ.ra ℓ
      rw [ite_eq_right h, ite_eq_right h', h0]
    · change θ.pa ℓ + s * (if ℓ = 4 then x 2 else if ℓ = 6 then x 3 else if ℓ = 7 then x 4
        else if ℓ = 9 then x 5 else if ℓ = 10 then x 6 else 0) = θ.pa ℓ
      have hℓ : ℓ ≠ 4 ∧ ℓ ≠ 6 ∧ ℓ ≠ 7 ∧ ℓ ≠ 9 ∧ ℓ ≠ 10 := by
        revert h; revert ℓ; decide
      rw [ite_eq_right hℓ.1, ite_eq_right hℓ.2.1, ite_eq_right hℓ.2.2.1,
        ite_eq_right hℓ.2.2.2.1, ite_eq_right hℓ.2.2.2.2, h0]
    · change θ.rm ℓ + s * (if ℓ = 10 then x 7 else 0) = θ.rm ℓ
      rw [ite_eq_right h, h0]
    · change θ.pm ℓ + s * (if ℓ = 7 then x 8 else if ℓ = 10 then x 9 else 0) = θ.pm ℓ
      rw [ite_eq_right h, ite_eq_right h', h0]
  have hc : HasDerivAt (fun s : ℝ => e.symm θ + s • e.symm (unread x)) (e.symm (unread x)) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (e.symm (unread x))).const_add (e.symm θ)
    rwa [one_smul] at this
  have hd' : HasFDerivAt (fun y : E => forward c (e y) z)
      (fderiv ℝ (fun y : E => forward c (e y) z) (e.symm θ))
      (e.symm θ + (0 : ℝ) • e.symm (unread x)) := by
    rw [zero_smul, add_zero]; exact hd.hasFDerivAt
  have h1 := hd'.comp_hasDerivAt (0 : ℝ) hc
  rw [show ((fun y : E => forward c (e y) z) ∘ fun s : ℝ => e.symm θ + s • e.symm (unread x))
      = fun _ => forward c θ z from funext hk] at h1
  exact h1.unique (hasDerivAt_const _ _)

omit [Fintype P] [Fintype hid] [Fintype V] [Fintype NB] [Fintype F] [Fintype cs] [Fintype cg] in
/-- A linear map from `E` that vanishes on the tangent directions `Λ_θ f`, for `f` in a space `W`,
and at the ten gains that `forward` does not read, has a rank of at most
`dim E − dim W − 10`. -/
private lemma finrank_range_add_le (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    (θ : Params P pl hid V NB F cs cg) (hθ : Generic θ) {G : Type*} [AddCommGroup G] [Module ℝ G]
    (J : E →ₗ[ℝ] G) (W : Submodule ℝ (Dirs P pl hid F))
    (hW : ∀ f ∈ W, J (e.symm (tangent θ f)) = 0) (hU : ∀ x, J (e.symm (unread x)) = 0) :
    Module.finrank ℝ (LinearMap.range J) + Module.finrank ℝ W + 10 ≤ Module.finrank ℝ E := by
  let Ψ : W × (Fin 10 → ℝ) →ₗ[ℝ] E :=
    e.symm.toLinearMap ∘ₗ ((tangent θ ∘ₗ W.subtype).coprod unread)
  have hΨ : ∀ p, Ψ p = e.symm (tangent θ (p.1 : Dirs P pl hid F) + unread p.2) := by
    intro p
    simp only [Ψ, LinearMap.comp_apply, LinearMap.coprod_apply, LinearEquiv.coe_coe,
      Submodule.subtype_apply]
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨f, x⟩ h
    rw [hΨ, LinearEquiv.map_eq_zero_iff] at h
    obtain ⟨hf, hx⟩ := tangent_unread_injective θ hθ _ _ h
    exact Prod.ext (Subtype.ext hf) hx
  have hfin : Module.Finite ℝ (W × (Fin 10 → ℝ)) := Module.Finite.of_injective Ψ hinj
  have hfinW : Module.Finite ℝ W :=
    Module.Finite.of_injective (LinearMap.inl ℝ W (Fin 10 → ℝ)) LinearMap.inl_injective
  have hle : LinearMap.range Ψ ≤ LinearMap.ker J := by
    rintro _ ⟨p, rfl⟩
    rw [LinearMap.mem_ker, hΨ, e.symm.map_add, J.map_add, hW _ p.1.2, hU, add_zero]
  have h1 := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_fin_fun] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker J
  omega

/-- The derivative of a finite family of maps vanishes where the ones of its members do. -/
private lemma fderiv_family_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ k, NormedAddCommGroup (G k)]
    [∀ k, NormedSpace ℝ (G k)] {g : E → ∀ k, G k} {x : E} (hd : DifferentiableAt ℝ g x) (v : E)
    (h : ∀ k, fderiv ℝ (fun y => g y k) x v = 0) : fderiv ℝ g x v = 0 := by
  funext k
  have hk := (hasFDerivAt_pi'.1 hd.hasFDerivAt k).fderiv
  have := h k
  rw [hk] at this
  exact this

/-- **Step 10, "Conclusion", second half.** Let `θ ∈ 𝒢`, and let `z_k`, for `k` in a finite
set, be sequences on which every value of the layers 1 and 3 has `‖v‖² > 10⁻⁸` at `θ`. If
`θ ↦ (F_θ(z_k))_k` is differentiable at `θ`, the rank of its Jacobian is at most `Par − 𝒩`:
the rank, `𝒩` and the ten entries that `forward` does not read add up to at most the number of
entries of `Params`. -/
theorem finrank_range_fderiv_add_le (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    (θ : Params P pl hid V NB F cs cg) (hθ : Generic θ)
    {ι : Type*} [Fintype ι] {n : ι → ℕ} (c : ∀ k, Consts (n k) P pl V NB cs cg)
    (hlead : ∀ k j, ((c k).leadG j).2.1 = 0) (z : ∀ k, Fin (n k) → V)
    (hv1 : ∀ k, ValuesAbove1 (c k) θ (z k)) (hv3 : ∀ k, ValuesAbove3 (c k) θ (z k))
    (hd : DifferentiableAt ℝ (fun (y : E) (k : ι) => forward (c k) (e y) (z k)) (e.symm θ)) :
    Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun (y : E) (k : ι) => forward (c k) (e y) (z k)) (e.symm θ)).toLinearMap)
      + symCount (Fintype.card P) (Fintype.card pl) (Fintype.card hid) (Fintype.card F) + 10
      ≤ Module.finrank ℝ E := by
  have hd' := fun k => differentiableAt_pi.1 hd k
  have h := finrank_range_add_le e θ hθ
    (fderiv ℝ (fun (y : E) (k : ι) => forward (c k) (e y) (z k)) (e.symm θ)).toLinearMap ⊤
    (fun f _ => fderiv_family_eq_zero hd _ fun k =>
      fderiv_tangent_eq_zero e θ hθ.bnu3 (c k) (hlead k) (z k) (hv1 k) (hv3 k) (hd' k) f)
    (fun x => fderiv_family_eq_zero hd _ fun k =>
      fderiv_unread_eq_zero e θ (c k) (z k) (hd' k) x)
  rwa [finrank_top, finrank_dirs] at h

/-- **Step 10, "Conclusion", first half.** Let `θ ∈ 𝒢`. If `θ ↦ (F_θ(z_k))_k` is
differentiable at `θ`, the rank of its Jacobian is at most `Par − 𝒩 + H + 1`, with no condition
on the values. -/
theorem finrank_range_fderiv_add_le_of_differentiable
    (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    (θ : Params P pl hid V NB F cs cg) (hθ : Generic θ)
    {ι : Type*} [Fintype ι] {n : ι → ℕ} (c : ∀ k, Consts (n k) P pl V NB cs cg)
    (hlead : ∀ k j, ((c k).leadG j).2.1 = 0) (z : ∀ k, Fin (n k) → V)
    (hd : DifferentiableAt ℝ (fun (y : E) (k : ι) => forward (c k) (e y) (z k)) (e.symm θ)) :
    Module.finrank ℝ (LinearMap.range
        (fderiv ℝ (fun (y : E) (k : ι) => forward (c k) (e y) (z k)) (e.symm θ)).toLinearMap)
      + symCount (Fintype.card P) (Fintype.card pl) (Fintype.card hid) (Fintype.card F) + 10
      ≤ Module.finrank ℝ E + (Fintype.card (Head P) + 1) := by
  have hd' := fun k => differentiableAt_pi.1 hd k
  let m : Dirs P pl hid F →ₗ[ℝ] (Head P → ℝ) × ℝ :=
    { toFun := fun f => (fun i => (f.v3 i).1, f.d 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := finrank_range_add_le e θ hθ
    (fderiv ℝ (fun (y : E) (k : ι) => forward (c k) (e y) (z k)) (e.symm θ)).toLinearMap
    (LinearMap.ker m)
    (fun f hf => fderiv_family_eq_zero hd _ fun k => by
      have hf' : ((fun i => (f.v3 i).1, f.d 0) : (Head P → ℝ) × ℝ) = 0 := hf
      exact fderiv_tangent_eq_zero_of_orthogonal e θ hθ.bnu3 (c k) (hlead k) (z k) (hd' k) f
        (fun i => congrFun (congrArg Prod.fst hf') i) (congrArg Prod.snd hf'))
    (fun x => fderiv_family_eq_zero hd _ fun k =>
      fderiv_unread_eq_zero e θ (c k) (z k) (hd' k) x)
  have hfin : Module.Finite ℝ (Dirs P pl hid F) :=
    Module.Finite.of_injective (e.symm.toLinearMap ∘ₗ tangent θ)
      (e.symm.injective.comp (tangent_injective θ hθ))
  have h1 := LinearMap.finrank_range_add_finrank_ker m
  have h2 := Submodule.finrank_le (LinearMap.range m)
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Module.finrank_self] at h2
  rw [finrank_dirs] at h1
  omega

/-- **Step 10, the bound at almost all `θ`.** For almost all `θ`: if every value of the layers
1 and 3 has `‖v‖² > 10⁻⁸` at `θ` on the sequences `z_k` and `θ ↦ (F_θ(z_k))_k` is
differentiable at `θ`, then the rank of its Jacobian is at most `Par − 𝒩`. -/
theorem ae_finrank_range_fderiv_add_le [Nonempty P] [Nonempty pl] [Nonempty V] [Nonempty F]
    [MeasurableSpace E] [BorelSpace E] (e : E ≃ₗ[ℝ] Params P pl hid V NB F cs cg)
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι : Type*} [Fintype ι] {n : ι → ℕ} (c : ∀ k, Consts (n k) P pl V NB cs cg)
    (hlead : ∀ k j, ((c k).leadG j).2.1 = 0) (z : ∀ k, Fin (n k) → V) :
    ∀ᵐ x ∂μ, (∀ k, ValuesAbove1 (c k) (e x) (z k)) → (∀ k, ValuesAbove3 (c k) (e x) (z k)) →
      DifferentiableAt ℝ (fun (y : E) (k : ι) => forward (c k) (e y) (z k)) x →
      Module.finrank ℝ (LinearMap.range
          (fderiv ℝ (fun (y : E) (k : ι) => forward (c k) (e y) (z k)) x).toLinearMap)
        + symCount (Fintype.card P) (Fintype.card pl) (Fintype.card hid) (Fintype.card F) + 10
        ≤ Module.finrank ℝ E := by
  filter_upwards [ae_generic e μ] with x hx hv1 hv3 hd
  have hxe : e.symm (e x) = x := e.symm_apply_apply x
  have h := finrank_range_fderiv_add_le e (e x) hx c hlead z hv1 hv3 (by rw [hxe]; exact hd)
  rwa [hxe] at h

end NanoRecord
