import LinearHybrid.Layers.Varies
import LinearHybrid.Words.Motion

/-!
# What the theorem on one-hot inputs needs of two memories

* `Core.Centered`, `deltaCore_normed_centered`: paper, proof of Theorem 10, "The constant `c`", for
  Kimi Delta Attention as in Kimi Linear, whose output gates have low rank: "we use the values at
  the first token. Let `w` be the column of `W_V` for channel `k` […] it gives `c w = 0`. The
  columns `w` of all heads span `ℝ^{d × 1}`, so `c = 0`." The proof here also uses the values at the
  first token, but in place of the word vectors `e` with `χ(e) w = 0` it uses small ones. At the
  word vector `s x` the number `p_1k` is `s³ G(s, x)` with an analytic function `G`. If it moves by
  `ϑ_k` times itself while the word vector moves by `c + s x Z`, then the terms of the lowest order
  in `s` say that `G(0, x)` is constant along `c`. As `G(0, x)` vanishes for `x w = 0` and not
  everywhere, this gives `c w = 0`.
* `mamba2Core_const_ne_zero`: for Mamba-2 no entry of `o_t` vanishes at some state with equal rows.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

/-- **The constant `c` of the motion `c + e Z` of the word vectors vanishes,** at generic weights of
the core, if every number `p_tj` of the core moves by a constant `ϑ_j` times itself at every
state. -/
def Core.Centered {T J : Type} [Fintype T] [Fintype J] (K : Core T J) (d : Type) [Fintype d] :
    Prop :=
  ∀ χ : Normalization, χ.Pos → Generically fun θ : K.Wt d =>
    ∀ (c : d → ℝ) (Z : Matrix d d ℝ) (θ' : K.Wt d) (ϑ : J → ℝ),
      (∀ (h : Matrix T d ℝ) (t : T) (j : J),
        coreMove K χ θ θ' h ((Matrix.of fun _ => c) + h * Z) t j = ϑ j * K.val θ (χ.map h) t j) →
      c = 0

/-! ### Helpers for the constant `c` -/

/-- The derivative of a line. -/
private theorem hasDerivAt_ray {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (y y' : Y)
    (r : ℝ) : HasDerivAt (fun r : ℝ => y + r • y') y' r := by
  have h := ((hasDerivAt_id r).smul_const y').const_add y
  rwa [one_smul] at h

/-- **The motion of the numbers of a core is a derivative along a line** of weights and states. -/
private theorem hasDerivAt_coreMove {T J d : Type} [Fintype T] [Fintype J] [Fintype d]
    {K : Core T J} (hK : K.Analytic) {χ : Normalization} (hχ : χ.Pos) (θ θ' : K.Wt d)
    (h w : Matrix T d ℝ) (t : T) (j : J) :
    HasDerivAt (fun r : ℝ => K.val (θ + r • θ') (χ.map (h + r • w)) t j)
      (coreMove K χ θ θ' h w t j) 0 := by
  have hF : HasFDerivAt (fun x : K.Wt d × Matrix T d ℝ => K.val x.1 x.2) _ (θ, χ.map h) :=
    (hK.val (θ, χ.map h) (Set.mem_univ _)).differentiableAt.hasFDerivAt
  -- the two partial derivatives
  have h1 : HasFDerivAt (fun θ' => K.val θ' (χ.map h)) _ θ :=
    HasFDerivAt.comp (g := fun x : K.Wt d × Matrix T d ℝ => K.val x.1 x.2)
      (f := fun θ' : K.Wt d => (θ', χ.map h)) θ hF
      ((hasFDerivAt_id θ).prodMk (hasFDerivAt_const (χ.map h) θ))
  have h2 : HasFDerivAt (K.val θ) _ (χ.map h) :=
    HasFDerivAt.comp (g := fun x : K.Wt d × Matrix T d ℝ => K.val x.1 x.2)
      (f := fun v : Matrix T d ℝ => (θ, v)) (χ.map h) hF
      ((hasFDerivAt_const θ (χ.map h)).prodMk (hasFDerivAt_id (χ.map h)))
  -- the two curves
  have h3 := hasDerivAt_ray θ θ' 0
  have h4 := hasDerivAt_ray h w 0
  have h5 : HasDerivAt (fun r : ℝ => χ.map (h + r • w))
      (fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w) 0 :=
    (Normalization.analyticOnNhd_map hχ h (Set.mem_univ _)).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) h4 (by rw [zero_smul, add_zero])
  have h6 := hF.comp_hasDerivAt_of_eq (0 : ℝ) (h3.prodMk h5)
    (by rw [zero_smul, add_zero, zero_smul, add_zero])
  have h7 : HasDerivAt (fun r : ℝ => K.val (θ + r • θ') (χ.map (h + r • w)))
      (coreMove K χ θ θ' h w) 0 := by
    refine h6.congr_deriv ?_
    rw [coreMove, Core.dot, h1.fderiv, h2.fderiv]
    refine (congrArg _ (?_ : (θ', _) = ((0, _) : K.Wt d × Matrix T d ℝ) + (θ', 0))).trans
      (map_add _ _ _)
    rw [Prod.mk_add_mk, zero_add, add_zero]
    rfl
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h7 t) j

/-- **The leading part of a function of order three.** Let `P (s x, θ) = s³ G (s, x, θ)`, and let
`P` move by `ϑ` times itself when every `e` moves by `c + L e` and `θ` by `θ'`. Then the leading
part `G (0, x, θ)` does not change if `x` moves along `c`. -/
private theorem leading_const {X Θ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : X → Θ → ℝ} {G : ℝ × X × Θ → ℝ}
    (hG : AnalyticOnNhd ℝ G Set.univ) (hP : ∀ s x θ, P (s • x) θ = s ^ 3 * G (s, x, θ))
    {θ θ' : Θ} {c : X} (L : X →ₗ[ℝ] X) {ϑ : ℝ}
    (h : ∀ e, HasDerivAt (fun r : ℝ => P (e + r • (c + L e)) (θ + r • θ')) (ϑ * P e θ) 0)
    (x : X) (r : ℝ) : G (0, x + r • c, θ) = G (0, x, θ) := by
  have hD : ∀ p, HasFDerivAt G (fderiv ℝ G p) p := fun p =>
    (hG p (Set.mem_univ _)).differentiableAt.hasFDerivAt
  -- the equation at `s ≠ 0`, divided by `s²`
  have h1 : ∀ x (s : ℝ), s ≠ 0 →
      fderiv ℝ G (s, x, θ) (0, c + s • L x, s • θ') = s * (ϑ * G (s, x, θ)) := by
    intro x s hs
    have h2 : HasDerivAt (fun r : ℝ => G (s, x + r • (s⁻¹ • c + L x), θ + r • θ'))
        (fderiv ℝ G (s, x, θ) (0, s⁻¹ • c + L x, θ')) 0 :=
      (hD (s, x, θ)).comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) s).prodMk
          ((hasDerivAt_ray x _ 0).prodMk (hasDerivAt_ray θ θ' 0)))
        (by simp)
    have h3 := h2.const_mul (s ^ 3)
    have h4 : (fun r : ℝ => s ^ 3 * G (s, x + r • (s⁻¹ • c + L x), θ + r • θ'))
        = fun r : ℝ => P (s • x + r • (c + L (s • x))) (θ + r • θ') := by
      funext r
      rw [← hP, map_smul, smul_add, smul_comm s r, smul_add s, smul_smul s, mul_inv_cancel₀ hs,
        one_smul]
    rw [h4] at h3
    have h5 := h3.unique (h (s • x))
    rw [hP] at h5
    have h6 : fderiv ℝ G (s, x, θ) (0, s⁻¹ • c + L x, θ') = ϑ * G (s, x, θ) :=
      mul_left_cancel₀ (pow_ne_zero 3 hs) (by linear_combination h5)
    have h7 : ((0, c + s • L x, s • θ') : ℝ × X × Θ) = s • (0, s⁻¹ • c + L x, θ') := by
      simp [smul_smul, mul_inv_cancel₀ hs]
    rw [h7, map_smul, h6, smul_eq_mul]
  -- by continuity it holds at `s = 0`
  have h2 : ∀ x, fderiv ℝ G (0, x, θ) (0, c, 0) = 0 := by
    intro x
    have hc : Continuous fun s : ℝ => ((s, x, θ) : ℝ × X × Θ) := by fun_prop
    have hG1 : Continuous G := continuous_iff_continuousAt.2 fun p =>
      (hG p (Set.mem_univ _)).continuousAt
    have hG2 : Continuous (fderiv ℝ G) := continuous_iff_continuousAt.2 fun p =>
      (hG p (Set.mem_univ _)).fderiv.continuousAt
    have e1 : Continuous fun s : ℝ => fderiv ℝ G (s, x, θ) (0, c + s • L x, s • θ') :=
      (hG2.comp hc).clm_apply (by fun_prop)
    have e2 : Continuous fun s : ℝ => s * (ϑ * G (s, x, θ)) :=
      continuous_id.mul (continuous_const.mul (hG1.comp hc))
    have e3 := congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) e1 e2
      fun s hs => h1 x s hs) 0
    simpa using e3
  -- so the leading part is constant along `c`
  have h3 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => G (0, x + r • c, θ)) 0 r := fun r =>
    ((hD (0, x + r • c, θ)).comp_hasDerivAt r ((hasDerivAt_const r (0 : ℝ)).prodMk
      ((hasDerivAt_ray x c r).prodMk (hasDerivAt_const r θ)))).congr_deriv (h2 _)
  have h4 := is_const_of_deriv_eq_zero (fun r => (h3 r).differentiableAt)
    (fun r => (h3 r).deriv) r 0
  simpa using h4

/-- A core with an output normalization is analytic. -/
private theorem analytic_normed {T J B Γ : Type} [Fintype T] [Fintype J] [DecidableEq B]
    [Fintype Γ] {K : Core T J} {grp : J → B} {ε : B → ℝ} {gi : J → Γ} (hK : K.Analytic)
    (hε : ∀ b, 0 < ε b) : (K.normed grp ε gi).Analytic := by
  suffices h : AnalyticOnNhd ℝ (fun x : Matrix T K.C ℝ × (K.E × (Γ → ℝ)) =>
      (Matrix.of fun t j => x.2.2 (gi j) * rmsGroups grp ε (K.p x.1 x.2.1 t) j : Matrix T J ℝ))
        Set.univ from h
  intro x _
  have h1 : AnalyticAt ℝ (fun x : Matrix T K.C ℝ × (K.E × (Γ → ℝ)) => K.p x.1 x.2.1) x :=
    (hK (x.1, x.2.1) (Set.mem_univ _)).comp_of_eq
      (f := fun x : Matrix T K.C ℝ × (K.E × (Γ → ℝ)) => (x.1, x.2.1))
        (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)) rfl
  have h2 : AnalyticAt ℝ (fun x : Matrix T K.C ℝ × (K.E × (Γ → ℝ)) => x.2.2) x :=
    analyticAt_snd.comp analyticAt_snd
  exact analyticAt_matrix fun t j => (analyticAt_pi_iff.1 h2 (gi j)).fun_mul
    (analyticAt_rmsGroups grp hε (fun l => analyticAt_entry h1 t l) j)

/-- The rows `x` with `x W = 0` for the columns `W` that `f` picks are zero, at generic matrices. -/
private theorem generically_span {d C : Type} [Fintype d] [Fintype C] {f : d → C}
    (hf : Function.Injective f) : Generically fun W : Matrix d C ℝ =>
      ∀ x : d → ℝ, (∀ i, x ⬝ᵥ (fun k => W k (f i)) = 0) → x = 0 := by
  classical
  refine ⟨fun W => (Matrix.of fun k i => W k (f i) : Matrix d d ℝ).det, fun W _ => ?_,
    ⟨Matrix.of fun k a => if a = f k then 1 else 0, ?_⟩, fun W hW x hx => ?_⟩
  · simp only [det_apply']
    refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul ?_
    exact Finset.analyticAt_fun_prod _ fun i _ => analyticAt_entry analyticAt_id _ _
  · have h1 : (Matrix.of fun k i => (Matrix.of fun k a => if a = f k then 1 else 0 :
        Matrix d C ℝ) k (f i) : Matrix d d ℝ) = 1 := by
      ext k i
      simp [Matrix.one_apply, hf.eq_iff, eq_comm]
    simp only [h1, det_one]
    exact one_ne_zero
  · exact eq_zero_of_vecMul_eq_zero hW (funext hx)

variable {n c : ℕ} {G H K V d : Type} [Fintype G] [Fintype H] [Fintype K] [Fintype V]
  [DecidableEq G] [DecidableEq H] [DecidableEq K] [DecidableEq V] [Fintype d] {grp : H → G}

/-- The weights of the core of `deltaCore_normed_centered`: the matrix of all columns, the taps, the
parameters of the forget gates and the gains. -/
private abbrev Wts (c : ℕ) (G : Type) {H K : Type} (V d : Type) (F : Forget H K) : Type :=
  Matrix d (Chan G H K V ⊕ H ⊕ F.C) ℝ × ((Matrix (Fin c) (Chan G H K V) ℝ × F.E) × (V → ℝ))

/-- The row `χ(s x) / s`, as a function of `s` and `x` that is analytic also at `s = 0`. -/
private noncomputable def scaledRow (χ : Normalization) (s : ℝ) (x : d → ℝ) : d → ℝ :=
  match χ with
  | .none => x
  | .rms ε => (Real.sqrt (s ^ 2 * (x ⬝ᵥ x) / (Fintype.card d : ℝ) + ε))⁻¹ • x

/-- The state whose rows are all `s x` has the normalized rows `s` times `scaledRow χ s x`. -/
private theorem map_const (χ : Normalization) (s : ℝ) (x : d → ℝ) (t : Fin n) :
    χ.map (Matrix.of fun _ : Fin n => s • x) t = s • scaledRow χ s x := by
  cases χ with
  | none => rfl
  | rms ε =>
    show (Real.sqrt (((s • x) ⬝ᵥ (s • x)) / (Fintype.card d : ℝ) + ε))⁻¹ • s • x
      = s • (Real.sqrt (s ^ 2 * (x ⬝ᵥ x) / (Fintype.card d : ℝ) + ε))⁻¹ • x
    rw [smul_comm, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, sq]

/-- `scaledRow χ s x` is a positive multiple of `x`. -/
private theorem scaledRow_eq {χ : Normalization} (hχ : χ.Pos) (s : ℝ) (x : d → ℝ) :
    ∃ m : ℝ, 0 < m ∧ scaledRow χ s x = m • x := by
  cases χ with
  | none => exact ⟨1, one_pos, (one_smul ℝ x).symm⟩
  | rms ε =>
    have hε : 0 < ε := hχ
    refine ⟨_, inv_pos.2 (Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg
      (sq_nonneg s) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)) (Nat.cast_nonneg _)) hε)),
      rfl⟩

/-- The entries of `scaledRow` are analytic. -/
private theorem analyticAt_scaledRow {χ : Normalization} (hχ : χ.Pos) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P} {s : P → ℝ} {x : P → d → ℝ}
    (hs : AnalyticAt ℝ s p) (hx : ∀ k, AnalyticAt ℝ (fun q => x q k) p) (k : d) :
    AnalyticAt ℝ (fun q => scaledRow χ (s q) (x q) k) p := by
  cases χ with
  | none => exact hx k
  | rms ε =>
    have hε : 0 < ε := hχ
    have h1 : 0 < s p ^ 2 * (x p ⬝ᵥ x p) / (Fintype.card d : ℝ) + ε :=
      add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg (sq_nonneg _)
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)) (Nat.cast_nonneg _)) hε
    have h2 : AnalyticAt ℝ (fun q => s q ^ 2 * (x q ⬝ᵥ x q) / (Fintype.card d : ℝ) + ε) p :=
      (((hs.fun_pow 2).fun_mul (Finset.analyticAt_fun_sum _ fun l _ =>
        (hx l).fun_mul (hx l))).div_const).fun_add analyticAt_const
    exact (((analyticAt_sqrt h1).comp_of_eq h2 rfl).fun_inv (Real.sqrt_pos.2 h1).ne').fun_mul (hx k)

/-- The argument of the channel `ch` at the first token, divided by `s`: the first tap times the
product of the row with the column. -/
private noncomputable def leadArg {F : Forget H K} (i₀ : Fin c) (χ : Normalization)
    (p : ℝ × (d → ℝ) × Wts c G V d F) (ch : Chan G H K V) : ℝ :=
  p.2.2.2.1.1 i₀ ch * (scaledRow χ p.1 p.2.1 ⬝ᵥ fun k => p.2.2.1 k (.inl ch))

/-- `SiLU` of the argument of the channel `ch`, divided by `s`. -/
private noncomputable def leadSilu {F : Forget H K} (i₀ : Fin c) (χ : Normalization)
    (p : ℝ × (d → ℝ) × Wts c G V d F) (ch : Chan G H K V) : ℝ :=
  leadArg i₀ χ p ch * Real.sigmoid (p.1 * leadArg i₀ χ p ch)

/-- The output of the first token, divided by `s³`. -/
private noncomputable def leadOut {F : Forget H K} (grp : H → G) (εq εk : G → ℝ) (i₀ : Fin c)
    (χ : Normalization) (p : ℝ × (d → ℝ) × Wts c G V d F) (hj : H × V) : ℝ :=
  Real.sigmoid (p.1 * (scaledRow χ p.1 p.2.1 ⬝ᵥ fun k => p.2.2.1 k (.inr (.inl hj.1))))
    * ((Real.sqrt (p.1 ^ 2 * (∑ l, leadSilu i₀ χ p (.q (grp hj.1) l) ^ 2) + εq (grp hj.1)))⁻¹
      * (Real.sqrt (p.1 ^ 2 * (∑ l, leadSilu i₀ χ p (.k (grp hj.1) l) ^ 2) + εk (grp hj.1)))⁻¹
      * ∑ l, leadSilu i₀ χ p (.q (grp hj.1) l) * leadSilu i₀ χ p (.k (grp hj.1) l))
    * leadSilu i₀ χ p (.v hj.1 hj.2)

/-- The number of the core at the first token, divided by `s³`. -/
private noncomputable def leadNum {F : Forget H K} (grp : H → G) (εq εk : G → ℝ) (ε : H → ℝ)
    (i₀ : Fin c) (χ : Normalization) (hj : H × V) (p : ℝ × (d → ℝ) × Wts c G V d F) : ℝ :=
  p.2.2.2.2 hj.2 * ((Real.sqrt ((∑ l : H × V with l.1 = hj.1,
      (p.1 ^ 3 * leadOut grp εq εk i₀ χ p l) ^ 2) /
      ((Finset.univ.filter fun l : H × V => l.1 = hj.1).card : ℝ) + ε hj.1))⁻¹
    * leadOut grp εq εk i₀ χ p hj)

/-- `s² ∑ x_l² + ε` is positive. -/
private theorem sq_sum_pos {L : Type} [Fintype L] {ε : ℝ} (hε : 0 < ε) (s : ℝ) (x : L → ℝ) :
    0 < s ^ 2 * (∑ l, x l ^ 2) + ε :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hε

omit [Fintype V] [DecidableEq V] in
/-- The first token has only its own row to read. -/
private theorem headOut_first {εq εk : ℝ} {α : Fin n → K → ℝ}
    {z : Fin n → OneHead.Slot K V → ℝ} {t : Fin n} (ht : (t : ℕ) = 0) (j : V) :
    OneHead.headOut εq εk α z t j = OneHead.tokenOut εq εk (z t) j := by
  have h1 : ∀ s : Fin n, ¬ s < t := fun s hs => by
    have := Fin.lt_def.1 hs
    omega
  simp only [OneHead.headOut, readout]
  rw [memory_succ_of_first _ _ t fun s hs => absurd hs (h1 s), writes, vecMul_smul,
    vecMul_vecMulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  rfl

omit [Fintype V] [DecidableEq K] [DecidableEq V] in
/-- The output of one token whose arguments are multiples of `s`. -/
private theorem tokenOut_scaled {εq εk s : ℝ} {z a : OneHead.Slot K V → ℝ}
    (hz : ∀ i, z i = s * a i) (j : V) : OneHead.tokenOut εq εk z j
      = s ^ 3 * (Real.sigmoid (s * a .b)
        * ((Real.sqrt (s ^ 2 * (∑ l, (a (.q l) * Real.sigmoid (s * a (.q l))) ^ 2) + εq))⁻¹
          * (Real.sqrt (s ^ 2 * (∑ l, (a (.k l) * Real.sigmoid (s * a (.k l))) ^ 2) + εk))⁻¹
          * ∑ l, a (.q l) * Real.sigmoid (s * a (.q l)) * (a (.k l) * Real.sigmoid (s * a (.k l))))
        * (a (.v j) * Real.sigmoid (s * a (.v j)))) := by
  have h1 : ∀ i, Skips.silu (z i) = s * (a i * Real.sigmoid (s * a i)) := fun i => by
    rw [silu_eq, hz, mul_assoc]
  have h2 : ∀ x y : K → ℝ, (fun l => s * x l) ⬝ᵥ (fun l => s * y l) = s ^ 2 * ∑ l, x l * y l := by
    intro x y
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  simp only [OneHead.tokenOut, unitRow, h1, smul_dotProduct, dotProduct_smul, smul_eq_mul, h2,
    ← sq, hz .b]
  ring

/-- A convolution at the first token. -/
private theorem conv_first {C : Type} (κ : Matrix (Fin c) C ℝ) (z : Matrix (Fin n) C ℝ) {t : Fin n}
    (ht : (t : ℕ) = 0) {i₀ : Fin c} (hi : (i₀ : ℕ) = 0) (j : C) :
    conv κ z t j = κ i₀ j * z t j := by
  simp only [conv, Matrix.of_apply]
  rw [Finset.sum_eq_single i₀]
  · rw [ite_eq_left (by omega)]
    exact congrArg (fun r => κ i₀ j * z r j) (Fin.ext (by simp [hi]))
  · intro i _ h
    exact ite_eq_right fun h1 => h (Fin.ext (by omega))
  · exact fun h => absurd (Finset.mem_univ _) h

omit [DecidableEq G] in
/-- **The number of the core at the first token** at the state whose rows are all `s x` is `s³`
times `leadNum`. -/
private theorem val_first {εq εk : G → ℝ} {F : Forget H K} {ε : H → ℝ} {t : Fin n}
    (ht : (t : ℕ) = 0) {i₀ : Fin c} (hi : (i₀ : ℕ) = 0) (χ : Normalization) (s : ℝ) (x : d → ℝ)
    (θ : Wts c G V d F) (hj : H × V) :
    ((deltaCore n c V grp εq εk F).normed Prod.fst ε Prod.snd).val (d := d) θ
        (χ.map (Matrix.of fun _ => s • x)) t hj
      = s ^ 3 * leadNum grp εq εk ε i₀ χ hj (s, x, θ) := by
  -- the products of the first row with the columns
  have h0 : ∀ a, (χ.map (Matrix.of fun _ : Fin n => s • x) * θ.1) t a
      = s * (scaledRow χ s x ⬝ᵥ fun k => θ.1 k a) := fun a => by
    show χ.map (Matrix.of fun _ : Fin n => s • x) t ⬝ᵥ (fun k => θ.1 k a) = _
    rw [map_const, smul_dotProduct, smul_eq_mul]
  -- the outputs without the normalization
  have h1 : ∀ hj, (deltaCore n c V grp εq εk F).p
      (χ.map (Matrix.of fun _ : Fin n => s • x) * θ.1) θ.2.1 t hj
        = s ^ 3 * leadOut grp εq εk i₀ χ (s, x, θ) hj := by
    intro hj
    refine (headOut_first (z := fun s' i => match i with
      | .q l => conv θ.2.1.1 (Matrix.of fun r ch =>
          (χ.map (Matrix.of fun _ : Fin n => s • x) * θ.1) r (.inl ch)) s' (.q (grp hj.1) l)
      | .k l => conv θ.2.1.1 (Matrix.of fun r ch =>
          (χ.map (Matrix.of fun _ : Fin n => s • x) * θ.1) r (.inl ch)) s' (.k (grp hj.1) l)
      | .v j => conv θ.2.1.1 (Matrix.of fun r ch =>
          (χ.map (Matrix.of fun _ : Fin n => s • x) * θ.1) r (.inl ch)) s' (.v hj.1 j)
      | .b => (χ.map (Matrix.of fun _ : Fin n => s • x) * θ.1) s' (.inr (.inl hj.1)))
      ht hj.2).trans ?_
    refine tokenOut_scaled (a := fun i => match i with
      | .q l => leadArg i₀ χ (s, x, θ) (.q (grp hj.1) l)
      | .k l => leadArg i₀ χ (s, x, θ) (.k (grp hj.1) l)
      | .v j => leadArg i₀ χ (s, x, θ) (.v hj.1 j)
      | .b => scaledRow χ s x ⬝ᵥ fun k => θ.1 k (.inr (.inl hj.1))) (fun i => ?_) hj.2
    cases i <;> simp only [conv_first _ _ ht hi, Matrix.of_apply, h0, leadArg]
    all_goals ring
  show θ.2.2 hj.2 * rmsGroups Prod.fst ε ((deltaCore n c V grp εq εk F).p
      (χ.map (Matrix.of fun _ : Fin n => s • x) * θ.1) θ.2.1 t) hj = _
  simp only [rmsGroups, h1, leadNum]
  ring

omit [DecidableEq G] [DecidableEq K] [DecidableEq V] in
/-- `leadNum` is analytic. -/
private theorem analyticOnNhd_leadNum {εq εk : G → ℝ} {F : Forget H K} {ε : H → ℝ}
    (hq : ∀ g, 0 < εq g) (hk : ∀ g, 0 < εk g) (hε : ∀ h, 0 < ε h) (i₀ : Fin c)
    {χ : Normalization} (hχ : χ.Pos) (hj : H × V) :
    AnalyticOnNhd ℝ (leadNum (d := d) (F := F) grp εq εk ε i₀ χ hj) Set.univ := by
  intro p _
  -- the coordinates
  have hs : AnalyticAt ℝ (fun p : ℝ × (d → ℝ) × Wts c G V d F => p.1) p := analyticAt_fst
  have h2 : AnalyticAt ℝ (fun p : ℝ × (d → ℝ) × Wts c G V d F => p.2) p := analyticAt_snd
  have hx : ∀ k, AnalyticAt ℝ (fun p : ℝ × (d → ℝ) × Wts c G V d F => p.2.1 k) p :=
    analyticAt_pi_iff.1 (analyticAt_fst.comp h2)
  have hθ : AnalyticAt ℝ (fun p : ℝ × (d → ℝ) × Wts c G V d F => p.2.2) p :=
    analyticAt_snd.comp h2
  have hW : ∀ k a, AnalyticAt ℝ (fun p : ℝ × (d → ℝ) × Wts c G V d F => p.2.2.1 k a) p :=
    analyticAt_entry (analyticAt_fst.comp hθ)
  have he : AnalyticAt ℝ (fun p : ℝ × (d → ℝ) × Wts c G V d F => p.2.2.2) p :=
    analyticAt_snd.comp hθ
  have hγ : ∀ j, AnalyticAt ℝ (fun p : ℝ × (d → ℝ) × Wts c G V d F => p.2.2.2.2 j) p :=
    analyticAt_pi_iff.1 (analyticAt_snd.comp he)
  have he1 : AnalyticAt ℝ (fun p : ℝ × (d → ℝ) × Wts c G V d F => p.2.2.2.1) p :=
    analyticAt_fst.comp he
  have hκ : ∀ i ch, AnalyticAt ℝ (fun p : ℝ × (d → ℝ) × Wts c G V d F => p.2.2.2.1.1 i ch) p :=
    analyticAt_entry (analyticAt_fst.comp he1)
  -- the products and the values of `SiLU`
  have hy : ∀ a, AnalyticAt ℝ (fun p : ℝ × (d → ℝ) × Wts c G V d F =>
      scaledRow χ p.1 p.2.1 ⬝ᵥ fun k => p.2.2.1 k a) p := fun a =>
    Finset.analyticAt_fun_sum _ fun k _ => (analyticAt_scaledRow hχ hs hx k).fun_mul (hW k a)
  have ha : ∀ ch, AnalyticAt ℝ (fun p : ℝ × (d → ℝ) × Wts c G V d F => leadArg i₀ χ p ch) p :=
    fun ch => (hκ i₀ ch).fun_mul (hy _)
  have hb : ∀ ch, AnalyticAt ℝ (fun p : ℝ × (d → ℝ) × Wts c G V d F => leadSilu i₀ χ p ch) p :=
    fun ch => (ha ch).fun_mul (analyticAt_sigmoid' (hs.fun_mul (ha ch)))
  -- the norms
  have hr : ∀ (ε : ℝ), 0 < ε → ∀ f : K → Chan G H K V, AnalyticAt ℝ
      (fun p : ℝ × (d → ℝ) × Wts c G V d F =>
        (Real.sqrt (p.1 ^ 2 * (∑ l, leadSilu i₀ χ p (f l) ^ 2) + ε))⁻¹) p := by
    intro ε hε f
    have h3 := sq_sum_pos hε p.1 fun l => leadSilu i₀ χ p (f l)
    have h4 : AnalyticAt ℝ (fun p : ℝ × (d → ℝ) × Wts c G V d F =>
        p.1 ^ 2 * (∑ l, leadSilu i₀ χ p (f l) ^ 2) + ε) p :=
      ((hs.fun_pow 2).fun_mul (Finset.analyticAt_fun_sum _ fun l _ =>
        (hb (f l)).fun_pow 2)).fun_add analyticAt_const
    exact ((analyticAt_sqrt h3).comp_of_eq h4 rfl).fun_inv (Real.sqrt_pos.2 h3).ne'
  have ho : ∀ hj, AnalyticAt ℝ (fun p : ℝ × (d → ℝ) × Wts c G V d F =>
      leadOut grp εq εk i₀ χ p hj) p := fun hj =>
    ((analyticAt_sigmoid' (hs.fun_mul (hy _))).fun_mul (((hr _ (hq _) _).fun_mul
      (hr _ (hk _) _)).fun_mul (Finset.analyticAt_fun_sum _ fun l _ =>
        (hb _).fun_mul (hb _)))).fun_mul (hb _)
  have h3 := rmsGroups_pos (Prod.fst : H × V → H) hε
    (fun l => p.1 ^ 3 * leadOut grp εq εk i₀ χ p l) hj
  have h4 : AnalyticAt ℝ (fun p : ℝ × (d → ℝ) × Wts c G V d F =>
      (∑ l : H × V with l.1 = hj.1, (p.1 ^ 3 * leadOut grp εq εk i₀ χ p l) ^ 2) /
      ((Finset.univ.filter fun l : H × V => l.1 = hj.1).card : ℝ) + ε hj.1) p :=
    ((Finset.analyticAt_fun_sum _ fun l _ =>
      ((hs.fun_pow 3).fun_mul (ho l)).fun_pow 2).div_const).fun_add analyticAt_const
  exact (hγ _).fun_mul ((((analyticAt_sqrt h3).comp_of_eq h4 rfl).fun_inv
    (Real.sqrt_pos.2 h3).ne').fun_mul (ho hj))

omit [Fintype G] [DecidableEq G] [DecidableEq K] [DecidableEq V] in
/-- `leadNum` vanishes at the rows whose product with the column of the channel is zero. -/
private theorem leadNum_eq_zero {εq εk : G → ℝ} {F : Forget H K} {ε : H → ℝ} (i₀ : Fin c)
    {χ : Normalization} (hχ : χ.Pos) (hj : H × V) (s : ℝ) {x : d → ℝ} {θ : Wts c G V d F}
    (hx : x ⬝ᵥ (fun k => θ.1 k (.inl (.v hj.1 hj.2))) = 0) :
    leadNum grp εq εk ε i₀ χ hj (s, x, θ) = 0 := by
  obtain ⟨m, -, hm⟩ := scaledRow_eq hχ s x
  have h1 : leadArg i₀ χ (s, x, θ) (.v hj.1 hj.2) = 0 := by
    simp only [leadArg, hm, smul_dotProduct, hx, smul_zero, mul_zero]
  simp only [leadNum, leadOut, leadSilu, h1, zero_mul, mul_zero]

omit [DecidableEq G] [DecidableEq K] [DecidableEq V] in
/-- **The leading part is not zero** at the row `1, …, 1`, at generic weights. -/
private theorem generically_leadNum [Nonempty K] [Nonempty d] {εq εk : G → ℝ} {F : Forget H K}
    {ε : H → ℝ} (hq : ∀ g, 0 < εq g) (hk : ∀ g, 0 < εk g) (hε : ∀ h, 0 < ε h) (i₀ : Fin c)
    {χ : Normalization} (hχ : χ.Pos) (hj : H × V) : Generically fun θ : Wts c G V d F =>
      leadNum grp εq εk ε i₀ χ hj (0, fun _ => 1, θ) ≠ 0 := by
  refine ⟨fun θ => leadNum grp εq εk ε i₀ χ hj (0, fun _ => 1, θ),
    (analyticOnNhd_leadNum hq hk hε i₀ hχ hj).comp
      (analyticOnNhd_const.prod (analyticOnNhd_const.prod analyticOnNhd_id)) (Set.mapsTo_univ _ _),
    ⟨(Matrix.of fun _ _ => 1, ((Matrix.of fun _ _ => 1, 0), fun _ => 1)), ?_⟩, fun _ h => h⟩
  -- all factors are positive if all weights are `1`
  obtain ⟨m, hm, h1⟩ := scaledRow_eq hχ 0 (fun _ : d => (1 : ℝ))
  have h2 : ∀ ch : Chan G H K V, 0 < leadSilu (F := F) (d := d) i₀ χ (0, fun _ => 1,
      (Matrix.of fun _ _ => 1, ((Matrix.of fun _ _ => 1, 0), fun _ => 1))) ch := by
    intro ch
    refine mul_pos ?_ (Real.sigmoid_pos _)
    simp only [leadArg, h1, Matrix.of_apply, one_mul]
    exact Finset.sum_pos (fun k _ => by simpa using hm) Finset.univ_nonempty
  refine (mul_pos one_pos (mul_pos (inv_pos.2 (Real.sqrt_pos.2 (rmsGroups_pos
    (Prod.fst : H × V → H) hε _ hj))) (mul_pos (mul_pos (Real.sigmoid_pos _) (mul_pos (mul_pos
      (inv_pos.2 (Real.sqrt_pos.2 (sq_sum_pos (hq _) _ _)))
      (inv_pos.2 (Real.sqrt_pos.2 (sq_sum_pos (hk _) _ _))))
      (Finset.sum_pos (fun l _ => mul_pos (h2 _) (h2 _)) Finset.univ_nonempty))) (h2 _)))).ne'

omit [DecidableEq G] in
/-- **Gated DeltaNet and Kimi Delta Attention,** with their output normalization and gains: the
constant `c` vanishes, if the values of all heads together have at least `d` channels. The forget
gates play no role at the first token. -/
theorem deltaCore_normed_centered [Nonempty K] {εq εk : G → ℝ} {F : Forget H K} {ε : H → ℝ}
    (hn : 0 < n) (hc : 0 < c) (hq : ∀ g, 0 < εq g) (hk : ∀ g, 0 < εk g) (hF : F.Analytic)
    (hε : ∀ h, 0 < ε h) (hd : Fintype.card d ≤ Fintype.card (H × V)) :
    ((deltaCore n c V grp εq εk F).normed Prod.fst ε Prod.snd).Centered d := by
  classical
  intro χ hχ
  rcases isEmpty_or_nonempty d with hd0 | hd0
  · exact Generically.of_forall fun _ c _ _ _ _ => Subsingleton.elim c 0
  let i₀ : Fin c := ⟨0, hc⟩
  let t₀ : Fin n := ⟨0, hn⟩
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hd
  -- the columns of the values span the space of the rows
  have hinj : Function.Injective fun i : d =>
      (.inl (.v (f i).1 (f i).2) : Chan G H K V ⊕ H ⊕ F.C) := fun i i' h => by
    have h1 := Sum.inl.inj h
    injection h1 with h2 h3
    exact f.injective (Prod.ext h2 h3)
  have h1 : Generically fun θ : Wts c G V d F => ∀ x : d → ℝ,
      (∀ i, x ⬝ᵥ (fun k => θ.1 k (.inl (.v (f i).1 (f i).2))) = 0) → x = 0 :=
    (generically_span hinj).comp_linearMap (E := Wts c G V d F) (ContinuousLinearMap.fst ℝ _ _)
      fun W => ⟨(W, 0), rfl⟩
  -- the leading parts are not zero
  have h2 : Generically fun θ : Wts c G V d F => ∀ hj : H × V,
      leadNum grp εq εk ε i₀ χ hj (0, fun _ => 1, θ) ≠ 0 :=
    Generically.all fun hj => generically_leadNum hq hk hε i₀ hχ hj
  have hK : ((deltaCore n c V grp εq εk F).normed Prod.fst ε Prod.snd).Analytic :=
    analytic_normed (deltaCore_analytic hq hk hF) hε
  refine Generically.mono (h1.and h2) fun θ hθ a Z θ' ϑ h => hθ.1 a fun i => ?_
  -- the leading part of the channel `f i` is constant along `a`
  have h3 := leading_const (Θ := Wts c G V d F)
    (P := fun e θ => ((deltaCore n c V grp εq εk F).normed Prod.fst ε Prod.snd).val (d := d) θ
      (χ.map (Matrix.of fun _ => e)) t₀ (f i))
    (analyticOnNhd_leadNum hq hk hε i₀ hχ (f i))
    (fun s x θ => val_first (t := t₀) rfl (i₀ := i₀) rfl χ s x θ (f i))
    (θ := θ) (θ' := θ') (c := a) (Matrix.vecMulLinear Z) (ϑ := ϑ (f i)) (fun e => by
      have h4 := hasDerivAt_coreMove hK hχ θ θ' (Matrix.of fun _ => e)
        ((Matrix.of fun _ => a) + (Matrix.of fun _ => e) * Z) t₀ (f i)
      rw [h] at h4
      exact h4) (fun _ => 1)
  -- if `a` has a product with the column that is not zero, it has a zero on the line
  by_contra ha
  let w : d → ℝ := fun k => θ.1 k (.inl (.v (f i).1 (f i).2))
  refine hθ.2 (f i) ((h3 (-(((fun _ => 1) ⬝ᵥ w) / (a ⬝ᵥ w)))).symm.trans
    (leadNum_eq_zero i₀ hχ (f i) 0 ?_))
  show ((fun _ => 1) + (-(((fun _ => 1) ⬝ᵥ w) / (a ⬝ᵥ w))) • a) ⬝ᵥ w = 0
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul, neg_mul, div_mul_cancel₀ _ ha, add_neg_cancel]

omit [DecidableEq G] [DecidableEq H] in
/-- **Mamba-2:** at some weights every number of the core is different from zero at some state with
equal rows. -/
theorem mamba2Core_const_ne_zero : ∃ θ : (mamba2Core n c K V grp).Wt d,
    ∀ i : Fin n × (H × V), ∃ x : d → ℝ,
      (mamba2Core n c K V grp).val θ (Matrix.of fun _ => x) i.1 i.2 ≠ 0 := by
  -- the matrix and the taps are `0`, the biases of the values are `1`, and `δ = 1`
  let b : Chan G H K V → ℝ := fun
    | .v _ _ => 1
    | _ => 0
  let e : Mamba2Params c G H K V := (0, b, 0, 0, fun _ => 1)
  refine ⟨((0, e) : (mamba2Core n c K V grp).Wt d), fun i => ⟨0, ?_⟩⟩
  have h0 : ∀ (z : Matrix (Fin n) (Chan G H K V) ℝ) s ch,
      conv (0 : Matrix (Fin c) (Chan G H K V) ℝ) z s ch = 0 := fun z s ch => by
    simp [conv]
  -- the arguments of the functions of the head
  let Z : Matrix (Fin n) (Chan G H K V ⊕ H) ℝ :=
    (Matrix.of fun _ => 0 : Matrix (Fin n) d ℝ) * (0 : Matrix d (Chan G H K V ⊕ H) ℝ)
  let z : Fin n → OneHead.Slot K V → ℝ := fun s a => match a with
    | .q l => conv e.1 (Matrix.of fun s ch => Z s (.inl ch)) s (.q (grp i.2.1) l) + 0
    | .k l => conv e.1 (Matrix.of fun s ch => Z s (.inl ch)) s (.k (grp i.2.1) l) + 0
    | .v j => conv e.1 (Matrix.of fun s ch => Z s (.inl ch)) s (.v i.2.1 j) + 1
    | .b => Z s (.inr i.2.1) + 0
  have h1 : (mamba2Core n c K V grp).val ((0, e) : (mamba2Core n c K V grp).Wt d)
      (Matrix.of fun _ => 0) i.1 i.2 = Mamba2Head.headOut 0 1 z i.1 i.2.2 := rfl
  -- the queries vanish, so the output is `SiLU(1)`
  have h2 : (fun l => Skips.silu (z i.1 (.q l))) = 0 := funext fun l => by
    show Skips.silu (conv 0 _ i.1 _ + 0) = 0
    rw [h0, add_zero, silu_eq, zero_mul]
  have h3 : z i.1 (.v i.2.2) = 1 := by
    show conv 0 _ i.1 _ + 1 = 1
    rw [h0, zero_add]
  rw [h1]
  simp only [Mamba2Head.headOut, readout]
  rw [h2, h3, zero_vecMul, Pi.zero_apply, zero_add, one_mul]
  exact (OneHead.silu_pos one_pos).ne'

end LinearHybrid
