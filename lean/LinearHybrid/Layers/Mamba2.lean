import LinearHybrid.Layers.Core
import LinearHybrid.Layers.Convolution
import LinearHybrid.Layers.Mamba2Head
import LinearHybrid.Memory.ChangeOfBasis
import SkipsLean.EqualRows.GenericUnits

/-!
# The memory of Mamba-2

Paper, Appendix A: "*Mamba-2* computes `q_t = SiLU((κ^Q * v W_Q)_t + b^Q)`, in the same way `k_t`
and `u_t`, and

* `S_t = α_t S_{t-1} + Δ_t k_tᵀ u_t`, `o_t = q_t S_t + δ u_t`,
* `Δ_t = softplus(v_t w^Δ + b)`, `α_t = e^{-a Δ_t}`.

[…] The heads form groups. A group shares its queries and keys."

The core ends with the outputs `o_t`. The output gates, the normalization of a group and the gains
are added in `LinearHybrid/Layers/Core.lean` (`gatedNorm`).

* `mamba2Core_analytic`, `mamba2Core_fixed`: it is analytic, and it has the maps (i) of
  Proposition 2.
* `mamba2Core_rigid`: nothing else, the part "Mamba-2" of the proof of Lemma 7.

The outputs of one head are studied in `Mamba2Head.lean`, and those of one token in
`Mamba2OneToken.lean`.
-/

namespace LinearHybrid

open Matrix HyperLatent OneHead Mamba2Head
open scoped Matrix.Norms.Elementwise

variable {n c : ℕ} {G H K V : Type} [Fintype G] [Fintype H] [Fintype K] [Fintype V] [DecidableEq G]
  [DecidableEq H] [DecidableEq K] [DecidableEq V]

/-- The parameters of the memory of Mamba-2 that do not act on the input: the taps, the biases of
the queries, keys and values, and for every head the bias `b` of `Δ` and the numbers `a` and `δ`. -/
abbrev Mamba2Params (c : ℕ) (G H K V : Type) : Type :=
  Matrix (Fin c) (Chan G H K V) ℝ × (Chan G H K V → ℝ) × (H → ℝ) × (H → ℝ) × (H → ℝ)

/-- **The memory of Mamba-2** (see the header). The columns that act on the input are those of the
queries, keys and values, and one column `w^Δ` for every head. The other parameters `e` are
`(κ, (b^Q, b^K, b^V), b, a, δ)`. -/
noncomputable def mamba2Core (n c : ℕ) (K V : Type) [Fintype K] [Fintype V] [DecidableEq K]
    [DecidableEq V] (grp : H → G) : Core (Fin n) (H × V) where
  C := Chan G H K V ⊕ H
  E := Mamba2Params c G H K V
  p Z e := Matrix.of fun t hj =>
    -- the arguments of the SiLU functions, after the convolutions and with the biases
    let z : Matrix (Fin n) (Chan G H K V) ℝ := Matrix.of fun s ch =>
      conv e.1 (Matrix.of fun s ch => Z s (.inl ch)) s ch + e.2.1 ch
    let q : Fin n → K → ℝ := fun s l => Skips.silu (z s (.q (grp hj.1) l))
    let k : Fin n → K → ℝ := fun s l => Skips.silu (z s (.k (grp hj.1) l))
    let u : Fin n → V → ℝ := fun s j => Skips.silu (z s (.v hj.1 j))
    let Δ : Fin n → ℝ := fun s => softplus (Z s (.inr hj.1) + e.2.2.1 hj.1)
    let α : Fin n → ℝ := fun s => Real.exp (-(e.2.2.2.1 hj.1 * Δ s))
    readout (fun s => α s • (1 : Matrix K K ℝ)) Δ q k u t hj.2 + e.2.2.2.2 hj.1 * u t hj.2

variable {grp : H → G}

/-! ### The core in terms of its heads -/

/-- **The arguments** of the functions of the heads at the token `t`, for the products `Z = v W` and
the other parameters `e`: those of the channels, after the convolutions, and those of `Δ`. -/
private def argOf (Z : Matrix (Fin n) (Chan G H K V ⊕ H) ℝ) (e : Mamba2Params c G H K V)
    (t : Fin n) : Chan G H K V ⊕ H → ℝ
  | .inl ch => conv e.1 (Matrix.of fun s ch => Z s (.inl ch)) t ch + e.2.1 ch
  | .inr h => Z t (.inr h) + e.2.2.1 h

/-- The motion of the arguments if `Z` and `e` move by `Z'` and `e'`. -/
private def argDot (Z Z' : Matrix (Fin n) (Chan G H K V ⊕ H) ℝ) (e e' : Mamba2Params c G H K V)
    (t : Fin n) : Chan G H K V ⊕ H → ℝ
  | .inl ch => conv e'.1 (Matrix.of fun s ch => Z s (.inl ch)) t ch
      + conv e.1 (Matrix.of fun s ch => Z' s (.inl ch)) t ch + e'.2.1 ch
  | .inr h => Z' t (.inr h) + e'.2.2.1 h

/-- The arguments that the head `h` uses. -/
private def slotCol (grp : H → G) (h : H) : Slot K V → Chan G H K V ⊕ H
  | .q l => .inl (.q (grp h) l)
  | .k l => .inl (.k (grp h) l)
  | .v j => .inl (.v h j)
  | .b => .inr h

omit [DecidableEq G] [DecidableEq H] in
/-- The core is `headOut`, head by head. -/
private theorem mamba2Core_p (Z : Matrix (Fin n) (Chan G H K V ⊕ H) ℝ) (e : Mamba2Params c G H K V)
    (t : Fin n) (hj : H × V) : (mamba2Core n c K V grp).p Z e t hj
      = headOut (e.2.2.2.1 hj.1) (e.2.2.2.2 hj.1)
        (fun s i => argOf Z e s (slotCol grp hj.1 i)) t hj.2 := rfl

/-- An entry of an analytic function is analytic. -/
private theorem analyticAt_entry {ι X E : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X → ι → E} {x : X}
    (hf : AnalyticAt ℝ f x) (i : ι) : AnalyticAt ℝ (fun x => f x i) x :=
  analyticAt_pi_iff.1 hf i

/-- The first part of an analytic function is analytic. -/
private theorem analyticAt_part₁ {X E E' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : X → E × E'} {x : X} (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun x => (f x).1) x :=
  analyticAt_fst.comp hf

/-- The second part of an analytic function is analytic. -/
private theorem analyticAt_part₂ {X E E' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : X → E × E'} {x : X} (hf : AnalyticAt ℝ f x) : AnalyticAt ℝ (fun x => (f x).2) x :=
  analyticAt_snd.comp hf

omit [DecidableEq G] [DecidableEq H] in
/-- The memory is analytic in the products `v W` and in the other parameters. -/
theorem mamba2Core_analytic : (mamba2Core n c K V grp).Analytic := by
  refine fun x _ => analyticAt_pi_iff.2 fun t => analyticAt_pi_iff.2 fun hj => ?_
  show AnalyticAt ℝ (fun x : Matrix (Fin n) (Chan G H K V ⊕ H) ℝ × Mamba2Params c G H K V =>
    headOut (x.2.2.2.2.1 hj.1) (x.2.2.2.2.2 hj.1)
      (fun s i => argOf x.1 x.2 s (slotCol grp hj.1 i)) t hj.2) x
  -- the entries of `Z` and of the other parameters
  have hZ : ∀ s a, AnalyticAt ℝ (fun x : Matrix (Fin n) (Chan G H K V ⊕ H) ℝ
      × Mamba2Params c G H K V => x.1 s a) x := fun s a =>
    analyticAt_entry (analyticAt_entry analyticAt_fst s) a
  have h1 : AnalyticAt ℝ (fun x : Matrix (Fin n) (Chan G H K V ⊕ H) ℝ
      × Mamba2Params c G H K V => x.2) x := analyticAt_snd
  have h2 := analyticAt_part₂ h1
  have h3 := analyticAt_part₂ h2
  have h4 := analyticAt_part₂ h3
  have hκ : ∀ i a, AnalyticAt ℝ (fun x : Matrix (Fin n) (Chan G H K V ⊕ H) ℝ
      × Mamba2Params c G H K V => x.2.1 i a) x := fun i a =>
    analyticAt_entry (analyticAt_entry (analyticAt_part₁ h1) i) a
  refine analyticAt_headOut (analyticAt_entry (analyticAt_part₁ h4) _)
    (analyticAt_entry (analyticAt_part₂ h4) _) (fun s i => ?_) t hj.2
  generalize slotCol grp hj.1 i = a
  rcases a with ch | h
  · refine AnalyticAt.fun_add ?_ (analyticAt_entry (analyticAt_part₁ h2) ch)
    simp only [conv, Matrix.of_apply]
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    split_ifs
    · exact (hκ i ch).fun_mul (hZ _ _)
    · exact analyticAt_const
  · exact (hZ s _).fun_add (analyticAt_entry (analyticAt_part₁ h3) h)

variable {d : Type} [Fintype d]

/-! ### The motion of the core -/

omit [Fintype G] [Fintype H] [Fintype K] [Fintype V] [DecidableEq G] [DecidableEq H] [DecidableEq K]
  [DecidableEq V] in
/-- The motion of the arguments along a line. -/
private theorem hasDerivAt_argOf (Z Z' : Matrix (Fin n) (Chan G H K V ⊕ H) ℝ)
    (e e' : Mamba2Params c G H K V) (t : Fin n) (a : Chan G H K V ⊕ H) :
    HasDerivAt (fun s : ℝ => argOf (Z + s • Z') (e + s • e') t a) (argDot Z Z' e e' t a) 0 := by
  have h1 : ∀ x y : ℝ, HasDerivAt (fun s : ℝ => x + s * y) y 0 := fun x y => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  rcases a with ch | h
  · refine HasDerivAt.fun_add (f' := conv e'.1 (Matrix.of fun s ch => Z s (.inl ch)) t ch
      + conv e.1 (Matrix.of fun s ch => Z' s (.inl ch)) t ch) ?_ (h1 _ _)
    simp only [conv, Matrix.of_apply, ← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun i _ => ?_
    split_ifs
    · refine ((h1 (e.1 i ch) (e'.1 i ch)).fun_mul (h1 (Z _ (.inl ch)) (Z' _ (.inl ch)))).congr_deriv
        ?_
      simp only [zero_mul, add_zero]
    · exact (hasDerivAt_const _ _).congr_deriv (add_zero 0).symm
  · exact (h1 (Z t (.inr h)) (Z' t (.inr h))).fun_add (h1 (e.2.2.1 h) (e'.2.2.1 h))

/-- **The arguments** of the functions at the weights `θ`, for the input `v` and the token `t`. -/
private def args (θ : (mamba2Core n c K V grp).Wt d) (v : Matrix (Fin n) d ℝ) (t : Fin n) :
    Chan G H K V ⊕ H → ℝ := argOf (v * θ.1) θ.2 t

/-- **The motion of the arguments** along the direction `η`. -/
private def dots (θ η : (mamba2Core n c K V grp).Wt d) (v : Matrix (Fin n) d ℝ) (t : Fin n) :
    Chan G H K V ⊕ H → ℝ := argDot (v * θ.1) (v * η.1) θ.2 η.2 t

omit [DecidableEq G] [DecidableEq H] in
/-- The numbers of the core at the weights `θ`. -/
private theorem mamba2Core_val (θ : (mamba2Core n c K V grp).Wt d) (v : Matrix (Fin n) d ℝ)
    (t : Fin n) (hj : H × V) : (mamba2Core n c K V grp).val θ v t hj
      = headOut (θ.2.2.2.2.1 hj.1) (θ.2.2.2.2.2 hj.1)
        (fun s i => args θ v s (slotCol grp hj.1 i)) t hj.2 := rfl

omit [DecidableEq G] [DecidableEq H] in
/-- The motion of the arguments along a direction of the weights. -/
private theorem hasDerivAt_line (θ η : (mamba2Core n c K V grp).Wt d) (v : Matrix (Fin n) d ℝ)
    (t : Fin n) (a : Chan G H K V ⊕ H) :
    HasDerivAt (fun s : ℝ => args (θ + s • η) v t a) (dots θ η v t a) 0 := by
  have hZ : ∀ s : ℝ, v * (θ + s • η).1 = v * θ.1 + s • (v * η.1) := fun s =>
    (Matrix.mul_add v θ.1 (s • η.1)).trans (congrArg _ (Matrix.mul_smul v s η.1))
  refine (hasDerivAt_argOf (v * θ.1) (v * η.1) θ.2 η.2 t a).congr_of_eventuallyEq
    (.of_forall fun s => ?_)
  exact congrArg (fun Z => argOf Z (θ.2 + s • η.2) t a) (hZ s)

omit [DecidableEq G] [DecidableEq H] [Fintype d] in
/-- The motion of the numbers `a` along a direction of the weights. -/
private theorem hasDerivAt_a (θ η : (mamba2Core n c K V grp).Wt d) (h : H) :
    HasDerivAt (fun s : ℝ => (θ + s • η).2.2.2.2.1 h) (η.2.2.2.2.1 h) 0 := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (η.2.2.2.2.1 h)).const_add (θ.2.2.2.2.1 h)
  exact h1.congr_deriv (one_mul _)

omit [DecidableEq G] [DecidableEq H] [Fintype d] in
/-- The motion of the numbers `δ` along a direction of the weights. -/
private theorem hasDerivAt_δ (θ η : (mamba2Core n c K V grp).Wt d) (h : H) :
    HasDerivAt (fun s : ℝ => (θ + s • η).2.2.2.2.2 h) (η.2.2.2.2.2 h) 0 := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (η.2.2.2.2.2 h)).const_add (θ.2.2.2.2.2 h)
  exact h1.congr_deriv (one_mul _)

/-! ### The symmetries -/

/-- The direction that scales the column of every channel by `1 + s x_ch` and its taps by
`1 - s x_ch`. Nothing else moves. -/
private noncomputable def scaleDir (θ : (mamba2Core n c K V grp).Wt d) :
    (Chan G H K V → ℝ) →ₗ[ℝ] (mamba2Core n c K V grp).Wt d where
  toFun x := (Matrix.of fun k a => match a with
      | .inl ch => x ch * θ.1 k (.inl ch)
      | .inr _ => 0,
    (Matrix.of fun i ch => -(x ch * θ.2.1 i ch), 0))
  map_add' x y := by
    refine Prod.ext (Matrix.ext fun k a => ?_) (Prod.ext (Matrix.ext fun i ch => ?_) ?_)
    · rcases a with ch | h
      · exact add_mul _ _ _
      · exact (add_zero 0).symm
    · show -((x ch + y ch) * θ.2.1 i ch) = -(x ch * θ.2.1 i ch) + -(y ch * θ.2.1 i ch)
      ring
    · exact (add_zero 0).symm
  map_smul' r x := by
    refine Prod.ext (Matrix.ext fun k a => ?_) (Prod.ext (Matrix.ext fun i ch => ?_) ?_)
    · rcases a with ch | h
      · exact mul_assoc _ _ _
      · exact (mul_zero r).symm
    · show -(r * x ch * θ.2.1 i ch) = r * -(x ch * θ.2.1 i ch)
      ring
    · exact (smul_zero r).symm

omit [DecidableEq G] [DecidableEq H] in
/-- The outputs do not move along `scaleDir`. -/
private theorem scaleDir_mem_still (θ : (mamba2Core n c K V grp).Wt d) (x : Chan G H K V → ℝ) :
    scaleDir θ x ∈ (mamba2Core n c K V grp).still θ := by
  intro v
  refine Matrix.ext fun t hj => ?_
  refine (mamba2Core_analytic.hasDerivAt_line θ (scaleDir θ x) v t hj).unique ?_
  simp only [mamba2Core_val]
  refine hasDerivAt_headOut_zero (hasDerivAt_a θ (scaleDir θ x) hj.1)
    (hasDerivAt_δ θ (scaleDir θ x) hj.1) (fun r i => ?_) t hj.2
  -- the arguments: the motions of the column and of the taps cancel
  refine (hasDerivAt_line θ (scaleDir θ x) v r _).congr_deriv ?_
  rcases slotCol grp hj.1 i with ch | h
  · have h1 : ∀ s, (v * (scaleDir θ x).1) s (.inl ch) = x ch * (v * θ.1) s (.inl ch) := by
      intro s
      show ∑ k, v s k * (x ch * θ.1 k (.inl ch)) = x ch * ∑ k, v s k * θ.1 k (.inl ch)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
    refine (add_zero _).trans ?_
    simp only [conv, Matrix.of_apply, h1, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs
    · show -(x ch * θ.2.1 i ch) * _ + θ.2.1 i ch * (x ch * _) = 0
      ring
    · exact add_zero 0
  · show ∑ k, v r k * (0 : ℝ) + 0 = 0
    rw [add_zero]
    exact Finset.sum_eq_zero fun k _ => mul_zero _

omit [DecidableEq G] [DecidableEq H] in
/-- **The symmetries of the memory:** for every channel the column against its taps, the maps (i) of
Proposition 2. -/
theorem mamba2Core_fixed [Nonempty d] :
    (mamba2Core n c K V grp).Fixed d (Fintype.card (Chan G H K V)) := by
  refine ⟨mamba2Core_analytic, ?_⟩
  obtain ⟨k₀⟩ := ‹Nonempty d›
  -- at generic weights no column of a channel is zero
  have h1 : Generically fun θ : (mamba2Core n c K V grp).Wt d =>
      ∀ ch : Chan G H K V, θ.1 k₀ (.inl ch) ≠ 0 := by
    refine Generically.all fun ch => ?_
    let l : (mamba2Core n c K V grp).Wt d →ₗ[ℝ] ℝ :=
      { toFun := fun θ => θ.1 k₀ (.inl ch)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨l, l.toContinuousLinearMap.analyticOnNhd _,
      ⟨((Matrix.of fun _ _ => 1 : Matrix d (Chan G H K V ⊕ H) ℝ), 0), one_ne_zero⟩, fun _ h => h⟩
  refine h1.mono fun θ hθ => ?_
  -- an injective linear map into the directions that do not move the outputs
  let l : (Chan G H K V → ℝ) →ₗ[ℝ] (mamba2Core n c K V grp).still θ :=
    (scaleDir θ).codRestrict _ (scaleDir_mem_still θ)
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun x hx => funext fun ch => ?_
    have h3 : scaleDir θ x = 0 := congrArg Subtype.val hx
    have h4 : x ch * θ.1 k₀ (.inl ch) = 0 :=
      congrFun (congrFun (congrArg Prod.fst h3) k₀) (.inl ch)
    exact (mul_eq_zero.1 h4).resolve_right (hθ ch)
  have h5 := LinearMap.finrank_le_finrank_of_injective hl
  rwa [Module.finrank_fintype_fun_eq_card] at h5

/-! ### Special weights

The columns of the values and of `Δ` are multiples of one unit row, those of the queries and keys of
another one, and the taps are `1, 0, …, 0`. The multiples are negative for `Δ` and positive for the
channels. The biases are `0`, and `a = δ = 1`. -/

omit [Fintype G] [Fintype H] [Fintype K] [Fintype V] [DecidableEq G] [DecidableEq H] [DecidableEq K]
  [DecidableEq V] in
/-- A convolution with at most one term that is not zero. -/
private theorem conv_eq_single {κ : Matrix (Fin c) (Chan G H K V) ℝ}
    {z : Matrix (Fin n) (Chan G H K V) ℝ} {t : Fin n} {ch : Chan G H K V} (i₀ : Fin c)
    (h₀ : (i₀ : ℕ) ≤ t) (h : ∀ i : Fin c, i ≠ i₀ → (i : ℕ) ≤ t →
      κ i ch = 0 ∨ z ⟨t - i, (Nat.sub_le _ _).trans_lt t.2⟩ ch = 0) :
    conv κ z t ch = κ i₀ ch * z ⟨t - i₀, (Nat.sub_le _ _).trans_lt t.2⟩ ch := by
  rw [conv, Matrix.of_apply, Finset.sum_eq_single i₀, ite_eq_left h₀]
  · intro i _ hi
    split_ifs with h1
    · rcases h i hi h1 with h2 | h2 <;> rw [h2]
      · exact zero_mul _
      · exact mul_zero _
    · rfl
  · exact fun h1 => absurd (Finset.mem_univ _) h1

/-- The coordinate of the input that a column of the special weights reads: `i₀` for the values and
`Δ`, `i₁` for the queries and keys. -/
private def coord (i₀ i₁ : d) : Chan G H K V ⊕ H → d
  | .inl (.q _ _) => i₁
  | .inl (.k _ _) => i₁
  | .inl (.v _ _) => i₀
  | .inr _ => i₀

/-- **The special weights,** with the numbers `r` as the entries of the columns. -/
private noncomputable def special [DecidableEq d] (n c : ℕ) (grp : H → G) (i₀ i₁ : d)
    (r : Chan G H K V ⊕ H → ℝ) : (mamba2Core n c K V grp).Wt d :=
  (Matrix.of fun k a => if k = coord i₀ i₁ a then r a else 0,
  (Matrix.of fun i _ => if (i : ℕ) = 0 then 1 else 0, 0, 0, fun _ => 1, fun _ => 1))

/-- The input with the row `x` at the token `t`, the row `y` at the first token, if this is not `t`,
and zeros elsewhere. -/
private def twoRows (t : Fin n) (y x : d → ℝ) : Matrix (Fin n) d ℝ :=
  Matrix.of fun s => if s = t then x else if (s : ℕ) = 0 then y else 0

omit [Fintype d] in
/-- The row at the token `t`. -/
private theorem twoRows_self (t : Fin n) (y x : d → ℝ) : twoRows t y x t = x := ite_eq_left rfl

omit [Fintype d] in
/-- The other rows. -/
private theorem twoRows_ne {t s : Fin n} (h : s ≠ t) (y x : d → ℝ) :
    twoRows t y x s = if (s : ℕ) = 0 then y else 0 := ite_eq_right h

omit [Fintype G] [Fintype H] [Fintype K] [Fintype V] [DecidableEq G] [DecidableEq H] [DecidableEq K]
  [DecidableEq V] in
/-- A head uses different arguments for different functions. -/
private theorem slotCol_injective (grp : H → G) (h : H) :
    Function.Injective (slotCol grp h : Slot K V → Chan G H K V ⊕ H) := by
  intro i i' hi
  cases i <;> cases i' <;> simp_all [slotCol]

omit [Fintype G] [Fintype H] [Fintype K] [Fintype V] [DecidableEq G] [DecidableEq H] [DecidableEq K]
  [DecidableEq V] in
/-- Every argument belongs to some head. -/
private theorem slotCol_surjective (hgrp : Function.Surjective grp) (a : Chan G H K V ⊕ H) :
    ∃ (h : H) (i : Slot K V), slotCol grp h i = a := by
  rcases a with (⟨g, l⟩ | ⟨g, l⟩ | ⟨h, j⟩) | h
  · obtain ⟨h, rfl⟩ := hgrp g
    exact ⟨h, .q l, rfl⟩
  · obtain ⟨h, rfl⟩ := hgrp g
    exact ⟨h, .k l, rfl⟩
  · exact ⟨h, .v j, rfl⟩
  · exact ⟨h, .b, rfl⟩

/-! ### The equation where only one token has written -/

omit [DecidableEq G] [DecidableEq H] in
/-- If the products of the arguments of a key and a value of the head `h` before the token `t` are
zero and do not move, then the equation `ȯ_tj = ϑ_tj o_tj` is the equation of one token. -/
private theorem tokenEq_of_pairs {θ η : (mamba2Core n c K V grp).Wt d} {ϑ : Fin n → H × V → ℝ}
    (hE : (η, ϑ) ∈ (mamba2Core n c K V grp).pairs θ) (v : Matrix (Fin n) d ℝ) (t : Fin n) (h : H)
    (h0 : ∀ s < t, ∀ l j,
      args θ v s (slotCol grp h (.k l)) * args θ v s (slotCol grp h (.v j)) = 0 ∧
      dots θ η v s (slotCol grp h (.k l)) * args θ v s (slotCol grp h (.v j))
        + args θ v s (slotCol grp h (.k l)) * dots θ η v s (slotCol grp h (.v j)) = 0) (j : V) :
    tokenEq (θ.2.2.2.2.2 h) (η.2.2.2.2.2 h) (fun j => ϑ t (h, j))
      (fun i => args θ v t (slotCol grp h i)) (fun i => dots θ η v t (slotCol grp h i))
      (num fun i => args θ v t (slotCol grp h i)) j = 0 := by
  have h00 : θ + (0 : ℝ) • η = θ := by rw [zero_smul, add_zero]
  -- the outputs of the head and their motion are those of one token
  have h1 := hasDerivAt_headOut_first (a := fun s => (θ + s • η).2.2.2.2.1 h)
    (δ := fun s => (θ + s • η).2.2.2.2.2 h)
    (z := fun s r i => args (θ + s • η) v r (slotCol grp h i))
    (z' := fun r i => dots θ η v r (slotCol grp h i)) (hasDerivAt_a θ η h).differentiableAt
    (fun r i => hasDerivAt_line θ η v r _) t (by simpa only [h00] using h0) j
  have h2 := h1.2 _ (mamba2Core_analytic.hasDerivAt_line θ η v t (h, j))
  have h3 : (mamba2Core n c K V grp).dot θ v η t (h, j) = ϑ t (h, j)
      * tokenOut ((θ + (0 : ℝ) • η).2.2.2.2.2 h)
        (fun i => args (θ + (0 : ℝ) • η) v t (slotCol grp h i)) j := by
    refine (hE v t (h, j)).trans ?_
    rw [← h1.1, h00]
    rfl
  rw [h3] at h2
  have h4 := tokenEq_eq_zero (hasDerivAt_δ θ η h) (ϑ := fun j => ϑ t (h, j))
    (fun i => hasDerivAt_line θ η v t (slotCol grp h i)) h2
  rwa [h00] at h4

section Special

variable [DecidableEq d] {i₀ i₁ : d} {r : Chan G H K V ⊕ H → ℝ}

omit [DecidableEq G] [DecidableEq H] in
/-- The products with the columns. -/
private theorem mul_special (v : Matrix (Fin n) d ℝ) (t : Fin n) (a : Chan G H K V ⊕ H) :
    (v * (special n c grp i₀ i₁ r).1) t a = v t (coord i₀ i₁ a) * r a := by
  show ∑ k, v t k * (if k = coord i₀ i₁ a then r a else 0) = _
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq G] [DecidableEq H] in
/-- **The arguments at the special weights:** a coordinate of the row `v_t` times a number `r_a`. -/
private theorem args_special (hc : 0 < c) (v : Matrix (Fin n) d ℝ) (t : Fin n)
    (a : Chan G H K V ⊕ H) :
    args (special n c grp i₀ i₁ r) v t a = v t (coord i₀ i₁ a) * r a := by
  rcases a with ch | h
  · refine (add_zero _).trans ?_
    refine (conv_eq_single ⟨0, hc⟩ (Nat.zero_le _) fun i hi _ => .inl ?_).trans ?_
    · exact ite_eq_right fun h => hi (Fin.ext h)
    · exact (one_mul _).trans (mul_special v t (.inl ch))
  · exact (add_zero _).trans (mul_special v t (.inr h))

omit [DecidableEq G] [DecidableEq H] in
/-- **The motion of the arguments of the channels at the special weights.** -/
private theorem dots_special (hc : 0 < c) (η : (mamba2Core n c K V grp).Wt d)
    (v : Matrix (Fin n) d ℝ) (t : Fin n) (ch : Chan G H K V) :
    dots (special n c grp i₀ i₁ r) η v t (.inl ch)
      = conv η.2.1 (Matrix.of fun s ch => v s (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H))
          * r (.inl ch)) t ch + ∑ k, v t k * η.1 k (.inl ch) + η.2.2.1 ch := by
  refine congrArg (· + η.2.2.1 ch) (congrArg₂ (· + ·) ?_ ?_)
  · refine congrArg (fun z => conv η.2.1 z t ch) (Matrix.ext fun s ch => ?_)
    exact mul_special v s (.inl ch)
  · refine (conv_eq_single ⟨0, hc⟩ (Nat.zero_le _) fun i hi _ => .inl ?_).trans ?_
    · exact ite_eq_right fun h => hi (Fin.ext h)
    · exact one_mul _

/-! ### Step 1: inputs with one row -/

omit [DecidableEq G] [DecidableEq H] in
/-- The motion of an argument at the token `t` if only this token has a row that is not zero. -/
private theorem dots_oneRow (hc : 0 < c) (η : (mamba2Core n c K V grp).Wt d) (t : Fin n)
    (x : d → ℝ) (ch : Chan G H K V) :
    dots (special n c grp i₀ i₁ r) η (twoRows t 0 x) t (.inl ch)
      = η.2.1 ⟨0, hc⟩ ch * (x (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) * r (.inl ch))
        + ∑ k, x k * η.1 k (.inl ch) + η.2.2.1 ch := by
  rw [dots_special hc, twoRows_self]
  congr 2
  refine (conv_eq_single ⟨0, hc⟩ (Nat.zero_le _) fun i hi hit => .inr ?_).trans ?_
  · have h1 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    rw [Matrix.of_apply, twoRows_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
      ite_self]
    exact zero_mul _
  · show _ * (twoRows t 0 x t _ * _) = _
    rw [twoRows_self]

omit [DecidableEq G] [DecidableEq H] in
/-- The motion of the argument of `Δ` at the token `t`. -/
private theorem dots_delta (η : (mamba2Core n c K V grp).Wt d) (t : Fin n) (y x : d → ℝ) (h : H) :
    dots (special n c grp i₀ i₁ r) η (twoRows t y x) t (.inr h)
      = ∑ k, x k * η.1 k (.inr h) + η.2.2.2.1 h := by
  show ∑ k, twoRows t y x t k * η.1 k (.inr h) + η.2.2.2.1 h = _
  rw [twoRows_self]

omit [DecidableEq G] [DecidableEq H] in
/-- **Step 1:** at the special weights, if `ȯ_tj = ϑ_tj o_tj` for all inputs, then `ϑ = 0`, the
motion of the column of a channel is opposite to that of its first tap, and the columns of `Δ`, the
biases and the numbers `δ` do not move. -/
private theorem special_stepOne [Nonempty K] [Nonempty V] (hc : 0 < c) (hn : 0 < n)
    (hgrp : Function.Surjective grp) (hr0 : ∀ ch, 0 < r (.inl ch)) (hrb : ∀ h, r (.inr h) < 0)
    (hr : LinearIndependent ℚ fun a => |r a|) {η : (mamba2Core n c K V grp).Wt d}
    {ϑ : Fin n → H × V → ℝ}
    (hE : (η, ϑ) ∈ (mamba2Core n c K V grp).pairs (special n c grp i₀ i₁ r)) :
    ϑ = 0 ∧ (∀ k ch, η.1 k (.inl ch)
        = -(η.2.1 ⟨0, hc⟩ ch * (special n c grp i₀ i₁ r).1 k (.inl ch)))
      ∧ (∀ k h, η.1 k (.inr h) = 0) ∧ η.2.2.1 = 0 ∧ η.2.2.2.1 = 0 ∧ η.2.2.2.2.2 = 0 := by
  -- the arguments and `δ` do not move
  have key : ∀ (t : Fin n) (h : H), (fun j => ϑ t (h, j)) = 0 ∧ η.2.2.2.2.2 h = 0 ∧
      ∀ (i : Slot K V) (x : d → ℝ),
        dots (special n c grp i₀ i₁ r) η (twoRows t 0 x) t (slotCol grp h i) = 0 := by
    intro t h
    refine oneToken_rigid one_ne_zero
      (z := fun i x => args (special n c grp i₀ i₁ r) (twoRows t 0 x) t (slotCol grp h i))
      (y := fun _ => 1) (r := fun i => r (slotCol grp h i))
      (r' := fun i => dots (special n c grp i₀ i₁ r) η (twoRows t 0 fun _ => 1) t (slotCol grp h i)
        - dots (special n c grp i₀ i₁ r) η (twoRows t 0 0) t (slotCol grp h i))
      (fun i x s => ?_) (fun i x s => ?_) (fun i hi => ?_) (hrb h)
      (hr.comp _ (slotCol_injective grp h)) fun x j =>
        tokenEq_of_pairs hE (twoRows t 0 x) t h (fun s hs l j => ?_) j
    · rw [args_special hc, args_special hc, twoRows_self, twoRows_self]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · generalize slotCol grp h i = b
      rcases b with ch | h
      · simp only [dots_oneRow hc, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_mul,
          mul_add, Finset.sum_add_distrib, mul_assoc, zero_mul, mul_zero, one_mul,
          Finset.sum_const_zero, ← Finset.mul_sum]
        ring
      · simp only [dots_delta, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, mul_assoc, zero_mul, Finset.sum_const_zero, ← Finset.mul_sum]
        ring
    · cases i <;> first | exact hr0 _ | exact absurd rfl hi
    · -- before the token `t` all arguments of the channels are zero
      have h1 : ∀ ch, args (special n c grp i₀ i₁ r) (twoRows t 0 x) s (.inl ch) = 0 := fun ch => by
        rw [args_special hc, twoRows_ne hs.ne, ite_self]
        exact zero_mul _
      have h2 := h1 (.k (grp h) l)
      have h3 := h1 (.v h j)
      simp only [slotCol, h2, h3, mul_zero, zero_mul, add_zero, and_self]
  -- the biases are the motions for the input zero
  have hb : ∀ ch, η.2.2.1 ch = 0 := fun ch => by
    obtain ⟨h, i, hi⟩ := slotCol_surjective hgrp (.inl ch : Chan G H K V ⊕ H)
    have h1 := (key ⟨0, hn⟩ h).2.2 i 0
    rw [hi, dots_oneRow hc] at h1
    simpa only [Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add] using h1
  have hbΔ : ∀ h, η.2.2.2.1 h = 0 := fun h => by
    have h1 := (key ⟨0, hn⟩ h).2.2 .b 0
    rw [slotCol, dots_delta] at h1
    simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] using h1
  refine ⟨funext fun t => funext fun hj => congrFun (key t hj.1).1 hj.2, fun k ch => ?_,
    fun k h => ?_, funext hb, funext hbΔ, funext fun h => (key ⟨0, hn⟩ h).2.1⟩
  · obtain ⟨h, i, hi⟩ := slotCol_surjective hgrp (.inl ch : Chan G H K V ⊕ H)
    have h1 := (key ⟨0, hn⟩ h).2.2 i (Pi.single k 1)
    rw [hi, dots_oneRow hc, hb] at h1
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h1
    show _ = -(_ * if k = coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H) then r (.inl ch) else 0)
    simp only [eq_comm (a := k)]
    linear_combination h1
  · have h1 := (key ⟨0, hn⟩ h).2.2 .b (Pi.single k 1)
    rw [slotCol, dots_delta, hbΔ] at h1
    simpa only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, add_zero] using h1

/-! ### Step 2: the other taps -/

omit [DecidableEq G] [DecidableEq H] in
/-- After step 1, only the other taps move the arguments. -/
private theorem dots_special_tail (hc : 0 < c) {η : (mamba2Core n c K V grp).Wt d}
    (h1 : ∀ k ch, η.1 k (.inl ch)
      = -(η.2.1 ⟨0, hc⟩ ch * (special n c grp i₀ i₁ r).1 k (.inl ch))) (hb : η.2.2.1 = 0)
    (v : Matrix (Fin n) d ℝ) (t : Fin n) (ch : Chan G H K V) :
    dots (special n c grp i₀ i₁ r) η v t (.inl ch)
      = conv (Matrix.of fun i ch => if (i : ℕ) = 0 then 0 else η.2.1 i ch)
        (Matrix.of fun s ch => v s (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) * r (.inl ch))
        t ch := by
  -- the motion of the column cancels the term of the first tap
  have h2 : ∑ k, v t k * η.1 k (.inl ch)
      = -(η.2.1 ⟨0, hc⟩ ch * (v t (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) * r (.inl ch))) := by
    rw [← mul_special (n := n) (c := c) (grp := grp) v t (.inl ch)]
    show _ = -(η.2.1 ⟨0, hc⟩ ch * ∑ k, v t k * (special n c grp i₀ i₁ r).1 k (.inl ch))
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [h1]; ring
  have h3 := conv_eq_single (κ := Matrix.of fun i ch => if (i : ℕ) = 0 then η.2.1 i ch else 0)
    (z := Matrix.of fun s ch => v s (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) * r (.inl ch))
    (t := t) (ch := ch) ⟨0, hc⟩ (Nat.zero_le _)
    fun i hi _ => .inl (ite_eq_right fun h => hi (Fin.ext h))
  have h4 : η.2.1 ⟨0, hc⟩ ch * (v t (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) * r (.inl ch))
      = conv (Matrix.of fun i ch => if (i : ℕ) = 0 then η.2.1 i ch else 0) (Matrix.of fun s ch =>
        v s (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) * r (.inl ch)) t ch := h3.symm
  rw [dots_special hc, hb, Pi.zero_apply, add_zero, h2, h4, ← sub_eq_add_neg, sub_eq_iff_eq_add]
  simp only [conv, Matrix.of_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

omit [DecidableEq G] [DecidableEq H] in
/-- After step 1, for an input with the row `y` at the first token and `x` at the token `t`: at the
token `s ≤ t` the tap `s` moves the arguments. -/
private theorem dots_twoRows (hc : 0 < c) {η : (mamba2Core n c K V grp).Wt d}
    (h1 : ∀ k ch, η.1 k (.inl ch)
      = -(η.2.1 ⟨0, hc⟩ ch * (special n c grp i₀ i₁ r).1 k (.inl ch))) (hb : η.2.2.1 = 0)
    {t s : Fin n} (ht : (t : ℕ) ≠ 0) (hst : s ≤ t) (hsc : (s : ℕ) < c) (y x : d → ℝ)
    (ch : Chan G H K V) : dots (special n c grp i₀ i₁ r) η (twoRows t y x) s (.inl ch)
      = (if (s : ℕ) = 0 then 0 else η.2.1 ⟨s, hsc⟩ ch)
        * (y (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) * r (.inl ch)) := by
  rw [dots_special_tail hc h1 hb]
  have hst' := Fin.le_def.1 hst
  refine (conv_eq_single (t := s) ⟨s, hsc⟩ (le_refl (s : ℕ)) fun i hi his => ?_).trans ?_
  · by_cases hi0 : (i : ℕ) = 0
    · exact .inl (ite_eq_left hi0)
    · have h2 : (i : ℕ) ≠ s := fun h => hi (Fin.ext h)
      refine .inr ?_
      have h3 : ∀ hlt, (⟨(s : ℕ) - i, hlt⟩ : Fin n) ≠ t := fun hlt h => by
        have h4 := congrArg Fin.val h
        dsimp only at h4
        omega
      rw [Matrix.of_apply, twoRows_ne (h3 _), ite_eq_right (by dsimp only; omega)]
      exact zero_mul _
  · have h5 : ∀ hlt, twoRows t y x ⟨(s : ℕ) - s, hlt⟩ = y := fun hlt =>
      (twoRows_ne (fun h => ht (by rw [← h]; exact Nat.sub_self _)) y x).trans
        (ite_eq_left (Nat.sub_self _))
    rw [Matrix.of_apply, Matrix.of_apply, h5]

omit [DecidableEq G] [DecidableEq H] in
/-- **Step 2:** at the special weights, along a direction that moves no output, the taps after the
first one do not move. -/
private theorem special_stepTwo [Nonempty K] [Nonempty V] (hc : 0 < c) (hcn : c ≤ n)
    (hgrp : Function.Surjective grp) (hi : i₀ ≠ i₁) (hr0 : ∀ ch, 0 < r (.inl ch))
    (hrb : ∀ h, r (.inr h) < 0) (hr : LinearIndependent ℚ fun a => |r a|)
    {η : (mamba2Core n c K V grp).Wt d}
    (hE : (η, 0) ∈ (mamba2Core n c K V grp).pairs (special n c grp i₀ i₁ r))
    (h1 : ∀ k ch, η.1 k (.inl ch)
      = -(η.2.1 ⟨0, hc⟩ ch * (special n c grp i₀ i₁ r).1 k (.inl ch)))
    (h2 : ∀ k h, η.1 k (.inr h) = 0) (hb : η.2.2.1 = 0) (i : Fin c) (hi0 : (i : ℕ) ≠ 0)
    (ch : Chan G H K V) : η.2.1 i ch = 0 := by
  -- the token `t = i`, and a row `y` at the first token that the values or the keys do not see
  let t : Fin n := ⟨i, i.2.trans_le hcn⟩
  have key : ∀ (y : d → ℝ), y i₀ = 0 ∨ y i₁ = 0 → ∀ (h : H) (i' : Slot K V),
      dots (special n c grp i₀ i₁ r) η (twoRows t y 0) t (slotCol grp h i') = 0 := by
    intro y hy h i'
    -- the motions do not depend on the row at the token `t`
    have hx : ∀ x a, dots (special n c grp i₀ i₁ r) η (twoRows t y x) t a
        = dots (special n c grp i₀ i₁ r) η (twoRows t y 0) t a := by
      intro x a
      rcases a with ch | h
      · rw [dots_twoRows hc h1 hb hi0 le_rfl i.2, dots_twoRows hc h1 hb hi0 le_rfl i.2]
      · simp only [dots_delta, h2, mul_zero]
    refine (oneToken_rigid one_ne_zero (ϑ := fun _ => 0) (δ' := η.2.2.2.2.2 h)
      (z := fun i x => args (special n c grp i₀ i₁ r) (twoRows t y x) t (slotCol grp h i))
      (z' := fun i x => dots (special n c grp i₀ i₁ r) η (twoRows t y x) t (slotCol grp h i))
      (y := fun _ => 1) (r := fun i => r (slotCol grp h i)) (r' := fun _ => 0)
      (fun i x s => ?_) (fun i x s => ?_) (fun i hi => ?_) (hrb h)
      (hr.comp _ (slotCol_injective grp h))
      fun x j => tokenEq_of_pairs hE (twoRows t y x) t h (fun s hs l j => ?_) j).2.2 i' 0
    · rw [args_special hc, args_special hc, twoRows_self, twoRows_self]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [hx, hx x, mul_zero, add_zero]
    · cases i <;> first | exact hr0 _ | exact absurd rfl hi
    · -- before the token `t` the values, or the keys, are zero and do not move
      have h3 : ∀ ch : Chan G H K V, y (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) = 0 →
          args (special n c grp i₀ i₁ r) (twoRows t y x) s (.inl ch) = 0 ∧
          dots (special n c grp i₀ i₁ r) η (twoRows t y x) s (.inl ch) = 0 := by
        intro ch hch
        refine ⟨?_, ?_⟩
        · rw [args_special hc, twoRows_ne hs.ne]
          split_ifs
          · rw [hch, zero_mul]
          · exact zero_mul _
        · rw [dots_twoRows hc h1 hb hi0 hs.le ((Fin.lt_def.1 hs).trans i.2), hch, zero_mul,
            mul_zero]
      rcases hy with hy | hy
      · obtain ⟨h4, h5⟩ := h3 (.v h j) hy
        simp only [slotCol, h4, h5, mul_zero, add_zero, and_self]
      · obtain ⟨h4, h5⟩ := h3 (.k (grp h) l) hy
        simp only [slotCol, h4, h5, zero_mul, add_zero, and_self]
  -- the channel `ch` sees the row `y`
  obtain ⟨h, a, ha⟩ := slotCol_surjective hgrp (.inl ch : Chan G H K V ⊕ H)
  have h3 := key (Pi.single (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) 1) (by
    rcases ch with ⟨g, l⟩ | ⟨g, l⟩ | ⟨h, j⟩
    · exact .inl (Pi.single_eq_of_ne hi _)
    · exact .inl (Pi.single_eq_of_ne hi _)
    · exact .inr (Pi.single_eq_of_ne hi.symm _)) h a
  rw [ha, dots_twoRows hc h1 hb hi0 le_rfl i.2, Pi.single_eq_same, one_mul, ite_eq_right hi0] at h3
  exact (mul_eq_zero.1 h3).resolve_right (hr0 _).ne'

/-! ### Step 3: the numbers `a` -/

omit [DecidableEq G] [DecidableEq H] in
/-- **Step 3:** at the special weights, along a direction that moves no output, the numbers `a` do
not move. -/
private theorem special_stepThree [Nonempty K] [Nonempty V] (hc : 0 < c) (hn : 2 ≤ n)
    (hr0 : ∀ ch, 0 < r (.inl ch)) {η : (mamba2Core n c K V grp).Wt d}
    (hE : (η, 0) ∈ (mamba2Core n c K V grp).pairs (special n c grp i₀ i₁ r))
    (h1 : ∀ k ch, η.1 k (.inl ch)
      = -(η.2.1 ⟨0, hc⟩ ch * (special n c grp i₀ i₁ r).1 k (.inl ch)))
    (h2 : ∀ k h, η.1 k (.inr h) = 0) (hb : η.2.2.1 = 0) (hbΔ : η.2.2.2.1 = 0)
    (hδ : η.2.2.2.2.2 = 0) (h3 : ∀ (i : Fin c), (i : ℕ) ≠ 0 → ∀ ch, η.2.1 i ch = 0) (h : H) :
    η.2.2.2.2.1 h = 0 := by
  have h00 : special n c grp i₀ i₁ r + (0 : ℝ) • η = special n c grp i₀ i₁ r := by
    rw [zero_smul, add_zero]
  -- no argument moves
  have h4 : ∀ v t a, dots (special n c grp i₀ i₁ r) η v t a = 0 := by
    intro v t a
    rcases a with ch | h
    · rw [dots_special_tail hc h1 hb, conv, Matrix.of_apply]
      refine Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun _ => ?_
      rw [Matrix.of_apply]
      split_ifs with hi0
      · exact zero_mul _
      · rw [h3 i hi0, zero_mul]
    · show ∑ k, v t k * η.1 k (.inr h) + η.2.2.2.1 h = 0
      simp only [h2, hbΔ, mul_zero, Finset.sum_const_zero, Pi.zero_apply, add_zero]
  obtain ⟨j⟩ := ‹Nonempty V›
  -- the rows `(1, …, 1)` at the first two tokens
  let v : Matrix (Fin n) d ℝ := Matrix.of fun _ _ => 1
  obtain ⟨m, hm, h5⟩ := hasDerivAt_headOut_second
    (a := fun s => (special n c grp i₀ i₁ r + s • η).2.2.2.2.1 h)
    (δ := fun s => (special n c grp i₀ i₁ r + s • η).2.2.2.2.2 h)
    (z := fun s t i => args (special n c grp i₀ i₁ r + s • η) v t (slotCol grp h i))
    (t₀ := ⟨0, by omega⟩) (t₁ := ⟨1, by omega⟩) rfl rfl (hasDerivAt_a _ η h)
    ((hasDerivAt_δ _ η h).congr_deriv (congrFun hδ h))
    (fun t i => (hasDerivAt_line _ η v t _).congr_deriv (h4 _ _ _)) (fun t _ i hi => by
      rw [h00, args_special hc]
      refine (one_mul (r _)).symm ▸ ?_
      cases i <;> first | exact hr0 _ | exact absurd rfl hi) j
  have h6 := mamba2Core_analytic.hasDerivAt_line (special n c grp i₀ i₁ r) η v ⟨1, by omega⟩ (h, j)
  rw [hE v] at h6
  have h7 : η.2.2.2.2.1 h * m = 0 := (h5.unique h6).trans (zero_mul _)
  exact (mul_eq_zero.1 h7).resolve_right hm.ne

omit [DecidableEq G] [DecidableEq H] in
/-- At the special weights no output vanishes for all inputs. -/
private theorem special_val_ne (hc : 0 < c) (hr0 : ∀ ch, 0 < r (.inl ch)) (t : Fin n) (hj : H × V) :
    ∃ v, (mamba2Core n c K V grp).val (special n c grp i₀ i₁ r) v t hj ≠ 0 := by
  -- the row `(1, …, 1)` at the token `t`
  refine ⟨twoRows t 0 fun _ => 1, ?_⟩
  have h1 := (hasDerivAt_headOut_first (a := fun _ => 1) (δ := fun _ => 1)
    (z := fun _ s i => args (special n c grp i₀ i₁ r) (twoRows t 0 fun _ => 1) s
      (slotCol grp hj.1 i)) (z' := 0) (differentiableAt_const _)
    (fun _ _ => hasDerivAt_const _ _) t (fun s hs l j => ?_) hj.2).1
  · refine (h1.trans_ne (tokenOut_pos one_pos (fun i hi => ?_) _).ne')
    rw [args_special hc, twoRows_self, one_mul]
    cases i <;> first | exact hr0 _ | exact absurd rfl hi
  · have h2 : args (special n c grp i₀ i₁ r) (twoRows t 0 fun _ => 1) s
        (slotCol grp hj.1 (.k l)) = 0 := by
      rw [args_special hc, twoRows_ne hs.ne, ite_self]
      exact zero_mul _
    simp only [h2, Pi.zero_apply, zero_mul, add_zero, and_self]

end Special

/-! ### Conclusion -/

/-- Positive real numbers that are linearly independent over `ℚ`. -/
private theorem exists_pos_independent (A : Type) [Fintype A] :
    ∃ r : A → ℝ, (∀ a, 0 < r a) ∧ LinearIndependent ℚ r := by
  have hop : IsOpen {c : Unit → A → ℝ | ∀ j, 0 < c () j} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const
      ((continuous_apply j).comp (continuous_apply ()))
  obtain ⟨c, hc, hpos⟩ := (MeasureTheory.Measure.dense_of_ae
    (Skips.ae_linearIndependent_columns (d := Unit) (hid := A) (by simp))).exists_mem_open hop
    ⟨fun _ _ => 1, fun _ => one_pos⟩
  let l : (Unit → ℝ) →ₗ[ℚ] ℝ := LinearMap.proj ()
  exact ⟨fun j => c () j, hpos, LinearIndependent.map' hc l
    (LinearMap.ker_eq_bot.2 fun x y h => funext fun _ => h)⟩

omit [DecidableEq G] [DecidableEq H] in
/-- **The memory has no other symmetries:** at some weights the pairs with `ȯ_tj = ϑ_tj o_tj` form a
space of dimension at most `n_c`. -/
theorem mamba2Core_rigid [Nonempty K] [Nonempty V] (hd : 2 ≤ Fintype.card d) (hc : 0 < c)
    (hcn : c ≤ n) (hn : 2 ≤ n) (hgrp : Function.Surjective grp) :
    (mamba2Core n c K V grp).Rigid d (Fintype.card (Chan G H K V)) := by
  classical
  obtain ⟨i₀, i₁, hi⟩ := Fintype.one_lt_card_iff.1 hd
  -- the entries of the columns: positive for the channels, negative for `Δ`
  obtain ⟨ρ, hρ0, hρ⟩ := exists_pos_independent (Chan G H K V ⊕ H)
  obtain ⟨r, hr0, hrb, hr⟩ : ∃ r : Chan G H K V ⊕ H → ℝ, (∀ ch, 0 < r (.inl ch)) ∧
      (∀ h, r (.inr h) < 0) ∧ LinearIndependent ℚ fun a => |r a| := by
    refine ⟨Sum.elim (fun ch => ρ (.inl ch)) fun h => -ρ (.inr h), fun ch => hρ0 _,
      fun h => neg_neg_of_pos (hρ0 _), ?_⟩
    convert hρ using 2 with a
    rcases a with ch | h
    · exact abs_of_pos (hρ0 _)
    · exact (abs_neg _).trans (abs_of_pos (hρ0 _))
  refine ⟨special n c grp i₀ i₁ r, ?_, special_val_ne hc hr0⟩
  -- a pair is determined by the motions of the first taps
  let l : (mamba2Core n c K V grp).pairs (special n c grp i₀ i₁ r) →ₗ[ℝ] Chan G H K V → ℝ :=
    { toFun := fun x => x.1.1.2.1 ⟨0, hc⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun x hx => Subtype.ext ?_
    obtain ⟨⟨η, ϑ⟩, hE⟩ := x
    obtain ⟨rfl, h1, h2, hb, hbΔ, hδ⟩ := special_stepOne hc (hc.trans_le hcn) hgrp hr0 hrb hr hE
    have h3 := special_stepTwo hc hcn hgrp hi hr0 hrb hr hE h1 h2 hb
    have ha := special_stepThree hc hn hr0 hE h1 h2 hb hbΔ hδ h3
    have h4 : ∀ ch, η.2.1 ⟨0, hc⟩ ch = 0 := congrFun hx
    refine Prod.ext (Prod.ext (Matrix.ext fun k b => ?_) (Prod.ext (Matrix.ext fun i ch => ?_)
      (Prod.ext hb (Prod.ext hbΔ (Prod.ext (funext ha) hδ))))) rfl
    · rcases b with ch | h
      · refine (h1 k ch).trans ?_
        rw [h4, zero_mul, neg_zero]
        rfl
      · exact h2 k h
    · by_cases hi0 : (i : ℕ) = 0
      · rw [show i = ⟨0, hc⟩ from Fin.ext hi0]
        exact h4 ch
      · exact h3 i hi0 ch
  have h6 := LinearMap.finrank_le_finrank_of_injective hl
  rwa [Module.finrank_fintype_fun_eq_card] at h6

end LinearHybrid
