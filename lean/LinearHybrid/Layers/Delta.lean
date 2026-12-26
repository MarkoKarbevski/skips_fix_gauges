import LinearHybrid.Layers.Core
import LinearHybrid.Layers.Convolution
import LinearHybrid.Layers.Forget
import LinearHybrid.Layers.DeltaHead
import LinearHybrid.Memory.ChangeOfBasis
import SkipsLean.EqualRows.GenericUnits

/-!
# The memory of Gated DeltaNet and Kimi Delta Attention

Paper, Appendix A, Gated DeltaNet:

* `q_t = ν(SiLU((κ^Q * v W_Q)_t))`, `k_t = ν(SiLU((κ^K * v W_K)_t))`, `u_t = SiLU((κ^V * v W_V)_t)`,
* `S_t = α_t (I - β_t k_tᵀ k_t) S_{t-1} + β_t k_tᵀ u_t`, `o_t = q_t S_t`,
* `β_t = σ(v_t w^β)`, `α_t = exp(-a softplus(v_t w^α + b))`.

Kimi Delta Attention has the same `q_t`, `k_t`, `u_t` and `β_t`, and

* `S_t = (I - β_t k_tᵀ k_t) Diag(α_t) S_{t-1} + β_t k_tᵀ u_t`,

with one forget gate for every channel. If the entries of `α_t` are equal, the two updates are the
same, so there is one definition here, `deltaCore`, for general forget gates `F` (`Forget`).
"Several heads may share their queries and keys, as in the Qwen models": the heads `H` form the
groups `G`.

The core ends with the outputs `o_t` of the memory. The output normalization, the gains and the
output gates are added in `LinearHybrid/Layers/Core.lean` (`Core.normed`, `gated`).

* `deltaCore_analytic`: it is analytic.
* `deltaCore_fixed`: the maps (i) of Proposition 2, and the symmetries of the forget gates.
* `deltaCore_normRigid`: nothing else, the part "Gated DeltaNet and Kimi Delta Attention" of the
  proof of Lemma 7.

The outputs of one head are studied in `DeltaHead.lean`, and those of one token in
`DeltaOneToken.lean`.
-/

namespace LinearHybrid

open Matrix HyperLatent OneHead
open scoped Matrix.Norms.Elementwise

variable {n c : ℕ} {G H K V : Type} [Fintype G] [Fintype H] [Fintype K] [Fintype V] [DecidableEq G]
  [DecidableEq H] [DecidableEq K] [DecidableEq V]

/-- **The transition** `(I - β kᵀ k) Diag(α)` with one forget gate for every channel. For equal
gates it is `α (I - β kᵀ k)`, the transition of Gated DeltaNet. -/
theorem deltaRule_mul_diagonal_const (β α : ℝ) (k : K → ℝ) :
    deltaRule β k * diagonal (fun _ => α) = α • deltaRule β k := by
  rw [show diagonal (fun _ : K => α) = α • (1 : Matrix K K ℝ) from (smul_one_eq_diagonal α).symm,
    Matrix.mul_smul, Matrix.mul_one]

/-- **The memory of Gated DeltaNet and Kimi Delta Attention** (see the header). The columns that act
on the input are those of the queries, keys and values, one column `w^β` for every head, and those
of the forget gates. The other parameters are the taps of the convolutions, `κ i` for the tap `i`,
and those of the forget gates. `εq` and `εk` are the constants of the normalizations `ν` of the
queries and keys. The output channels are the pairs of a head and a channel of its values. -/
noncomputable def deltaCore (n c : ℕ) (V : Type) [Fintype V] [DecidableEq V] (grp : H → G)
    (εq εk : G → ℝ) (F : Forget H K) : Core (Fin n) (H × V) where
  C := Chan G H K V ⊕ H ⊕ F.C
  E := Matrix (Fin c) (Chan G H K V) ℝ × F.E
  p Z e := Matrix.of fun t hj =>
    -- the arguments of the SiLU functions, after the convolutions
    let z : Matrix (Fin n) (Chan G H K V) ℝ := conv e.1 (Matrix.of fun s ch => Z s (.inl ch))
    let q : Fin n → K → ℝ := fun s => unitRow (εq (grp hj.1)) fun l =>
      Skips.silu (z s (.q (grp hj.1) l))
    let k : Fin n → K → ℝ := fun s => unitRow (εk (grp hj.1)) fun l =>
      Skips.silu (z s (.k (grp hj.1) l))
    let u : Fin n → V → ℝ := fun s j => Skips.silu (z s (.v hj.1 j))
    let β : Fin n → ℝ := fun s => Real.sigmoid (Z s (.inr (.inl hj.1)))
    let α : Fin n → K → ℝ := fun s => F.α (fun i => Z s (.inr (.inr i))) e.2 hj.1
    readout (fun s => deltaRule (β s) (k s) * diagonal (α s)) β q k u t hj.2

variable {grp : H → G} {εq εk : G → ℝ} {F : Forget H K}

/-! ### The core in terms of its heads -/

/-- **The arguments** of the functions of the heads at the token `t`, for the products `Z = v W` and
the taps `κ`: those of the channels, after the convolutions, and those of the write gates. -/
private def argOf {A : Type} (Z : Matrix (Fin n) (Chan G H K V ⊕ H ⊕ A) ℝ)
    (κ : Matrix (Fin c) (Chan G H K V) ℝ) (t : Fin n) : Chan G H K V ⊕ H → ℝ
  | .inl ch => conv κ (Matrix.of fun s ch => Z s (.inl ch)) t ch
  | .inr h => Z t (.inr (.inl h))

/-- The motion of the arguments if `Z` and `κ` move by `Z'` and `κ'`. -/
private def argDot {A : Type} (Z Z' : Matrix (Fin n) (Chan G H K V ⊕ H ⊕ A) ℝ)
    (κ κ' : Matrix (Fin c) (Chan G H K V) ℝ) (t : Fin n) : Chan G H K V ⊕ H → ℝ
  | .inl ch => conv κ' (Matrix.of fun s ch => Z s (.inl ch)) t ch
      + conv κ (Matrix.of fun s ch => Z' s (.inl ch)) t ch
  | .inr h => Z' t (.inr (.inl h))

/-- The arguments that the head `h` uses. -/
private def slotCol (grp : H → G) (h : H) : Slot K V → Chan G H K V ⊕ H
  | .q l => .inl (.q (grp h) l)
  | .k l => .inl (.k (grp h) l)
  | .v j => .inl (.v h j)
  | .b => .inr h

omit [DecidableEq G] [DecidableEq H] in
/-- The core is `headOut`, head by head. -/
private theorem deltaCore_p (Z : Matrix (Fin n) (Chan G H K V ⊕ H ⊕ F.C) ℝ)
    (e : Matrix (Fin c) (Chan G H K V) ℝ × F.E) (t : Fin n) (hj : H × V) :
    (deltaCore n c V grp εq εk F).p Z e t hj = headOut (εq (grp hj.1)) (εk (grp hj.1))
      (fun s => F.α (fun i => Z s (.inr (.inr i))) e.2 hj.1)
      (fun s i => argOf Z e.1 s (slotCol grp hj.1 i)) t hj.2 := rfl

omit [DecidableEq G] [DecidableEq H] in
/-- The memory is analytic in the products `v W` and in the other parameters. -/
theorem deltaCore_analytic (hq : ∀ g, 0 < εq g) (hk : ∀ g, 0 < εk g) (hF : F.Analytic) :
    (deltaCore n c V grp εq εk F).Analytic := by
  refine fun x _ => analyticAt_pi_iff.2 fun t => analyticAt_pi_iff.2 fun hj => ?_
  show AnalyticAt ℝ (fun x : Matrix (Fin n) (Chan G H K V ⊕ H ⊕ F.C) ℝ
    × (Matrix (Fin c) (Chan G H K V) ℝ × F.E) => headOut (εq (grp hj.1)) (εk (grp hj.1))
      (fun s => F.α (fun i => x.1 s (.inr (.inr i))) x.2.2 hj.1)
      (fun s i => argOf x.1 x.2.1 s (slotCol grp hj.1 i)) t hj.2) x
  -- the entries of `Z` and of the taps
  have hZ : ∀ s a, AnalyticAt ℝ (fun x : Matrix (Fin n) (Chan G H K V ⊕ H ⊕ F.C) ℝ
      × (Matrix (Fin c) (Chan G H K V) ℝ × F.E) => x.1 s a) x := fun s a =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Chan G H K V ⊕ H ⊕ F.C => ℝ) a).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Chan G H K V ⊕ H ⊕ F.C → ℝ) s).comp
        (ContinuousLinearMap.fst ℝ (Matrix (Fin n) (Chan G H K V ⊕ H ⊕ F.C) ℝ)
          (Matrix (Fin c) (Chan G H K V) ℝ × F.E)))).analyticAt x
  have hκ : ∀ i a, AnalyticAt ℝ (fun x : Matrix (Fin n) (Chan G H K V ⊕ H ⊕ F.C) ℝ
      × (Matrix (Fin c) (Chan G H K V) ℝ × F.E) => x.2.1 i a) x := fun i a =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Chan G H K V => ℝ) a).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c => Chan G H K V → ℝ) i).comp
        ((ContinuousLinearMap.fst ℝ (Matrix (Fin c) (Chan G H K V) ℝ) F.E).comp
          (ContinuousLinearMap.snd ℝ (Matrix (Fin n) (Chan G H K V ⊕ H ⊕ F.C) ℝ)
            (Matrix (Fin c) (Chan G H K V) ℝ × F.E))))).analyticAt x
  refine analyticAt_headOut (hq _) (hk _) (fun s l => ?_) (fun s i => ?_) t hj.2
  · -- the forget gates
    have h1 : AnalyticAt ℝ (fun x : Matrix (Fin n) (Chan G H K V ⊕ H ⊕ F.C) ℝ
        × (Matrix (Fin c) (Chan G H K V) ℝ × F.E) =>
          (((fun i => x.1 s (.inr (.inr i))), x.2.2) : (F.C → ℝ) × F.E)) x :=
      (analyticAt_pi_iff.2 fun i => hZ s _).prod
        (((ContinuousLinearMap.snd ℝ (Matrix (Fin c) (Chan G H K V) ℝ) F.E).comp
          (ContinuousLinearMap.snd ℝ (Matrix (Fin n) (Chan G H K V ⊕ H ⊕ F.C) ℝ)
            (Matrix (Fin c) (Chan G H K V) ℝ × F.E))).analyticAt x)
    exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ((hF _ (Set.mem_univ _)).comp_of_eq h1 rfl) _) l
  · -- the arguments
    generalize slotCol grp hj.1 i = a
    rcases a with ch | h
    · simp only [argOf, conv, Matrix.of_apply]
      refine Finset.analyticAt_fun_sum _ fun i _ => ?_
      split_ifs
      · exact (hκ i ch).fun_mul (hZ _ _)
      · exact analyticAt_const
    · exact hZ s _

variable {d : Type} [Fintype d]

/-! ### The motion of the core -/

omit [DecidableEq G] [DecidableEq H] [DecidableEq K] [DecidableEq V] [Fintype G] [Fintype H]
  [Fintype K] [Fintype V] in
/-- The motion of the arguments. -/
private theorem hasDerivAt_argOf {A : Type} {Z : ℝ → Matrix (Fin n) (Chan G H K V ⊕ H ⊕ A) ℝ}
    {Z' : Matrix (Fin n) (Chan G H K V ⊕ H ⊕ A) ℝ} {κ : ℝ → Matrix (Fin c) (Chan G H K V) ℝ}
    {κ' : Matrix (Fin c) (Chan G H K V) ℝ} (hZ : ∀ t a, HasDerivAt (fun s => Z s t a) (Z' t a) 0)
    (hκ : ∀ i ch, HasDerivAt (fun s => κ s i ch) (κ' i ch) 0) (t : Fin n) (a : Chan G H K V ⊕ H) :
    HasDerivAt (fun s => argOf (Z s) (κ s) t a) (argDot (Z 0) Z' (κ 0) κ' t a) 0 := by
  rcases a with ch | h
  · have h1 : argDot (Z 0) Z' (κ 0) κ' t (.inl ch) = ∑ i : Fin c, if (i : ℕ) ≤ t then
        κ' i ch * Z 0 ⟨t - i, (Nat.sub_le _ _).trans_lt t.2⟩ (.inl ch)
          + κ 0 i ch * Z' ⟨t - i, (Nat.sub_le _ _).trans_lt t.2⟩ (.inl ch) else 0 := by
      simp only [argDot, conv, Matrix.of_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [h1]
    simp only [argOf, conv, Matrix.of_apply]
    refine HasDerivAt.fun_sum fun i _ => ?_
    split_ifs
    · exact (hκ i ch).fun_mul (hZ _ _)
    · exact hasDerivAt_const _ _
  · exact hZ t _

/-- The weights of the forget gates, as a linear map of the weights of the core. -/
private noncomputable def forgetPart (n c : ℕ) (grp : H → G) (εq εk : G → ℝ) (F : Forget H K)
    (d : Type) [Fintype d] : (deltaCore n c V grp εq εk F).Wt d →ₗ[ℝ] F.Wt d where
  toFun θ := (Matrix.of fun k a => θ.1 k (.inr (.inr a)), θ.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The arguments** of the functions at the weights `θ`, for the input `v` and the token `t`. -/
private def args (θ : (deltaCore n c V grp εq εk F).Wt d) (v : Matrix (Fin n) d ℝ) (t : Fin n) :
    Chan G H K V ⊕ H → ℝ := argOf (v * θ.1) θ.2.1 t

/-- **The motion of the arguments** along the direction `η`. -/
private def dots (θ η : (deltaCore n c V grp εq εk F).Wt d) (v : Matrix (Fin n) d ℝ) (t : Fin n) :
    Chan G H K V ⊕ H → ℝ := argDot (v * θ.1) (v * η.1) θ.2.1 η.2.1 t

omit [DecidableEq G] [DecidableEq H] in
/-- The numbers of the core at the weights `θ`. -/
private theorem deltaCore_val (θ : (deltaCore n c V grp εq εk F).Wt d) (v : Matrix (Fin n) d ℝ)
    (t : Fin n) (hj : H × V) : (deltaCore n c V grp εq εk F).val θ v t hj
      = headOut (εq (grp hj.1)) (εk (grp hj.1))
        (fun s => F.val (forgetPart n c grp εq εk F d θ) (v s) hj.1)
        (fun s i => args θ v s (slotCol grp hj.1 i)) t hj.2 := rfl

omit [DecidableEq G] [DecidableEq H] in
/-- The motion of the arguments along a direction of the weights. -/
private theorem hasDerivAt_line (θ η : (deltaCore n c V grp εq εk F).Wt d) (v : Matrix (Fin n) d ℝ)
    (t : Fin n) (a : Chan G H K V ⊕ H) :
    HasDerivAt (fun s : ℝ => args (θ + s • η) v t a)
      (dots θ η v t a) 0 := by
  have h1 : ∀ x y : ℝ, HasDerivAt (fun s : ℝ => x + s * y) y 0 := fun x y => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  have hZ : ∀ s : ℝ, v * (θ + s • η).1 = v * θ.1 + s • (v * η.1) := fun s =>
    (Matrix.mul_add v θ.1 (s • η.1)).trans (congrArg _ (Matrix.mul_smul v s η.1))
  have h2 : HasDerivAt (fun s : ℝ => args (θ + s • η) v t a) (dots (θ + (0 : ℝ) • η) η v t a) 0 :=
    hasDerivAt_argOf (fun t a => by simp only [hZ]; exact h1 _ _) (fun i ch => h1 _ _) t a
  rwa [show θ + (0 : ℝ) • η = θ by rw [zero_smul, add_zero]] at h2

/-! ### The symmetries -/

/-- The direction that scales the column of every channel by `1 + s x_ch` and its taps by
`1 - s x_ch`, and that moves the forget gates by `φ'`. -/
private noncomputable def scaleDir (θ : (deltaCore n c V grp εq εk F).Wt d) :
    (Chan G H K V → ℝ) × F.Wt d →ₗ[ℝ] (deltaCore n c V grp εq εk F).Wt d where
  toFun x := (Matrix.of fun k a => match a with
      | .inl ch => x.1 ch * θ.1 k (.inl ch)
      | .inr (.inl _) => 0
      | .inr (.inr a) => x.2.1 k a,
    (Matrix.of fun i ch => -(x.1 ch * θ.2.1 i ch), x.2.2))
  map_add' x y := by
    refine Prod.ext (Matrix.ext fun k a => ?_) (Prod.ext (Matrix.ext fun i ch => ?_) rfl)
    · rcases a with ch | h | a
      · exact add_mul _ _ _
      · exact (add_zero 0).symm
      · rfl
    · show -((x.1 ch + y.1 ch) * θ.2.1 i ch) = -(x.1 ch * θ.2.1 i ch) + -(y.1 ch * θ.2.1 i ch)
      ring
  map_smul' r x := by
    refine Prod.ext (Matrix.ext fun k a => ?_) (Prod.ext (Matrix.ext fun i ch => ?_) rfl)
    · rcases a with ch | h | a
      · exact mul_assoc _ _ _
      · exact (mul_zero r).symm
      · rfl
    · show -(r * x.1 ch * θ.2.1 i ch) = r * -(x.1 ch * θ.2.1 i ch)
      ring

omit [DecidableEq G] [DecidableEq H] in
/-- The outputs do not move along `scaleDir`, if the forget gates do not move along `φ'`. -/
private theorem scaleDir_mem_still (hq : ∀ g, 0 < εq g) (hk : ∀ g, 0 < εk g) (hF : F.Analytic)
    (θ : (deltaCore n c V grp εq εk F).Wt d) (x : Chan G H K V → ℝ) {φ' : F.Wt d}
    (hφ : φ' ∈ F.still (forgetPart n c grp εq εk F d θ)) :
    scaleDir θ (x, φ') ∈ (deltaCore n c V grp εq εk F).still θ := by
  intro v
  refine Matrix.ext fun t hj => ?_
  refine ((deltaCore_analytic hq hk hF).hasDerivAt_line θ (scaleDir θ (x, φ')) v t hj).unique ?_
  simp only [deltaCore_val]
  refine hasDerivAt_headOut_zero (hq _) (hk _) (fun r l => ?_) (fun r i => ?_) t hj.2
  · -- the forget gates
    have h1 := hF.hasDerivAt_line (forgetPart n c grp εq εk F d θ) φ' (v r) hj.1 l
    rw [hφ (v r)] at h1
    exact h1
  · -- the arguments: the motions of the column and of the taps cancel
    refine (hasDerivAt_line θ (scaleDir θ (x, φ')) v r _).congr_deriv ?_
    rcases slotCol grp hj.1 i with ch | h
    · have h1 : ∀ s, (v * (scaleDir θ (x, φ')).1) s (.inl ch) = x ch * (v * θ.1) s (.inl ch) := by
        intro s
        show ∑ k, v s k * (x ch * θ.1 k (.inl ch)) = x ch * ∑ k, v s k * θ.1 k (.inl ch)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
      simp only [dots, argDot, conv, Matrix.of_apply, h1, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs
      · show -(x ch * θ.2.1 i ch) * _ + θ.2.1 i ch * (x ch * _) = 0
        ring
      · exact add_zero 0
    · show ∑ k, v r k * (0 : ℝ) = 0
      exact Finset.sum_eq_zero fun k _ => mul_zero _

omit [DecidableEq G] [DecidableEq H] in
/-- **The symmetries of the memory:** for every channel the column against its taps, the maps (i) of
Proposition 2, and the symmetries of the forget gates. -/
theorem deltaCore_fixed [Nonempty d] (hq : ∀ g, 0 < εq g) (hk : ∀ g, 0 < εk g) {s : ℕ}
    (hF : F.Symmetric d s) :
    (deltaCore n c V grp εq εk F).Fixed d (Fintype.card (Chan G H K V) + s) := by
  refine ⟨deltaCore_analytic hq hk hF.analytic, ?_⟩
  obtain ⟨k₀⟩ := ‹Nonempty d›
  -- at generic weights no column of a channel is zero
  have h1 : Generically fun θ : (deltaCore n c V grp εq εk F).Wt d =>
      ∀ ch : Chan G H K V, θ.1 k₀ (.inl ch) ≠ 0 := by
    refine Generically.all fun ch => ?_
    let l : (deltaCore n c V grp εq εk F).Wt d →ₗ[ℝ] ℝ :=
      { toFun := fun θ => θ.1 k₀ (.inl ch)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨l, l.toContinuousLinearMap.analyticOnNhd _,
      ⟨((Matrix.of fun _ _ => 1 : Matrix d (Chan G H K V ⊕ H ⊕ F.C) ℝ), 0), one_ne_zero⟩,
      fun _ h => h⟩
  have h2 : Generically fun θ : (deltaCore n c V grp εq εk F).Wt d =>
      s ≤ Module.finrank ℝ (F.still (forgetPart n c grp εq εk F d θ)) :=
    hF.generic.comp_linearMap (forgetPart n c grp εq εk F d).toContinuousLinearMap fun φ =>
      ⟨((Matrix.of fun k a => match a with
        | .inl _ => 0
        | .inr (.inl _) => 0
        | .inr (.inr a) => φ.1 k a : Matrix d (Chan G H K V ⊕ H ⊕ F.C) ℝ), (0, φ.2)), rfl⟩
  refine (h1.and h2).mono fun θ hθ => ?_
  -- an injective linear map into the directions that do not move the outputs
  let l : (Chan G H K V → ℝ) × F.still (forgetPart n c grp εq εk F d θ) →ₗ[ℝ]
      (deltaCore n c V grp εq εk F).still θ :=
    ((scaleDir θ).comp (LinearMap.id.prodMap (Submodule.subtype _))).codRestrict _
      fun x => scaleDir_mem_still hq hk hF.analytic θ x.1 x.2.2
  have hl : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).2 fun x hx => ?_
    have h3 : scaleDir θ (x.1, (x.2 : F.Wt d)) = 0 := congrArg Subtype.val hx
    refine Prod.ext (funext fun ch => ?_) (Subtype.ext (Prod.ext (Matrix.ext fun k a => ?_) ?_))
    · have h4 : x.1 ch * θ.1 k₀ (.inl ch) = 0 :=
        congrFun (congrFun (congrArg Prod.fst h3) k₀) (.inl ch)
      exact (mul_eq_zero.1 h4).resolve_right (hθ.1 ch)
    · exact congrFun (congrFun (congrArg Prod.fst h3) k) (.inr (.inr a))
    · exact congrArg (fun y => y.2.2) h3
  have h5 := LinearMap.finrank_le_finrank_of_injective hl
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at h5
  exact (Nat.add_le_add_left hθ.2 _).trans h5

/-! ### Special weights

The columns of the values and of the write gates are multiples of one unit row, those of the queries
and keys of another one, and the taps are `1, 0, …, 0`. -/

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
the write gates, `i₁` for the queries and keys. -/
private def coord (i₀ i₁ : d) : Chan G H K V ⊕ H → d
  | .inl (.q _ _) => i₁
  | .inl (.k _ _) => i₁
  | .inl (.v _ _) => i₀
  | .inr _ => i₀

/-- **The special weights,** with the numbers `r` as the entries of the columns, and the weights `φ`
of the forget gates. -/
private noncomputable def special [DecidableEq d] (n c : ℕ) (grp : H → G) (εq εk : G → ℝ)
    (F : Forget H K) (i₀ i₁ : d) (r : Chan G H K V ⊕ H → ℝ) (φ : F.Wt d) :
    (deltaCore n c V grp εq εk F).Wt d :=
  (Matrix.of fun k a => match a with
    | .inl ch => if k = coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H) then r (.inl ch) else 0
    | .inr (.inl h) => if k = coord i₀ i₁ (.inr h : Chan G H K V ⊕ H) then r (.inr h) else 0
    | .inr (.inr a) => φ.1 k a,
  (Matrix.of fun i _ => if (i : ℕ) = 0 then 1 else 0, φ.2))

section Special

variable [DecidableEq d] {i₀ i₁ : d} {r : Chan G H K V ⊕ H → ℝ} {φ : F.Wt d} {εq₀ : ℝ}

omit [DecidableEq G] [DecidableEq H] in
/-- The products with the columns of the channels. -/
private theorem mul_special (v : Matrix (Fin n) d ℝ) (t : Fin n) (ch : Chan G H K V) :
    (v * (special n c grp εq εk F i₀ i₁ r φ).1) t (.inl ch)
      = v t (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) * r (.inl ch) := by
  show ∑ k, v t k * (if k = coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H) then r (.inl ch) else 0) = _
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq G] [DecidableEq H] in
/-- **The arguments at the special weights:** a coordinate of the row `v_t` times a number `r_a`. -/
private theorem args_special (hc : 0 < c) (v : Matrix (Fin n) d ℝ) (t : Fin n)
    (a : Chan G H K V ⊕ H) :
    args (special n c grp εq εk F i₀ i₁ r φ) v t a = v t (coord i₀ i₁ a) * r a := by
  rcases a with ch | h
  · refine (conv_eq_single ⟨0, hc⟩ (Nat.zero_le _) fun i hi _ => .inl ?_).trans ?_
    · exact ite_eq_right fun h => hi (Fin.ext h)
    · exact (one_mul _).trans (mul_special v t ch)
  · show ∑ k, v t k * (if k = i₀ then r (.inr h) else 0) = v t i₀ * r (.inr h)
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq G] [DecidableEq H] in
/-- **The motion of the arguments at the special weights.** -/
private theorem dots_special (hc : 0 < c) (η : (deltaCore n c V grp εq εk F).Wt d)
    (v : Matrix (Fin n) d ℝ) (t : Fin n) (ch : Chan G H K V) :
    dots (special n c grp εq εk F i₀ i₁ r φ) η v t (.inl ch)
      = conv η.2.1 (Matrix.of fun s ch => v s (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H))
          * r (.inl ch)) t ch + ∑ k, v t k * η.1 k (.inl ch) := by
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg (fun z => conv η.2.1 z t ch) (Matrix.ext fun s ch => ?_)
    exact mul_special v s ch
  · refine (conv_eq_single ⟨0, hc⟩ (Nat.zero_le _) fun i hi _ => .inl ?_).trans ?_
    · exact ite_eq_right fun h => hi (Fin.ext h)
    · exact one_mul _

end Special

/-- The input with the row `x` at the token `t`, the row `y` at the first token, if this is not `t`,
and zeros elsewhere. -/
private def twoRows (t : Fin n) (y x : d → ℝ) : Matrix (Fin n) d ℝ :=
  Matrix.of fun s => if s = t then x else if (s : ℕ) = 0 then y else 0

/-! ### Equation (9) where only one token has written -/

/-- **Equation (9) of the paper for the motion along `η`,** as in `Core.NormRigid`. -/
private def NormEq (θ η : (deltaCore n c V grp εq εk F).Wt d) (ϑ : Fin n → H × V → ℝ) (a : H → ℝ) :
    Prop :=
  ∀ v t hj, (deltaCore n c V grp εq εk F).dot θ v η t hj
    = (ϑ t hj + a hj.1 * ∑ l with l.1 = hj.1, ϑ t l * (deltaCore n c V grp εq εk F).val θ v t l ^ 2)
      * (deltaCore n c V grp εq εk F).val θ v t hj

omit [Fintype K] [DecidableEq V] in
/-- A sum over the output channels of one head. -/
private theorem sum_head (h : H) (f : H × V → ℝ) : ∑ l with l.1 = h, f l = ∑ j, f (h, j) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single h]
  · exact Finset.sum_congr rfl fun j _ => ite_eq_left rfl
  · exact fun h' _ hh => Finset.sum_eq_zero fun j _ => ite_eq_right hh
  · exact fun h1 => absurd (Finset.mem_univ _) h1

omit [DecidableEq G] in
/-- If the keys or the values of the head `h` before the token `t` are zero and do not move, then
equation (9) at the token `t` is the equation of one token. -/
private theorem tokenEq_of_normEq (hq : ∀ g, 0 < εq g) (hk : ∀ g, 0 < εk g) (hF : F.Analytic)
    {θ η : (deltaCore n c V grp εq εk F).Wt d} {ϑ : Fin n → H × V → ℝ} {a : H → ℝ}
    (hE : NormEq θ η ϑ a) (v : Matrix (Fin n) d ℝ) (t : Fin n) (h : H)
    (h0 : ∀ s < t, (∀ l, args θ v s (slotCol grp h (.k l)) = 0 ∧
        dots θ η v s (slotCol grp h (.k l)) = 0) ∨
      ∀ j, args θ v s (slotCol grp h (.v j)) = 0 ∧
        dots θ η v s (slotCol grp h (.v j)) = 0) (j : V) :
    tokenEq (εq (grp h)) (εk (grp h)) (a h) (fun j => ϑ t (h, j))
      (fun i => args θ v t (slotCol grp h i))
      (fun i => dots θ η v t (slotCol grp h i))
      (fun i => Real.sigmoid (args θ v t (slotCol grp h i))) j = 0 := by
  have h00 : θ + (0 : ℝ) • η = θ := by rw [zero_smul, add_zero]
  -- the outputs of the head and their motion are those of one token
  have h1 := hasDerivAt_headOut_first (hq (grp h)) (hk (grp h))
    (α := fun s r => F.val (forgetPart n c grp εq εk F d (θ + s • η)) (v r) h)
    (z := fun s r i => args (θ + s • η) v r (slotCol grp h i))
    (z' := fun r i => dots θ η v r (slotCol grp h i))
    (fun r l => (hF.hasDerivAt_line (forgetPart n c grp εq εk F d θ)
      (forgetPart n c grp εq εk F d η) (v r) h l).differentiableAt)
    (fun r i => hasDerivAt_line θ η v r _) t (by simpa only [h00] using h0)
  have h2 : ∀ j, (deltaCore n c V grp εq εk F).val θ v t (h, j)
      = tokenOut (εq (grp h)) (εk (grp h))
        (fun i => args (θ + (0 : ℝ) • η) v t (slotCol grp h i)) j :=
    fun j => by
      rw [← (h1 j).1, h00]
      rfl
  have h3 : ∀ j, HasDerivAt (fun s : ℝ => tokenOut (εq (grp h)) (εk (grp h))
      (fun i => args (θ + s • η) v t (slotCol grp h i)) j)
      ((deltaCore n c V grp εq εk F).dot θ v η t (h, j)) 0 := fun j =>
    (h1 j).2 _ ((deltaCore_analytic hq hk hF).hasDerivAt_line θ η v t (h, j))
  have h4 := tokenEq_eq_zero (hq (grp h)) (hk (grp h)) (c := a h) (ϑ := fun j => ϑ t (h, j))
    (fun i => hasDerivAt_line θ η v t (slotCol grp h i)) h3
    (fun j => by rw [hE v t (h, j), sum_head]; simp only [h2]) j
  rwa [h00] at h4

/-! ### Step 1: inputs with one row -/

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

omit [Fintype d] in
/-- The row at the token `t`. -/
private theorem twoRows_self (t : Fin n) (y x : d → ℝ) : twoRows t y x t = x := ite_eq_left rfl

omit [Fintype d] in
/-- The other rows. -/
private theorem twoRows_ne {t s : Fin n} (h : s ≠ t) (y x : d → ℝ) :
    twoRows t y x s = if (s : ℕ) = 0 then y else 0 := ite_eq_right h

section Special

variable [DecidableEq d] {i₀ i₁ : d} {r : Chan G H K V ⊕ H → ℝ} {φ : F.Wt d} {εq₀ : ℝ}

omit [DecidableEq G] [DecidableEq H] in
/-- The motion of an argument at the token `t` if only this token has a row that is not zero. -/
private theorem dots_oneRow (hc : 0 < c) (η : (deltaCore n c V grp εq εk F).Wt d) (t : Fin n)
    (x : d → ℝ) (ch : Chan G H K V) :
    dots (special n c grp εq εk F i₀ i₁ r φ) η (twoRows t 0 x) t (.inl ch)
      = η.2.1 ⟨0, hc⟩ ch * (x (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) * r (.inl ch))
        + ∑ k, x k * η.1 k (.inl ch) := by
  rw [dots_special hc, twoRows_self]
  congr 1
  refine (conv_eq_single ⟨0, hc⟩ (Nat.zero_le _) fun i hi hit => .inr ?_).trans ?_
  · have h1 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    rw [Matrix.of_apply, twoRows_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega),
      ite_self]
    exact zero_mul _
  · show _ * (twoRows t 0 x t _ * _) = _
    rw [twoRows_self]

omit [DecidableEq G] in
/-- **Step 1:** at the special weights, equation (9) forces `ϑ = 0`, the motion of the column of a
channel is opposite to that of its first tap, and the columns of the write gates do not move. -/
private theorem special_stepOne [Nonempty K] [Nonempty V] (hq : ∀ g, 0 < εq g) (hk : ∀ g, 0 < εk g)
    (hF : F.Analytic) (hc : 0 < c) (hn : 0 < n) (hgrp : Function.Surjective grp)
    (hr0 : ∀ a, 0 < r a) (hr : LinearIndependent ℚ r) {η : (deltaCore n c V grp εq εk F).Wt d}
    {ϑ : Fin n → H × V → ℝ} {a : H → ℝ} (ha : ∀ h, 0 < a h)
    (hE : NormEq (special n c grp εq εk F i₀ i₁ r φ) η ϑ a) :
    ϑ = 0 ∧ (∀ k ch, η.1 k (.inl ch)
      = -(η.2.1 ⟨0, hc⟩ ch * (special n c grp εq εk F i₀ i₁ r φ).1 k (.inl ch)))
      ∧ ∀ k h, η.1 k (.inr (.inl h)) = 0 := by
  -- the arguments do not move
  have key : ∀ (t : Fin n) (h : H), (fun j => ϑ t (h, j)) = 0 ∧ ∀ (i : Slot K V) (x : d → ℝ),
      dots (special n c grp εq εk F i₀ i₁ r φ) η (twoRows t 0 x) t (slotCol grp h i) = 0 := by
    intro t h
    refine oneToken_rigid (hq (grp h)) (hk (grp h)) (ha h).ne'
      (z := fun i x => args (special n c grp εq εk F i₀ i₁ r φ) (twoRows t 0 x) t
        (slotCol grp h i))
      (y := fun _ => 1) (r := fun i => r (slotCol grp h i))
      (r' := fun i => dots (special n c grp εq εk F i₀ i₁ r φ) η (twoRows t 0 fun _ => 1) t
        (slotCol grp h i)) (fun i x s => ?_) (fun i x s => ?_) (fun i => hr0 _)
      (hr.comp _ (slotCol_injective grp h)) fun x j =>
        tokenEq_of_normEq hq hk hF hE (twoRows t 0 x) t h (fun s hs => .inl fun l => ?_) j
    · rw [args_special hc, args_special hc, twoRows_self, twoRows_self]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · generalize slotCol grp h i = b
      rcases b with ch | h
      · simp only [dots_oneRow hc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_add,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
        ring
      · show ∑ k, twoRows t 0 (x + s • fun _ => 1) t k * η.1 k (.inr (.inl h))
          = ∑ k, twoRows t 0 x t k * η.1 k (.inr (.inl h))
            + s * ∑ k, twoRows t 0 (fun _ => 1) t k * η.1 k (.inr (.inl h))
        simp only [twoRows_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
          Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    · -- nothing happens before the token `t`
      have h1 : ∀ s' : Fin n, s' ≤ s → twoRows t 0 x s' = 0 := fun s' hs' => by
        rw [twoRows_ne (hs'.trans_lt hs).ne, ite_self]
      refine ⟨by rw [args_special hc, h1 s le_rfl]; exact zero_mul _, ?_⟩
      refine (dots_special hc η _ s (.k (grp h) l)).trans ?_
      rw [h1 s le_rfl]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
      rw [conv, Matrix.of_apply]
      refine Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun _ => ?_
      rw [Matrix.of_apply, h1 _ (Fin.le_def.2 (Nat.sub_le _ _))]
      simp only [Pi.zero_apply, zero_mul, mul_zero]
  refine ⟨funext fun t => funext fun hj => congrFun (key t hj.1).1 hj.2, fun k ch => ?_,
    fun k h => ?_⟩
  · obtain ⟨h, i, hi⟩ := slotCol_surjective hgrp (.inl ch : Chan G H K V ⊕ H)
    have h1 := (key ⟨0, hn⟩ h).2 i (Pi.single k 1)
    rw [hi, dots_oneRow hc] at h1
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h1
    show _ = -(_ * if k = coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H) then r (.inl ch) else 0)
    simp only [eq_comm (a := k)]
    linear_combination h1
  · have h1 : ∑ k', twoRows ⟨0, hn⟩ 0 (Pi.single k 1) ⟨0, hn⟩ k' * η.1 k' (.inr (.inl h)) = 0 :=
      (key ⟨0, hn⟩ h).2 .b (Pi.single k 1)
    simpa only [twoRows_self, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using h1

/-! ### Step 2: the other taps -/

omit [DecidableEq G] [DecidableEq H] in
/-- After step 1, only the other taps move the arguments. -/
private theorem dots_special_tail (hc : 0 < c) {η : (deltaCore n c V grp εq εk F).Wt d}
    (h1 : ∀ k ch, η.1 k (.inl ch)
      = -(η.2.1 ⟨0, hc⟩ ch * (special n c grp εq εk F i₀ i₁ r φ).1 k (.inl ch)))
    (v : Matrix (Fin n) d ℝ) (t : Fin n) (ch : Chan G H K V) :
    dots (special n c grp εq εk F i₀ i₁ r φ) η v t (.inl ch)
      = conv (Matrix.of fun i ch => if (i : ℕ) = 0 then 0 else η.2.1 i ch)
        (Matrix.of fun s ch => v s (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) * r (.inl ch))
        t ch := by
  -- the motion of the column cancels the term of the first tap
  have h2 : ∑ k, v t k * η.1 k (.inl ch)
      = -(η.2.1 ⟨0, hc⟩ ch * (v t (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) * r (.inl ch))) := by
    rw [← mul_special (grp := grp) (εq := εq) (εk := εk) (φ := φ) v t ch]
    show _ = -(η.2.1 ⟨0, hc⟩ ch * ∑ k, v t k * (special n c grp εq εk F i₀ i₁ r φ).1 k (.inl ch))
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [h1]; ring
  have h3 := conv_eq_single (κ := Matrix.of fun i ch => if (i : ℕ) = 0 then η.2.1 i ch else 0)
    (z := Matrix.of fun s ch => v s (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) * r (.inl ch))
    (t := t) (ch := ch) ⟨0, hc⟩ (Nat.zero_le _)
    fun i hi _ => .inl (ite_eq_right fun h => hi (Fin.ext h))
  have h4 : η.2.1 ⟨0, hc⟩ ch * (v t (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) * r (.inl ch))
      = conv (Matrix.of fun i ch => if (i : ℕ) = 0 then η.2.1 i ch else 0) (Matrix.of fun s ch =>
        v s (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) * r (.inl ch)) t ch := h3.symm
  rw [dots_special hc, h2, h4, ← sub_eq_add_neg, sub_eq_iff_eq_add]
  simp only [conv, Matrix.of_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

omit [DecidableEq G] [DecidableEq H] in
/-- After step 1, for an input with the row `y` at the first token and `x` at the token `t`: at the
token `s ≤ t` the tap `s` moves the arguments. -/
private theorem dots_twoRows (hc : 0 < c) {η : (deltaCore n c V grp εq εk F).Wt d}
    (h1 : ∀ k ch, η.1 k (.inl ch)
      = -(η.2.1 ⟨0, hc⟩ ch * (special n c grp εq εk F i₀ i₁ r φ).1 k (.inl ch)))
    {t s : Fin n} (ht : (t : ℕ) ≠ 0) (hst : s ≤ t) (hsc : (s : ℕ) < c) (y x : d → ℝ)
    (ch : Chan G H K V) : dots (special n c grp εq εk F i₀ i₁ r φ) η (twoRows t y x) s (.inl ch)
      = (if (s : ℕ) = 0 then 0 else η.2.1 ⟨s, hsc⟩ ch)
        * (y (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) * r (.inl ch)) := by
  rw [dots_special_tail hc h1]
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

omit [DecidableEq G] in
/-- **Step 2:** at the special weights, along a direction that moves no output, the taps after the
first one do not move. -/
private theorem special_stepTwo [Nonempty K] [Nonempty V] (hq : ∀ g, 0 < εq g) (hk : ∀ g, 0 < εk g)
    (hF : F.Analytic) (hc : 0 < c) (hcn : c ≤ n) (hgrp : Function.Surjective grp) (hi : i₀ ≠ i₁)
    (hr0 : ∀ a, 0 < r a) (hr : LinearIndependent ℚ r) {η : (deltaCore n c V grp εq εk F).Wt d}
    (hE : NormEq (special n c grp εq εk F i₀ i₁ r φ) η 0 fun _ => 1)
    (h1 : ∀ k ch, η.1 k (.inl ch)
      = -(η.2.1 ⟨0, hc⟩ ch * (special n c grp εq εk F i₀ i₁ r φ).1 k (.inl ch)))
    (h2 : ∀ k h, η.1 k (.inr (.inl h)) = 0) (i : Fin c) (hi0 : (i : ℕ) ≠ 0) (ch : Chan G H K V) :
    η.2.1 i ch = 0 := by
  -- the token `t = i`, and a row `y` at the first token that the values or the keys do not see
  let t : Fin n := ⟨i, i.2.trans_le hcn⟩
  have key : ∀ (y : d → ℝ), y i₀ = 0 ∨ y i₁ = 0 → ∀ (h : H) (i' : Slot K V),
      dots (special n c grp εq εk F i₀ i₁ r φ) η (twoRows t y 0) t (slotCol grp h i') = 0 := by
    intro y hy h i'
    -- the motions do not depend on the row at the token `t`
    have hx : ∀ x a, dots (special n c grp εq εk F i₀ i₁ r φ) η (twoRows t y x) t a
        = dots (special n c grp εq εk F i₀ i₁ r φ) η (twoRows t y 0) t a := by
      intro x a
      rcases a with ch | h
      · rw [dots_twoRows hc h1 hi0 le_rfl i.2, dots_twoRows hc h1 hi0 le_rfl i.2]
      · have h3 : ∀ x : d → ℝ, ∑ k, twoRows t y x t k * η.1 k (.inr (.inl h)) = 0 := fun x =>
          Finset.sum_eq_zero fun k _ => by rw [h2, mul_zero]
        exact (h3 x).trans (h3 0).symm
    refine (oneToken_rigid (hq (grp h)) (hk (grp h)) one_ne_zero (ϑ := fun _ => 0)
      (z := fun i x => args (special n c grp εq εk F i₀ i₁ r φ) (twoRows t y x) t (slotCol grp h i))
      (z' := fun i x => dots (special n c grp εq εk F i₀ i₁ r φ) η (twoRows t y x) t
        (slotCol grp h i)) (y := fun _ => 1) (r := fun i => r (slotCol grp h i)) (r' := fun _ => 0)
      (fun i x s => ?_) (fun i x s => ?_) (fun i => hr0 _) (hr.comp _ (slotCol_injective grp h))
      fun x j => tokenEq_of_normEq hq hk hF hE (twoRows t y x) t h (fun s hs => ?_) j).2 i' 0
    · rw [args_special hc, args_special hc, twoRows_self, twoRows_self]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [hx, hx x, mul_zero, add_zero]
    · -- before the token `t` the values, or the keys, are zero and do not move
      have h3 : ∀ ch : Chan G H K V, y (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) = 0 →
          args (special n c grp εq εk F i₀ i₁ r φ) (twoRows t y x) s (.inl ch) = 0 ∧
          dots (special n c grp εq εk F i₀ i₁ r φ) η (twoRows t y x) s (.inl ch) = 0 := by
        intro ch hch
        refine ⟨?_, ?_⟩
        · rw [args_special hc, twoRows_ne hs.ne]
          split_ifs
          · rw [hch, zero_mul]
          · exact zero_mul _
        · rw [dots_twoRows hc h1 hi0 hs.le ((Fin.lt_def.1 hs).trans i.2), hch, zero_mul, mul_zero]
      rcases hy with hy | hy
      · exact .inr fun j => h3 (.v h j) hy
      · exact .inl fun l => h3 (.k (grp h) l) hy
  -- the channel `ch` sees the row `y`
  obtain ⟨h, a, ha⟩ := slotCol_surjective hgrp (.inl ch : Chan G H K V ⊕ H)
  have h3 := key (Pi.single (coord i₀ i₁ (.inl ch : Chan G H K V ⊕ H)) 1) (by
    rcases ch with ⟨g, l⟩ | ⟨g, l⟩ | ⟨h, j⟩
    · exact .inl (Pi.single_eq_of_ne hi _)
    · exact .inl (Pi.single_eq_of_ne hi _)
    · exact .inr (Pi.single_eq_of_ne hi.symm _)) h a
  rw [ha, dots_twoRows hc h1 hi0 le_rfl i.2, Pi.single_eq_same, one_mul, ite_eq_right hi0] at h3
  exact (mul_eq_zero.1 h3).resolve_right (hr0 _).ne'

/-! ### Step 3: the forget gates -/

/-- The derivative of an analytic function in one variable is analytic in the other one. -/
private theorem analyticAt_fderiv_partial {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {f : E × X → Y} (hf : AnalyticOnNhd ℝ f Set.univ) (φ η : E) (x : X) :
    AnalyticAt ℝ (fun x => fderiv ℝ (fun φ' => f (φ', x)) φ η) x := by
  -- it is the derivative of `f` in the direction `(η, 0)`
  have h1 : ∀ x, fderiv ℝ (fun φ' => f (φ', x)) φ η = fderiv ℝ f (φ, x) (η, 0) := by
    intro x
    have h2 : HasFDerivAt (fun φ' : E => (φ', x))
        ((ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] X)) φ :=
      (hasFDerivAt_id φ).prodMk (hasFDerivAt_const x φ)
    have h3 := HasFDerivAt.comp (g := f) (f := fun φ' : E => (φ', x)) φ
      (hf (φ, x) (Set.mem_univ _)).differentiableAt.hasFDerivAt h2
    exact DFunLike.congr_fun h3.fderiv η
  simp only [h1]
  exact ((ContinuousLinearMap.apply ℝ Y ((η, 0) : E × X)).analyticAt _).comp
    ((hf (φ, x) (Set.mem_univ _)).fderiv.comp (f := fun x : X => (φ, x))
      (analyticAt_const.prod analyticAt_id))

omit [DecidableEq H] [DecidableEq K] [DecidableEq d] in
/-- The motion of a forget gate is analytic in the row. -/
private theorem analyticOnNhd_dot (hF : F.Analytic) (φ η : F.Wt d) (h : H) (l : K) :
    AnalyticOnNhd ℝ (fun x : d → ℝ => F.dot φ x η h l) Set.univ := fun x _ =>
  analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_fderiv_partial hF.val φ η x) h) l

omit [Fintype G] [Fintype H] [Fintype V] [DecidableEq G] [DecidableEq H] [DecidableEq K]
  [DecidableEq V] [Fintype d] in
/-- `keptRow` does not vanish for all rows. -/
private theorem exists_keptRow_ne (hεq : 0 < εq₀) (εk₀ : ℝ) (hi : i₀ ≠ i₁) (hr0 : ∀ a, 0 < r a)
    (h : H) (l : K) : ∃ x : d → ℝ, keptRow εq₀ εk₀ (fun i : Slot K V =>
      x (coord i₀ i₁ (slotCol grp h i)) * r (slotCol grp h i)) l ≠ 0 := by
  by_contra hall
  push Not at hall
  -- at the rows `a e₀ + e₁` only the write gate depends on `a`
  have h1 : ∀ a : ℝ, unitRow εq₀ (fun l => Skips.silu (r (.inl (.q (grp h) l)))) l
      = Real.sigmoid (a * r (.inr h))
        * ((unitRow εq₀ fun l => Skips.silu (r (.inl (.q (grp h) l))))
          ⬝ᵥ (unitRow εk₀ fun l => Skips.silu (r (.inl (.k (grp h) l)))))
        * unitRow εk₀ (fun l => Skips.silu (r (.inl (.k (grp h) l)))) l := by
    intro a
    have h2 := hall fun k => if k = i₀ then a else 1
    simp only [keptRow, slotCol, coord, ite_true, hi.symm, ite_false, one_mul] at h2
    exact sub_eq_zero.1 h2
  obtain ⟨m, hm, h2⟩ := unitRow_apply hεq fun l => Skips.silu (r (.inl (.q (grp h) l)))
  have h3 := mul_pos hm (silu_pos (hr0 (.inl (.q (grp h) l))))
  rw [← h2 l] at h3
  -- so the write gate would take the same value for `a = 0` and `a = 1`
  have h4 := h1 0
  rw [h1 1, mul_assoc, mul_assoc] at h4
  rw [h1 0, mul_assoc] at h3
  have h5 := Real.sigmoid_injective (mul_right_cancel₀ (right_ne_zero_of_mul h3.ne') h4)
  linarith [hr0 (.inr h)]

omit [DecidableEq G] [DecidableEq H] in
/-- **Step 3:** at the special weights, along a direction that moves no output, no forget gate
moves. -/
private theorem special_stepThree [Nonempty V] (hq : ∀ g, 0 < εq g) (hk : ∀ g, 0 < εk g)
    (hF : F.Analytic) (hc : 0 < c) (hn : 2 ≤ n) (hi : i₀ ≠ i₁)
    (hr0 : ∀ a, 0 < r a) (hr : LinearIndependent ℚ r) {η : (deltaCore n c V grp εq εk F).Wt d}
    (hη : η ∈ (deltaCore n c V grp εq εk F).still (special n c grp εq εk F i₀ i₁ r φ))
    (h1 : ∀ k ch, η.1 k (.inl ch)
      = -(η.2.1 ⟨0, hc⟩ ch * (special n c grp εq εk F i₀ i₁ r φ).1 k (.inl ch)))
    (h2 : ∀ k h, η.1 k (.inr (.inl h)) = 0)
    (h3 : ∀ (i : Fin c), (i : ℕ) ≠ 0 → ∀ ch, η.2.1 i ch = 0) :
    forgetPart n c grp εq εk F d η ∈ F.still φ := by
  have h00 : special n c grp εq εk F i₀ i₁ r φ + (0 : ℝ) • η = special n c grp εq εk F i₀ i₁ r φ :=
    by rw [zero_smul, add_zero]
  -- no argument moves
  have h4 : ∀ v t a, dots (special n c grp εq εk F i₀ i₁ r φ) η v t a = 0 := by
    intro v t a
    rcases a with ch | h
    · rw [dots_special_tail hc h1, conv, Matrix.of_apply]
      refine Finset.sum_eq_zero fun i _ => ite_eq_right_iff.2 fun _ => ?_
      rw [Matrix.of_apply]
      split_ifs with hi0
      · exact zero_mul _
      · rw [h3 i hi0, zero_mul]
    · exact Finset.sum_eq_zero fun k _ => (congrArg (v t k * ·) (h2 k h)).trans (mul_zero _)
  obtain ⟨j⟩ := ‹Nonempty V›
  let t₀ : Fin n := ⟨0, by omega⟩
  let t₁ : Fin n := ⟨1, by omega⟩
  -- the products of what the second token keeps and the motions of its forget gates vanish
  have h5 : ∀ (h : H) (l : K) (x : d → ℝ), keptRow (εq (grp h)) (εk (grp h)) (fun i : Slot K V =>
      x (coord i₀ i₁ (slotCol grp h i)) * r (slotCol grp h i)) l
        * F.dot φ x (forgetPart n c grp εq εk F d η) h l = 0 := by
    intro h l x
    refine eq_zero_of_sum_silu (r := fun l => r (.inl (.k (grp h) l))) (fun l => hr0 _)
      (hr.comp (fun l => .inl (.k (grp h) l)) fun l l' hl => by simpa using hl)
      (a := fun l => keptRow (εq (grp h)) (εk (grp h)) (fun i : Slot K V =>
        x (coord i₀ i₁ (slotCol grp h i)) * r (slotCol grp h i)) l
          * F.dot φ x (forgetPart n c grp εq εk F d η) h l) (fun s => ?_) l
    -- the row `y = e₀ + s e₁` at the first token
    let y : d → ℝ := fun k => if k = i₀ then 1 else s
    have h6 := hasDerivAt_headOut_second (hq (grp h)) (hk (grp h))
      (α := fun s r' => F.val (φ + s • forgetPart n c grp εq εk F d η) (twoRows t₁ y x r') h)
      (z := fun s r' i => args (special n c grp εq εk F i₀ i₁ r φ + s • η) (twoRows t₁ y x) r'
        (slotCol grp h i)) (t₀ := t₀) (t₁ := t₁) rfl rfl
      (fun l => hF.hasDerivAt_line φ (forgetPart n c grp εq εk F d η) (twoRows t₁ y x t₁) h l)
      (fun t i => (hasDerivAt_line _ η (twoRows t₁ y x) t _).congr_deriv (h4 _ _ _)) j
    have h7 := (deltaCore_analytic hq hk hF).hasDerivAt_line (special n c grp εq εk F i₀ i₁ r φ) η
      (twoRows t₁ y x) t₁ (h, j)
    rw [hη (twoRows t₁ y x)] at h7
    have h8 := h6.unique h7
    have ht₀ : (t₀ : ℕ) = 0 := rfl
    simp only [h00, args_special hc, twoRows_self, ht₀, ite_true,
      twoRows_ne (show t₀ ≠ t₁ from fun h => absurd (congrArg Fin.val h) zero_ne_one)] at h8
    change ∑ l, _ * _ * (Real.sigmoid (y i₀ * r (.inr h)) * (unitRow (εk (grp h))
      (fun l => Skips.silu (y i₁ * r (.inl (.k (grp h) l)))) l
        * Skips.silu (y i₀ * r (.inl (.v h j))))) = 0 at h8
    -- divide by the numbers that do not depend on `l`
    obtain ⟨m, hm, h9⟩ := unitRow_apply (hk (grp h)) fun l =>
      Skips.silu (y i₁ * r (.inl (.k (grp h) l)))
    have h10 : 0 < m * Real.sigmoid (y i₀ * r (.inr h))
        * Skips.silu (y i₀ * r (.inl (.v h j))) := by
      have h11 : y i₀ = 1 := ite_eq_left rfl
      rw [h11, one_mul, one_mul]
      exact mul_pos (mul_pos hm (Real.sigmoid_pos _)) (silu_pos (hr0 _))
    have h11 : y i₁ = s := ite_eq_right hi.symm
    refine (mul_eq_zero.1 ((Finset.mul_sum _ _ _).trans (Eq.trans ?_ h8))).resolve_left h10.ne'
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h9, h11]
    ring
  intro x
  refine funext fun h => funext fun l => ?_
  obtain ⟨x₀, hx₀⟩ := exists_keptRow_ne (V := V) (grp := grp) (hq (grp h)) (εk (grp h)) hi hr0 h l
  -- both factors are analytic in the row
  have h6 : AnalyticOnNhd ℝ (fun x : d → ℝ => keptRow (εq (grp h)) (εk (grp h))
      (fun i : Slot K V => x (coord i₀ i₁ (slotCol grp h i)) * r (slotCol grp h i)) l) Set.univ :=
    fun x _ => analyticAt_keptRow (hq (grp h)) (hk (grp h)) (fun i =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : d => ℝ) _).analyticAt x).fun_mul
        analyticAt_const) l
  -- if the motion were not zero at `x`, both factors would be different from zero somewhere
  show F.dot φ x (forgetPart n c grp εq εk F d η) h l = 0
  by_contra hne
  have h7 : Generically fun x : d → ℝ => keptRow (εq (grp h)) (εk (grp h)) (fun i : Slot K V =>
      x (coord i₀ i₁ (slotCol grp h i)) * r (slotCol grp h i)) l ≠ 0 :=
    ⟨_, h6, ⟨x₀, hx₀⟩, fun _ h => h⟩
  have h8 : Generically fun x : d → ℝ => F.dot φ x (forgetPart n c grp εq εk F d η) h l ≠ 0 :=
    ⟨_, analyticOnNhd_dot hF φ (forgetPart n c grp εq εk F d η) h l, ⟨x, hne⟩, fun _ h => h⟩
  obtain ⟨x', hx', hx''⟩ := (h7.and h8).exists_mem
  exact mul_ne_zero hx' hx'' (h5 h l x')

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
/-- At the special weights no output vanishes for all inputs. -/
private theorem special_val_ne [DecidableEq d] [Nonempty K] {i₀ i₁ : d} {r : Chan G H K V ⊕ H → ℝ}
    {φ : F.Wt d} (hq : ∀ g, 0 < εq g) (hk : ∀ g, 0 < εk g) (hc : 0 < c) (hr0 : ∀ a, 0 < r a)
    (t : Fin n) (hj : H × V) :
    ∃ v, (deltaCore n c V grp εq εk F).val (special n c grp εq εk F i₀ i₁ r φ) v t hj ≠ 0 := by
  -- the row `(1, …, 1)` at the token `t`
  refine ⟨twoRows t 0 fun _ => 1, ?_⟩
  have h1 := (hasDerivAt_headOut_first (hq (grp hj.1)) (hk (grp hj.1))
    (α := fun _ s => F.val φ (twoRows t 0 (fun _ => 1) s) hj.1)
    (z := fun _ s i => args (special n c grp εq εk F i₀ i₁ r φ) (twoRows t 0 fun _ => 1) s
      (slotCol grp hj.1 i)) (z' := 0) (fun _ _ => differentiableAt_const _)
    (fun _ _ => hasDerivAt_const _ _) t (fun s hs => .inl fun l => ⟨?_, rfl⟩) hj.2).1
  · refine (h1.trans_ne (tokenOut_pos (hq _) (hk _) (fun i => ?_) _).ne')
    rw [args_special hc, twoRows_self, one_mul]
    exact hr0 _
  · rw [args_special hc, twoRows_ne hs.ne, ite_self]
    exact zero_mul _

omit [DecidableEq G] in
/-- **The memory has no other symmetries:** at some weights the directions along which no output
`o_t` moves form a space of dimension at most `n_c` plus the symmetries of the forget gates, and
equation (9) forces `ϑ = 0`. -/
theorem deltaCore_normRigid [Nonempty K] [Nonempty V] (hd : 2 ≤ Fintype.card d) (hc : 0 < c)
    (hcn : c ≤ n) (hn : 2 ≤ n) (hgrp : Function.Surjective grp) (hq : ∀ g, 0 < εq g)
    (hk : ∀ g, 0 < εk g) {s : ℕ} (hF : F.Rigid d s) :
    (deltaCore n c V grp εq εk F).NormRigid d Prod.fst (Fintype.card (Chan G H K V) + s) := by
  classical
  obtain ⟨i₀, i₁, hi⟩ := Fintype.one_lt_card_iff.1 hd
  obtain ⟨r, hr0, hr⟩ := exists_pos_independent (Chan G H K V ⊕ H)
  obtain ⟨φ, hφ⟩ := hF.exists_weights
  have hn0 : 0 < n := hc.trans_le hcn
  refine ⟨special n c grp εq εk F i₀ i₁ r φ, ?_, special_val_ne hq hk hc hr0, fun η ϑ a ha hE =>
    (special_stepOne hq hk hF.analytic hc hn0 hgrp hr0 hr ha hE).1⟩
  -- the three steps for a direction that moves no output
  have key : ∀ η ∈ (deltaCore n c V grp εq εk F).still (special n c grp εq εk F i₀ i₁ r φ),
      (∀ k ch, η.1 k (.inl ch)
        = -(η.2.1 ⟨0, hc⟩ ch * (special n c grp εq εk F i₀ i₁ r φ).1 k (.inl ch)))
      ∧ (∀ k h, η.1 k (.inr (.inl h)) = 0) ∧ (∀ i : Fin c, (i : ℕ) ≠ 0 → ∀ ch, η.2.1 i ch = 0)
      ∧ forgetPart n c grp εq εk F d η ∈ F.still φ := by
    intro η hη
    have hE : NormEq (special n c grp εq εk F i₀ i₁ r φ) η 0 fun _ => 1 := fun v t hj => by
      rw [hη v]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, add_zero]
      rfl
    obtain ⟨-, h1, h2⟩ := special_stepOne hq hk hF.analytic hc hn0 hgrp hr0 hr
      (fun _ => one_pos) hE
    have h3 := special_stepTwo hq hk hF.analytic hc hcn hgrp hi hr0 hr hE h1 h2
    exact ⟨h1, h2, h3, special_stepThree hq hk hF.analytic hc hn hi hr0 hr hη h1 h2 h3⟩
  -- a direction is determined by the motions of the first taps and of the forget gates
  let l₁ : (deltaCore n c V grp εq εk F).still (special n c grp εq εk F i₀ i₁ r φ) →ₗ[ℝ]
      Chan G H K V → ℝ :=
    { toFun := fun η => η.1.2.1 ⟨0, hc⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let l₂ : (deltaCore n c V grp εq εk F).still (special n c grp εq εk F i₀ i₁ r φ) →ₗ[ℝ]
      F.still φ :=
    ((forgetPart n c grp εq εk F d).comp (Submodule.subtype _)).codRestrict _
      fun η => (key η.1 η.2).2.2.2
  have hl : Function.Injective (l₁.prod l₂) := by
    refine (injective_iff_map_eq_zero _).2 fun η hη => Subtype.ext ?_
    obtain ⟨h1, h2, h3, -⟩ := key η.1 η.2
    have h4 : ∀ ch, η.1.2.1 ⟨0, hc⟩ ch = 0 := congrFun (congrArg Prod.fst hη)
    have h5 : forgetPart n c grp εq εk F d η.1 = 0 := congrArg (fun x => (x.2 : F.Wt d)) hη
    refine Prod.ext (Matrix.ext fun k b => ?_) (Prod.ext (Matrix.ext fun i ch => ?_) ?_)
    · rcases b with ch | h | b
      · refine (h1 k ch).trans ?_
        rw [h4, zero_mul, neg_zero]
        rfl
      · exact h2 k h
      · exact congrFun (congrFun (congrArg Prod.fst h5) k) b
    · by_cases hi0 : (i : ℕ) = 0
      · rw [show i = ⟨0, hc⟩ from Fin.ext hi0]
        exact h4 ch
      · exact h3 i hi0 ch
    · have h6 : η.1.2.2 = 0 := congrArg Prod.snd h5
      exact h6
  have h6 := LinearMap.finrank_le_finrank_of_injective hl
  rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card] at h6
  exact h6.trans (Nat.add_le_add_left hφ _)

end LinearHybrid
