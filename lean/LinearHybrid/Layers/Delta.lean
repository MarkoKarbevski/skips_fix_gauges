import LinearHybrid.Layers.Core
import LinearHybrid.Layers.Convolution
import LinearHybrid.Layers.Forget
import LinearHybrid.Layers.DeltaHead
import LinearHybrid.Memory.ChangeOfBasis

/-!
# The memory of Gated DeltaNet and Kimi Delta Attention

Paper, Appendix A, Gated DeltaNet:

* `q_t = ν(SiLU((κ^Q * v W_Q)_t))`, `k_t = ν(SiLU((κ^K * v W_K)_t))`, `u_t = SiLU((κ^V * v W_V)_t)`,
* `S_t = α_t (I - β_t k_tᵀ k_t) S_{t-1} + β_t k_tᵀ u_t`, `o_t = q_t S_t`,
* `β_t = σ(v_t w^β)`, `α_t = exp(-a softplus(v_t w^α + b))`.

Kimi Delta Attention has the same `q_t`, `k_t`, `u_t` and `β_t`, and

* `S_t = (I - β_t k_tᵀ k_t) Diag(α_t) S_{t-1} + β_t k_tᵀ u_t`,

with one forget gate for every channel. If the entries of `α_t` are equal, the two updates are the
same, so there is one definition here, `deltaCore`, for general forget gates `F` (`Forget`). "Several
heads may share their queries and keys, as in the Qwen models": the heads `H` form the groups `G`.

The core ends with the outputs `o_t` of the memory. The output normalization, the gains and the output
gates are added in `LinearHybrid/Layers/Core.lean` (`Core.normed`, `gated`).

* `deltaCore_analytic`: it is analytic.
* `deltaCore_fixed`: the maps (i) of Proposition 2, and the symmetries of the forget gates.
* `deltaCore_normRigid`: nothing else, the part "Gated DeltaNet and Kimi Delta Attention" of the proof
  of Lemma 7.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

variable {n c : ℕ} {G H K V : Type} [Fintype G] [Fintype H] [Fintype K] [Fintype V] [DecidableEq G]
  [DecidableEq H] [DecidableEq K] [DecidableEq V]

/-- **The transition** `(I - β kᵀ k) Diag(α)` with one forget gate for every channel. For equal gates
it is `α (I - β kᵀ k)`, the transition of Gated DeltaNet. -/
theorem deltaRule_mul_diagonal_const (β α : ℝ) (k : K → ℝ) :
    deltaRule β k * diagonal (fun _ => α) = α • deltaRule β k := by
  rw [show diagonal (fun _ : K => α) = α • (1 : Matrix K K ℝ) from (smul_one_eq_diagonal α).symm,
    Matrix.mul_smul, Matrix.mul_one]

/-- **The memory of Gated DeltaNet and Kimi Delta Attention** (see the header). The columns that act
on the input are those of the queries, keys and values, one column `w^β` for every head, and those of
the forget gates. The other parameters are the taps of the convolutions, `κ i` for the tap `i`, and
those of the forget gates. `εq` and `εk` are the constants of the normalizations `ν` of the queries and
keys. The output channels are the pairs of a head and a channel of its values. -/
noncomputable def deltaCore (n c : ℕ) (V : Type) [Fintype V] [DecidableEq V] (grp : H → G)
    (εq εk : G → ℝ) (F : Forget H K) : Core (Fin n) (H × V) where
  C := Chan G H K V ⊕ H ⊕ F.C
  E := Matrix (Fin c) (Chan G H K V) ℝ × F.E
  p Z e := Matrix.of fun t hj =>
    -- the arguments of the SiLU functions, after the convolutions
    let z : Matrix (Fin n) (Chan G H K V) ℝ := conv e.1 (Matrix.of fun s ch => Z s (.inl ch))
    let q : Fin n → K → ℝ := fun s => unitRow (εq (grp hj.1)) fun l => Skips.silu (z s (.q (grp hj.1) l))
    let k : Fin n → K → ℝ := fun s => unitRow (εk (grp hj.1)) fun l => Skips.silu (z s (.k (grp hj.1) l))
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

omit [DecidableEq G] [DecidableEq H] in
/-- The numbers of the core at the weights `θ`. -/
private theorem deltaCore_val (θ : (deltaCore n c V grp εq εk F).Wt d) (v : Matrix (Fin n) d ℝ)
    (t : Fin n) (hj : H × V) : (deltaCore n c V grp εq εk F).val θ v t hj
      = headOut (εq (grp hj.1)) (εk (grp hj.1))
        (fun s => F.val (forgetPart n c grp εq εk F d θ) (v s) hj.1)
        (fun s i => argOf (v * θ.1) θ.2.1 s (slotCol grp hj.1 i)) t hj.2 := rfl

omit [DecidableEq G] [DecidableEq H] in
/-- The motion of the arguments along a direction of the weights. -/
private theorem hasDerivAt_line (θ η : (deltaCore n c V grp εq εk F).Wt d) (v : Matrix (Fin n) d ℝ)
    (t : Fin n) (a : Chan G H K V ⊕ H) :
    HasDerivAt (fun s : ℝ => argOf (v * (θ + s • η).1) (θ + s • η).2.1 t a)
      (argDot (v * θ.1) (v * η.1) θ.2.1 η.2.1 t a) 0 := by
  have h1 : ∀ x y : ℝ, HasDerivAt (fun s : ℝ => x + s * y) y 0 := fun x y => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  have hZ : ∀ s : ℝ, v * (θ + s • η).1 = v * θ.1 + s • (v * η.1) := fun s =>
    (Matrix.mul_add v θ.1 (s • η.1)).trans (congrArg _ (Matrix.mul_smul v s η.1))
  have h2 : HasDerivAt (fun s : ℝ => argOf (v * (θ + s • η).1) (θ + s • η).2.1 t a)
      (argDot (v * (θ + (0 : ℝ) • η).1) (v * η.1) (θ + (0 : ℝ) • η).2.1 η.2.1 t a) 0 :=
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
      simp only [argDot, conv, Matrix.of_apply, h1, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs
      · show -(x ch * θ.2.1 i ch) * _ + θ.2.1 i ch * (x ch * _) = 0
        ring
      · exact add_zero 0
    · show ∑ k, v r k * (0 : ℝ) = 0
      exact Finset.sum_eq_zero fun k _ => mul_zero _

/-- **The symmetries of the memory:** for every channel the column against its taps, the maps (i) of
Proposition 2, and the symmetries of the forget gates. -/
theorem deltaCore_fixed [Nonempty d] (hc : 0 < c) (hq : ∀ g, 0 < εq g) (hk : ∀ g, 0 < εk g) {s : ℕ}
    (hF : F.Symmetric d s) :
    (deltaCore n c V grp εq εk F).Fixed d (Fintype.card (Chan G H K V) + s) := by
  refine ⟨deltaCore_analytic hq hk hF.analytic, ?_⟩
  obtain ⟨k₀⟩ := ‹Nonempty d›
  -- at generic weights no column of a channel is zero
  have h1 : Generically fun θ : (deltaCore n c V grp εq εk F).Wt d =>
      ∀ ch : Chan G H K V, θ.1 k₀ (.inl ch) ≠ 0 := by
    refine Generically.all fun ch => ?_
    let l : (deltaCore n c V grp εq εk F).Wt d →ₗ[ℝ] ℝ :=
      { toFun := fun θ => θ.1 k₀ (.inl ch), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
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

/-- **The memory has no other symmetries:** at some weights the directions along which no output `o_t`
moves form a space of dimension at most `n_c` plus the symmetries of the forget gates, and equation (9)
forces `ϑ = 0`. -/
theorem deltaCore_normRigid [Nonempty K] [Nonempty V] (hd : 2 ≤ Fintype.card d) (hc : 0 < c)
    (hcn : c ≤ n) (hn : 2 ≤ n) (hgrp : Function.Surjective grp) (hq : ∀ g, 0 < εq g)
    (hk : ∀ g, 0 < εk g) {s : ℕ} (hF : F.Rigid d s) :
    (deltaCore n c V grp εq εk F).NormRigid d Prod.fst (Fintype.card (Chan G H K V) + s) := by
  sorry

end LinearHybrid
