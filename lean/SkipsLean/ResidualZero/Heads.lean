import SkipsLean.PositionDepth.FreeWeights
import SkipsLean.PositionDepth.GenericWeights
import SkipsLean.PositionDepth.CountAttention
import SkipsLean.EqualRows.FreeFamily

/-!
# Attention heads on the spheres

Weights of a finite family of attention heads, with a position kernel and a position bias each, for
which a direction that moves row `t` of the output at every `n` with rows on the sphere `‖n_s‖² = d`
by a multiple of `n_t` is a direction of the symmetries inside the heads. The heads may have
different widths and kernels: they are the heads of all blocks of a network. The queries are `λ Q_i`
with a large `λ`, and the attention weights of token `t` are then free variables. Moving the weight
`τ` of one head from `t` to another token `u` gives, with `a = n_t` and `b = n_u`,
`τ (1 - τ) κ (b - a) C_i + (a + τ (b - a)) Ċ_i ∈ ℝ a` up to a term `a ∑ Ċ_j`, where
`κ = a Γ̇_i(t, u) b^⊤ - a Γ̇_i(t, t) a^⊤`, so `κ = 0`, `Γ̇_i(t, u) = 0` and `Ċ_i = 0`.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d : Type*} [Fintype T] [Fintype d] [DecidableEq d]

section Helpers

open Filter
open scoped Topology

/-! ### Linear algebra on the sphere `‖v‖² = d` -/

omit [DecidableEq d] in
/-- Helper: RMSNorm with `ε = 0` fixes the rows on the sphere. -/
private theorem rmsRow_sphere_rz4 (hd : 2 ≤ Fintype.card d) {a : d → ℝ}
    (ha : a ⬝ᵥ a = Fintype.card d) : rmsRow 0 a = a := by
  have : (Fintype.card d : ℝ) ≠ 0 := by positivity
  rw [rmsRow, ha, div_self this, add_zero, Real.sqrt_one, inv_one, one_smul]

omit [DecidableEq d] in
/-- **A product that vanishes on the sphere:** if `f g = 0` for all pairs of rows on the sphere,
`f` is analytic and `g` is continuous and not `0` at one pair, then `f = 0` on the sphere. -/
private theorem sphere_trick_rz4 (hd : 2 ≤ Fintype.card d) {f g : (d → ℝ) → (d → ℝ) → ℝ}
    (hf : ∀ x : (d → ℝ) × (d → ℝ), AnalyticAt ℝ (fun x : (d → ℝ) × (d → ℝ) => f x.1 x.2) x)
    (hg : Continuous fun x : (d → ℝ) × (d → ℝ) => g x.1 x.2)
    (h : ∀ a b : d → ℝ, a ⬝ᵥ a = Fintype.card d → b ⬝ᵥ b = Fintype.card d → f a b * g a b = 0)
    {a₀ b₀ : d → ℝ} (ha₀ : a₀ ⬝ᵥ a₀ = Fintype.card d) (hb₀ : b₀ ⬝ᵥ b₀ = Fintype.card d)
    (hg₀ : g a₀ b₀ ≠ 0) {a b : d → ℝ} (ha : a ⬝ᵥ a = Fintype.card d)
    (hb : b ⬝ᵥ b = Fintype.card d) : f a b = 0 := by
  have hd0 : (Fintype.card d : ℝ) ≠ 0 := by positivity
  have hne : ∀ {v : d → ℝ}, v ⬝ᵥ v = Fintype.card d → v ≠ 0 := fun hv h0 => by
    rw [h0, zero_dotProduct] at hv
    exact hd0 hv.symm
  have hNa : ∀ v : d → ℝ, v ≠ 0 → AnalyticAt ℝ (rmsRow 0 : (d → ℝ) → d → ℝ) v := fun v hv => by
    have h0 : AnalyticAt ℝ (fun w : d → ℝ => (Matrix.of fun _ => w : Matrix Unit d ℝ)) v :=
      analyticAt_pi_iff.2 fun _ => analyticAt_id
    have h1 : AnalyticAt ℝ
        (fun w : d → ℝ => rmsNorm 0 (Matrix.of fun _ => w : Matrix Unit d ℝ)) v :=
      AnalyticAt.comp (g := rmsNorm 0)
        (f := fun w : d → ℝ => (Matrix.of fun _ => w : Matrix Unit d ℝ))
        (analyticAt_rmsNorm_zero (T := Unit) (Matrix.of fun _ => v) fun _ => hv) h0
    exact analyticAt_pi_iff.1 h1 ()
  have hNs : ∀ v : d → ℝ, v ≠ 0 → rmsRow 0 v ⬝ᵥ rmsRow 0 v = Fintype.card d := fun v hv =>
    rmsNorm_zero_dotProduct_self (T := Unit) (fun _ => v) () hv
  obtain ⟨D, hD⟩ : ∃ D : Set ((d → ℝ) × (d → ℝ)),
      D = ({0}ᶜ : Set (d → ℝ)) ×ˢ ({0}ᶜ : Set (d → ℝ)) :=
    ⟨_, rfl⟩
  have hDc : IsPreconnected D := by
    have h1 : IsPreconnected ({0}ᶜ : Set (d → ℝ)) := by
      refine (isConnected_compl_singleton_of_one_lt_rank ?_ 0).isPreconnected
      rw [rank_fun']
      exact_mod_cast hd
    rw [hD]
    exact h1.prod h1
  have hFa : AnalyticOnNhd ℝ (fun x : (d → ℝ) × (d → ℝ) => f (rmsRow 0 x.1) (rmsRow 0 x.2)) D := by
    intro x hx
    rw [hD] at hx
    have h1 : AnalyticAt ℝ (fun x : (d → ℝ) × (d → ℝ) => rmsRow 0 x.1) x :=
      (hNa x.1 hx.1).comp analyticAt_fst
    have h2 : AnalyticAt ℝ (fun x : (d → ℝ) × (d → ℝ) => rmsRow 0 x.2) x :=
      (hNa x.2 hx.2).comp analyticAt_snd
    exact (hf (rmsRow 0 x.1, rmsRow 0 x.2)).comp (f := fun x : (d → ℝ) × (d → ℝ) =>
      (rmsRow 0 x.1, rmsRow 0 x.2)) (h1.prod h2)
  have hx₀ : (a₀, b₀) ∈ D := by rw [hD]; exact ⟨hne ha₀, hne hb₀⟩
  -- near `(a₀, b₀)` the factor `g` is not `0`
  have hcont : ContinuousAt (fun x : (d → ℝ) × (d → ℝ) => g (rmsRow 0 x.1) (rmsRow 0 x.2))
      (a₀, b₀) := by
    have h1 : ContinuousAt (fun x : (d → ℝ) × (d → ℝ) => (rmsRow 0 x.1, rmsRow 0 x.2)) (a₀, b₀) :=
      ((hNa a₀ (hne ha₀)).comp (g := rmsRow 0) (f := Prod.fst) (x := (a₀, b₀))
        analyticAt_fst).continuousAt.prodMk
        ((hNa b₀ (hne hb₀)).comp (g := rmsRow 0) (f := Prod.snd) (x := (a₀, b₀))
          analyticAt_snd).continuousAt
    exact ContinuousAt.comp (g := fun x : (d → ℝ) × (d → ℝ) => g x.1 x.2) hg.continuousAt h1
  have hev : (fun x : (d → ℝ) × (d → ℝ) => f (rmsRow 0 x.1) (rmsRow 0 x.2)) =ᶠ[𝓝 (a₀, b₀)] 0 := by
    have h1 : ∀ᶠ x in 𝓝 (a₀, b₀), g (rmsRow 0 x.1) (rmsRow 0 x.2) ≠ 0 :=
      hcont.eventually_ne (by
        show g (rmsRow 0 a₀) (rmsRow 0 b₀) ≠ 0
        rwa [rmsRow_sphere_rz4 hd ha₀, rmsRow_sphere_rz4 hd hb₀])
    have h2 : ∀ᶠ x in 𝓝 (a₀, b₀), x ∈ D := by
      refine IsOpen.mem_nhds ?_ hx₀
      rw [hD]
      exact isOpen_compl_singleton.prod isOpen_compl_singleton
    filter_upwards [h1, h2] with x hx hxD
    rw [hD] at hxD
    exact (mul_eq_zero.1 (h _ _ (hNs _ hxD.1) (hNs _ hxD.2))).resolve_right hx
  have h3 := hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hDc hx₀ hev
    (show (a, b) ∈ D by rw [hD]; exact ⟨hne ha, hne hb⟩)
  simpa only [rmsRow_sphere_rz4 hd ha, rmsRow_sphere_rz4 hd hb, Pi.zero_apply] using h3

/-- Helper: the row `√d e_p`. -/
private noncomputable def ax_rz4 (p : d) : d → ℝ := Real.sqrt (Fintype.card d) • Pi.single p 1

private theorem ax_sphere_rz4 (p : d) : ax_rz4 p ⬝ᵥ ax_rz4 p = Fintype.card d := by
  simp [ax_rz4, Real.mul_self_sqrt]

private theorem ax_vecMul_rz4 (p k : d) (M : Matrix d d ℝ) :
    (ax_rz4 p ᵥ* M) k = Real.sqrt (Fintype.card d) * M p k := by
  simp [ax_rz4, smul_vecMul]

omit [DecidableEq d] in
private theorem neg_sphere_rz4 {b : d → ℝ} (hb : b ⬝ᵥ b = Fintype.card d) :
    (-b) ⬝ᵥ (-b) = (Fintype.card d : ℝ) := by
  rw [neg_dotProduct_neg, hb]

/-- Helper: if `(b - a) D ∈ ℝ a` for all rows `a`, `b` on the sphere, then `D = 0`. -/
private theorem eq_zero_of_parallel_rz4 (hd : 2 ≤ Fintype.card d) {D : Matrix d d ℝ}
    (h : ∀ a b : d → ℝ, a ⬝ᵥ a = Fintype.card d → b ⬝ᵥ b = Fintype.card d → ∀ j k,
      ((b - a) ᵥ* D) j * a k - ((b - a) ᵥ* D) k * a j = 0) : D = 0 := by
  ext p q
  obtain ⟨r, hr⟩ : ∃ r, r ≠ q := Fintype.exists_ne_of_one_lt_card (by omega) q
  have hs : 0 < Real.sqrt (Fintype.card d) := Real.sqrt_pos.2 (by positivity)
  -- the part that is odd in `b`, at `a = √d e_r` and `b = √d e_p`
  have e1 := h (ax_rz4 r) (ax_rz4 p) (ax_sphere_rz4 r) (ax_sphere_rz4 p) q r
  have e2 := h (ax_rz4 r) (-ax_rz4 p) (ax_sphere_rz4 r) (neg_sphere_rz4 (ax_sphere_rz4 p)) q r
  have hq : (ax_rz4 r : d → ℝ) q = 0 := by simp [ax_rz4, hr.symm]
  have hr' : (ax_rz4 r : d → ℝ) r = Real.sqrt (Fintype.card d) := by simp [ax_rz4]
  simp only [sub_vecMul, neg_vecMul, Pi.sub_apply, Pi.neg_apply, ax_vecMul_rz4, hq, hr',
    mul_zero, sub_zero] at e1 e2
  have e3 : Real.sqrt (Fintype.card d) * Real.sqrt (Fintype.card d) * D p q = 0 := by
    linear_combination (e1 - e2) / 2
  exact (mul_eq_zero.1 e3).resolve_left (mul_pos hs hs).ne'

/-- Helper: if `a X b^⊤ = a Y a^⊤` for all rows `a`, `b` on the sphere, then `X = 0`. -/
private theorem eq_zero_of_score_rz4 (hd : 2 ≤ Fintype.card d) {X Y : Matrix d d ℝ}
    (h : ∀ a b : d → ℝ, a ⬝ᵥ a = Fintype.card d → b ⬝ᵥ b = Fintype.card d →
      (a ᵥ* X) ⬝ᵥ b - (a ᵥ* Y) ⬝ᵥ a = 0) : X = 0 := by
  ext p q
  have hs : 0 < Real.sqrt (Fintype.card d) := Real.sqrt_pos.2 (by positivity)
  have e1 := h (ax_rz4 p) (ax_rz4 q) (ax_sphere_rz4 p) (ax_sphere_rz4 q)
  have e2 := h (ax_rz4 p) (-ax_rz4 q) (ax_sphere_rz4 p) (neg_sphere_rz4 (ax_sphere_rz4 q))
  have e4 : (ax_rz4 p ᵥ* X) ⬝ᵥ ax_rz4 q
      = Real.sqrt (Fintype.card d) * (Real.sqrt (Fintype.card d) * X p q) := by
    rw [show (ax_rz4 q : d → ℝ) = Real.sqrt (Fintype.card d) • Pi.single q 1 from rfl,
      dotProduct_smul, dotProduct_single, mul_one, ax_vecMul_rz4, smul_eq_mul]
  rw [dotProduct_neg] at e2
  have e3 : Real.sqrt (Fintype.card d) * Real.sqrt (Fintype.card d) * X p q = 0 := by
    linear_combination (e1 - e2) / 2 - e4
  exact (mul_eq_zero.1 e3).resolve_left (mul_pos hs hs).ne'

/-- Helper: **one head and one other token.** If
`a S + τ (b - a) D + τ (1 - τ) κ(a, b) (b - a) C ∈ ℝ a`, `κ(a, b) = a X b^⊤ - a Y a^⊤`, for all rows
`a`, `b` on the sphere and `τ = 0, 1, 1/2`, and `C ≠ 0`, then `X = 0` and `D = 0`. -/
private theorem oneHead_rz4 (hd : 2 ≤ Fintype.card d) {X Y C D S : Matrix d d ℝ} (hC : C ≠ 0)
    (h : ∀ a b : d → ℝ, a ⬝ᵥ a = Fintype.card d → b ⬝ᵥ b = Fintype.card d →
      ∀ τ : ℝ, |τ| ≤ 1 → ∀ j k, ((a ᵥ* S) j + τ * ((b - a) ᵥ* D) j
          + τ * (1 - τ) * ((a ᵥ* X) ⬝ᵥ b - (a ᵥ* Y) ⬝ᵥ a) * ((b - a) ᵥ* C) j) * a k
        - ((a ᵥ* S) k + τ * ((b - a) ᵥ* D) k
          + τ * (1 - τ) * ((a ᵥ* X) ⬝ᵥ b - (a ᵥ* Y) ⬝ᵥ a) * ((b - a) ᵥ* C) k) * a j = 0) :
    X = 0 ∧ D = 0 := by
  -- `τ = 1` minus `τ = 0`
  have hD : D = 0 := eq_zero_of_parallel_rz4 hd fun a b ha hb j k => by
    have e0 := h a b ha hb 0 (by simp) j k
    have e1 := h a b ha hb 1 (by simp) j k
    linear_combination e1 - e0
  refine ⟨eq_zero_of_score_rz4 (Y := Y) hd fun a b ha hb => ?_, hD⟩
  -- `τ = 1/2`: the product of `κ` and a minor of `(a, (b - a) C)`
  have hκ : ∀ a b : d → ℝ, a ⬝ᵥ a = Fintype.card d → b ⬝ᵥ b = Fintype.card d → ∀ j k,
      ((a ᵥ* X) ⬝ᵥ b - (a ᵥ* Y) ⬝ᵥ a)
        * (((b - a) ᵥ* C) j * a k - ((b - a) ᵥ* C) k * a j) = 0 := fun a b ha hb j k => by
    have e0 := h a b ha hb 0 (by simp) j k
    have e1 := h a b ha hb (1 / 2) (by rw [abs_of_pos] <;> norm_num) j k
    simp only [hD, vecMul_zero, Pi.zero_apply] at e0 e1
    linear_combination 4 * e1 - 4 * e0
  -- one minor is not zero at one pair
  obtain ⟨a₀, b₀, j, k, ha₀, hb₀, hg₀⟩ : ∃ (a₀ b₀ : d → ℝ) (j k : d), a₀ ⬝ᵥ a₀ = Fintype.card d ∧
      b₀ ⬝ᵥ b₀ = Fintype.card d ∧ ((b₀ - a₀) ᵥ* C) j * a₀ k - ((b₀ - a₀) ᵥ* C) k * a₀ j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hC (eq_zero_of_parallel_rz4 hd fun a b ha hb j k => hcon a b j k ha hb)
  have hc : ∀ (M : Matrix d d ℝ) (j : d),
      Continuous fun x : (d → ℝ) × (d → ℝ) => ((x.2 - x.1) ᵥ* M) j := fun M j => by
    simp only [vecMul, dotProduct, Pi.sub_apply]
    fun_prop
  refine sphere_trick_rz4 hd (f := fun a b => (a ᵥ* X) ⬝ᵥ b - (a ᵥ* Y) ⬝ᵥ a)
    (g := fun a b => ((b - a) ᵥ* C) j * a k - ((b - a) ᵥ* C) k * a j) (fun x => ?_)
    (by
      have := hc C j
      have := hc C k
      fun_prop) (fun a b ha hb => hκ a b ha hb j k) ha₀ hb₀ hg₀ ha hb
  have h1 : ∀ j, AnalyticAt ℝ (fun x : (d → ℝ) × (d → ℝ) => x.1 j) x := fun j =>
    analyticAt_pi_iff.1 analyticAt_fst j
  have h2 : ∀ j, AnalyticAt ℝ (fun x : (d → ℝ) × (d → ℝ) => x.2 j) x := fun j =>
    analyticAt_pi_iff.1 analyticAt_snd j
  simp only [vecMul, dotProduct]
  exact (Finset.analyticAt_fun_sum _ fun j _ => (Finset.analyticAt_fun_sum _ fun i _ =>
    (h1 i).fun_mul analyticAt_const).fun_mul (h2 j)).fun_sub
    (Finset.analyticAt_fun_sum _ fun j _ => (Finset.analyticAt_fun_sum _ fun i _ =>
    (h1 i).fun_mul analyticAt_const).fun_mul (h1 j))

/-! ### Row `t` of the derivative of the heads -/

section Row

variable {I : Type} [Fintype I]

/-- Helper: the entry `k` of row `t` of `pairHeadsDot`, with the weights `P i s` of token `t`, along
`Γ̇_i(t, s) = Γd i s` and `Ċ_i = Cd i`. -/
private def rowE_rz4 (t : T) (C : I → Matrix d d ℝ) (P : I → T → ℝ) (n : Matrix T d ℝ)
    (Γd : I → T → Matrix d d ℝ) (Cd : I → Matrix d d ℝ) (k : d) : ℝ :=
  ∑ i, (∑ s, P i s * (((n t ᵥ* Γd i s) ⬝ᵥ n s - ∑ r, P i r * ((n t ᵥ* Γd i r) ⬝ᵥ n r))
      * (n s ᵥ* C i) k)
    + ∑ s, P i s * (n s ᵥ* Cd i) k)

omit [DecidableEq d] in
/-- Helper: row `t` of `pairHeadsDot` in terms of row `t` of the weights. -/
private theorem pairHeadsDot_row_rz4 (t : T) (Γ Γd : I → T → T → Matrix d d ℝ)
    (C Cd : I → Matrix d d ℝ) (π : I → Matrix T T ℝ) (n : Matrix T d ℝ) (k : d) :
    pairHeadsDot Γ C Γd Cd π 0 n t k
      = rowE_rz4 t C (fun i s => π i t s) n (fun i s => Γd i t s) Cd k := by
  have h1 : ∀ (P : Matrix T T ℝ) (M : Matrix d d ℝ),
      (P * n * M) t k = ∑ s, P t s * (n s ᵥ* M) k := fun P M => by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rfl
  have h2 : ∀ i s, pairScoreDot Γ Γd 0 n i t s = (n t ᵥ* Γd i t s) ⬝ᵥ n s := fun i s => by
    show ((0 : d → ℝ) ᵥ* Γ i t s) ⬝ᵥ n s + (n t ᵥ* Γ i t s) ⬝ᵥ (0 : d → ℝ) + _ = _
    rw [zero_vecMul, zero_dotProduct, dotProduct_zero, zero_add, zero_add]
    rfl
  unfold pairHeadsDot rowE_rz4
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.add_apply, h1, h1]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  show π i t s * (pairScoreDot Γ Γd 0 n i t s - ∑ r, π i t r * pairScoreDot Γ Γd 0 n i t r) * _ = _
  simp only [h2, mul_assoc]

/-- Helper: the weights of token `t` when head `i₀` gives the weight `τ` to token `u` and `1 - τ`
to token `t`, and all other heads give `1` to token `t`. -/
private def moveP_rz4 [DecidableEq T] [DecidableEq I] (t u : T) (i₀ : I) (τ : ℝ) (i : I) (s : T) :
    ℝ :=
  if s = t then (if i = i₀ then 1 - τ else 1) else if s = u then (if i = i₀ then τ else 0) else 0

omit [DecidableEq d] in
/-- Helper: row `t` for these weights: `a ∑_i Ċ_i + τ (b - a) Ċ_{i₀} + τ (1 - τ) κ (b - a) C_{i₀}`,
with `a = n_t`, `b = n_u`. -/
private theorem rowE_moveP_rz4 [DecidableEq T] [DecidableEq I] {t u : T} (hu : u ≠ t) (i₀ : I)
    (τ : ℝ) (C : I → Matrix d d ℝ) (n : Matrix T d ℝ) (Γd : I → T → Matrix d d ℝ)
    (Cd : I → Matrix d d ℝ) (k : d) :
    rowE_rz4 t C (moveP_rz4 t u i₀ τ) n Γd Cd k
      = (n t ᵥ* ∑ i, Cd i) k + τ * ((n u - n t) ᵥ* Cd i₀) k
        + τ * (1 - τ) * ((n t ᵥ* Γd i₀ u) ⬝ᵥ n u - (n t ᵥ* Γd i₀ t) ⬝ᵥ n t)
          * ((n u - n t) ᵥ* C i₀) k := by
  -- a sum with these weights has two terms
  have h1 : ∀ (i : I) (f : T → ℝ), ∑ s, moveP_rz4 t u i₀ τ i s * f s
      = f t + if i = i₀ then τ * (f u - f t) else 0 := by
    intro i f
    have e : ∀ s, moveP_rz4 t u i₀ τ i s * f s
        = (if s = t then (if i = i₀ then 1 - τ else 1) * f s else 0)
          + (if s = u then (if i = i₀ then τ else 0) * f s else 0) := fun s => by
      unfold moveP_rz4
      by_cases e1 : s = t
      · subst e1
        simp [hu.symm]
      · by_cases e2 : s = u
        · simp [e2, hu]
        · simp [e1, e2]
    simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    split_ifs <;> ring
  unfold rowE_rz4
  simp only [h1]
  have h2 : (n t ᵥ* ∑ i, Cd i) k = ∑ i, (n t ᵥ* Cd i) k := by
    rw [Matrix.vecMul_sum, Finset.sum_apply]
  have h3 : ∀ i, (((n t ᵥ* Γd i t) ⬝ᵥ n t - ((n t ᵥ* Γd i t) ⬝ᵥ n t
          + if i = i₀ then τ * ((n t ᵥ* Γd i u) ⬝ᵥ n u - (n t ᵥ* Γd i t) ⬝ᵥ n t) else 0))
        * (n t ᵥ* C i) k
      + (if i = i₀ then τ * (((n t ᵥ* Γd i u) ⬝ᵥ n u - ((n t ᵥ* Γd i t) ⬝ᵥ n t
          + if i = i₀ then τ * ((n t ᵥ* Γd i u) ⬝ᵥ n u - (n t ᵥ* Γd i t) ⬝ᵥ n t) else 0))
            * (n u ᵥ* C i) k
          - ((n t ᵥ* Γd i t) ⬝ᵥ n t - ((n t ᵥ* Γd i t) ⬝ᵥ n t
          + if i = i₀ then τ * ((n t ᵥ* Γd i u) ⬝ᵥ n u - (n t ᵥ* Γd i t) ⬝ᵥ n t) else 0))
            * (n t ᵥ* C i) k) else 0)
      + ((n t ᵥ* Cd i) k + if i = i₀ then τ * ((n u ᵥ* Cd i) k - (n t ᵥ* Cd i) k) else 0))
      = (n t ᵥ* Cd i) k + if i = i₀ then τ * ((n u - n t) ᵥ* Cd i) k
        + τ * (1 - τ) * ((n t ᵥ* Γd i u) ⬝ᵥ n u - (n t ᵥ* Γd i t) ⬝ᵥ n t)
          * ((n u - n t) ᵥ* C i) k else 0 := fun i => by
    by_cases hi : i = i₀
    · simp only [hi, ite_true, sub_vecMul, Pi.sub_apply]
      ring
    · simp only [hi, ite_false]
      ring
  simp only [h3, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h2]
  ring

end Row

/-! ### Generic queries and keys for heads of different widths and kernels -/

section Generic

open MeasureTheory

variable {I : Type} {dh : I → Type} [Fintype I] [∀ i, Fintype (dh i)]

/-- Helper: the queries (`j = 0`) and the keys (`j = 1`) of all heads as one vector. -/
private abbrev QKVec_rz4 (dh : I → Type) (d : Type*) := (Fin 2 × (Σ i, dh i) × d) → ℝ

private def vecIn_rz4 (j : Fin 2) (x : QKVec_rz4 dh d) (i : I) : Matrix d (dh i) ℝ :=
  Matrix.of fun a k => x (j, ⟨i, k⟩, a)

omit [DecidableEq d] in
private theorem analytic_entry_rz4 (p : Fin 2 × (Σ i, dh i) × d) :
    AnalyticOnNhd ℝ (fun x : QKVec_rz4 dh d => x p) Set.univ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 × (Σ i, dh i) × d => ℝ) p).analyticOnNhd _

omit [DecidableEq d] in
/-- Helper: at almost all weights the minor of the matrix `j` of head `i` on the rows `ρ` is not
zero. -/
private theorem ae_minor_rz4 (i : I) [DecidableEq (dh i)] (ρ : dh i ↪ d) (j : Fin 2) :
    ∀ᵐ x : QKVec_rz4 dh d, (Matrix.of fun k k' : dh i => x (j, ⟨i, k⟩, ρ k')).det ≠ 0 := by
  classical
  refine ae_ne_zero_of_analytic volume ?_
    ⟨fun p => if ∃ k : dh i, p.2.1 = ⟨i, k⟩ ∧ p.2.2 = ρ k then 1 else 0, ?_⟩
  · simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun k _ => analytic_entry_rz4 _)
  · have h1 : (Matrix.of fun k k' : dh i =>
        if ∃ k₁ : dh i, (⟨i, k⟩ : Σ i, dh i) = ⟨i, k₁⟩ ∧ ρ k' = ρ k₁ then (1 : ℝ) else 0) = 1 := by
      ext k k'
      simp [Matrix.one_apply, ρ.injective.eq_iff, eq_comm]
    show (Matrix.of fun k k' : dh i =>
        if ∃ k₁ : dh i, (⟨i, k⟩ : Σ i, dh i) = ⟨i, k₁⟩ ∧ ρ k' = ρ k₁ then (1 : ℝ) else 0).det ≠ 0
    rw [h1, Matrix.det_one]
    exact one_ne_zero

omit [Fintype T] in
/-- Helper: at almost all queries and keys the matrices `Γ_i(t, s)` and `Γ_i(s, t)^⊤` of all heads
are linearly independent over `ℚ`, for two tokens where no kernel vanishes (the proof of
`ae_linearIndependent_kernelProd`, for a family of widths and kernels). -/
private theorem ae_linearIndependent_pair_rz4 [∀ i, Nonempty (dh i)] (hd : 2 ≤ Fintype.card d)
    (K : ∀ i, T → T → Matrix (dh i) (dh i) ℝ) (t s : T) (hA : ∀ i, K i t s ≠ 0)
    (hB : ∀ i, K i s t ≠ 0) :
    ∀ᵐ x : QKVec_rz4 dh d, LinearIndependent ℚ
      (Sum.elim (fun i => kernelProd (K i) (vecIn_rz4 0 x i) (vecIn_rz4 1 x i) t s)
        fun i => (kernelProd (K i) (vecIn_rz4 0 x i) (vecIn_rz4 1 x i) s t)ᵀ) := by
  classical
  obtain ⟨p, q, hpq⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card d)
  obtain ⟨c, hcdef⟩ : ∃ c : I → ℝ, c = fun i => (Real.sqrt (Fintype.card (dh i)))⁻¹ := ⟨_, rfl⟩
  have hc : ∀ i, c i ≠ 0 := fun i => by
    rw [hcdef]
    exact inv_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  let G : QKVec_rz4 dh d → I ⊕ I → Matrix d d ℝ := fun x => Sum.elim
    (fun i => kernelProd (K i) (vecIn_rz4 0 x i) (vecIn_rz4 1 x i) t s)
    fun i => (kernelProd (K i) (vecIn_rz4 0 x i) (vecIn_rz4 1 x i) s t)ᵀ
  -- the entry `(a, b)` of a product
  let P : (i : I) → Matrix (dh i) (dh i) ℝ → d → d → QKVec_rz4 dh d → ℝ := fun i M a b x =>
    ∑ j, (∑ l, x (0, ⟨i, l⟩, a) * M l j) * x (1, ⟨i, j⟩, b)
  -- the entry `(a, b)` of a rational relation
  let E : (I ⊕ I → ℚ) → d → d → QKVec_rz4 dh d → ℝ := fun g a b x =>
    ∑ i, ((g (Sum.inl i) : ℝ) * (c i * P i (K i t s) a b x)
      + (g (Sum.inr i) : ℝ) * (c i * P i (K i s t) b a x))
  have hentry : ∀ g x a b, (∑ r, g r • G x r) a b = E g a b x := by
    intro g x a b
    rw [Matrix.sum_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [G, P, Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, Matrix.transpose_apply,
      kernelProd, Matrix.mul_apply, smul_eq_mul, vecIn_rz4, Matrix.of_apply, Rat.smul_def, hcdef]
  have hana : ∀ g a b, AnalyticOnNhd ℝ (E g a b) Set.univ := by
    intro g a b
    have h1 : ∀ (i : I) (M : Matrix (dh i) (dh i) ℝ) (a b : d),
        AnalyticOnNhd ℝ (P i M a b) Set.univ := fun i M a b =>
      Finset.analyticOnNhd_fun_sum _ fun j _ =>
        (Finset.analyticOnNhd_fun_sum _ fun l _ =>
          (analytic_entry_rz4 _).mul analyticOnNhd_const).mul (analytic_entry_rz4 _)
    exact Finset.analyticOnNhd_fun_sum _ fun i _ =>
      (analyticOnNhd_const.mul (analyticOnNhd_const.mul (h1 i _ a b))).add
        (analyticOnNhd_const.mul (analyticOnNhd_const.mul (h1 i _ b a)))
  -- the witness: one nonzero query entry in row `p`, one nonzero key entry in row `q`
  let wit : (i₀ : I) → dh i₀ → dh i₀ → QKVec_rz4 dh d := fun i₀ k₀ k₁ r =>
    if r = (0, ⟨i₀, k₀⟩, p) ∨ r = (1, ⟨i₀, k₁⟩, q) then 1 else 0
  have w0 : ∀ i₀ k₀ k₁ r a, wit i₀ k₀ k₁ (0, r, a) = if r = ⟨i₀, k₀⟩ ∧ a = p then 1 else 0 := by
    intro i₀ k₀ k₁ r a
    simp [wit, Prod.ext_iff]
  have w1 : ∀ i₀ k₀ k₁ r a, wit i₀ k₀ k₁ (1, r, a) = if r = ⟨i₀, k₁⟩ ∧ a = q then 1 else 0 := by
    intro i₀ k₀ k₁ r a
    simp [wit, Prod.ext_iff]
  have hs0 : ∀ i₀ k₀ k₁ i (M : Matrix (dh i) (dh i) ℝ) a b, i ≠ i₀ ∨ a ≠ p ∨ b ≠ q →
      P i M a b (wit i₀ k₀ k₁) = 0 := by
    intro i₀ k₀ k₁ i M a b h
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases h with h | h | h
    · rw [w1, ite_eq_right (fun e => h (congrArg Sigma.fst e.1)), mul_zero]
    · rw [Finset.sum_eq_zero fun l _ => by rw [w0, ite_eq_right (fun e => h e.2), zero_mul],
        zero_mul]
    · rw [w1, ite_eq_right (fun e => h e.2), mul_zero]
  have hs1 : ∀ i₀ k₀ k₁ (M : Matrix (dh i₀) (dh i₀) ℝ),
      P i₀ M p q (wit i₀ k₀ k₁) = M k₀ k₁ := by
    intro i₀ k₀ k₁ M
    simp only [P, w0, w1]
    rw [Finset.sum_eq_single k₁ (fun j _ hj => by simp [hj]) (by simp),
      Finset.sum_eq_single k₀ (fun l _ hl => by simp [hl]) (by simp)]
    simp
  have hqp : q ≠ p := hpq.symm
  -- one rational relation at a time
  have hrel : ∀ g : I ⊕ I → ℚ, g ≠ 0 → ∀ᵐ x : QKVec_rz4 dh d, ∑ r, g r • G x r ≠ 0 := by
    intro g hg
    -- a head with a nonzero coefficient
    obtain ⟨i₀, hi₀⟩ : ∃ i, g (Sum.inl i) ≠ 0 ∨ g (Sum.inr i) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hg (funext fun r => by rcases r with i | i; exacts [(hcon i).1, (hcon i).2])
    have hex : ∀ M : Matrix (dh i₀) (dh i₀) ℝ, M ≠ 0 → ∃ k₀ k₁, M k₀ k₁ ≠ 0 := by
      intro M hM
      by_contra hcon
      push Not at hcon
      exact hM (Matrix.ext hcon)
    rcases hi₀ with h | h
    · obtain ⟨k₀, k₁, hk⟩ := hex _ (hA i₀)
      have := ae_ne_zero_of_analytic volume (hana g p q) ⟨wit i₀ k₀ k₁, by
        show ∑ i, _ ≠ 0
        rw [Finset.sum_eq_single i₀ (fun i _ hi => by
          rw [hs0 _ _ _ _ _ _ _ (Or.inl hi), hs0 _ _ _ _ _ _ _ (Or.inl hi)]; ring) (by simp),
          hs1, hs0 _ _ _ _ _ _ _ (Or.inr (Or.inl hqp)), mul_zero, mul_zero, add_zero]
        exact mul_ne_zero (Rat.cast_ne_zero.2 h) (mul_ne_zero (hc i₀) hk)⟩
      filter_upwards [this] with x hx h0
      exact hx (by rw [← hentry g x p q, h0]; rfl)
    · obtain ⟨k₀, k₁, hk⟩ := hex _ (hB i₀)
      have := ae_ne_zero_of_analytic volume (hana g q p) ⟨wit i₀ k₀ k₁, by
        show ∑ i, _ ≠ 0
        rw [Finset.sum_eq_single i₀ (fun i _ hi => by
          rw [hs0 _ _ _ _ _ _ _ (Or.inl hi), hs0 _ _ _ _ _ _ _ (Or.inl hi)]; ring) (by simp),
          hs1, hs0 _ _ _ _ _ _ _ (Or.inr (Or.inl hqp)), mul_zero, mul_zero, zero_add]
        exact mul_ne_zero (Rat.cast_ne_zero.2 h) (mul_ne_zero (hc i₀) hk)⟩
      filter_upwards [this] with x hx h0
      exact hx (by rw [← hentry g x q p, h0]; rfl)
  -- all rational relations together
  have hall : ∀ᵐ x : QKVec_rz4 dh d, ∀ g : I ⊕ I → ℚ, g ≠ 0 → ∑ r, g r • G x r ≠ 0 := by
    rw [ae_all_iff]
    intro g
    by_cases hg : g = 0
    · exact Filter.Eventually.of_forall fun x h => absurd hg h
    · filter_upwards [hrel g hg] with x hx _
      exact hx
  filter_upwards [hall] with x hx
  rw [Fintype.linearIndependent_iff]
  intro g h0
  by_contra hcon
  push Not at hcon
  obtain ⟨r, hr⟩ := hcon
  exact hx g (fun e => hr (congrFun e r)) h0

omit [DecidableEq d] in
/-- Helper: a matrix with as many columns as its rank has a left inverse. -/
private theorem exists_left_inv_rz4 {m : Type} [Fintype m] [DecidableEq m] {M : Matrix d m ℝ}
    (h : M.rank = Fintype.card m) : ∃ M' : Matrix m d ℝ, M' * M = 1 :=
  Matrix.vecMul_surjective_iff_exists_left_inverse.1
    (Matrix.vecMul_surjective_iff_rank_eq_card.2 h)

/-- Helper: **generic queries and keys** of all heads: they have left inverses, and for any two
different tokens the matrices `Γ_i(t, s)` and `Γ_i(s, t)^⊤` are linearly independent over `ℚ`. -/
private theorem exists_queries_keys_rz4 [∀ i, DecidableEq (dh i)] [∀ i, Nonempty (dh i)]
    (hd : 2 ≤ Fintype.card d) (hdh : ∀ i, Fintype.card (dh i) ≤ Fintype.card d)
    (K : ∀ i, T → T → Matrix (dh i) (dh i) ℝ) (hK : ∀ i t s, t ≠ s → K i t s ≠ 0) :
    ∃ Q Km : ∀ i, Matrix d (dh i) ℝ, (∀ i, ∃ M : Matrix (dh i) d ℝ, M * Q i = 1) ∧
      (∀ i, ∃ M : Matrix (dh i) d ℝ, M * Km i = 1) ∧ ∀ t s, t ≠ s → LinearIndependent ℚ
        (Sum.elim (fun i => kernelProd (K i) (Q i) (Km i) t s)
          fun i => (kernelProd (K i) (Q i) (Km i) s t)ᵀ) := by
  classical
  have ρ : ∀ i, dh i ↪ d := fun i => (Function.Embedding.nonempty_of_card_le (hdh i)).some
  have h1 : ∀ᵐ x : QKVec_rz4 dh d, ∀ (j : Fin 2) (i : I),
      (Matrix.of fun k k' : dh i => x (j, ⟨i, k⟩, ρ i k')).det ≠ 0 :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun i => ae_minor_rz4 i (ρ i) j
  have h2 : ∀ᵐ x : QKVec_rz4 dh d, ∀ t s, t ≠ s → LinearIndependent ℚ
      (Sum.elim (fun i => kernelProd (K i) (vecIn_rz4 0 x i) (vecIn_rz4 1 x i) t s)
        fun i => (kernelProd (K i) (vecIn_rz4 0 x i) (vecIn_rz4 1 x i) s t)ᵀ) := by
    refine ae_all_iff.2 fun t => ae_all_iff.2 fun s => ?_
    by_cases hts : t = s
    · exact Filter.Eventually.of_forall fun x h => absurd hts h
    · filter_upwards [ae_linearIndependent_pair_rz4 hd K t s (fun i => hK i t s hts)
        fun i => hK i s t (Ne.symm hts)] with x hx _
      exact hx
  obtain ⟨x, hx1, hx2⟩ := (h1.and h2).exists
  -- an invertible minor gives the rank `d_h`
  have hr : ∀ j i, (vecIn_rz4 j x i).rank = Fintype.card (dh i) := fun j i => by
    refine le_antisymm (Matrix.rank_le_card_width _) ?_
    have h2 := Matrix.rank_of_isUnit _
      ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hx1 j i)))
    have h3 : (Matrix.of fun k k' : dh i => x (j, ⟨i, k⟩, ρ i k'))
        = ((1 : Matrix d d ℝ).submatrix (ρ i) id * vecIn_rz4 j x i)ᵀ := by
      ext k k'
      simp [Matrix.mul_apply, Matrix.one_apply, vecIn_rz4]
    rw [← h2, h3, Matrix.rank_transpose]
    exact Matrix.rank_mul_le_right _ _
  exact ⟨vecIn_rz4 0 x, vecIn_rz4 1 x, fun i => exists_left_inv_rz4 (hr 0 i),
    fun i => exists_left_inv_rz4 (hr 1 i), hx2⟩

private theorem coordValues_transpose_mul_rz4 {m : Type} [Fintype m] [DecidableEq m]
    (J : m ↪ d) : (coordValues J)ᵀ * coordValues J = 1 := by
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [coordValues, Matrix.transpose_apply, Matrix.of_apply]
  simp [J.injective.eq_iff, eq_comm]

end Generic

/-! ### The condition in row `t`, as linear maps of the direction -/

section Maps

variable {I : Type} [Fintype I]

omit [DecidableEq d] in
/-- Helper: `rowE_rz4` is linear in the direction `(Γ̇, Ċ)`. -/
private theorem rowE_comb_rz4 (t : T) (C : I → Matrix d d ℝ) (P : I → T → ℝ) (n : Matrix T d ℝ)
    (Γd Γd' : I → T → Matrix d d ℝ) (Cd Cd' : I → Matrix d d ℝ) (x y : ℝ) (k : d) :
    rowE_rz4 t C P n (fun i s => x • Γd i s + y • Γd' i s) (fun i => x • Cd i + y • Cd' i) k
      = x * rowE_rz4 t C P n Γd Cd k + y * rowE_rz4 t C P n Γd' Cd' k := by
  have h : ∀ (i : I) (f g : T → ℝ), ∑ s, P i s * (x * f s + y * g s)
      = x * ∑ s, P i s * f s + y * ∑ s, P i s * g s := fun i f g => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  unfold rowE_rz4
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [vecMul_add, vecMul_smul, add_dotProduct, smul_dotProduct, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, h]
  have h2 : ∀ (a a' b b' c : ℝ), (x * a + y * a' - (x * b + y * b')) * c
      = x * ((a - b) * c) + y * ((a' - b') * c) := fun _ _ _ _ _ => by ring
  simp only [h2, h]
  ring

variable {dh : I → Type} [∀ i, Fintype (dh i)]

/-- Helper: the directions `((Ẇ_Q, Ẇ_K), (V̇, Ȯ))` of all heads. -/
private abbrev Dir_rz4 (dh : I → Type) (d : Type*) :=
  ∀ i, (Matrix d (dh i) ℝ × Matrix d (dh i) ℝ) × (Matrix d (dh i) ℝ × Matrix (dh i) d ℝ)

/-- Helper: `α Ẇ_Q K(t, s) W_K^⊤ + β W_Q K(t, s) Ẇ_K^⊤`, over `√d_h`. -/
private noncomputable def gd_rz4 (K : ∀ i, T → T → Matrix (dh i) (dh i) ℝ)
    (Q Km : ∀ i, Matrix d (dh i) ℝ) (t : T) (α β : ℝ) (ψ : Dir_rz4 dh d) (i : I) (s : T) :
    Matrix d d ℝ :=
  α • kernelProd (K i) (ψ i).1.1 (Km i) t s + β • kernelProd (K i) (Q i) (ψ i).1.2 t s

/-- Helper: `α (V̇ O + V Ȯ)`. -/
private def cd_rz4 (V : ∀ i, Matrix d (dh i) ℝ) (O : ∀ i, Matrix (dh i) d ℝ) (α : ℝ)
    (ψ : Dir_rz4 dh d) (i : I) : Matrix d d ℝ :=
  α • ((ψ i).2.1 * O i + V i * (ψ i).2.2)

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype I] in
private theorem gd_comb_rz4 (K : ∀ i, T → T → Matrix (dh i) (dh i) ℝ)
    (Q Km : ∀ i, Matrix d (dh i) ℝ) (t : T) (α β x y : ℝ) (ψ φ : Dir_rz4 dh d) :
    gd_rz4 K Q Km t α β (x • ψ + y • φ)
      = fun i s => x • gd_rz4 K Q Km t α β ψ i s + y • gd_rz4 K Q Km t α β φ i s := by
  funext i s
  have e1 : ((x • ψ + y • φ) i).1.1 = x • (ψ i).1.1 + y • (φ i).1.1 := rfl
  have e2 : ((x • ψ + y • φ) i).1.2 = x • (ψ i).1.2 + y • (φ i).1.2 := rfl
  simp only [gd_rz4, kernelProd, e1, e2, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.transpose_add, Matrix.transpose_smul]
  module

omit [Fintype d] [DecidableEq d] [Fintype I] in
private theorem cd_comb_rz4 (V : ∀ i, Matrix d (dh i) ℝ) (O : ∀ i, Matrix (dh i) d ℝ)
    (α x y : ℝ) (ψ φ : Dir_rz4 dh d) :
    cd_rz4 V O α (x • ψ + y • φ) = fun i => x • cd_rz4 V O α ψ i + y • cd_rz4 V O α φ i := by
  funext i
  have e1 : ((x • ψ + y • φ) i).2.1 = x • (ψ i).2.1 + y • (φ i).2.1 := rfl
  have e2 : ((x • ψ + y • φ) i).2.2 = x • (ψ i).2.2 + y • (φ i).2.2 := rfl
  simp only [cd_rz4, e1, e2, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul]
  module

/-- Helper: the minors of row `t` of the derivative and of `n_t`: they vanish when the row is a
multiple of `n_t`. -/
private noncomputable def minor_rz4 (K : ∀ i, T → T → Matrix (dh i) (dh i) ℝ)
    (Q Km V : ∀ i, Matrix d (dh i) ℝ) (O : ∀ i, Matrix (dh i) d ℝ) (t : T) (P : I → T → ℝ)
    (n : Matrix T d ℝ) (α β : ℝ) (ψ : Dir_rz4 dh d) (q : d × d) : ℝ :=
  rowE_rz4 t (fun i => V i * O i) P n (gd_rz4 K Q Km t α β ψ) (cd_rz4 V O α ψ) q.1 * n t q.2
    - rowE_rz4 t (fun i => V i * O i) P n (gd_rz4 K Q Km t α β ψ) (cd_rz4 V O α ψ) q.2 * n t q.1

omit [DecidableEq d] in
private theorem minor_comb_rz4 (K : ∀ i, T → T → Matrix (dh i) (dh i) ℝ)
    (Q Km V : ∀ i, Matrix d (dh i) ℝ) (O : ∀ i, Matrix (dh i) d ℝ) (t : T) (P : I → T → ℝ)
    (n : Matrix T d ℝ) (α β x y : ℝ) (ψ φ : Dir_rz4 dh d) :
    minor_rz4 K Q Km V O t P n α β (x • ψ + y • φ)
      = x • minor_rz4 K Q Km V O t P n α β ψ + y • minor_rz4 K Q Km V O t P n α β φ := by
  funext q
  simp only [minor_rz4, gd_comb_rz4, cd_comb_rz4, rowE_comb_rz4, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

omit [DecidableEq d] in
/-- Helper: the minors have degree `1` in `λ`. -/
private theorem minor_affine_rz4 (K : ∀ i, T → T → Matrix (dh i) (dh i) ℝ)
    (Q Km V : ∀ i, Matrix d (dh i) ℝ) (O : ∀ i, Matrix (dh i) d ℝ) (t : T) (P : I → T → ℝ)
    (n : Matrix T d ℝ) (lam : ℝ) (ψ : Dir_rz4 dh d) :
    minor_rz4 K Q Km V O t P n 1 0 ψ + lam • minor_rz4 K Q Km V O t P n 0 1 ψ
      = minor_rz4 K Q Km V O t P n 1 lam ψ := by
  have e1 : gd_rz4 K Q Km t 1 lam ψ
      = fun i s => (1 : ℝ) • gd_rz4 K Q Km t 1 0 ψ i s + lam • gd_rz4 K Q Km t 0 1 ψ i s := by
    funext i s
    simp only [gd_rz4]
    module
  have e2 : cd_rz4 V O 1 ψ
      = fun i => (1 : ℝ) • cd_rz4 V O 1 ψ i + lam • cd_rz4 V O 0 ψ i := by
    funext i
    simp only [cd_rz4]
    module
  have e3 : ∀ k, rowE_rz4 t (fun i => V i * O i) P n (gd_rz4 K Q Km t 1 lam ψ) (cd_rz4 V O 1 ψ) k
      = 1 * rowE_rz4 t (fun i => V i * O i) P n (gd_rz4 K Q Km t 1 0 ψ) (cd_rz4 V O 1 ψ) k
        + lam * rowE_rz4 t (fun i => V i * O i) P n (gd_rz4 K Q Km t 0 1 ψ) (cd_rz4 V O 0 ψ) k :=
    fun k => by
      rw [← rowE_comb_rz4, ← e1, ← e2]
  funext q
  simp only [minor_rz4, e3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Helper: the minors as a linear map of the direction. -/
private noncomputable def minorL_rz4 (K : ∀ i, T → T → Matrix (dh i) (dh i) ℝ)
    (Q Km V : ∀ i, Matrix d (dh i) ℝ) (O : ∀ i, Matrix (dh i) d ℝ) (t : T) (P : I → T → ℝ)
    (n : Matrix T d ℝ) (α β : ℝ) : Dir_rz4 dh d →ₗ[ℝ] (d × d → ℝ) where
  toFun := minor_rz4 K Q Km V O t P n α β
  map_add' ψ φ := by
    have h := minor_comb_rz4 K Q Km V O t P n α β 1 1 ψ φ
    simpa only [one_smul] using h
  map_smul' c ψ := by
    have h := minor_comb_rz4 K Q Km V O t P n α β c 0 ψ 0
    simpa only [zero_smul, add_zero, RingHom.id_apply] using h

/-! ### Row `t` of the weights, from the free variables -/

variable [DecidableEq T] {sees : T → T → Prop} [DecidableRel sees]

/-- Helper: row `t` of the weights with the entries `y` off the diagonal and the sum `1`. -/
private noncomputable def rowOf_rz4 (t : T) (y : I → OffDiag sees → ℝ) (i : I) (s : T) : ℝ :=
  (if h : t ≠ s ∧ sees t s then y i ⟨(t, s), h⟩ else 0)
    + if s = t then 1 - ∑ r, (if h : t ≠ r ∧ sees t r then y i ⟨(t, r), h⟩ else 0) else 0

omit [Fintype I] in
/-- Helper: a row with the sum `1` that is `0` where the mask excludes is `rowOf_rz4` of its entries
off the diagonal. -/
private theorem rowOf_eq_rz4 (t : T) (y : I → OffDiag sees → ℝ) (P : I → T → ℝ)
    (h1 : ∀ i, ∑ s, P i s = 1) (h0 : ∀ i s, ¬ sees t s → s ≠ t → P i s = 0)
    (hy : ∀ i s (h : t ≠ s ∧ sees t s), y i ⟨(t, s), h⟩ = P i s) : rowOf_rz4 t y = P := by
  funext i s
  have e : ∀ r, (if h : t ≠ r ∧ sees t r then y i ⟨(t, r), h⟩ else 0)
      = P i r - if r = t then P i r else 0 := fun r => by
    by_cases hr : r = t
    · subst hr
      simp
    · by_cases hs : sees t r
      · rw [dite_eq_left ⟨Ne.symm hr, hs⟩, hy, ite_eq_right hr, sub_zero]
      · rw [dite_eq_right (fun h => hs h.2), ite_eq_right hr, h0 i r hs hr, sub_zero]
  unfold rowOf_rz4
  simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h1]
  split_ifs with hs
  · rw [hs]; ring
  · ring

omit [Fintype I] in
/-- Helper: `rowOf_rz4` is analytic in the free variables. -/
private theorem anY_rz4 {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : Y → I → OffDiag sees → ℝ} {x : Y} (hf : ∀ i p, AnalyticAt ℝ
      (fun x => f x i p) x) (t : T) (i : I) (s : T) :
    AnalyticAt ℝ (fun x => rowOf_rz4 t (f x) i s) x := by
  have h1 : ∀ r, AnalyticAt ℝ
      (fun x => if h : t ≠ r ∧ sees t r then f x i ⟨(t, r), h⟩ else 0) x := fun r => by
    by_cases h : t ≠ r ∧ sees t r
    · simp only [dite_eq_left h]
      exact hf i _
    · simp only [dite_eq_right h]
      exact analyticAt_const
  unfold rowOf_rz4
  refine (h1 s).fun_add ?_
  by_cases hs : s = t
  · simp only [ite_eq_left hs]
    exact analyticAt_const.fun_sub (Finset.analyticAt_fun_sum _ fun r _ => h1 r)
  · simp only [ite_eq_right hs]
    exact analyticAt_const

omit [DecidableEq d] in
/-- Helper: the minors are analytic in the hidden state and the free weights. -/
private theorem analyticAt_minor_rz4 (K : ∀ i, T → T → Matrix (dh i) (dh i) ℝ)
    (Q Km V : ∀ i, Matrix d (dh i) ℝ) (O : ∀ i, Matrix (dh i) d ℝ) (t : T) (α β : ℝ)
    (ψ : Dir_rz4 dh d) (x : Matrix T d ℝ × (I → OffDiag sees → ℝ)) (hx : ∀ s, x.1 s ≠ 0) :
    AnalyticAt ℝ (fun x : Matrix T d ℝ × (I → OffDiag sees → ℝ) =>
      minor_rz4 K Q Km V O t (rowOf_rz4 t x.2) (chi0 true x.1) α β ψ) x := by
  have hn : ∀ s j, AnalyticAt ℝ (fun x : Matrix T d ℝ × (I → OffDiag sees → ℝ) =>
      chi0 true x.1 s j) x := fun s j => by
    have h1 : AnalyticAt ℝ (fun x : Matrix T d ℝ × (I → OffDiag sees → ℝ) => chi0 true x.1) x :=
      AnalyticAt.comp (g := rmsNorm 0)
        (f := fun x : Matrix T d ℝ × (I → OffDiag sees → ℝ) => x.1)
        (analyticAt_rmsNorm_zero x.1 hx) analyticAt_fst
    exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h1 s) j
  have hP : ∀ i s, AnalyticAt ℝ (fun x : Matrix T d ℝ × (I → OffDiag sees → ℝ) =>
      rowOf_rz4 t x.2 i s) x := fun i s =>
    anY_rz4 (f := fun x : Matrix T d ℝ × (I → OffDiag sees → ℝ) => x.2) (fun i p => by
      have h1 : AnalyticAt ℝ (fun x : Matrix T d ℝ × (I → OffDiag sees → ℝ) => x.2) x :=
        analyticAt_snd
      exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h1 i) p) t i s
  have hv : ∀ s (M : Matrix d d ℝ) k, AnalyticAt ℝ
      (fun x : Matrix T d ℝ × (I → OffDiag sees → ℝ) => (chi0 true x.1 s ᵥ* M) k) x :=
    fun s M k => Finset.analyticAt_fun_sum _ fun j _ => (hn s j).fun_mul analyticAt_const
  have hq : ∀ s (M : Matrix d d ℝ), AnalyticAt ℝ (fun x : Matrix T d ℝ × (I → OffDiag sees → ℝ) =>
      (chi0 true x.1 t ᵥ* M) ⬝ᵥ chi0 true x.1 s) x :=
    fun s M => Finset.analyticAt_fun_sum _ fun j _ => (hv t M j).fun_mul (hn s j)
  have hr : ∀ k, AnalyticAt ℝ (fun x : Matrix T d ℝ × (I → OffDiag sees → ℝ) =>
      rowE_rz4 t (fun i => V i * O i) (rowOf_rz4 t x.2) (chi0 true x.1) (gd_rz4 K Q Km t α β ψ)
        (cd_rz4 V O α ψ) k) x := fun k =>
    Finset.analyticAt_fun_sum _ fun i _ => (Finset.analyticAt_fun_sum _ fun s _ =>
      (hP i s).fun_mul (((hq s _).fun_sub (Finset.analyticAt_fun_sum _ fun r _ =>
        (hP i r).fun_mul (hq r _))).fun_mul (hv s _ k))).fun_add
      (Finset.analyticAt_fun_sum _ fun s _ => (hP i s).fun_mul (hv s _ k))
  exact analyticAt_pi_iff.2 fun q => ((hr q.1).fun_mul (hn t q.2)).fun_sub
    ((hr q.2).fun_mul (hn t q.1))

end Maps

/-! ### The directions left when the weights are free -/

section Free

variable {I : Type} [Fintype I] {dh : I → Type} [∀ i, Fintype (dh i)] [DecidableEq T]
  {sees : T → T → Prop} [DecidableRel sees]

/-- Helper: if the minors vanish at every hidden state without zero rows and for all free weights,
then `Γ̇_i(t, u) = 0` for every other token `u` that `t` sees, and `Ċ_i = 0`. -/
private theorem products_rz4 (hd : 2 ≤ Fintype.card d)
    (K : ∀ i, T → T → Matrix (dh i) (dh i) ℝ) (Q Km V : ∀ i, Matrix d (dh i) ℝ)
    (O : ∀ i, Matrix (dh i) d ℝ) (hC : ∀ i, V i * O i ≠ 0) (t : T) (ψ : Dir_rz4 dh d)
    (h : ∀ h : Matrix T d ℝ, (∀ s, h s ≠ 0) →
      ∀ y ∈ Metric.ball (0 : I → OffDiag sees → ℝ) 2,
        minor_rz4 K Q Km V O t (rowOf_rz4 t y) (chi0 true h) 1 1 ψ = 0)
    (i : I) (u : T) (hu : u ≠ t) (hs : sees t u) :
    gd_rz4 K Q Km t 1 1 ψ i u = 0 ∧ cd_rz4 V O 1 ψ i = 0 := by
  classical
  have hd0 : (Fintype.card d : ℝ) ≠ 0 := by positivity
  refine oneHead_rz4 hd (Y := gd_rz4 K Q Km t 1 1 ψ i t) (S := ∑ i, cd_rz4 V O 1 ψ i) (hC i)
    fun a b ha hb τ hτ j k => ?_
  -- the hidden state with `n_t = a`, `n_u = b`
  let n : Matrix T d ℝ := Matrix.of fun s => if s = u then b else a
  have hn : ∀ s, n s ⬝ᵥ n s = Fintype.card d := fun s => by
    show (if s = u then b else a) ⬝ᵥ (if s = u then b else a) = _
    split_ifs
    · exact hb
    · exact ha
  have hn0 : ∀ s, n s ≠ 0 := fun s h0 => by
    have h1 := hn s
    rw [h0, zero_dotProduct] at h1
    exact hd0 h1.symm
  have hχ : chi0 true n = n := by
    funext s
    exact rmsRow_sphere_rz4 hd (hn s)
  have hnt : n t = a := ite_eq_right hu.symm
  have hnu : n u = b := ite_eq_left rfl
  -- the weights of `moveP_rz4` are free weights
  let y : I → OffDiag sees → ℝ := fun i' p => if p.1.1 = t then moveP_rz4 t u i τ i' p.1.2 else 0
  have hy : y ∈ Metric.ball (0 : I → OffDiag sees → ℝ) 2 := by
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i' =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => ?_) one_lt_two
    show |if p.1.1 = t then moveP_rz4 t u i τ i' p.1.2 else 0| ≤ 1
    by_cases h1 : p.1.1 = t
    · have h2 : p.1.2 ≠ t := fun e => p.2.1 (h1.trans e.symm)
      rw [ite_eq_left h1, moveP_rz4, ite_eq_right h2]
      split_ifs
      · exact hτ
      · simp
      · simp
    · rw [ite_eq_right h1, abs_zero]
      exact zero_le_one
  have hrow : rowOf_rz4 t y = moveP_rz4 t u i τ := by
    refine rowOf_eq_rz4 t y _ (fun i' => ?_) (fun i' s hs' hst => ?_) fun i' s h' => ?_
    · have e : ∀ s, moveP_rz4 t u i τ i' s = (if s = t then (if i' = i then 1 - τ else 1) else 0)
          + if s = u then (if i' = i then τ else 0) else 0 := fun s => by
        unfold moveP_rz4
        by_cases e1 : s = t
        · subst e1
          simp [hu.symm]
        · simp [e1]
      simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      split_ifs <;> ring
    · unfold moveP_rz4
      rw [ite_eq_right hst, ite_eq_right (fun e => hs' (by rw [e]; exact hs))]
    · exact ite_eq_left rfl
  have key := congrFun (h n hn0 y hy) (j, k)
  rw [hχ, hrow] at key
  simp only [minor_rz4, rowE_moveP_rz4 hu, hnt, hnu] at key
  exact key

end Free

/-! ### The dimension inside a head -/

section Dimension

omit [Fintype T] [DecidableEq d] in
/-- Helper: if `P` has a left inverse and `Q` a right inverse, then `p Q + P q = 0` only for
`p = P G`, `q = -G Q`. -/
private theorem factor_rz4 {m : Type} [Fintype m] [DecidableEq m]
    {P p : Matrix d m ℝ} {Q q : Matrix m d ℝ} {P' : Matrix m d ℝ} {Q' : Matrix d m ℝ}
    (hP : P' * P = 1) (hQ : Q * Q' = 1) (h : p * Q + P * q = 0) :
    ∃ G : Matrix m m ℝ, p = P * G ∧ q = -(G * Q) := by
  have h1 := congrArg (· * Q') h
  simp only [Matrix.add_mul, Matrix.mul_assoc, hQ, Matrix.mul_one, Matrix.zero_mul] at h1
  have h2 : p = -(P * (q * Q')) := eq_neg_of_add_eq_zero_left h1
  refine ⟨-(q * Q'), by rw [Matrix.mul_neg]; exact h2, ?_⟩
  rw [h2] at h
  have h3 := congrArg (P' * ·) h
  simp only [Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_zero] at h3
  rw [← Matrix.mul_assoc P', ← Matrix.mul_assoc P', ← Matrix.mul_assoc P', hP, Matrix.one_mul,
    Matrix.one_mul] at h3
  rw [Matrix.neg_mul, neg_neg]
  exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact h3))

omit [Fintype T] [DecidableEq d] in
/-- **The queries and the keys of one head:** if `A R W_K^⊤ + W_Q R B^⊤ = 0` and
`A R² W_K^⊤ + W_Q R² B^⊤ = 0`, with `W_Q`, `W_K` of full rank and `R` invertible, then `A = W_Q G`
and `B^⊤ = -G W_K^⊤` for a matrix `G` that commutes with `R`. -/
private theorem factor_commutant_rz4 {dh : Type} [Fintype dh] [DecidableEq dh]
    {R : Matrix dh dh ℝ} (hR : IsUnit R.det) {Q K A B : Matrix d dh ℝ} {Q' K' : Matrix dh d ℝ}
    (hQ : Q' * Q = 1) (hK : K' * K = 1) (h1 : A * R * Kᵀ + Q * R * Bᵀ = 0)
    (h2 : A * (R * R) * Kᵀ + Q * (R * R) * Bᵀ = 0) :
    ∃ G : commutant R, A = Q * (G : Matrix dh dh ℝ) ∧ Bᵀ = -((G : Matrix dh dh ℝ) * Kᵀ) := by
  have hKt : Kᵀ * K'ᵀ = 1 := by rw [← Matrix.transpose_mul, hK, Matrix.transpose_one]
  -- the first pair gives `A = W_Q G` and `R B^⊤ = -G R W_K^⊤`
  obtain ⟨G, hA, hB⟩ := factor_rz4 (P := Q) (p := A) (Q := R * Kᵀ) (q := R * Bᵀ) (P' := Q')
    (Q' := K'ᵀ * R⁻¹) hQ (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Kᵀ, hKt, Matrix.one_mul,
        Matrix.mul_nonsing_inv _ hR])
    (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]; exact h1)
  -- the second pair gives `G R² = R G R`
  have h3 : G * (R * R) = R * (G * R) := by
    have e1 : Q * (G * (R * R) - R * (G * R)) * Kᵀ = 0 := by
      have e2 : Q * (R * R) * Bᵀ = Q * (R * (R * Bᵀ)) := by simp only [Matrix.mul_assoc]
      rw [e2, hB, hA] at h2
      rw [← h2]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.mul_assoc]
      abel
    have e3 : Q' * (Q * (G * (R * R) - R * (G * R)) * Kᵀ) * K'ᵀ = 0 := by
      rw [e1, Matrix.mul_zero, Matrix.zero_mul]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.one_mul, Matrix.mul_assoc, hKt,
      Matrix.mul_one] at e3
    exact sub_eq_zero.1 e3
  have hG : G * R = R * G := by
    have e1 := congrArg (· * R⁻¹) h3
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR, Matrix.mul_one] using e1
  refine ⟨⟨G, hG⟩, hA, ?_⟩
  have e2 := congrArg (R⁻¹ * ·) hB
  simp only [← Matrix.mul_assoc, hG] at e2
  simpa only [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul]
    using e2

/-- Helper: the changes of basis `(G, G')` inside one head, with `G` in the commutant of `R`, as
directions `((W_Q G, -W_K G^⊤), (V G', -G' O))`. -/
private def headDir_rz4 {m : Type} [Fintype m] (R : Matrix m m ℝ) (Q Km V : Matrix d m ℝ)
    (O : Matrix m d ℝ) : (commutant R × Matrix m m ℝ) →ₗ[ℝ]
      (Matrix d m ℝ × Matrix d m ℝ) × (Matrix d m ℝ × Matrix m d ℝ) where
  toFun x := ((Q * (x.1 : Matrix m m ℝ), -(Km * (x.1 : Matrix m m ℝ)ᵀ)), (V * x.2, -(x.2 * O)))
  map_add' x y := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact Matrix.mul_add _ _ _
    · show -(Km * ((x.1 : Matrix m m ℝ) + (y.1 : Matrix m m ℝ))ᵀ)
        = -(Km * (x.1 : Matrix m m ℝ)ᵀ) + -(Km * (y.1 : Matrix m m ℝ)ᵀ)
      rw [Matrix.transpose_add, Matrix.mul_add, neg_add]
    · exact Matrix.mul_add _ _ _
    · show -((x.2 + y.2) * O) = -(x.2 * O) + -(y.2 * O)
      rw [Matrix.add_mul, neg_add]
  map_smul' c x := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
    · exact Matrix.mul_smul _ _ _
    · show -(Km * (c • (x.1 : Matrix m m ℝ))ᵀ) = c • -(Km * (x.1 : Matrix m m ℝ)ᵀ)
      rw [Matrix.transpose_smul, Matrix.mul_smul, smul_neg]
    · exact Matrix.mul_smul _ _ _
    · show -((c • x.2) * O) = c • -(x.2 * O)
      rw [Matrix.smul_mul, smul_neg]

variable {I : Type} [Fintype I] {dh : I → Type} [∀ i, Fintype (dh i)]

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the directions of the changes of basis inside all heads have at most the dimension
`∑_i (c_i + d_{h,i}²)`. -/
private theorem finrank_headDirs_rz4 (R : ∀ i, Matrix (dh i) (dh i) ℝ)
    (Q Km V : ∀ i, Matrix d (dh i) ℝ) (O : ∀ i, Matrix (dh i) d ℝ) :
    Module.finrank ℝ (LinearMap.range (LinearMap.pi fun i =>
      headDir_rz4 (R i) (Q i) (Km i) (V i) (O i) ∘ₗ
        LinearMap.proj (φ := fun i => commutant (R i) × Matrix (dh i) (dh i) ℝ) i))
      ≤ ∑ i, (Module.finrank ℝ (commutant (R i)) + Fintype.card (dh i) ^ 2) := by
  refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one, sq]

omit [Fintype T] [DecidableEq d] in
/-- Helper: a direction of one head with `Γ̇(t, s₁) = Γ̇(t, s₂) = 0` and `Ċ = 0` is a change of
basis inside the head. -/
private theorem mem_headDir_rz4 {m : Type} [Fintype m] [DecidableEq m] [Nonempty m]
    {R : Matrix m m ℝ} (hR : IsUnit R.det) {K : T → T → Matrix m m ℝ} {t s₁ s₂ : T}
    (hK1 : K t s₁ = R) (hK2 : K t s₂ = R * R) {Q Km V : Matrix d m ℝ} {O : Matrix m d ℝ}
    (hQ : ∃ M : Matrix m d ℝ, M * Q = 1) (hKm : ∃ M : Matrix m d ℝ, M * Km = 1)
    (hV : ∃ M : Matrix m d ℝ, M * V = 1) (hO : ∃ M : Matrix d m ℝ, O * M = 1)
    (x : (Matrix d m ℝ × Matrix d m ℝ) × (Matrix d m ℝ × Matrix m d ℝ))
    (h1 : kernelProd K x.1.1 Km t s₁ + kernelProd K Q x.1.2 t s₁ = 0)
    (h2 : kernelProd K x.1.1 Km t s₂ + kernelProd K Q x.1.2 t s₂ = 0)
    (h3 : x.2.1 * O + V * x.2.2 = 0) : ∃ g, headDir_rz4 R Q Km V O g = x := by
  have hcs : (Real.sqrt (Fintype.card m))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne'
  obtain ⟨Q', hQ'⟩ := hQ
  obtain ⟨K', hK'⟩ := hKm
  obtain ⟨V', hV'⟩ := hV
  obtain ⟨O', hO'⟩ := hO
  simp only [kernelProd, hK1, hK2, ← smul_add] at h1 h2
  obtain ⟨G, hA, hB⟩ := factor_commutant_rz4 hR hQ' hK' ((smul_eq_zero.1 h1).resolve_left hcs)
    ((smul_eq_zero.1 h2).resolve_left hcs)
  obtain ⟨G', hV2, hO2⟩ := factor_rz4 hV' hO' h3
  refine ⟨(G, G'), Prod.ext (Prod.ext hA.symm ?_) (Prod.ext hV2.symm hO2.symm)⟩
  have e := congrArg Matrix.transpose hB
  rw [Matrix.transpose_transpose, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose] at e
  exact e.symm

end Dimension

/-! ### From the attention weights to the free weights -/

section Assembly

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: a family of linear maps on a finite-dimensional space is analytic if its values at
every vector are. -/
private theorem analyticAt_clm_of_apply_rz4 {X E F : Type*} [NormedAddCommGroup X]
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

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the lemma "Dimension" for the linear maps `Φ₀ + λ Φ₁`, analytic at every vector. -/
private theorem freeFamily_finrank_rz4 {X Y V E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Set X} {W : Set Y} {wf : ℝ → X → Y} (hfree : FreeFamily B W wf)
    (Φ₀ Φ₁ : X × Y → V →ₗ[ℝ] E) (h₀ : ∀ q, AnalyticOnNhd ℝ (fun x => Φ₀ x q) (B ×ˢ W))
    (h₁ : ∀ q, AnalyticOnNhd ℝ (fun x => Φ₁ x q) (B ×ˢ W)) (N : Submodule ℝ V)
    (hN : ∀ ψ : V, (∀ h ∈ B, ∀ y ∈ W, Φ₀ (h, y) ψ + (1 : ℝ) • Φ₁ (h, y) ψ = 0) → ψ ∈ N)
    (hne : (B ×ˢ W).Nonempty) :
    ∃ (lam : ℝ) (N' : Submodule ℝ V), Module.finrank ℝ N' ≤ Module.finrank ℝ N ∧
      ∀ ψ : V, (∀ h ∈ B, Φ₀ (h, wf lam h) ψ + lam • Φ₁ (h, wf lam h) ψ = 0) → ψ ∈ N' := by
  obtain ⟨p, hp⟩ := hne
  let Φ : ℤ → X × Y → V →L[ℝ] E := fun a x =>
    LinearMap.toContinuousLinearMap (if a = 0 then Φ₀ x else Φ₁ x)
  have e : ∀ (lam : ℝ) x ψ, (∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • Φ a x) ψ
      = Φ₀ x ψ + lam • Φ₁ x ψ := fun lam x ψ => by
    rw [Finset.sum_pair (by decide), zpow_zero, zpow_one, one_smul]
    rfl
  obtain ⟨lam, h1, -⟩ := (hfree.exists_finrank_iInf_ker_le {0, 1} Φ (fun a _ x hx =>
    analyticAt_clm_of_apply_rz4 fun q => by
      by_cases ha : a = 0
      · subst ha
        exact h₀ q x hx
      · have e2 : (fun x => Φ a x q) = fun x => Φ₁ x q := by
          funext x
          show (if a = 0 then Φ₀ x else Φ₁ x) q = _
          rw [ite_eq_right ha]
        rw [e2]
        exact h₁ q x hx) (Module.finrank ℝ N) 1 one_pos
    (Submodule.finrank_mono fun ψ hψ => hN ψ fun h hh y hy =>
      (e 1 (h, y) ψ).symm.trans (LinearMap.mem_ker.1
        ((Submodule.mem_iInf _).1 hψ ⟨(h, y), hh, hy⟩))) {0}
    (fun _ _ => 1) (fun _ _ => analyticOnNhd_const) 1 one_pos p hp (by simp)).exists
  exact ⟨lam, _, h1, fun ψ hψ => (Submodule.mem_iInf _).2 fun h => LinearMap.mem_ker.2
    ((e lam _ ψ).trans (hψ h h.2))⟩

omit [Fintype d] [DecidableEq d] in
/-- Helper: the attention weights of a token that sees itself add up to `1`. -/
private theorem attnWeights_sum_rz4 {sees : T → T → Prop} [DecidableRel sees] {t : T}
    (htt : sees t t) (Z : Matrix T T ℝ) : ∑ s, attnWeights sees Z t s = 1 := by
  have hpos : 0 < ∑ r, if sees t r then Real.exp (Z t r) else 0 :=
    Finset.sum_pos' (fun r _ => by split_ifs <;> positivity)
      ⟨t, Finset.mem_univ t, by rw [ite_eq_left htt]; positivity⟩
  refine Eq.trans ?_ (div_self hpos.ne')
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [attnWeights, Matrix.of_apply]
  split_ifs <;> simp

/-- Helper: the theorem for heads of positive width. -/
private theorem exists_heads_nonempty_rz4 (hd : 2 ≤ Fintype.card d) (sees : T → T → Prop)
    [DecidableRel sees] (I : Type) [Fintype I] (dh : I → Type) [∀ i, Fintype (dh i)]
    [∀ i, DecidableEq (dh i)] [∀ i, Nonempty (dh i)]
    (hdh : ∀ i, Fintype.card (dh i) ≤ Fintype.card d)
    (K : ∀ i, T → T → Matrix (dh i) (dh i) ℝ) (b : I → T → T → ℝ)
    (R : ∀ i, Matrix (dh i) (dh i) ℝ) (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t)
    (ht1 : sees t s₁) (ht2 : sees t s₂) (hR : ∀ i, IsUnit (R i).det) (hK1 : ∀ i, K i t s₁ = R i)
    (hK2 : ∀ i, K i t s₂ = R i * R i) (hK0 : ∀ i t' s', t' ≠ s' → K i t' s' ≠ 0) :
    ∃ (Q Km V : ∀ i, Matrix d (dh i) ℝ) (O : ∀ i, Matrix (dh i) d ℝ)
      (W : Submodule ℝ (Dir_rz4 dh d)),
      Module.finrank ℝ W
        ≤ ∑ i, (Module.finrank ℝ (commutant (R i)) + Fintype.card (dh i) ^ 2) ∧
      ∀ ψ : Dir_rz4 dh d,
        (∀ n : Matrix T d ℝ, (∀ s, n s ⬝ᵥ n s = Fintype.card d) → ∃ m : ℝ,
          pairHeadsDot (fun i => kernelProd (K i) (Q i) (Km i)) (fun i => V i * O i)
            (fun i t' s' => kernelProd (K i) (ψ i).1.1 (Km i) t' s'
              + kernelProd (K i) (Q i) (ψ i).1.2 t' s')
            (fun i => (ψ i).2.1 * O i + V i * (ψ i).2.2)
            (pairWeights sees (fun i => kernelProd (K i) (Q i) (Km i)) b n) 0 n t = m • n t) →
        ψ ∈ W := by
  classical
  have hdne : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights: generic queries and keys, coordinates as values and outputs
  obtain ⟨Q, Km, hQ, hKm, hΓ⟩ := exists_queries_keys_rz4 hd hdh K hK0
  have J : ∀ i, dh i ↪ d := fun i => (Function.Embedding.nonempty_of_card_le (hdh i)).some
  obtain ⟨V, hVdef⟩ : ∃ V : ∀ i, Matrix d (dh i) ℝ, V = fun i => coordValues (J i) := ⟨_, rfl⟩
  obtain ⟨O, hOdef⟩ : ∃ O : ∀ i, Matrix (dh i) d ℝ, O = fun i => (coordValues (J i))ᵀ := ⟨_, rfl⟩
  have hOV : ∀ i, O i * V i = 1 := fun i => by
    rw [hVdef, hOdef]
    exact coordValues_transpose_mul_rz4 (J i)
  have hC : ∀ i, V i * O i ≠ 0 := fun i h0 => by
    have e1 : O i * (V i * O i) * V i = 1 := by
      rw [← Matrix.mul_assoc, hOV, Matrix.one_mul, hOV]
    rw [h0, Matrix.mul_zero, Matrix.zero_mul] at e1
    exact zero_ne_one e1
  -- the mask of row `t`, with every other token looking at itself alone
  obtain ⟨sees', hs'⟩ : ∃ sees' : T → T → Prop,
      ∀ t' s, sees' t' s ↔ if t' = t then sees t s else t' = s := ⟨_, fun _ _ => Iff.rfl⟩
  have hrow : ∀ s, sees' t s ↔ sees t s := fun s => by rw [hs', ite_eq_left rfl]
  have hrefl : ∀ t', sees' t' t' := fun t' => by
    rw [hs']
    split_ifs with e
    · rw [e]; exact htt
    · rfl
  -- the free family on the hidden states without zero rows
  let B : Set (Matrix T d ℝ) := {h | ∀ s, h s ≠ 0}
  have hB : IsOpen B := by
    have h : B = ⋂ s, {h : Matrix T d ℝ | h s ≠ 0} := by
      ext ξ; simp [B]
    rw [h]
    exact isOpen_iInter_of_finite fun s =>
      isOpen_ne_fun (continuous_apply (A := fun _ : T => d → ℝ) s) continuous_const
  have hfree := freeFamily_pairWeights true hd sees' hrefl
    (fun i => kernelProd (K i) (Q i) (Km i)) b hΓ B hB fun h hh => hh
  have hne : (B ×ˢ Metric.ball (0 : I → OffDiag sees' → ℝ) 2).Nonempty := by
    refine ⟨(Matrix.of fun _ _ => 1, 0), fun s h0 => ?_, Metric.mem_ball_self two_pos⟩
    obtain ⟨j⟩ := hdne
    exact one_ne_zero (congrFun h0 j)
  -- at `λ = 1` and free weights only the changes of basis inside the heads are left, so for some
  -- `λ` the directions left with the attention weights have at most their dimension
  obtain ⟨lam, W, hW, hmem⟩ := freeFamily_finrank_rz4 (V := Dir_rz4 dh d) hfree
    (fun p => minorL_rz4 K Q Km V O t (rowOf_rz4 t p.2) (chi0 true p.1) 1 0)
    (fun p => minorL_rz4 K Q Km V O t (rowOf_rz4 t p.2) (chi0 true p.1) 0 1)
    (fun ψ x hx => analyticAt_minor_rz4 K Q Km V O t 1 0 ψ x hx.1)
    (fun ψ x hx => analyticAt_minor_rz4 K Q Km V O t 0 1 ψ x hx.1)
    (LinearMap.range (LinearMap.pi fun i => headDir_rz4 (R i) (Q i) (Km i) (V i) (O i) ∘ₗ
        LinearMap.proj (φ := fun i => commutant (R i) × Matrix (dh i) (dh i) ℝ) i))
    (fun ψ hψ => by
      have h0 := products_rz4 hd K Q Km V O hC t ψ fun h hh y hy =>
        (minor_affine_rz4 K Q Km V O t _ _ 1 ψ).symm.trans (hψ h hh y hy)
      have h3 : ∀ i, ∃ g, headDir_rz4 (R i) (Q i) (Km i) (V i) (O i) g = ψ i := fun i => by
        have e1 := (h0 i s₁ h1 ((hrow s₁).2 ht1)).1
        have e2 := h0 i s₂ h2 ((hrow s₂).2 ht2)
        simp only [gd_rz4, cd_rz4, one_smul] at e1 e2
        exact mem_headDir_rz4 (hR i) (hK1 i) (hK2 i) (hQ i) (hKm i) ⟨_, hOV i⟩ ⟨_, hOV i⟩ (ψ i)
          e1 e2.1 e2.2
      choose g hg using h3
      exact ⟨g, funext hg⟩) hne
  refine ⟨fun i => lam • Q i, Km, V, O, W, hW.trans (finrank_headDirs_rz4 R Q Km V O),
    fun ψ hψ => hmem ψ fun h hh => ?_⟩
  refine (minor_affine_rz4 K Q Km V O t _ _ lam ψ).trans ?_
  -- row `t` of the attention weights
  have hkp : ∀ i (X Y : Matrix d (dh i) ℝ) t' s',
      kernelProd (K i) (lam • X) Y t' s' = lam • kernelProd (K i) X Y t' s' := by
    intro i X Y t' s'
    unfold kernelProd
    rw [Matrix.smul_mul, Matrix.smul_mul, smul_comm]
  have hw : rowOf_rz4 t (fun i (p : OffDiag sees') => pairWeights sees'
        (fun i t s => lam • kernelProd (K i) (Q i) (Km i) t s) b (chi0 true h) i
          p.1.1 p.1.2)
      = fun i s => pairWeights sees (fun i => kernelProd (K i) (lam • Q i) (Km i)) b
          (chi0 true h) i t s := by
    refine rowOf_eq_rz4 t _ _ (fun i => attnWeights_sum_rz4 htt _) (fun i s hs _ => ?_)
      fun i s _ => ?_
    · exact ite_eq_right fun e => hs ((hrow s).2 e)
    · have e : (fun i => kernelProd (K i) (lam • Q i) (Km i))
          = fun i t s => lam • kernelProd (K i) (Q i) (Km i) t s :=
        funext fun i => funext fun t' => funext fun s' => hkp i _ _ t' s'
      rw [e]
      simp only [pairWeights, attnWeights, Matrix.of_apply, hrow]
  -- the condition says that the row is a multiple of `n_t`
  obtain ⟨m, hm⟩ := hψ (chi0 true h) fun s =>
    rmsNorm_zero_dotProduct_self h s (hh s)
  have hrowE : ∀ k, rowE_rz4 t (fun i => V i * O i) (rowOf_rz4 t (fun i (p : OffDiag sees') =>
        pairWeights sees' (fun i t s => lam • kernelProd (K i) (Q i) (Km i) t s) b
          (chi0 true h) i p.1.1 p.1.2)) (chi0 true h)
        (gd_rz4 K Q Km t 1 lam ψ) (cd_rz4 V O 1 ψ) k
      = m * chi0 true h t k := fun k => by
    rw [hw]
    refine Eq.trans ?_ (congrFun hm k)
    rw [pairHeadsDot_row_rz4]
    congr 1
    · funext i s
      simp only [gd_rz4, one_smul, hkp]
    · funext i
      simp only [cd_rz4, one_smul]
  funext q
  simp only [minor_rz4, hrowE, Pi.zero_apply]
  ring

end Assembly

end Helpers

/-! ### The theorem -/

/-- **Heads on the spheres.** Let token `t` see itself and two other tokens `s₁`, `s₂` (possibly the
same one) with `K_i(t, s₁) = R_i` and `K_i(t, s₂) = R_i²`, `R_i` invertible, for every head `i`, and
let no kernel vanish at two different tokens. For heads of widths at most `d` there are queries,
keys, values and outputs such that the directions that move row `t` of the output of the heads at
every `n` with rows on the sphere by a multiple of `n_t` lie in a space of dimension at most
`∑_i (c_i + d_{h,i}²)`, `c_i` the dimension of the matrices that commute with `R_i`. -/
theorem exists_heads_sphere (hd : 2 ≤ Fintype.card d) (sees : T → T → Prop) [DecidableRel sees]
    (I : Type) [Fintype I] (dh : I → Type) [∀ i, Fintype (dh i)] [∀ i, DecidableEq (dh i)]
    (hdh : ∀ i, Fintype.card (dh i) ≤ Fintype.card d)
    (K : ∀ i, T → T → Matrix (dh i) (dh i) ℝ) (b : I → T → T → ℝ)
    (R : ∀ i, Matrix (dh i) (dh i) ℝ) (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t)
    (ht1 : sees t s₁) (ht2 : sees t s₂) (hR : ∀ i, IsUnit (R i).det) (hK1 : ∀ i, K i t s₁ = R i)
    (hK2 : ∀ i, K i t s₂ = R i * R i)
    (hK0 : ∀ i, Nonempty (dh i) → ∀ t' s', t' ≠ s' → K i t' s' ≠ 0) :
    ∃ (Q Km V : ∀ i, Matrix d (dh i) ℝ) (O : ∀ i, Matrix (dh i) d ℝ)
      (W : Submodule ℝ (∀ i, (Matrix d (dh i) ℝ × Matrix d (dh i) ℝ)
        × (Matrix d (dh i) ℝ × Matrix (dh i) d ℝ))),
      Module.finrank ℝ W
        ≤ ∑ i, (Module.finrank ℝ (commutant (R i)) + Fintype.card (dh i) ^ 2) ∧
      ∀ ψ : ∀ i, (Matrix d (dh i) ℝ × Matrix d (dh i) ℝ)
          × (Matrix d (dh i) ℝ × Matrix (dh i) d ℝ),
        (∀ n : Matrix T d ℝ, (∀ s, n s ⬝ᵥ n s = Fintype.card d) → ∃ m : ℝ,
          pairHeadsDot (fun i => kernelProd (K i) (Q i) (Km i)) (fun i => V i * O i)
            (fun i t' s' => kernelProd (K i) (ψ i).1.1 (Km i) t' s'
              + kernelProd (K i) (Q i) (ψ i).1.2 t' s')
            (fun i => (ψ i).2.1 * O i + V i * (ψ i).2.2)
            (pairWeights sees (fun i => kernelProd (K i) (Q i) (Km i)) b n) 0 n t = m • n t) →
        ψ ∈ W := by
  classical
  -- the heads of positive width
  let I' : Type := {i // Nonempty (dh i)}
  have hne : ∀ j : I', Nonempty (dh j.1) := fun j => j.2
  obtain ⟨Q', Km', V', O', W', hW', hmem⟩ := exists_heads_nonempty_rz4 hd sees I'
    (fun j => dh j.1) (fun j => hdh j.1) (fun j => K j.1) (fun j => b j.1) (fun j => R j.1) t s₁ s₂
    h1 h2 htt ht1 ht2 (fun j => hR j.1) (fun j => hK1 j.1) (fun j => hK2 j.1)
    fun j => hK0 j.1 j.2
  -- extend the weights by `0` to the heads of width `0`
  have ext : ∀ {F : I → Type _} [∀ i, Zero (F i)] (f : ∀ j : I', F j.1),
      ∃ g : ∀ i, F i, f = fun j : I' => g j.1 := fun {F} _ f => by
    refine ⟨fun i => if h : Nonempty (dh i) then f ⟨i, h⟩ else 0, funext fun j => ?_⟩
    have e : (if h : Nonempty (dh j.1) then f ⟨j.1, h⟩ else 0) = f j := dite_eq_left j.2
    exact e.symm
  obtain ⟨Q, rfl⟩ := ext (F := fun i => Matrix d (dh i) ℝ) Q'
  obtain ⟨Km, rfl⟩ := ext (F := fun i => Matrix d (dh i) ℝ) Km'
  obtain ⟨V, rfl⟩ := ext (F := fun i => Matrix d (dh i) ℝ) V'
  obtain ⟨O, rfl⟩ := ext (F := fun i => Matrix (dh i) d ℝ) O'
  -- the restriction of a direction to the heads of positive width is injective
  let L : Dir_rz4 dh d →ₗ[ℝ] Dir_rz4 (fun j : I' => dh j.1) d :=
    { toFun := fun ψ j => ψ j.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L := fun ψ φ h => by
    funext i
    by_cases hi : Nonempty (dh i)
    · exact congrFun h ⟨i, hi⟩
    · have : IsEmpty (dh i) := not_nonempty_iff.1 hi
      exact Prod.ext (Prod.ext (by ext _ k; exact isEmptyElim k) (by ext _ k; exact isEmptyElim k))
        (Prod.ext (by ext _ k; exact isEmptyElim k) (by ext k _; exact isEmptyElim k))
  refine ⟨Q, Km, V, O, W'.comap L, ?_, fun ψ hψ => hmem (L ψ) fun n hn => ?_⟩
  · -- the dimension
    have e1 : Module.finrank ℝ (W'.comap L) ≤ Module.finrank ℝ W' :=
      LinearMap.finrank_le_finrank_of_injective
        (f := L.restrict (p := W'.comap L) (q := W') fun _ h => h)
        fun x y h => Subtype.ext (hL (congrArg Subtype.val h))
    refine e1.trans (hW'.trans ?_)
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => Nonempty (dh i))
      fun i => Module.finrank ℝ (commutant (R i)) + Fintype.card (dh i) ^ 2]
    exact Nat.le_add_right _ _
  · -- the heads of width `0` have the output `0`
    obtain ⟨m, hm⟩ := hψ n hn
    refine ⟨m, Eq.trans ?_ hm⟩
    refine congrFun (Eq.trans ?_ (Fintype.sum_subtype_add_sum_subtype
      (fun i => Nonempty (dh i)) _)) t
    refine (Eq.trans (congrArg (_ + ·) ?_) (add_zero _)).symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have : IsEmpty (dh i.1) := not_nonempty_iff.1 i.2
    have e0 : ∀ (X : Matrix d (dh i.1) ℝ) (Y : Matrix (dh i.1) d ℝ), X * Y = 0 := fun X Y => by
      ext a c
      rw [Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply]
    simp only [e0, Matrix.mul_zero, add_zero]
    rfl

end Skips
