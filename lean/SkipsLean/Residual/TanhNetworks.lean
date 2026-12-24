import SkipsLean.Generic.TanhUnits
import SkipsLean.Network.Analytic
import Mathlib.Analysis.Calculus.TangentCone.Pi

/-!
# `tanh` networks on acyclic graphs, and those whose hidden units all read the input

`TanhNet I D U` is a `tanh` network with the inputs `I`, the hidden nodes `U` and `D` outputs on a
directed acyclic graph, as in V. Vlačić and H. Bölcskei, *Affine Symmetries and Neural Network
Identifiability*, Advances in Mathematics 376 (2021), 107485, read in the arXiv version
2006.11727v2 (Definitions 3 and 4 there). The weight of the edge from a node to `u` is an entry of
`ωIn u` or `ω u`, and there is no edge where the entry is `0`; `lvl` shows that the graph is
acyclic, and `parent` that only the input nodes have no parent. The output nodes are the nodes with
a nonzero output scalar. `IsNodeMap` says that `φ` are the functions of the nodes, and
`TanhNet.output` is the function of the network. `TanhNet.IsoUpToSigns` is their relation `∼_±`: a
bijection of the nodes that keeps the inputs, and signs `s_v`, such that the weights of the second
network are `s_u ω_{uv} s_v`, the biases `s_v θ_v` and the output scalars `s_w λ_w`, and the
constant terms of the outputs are the same.

Their Proposition 2 says that two networks with the same function are isomorphic up to signs if
they are irreducible and non-degenerate, whatever the graph is. It is proved in
`TanhIdent/Main.lean` and not used here. In a residual network every hidden unit reads the input
directly, and the output reads every hidden unit. For such networks a shorter argument gives the
same conclusion as soon as the vectors of incoming weights from the input are linearly independent
over `ℚ`, which holds for almost all weights: `TanhNet.isoUpToSigns_of_linearIndependent`.
-/

namespace Skips

/-- A `tanh` network with the inputs `I`, the hidden nodes `U` and `D` outputs, on an acyclic
graph. -/
structure TanhNet (I : Type) (D : ℕ) (U : Type) where
  /-- the weight of the edge from an input to a hidden node, `0` if there is no edge -/
  ωIn : U → I → ℝ
  /-- the weight of the edge from the hidden node `v` to the hidden node `u`, `ω u v`, `0` if there
  is no edge -/
  ω : U → U → ℝ
  /-- the biases -/
  θ : U → ℝ
  /-- the constant terms of the outputs -/
  c : Fin D → ℝ
  /-- the output scalars -/
  out : U → Fin D → ℝ
  /-- a level for every node -/
  lvl : U → ℕ
  /-- the graph is acyclic: an edge goes from a lower to a higher level -/
  lt_of_edge : ∀ u v, ω u v ≠ 0 → lvl v < lvl u
  /-- a hidden node has a parent -/
  parent : ∀ u, (∃ i, ωIn u i ≠ 0) ∨ ∃ v, ω u v ≠ 0

namespace TanhNet

variable {I : Type} {D : ℕ} {U U' : Type} [Fintype I] [Fintype U] [Fintype U']

/-- The functions `φ u` of the hidden nodes: `φ_u(t) = tanh(∑_i ω_{ui} t_i + ∑_v ω_{uv} φ_v(t) +
θ_u)`. -/
def IsNodeMap (N : TanhNet I D U) (φ : U → (I → ℝ) → ℝ) : Prop :=
  ∀ u t, φ u t = Real.tanh (∑ i, N.ωIn u i * t i + ∑ v, N.ω u v * φ v t + N.θ u)

/-- The function of the network, from the functions `φ` of its hidden nodes. -/
def output (N : TanhNet I D U) (φ : U → (I → ℝ) → ℝ) (t : I → ℝ) (r : Fin D) : ℝ :=
  N.c r + ∑ w, N.out w r * φ w t

/-- Isomorphic up to sign changes: `N'` is `N` after a bijection `π` of the hidden nodes and the
sign flips `s`. -/
def IsoUpToSigns (N : TanhNet I D U) (N' : TanhNet I D U') : Prop :=
  ∃ (π : U ≃ U') (s : U → ℝ), (∀ u, s u = 1 ∨ s u = -1) ∧
    (∀ u i, N'.ωIn (π u) i = s u * N.ωIn u i) ∧ (∀ u v, N'.ω (π u) (π v) = s u * N.ω u v * s v) ∧
      (∀ u, N'.θ (π u) = s u * N.θ u) ∧ (∀ r, N'.c r = N.c r) ∧
        ∀ w r, N'.out (π w) r = s w * N.out w r

end TanhNet

namespace TanhNet

open Matrix

/-- Helper: the addition formula for `tanh`. -/
private theorem tanh_add_tnr (x y : ℝ) :
    Real.tanh (x + y) = (Real.tanh x + Real.tanh y) / (1 + Real.tanh x * Real.tanh y) := by
  have hx := (Real.cosh_pos x).ne'
  have hy := (Real.cosh_pos y).ne'
  have h := (Real.cosh_pos (x + y)).ne'
  rw [Real.cosh_add] at h
  simp only [Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add]
  field_simp

/-- Helper: the denominator of the addition formula is positive for `|x| ≤ 1` and `|b| < 1`. -/
private theorem denom_pos_tnr {x b : ℝ} (hx : |x| ≤ 1) (hb : |b| < 1) : 0 < 1 + x * b := by
  have h : |x * b| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg b) hx).trans_lt hb
  linarith [(abs_lt.1 h).1]

/-- Helper: the factor of a unit at a corner, as an exponential. -/
private theorem factor_eq_exp_tnr {s : ℝ} (hs : s = 1 ∨ s = -1) (x : ℝ) :
    (1 - Real.tanh x ^ 2) / (1 + s * Real.tanh x) ^ 2 = Real.exp (-(2 * (s * x))) := by
  have hb := Real.abs_tanh_lt_one x
  have hd := denom_pos_tnr (x := s) (by rcases hs with rfl | rfl <;> simp) hb
  have hc := (Real.cosh_pos x).ne'
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  -- the quotient is `(1 - s tanh x) / (1 + s tanh x)`
  have h1 : (1 - Real.tanh x ^ 2) / (1 + s * Real.tanh x) ^ 2
      = (1 - s * Real.tanh x) / (1 + s * Real.tanh x) := by
    rw [div_eq_div_iff (pow_pos hd 2).ne' hd.ne']
    linear_combination (1 + s * Real.tanh x) * Real.tanh x ^ 2 * hs2
  rw [h1, div_eq_iff hd.ne', Real.tanh_eq_sinh_div_cosh]
  field_simp
  rcases hs with rfl | rfl
  · have h2 := Real.cosh_add_sinh x
    have h3 := Real.cosh_sub_sinh x
    rw [one_mul, one_mul, h2, h3, ← Real.exp_add]
    congr 1
    ring
  · have h2 := Real.cosh_add_sinh x
    have h3 := Real.cosh_sub_sinh x
    rw [show Real.cosh x - -1 * Real.sinh x = Real.cosh x + Real.sinh x by ring,
      show Real.cosh x + -1 * Real.sinh x = Real.cosh x - Real.sinh x by ring, h2, h3,
      ← Real.exp_add]
    congr 1
    ring

variable {I : Type} {D : ℕ} {U U' : Type} [Fintype I] [Fintype U] [Fintype U']

/-- The input of the node `u` from the other nodes, from the functions `ψ` of the nodes. -/
private def inner_tnr (N : TanhNet I D U) (ψ : U → (U → ℝ) → ℝ) (u : U) (τ : U → ℝ) : ℝ :=
  ∑ v, N.ω u v * ψ v τ + N.θ u

/-- `ψ` are the functions of the nodes in the variables `τ_u`, the `tanh` of the part of the node
`u` that reads the input. -/
private def IsFree_tnr (N : TanhNet I D U) (ψ : U → (U → ℝ) → ℝ) : Prop :=
  ∀ u τ, ψ u τ = (τ u + Real.tanh (inner_tnr N ψ u τ)) / (1 + τ u * Real.tanh (inner_tnr N ψ u τ))

omit [Fintype I] [Fintype U] in
/-- Helper: an induction along the acyclic graph. -/
private theorem induct_tnr (N : TanhNet I D U) {P : U → Prop}
    (h : ∀ u, (∀ v, N.ω u v ≠ 0 → P v) → P u) (u : U) : P u :=
  (measure N.lvl).wf.induction u fun u ih => h u fun v hv => ih v (N.lt_of_edge u v hv)

omit [Fintype I] in
/-- Helper: the functions of the nodes in the variables `τ` exist, by recursion on the graph. -/
private theorem exists_isFree_tnr (N : TanhNet I D U) : ∃ ψ, IsFree_tnr N ψ := by
  classical
  let F : ∀ u, (∀ v, (measure N.lvl).rel v u → (U → ℝ) → ℝ) → (U → ℝ) → ℝ := fun u ih τ =>
    let α := ∑ v, (if h : N.ω u v ≠ 0 then N.ω u v * ih v (N.lt_of_edge u v h) τ else 0) + N.θ u
    (τ u + Real.tanh α) / (1 + τ u * Real.tanh α)
  refine ⟨(measure N.lvl).wf.fix F, fun u τ => ?_⟩
  have h1 : inner_tnr N ((measure N.lvl).wf.fix F) u τ
      = ∑ v, (if h : N.ω u v ≠ 0 then N.ω u v * (measure N.lvl).wf.fix F v τ else 0) + N.θ u := by
    refine congrArg (· + N.θ u) (Finset.sum_congr rfl fun v _ => ?_)
    by_cases h : N.ω u v = 0 <;> simp [h]
  rw [h1, WellFounded.fix_eq]

/-- Helper: the functions in the variables `τ` give the functions of the nodes. -/
private theorem IsFree_tnr.eq_nodeMap (N : TanhNet I D U) {ψ : U → (U → ℝ) → ℝ}
    (hψ : IsFree_tnr N ψ) {φ : U → (I → ℝ) → ℝ} (hφ : N.IsNodeMap φ) (t : I → ℝ) (u : U) :
    ψ u (fun v => Real.tanh (N.ωIn v ⬝ᵥ t)) = φ u t := by
  refine induct_tnr N (P := fun u => ψ u (fun v => Real.tanh (N.ωIn v ⬝ᵥ t)) = φ u t)
    (fun u ih => ?_) u
  have h1 : inner_tnr N ψ u (fun v => Real.tanh (N.ωIn v ⬝ᵥ t))
      = ∑ v, N.ω u v * φ v t + N.θ u := by
    refine congrArg (· + N.θ u) (Finset.sum_congr rfl fun v _ => ?_)
    by_cases h : N.ω u v = 0
    · rw [h, zero_mul, zero_mul]
    · rw [ih v h]
  rw [hψ u, hφ u t, h1, ← tanh_add_tnr, add_assoc]
  rfl

omit [Fintype U] in
/-- Helper: a point of the cube has entries of absolute value at most one. -/
private theorem abs_le_tnr {τ : U → ℝ} (hτ : τ ∈ Set.Icc (-1 : U → ℝ) 1) (u : U) : |τ u| ≤ 1 :=
  abs_le.2 ⟨hτ.1 u, hτ.2 u⟩

omit [Fintype U] in
/-- Helper: a corner is a point of the cube. -/
private theorem corner_mem_tnr {s : U → ℝ} (hs : ∀ u, s u = 1 ∨ s u = -1) :
    s ∈ Set.Icc (-1 : U → ℝ) 1 := by
  refine ⟨fun u => ?_, fun u => ?_⟩ <;> rcases hs u with h | h <;> simp [h]

omit [Fintype I] in
/-- Helper: the functions of the nodes are analytic around the cube. -/
private theorem IsFree_tnr.analytic (N : TanhNet I D U) {ψ : U → (U → ℝ) → ℝ}
    (hψ : IsFree_tnr N ψ) (u : U) : AnalyticOnNhd ℝ (ψ u) (Set.Icc (-1) 1) := by
  refine induct_tnr N (P := fun u => AnalyticOnNhd ℝ (ψ u) (Set.Icc (-1) 1)) (fun u ih => ?_) u
  intro τ hτ
  have h1 : AnalyticAt ℝ (inner_tnr N ψ u) τ := by
    refine AnalyticAt.fun_add (Finset.analyticAt_fun_sum _ fun v _ => ?_) analyticAt_const
    by_cases h : N.ω u v = 0
    · simp only [h, zero_mul]
      exact analyticAt_const
    · exact analyticAt_const.fun_mul (ih v h τ hτ)
  have h2 : AnalyticAt ℝ (fun τ => Real.tanh (inner_tnr N ψ u τ)) τ :=
    (analyticOnNhd_tanh _ (Set.mem_univ _)).comp h1
  have h3 : AnalyticAt ℝ (fun τ : U → ℝ => τ u) τ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : U => ℝ) u).analyticAt τ
  rw [show ψ u = fun τ => (τ u + Real.tanh (inner_tnr N ψ u τ))
    / (1 + τ u * Real.tanh (inner_tnr N ψ u τ)) from funext (hψ u)]
  exact (h3.fun_add h2).fun_div (analyticAt_const.fun_add (h3.fun_mul h2))
    (denom_pos_tnr (abs_le_tnr hτ u) (Real.abs_tanh_lt_one _)).ne'

omit [Fintype I] in
/-- Helper: the value of a node at a corner. -/
private theorem IsFree_tnr.corner (N : TanhNet I D U) {ψ : U → (U → ℝ) → ℝ}
    (hψ : IsFree_tnr N ψ) {s : U → ℝ} (hs : ∀ u, s u = 1 ∨ s u = -1) (u : U) : ψ u s = s u := by
  have h1 := denom_pos_tnr (abs_le_tnr (corner_mem_tnr hs) u)
    (Real.abs_tanh_lt_one (inner_tnr N ψ u s))
  have h2 : s u * s u = 1 := by rcases hs u with h | h <;> rw [h] <;> norm_num
  rw [hψ, div_eq_iff h1.ne']
  linear_combination (-Real.tanh (inner_tnr N ψ u s)) * h2

omit [Fintype I] in
/-- Helper: at a corner the function of a node moves only with its own variable. -/
private theorem IsFree_tnr.hasFDerivAt (N : TanhNet I D U) {ψ : U → (U → ℝ) → ℝ}
    (hψ : IsFree_tnr N ψ) {s : U → ℝ} (hs : ∀ u, s u = 1 ∨ s u = -1) (u : U) :
    HasFDerivAt (ψ u) (Real.exp (-(2 * (s u * (∑ v, N.ω u v * s v + N.θ u)))) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : U => ℝ) u) s := by
  have h0 : inner_tnr N ψ u s = ∑ v, N.ω u v * s v + N.θ u := by
    simp only [inner_tnr, hψ.corner N hs]
  have hmem := corner_mem_tnr hs
  have h1 : AnalyticAt ℝ (inner_tnr N ψ u) s :=
    AnalyticAt.fun_add (Finset.analyticAt_fun_sum _ fun v _ =>
      analyticAt_const.fun_mul (hψ.analytic N v s hmem)) analyticAt_const
  have h2 : AnalyticAt ℝ (fun τ => Real.tanh (inner_tnr N ψ u τ)) s :=
    (analyticOnNhd_tanh _ (Set.mem_univ _)).comp h1
  have h3 := h2.differentiableAt.hasFDerivAt
  have h4 : HasFDerivAt (fun τ : U → ℝ => τ u)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : U => ℝ) u) s := hasFDerivAt_apply u s
  have hd := denom_pos_tnr (abs_le_tnr hmem u) (Real.abs_tanh_lt_one (inner_tnr N ψ u s))
  -- `ψ_u (1 + τ_u tanh α_u) = τ_u + tanh α_u` around the corner
  have h5 := (hψ.analytic N u s hmem).differentiableAt.hasFDerivAt
  have hs2 : s u * s u = 1 := by rcases hs u with h | h <;> rw [h] <;> norm_num
  have h6 := h5.mul ((h4.mul h3).const_add 1)
  have h7 := h4.add h3
  have hcont : ContinuousAt (fun τ => 1 + τ u * Real.tanh (inner_tnr N ψ u τ)) s :=
    (analyticAt_const.fun_add
      (h4.differentiableAt.continuousAt |> fun _ => (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : U => ℝ) u).analyticAt s |>.fun_mul h2)).continuousAt
  have h8 := h7.congr_of_eventuallyEq (f₁ := ψ u * fun τ => 1 + τ u *
      Real.tanh (inner_tnr N ψ u τ)) (by
    filter_upwards [hcont.eventually_ne hd.ne'] with τ hτ
    show ψ u τ * _ = _
    rw [hψ u τ, div_mul_cancel₀ _ hτ]
    rfl)
  have h9 := h6.unique h8
  rw [← factor_eq_exp_tnr (hs u), ← h0]
  convert h5 using 1
  ext v
  have h10 := DFunLike.congr_fun h9 v
  simp only [_root_.add_apply, _root_.smul_apply, Pi.mul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, hψ.corner N hs] at h10 ⊢
  rw [div_mul_eq_mul_div, div_eq_iff (pow_pos hd 2).ne']
  linear_combination (-(1 + s u * Real.tanh (inner_tnr N ψ u s))) * h10 +
    (Real.tanh (inner_tnr N ψ u s) ^ 2 * v u + (1 + s u * Real.tanh (inner_tnr N ψ u s)) *
      fderiv ℝ (fun τ => Real.tanh (inner_tnr N ψ u τ)) s v) * hs2

/-- The function of the network in the variables `τ`. -/
private def outer_tnr (N : TanhNet I D U) (ψ : U → (U → ℝ) → ℝ) (τ : U → ℝ) (r : Fin D) : ℝ :=
  N.c r + ∑ w, N.out w r * ψ w τ

omit [Fintype I] in
/-- Helper: the function of the network in the variables `τ` is analytic around the cube. -/
private theorem IsFree_tnr.analytic_outer (N : TanhNet I D U) {ψ : U → (U → ℝ) → ℝ}
    (hψ : IsFree_tnr N ψ) : AnalyticOnNhd ℝ (outer_tnr N ψ) (Set.Icc (-1) 1) := by
  intro τ hτ
  refine analyticAt_pi_iff.2 fun r => ?_
  exact AnalyticAt.fun_add analyticAt_const (Finset.analyticAt_fun_sum _ fun w _ =>
    analyticAt_const.fun_mul (hψ.analytic N w τ hτ))

/-- The derivative at the corner `s` of the function of the network, in the direction `v`. -/
private noncomputable def slope_tnr (N : TanhNet I D U) (s v : U → ℝ) (r : Fin D) : ℝ :=
  ∑ w, N.out w r * (Real.exp (-(2 * (s w * (∑ v, N.ω w v * s v + N.θ w)))) * v w)

omit [Fintype I] in
/-- Helper: the derivative at a corner of the function of the network. -/
private theorem IsFree_tnr.hasFDerivAt_outer (N : TanhNet I D U) {ψ : U → (U → ℝ) → ℝ}
    (hψ : IsFree_tnr N ψ) {s : U → ℝ} (hs : ∀ u, s u = 1 ∨ s u = -1) :
    ∃ L : (U → ℝ) →L[ℝ] (Fin D → ℝ), HasFDerivAt (outer_tnr N ψ) L s ∧
      ∀ v r, L v r = slope_tnr N s v r := by
  refine ⟨ContinuousLinearMap.pi fun r => ∑ w, N.out w r •
    (Real.exp (-(2 * (s w * (∑ v, N.ω w v * s v + N.θ w)))) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : U => ℝ) w), ?_, fun v r => ?_⟩
  · refine hasFDerivAt_pi.2 fun r => HasFDerivAt.const_add _ ?_
    exact HasFDerivAt.fun_sum fun w _ => (hψ.hasFDerivAt N hs w).const_mul _
  · simp [slope_tnr]

omit [Fintype I] in
/-- Helper: the derivative at a corner in the direction of one variable. -/
private theorem slope_single_tnr [DecidableEq U] (N : TanhNet I D U) (s : U → ℝ) (j : U) (x : ℝ)
    (r : Fin D) : slope_tnr N s (Pi.single j x) r
      = N.out j r * (Real.exp (-(2 * (s j * (∑ v, N.ω j v * s v + N.θ j)))) * x) := by
  rw [slope_tnr, Finset.sum_eq_single j, Pi.single_eq_same]
  · intro w _ hw
    rw [Pi.single_eq_of_ne hw, mul_zero, mul_zero]
  · exact fun h => absurd (Finset.mem_univ j) h

omit [Fintype I] in
/-- Helper: the partial derivatives at the corners are nonzero if every node is read by the
output. -/
private theorem IsFree_tnr.fderiv_ne_zero [DecidableEq U] (N : TanhNet I D U)
    {ψ : U → (U → ℝ) → ℝ} (hψ : IsFree_tnr N ψ) (hout : ∀ u, N.out u ≠ 0) (s : U → ℝ)
    (hs : ∀ u, s u = 1 ∨ s u = -1) (j : U) :
    fderiv ℝ (outer_tnr N ψ) s (Pi.single j 1) ≠ 0 := by
  obtain ⟨L, hL, hL'⟩ := hψ.hasFDerivAt_outer N hs
  obtain ⟨r, hr⟩ := Function.ne_iff.1 (hout j)
  intro h
  have h1 := congrFun h r
  rw [hL.fderiv, hL', slope_single_tnr, mul_one] at h1
  exact mul_ne_zero hr (Real.exp_pos _).ne' h1

omit [Fintype U] in
/-- Helper: two functions that agree on the cube have the same derivative at its corners. -/
private theorem deriv_unique_tnr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F F' : (U → ℝ) → E} {L L' : (U → ℝ) →L[ℝ] E} {s : U → ℝ} (hs : s ∈ Set.Icc (-1 : U → ℝ) 1)
    (h : ∀ τ ∈ Set.Icc (-1 : U → ℝ) 1, F τ = F' τ) (hF : HasFDerivAt F L s)
    (hF' : HasFDerivAt F' L' s) : L = L' := by
  have h1 : UniqueDiffOn ℝ (Set.Icc (-1 : U → ℝ) 1) := by
    rw [← Set.pi_univ_Icc]
    exact UniqueDiffOn.univ_pi fun u => uniqueDiffOn_Icc (by norm_num)
  exact (h1 s hs).eq hF.hasFDerivWithinAt (hF'.hasFDerivWithinAt.congr h (h s hs))

/-- Helper: the derivatives at the corners determine the weights into a node, its bias and its
output scalars. -/
private theorem weights_eq_tnr {W W' : U → ℝ} {b b' : ℝ} {o o' : Fin D → ℝ} (j : U)
    (hW : W j = 0) (hW' : W' j = 0) (ho : o ≠ 0)
    (h : ∀ s : U → ℝ, (∀ u, s u = 1 ∨ s u = -1) → ∀ r,
      o r * Real.exp (-(2 * (s j * (∑ v, W v * s v + b))))
        = o' r * Real.exp (-(2 * (s j * (∑ v, W' v * s v + b'))))) :
    W = W' ∧ b = b' ∧ o = o' := by
  classical
  obtain ⟨r, hr⟩ := Function.ne_iff.1 ho
  -- the number `s_j (Σ_v (W_v - W'_v) s_v + b - b')` is the same at all corners
  have h1 : ∀ s : U → ℝ, (∀ u, s u = 1 ∨ s u = -1) →
      o' r / o r = Real.exp (-(2 * (s j * (∑ v, (W v - W' v) * s v + (b - b'))))) := by
    intro s hs
    rw [div_eq_iff hr]
    have h2 := h s hs r
    have h3 : Real.exp (-(2 * (s j * (∑ v, (W v - W' v) * s v + (b - b')))))
        * Real.exp (-(2 * (s j * (∑ v, W' v * s v + b'))))
        = Real.exp (-(2 * (s j * (∑ v, W v * s v + b)))) := by
      rw [← Real.exp_add]
      congr 1
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    have h4 := (Real.exp_pos (-(2 * (s j * (∑ v, W' v * s v + b'))))).ne'
    refine mul_right_cancel₀ h4 ?_
    rw [← h2, ← h3]
    ring
  have h2 : ∀ s s' : U → ℝ, (∀ u, s u = 1 ∨ s u = -1) → (∀ u, s' u = 1 ∨ s' u = -1) →
      s j * (∑ v, (W v - W' v) * s v + (b - b'))
        = s' j * (∑ v, (W v - W' v) * s' v + (b - b')) := by
    intro s s' hs hs'
    have h3 := Real.exp_injective ((h1 s hs).symm.trans (h1 s' hs'))
    linarith
  -- change the sign of one other variable
  have hone : ∀ u : U, (fun _ => (1 : ℝ)) u = 1 ∨ (fun _ : U => (1 : ℝ)) u = -1 :=
    fun _ => Or.inl rfl
  have h3 : ∀ i, W i = W' i := by
    intro i
    by_cases hi : i = j
    · rw [hi, hW, hW']
    have hs' : ∀ u, Function.update (fun _ : U => (1 : ℝ)) i (-1) u = 1 ∨
        Function.update (fun _ : U => (1 : ℝ)) i (-1) u = -1 := by
      intro u
      by_cases hu : u = i
      · rw [hu, Function.update_self]
        exact Or.inr rfl
      · rw [Function.update_of_ne hu]
        exact Or.inl rfl
    have h4 := h2 _ _ hone hs'
    rw [Function.update_of_ne (Ne.symm hi)] at h4
    have h5 : ∑ v, (W v - W' v) * Function.update (fun _ : U => (1 : ℝ)) i (-1) v
        = ∑ v, (W v - W' v) * 1 - 2 * (W i - W' i) := by
      rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', ← Finset.sum_sub_distrib,
        Finset.sum_eq_single i]
      · rw [Function.update_self]
        ring
      · intro v _ hv
        rw [Function.update_of_ne hv, sub_self]
      · exact fun h => absurd (Finset.mem_univ i) h
    rw [h5] at h4
    linarith
  -- change all signs
  have h4 : b = b' := by
    have h5 := h2 (fun _ => 1) (fun _ => -1) hone fun _ => Or.inr rfl
    simp only [h3, sub_self, zero_mul, Finset.sum_const_zero, zero_add] at h5
    linarith
  have h5 : W = W' := funext h3
  subst h5 h4
  exact ⟨rfl, rfl, funext fun r => mul_right_cancel₀ (Real.exp_pos _).ne' (h _ hone r)⟩

omit [Fintype I] [Fintype U] in
/-- Helper: no node reads itself. -/
private theorem diag_tnr (N : TanhNet I D U) (u : U) : N.ω u u = 0 := by
  by_contra h
  exact lt_irrefl _ (N.lt_of_edge u u h)

/-- **`tanh` networks whose hidden units all read the input and are all read by the output:** if the
incoming weights from the input are linearly independent over `ℚ` in both networks, and every hidden
unit has a nonzero output scalar, then two networks with the same function are isomorphic up to sign
changes. -/
theorem isoUpToSigns_of_linearIndependent {I : Type} {D : ℕ} {U U' : Type} [Fintype I] [Fintype U]
    [Fintype U'] (N : TanhNet I D U) (N' : TanhNet I D U') {φ : U → (I → ℝ) → ℝ}
    {φ' : U' → (I → ℝ) → ℝ} (hφ : N.IsNodeMap φ) (hφ' : N'.IsNodeMap φ')
    (hN : LinearIndependent ℚ N.ωIn) (hN' : LinearIndependent ℚ N'.ωIn) (hout : ∀ u, N.out u ≠ 0)
    (hout' : ∀ u, N'.out u ≠ 0) (h : ∀ t r, N.output φ t r = N'.output φ' t r) :
    N.IsoUpToSigns N' := by
  classical
  -- the two functions in the variables `τ_u = tanh (ωIn_u · t)`
  obtain ⟨ψ, hψ⟩ := exists_isFree_tnr N
  obtain ⟨ψ', hψ'⟩ := exists_isFree_tnr N'
  obtain ⟨π, σ, hσ, hπ, hK⟩ := exists_equiv_of_tanh_comp_eq hN hN' (hψ.analytic_outer N)
    (hψ'.analytic_outer N') (hψ.fderiv_ne_zero N hout) (hψ'.fderiv_ne_zero N' hout') fun t => by
      funext r
      simp only [outer_tnr, hψ.eq_nodeMap N hφ, hψ'.eq_nodeMap N' hφ']
      exact h t r
  have hσ2 : ∀ u, σ u * σ u = 1 := fun u => by rcases hσ u with h | h <;> rw [h] <;> norm_num
  -- the change of variables `τ'_{π u} = σ_u τ_u`
  let P : (U → ℝ) →L[ℝ] (U' → ℝ) := ContinuousLinearMap.pi fun k =>
    σ (π.symm k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : U => ℝ) (π.symm k)
  have hP : ∀ τ k, P τ k = σ (π.symm k) * τ (π.symm k) := fun τ k => rfl
  have hPπ : ∀ τ u, P τ (π u) = σ u * τ u := fun τ u => by rw [hP, π.symm_apply_apply]
  have hPs : ∀ s : U → ℝ, (∀ u, s u = 1 ∨ s u = -1) → ∀ k, P s k = 1 ∨ P s k = -1 := by
    intro s hs k
    rw [hP]
    rcases hσ (π.symm k) with h1 | h1 <;> rcases hs (π.symm k) with h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  -- the derivatives at the corners
  have hder : ∀ s : U → ℝ, (∀ u, s u = 1 ∨ s u = -1) → ∀ j r,
      N.out j r * Real.exp (-(2 * (s j * (∑ v, N.ω j v * s v + N.θ j))))
        = σ j * N'.out (π j) r * Real.exp (-(2 * (s j *
          (∑ v, σ j * N'.ω (π j) (π v) * σ v * s v + σ j * N'.θ (π j))))) := by
    intro s hs j r
    obtain ⟨L, hL, hL'⟩ := hψ.hasFDerivAt_outer N hs
    obtain ⟨L₁, hL₁, hL₁'⟩ := hψ'.hasFDerivAt_outer N' (hPs s hs)
    have h1 := deriv_unique_tnr (corner_mem_tnr hs) hK hL
      (HasFDerivAt.comp (g := outer_tnr N' ψ') s hL₁ P.hasFDerivAt)
    have h2 : P (Pi.single j 1) = Pi.single (π j) (σ j) := by
      funext k
      rw [hP]
      by_cases hk : k = π j
      · rw [hk, π.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same, mul_one]
      · rw [Pi.single_eq_of_ne hk, Pi.single_eq_of_ne fun h => hk (π.symm_apply_eq.1 h), mul_zero]
    have h3 := congrFun (DFunLike.congr_fun h1 (Pi.single j 1)) r
    rw [ContinuousLinearMap.comp_apply, h2, hL', hL₁', slope_single_tnr, slope_single_tnr, mul_one,
      hPπ, ← π.sum_comp] at h3
    simp only [hPπ] at h3
    rw [h3]
    have h4 : s j * (∑ v, σ j * N'.ω (π j) (π v) * σ v * s v + σ j * N'.θ (π j))
        = σ j * s j * (∑ v, N'.ω (π j) (π v) * (σ v * s v) + N'.θ (π j)) := by
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun v _ => by ring
      · ring
    rw [h4]
    ring
  have hw := fun j => weights_eq_tnr (W := N.ω j)
    (W' := fun v => σ j * N'.ω (π j) (π v) * σ v) (b := N.θ j) (b' := σ j * N'.θ (π j))
    (o := N.out j) (o' := fun r => σ j * N'.out (π j) r) j (diag_tnr N j)
    (by simp only [diag_tnr N', mul_zero, zero_mul]) (hout j) fun s hs r => hder s hs j r
  refine ⟨π, σ, hσ, fun u i => ?_, fun u v => ?_, fun u => ?_, fun r => ?_, fun w r => ?_⟩
  · exact congrFun (hπ u) i
  · have h1 := congrFun (hw u).1 v
    rw [h1]
    linear_combination (-N'.ω (π u) (π v) * σ v * σ v) * hσ2 u - N'.ω (π u) (π v) * hσ2 v
  · rw [(hw u).2.1, ← mul_assoc, hσ2, one_mul]
  · -- the values at the corner `s = 1`
    have hs : ∀ u : U, (fun _ => (1 : ℝ)) u = 1 ∨ (fun _ : U => (1 : ℝ)) u = -1 :=
      fun _ => Or.inl rfl
    have h1 : outer_tnr N ψ (fun _ => 1) r = outer_tnr N' ψ' (P fun _ => 1) r :=
      congrFun (hK _ (corner_mem_tnr hs)) r
    simp only [outer_tnr, hψ.corner N hs, hψ'.corner N' (hPs _ hs)] at h1
    rw [← π.sum_comp] at h1
    simp only [hPπ, mul_one] at h1
    have h2 : ∑ w, N.out w r = ∑ w, N'.out (π w) r * σ w :=
      Finset.sum_congr rfl fun w _ => by rw [(hw w).2.2]; ring
    linarith
  · rw [(hw w).2.2, ← mul_assoc, hσ2, one_mul]

end TanhNet

end Skips
