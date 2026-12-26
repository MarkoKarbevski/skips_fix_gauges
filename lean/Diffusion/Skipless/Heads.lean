import Diffusion.Skipless.Defs
import Diffusion.Skipless.HeadsCount
import HyperLatent.Layers.HeadForm

/-!
# Layers of heads in a network without skips

Paper, Appendix B.2, the case without skips: what the step from one layer to the one before it uses
of an attention layer (`LayerData`), for any scores that are analytic and odd in the two rows
(`HyperLatent.HeadForm`), and for values `val_i(b) = b C_i` that are linear in the row `b`.

* `nonempty_layerData_heads`: the data, at good weights at which `S = ∑_i C_i` is invertible.

The proof. The free numbers are the attention weights off the diagonal; the weight that a token does
not give to other tokens stays with the token itself. The output is `∑_i π_i n C_i`. If all weight
stays with the tokens themselves it is `n S`, so every output `o` is the output at `n = o S⁻¹` with
these weights, and a derivative that depends on the output alone is given by its values there. This
is an identity between analytic functions of `n` and of the weights. Its part of first order in `n`
says that `Z C_i + Ċ_i = C_i Z'` for every head. A token `t` with the row `n_t = 0` has scores that
do not move, and gives `⟨b Z, b⟩ = 0` for every row `b`, so `Z` is antisymmetric. What is left says
that no score moves along `(n Z, η)`. This count is in `HeadsCount.lean`; here are the derivative of
the layer (`fderiv_out_hd`) and the proof that its attention weights are free (`freeFamily_hd`).
-/

namespace Diffusion

open Matrix Skips Filter
open HyperLatent (LayerSpec HeadForm)
open scoped Matrix.Norms.Elementwise Topology

variable {T d : Type} [Fintype T] [DecidableEq T] [Fintype d] [DecidableEq d]

/-! ### The attention weights and their derivative -/

section Weights

variable {sees : T → T → Prop} [DecidableRel sees] {H : Type}

/-- Helper: the attention weights of the scores `Z_i` are `offWeights` of their entries off the
diagonal. -/
private theorem attnWeights_eq_hd (hrefl : ∀ t, sees t t) (Z : H → Matrix T T ℝ) (i : H) :
    offWeights sees (fun i p => attnWeights sees (Z i) p.1.1 p.1.2) i = attnWeights sees (Z i) := by
  refine offWeights_eq_of_row_sum (fun i => attnWeights sees (Z i)) (fun i t => ?_)
    (fun i t s h => ?_) i
  · have hpos : 0 < ∑ r, if sees t r then Real.exp (Z i t r) else 0 :=
      Finset.sum_pos' (fun r _ => by split_ifs <;> positivity)
        ⟨t, Finset.mem_univ t, by rw [ite_eq_left (hrefl t)]; positivity⟩
    refine Eq.trans ?_ (div_self hpos.ne')
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [attnWeights, Matrix.of_apply]
    split_ifs <;> simp
  · simp [attnWeights, h]

omit [Fintype T] [DecidableEq T] in
/-- Helper: the line `τ ↦ a + τ b` has the velocity `b`. -/
private theorem hasDerivAt_line_hd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : HasDerivAt (fun τ : ℝ => a + τ • b) b 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  rwa [one_smul] at h

omit [Fintype T] [DecidableEq T] in
/-- Helper: the product rule for matrix-valued functions of one real variable. -/
private theorem hasDerivAt_matMul_hd {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ} {A' : Matrix m n ℝ} {B' : Matrix n p ℝ}
    {τ : ℝ} (hA : HasDerivAt A A' τ) (hB : HasDerivAt B B' τ) :
    HasDerivAt (fun s => A s * B s) (A' * B τ + A τ * B') τ := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun i => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA t) j).mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB j) i)
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact h

omit [DecidableEq T] in
/-- Helper: **the derivative of the attention weights** along a curve of scores is `weightDot`. -/
private theorem hasDerivAt_attnWeights_hd {Z : ℝ → Matrix T T ℝ} {Z' : Matrix T T ℝ} {τ : ℝ}
    (hZ : HasDerivAt Z Z' τ) :
    HasDerivAt (fun s => attnWeights sees (Z s)) (weightDot (attnWeights sees (Z τ)) Z') τ := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun s => ?_
  by_cases hts : sees t s
  swap
  · have h0 : ∀ y : Matrix T T ℝ, attnWeights sees y t s = 0 := fun y => by
      simp [attnWeights, hts]
    show HasDerivAt (fun σ => attnWeights sees (Z σ) t s)
      (attnWeights sees (Z τ) t s * (Z' t s - ∑ r, attnWeights sees (Z τ) t r * Z' t r)) τ
    simp only [h0, zero_mul]
    exact hasDerivAt_const _ _
  -- numerator and denominator
  have hentry : ∀ r, HasDerivAt (fun σ => Z σ t r) (Z' t r) τ := fun r =>
    hasDerivAt_pi.1 (hasDerivAt_pi.1 hZ t) r
  have hterm : ∀ r, HasDerivAt (fun σ => if sees t r then Real.exp (Z σ t r) else 0)
      (if sees t r then Real.exp (Z τ t r) * Z' t r else 0) τ := by
    intro r
    by_cases hr : sees t r
    · simp only [hr, ite_true]
      exact (hentry r).exp
    · simp only [hr, ite_false]
      exact hasDerivAt_const _ _
  have hS := HasDerivAt.fun_sum (u := Finset.univ) fun r _ => hterm r
  have hpos : 0 < ∑ r, if sees t r then Real.exp (Z τ t r) else 0 :=
    Finset.sum_pos' (fun r _ => by split_ifs <;> positivity)
      ⟨s, Finset.mem_univ s, by rw [ite_eq_left hts]; positivity⟩
  have hq := (hentry s).exp.div hS hpos.ne'
  have hfun : (fun σ => attnWeights sees (Z σ) t s)
      = fun σ => Real.exp (Z σ t s) / ∑ r, if sees t r then Real.exp (Z σ t r) else 0 := by
    funext σ
    simp [attnWeights, hts]
  show HasDerivAt (fun σ => attnWeights sees (Z σ) t s)
    (attnWeights sees (Z τ) t s * (Z' t s - ∑ r, attnWeights sees (Z τ) t r * Z' t r)) τ
  rw [hfun]
  refine hq.congr_deriv ?_
  -- the quotient rule gives the covariance form
  obtain ⟨D, hD⟩ : ∃ D, D = ∑ r, if sees t r then Real.exp (Z τ t r) else 0 := ⟨_, rfl⟩
  have hsum : ∑ r, attnWeights sees (Z τ) t r * Z' t r
      = (∑ r, if sees t r then Real.exp (Z τ t r) * Z' t r else 0) / D := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : sees t r
    · simp only [attnWeights, Matrix.of_apply, hr, ite_true, ← hD]
      ring
    · simp [attnWeights, hr]
  have hP : attnWeights sees (Z τ) t s = Real.exp (Z τ t s) / D := by
    simp only [attnWeights, Matrix.of_apply, hts, ite_true, ← hD]
  rw [hsum, hP, ← hD]
  have hD0 : D ≠ 0 := by rw [hD]; exact hpos.ne'
  field_simp

end Weights

/-! ### The layer -/

section Layer

variable {s : LayerSpec T d} {sees : T → T → Prop} [DecidableRel sees] {H : Type} [Fintype H]
  {F : HeadForm s sees H} {C : H → s.Wt → Matrix d d ℝ}

/-- Helper: the score of the token `r'` for the token `r` in the head `i`, as a function of the
weights and of the two rows together. -/
private def scFun_hd (F : HeadForm s sees H) (i : H) (r r' : T)
    (z : s.Wt × (d → ℝ) × (d → ℝ)) : ℝ :=
  F.sc i r r' z.1 z.2.1 z.2.2

variable (F) in
/-- Helper: **the attention weights off the diagonal** at the input `n` and the scale `λ`. -/
private noncomputable def wts_hd (q : s.Wt) (lam : ℝ) (n : Matrix T d ℝ) (i : H)
    (p : OffDiag sees) : ℝ :=
  attnWeights sees (Matrix.of fun r r' => lam * F.sc i r r' q (n r) (n r') + F.bias i r r')
    p.1.1 p.1.2

variable (F) in
omit [DecidableEq d] [DecidableEq T] in
/-- Helper: a score is `0` if the first row is `0`. -/
private theorem sc_zero_left_hd (i : H) (r r' : T) (q : s.Wt) (b : d → ℝ) :
    F.sc i r r' q 0 b = 0 := by
  have h := F.sc_neg_left i r r' q 0 b
  rw [neg_zero] at h
  linarith

variable (F) in
omit [DecidableEq d] [DecidableEq T] in
/-- Helper: a score is `0` if the second row is `0`. -/
private theorem sc_zero_right_hd (i : H) (r r' : T) (q : s.Wt) (a : d → ℝ) :
    F.sc i r r' q a 0 = 0 := by
  have h := F.sc_neg_right i r r' q a 0
  rw [neg_zero] at h
  linarith

omit [DecidableEq T] in
/-- Helper: the matrices `C_i` of the values are analytic in the weights. -/
private theorem analyticAt_values_hd (hC : ∀ i q b, F.val i q b = b ᵥ* C i q) (i : H) (q : s.Wt) :
    AnalyticAt ℝ (C i) q := by
  refine analyticAt_pi_iff.2 fun a => ?_
  have h1 : (fun q => C i q a) = fun q => F.val i q (Pi.single a 1) := funext fun q => by
    rw [hC, single_one_vecMul]
    rfl
  rw [h1]
  exact (F.analytic_val i (q, Pi.single a 1) trivial).comp_of_eq
    (analyticAt_id.prod analyticAt_const) rfl

omit [DecidableEq d] [DecidableEq T] in
/-- Helper: **the output of the layer** at the weights `scale λ q` is `∑_i P_i n C_i(q)`, where the
`P_i` are the attention weights of the scores `λ sc_i + b_i`. -/
private theorem out_scale_hd (hC : ∀ i q b, F.val i q b = b ᵥ* C i q) (q : s.Wt) (lam : ℝ)
    (n : Matrix T d ℝ) : s.out (F.scale lam q) n = headsOut (fun i => C i q)
      (fun i => attnWeights sees (Matrix.of fun r r' =>
        lam * F.sc i r r' q (n r) (n r') + F.bias i r r')) n := by
  funext t
  have hrow : ∀ g : H → Matrix T d ℝ, (∑ i, g i) t = ∑ i, g i t := fun g => Finset.sum_apply _ _ _
  rw [F.out_eq]
  unfold headsOut
  rw [hrow]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [F.val_scale, F.sc_scale, hC]
  have hsum : ∀ (P : Matrix T T ℝ), (P * n) t = ∑ r, P t r • n r := fun P =>
    Matrix.vecMul_eq_sum _ _
  rw [Matrix.mul_apply_eq_vecMul, hsum, Matrix.sum_vecMul]
  exact Finset.sum_congr rfl fun r _ => (Matrix.smul_vecMul _ _ _).symm

omit [DecidableEq d] in
/-- Helper: the output of the layer, written with the free numbers. -/
private theorem out_family_hd (hC : ∀ i q b, F.val i q b = b ᵥ* C i q) (hrefl : ∀ r, sees r r)
    (q : s.Wt) (lam : ℝ) (n : Matrix T d ℝ) : s.out (F.scale lam q) n
      = headsOut (fun i => C i q) (offWeights sees (wts_hd F q lam n)) n := by
  rw [out_scale_hd hC]
  congr 1
  funext i
  exact (attnWeights_eq_hd hrefl (fun i => Matrix.of fun r r' =>
    lam * F.sc i r r' q (n r) (n r') + F.bias i r r') i).symm

/-- Helper: **the derivative of the layer** in the input and in the weights, at the weights
`scale λ q` and along `(u, scale λ η)`, written with its attention weights. -/
private theorem fderiv_out_hd
    (hs : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ)
    (hC : ∀ i q b, F.val i q b = b ᵥ* C i q) (hrefl : ∀ r, sees r r)
    (q : s.Wt) (lam : ℝ) (n u : Matrix T d ℝ) (η : s.Wt) :
    fderiv ℝ (fun p : Matrix T d ℝ × s.Wt => s.out p.2 p.1) (n, F.scale lam q) (u, F.scale lam η)
      = headDotVal (fun i => C i q) (fun i => (fderiv ℝ (C i) q : s.Wt →ₗ[ℝ] Matrix d d ℝ))
          (n, wts_hd F q lam n) (u, η)
        + lam • headDotSc (scFun_hd F) (fun i => C i q) q (n, wts_hd F q lam n) (u, η) := by
  -- the layer along the line `τ ↦ (n + τ u, scale λ (q + τ η))`
  have hline : HasDerivAt (fun τ : ℝ => ((n, F.scale lam q) : Matrix T d ℝ × s.Wt)
      + τ • (u, F.scale lam η)) (u, F.scale lam η) 0 := hasDerivAt_line_hd _ _
  have hdiff : DifferentiableAt ℝ (fun p : Matrix T d ℝ × s.Wt => s.out p.2 p.1)
      (n, F.scale lam q) :=
    ((hs (F.scale lam q, n) trivial).comp_of_eq (analyticAt_snd.prod analyticAt_fst)
      rfl).differentiableAt
  have h1 : HasDerivAt (fun τ : ℝ => s.out (F.scale lam (q + τ • η)) (n + τ • u))
      (fderiv ℝ (fun p : Matrix T d ℝ × s.Wt => s.out p.2 p.1) (n, F.scale lam q)
        (u, F.scale lam η)) 0 := by
    have h2 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
      (by rw [zero_smul, add_zero])
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_)
    show s.out (F.scale lam (q + τ • η)) (n + τ • u)
      = s.out (F.scale lam q + τ • F.scale lam η) (n + τ • u)
    rw [map_add, map_smul]
  refine h1.unique ?_
  simp only [out_scale_hd hC]
  -- the derivative of the scores
  have hn := hasDerivAt_line_hd n u
  have hsc : ∀ i, HasDerivAt (fun τ : ℝ => (Matrix.of fun r r' =>
      lam * F.sc i r r' (q + τ • η) ((n + τ • u) r) ((n + τ • u) r') + F.bias i r r'
        : Matrix T T ℝ)) (lam • headScDot (scFun_hd F i) q n u η) 0 := fun i => by
    refine hasDerivAt_pi.2 fun r => hasDerivAt_pi.2 fun r' => ?_
    have h2 := (F.analytic_sc i r r' (q, n r, n r') trivial).differentiableAt.hasFDerivAt
    have h3 := h2.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line_hd
      ((q, n r, n r') : s.Wt × (d → ℝ) × (d → ℝ)) (η, u r, u r')) (by rw [zero_smul, add_zero])
    exact (h3.const_mul lam).add_const (F.bias i r r')
  -- the derivative of the values
  have hval : ∀ i, HasDerivAt (fun τ : ℝ => C i (q + τ • η)) (fderiv ℝ (C i) q η) 0 := fun i =>
    (analyticAt_values_hd hC i q).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (hasDerivAt_line_hd q η) (by rw [zero_smul, add_zero])
  unfold headsOut
  refine (HasDerivAt.fun_sum fun i _ => hasDerivAt_matMul_hd (hasDerivAt_matMul_hd
    (hasDerivAt_attnWeights_hd (sees := sees) (hsc i)) hn) (hval i)).congr_deriv ?_
  rw [headDotVal_apply, headDotSc_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hP : offWeights sees (wts_hd F q lam n) i = attnWeights sees (Matrix.of fun r r' =>
      lam * F.sc i r r' q (n r) (n r') + F.bias i r r') :=
    attnWeights_eq_hd hrefl (fun i => Matrix.of fun r r' =>
      lam * F.sc i r r' q (n r) (n r') + F.bias i r r') i
  simp only [zero_smul, add_zero]
  rw [hP, weightDot_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, add_assoc,
    add_comm]
  rfl

omit [DecidableEq T] in
/-- Helper: a direction of the weights that does not move `C_i` moves no value of the head `i`. -/
private theorem fderiv_val_hd (hC : ∀ i q b, F.val i q b = b ᵥ* C i q) (i : H) (q η : s.Wt)
    (b : d → ℝ) (h : fderiv ℝ (C i) q η = 0) : fderiv ℝ (fun q' => F.val i q' b) q η = 0 := by
  have h1 : HasFDerivAt (fun q' => F.val i q' b)
      ((LinearMap.toContinuousLinearMap (Matrix.vecMulBilin ℝ ℝ b)).comp (fderiv ℝ (C i) q)) q := by
    have h2 := (LinearMap.toContinuousLinearMap (Matrix.vecMulBilin ℝ ℝ b)).hasFDerivAt.comp q
      (analyticAt_values_hd hC i q).differentiableAt.hasFDerivAt
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun q' => hC i q' b)
  rw [h1.fderiv]
  show b ᵥ* fderiv ℝ (C i) q η = 0
  rw [h, Matrix.vecMul_zero]

omit [DecidableEq T] [DecidableEq d] in
/-- Helper: the derivative of a score in the weights alone. -/
private theorem fderiv_sc_hd (i : H) (r r' : T) (q η : s.Wt) (a b : d → ℝ) :
    fderiv ℝ (fun q' => F.sc i r r' q' a b) q η
      = fderiv ℝ (scFun_hd F i r r') (q, a, b) (η, 0, 0) := by
  have h1 := HasFDerivAt.comp (g := scFun_hd F i r r')
    (f := fun q' : s.Wt => ((q', a, b) : s.Wt × (d → ℝ) × (d → ℝ))) q
    (F.analytic_sc i r r' (q, a, b) trivial).differentiableAt.hasFDerivAt
    (hasFDerivAt_prodMk_left q (a, b))
  exact DFunLike.congr_fun h1.fderiv η

omit [Fintype T] [DecidableEq T] [DecidableEq d] in
/-- Helper: `N(0) = 0`. -/
private theorem rmsNorm_zero_hd (ε : ℝ) : rmsNorm ε (0 : Matrix T d ℝ) = 0 := by
  funext r
  exact smul_zero (Real.sqrt _)⁻¹

/-! ### The attention weights are free -/

omit [DecidableEq T] [DecidableEq d] in
/-- Helper: the scores at `N(h)` are analytic in `h`. -/
private theorem analyticAt_sc_rmsNorm_hd (F : HeadForm s sees H) (q : s.Wt)
    {g : Matrix T d ℝ → Matrix T d ℝ} {h : Matrix T d ℝ} (hg : AnalyticAt ℝ g h) (i : H)
    (r r' : T) : AnalyticAt ℝ (fun h => F.sc i r r' q (g h r) (g h r')) h :=
  (F.analytic_sc i r r' (q, g h r, g h r') trivial).comp_of_eq
    (analyticAt_const.prod ((analyticAt_pi_iff.1 hg r).prod (analyticAt_pi_iff.1 hg r'))) rfl

/-- Helper: numbers that are free in the sense of `HyperLatent.FreeOn` for all states form a free
family, also after a linear map onto another space. -/
private theorem freeFamily_of_freeOn_hd {X Y Y' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
    {wf : ℝ → X → Y} (h : HyperLatent.FreeOn Set.univ wf) (e : Y →L[ℝ] Y')
    (he : Function.Surjective e) : FreeFamily Set.univ Set.univ fun lam x => e (wf lam x) where
  mem := Eventually.of_forall fun _ _ _ => trivial
  free m S ψ hψ hz a ha p _ := by
    choose y hy using fun i => he (p i).2
    have h1 := h m Set.univ isOpen_univ (fun _ _ _ => trivial) S
      (fun a z => ψ a fun i => (z.1 i, e (z.2 i))) (fun a ha z _ => ?_)
      (fun x _ => hz x fun _ => trivial) a ha (fun i => (p i).1, y) ⟨trivial, trivial⟩
    · have h2 : (fun i => ((p i).1, e (y i))) = p := funext fun i => Prod.ext rfl (hy i)
      rw [← h2]
      exact h1
    · refine (hψ a ha (fun i => (z.1 i, e (z.2 i))) fun _ => ⟨trivial, trivial⟩).comp_of_eq
        (analyticAt_pi_iff.2 fun i => ?_) rfl
      exact (analyticAt_pi_iff.1 analyticAt_fst i).prod
        ((e.analyticAt _).comp_of_eq (analyticAt_pi_iff.1 analyticAt_snd i) rfl)

/-- Helper: **the attention weights off the diagonal are free:** no combination of the scores with
integer coefficients is constant on an open set of hidden states, since it would vanish for all
rows, against the condition `indep` on the weights `q`. -/
private theorem freeFamily_hd (hrefl : ∀ r, sees r r) {q : s.Wt} {t s₁ s₂ : T} {sym : ℕ}
    (hq : F.Good q t s₁ s₂ sym) {ε : ℝ} (hε : 0 < ε) :
    FreeFamily (Set.univ : Set (Matrix T d ℝ)) Set.univ
      fun lam h => wts_hd F q lam (rmsNorm ε h) := by
  -- `d` is not empty, since the matrix `B` of the good weights is not zero
  have hd : Nonempty d := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hq.B_ne_zero (Matrix.ext fun a _ => (IsEmpty.false a).elim)
  have : Nonempty T := ⟨t⟩
  have : Nontrivial (Matrix T d ℝ) := inferInstanceAs (Nontrivial (T → d → ℝ))
  have hN : ∀ h : Matrix T d ℝ, AnalyticAt ℝ (rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) h :=
    fun h => analyticOnNhd_rmsNorm hε h trivial
  have hfree := HyperLatent.freeOn_softmax sees id (fun t _ => hrefl t)
    (fun i r r' (h : Matrix T d ℝ) => F.sc i r r' q (rmsNorm ε h r) (rmsNorm ε h r')) F.bias
    (N := Set.univ) (fun i r r' h _ => analyticAt_sc_rmsNorm_hd F q (hN h) i r r') ?_
  · -- the free numbers of the two libraries are the same, in another order of the indices
    let e : (∀ t : T, H → {s : T // sees t s ∧ s ≠ id t} → ℝ) →ₗ[ℝ] (H → OffDiag sees → ℝ) :=
      { toFun := fun y i p => y p.1.1 i ⟨p.1.2, p.2.2, Ne.symm p.2.1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact freeFamily_of_freeOn_hd hfree (LinearMap.toContinuousLinearMap e) fun y =>
      ⟨fun t i s => y i ⟨(t, s), Ne.symm s.2.2, s.2.1⟩, rfl⟩
  · intro κ hmask hrow hκ O _ hO ⟨h₀, hh₀⟩ c
    by_contra hcon
    push Not at hcon
    -- the combination of the scores for the rows `v`
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix T d ℝ → ℝ, Φ = fun v =>
        ∑ i, ∑ r, ∑ r', (κ i r r' : ℝ) * F.sc i r r' q (v r) (v r') := ⟨_, rfl⟩
    have hΦan : ∀ (g : Matrix T d ℝ → Matrix T d ℝ) (h : Matrix T d ℝ), AnalyticAt ℝ g h →
        AnalyticAt ℝ (fun h => Φ (g h)) h := fun g h hg => by
      rw [hΦ]
      exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun r _ =>
        Finset.analyticAt_fun_sum _ fun r' _ =>
          analyticAt_const.fun_mul (analyticAt_sc_rmsNorm_hd F q hg i r r')
    have hpre : IsPreconnected (Set.univ : Set (Matrix T d ℝ)) :=
      (isPreconnected_univ : IsPreconnected (Set.univ : Set (T → d → ℝ)))
    -- it is constant at all `N(h)`, by analyticity, and `0` at `h = 0`
    have h1 : ∀ h, Φ (rmsNorm ε h) = c := fun h => by
      have h2 : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ => Φ (rmsNorm ε h)) Set.univ :=
        fun h _ => hΦan _ h (hN h)
      refine h2.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hpre (Set.mem_univ h₀) ?_
        (Set.mem_univ h)
      filter_upwards [hO.mem_nhds hh₀] with h hh
      rw [hΦ]
      exact hcon h hh
    have h3 : Φ 0 = 0 := by
      rw [hΦ]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ =>
        Finset.sum_eq_zero fun r' _ => ?_
      show (κ i r r' : ℝ) * F.sc i r r' q 0 0 = 0
      rw [sc_zero_left_hd, mul_zero]
    have hc : c = 0 := by rw [← h1 0, rmsNorm_zero_hd, h3]
    -- so it vanishes on the open image of `N`, and for all rows
    have h5 : ∀ v, Φ v = 0 := fun v => by
      have h6 : AnalyticOnNhd ℝ Φ Set.univ := fun v _ => hΦan id v analyticAt_id
      refine h6.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hpre
        (Set.mem_univ (rmsNorm ε (0 : Matrix T d ℝ))) ?_ (Set.mem_univ v)
      filter_upwards [(isOpenMap_rmsNorm hε).isOpen_range.mem_nhds (Set.mem_range_self 0)]
        with v hv
      obtain ⟨h, rfl⟩ := hv
      rw [h1, hc]
    obtain ⟨v, hv⟩ := hq.indep κ hmask hrow hκ
    refine hv ?_
    have h6 := h5 v
    rwa [hΦ] at h6

/-! ### The data -/

/-- Helper: **the coefficients of the derivative of the output:** the part from the values has the
power `0` of `λ`, and the part from the scores the power `1`. -/
private noncomputable def dotCoeff_hd (F : HeadForm s sees H) (C : H → s.Wt → Matrix d d ℝ)
    (q : s.Wt) (a : ℤ) (x : Matrix T d ℝ × (H → OffDiag sees → ℝ)) :
    (Matrix T d ℝ × s.Wt) →L[ℝ] Matrix T d ℝ :=
  LinearMap.toContinuousLinearMap (if a = 0
    then headDotVal (fun i => C i q) (fun i => (fderiv ℝ (C i) q : s.Wt →ₗ[ℝ] Matrix d d ℝ)) x
    else headDotSc (scFun_hd F) (fun i => C i q) q x)

omit [DecidableEq d] in
/-- Helper: the derivative at the scale `λ`, from its two coefficients. -/
private theorem sum_dotCoeff_hd (F : HeadForm s sees H) (C : H → s.Wt → Matrix d d ℝ)
    (q : s.Wt) (lam : ℝ) (x : Matrix T d ℝ × (H → OffDiag sees → ℝ)) (z : Matrix T d ℝ × s.Wt) :
    (∑ a ∈ ({0, 1} : Finset ℤ), lam ^ a • dotCoeff_hd F C q a x) z
      = headDotVal (fun i => C i q) (fun i => (fderiv ℝ (C i) q : s.Wt →ₗ[ℝ] Matrix d d ℝ)) x z
        + lam • headDotSc (scFun_hd F) (fun i => C i q) q x z := by
  rw [Finset.sum_pair zero_ne_one, zpow_zero, zpow_one, one_smul]
  rfl

omit [DecidableEq d] in
/-- Helper: the coefficients are analytic in the input and in the free numbers. -/
private theorem analyticOnNhd_dotCoeff_hd (F : HeadForm s sees H) (C : H → s.Wt → Matrix d d ℝ)
    (q : s.Wt) (a : ℤ) (z : Matrix T d ℝ × s.Wt) :
    AnalyticOnNhd ℝ (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => dotCoeff_hd F C q a x z)
      Set.univ := by
  by_cases ha : a = 0
  · subst ha
    exact analyticOnNhd_headDotVal (fun i => C i q) _ z
  · have h : (fun x : Matrix T d ℝ × (H → OffDiag sees → ℝ) => dotCoeff_hd F C q a x z)
        = fun x => headDotSc (scFun_hd F) (fun i => C i q) q x z := by
      funext x
      unfold dotCoeff_hd
      rw [ite_eq_right ha]
      rfl
    rw [h]
    exact analyticOnNhd_headDotSc (fun i r r' => F.analytic_sc i r r') _ q z

end Layer

/-- **The data of a layer of heads** whose values are linear in the row, at good weights `q`: `S =
∑_i C_i(q)` is invertible, every token attends to itself, and the token `t` attends to `s₁` and
`s₂`.
-/
theorem nonempty_layerData_heads {s : LayerSpec T d} {sees : T → T → Prop} [DecidableRel sees]
    {H : Type} [Fintype H] (F : HeadForm s sees H)
    (hs : AnalyticOnNhd ℝ (fun p : s.Wt × Matrix T d ℝ => s.out p.1 p.2) Set.univ)
    (C : H → s.Wt → Matrix d d ℝ)
    (hC : ∀ i q b, F.val i q b = b ᵥ* C i q) {q : s.Wt} {t s₁ s₂ : T} {sym : ℕ}
    (hq : F.Good q t s₁ s₂ sym) (hS : IsUnit (∑ i, C i q)) (hrefl : ∀ r, sees r r) (h1 : s₁ ≠ t)
    (h2 : s₂ ≠ t) (hs1 : sees t s₁) (hs2 : sees t s₂) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (LayerData s ε (Fintype.card d * (Fintype.card d - 1) / 2 + sym)) := by
  classical
  -- the scores, their analyticity, and `S` with its inverse
  have hsc : ∀ i r r', AnalyticOnNhd ℝ (scFun_hd F i r r') Set.univ :=
    fun i r r' => F.analytic_sc i r r'
  obtain ⟨S', hS1, hS2⟩ := isUnit_iff_exists.1 hS
  -- the directions that move neither the values nor the scores of `s₁` and `s₂`
  have hflat : ∀ V : Submodule ℝ s.Wt,
      (∀ η ∈ V, (∀ i, (fderiv ℝ (C i) q : s.Wt →ₗ[ℝ] Matrix d d ℝ) η = 0) ∧ ∀ i a b,
        fderiv ℝ (scFun_hd F i t s₁) (q, a, b) (η, 0, 0) = 0
          ∧ fderiv ℝ (scFun_hd F i t s₂) (q, a, b) (η, 0, 0) = 0) → Module.finrank ℝ V ≤ sym := by
    intro V hV
    refine hq.finrank_flat_le V fun η hη => ⟨fun i b => ?_, fun i a b => ?_⟩
    · exact fderiv_val_hd hC i q η b ((hV η hη).1 i)
    · rw [fderiv_sc_hd, fderiv_sc_hd]
      exact (hV η hη).2 i a b
  have hcount := exists_headCount
    (Cd := fun i => (fderiv ℝ (C i) q : s.Wt →ₗ[ℝ] Matrix d d ℝ)) hε hsc
    (fun i r r' q b => sc_zero_left_hd F i r r' q b)
    (fun i r r' q a => sc_zero_right_hd F i r r' q a)
    (fun i => (hq.val_ne_zero i).imp fun b hb => by rwa [← hC]) hS hrefl h1 h2 hs1 hs2 hflat
  have hpre : IsPreconnected (Set.univ : Set (Matrix T d ℝ)) :=
    (isPreconnected_univ : IsPreconnected (Set.univ : Set (T → d → ℝ)))
  exact ⟨{
    Y := H → OffDiag sees → ℝ
    B := Set.univ
    isOpen_B := isOpen_univ
    isPreconnected_B := hpre
    W := Set.univ
    isOpen_W := isOpen_univ
    isPreconnected_W := isPreconnected_univ
    q := fun lam => F.scale lam q
    scale := F.scale
    scale_injective := F.scale_injective
    wf := fun lam h => wts_hd F q lam (rmsNorm ε h)
    isFree := freeFamily_hd hrefl hq hε
    out := fun p => headsOut (fun i => C i q) (offWeights sees p.2) p.1
    analytic_out := analyticOnNhd_headsOut _
    S := {0, 1}
    dot := dotCoeff_hd F C q
    analytic_dot := fun a _ z => analyticOnNhd_dotCoeff_hd F C q a z
    out_eq := Eventually.of_forall fun lam h _ => out_family_hd hC hrefl q lam (rmsNorm ε h)
    dot_eq := Eventually.of_forall fun lam h _ u η =>
      (fderiv_out_hd hs hC hrefl q lam (rmsNorm ε h) u η).trans
        (sum_dotCoeff_hd F C q lam _ (u, η)).symm
    out_open := by
      -- at `y = 0` the outputs are the `n S`, with `n` in the open image of `N`
      have hcont : Continuous fun h' : Matrix T d ℝ => h' * S' :=
        Continuous.matrix_mul continuous_id continuous_const
      refine ⟨0, interior_maximal (s := _)
        (t := (fun h' => h' * S') ⁻¹' (Set.range (rmsNorm ε))) ?_
        ((isOpenMap_rmsNorm hε).isOpen_range.preimage hcont) ⟨0, ?_⟩⟩
      · rintro h' ⟨h, hh⟩
        have hh' : rmsNorm ε h = h' * S' := hh
        refine ⟨h, trivial, 0, trivial, ?_⟩
        rw [headsOut_offWeights_zero, hh', Matrix.mul_assoc, hS2, Matrix.mul_one]
      · show rmsNorm ε (0 : Matrix T d ℝ) = 0 * S'
        rw [Matrix.zero_mul]
        exact rmsNorm_zero_hd ε
    injective := by
      -- at `y = 0` the derivative along `u` is `𝐃N(h) u S`
      refine ⟨1, one_pos, 0, trivial, 0, trivial, fun u hu => ?_⟩
      rw [sum_dotCoeff_hd, headDotVal_zero, headDotSc_zero, smul_zero, add_zero] at hu
      simp only [map_zero, Finset.sum_const_zero, Matrix.mul_zero, add_zero] at hu
      have h3 := congrArg (· * S') hu
      simp only [Matrix.mul_assoc, hS1, Matrix.mul_one, Matrix.zero_mul] at h3
      exact injective_fderiv_rmsNorm hε 0 (h3.trans (map_zero _).symm)
    count := by
      obtain ⟨Zp, K, hK, hall⟩ := hcount
      have hdot : ∀ (x : Matrix T d ℝ × (H → OffDiag sees → ℝ)) (z : Matrix T d ℝ × s.Wt),
          (∑ a ∈ ({0, 1} : Finset ℤ), (1 : ℝ) ^ a • dotCoeff_hd F C q a x) z
            = headDotVal (fun i => C i q)
                (fun i => (fderiv ℝ (C i) q : s.Wt →ₗ[ℝ] Matrix d d ℝ)) x z
              + headDotSc (scFun_hd F) (fun i => C i q) q x z := fun x z => by
        rw [sum_dotCoeff_hd, one_smul]
      refine ⟨1, one_pos, Zp, K, hK, fun p U F' hUo hUd hF => ?_⟩
      simp only [hdot] at hF ⊢
      obtain ⟨h3, h4⟩ := hall p U F' hUo hUd fun h y => hF h trivial y trivial
      exact ⟨fun h _ y _ => h3 _ y, h4⟩ }⟩

end Diffusion
