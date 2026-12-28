import LSTM.General.Blocks
import LinearHybrid.General.GenericKernel
import LinearHybrid.General.Tangent

/-!
# The part of a network after a hidden state

Paper, Appendix B.4. The networks are those of `Block`s, and behind the last block stands any end, a
`Rest` such as the readout.

* `tailRest`: the blocks with an end behind them, as the part of a network after the first hidden
  state.
* `exists_tailRest`: **the induction over the layers,** from the last to the first: there are
  weights of the blocks with (G1), and with the bounds of (G2) for the pairs `(Z, η)` and for the
  directions `η` with `Z = 0`, in terms of the numbers of free segments.
* `readout_props`: "The readout. A readout of rank `d` is good at `L`."
* `generically_out_mul_eq_zero`, `exists_segments`, `hasDerivAt_hidden`: what the upper bound uses:
  one change of basis for every free segment, and the motions of the hidden states.
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {d dOut : Type} {L : ℕ} [Fintype d]

/-! ### Helpers: derivatives along curves -/

/-- The chain rule for a map of two arguments along a curve: the sum of the two partial
derivatives. -/
theorem hasDerivAt_comp_prod {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {F : A × B → C} {a : ℝ → A} {b : ℝ → B} {a' : A} {b' : B} {r : ℝ}
    (hF : DifferentiableAt ℝ F (a r, b r)) (ha : HasDerivAt a a' r) (hb : HasDerivAt b b' r) :
    HasDerivAt (fun s => F (a s, b s))
      (fderiv ℝ (fun q => F (q, b r)) (a r) a' + fderiv ℝ (fun v => F (a r, v)) (b r) b') r := by
  have h1 : HasFDerivAt (fun q => F (q, b r))
      ((fderiv ℝ F (a r, b r)).comp (ContinuousLinearMap.inl ℝ A B)) (a r) :=
    HasFDerivAt.comp (g := F) (a r) hF.hasFDerivAt (hasFDerivAt_prodMk_left (a r) (b r))
  have h2 : HasFDerivAt (fun v => F (a r, v))
      ((fderiv ℝ F (a r, b r)).comp (ContinuousLinearMap.inr ℝ A B)) (b r) :=
    HasFDerivAt.comp (g := F) (b r) hF.hasFDerivAt (hasFDerivAt_prodMk_right (a r) (b r))
  have h := hF.hasFDerivAt.comp_hasDerivAt r (ha.prodMk hb)
  refine h.congr_deriv ?_
  rw [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
    add_zero, zero_add]

/-- The line through `p` along `v` has the derivative `v`. -/
theorem hasDerivAt_line {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (p v : P) : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  rw [one_smul] at h
  exact h

/-- The derivative of a differentiable map along the line through `p` along `v`. -/
theorem hasDerivAt_comp_line {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {F : P → Q} {p : P} (hF : DifferentiableAt ℝ F p)
    (v : P) : HasDerivAt (fun s : ℝ => F (p + s • v)) (fderiv ℝ F p v) 0 :=
  hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hasDerivAt_line p v)
    (by rw [zero_smul, add_zero])

/-- The product rule for matrices along a curve. -/
theorem hasDerivAt_matrix_mul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : ℝ → Matrix m n ℝ} {g : ℝ → Matrix n p ℝ} {f' : Matrix m n ℝ} {g' : Matrix n p ℝ} {r : ℝ}
    (hf : HasDerivAt f f' r) (hg : HasDerivAt g g' r) :
    HasDerivAt (fun s => f s * g s) (f' * g r + f r * g') r := by
  refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hf i) k).fun_mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hg k) j)

/-- The derivative of an analytic map of two arguments in the first one, along a fixed direction, is
analytic in the second one. -/
theorem analyticOnNhd_fderiv_left {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [CompleteSpace C] {F : A × B → C} (hF : AnalyticOnNhd ℝ F Set.univ) (a u : A) :
    AnalyticOnNhd ℝ (fun b => fderiv ℝ (fun a' => F (a', b)) a u) Set.univ := by
  -- it is the derivative in both arguments, along `(u, 0)`
  have h1 : ∀ b, fderiv ℝ (fun a' => F (a', b)) a u = fderiv ℝ F (a, b) (u, 0) := by
    intro b
    have h2 : HasFDerivAt (fun a' => F (a', b))
        ((fderiv ℝ F (a, b)).comp (ContinuousLinearMap.inl ℝ A B)) a :=
      HasFDerivAt.comp (g := F) a (hF (a, b) (Set.mem_univ _)).differentiableAt.hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) a b)
    rw [h2.fderiv]
    rfl
  simp only [h1]
  have h3 : AnalyticOnNhd ℝ (fun z => fderiv ℝ F z (u, 0)) Set.univ := fun z _ =>
    ((ContinuousLinearMap.apply ℝ C ((u, 0) : A × B)).analyticAt _).comp_of_eq
      (hF.fderiv z (Set.mem_univ z)) rfl
  exact h3.comp (analyticOnNhd_const.prod analyticOnNhd_id) (Set.mapsTo_univ _ _)

/-- A matrix that every matrix with rows in `T` multiplies to zero is zero. -/
theorem eq_zero_of_forall_mul_eq_zero {T m n : Type*} [Nonempty T] [Fintype m]
    {M : Matrix m n ℝ} (h : ∀ w : Matrix T m ℝ, w * M = 0) : M = 0 := by
  classical
  obtain ⟨t₀⟩ := ‹Nonempty T›
  refine Matrix.ext_of_single_vecMul fun i => ?_
  rw [Matrix.vecMul_zero]
  exact congrFun (h (Matrix.of fun _ => Pi.single i 1)) t₀

/-! ### Helpers: the hidden states -/

/-- The hidden states are analytic in a parameter `p`, if the weights and the input are. -/
theorem analyticOnNhd_hidden {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : Fin L → Block d} {T : ℕ}
    (hb : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {w : P → BlockWts b} (hw : ∀ ℓ, AnalyticOnNhd ℝ (fun p => w p ℓ) Set.univ)
    {u : P → Matrix (Fin T) d ℝ} (hu : AnalyticOnNhd ℝ u Set.univ) (ℓ : Fin (L + 1)) :
    AnalyticOnNhd ℝ (fun p => hidden b T (w p) (u p) ℓ) Set.univ := by
  induction ℓ using Fin.induction with
  | zero => exact hu
  | succ ℓ ih =>
    have hc := (hb ℓ).comp ((hw ℓ).prod ih) (Set.mapsTo_univ _ _)
    exact hc

/-! ### Helpers: the part of the network behind the first hidden state, for two tokens -/

omit [Fintype d] in
/-- With `L + 1` blocks, the hidden states behind the first block are those of the network without
the first block, started at the output of the first block. -/
theorem hidden_succ (b : Fin (L + 1) → Block d) (T : ℕ) (w : BlockWts b)
    (u : Matrix (Fin T) d ℝ) (k : Fin (L + 1)) :
    hidden b T w u k.succ
      = hidden (fun ℓ => b ℓ.succ) T (fun ℓ => w ℓ.succ) ((b 0).out T (w 0) u) k := by
  induction k using Fin.induction with
  | zero => rfl
  | succ k ih => exact congrArg (fun h => (b k.succ).out T (w k.succ) h) ih

/-- The output of the end `r` as a function of the weights of the blocks before it and of the first
hidden state. -/
def tailOut (b : Fin L → Block d) (r : Rest (Fin 2) d) (w : BlockWts b)
    (h : Matrix (Fin 2) d ℝ) : r.Y :=
  r.B (hidden b 2 w h (Fin.last L))

/-- **The blocks with the end `r` behind them,** as the part of a network after the first hidden
state. -/
noncomputable def tailRest (b : Fin L → Block d) (r : Rest (Fin 2) d) (w : BlockWts b) :
    Rest (Fin 2) d where
  Y := r.Y
  U := BlockWts b × r.U
  B := tailOut b r w
  R h := (fderiv ℝ (fun w' => tailOut b r w' h) w).toLinearMap.coprod
    (r.R (hidden b 2 w h (Fin.last L)))

/-- The output of the end is analytic in the weights and the first hidden state together. -/
theorem analyticOnNhd_tailOut {b : Fin L → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {r : Rest (Fin 2) d} (hr : r.Analytic) :
    AnalyticOnNhd ℝ (fun z : BlockWts b × Matrix (Fin 2) d ℝ => tailOut b r z.1 z.2)
      Set.univ := by
  have hw : ∀ ℓ, AnalyticOnNhd ℝ (fun z : BlockWts b × Matrix (Fin 2) d ℝ => z.1 ℓ) Set.univ :=
    fun ℓ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (b ℓ).Wt) ℓ).analyticOnNhd _).comp
      analyticOnNhd_fst (Set.mapsTo_univ _ _)
  exact hr.output.comp (analyticOnNhd_hidden (fun ℓ => hb ℓ 2) hw analyticOnNhd_snd (Fin.last L))
    (Set.mapsTo_univ _ _)

/-- The blocks with an analytic end behind them are analytic in the first hidden state. -/
theorem analytic_tailRest {b : Fin L → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {r : Rest (Fin 2) d} (hr : r.Analytic) (w : BlockWts b) :
    (tailRest b r w).Analytic := by
  have hF := analyticOnNhd_tailOut hb hr
  have hp : AnalyticOnNhd ℝ (fun h : Matrix (Fin 2) d ℝ => (w, h)) Set.univ :=
    analyticOnNhd_const.prod analyticOnNhd_id
  have h1 : AnalyticOnNhd ℝ (fun h => tailOut b r w h) Set.univ := by
    have h := hF.comp hp (Set.mapsTo_univ _ _)
    exact h
  have h2 : AnalyticOnNhd ℝ (fun h => hidden b 2 w h (Fin.last L)) Set.univ :=
    analyticOnNhd_hidden (fun ℓ => hb ℓ 2) (fun _ => analyticOnNhd_const) analyticOnNhd_id _
  have h3 : ∀ u : BlockWts b × r.U, AnalyticOnNhd ℝ (fun h =>
      fderiv ℝ (fun w' => tailOut b r w' h) w u.1 + r.R (hidden b 2 w h (Fin.last L)) u.2)
        Set.univ := fun u =>
    (analyticOnNhd_fderiv_left hF w u.1).add ((hr.motion u.2).comp h2 (Set.mapsTo_univ _ _))
  exact ⟨h1, h3⟩

/-- The motion of the output with `L + 1` blocks: that of the first block, passed on by the other
blocks, and that of the other blocks. -/
theorem fderiv_tailOut_succ {b : Fin (L + 1) → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {r : Rest (Fin 2) d} (hr : r.Analytic) (w η : BlockWts b)
    (h : Matrix (Fin 2) d ℝ) :
    fderiv ℝ (fun w' => tailOut b r w' h) w η
      = fderiv ℝ (tailOut (fun ℓ => b ℓ.succ) r (fun ℓ => w ℓ.succ)) ((b 0).out 2 (w 0) h)
          (fderiv ℝ (fun q => (b 0).out 2 q h) (w 0) (η 0))
        + fderiv ℝ (fun w' => tailOut (fun ℓ => b ℓ.succ) r w' ((b 0).out 2 (w 0) h))
            (fun ℓ => w ℓ.succ) (fun ℓ => η ℓ.succ) := by
  -- the output of the network along the line through `w` along `η`
  have h1 : HasDerivAt (fun s : ℝ => tailOut b r (w + s • η) h) _ 0 :=
    hasDerivAt_comp_line (F := fun w' => tailOut b r w' h)
      (((analyticOnNhd_tailOut hb hr) (w, h) (Set.mem_univ _)).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl).differentiableAt η
  -- the same with the first block apart
  let w₁ : BlockWts (fun ℓ : Fin L => b ℓ.succ) := fun ℓ => w ℓ.succ
  let η₁ : BlockWts (fun ℓ : Fin L => b ℓ.succ) := fun ℓ => η ℓ.succ
  have ha : HasDerivAt (fun s : ℝ => w₁ + s • η₁) η₁ 0 := hasDerivAt_line w₁ η₁
  have hc : HasDerivAt (fun s : ℝ => (b 0).out 2 (w 0 + s • η 0) h)
      (fderiv ℝ (fun q => (b 0).out 2 q h) (w 0) (η 0)) 0 :=
    hasDerivAt_comp_line (F := fun q => (b 0).out 2 q h)
      (((hb 0 2) (w 0, h) (Set.mem_univ _)).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl).differentiableAt (η 0)
  have h2 := hasDerivAt_comp_prod
    (F := fun z : BlockWts (fun ℓ : Fin L => b ℓ.succ) × Matrix (Fin 2) d ℝ =>
      tailOut (fun ℓ => b ℓ.succ) r z.1 z.2)
    ((analyticOnNhd_tailOut (fun ℓ => hb ℓ.succ) hr) _ (Set.mem_univ _)).differentiableAt ha hc
  simp only [zero_smul, add_zero] at h2
  have h3 := h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s =>
    congrArg r.B (hidden_succ b 2 (w + s • η) h (Fin.last L))))
  exact h3.trans (add_comm _ _)

/-- An injective linear map of the later weights that carries the pairs of equation (16) to such
pairs gives a bound for the dimension. -/
theorem finrank_pairs_le {r r' : Rest (Fin 2) d} (g : r.U →ₗ[ℝ] r'.U)
    (hg : Function.Injective g) (h : ∀ x ∈ r.pairs, (x.1, g x.2) ∈ r'.pairs) :
    Module.finrank ℝ r.pairs ≤ Module.finrank ℝ r'.pairs := by
  let l : r.pairs →ₗ[ℝ] r'.pairs :=
    LinearMap.restrict ((LinearMap.id : Matrix d d ℝ →ₗ[ℝ] Matrix d d ℝ).prodMap g) h
  refine LinearMap.finrank_le_finrank_of_injective (f := l) fun x y hxy => ?_
  have h1 : (x : Matrix d d ℝ × r.U).1 = (y : Matrix d d ℝ × r.U).1 := congrArg (fun z => z.1.1) hxy
  have h2 : g (x : Matrix d d ℝ × r.U).2 = g (y : Matrix d d ℝ × r.U).2 :=
    congrArg (fun z => z.1.2) hxy
  exact Subtype.ext (Prod.ext h1 (hg h2))

omit [Fintype d] in
/-- An injective linear map of the later weights that carries the directions without effect to such
directions gives a bound for the dimension. -/
theorem finrank_commonKer_le {r r' : Rest (Fin 2) d} (g : r.U →ₗ[ℝ] r'.U)
    (hg : Function.Injective g) (h : ∀ x ∈ commonKer r.R, g x ∈ commonKer r'.R) :
    Module.finrank ℝ (commonKer r.R) ≤ Module.finrank ℝ (commonKer r'.R) :=
  LinearMap.finrank_le_finrank_of_injective (f := g.restrict h) fun _ _ hxy =>
    Subtype.ext (hg (congrArg Subtype.val hxy))

/-- **The induction over the blocks,** from the last to the first: behind the blocks stands an end
`r` whose pairs of equation (16) form a space of dimension at most `g`, and whose weights have no
direction without effect. Then there are weights of the blocks at which the derivative of the output
in the first hidden state is injective somewhere, with these bounds for the two dimensions. -/
theorem exists_tailRest {g : ℕ} {r : Rest (Fin 2) d} (hr : r.Analytic) (hreg : r.Regular)
    (hg : Module.finrank ℝ r.pairs ≤ g) (h0 : Module.finrank ℝ (commonKer r.R) = 0)
    (b : Fin L → Block d) (κ : Fin L → Link) (sym : Fin L → ℕ)
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) (hp : ∀ ℓ, (b ℓ).Passes g (κ ℓ) (sym ℓ)) :
    ∃ w : BlockWts b, (tailRest b r w).Regular ∧
      (firstFree κ → Module.finrank ℝ (tailRest b r w).pairs
        ≤ laterFree κ * g + g + ∑ ℓ, sym ℓ) ∧
      (¬ firstFree κ → Module.finrank ℝ (tailRest b r w).pairs
        ≤ laterFree κ * g + ∑ ℓ, sym ℓ) ∧
      Module.finrank ℝ (commonKer (tailRest b r w).R) ≤ laterFree κ * g + ∑ ℓ, sym ℓ := by
  induction L with
  | zero =>
    -- without blocks, only the end is left
    have hinj : Function.Injective (LinearMap.snd ℝ (BlockWts b) r.U) := fun x y h =>
      Prod.ext (funext fun ℓ => ℓ.elim0) h
    have hw : ∀ (h : Matrix (Fin 2) d ℝ) (η : BlockWts b),
        fderiv ℝ (fun w' => tailOut b r w' h) (fun ℓ => ℓ.elim0) η = 0 := fun h η => by
      have e : η = 0 := funext fun ℓ => ℓ.elim0
      rw [e, map_zero]
    have h1 := finrank_pairs_le (r := tailRest b r fun ℓ => ℓ.elim0) (r' := r)
      (LinearMap.snd ℝ (BlockWts b) r.U) hinj fun x hx h => by
        have h2 : fderiv ℝ r.B h (h * x.1)
          + (fderiv ℝ (fun w' => tailOut b r w' h) (fun ℓ => ℓ.elim0) x.2.1 + r.R h x.2.2) = 0 :=
            hx h
        rw [hw, zero_add] at h2
        exact h2
    have h3 := finrank_commonKer_le (r := tailRest b r fun ℓ => ℓ.elim0) (r' := r)
      (LinearMap.snd ℝ (BlockWts b) r.U) hinj fun x hx => mem_commonKer.2 fun h => by
        have h2 : fderiv ℝ (fun w' => tailOut b r w' h) (fun ℓ => ℓ.elim0) x.1 + r.R h x.2 = 0 :=
          mem_commonKer.1 hx h
        rw [hw, zero_add] at h2
        exact h2
    refine ⟨fun ℓ => ℓ.elim0, hreg, fun _ => ?_, fun h => absurd (firstFree_zero κ) h, ?_⟩
    · omega
    · omega
  | succ L ih =>
    obtain ⟨w', hreg', hP1, hP2, hK⟩ := ih (fun ℓ => b ℓ.succ) (fun ℓ => κ ℓ.succ)
      (fun ℓ => sym ℓ.succ) (fun ℓ => hb ℓ.succ) (fun ℓ => hp ℓ.succ)
    -- the first block in front of the others
    obtain ⟨q, hq, hqP, hqK⟩ := hp 0 _ (analytic_tailRest (fun ℓ => hb ℓ.succ) hr w') hreg'
    let w : BlockWts b := Fin.cons q w'
    have hB : tailOut b r w = fun h => tailOut (fun ℓ => b ℓ.succ) r w' ((b 0).out 2 q h) :=
      funext fun h => congrArg r.B (hidden_succ b 2 w h (Fin.last L))
    -- the same directions, with the first block apart from the others
    let l : (BlockWts b × r.U) →ₗ[ℝ]
        ((b 0).Wt × (BlockWts (fun ℓ : Fin L => b ℓ.succ) × r.U)) :=
      { toFun := fun x => (x.1 0, (fun ℓ => x.1 ℓ.succ, x.2))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hl : Function.Injective l := by
      intro x y h
      have h1 : x.1 0 = y.1 0 := congrArg (fun z => z.1) h
      have h2 : ∀ ℓ : Fin L, x.1 ℓ.succ = y.1 ℓ.succ := fun ℓ => congrArg (fun z => z.2.1 ℓ) h
      have h3 : x.2 = y.2 := congrArg (fun z => z.2.2) h
      exact Prod.ext (funext fun ℓ => Fin.cases h1 h2 ℓ) h3
    have hR : ∀ h (x : BlockWts b × r.U), (tailRest b r w).R h x
        = (beforeBlock (tailRest (fun ℓ => b ℓ.succ) r w') (b 0) q).R h (l x) := by
      intro h x
      have h1 := fderiv_tailOut_succ hb hr w x.1 h
      have h2 : r.R (hidden b 2 w h (Fin.last (L + 1))) x.2
          = r.R (hidden (fun ℓ => b ℓ.succ) 2 w' ((b 0).out 2 q h) (Fin.last L)) x.2 :=
        congrArg (fun h => r.R h x.2) (hidden_succ b 2 w h (Fin.last L))
      have h3 : ∀ a c e f k : r.Y, a = c + e → f = k → a + f = c + (e + k) :=
        fun a c e f k h h' => by rw [h, h', add_assoc]
      exact h3 _ _ _ _ _ h1 h2
    have h1 := finrank_pairs_le (r := tailRest b r w)
      (r' := beforeBlock (tailRest (fun ℓ => b ℓ.succ) r w') (b 0) q) l hl fun x hx h => by
        have h2 : ∀ a c e f : r.Y, a + c = 0 → a = e → c = f → e + f = 0 :=
          fun a c e f h h' h'' => by rw [← h', ← h'', h]
        exact h2 _ _ _ _ (hx h) (congrArg (fun F => fderiv ℝ F h (h * x.1)) hB) (hR h x.2)
    have h2 := finrank_commonKer_le (r := tailRest b r w)
      (r' := beforeBlock (tailRest (fun ℓ => b ℓ.succ) r w') (b 0) q) l hl fun x hx =>
        mem_commonKer.2 fun h => (hR h x).symm.trans (mem_commonKer.1 hx h)
    refine ⟨w, ?_, ?_⟩
    · obtain ⟨h, hh⟩ := hq
      refine ⟨h, ?_⟩
      show Function.Injective (fderiv ℝ (tailOut b r w) h)
      rw [hB]
      exact hh
    · -- the cases of the link of the first block
      rw [firstFree_succ, laterFree_succ, Fin.sum_univ_succ]
      by_cases ht : (κ 0).tied <;> by_cases hpl : (κ 0).plain <;>
        by_cases hf : firstFree (fun ℓ => κ ℓ.succ) <;>
        simp only [ht, hpl, hf, not_true_eq_false, not_false_eq_true, true_and, and_true,
          and_false, or_true, or_false, ite_true, ite_false, forall_const, add_zero, add_mul,
          one_mul, imp_false, imp_true_iff, IsEmpty.forall_iff] at hqP hqK hP1 hP2 ⊢ <;>
        omega

/-- **The end of the network:** if the readout `D` has rank `d`, the derivative of `h ↦ χ(h) D` is
injective, its pairs of equation (16) form a space of at most the dimension of `𝔤`, and every
direction of the readout has an effect. -/
theorem readout_props [Fintype dOut] {χ : Normalization} (hχ : χ.Pos)
    {D : Matrix d dOut ℝ} (hD : D.rank = Fintype.card d) :
    (Rest.readout (T := Fin 2) χ D).Analytic ∧ (Rest.readout (T := Fin 2) χ D).Regular ∧
      Module.finrank ℝ (Rest.readout (T := Fin 2) χ D).pairs ≤ χ.dim (Fintype.card d) ∧
      Module.finrank ℝ (commonKer (Rest.readout (T := Fin 2) χ D).R) = 0 := by
  classical
  have hχa : AnalyticOnNhd ℝ (χ.map : Matrix (Fin 2) d ℝ → Matrix (Fin 2) d ℝ) Set.univ :=
    Normalization.analyticOnNhd_map hχ
  obtain ⟨Dp, hDp⟩ : ∃ Dp : Matrix dOut d ℝ, D * Dp = 1 :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.1
      (Matrix.mulVec_surjective_iff_rank_eq_card.2 hD)
  have hBa : ∀ D' : Matrix d dOut ℝ,
      AnalyticOnNhd ℝ (fun h : Matrix (Fin 2) d ℝ => χ.map h * D') Set.univ := fun D' =>
    Skips.analyticOnNhd_matrix_mul hχa analyticOnNhd_const
  -- the derivative of the output in the hidden state
  have hB : ∀ h k : Matrix (Fin 2) d ℝ, fderiv ℝ (fun h : Matrix (Fin 2) d ℝ => χ.map h * D) h k
      = fderiv ℝ (χ.map : Matrix (Fin 2) d ℝ → Matrix (Fin 2) d ℝ) h k * D := by
    intro h k
    have h1 := hasDerivAt_comp_line (hBa D h (Set.mem_univ _)).differentiableAt k
    have h2 := hasDerivAt_matrix_mul (hasDerivAt_comp_line
      (hχa h (Set.mem_univ _)).differentiableAt k) (hasDerivAt_const (0 : ℝ) D)
    rw [Matrix.mul_zero, add_zero] at h2
    exact h1.unique h2
  refine ⟨⟨hBa D, hBa⟩, ⟨0, ?_⟩, ?_, ?_⟩
  · -- `Dχ(0)` is injective, and `D` has a right inverse
    intro k k' hk
    have h1 := (hB 0 k).symm.trans (Eq.trans hk (hB 0 k'))
    refine injective_fderiv_map hχ 0 ?_
    have h2 := congrArg (· * Dp) h1
    simpa only [Matrix.mul_assoc, hDp, Matrix.mul_one] using h2
  · -- Lemma 7 of the library, with `E = 1` and no layers
    let ι : (Matrix d d ℝ × Matrix d dOut ℝ) →ₗ[ℝ]
        (Matrix d d ℝ × (Fin 0 → ℝ) × Matrix d dOut ℝ) :=
      { toFun := fun x => (x.1, 0, x.2)
        map_add' := fun _ _ => Prod.ext rfl (Prod.ext (add_zero 0).symm rfl)
        map_smul' := fun c _ => Prod.ext rfl (Prod.ext (smul_zero c).symm rfl) }
    have hι : Function.Injective ι := fun x y h =>
      Prod.ext (congrArg (fun z => z.1) h) (congrArg (fun z => z.2.2) h)
    let K : Submodule ℝ (Matrix d d ℝ × Matrix d dOut ℝ) := (Rest.readout (T := Fin 2) χ D).pairs
    let Ψ : Matrix (Fin 2) d ℝ → (Fin 0 → ℝ) →ₗ[ℝ] Matrix (Fin 2) d ℝ := fun _ => 0
    have h1 := finrank_ends_le hχ (E := (1 : Matrix d d ℝ)) (D := D) Matrix.rank_one hD
      one_pos Ψ (fun _ _ => ⟨0, fun _ => norm_zero.le⟩) (K.map ι) (by
        rintro _ ⟨η, hη, rfl⟩ x
        have h2 : fderiv ℝ (fun h : Matrix (Fin 2) d ℝ => χ.map h * D) x (x * η.1)
          + χ.map x * (η.2 : Matrix d dOut ℝ) = 0 := hη x
        rw [hB] at h2
        simp only [one_smul, Matrix.mul_one, Ψ, LinearMap.zero_apply, add_zero]
        exact h2)
    have h2 : Module.finrank ℝ (layerSolutions χ Ψ) = 0 :=
      Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le)
    rw [h2, add_zero, (Submodule.equivMapOfInjective ι hι K).symm.finrank_eq] at h1
    exact h1
  · -- `χ(h) D' = 0` for all `h` gives `D' = 0`
    have h1 : commonKer (Rest.readout (T := Fin 2) χ D).R = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun (D' : Matrix d dOut ℝ) hD' => ?_
      have h2 : ∀ h : Matrix (Fin 2) d ℝ, χ.map h * D' = 0 := mem_commonKer.1 hD'
      exact eq_zero_of_forall_mul_eq_zero (T := Fin 2) fun v =>
        eq_zero_of_comp_map hχ (f := fun v : Matrix (Fin 2) d ℝ => v * D')
          (Skips.analyticOnNhd_matrix_mul analyticOnNhd_id analyticOnNhd_const) h2 v
    rw [h1, finrank_bot]

/-! ### Helpers: the directions of the symmetries -/

/-- **At generic weights no change of basis of the output of a block has no effect:** if
`b(q, h) Z = 0` for all hidden states `h` of two tokens, then `Z = 0`. -/
theorem generically_out_mul_eq_zero {b : Block d} {g sym : ℕ} {k : Link}
    (hb : AnalyticOnNhd ℝ (fun p : b.Wt × Matrix (Fin 2) d ℝ => b.out 2 p.1 p.2) Set.univ)
    (hp : b.Passes g k sym) : Generically fun q : b.Wt =>
      ∀ Z : Matrix d d ℝ, (∀ h, b.out 2 q h * Z = 0) → Z = 0 := by
  classical
  let J : b.Wt → Matrix (Fin 2) d ℝ → Matrix d d ℝ →ₗ[ℝ] Matrix (Fin 2) d ℝ := fun q h =>
    { toFun := fun Z => b.out 2 q h * Z
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }
  have hJ : ∀ h Z, AnalyticOnNhd ℝ (fun q => J q h Z) Set.univ := fun h Z =>
    Skips.analyticOnNhd_matrix_mul (hb.comp (analyticOnNhd_id.prod analyticOnNhd_const)
      (Set.mapsTo_univ _ _)) analyticOnNhd_const
  -- the end of a network whose output is the hidden state
  let r : Rest (Fin 2) d :=
    { Y := Matrix (Fin 2) d ℝ, U := Fin 0 → ℝ, B := fun h => h, R := fun _ => 0 }
  have hreg : r.Regular := by
    refine ⟨0, ?_⟩
    have e : fderiv ℝ (fun h : Matrix (Fin 2) d ℝ => h) 0 = ContinuousLinearMap.id ℝ _ :=
      fderiv_fun_id
    intro k k' hk
    exact ((DFunLike.congr_fun e k).symm.trans hk).trans (DFunLike.congr_fun e k')
  obtain ⟨q₀, ⟨h, hh⟩, -⟩ := hp r ⟨analyticOnNhd_id, fun _ => analyticOnNhd_const⟩ hreg
  have hh' : Function.Injective (fderiv ℝ (b.out 2 q₀) h) := hh
  have hsurj : Function.Surjective (fderiv ℝ (b.out 2 q₀) h).toLinearMap :=
    LinearMap.injective_iff_surjective.1 hh'
  -- at the weights `q₀` the derivative of `h ↦ b(q₀, h)` is onto, so `X Z = 0` for all `X`
  have h0 : commonKer (J q₀) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun Z hZ => ?_
    have hZ' : ∀ h, b.out 2 q₀ h * Z = 0 := mem_commonKer.1 hZ
    refine eq_zero_of_forall_mul_eq_zero (T := Fin 2) fun X => ?_
    obtain ⟨k, rfl⟩ := hsurj X
    have h1 := hasDerivAt_matrix_mul (hasDerivAt_comp_line (F := b.out 2 q₀)
      ((hb (q₀, h) (Set.mem_univ _)).comp_of_eq
        (analyticAt_const.prod analyticAt_id) rfl).differentiableAt k)
      (hasDerivAt_const (0 : ℝ) Z)
    rw [Matrix.mul_zero, add_zero] at h1
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : Matrix (Fin 2) d ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => hZ' _))
  refine (generically_finrank_commonKer_le J hJ q₀).mono fun q hq Z hZ => ?_
  rw [h0, finrank_bot] at hq
  have h1 : commonKer (J q) = ⊥ := Submodule.finrank_eq_zero.1 (Nat.eq_zero_of_le_zero hq)
  exact (Submodule.mem_bot ℝ).1 (h1 ▸ mem_commonKer.2 hZ)

omit [Fintype d] in
open Classical in
/-- **One change of basis for every free segment:** elements `ζ_k` of a space `𝔤`, one for every
free segment, put at all hidden states of their segments, with zero at the other hidden states. They
go together at every layer, and they determine the `ζ_k`. -/
theorem exists_segments (κ : Fin L → Link) (𝔤 : Submodule ℝ (Matrix d d ℝ)) :
    ∃ S : ({k : Fin (L + 1) // StartsSegment κ k ∧ FreeFrom κ k} → 𝔤) →ₗ[ℝ] (Fin (L + 1) → 𝔤),
      Function.Injective S ∧ ∀ ζ ℓ, (κ ℓ).Rel (S ζ ℓ.castSucc : Matrix d d ℝ)
        (S ζ ℓ.succ : Matrix d d ℝ) := by
  let c : Fin (L + 1) → {k : Fin (L + 1) // StartsSegment κ k ∧ FreeFrom κ k} → ℝ := fun m k =>
    if SameSegment κ k.1 m then 1 else 0
  let S : ({k : Fin (L + 1) // StartsSegment κ k ∧ FreeFrom κ k} → 𝔤) →ₗ[ℝ] (Fin (L + 1) → 𝔤) :=
    LinearMap.pi fun m => ∑ k, c m k • LinearMap.proj k
  have hS : ∀ ζ m, S ζ m = ∑ k, c m k • ζ k := fun ζ m => by
    simp only [S, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply]
  -- the hidden state where a segment starts belongs to no other segment
  have hc : ∀ k k' : {k : Fin (L + 1) // StartsSegment κ k ∧ FreeFrom κ k},
      c k.1 k' = if k' = k then 1 else 0 := by
    intro k k'
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · by_contra hne
      have hlt : k'.1 < k.1 := lt_of_le_of_ne h.1 fun e => hne (Subtype.ext e)
      obtain ⟨ℓ, hℓ⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hlt)
      refine k.2.1 ℓ hℓ (h.2 ℓ ?_ hℓ.le)
      rw [← hℓ] at hlt
      exact Fin.le_castSucc_iff.2 hlt
    · rw [h]
      refine ⟨le_rfl, fun ℓ h1 h2 => absurd (h1.trans_lt ?_) (lt_irrefl _)⟩
      exact Fin.castSucc_lt_succ.trans_le h2
  refine ⟨S, fun ζ ζ' h => funext fun k => ?_, fun ζ ℓ => ⟨fun hp => ?_, fun ht => ?_⟩⟩
  · have h1 := congrFun h k.1
    simpa only [hS, hc, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] using h1
  · -- no free segment contains the hidden state behind a plain layer
    have h1 : S ζ ℓ.succ = 0 := by
      rw [hS]
      refine Finset.sum_eq_zero fun k _ => ?_
      have h2 : c ℓ.succ k = 0 := ite_eq_right fun h => k.2.2 ℓ h hp
      rw [h2, zero_smul]
    rw [h1, ZeroMemClass.coe_zero]
  · -- the hidden states before and behind an identity skip belong to the same segments
    have h1 : S ζ ℓ.succ = S ζ ℓ.castSucc := by
      rw [hS, hS]
      refine Finset.sum_congr rfl fun k _ => congrArg (· • ζ k) (if_congr ⟨fun h => ?_,
        fun h => ?_⟩ rfl rfl)
      · have hne : k.1 ≠ ℓ.succ := fun e => k.2.1 ℓ e.symm ht
        refine ⟨Fin.le_castSucc_iff.2 (lt_of_le_of_ne h.1 hne), fun m h2 h3 => h.2 m h2 ?_⟩
        exact h3.trans Fin.castSucc_lt_succ.le
      · refine ⟨h.1.trans Fin.castSucc_lt_succ.le, fun m h2 h3 => ?_⟩
        rcases (Fin.succ_le_succ_iff.1 h3).eq_or_lt with e | hlt
        · exact e ▸ ht
        · exact h.2 m h2 (Fin.succ_le_castSucc_iff.2 hlt)
    rw [h1]

/-- **The hidden states move with changes of basis of their own:** if the input `u` moves along
`u Z_0` and every block turns the change of basis `Z_{ℓ-1}` before it into the change of basis `Z_ℓ`
behind it to first order, every hidden state `h_ℓ` moves along `h_ℓ Z_ℓ`. -/
theorem hasDerivAt_hidden {b : Fin L → Block d} {T : ℕ}
    (hb : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {Z : Fin (L + 1) → Matrix d d ℝ} {w : ℝ → BlockWts b} {w' : BlockWts b}
    {u : ℝ → Matrix (Fin T) d ℝ} (hw : ∀ ℓ, HasDerivAt (fun s => w s ℓ) (w' ℓ) 0)
    (hu : HasDerivAt u (u 0 * Z 0) 0)
    (hstep : ∀ ℓ (h : Matrix (Fin T) d ℝ), fderiv ℝ (fun q => (b ℓ).out T q h) (w 0 ℓ) (w' ℓ)
      + fderiv ℝ ((b ℓ).out T (w 0 ℓ)) h (h * Z ℓ.castSucc) = (b ℓ).out T (w 0 ℓ) h * Z ℓ.succ)
    (ℓ : Fin (L + 1)) :
    HasDerivAt (fun s => hidden b T (w s) (u s) ℓ) (hidden b T (w 0) (u 0) ℓ * Z ℓ) 0 := by
  induction ℓ using Fin.induction with
  | zero => exact hu
  | succ ℓ ih =>
    have ho := hasDerivAt_comp_prod ((hb ℓ) _ (Set.mem_univ _)).differentiableAt (hw ℓ) ih
    exact ho.congr_deriv (hstep ℓ _)

end LSTM
