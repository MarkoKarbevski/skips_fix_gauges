import SkipsLean.EqualRows.Good
import SkipsLean.EqualRows.FreeFamily

/-!
# The step, for any block with free variables

Paper (dimension paper), Proposition D.3 "The step", for a block of any kind, without normalization
and for `ε = 0`; the case `ε > 0` is in `EqualRows/StepRMS.lean`. What a kind of block has to give
is collected in `BlockData`: weights `R_λ`, `V_λ`, a free family `w_λ`, the output of the block and
its derivative written with `w_λ`, and the count of the directions that satisfy the identity with
free variables, without the network after the block (`FreeCount`).
-/

namespace Skips

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn]
  [Fintype dOut]

/-- **The count (the note's (2)), without the network after the block.** Let `p = (Z, ρ, ω)`
be a matrix `Z` and a direction of the read and of the write of the block. The hypothesis on `F`
says that the derivative `ẇ` of the output of the block along `p` depends, up to `Rad`, only on the
output: `ẇ(n, y) - F(out(n, y)) ∈ Rad(out(n, y))`, where the output lies in an open set `U` that is
dense in `O`; in the case (0), `U` does not change when rows are multiplied by positive numbers, and
`F` is homogeneous up to `Rad` in every row. (A token that sees only itself keeps its output row on
an ellipsoid in the case (0), so without this an open dense `U` could miss all outputs.) Then
`ẇ - out Z' ∈ Rad(out)` everywhere, for a matrix `Z' = Zp p` that is linear in `p`, and the `p` with
`Zp p = 0` lie in a space `K` of dimension at most `N`. -/
def FreeCount (z : Bool) {r w : Type} [Fintype r] [Fintype w] {Y : Type*} (B : Set (Matrix T d ℝ))
    (W : Set Y) (out : Matrix T d ℝ × Y → Matrix T d ℝ)
    (dotl : Matrix T d ℝ × Y → Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ → Matrix T d ℝ)
    (O : Set (Matrix T d ℝ)) (N : ℕ) : Prop :=
  ∃ (Zp : (Matrix d d ℝ × Matrix d r ℝ × Matrix w d ℝ) →ₗ[ℝ] Matrix d d ℝ)
    (K : Submodule ℝ (Matrix d d ℝ × Matrix d r ℝ × Matrix w d ℝ)), Module.finrank ℝ K ≤ N ∧
    ∀ (p : Matrix d d ℝ × Matrix d r ℝ × Matrix w d ℝ) (U : Set (Matrix T d ℝ))
      (F : Matrix T d ℝ → Matrix T d ℝ), IsOpen U → O ⊆ closure U →
      (z = true → ∀ h ∈ U, ∀ c : T → ℝ, (∀ t, 0 < c t) → Matrix.of (fun t => c t • h t) ∈ U ∧
        Rad0 z h (F (Matrix.of fun t => c t • h t) - Matrix.of fun t => c t • F h t)) →
      (∀ h ∈ B, ∀ y ∈ W, out (chi0 z h, y) ∈ U →
        Rad0 z (out (chi0 z h, y))
          (dotl (chi0 z h, y) (tangent0 z p.1 (chi0 z h), p.2.1, p.2.2)
            - F (out (chi0 z h, y)))) →
      (∀ h ∈ B, ∀ y ∈ W, Rad0 z (out (chi0 z h, y))
        (dotl (chi0 z h, y) (tangent0 z p.1 (chi0 z h), p.2.1, p.2.2)
          - out (chi0 z h, y) * Zp p)) ∧
      (Zp p = 0 → p ∈ K)

/-- **What the step needs of block `k`** near hidden states with equal rows, when the outputs of the
block are to lie in the set `O`: weights `R_λ`, `V_λ` of the block; a free family `w_λ` on `B × W`,
with `B` a connected open set around `1 v` without zero rows; the output `out(n, w)` of the block
and its derivative `∑_a λ^a dot_a(n, w)` in the input, the read and the write, at `n = chi0 z h` and
`w = w_λ(h)`; the outputs with free `w` lie in `O` and, in the case (0) up to positive factors of
the rows, contain an open set; for some `λ > 0` and some
free `w` the derivative of the block after `chi0 z` maps only `Rad(h)` into `Rad(out)`; and
`FreeCount` holds for some `λ > 0`. -/
structure BlockData (A : Arch T d L) (k : Fin L) (z : Bool) (N : ℕ) (O : Set (Matrix T d ℝ)) where
  /-- the space of the free variables -/
  Y : Type u
  [normedY : NormedAddCommGroup Y]
  [spaceY : NormedSpace ℝ Y]
  [finiteY : FiniteDimensional ℝ Y]
  /-- the row of the hidden state before the block -/
  v : d → ℝ
  B : Set (Matrix T d ℝ)
  isOpen_B : IsOpen B
  isPreconnected_B : IsPreconnected B
  mem_B : rowsEq T v ∈ B
  ne_zero_B : ∀ h ∈ B, ∀ t, h t ≠ 0
  W : Set Y
  isOpen_W : IsOpen W
  isPreconnected_W : IsPreconnected W
  nonempty_W : W.Nonempty
  /-- the read of the block -/
  R : ℝ → Matrix d (A.r k) ℝ
  /-- the write of the block -/
  V : ℝ → Matrix (A.w k) d ℝ
  /-- the free family -/
  wf : ℝ → Matrix T d ℝ → Y
  isFree : FreeFamily B W wf
  /-- the output of the block, written with the free variables -/
  out : Matrix T d ℝ × Y → Matrix T d ℝ
  analytic_out : AnalyticOnNhd ℝ out Set.univ
  /-- the powers of `λ` in the derivative of the output -/
  S : Finset ℤ
  /-- the coefficients of the derivative of the output, written with the free variables -/
  dot : ℤ → Matrix T d ℝ × Y →
    (Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) →L[ℝ] Matrix T d ℝ
  analytic_dot : ∀ a ∈ S, ∀ q, AnalyticOnNhd ℝ (fun p => dot a p q) Set.univ
  out_eq : ∀ᶠ lam : ℝ in atTop, ∀ h ∈ B,
    A.f k (chi0 z h * R lam) * V lam = out (chi0 z h, wf lam h)
  dot_eq : ∀ᶠ lam : ℝ in atTop, ∀ h ∈ B,
    fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
        A.f k (q.1 * q.2.1) * q.2.2) (chi0 z h, R lam, V lam)
      = ∑ a ∈ S, lam ^ a • dot a (chi0 z h, wf lam h)
  out_mem : ∀ h ∈ B, ∀ y ∈ W, out (chi0 z h, y) ∈ O
  out_open : (interior {h' : Matrix T d ℝ | ∃ c : T → ℝ, (∀ t, 0 < c t) ∧ (z = false → c = 1) ∧
    ∃ h ∈ B, ∃ y ∈ W, h' = Matrix.of fun t => c t • out (chi0 z h, y) t}).Nonempty
  injective : ∃ lam : ℝ, 0 < lam ∧ ∃ h ∈ B, ∃ y ∈ W, ∀ u : Matrix T d ℝ,
    Rad0 z (out (chi0 z h, y))
      ((∑ a ∈ S, lam ^ a • dot a (chi0 z h, y)) (fderiv ℝ (chi0 z) h u, 0, 0)) → Rad0 z h u
  count : ∃ lam : ℝ, 0 < lam ∧
    FreeCount z B W out (fun p q => (∑ a ∈ S, lam ^ a • dot a p) q) O N

/-! ### Helpers: positive factors of the rows -/

section Helpers

/-- Helper: `h` with its rows multiplied by the numbers `c_t`. -/
private abbrev sc_st {m : Type*} (c : T → ℝ) (h : Matrix T m ℝ) : Matrix T m ℝ :=
  Matrix.of fun t => c t • h t

/-- Helper: the factors that `chi0 z` does not see: positive ones, and only `1` in the case (n). -/
private def Adm_st (z : Bool) (c : T → ℝ) : Prop := (∀ t, 0 < c t) ∧ (z = false → c = 1)

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper: `N_0(c w) = N_0(w)` for `c > 0`. -/
private theorem rmsRow_zero_smul_st {c : ℝ} (hc : 0 < c) (w : d → ℝ) :
    rmsRow 0 (c • w) = rmsRow 0 w := by
  unfold rmsRow
  have hs : Real.sqrt ((c • w ⬝ᵥ c • w) / (Fintype.card d : ℝ) + 0)
      = c * Real.sqrt ((w ⬝ᵥ w) / (Fintype.card d : ℝ) + 0) := by
    have : (c • w ⬝ᵥ c • w) / (Fintype.card d : ℝ) + 0
        = c ^ 2 * ((w ⬝ᵥ w) / (Fintype.card d : ℝ) + 0) := by
      rw [smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, add_zero]
      ring
    rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  rw [hs, mul_inv, smul_smul]
  congr 1
  rw [mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] in
private theorem sc_one_st (h : Matrix T d ℝ) : sc_st 1 h = h := by
  ext t i
  exact one_mul _

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper: `chi0 z` forgets the admissible factors. -/
private theorem chi0_sc_st {z : Bool} {c : T → ℝ} (hc : Adm_st z c) (h : Matrix T d ℝ) :
    chi0 z (sc_st c h) = chi0 z h := by
  cases z
  · rw [hc.2 rfl, sc_one_st]
  · ext t i
    show rmsRow 0 (c t • h t) i = rmsRow 0 (h t) i
    rw [rmsRow_zero_smul_st (hc.1 t)]

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper: the hidden states after `h_j` vanish in no row, or in some row, independently of
admissible factors of the rows of `h_j`. -/
private theorem nonzeroFrom_sc_st {A : Arch T d L} {z : Bool} (hχ : A.χ = chi0 z)
    (θ : Params A dIn dOut) {c : T → ℝ} (hc : Adm_st z c) (j : Fin (L + 1)) {h : Matrix T d ℝ}
    (hh : NonzeroFrom A θ j h) : NonzeroFrom A θ j (sc_st c h) := by
  induction j using Fin.lastCases with
  | last =>
    rw [nonzeroFrom_last] at hh ⊢
    exact fun t => smul_ne_zero (hc.1 t).ne' (hh t)
  | cast ℓ =>
    rw [nonzeroFrom_castSucc] at hh ⊢
    refine ⟨fun t => smul_ne_zero (hc.1 t).ne' (hh.1 t), ?_⟩
    rw [hχ, chi0_sc_st hc, ← hχ]
    exact hh.2

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper: no row of `h_j` itself vanishes. -/
private theorem NonzeroFrom.rows_st {A : Arch T d L} {θ : Params A dIn dOut} {j : Fin (L + 1)}
    {h : Matrix T d ℝ} (hh : NonzeroFrom A θ j h) : ∀ t, h t ≠ 0 := by
  induction j using Fin.lastCases with
  | last => exact (nonzeroFrom_last A θ h).1 hh
  | cast ℓ => exact ((nonzeroFrom_castSucc A θ ℓ h).1 hh).1

/-- Helper: `𝓑_{>j}` does not change under admissible factors of the rows. -/
private theorem suffix_sc_st [DecidableEq d] {A : Arch T d L} {z : Bool} (hχ : A.χ = chi0 z)
    (θ : Params A dIn dOut) {c : T → ℝ} (hc : Adm_st z c) (j : Fin (L + 1)) (h : Matrix T d ℝ) :
    suffix A 0 θ j (sc_st c h) = suffix A 0 θ j h := by
  induction j using Fin.lastCases with
  | last => rw [suffix_last, suffix_last, hχ, chi0_sc_st hc]
  | cast ℓ =>
    simp only [suffix_castSucc, Pi.zero_apply, Matrix.mul_zero, zero_add, hχ, chi0_sc_st hc]

/-! ### Helpers: `𝓑_{>j}` is analytic where no later hidden state has a zero row -/

omit [Fintype dIn] [Fintype dOut] in
/-- Helper: `chi0 z` is analytic at every matrix without a zero row. -/
private theorem analyticAt_chi0_st (z : Bool) (h : Matrix T d ℝ) (hh : ∀ t, h t ≠ 0) :
    AnalyticAt ℝ (chi0 z : Matrix T d ℝ → Matrix T d ℝ) h := by
  cases z
  · exact analyticAt_id
  · exact analyticAt_rmsNorm_zero h hh

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the product of two matrix-valued maps analytic at a point is analytic there. -/
private theorem analyticAt_matrix_mul_st {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => f y * g y) x := by
  let B : Matrix m n ℝ →ₗ[ℝ] Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
      Matrix.mul_add (fun c a b => Matrix.mul_smul a c b)
  let B' : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap :
        (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ B)
  have hB : (fun y => f y * g y) = fun y => B' (f y) (g y) := rfl
  rw [hB]
  exact (B'.analyticAt_bilinear (f x, g x)).comp₂ hf hg

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- Helper: `x ↦ 𝐃f(a(x)) (b(x))` is analytic. -/
private theorem analyticAt_fderiv_apply_st {E F G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [CompleteSpace F] {f : E → F} {a : G → E} {b : G → E} {x : G}
    (hf : AnalyticAt ℝ f (a x)) (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (fun y => fderiv ℝ f (a y) (b y)) x := by
  have h1 := hf.fderiv.comp ha
  exact ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear _).comp₂ h1 hb

/-- Helper: `(θ', h') ↦ 𝓑_{>j}(h')` is analytic at `(θ, h)` if no row of the hidden states
`h_j = h, h_{j+1}, …, h_L` vanishes. -/
private theorem analyticAt_suffix_prod_st [DecidableEq d] {A : Arch T d L} {z : Bool}
    (hχ : A.χ = chi0 z) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut)
    (j : Fin (L + 1)) (h : Matrix T d ℝ) (hh : NonzeroFrom A θ j h) :
    AnalyticAt ℝ
      (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 j p.2) (θ, h) := by
  have hD : AnalyticOnNhd ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => p.1.D) Set.univ :=
    ((LinearMap.toContinuousLinearMap
      (Params.linD (A := A) (dIn := dIn) (dOut := dOut))).analyticOnNhd _).comp
      analyticOnNhd_fst (Set.mapsTo_univ _ _)
  have hr : ∀ ℓ, AnalyticOnNhd ℝ
      (fun p : Params A dIn dOut × Matrix T d ℝ => p.1.read ℓ) Set.univ := fun ℓ =>
    ((LinearMap.toContinuousLinearMap
      (Params.linRead (A := A) (dIn := dIn) (dOut := dOut) ℓ)).analyticOnNhd _).comp
      analyticOnNhd_fst (Set.mapsTo_univ _ _)
  have hw : ∀ ℓ, AnalyticOnNhd ℝ
      (fun p : Params A dIn dOut × Matrix T d ℝ => p.1.write ℓ) Set.univ := fun ℓ =>
    ((LinearMap.toContinuousLinearMap
      (Params.linWrite (A := A) (dIn := dIn) (dOut := dOut) ℓ)).analyticOnNhd _).comp
      analyticOnNhd_fst (Set.mapsTo_univ _ _)
  have hN : ∀ h : Matrix T d ℝ, (∀ t, h t ≠ 0) →
      AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => chi0 z p.2) (θ, h) :=
    fun h hh => by
      have hc := (analyticAt_chi0_st z h hh).comp (analyticAt_snd (𝕜 := ℝ) (p := (θ, h)))
      exact hc
  induction j using Fin.reverseInduction generalizing h with
  | last =>
    simp only [suffix_last, hχ]
    exact analyticAt_matrix_mul_st (hN h hh.rows_st) (hD _ (Set.mem_univ _))
  | cast ℓ ih =>
    have hh' := (nonzeroFrom_castSucc A θ ℓ h).1 hh
    simp only [suffix_castSucc, Pi.zero_apply, Matrix.mul_zero, zero_add, hχ]
    rw [hχ] at hh'
    have hg : AnalyticAt ℝ (fun p : Params A dIn dOut × Matrix T d ℝ =>
        (p.1, A.f ℓ (chi0 z p.2 * p.1.read ℓ) * p.1.write ℓ)) (θ, h) :=
      analyticAt_fst.prod (analyticAt_matrix_mul_st
        ((hf ℓ _ (Set.mem_univ _)).comp
          (analyticAt_matrix_mul_st (hN h hh'.1) (hr ℓ _ (Set.mem_univ _))))
        (hw ℓ _ (Set.mem_univ _)))
    have hc := (ih _ hh'.2).comp_of_eq hg rfl
    exact hc

omit [Fintype dIn] [Fintype dOut] in
/-- Helper: the set of the `h` for which no row of `h_j = h, h_{j+1}, …, h_L` vanishes is open. -/
private theorem isOpen_nonzeroFrom_st {A : Arch T d L} {z : Bool}
    (hχ : A.χ = chi0 z) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut)
    (j : Fin (L + 1)) : IsOpen {h : Matrix T d ℝ | NonzeroFrom A θ j h} := by
  have h0 : IsOpen {h : Matrix T d ℝ | ∀ t, h t ≠ 0} := by
    have e : {h : Matrix T d ℝ | ∀ t, h t ≠ 0}
        = Set.pi Set.univ fun _ : T => ({0}ᶜ : Set (d → ℝ)) :=
      Set.ext fun h => ⟨fun hh t _ => hh t, fun hh t => hh t (Set.mem_univ t)⟩
    rw [e]
    exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_compl_singleton
  induction j using Fin.reverseInduction with
  | last => simpa only [nonzeroFrom_last] using h0
  | cast ℓ ih =>
    simp only [nonzeroFrom_castSucc]
    rw [isOpen_iff_mem_nhds]
    intro h hh
    have hh' := hh
    simp only [Set.mem_ofPred_eq, hχ] at hh'
    have hc : AnalyticAt ℝ (fun h : Matrix T d ℝ => A.f ℓ (chi0 z h * θ.read ℓ) * θ.write ℓ) h :=
      analyticAt_matrix_mul_st ((hf ℓ _ (Set.mem_univ _)).comp
        (analyticAt_matrix_mul_st (analyticAt_chi0_st z h hh'.1) analyticAt_const))
        analyticAt_const
    filter_upwards [h0.mem_nhds hh'.1, hc.continuousAt.preimage_mem_nhds (ih.mem_nhds hh'.2)]
      with h1 a b
    refine ⟨a, ?_⟩
    rw [hχ]
    exact b

/-! ### Helpers: the derivative of `𝓑_{>j}` in the weights and in the hidden state together -/

/-- Helper: `𝐃𝓑_{>j}(h) u + 𝐃_θ𝓑_{>j}(h) η`, the derivative of `(θ', h') ↦ 𝓑_{>j}(h')`. -/
private noncomputable def dJ_st [DecidableEq d] (A : Arch T d L) (θ : Params A dIn dOut)
    (j : Fin (L + 1)) (h : Matrix T d ℝ) (η : Params A dIn dOut) (u : Matrix T d ℝ) :
    Matrix T dOut ℝ :=
  fderiv ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 j p.2) (θ, h) (η, u)

variable [DecidableEq d]

omit [Fintype T] in
private theorem dJ_add_st (A : Arch T d L) (θ : Params A dIn dOut) (j : Fin (L + 1))
    (h : Matrix T d ℝ) (η η' : Params A dIn dOut) (u u' : Matrix T d ℝ) :
    dJ_st A θ j h (η + η') (u + u') = dJ_st A θ j h η u + dJ_st A θ j h η' u' :=
  map_add (fderiv ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 j p.2) (θ, h))
    (η, u) (η', u')

omit [Fintype T] in
private theorem dJ_smul_st (A : Arch T d L) (θ : Params A dIn dOut) (j : Fin (L + 1))
    (h : Matrix T d ℝ) (a : ℝ) (η : Params A dIn dOut) (u : Matrix T d ℝ) :
    dJ_st A θ j h (a • η) (a • u) = a • dJ_st A θ j h η u :=
  map_smul (fderiv ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 j p.2) (θ, h))
    a (η, u)

omit [Fintype T] in
private theorem dJ_zero_st (A : Arch T d L) (θ : Params A dIn dOut) (j : Fin (L + 1))
    (h : Matrix T d ℝ) : dJ_st A θ j h 0 0 = 0 :=
  map_zero (fderiv ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A 0 p.1 j p.2) (θ, h))

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: the line `τ ↦ a + τ b` has the velocity `b`. -/
private theorem hasDerivAt_line_st {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : HasDerivAt (fun τ : ℝ => a + τ • b) b 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  rw [one_smul] at h
  exact h

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: the derivatives of the two partial maps add up to the derivative. -/
private theorem fderiv_partial_add_st {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Φ : E₁ → E₂ → F} {x : E₁} {y : E₂}
    (hΦ : DifferentiableAt ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y)) (a : E₁) (b : E₂) :
    fderiv ℝ (fun y' => Φ x y') y b + fderiv ℝ (fun x' => Φ x' y) x a
      = fderiv ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y) (a, b) := by
  have h1 : HasFDerivAt (fun x' => Φ x' y)
      ((fderiv ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y)).comp
        (ContinuousLinearMap.inl ℝ E₁ E₂)) x := by
    have hc := hΦ.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
    exact hc
  have h2 : HasFDerivAt (fun y' => Φ x y')
      ((fderiv ℝ (fun p : E₁ × E₂ => Φ p.1 p.2) (x, y)).comp
        (ContinuousLinearMap.inr ℝ E₁ E₂)) y := by
    have hc := hΦ.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
    exact hc
  rw [h1.fderiv, h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk,
    zero_add, add_zero]

section Analytic

variable {A : Arch T d L} {z : Bool} (hχ : A.χ = chi0 z)
  (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut)

include hχ hf

/-- Helper: the left side of the note's (1) is `dJ`. -/
private theorem flatLHS_eq_st (j : Fin (L + 1)) {h : Matrix T d ℝ} (hh : NonzeroFrom A θ j h)
    (p : Matrix d d ℝ × Params A dIn dOut) : flatLHS A θ j h p = dJ_st A θ j h p.2 (h * p.1) :=
  fderiv_partial_add_st (Φ := fun θ' h' => suffix A 0 θ' j h')
    (analyticAt_suffix_prod_st hχ hf θ j h hh).differentiableAt p.2 (h * p.1)

/-- Helper: `𝐃𝓑_{>j}(h) u` is `dJ` with `η = 0`. -/
private theorem fderiv_suffix_eq_st (j : Fin (L + 1)) {h : Matrix T d ℝ}
    (hh : NonzeroFrom A θ j h) (u : Matrix T d ℝ) :
    fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ j h') h u = dJ_st A θ j h 0 u := by
  have e := fderiv_partial_add_st (Φ := fun θ' h' => suffix A 0 θ' j h')
    (analyticAt_suffix_prod_st hχ hf θ j h hh).differentiableAt 0 u
  rw [map_zero, add_zero] at e
  exact e

/-- Helper: `dJ` is analytic along analytic maps. -/
private theorem analyticAt_dJ_st {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : Fin (L + 1)) {H U : X → Matrix T d ℝ} {η : X → Params A dIn dOut} {x : X}
    (hh : NonzeroFrom A θ j (H x)) (hH : AnalyticAt ℝ H x) (hη : AnalyticAt ℝ η x)
    (hU : AnalyticAt ℝ U x) : AnalyticAt ℝ (fun y => dJ_st A θ j (H y) (η y) (U y)) x :=
  analyticAt_fderiv_apply_st (a := fun y => (θ, H y)) (b := fun y => (η y, U y))
    (analyticAt_suffix_prod_st hχ hf θ j (H x) hh) (analyticAt_const.prod hH) (hη.prod hU)

/-- Helper: `dJ` along a curve. -/
private theorem hasDerivAt_dJ_st (j : Fin (L + 1)) {h : Matrix T d ℝ}
    (hh : NonzeroFrom A θ j h) {θc : ℝ → Params A dIn dOut} {hc : ℝ → Matrix T d ℝ}
    {η : Params A dIn dOut} {u : Matrix T d ℝ} (h1 : HasDerivAt θc η 0) (h2 : HasDerivAt hc u 0)
    (e1 : θc 0 = θ) (e2 : hc 0 = h) :
    HasDerivAt (fun τ => suffix A 0 (θc τ) j (hc τ)) (dJ_st A θ j h η u) 0 := by
  have h0 := (analyticAt_suffix_prod_st hχ hf θ j h hh).differentiableAt.hasFDerivAt
  have h3 := h0.comp_hasDerivAt_of_eq (0 : ℝ) (h1.prodMk h2) (by rw [e1, e2])
  exact h3

/-- Helper: `𝐃𝓑_{>j}(h)` vanishes on `Rad(h)`. -/
private theorem dJ_rad_st (j : Fin (L + 1)) {h : Matrix T d ℝ} (hh : NonzeroFrom A θ j h)
    {u : Matrix T d ℝ} (hu : Rad0 z h u) : dJ_st A θ j h 0 u = 0 := by
  choose a ha ha0 using hu
  -- `𝓑` is constant along `h + τ u`, whose rows are `(1 + τ a_t) h_t`
  have h1 := hasDerivAt_dJ_st hχ hf θ j hh (hasDerivAt_const (0 : ℝ) θ) (hasDerivAt_line_st h u)
    rfl (by rw [zero_smul, add_zero])
  refine h1.unique ((hasDerivAt_const (0 : ℝ) (suffix A 0 θ j h)).congr_of_eventuallyEq ?_)
  have hpos : ∀ᶠ τ : ℝ in 𝓝 0, ∀ t, 0 < 1 + τ * a t := by
    refine Filter.eventually_all.2 fun t => ?_
    have hc : Continuous fun τ : ℝ => 1 + τ * a t := by fun_prop
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    show 0 < 1 + 0 * a t
    rw [zero_mul, add_zero]
    exact one_pos
  filter_upwards [hpos] with τ hτ
  have e : h + τ • u = sc_st (fun t => 1 + τ * a t) h := by
    ext t i
    have := congrFun (ha t) i
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Pi.smul_apply]
      at this ⊢
    rw [this]
    ring
  rw [e]
  refine suffix_sc_st hχ θ ⟨hτ, fun hz => funext fun t => ?_⟩ j h
  show 1 + τ * a t = 1
  rw [ha0 t hz, mul_zero, add_zero]

/-- Helper: `dJ` at `c h` along `c u` is `dJ` at `h` along `u`, for admissible factors `c`. -/
private theorem dJ_sc_st (j : Fin (L + 1)) {h : Matrix T d ℝ} (hh : NonzeroFrom A θ j h)
    {c : T → ℝ} (hc : Adm_st z c) (η : Params A dIn dOut) (u : Matrix T d ℝ) :
    dJ_st A θ j (sc_st c h) η (sc_st c u) = dJ_st A θ j h η u := by
  have h1 := hasDerivAt_dJ_st hχ hf θ j hh (hasDerivAt_line_st θ η) (hasDerivAt_line_st h u)
    (by rw [zero_smul, add_zero]) (by rw [zero_smul, add_zero])
  have h2 := hasDerivAt_dJ_st hχ hf θ j (nonzeroFrom_sc_st hχ θ hc j hh)
    (hasDerivAt_line_st θ η) (hasDerivAt_line_st (sc_st c h) (sc_st c u))
    (by rw [zero_smul, add_zero]) (by rw [zero_smul, add_zero])
  refine h2.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_))
  have e : sc_st c h + τ • sc_st c u = sc_st c (h + τ • u) := by
    ext t i
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Pi.smul_apply]
    show _ = c t * (h t i + τ * u t i)
    ring
  show suffix A 0 (θ + τ • η) j (sc_st c h + τ • sc_st c u) = _
  rw [e, suffix_sc_st hχ _ hc]

/-- Helper: **the chain rule for one block.** -/
private theorem dJ_castSucc_st (k : Fin L) {h : Matrix T d ℝ}
    (hh : NonzeroFrom A θ k.castSucc h) (η : Params A dIn dOut) (u : Matrix T d ℝ) :
    dJ_st A θ k.castSucc h η u
      = dJ_st A θ k.succ (A.f k (chi0 z h * θ.read k) * θ.write k) η
        (fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
            A.f k (q.1 * q.2.1) * q.2.2) (chi0 z h, θ.read k, θ.write k)
          (fderiv ℝ (chi0 z) h u, η.read k, η.write k)) := by
  have hh' := (nonzeroFrom_castSucc A θ k h).1 hh
  rw [hχ] at hh'
  have h1 := hasDerivAt_dJ_st hχ hf θ k.castSucc hh (hasDerivAt_line_st θ η)
    (hasDerivAt_line_st h u) (by rw [zero_smul, add_zero]) (by rw [zero_smul, add_zero])
  -- the block along the line
  have h2 : HasDerivAt (fun τ : ℝ => chi0 z (h + τ • u)) (fderiv ℝ (chi0 z) h u) 0 := by
    have hc := (analyticAt_chi0_st z h hh'.1).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) (hasDerivAt_line_st h u) (by rw [zero_smul, add_zero])
    exact hc
  have hb : AnalyticAt ℝ (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
      A.f k (q.1 * q.2.1) * q.2.2) (chi0 z h, θ.read k, θ.write k) :=
    analyticAt_matrix_mul_st ((hf k _ (Set.mem_univ _)).comp (analyticAt_matrix_mul_st
      analyticAt_fst (analyticAt_fst.comp analyticAt_snd)))
      (analyticAt_snd.comp analyticAt_snd)
  have h3 := hb.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (h2.prodMk ((hasDerivAt_line_st (θ.read k) (η.read k)).prodMk
      (hasDerivAt_line_st (θ.write k) (η.write k))))
    (by simp only [zero_smul, add_zero])
  have h4 := hasDerivAt_dJ_st hχ hf θ k.succ hh'.2 (hasDerivAt_line_st θ η) h3
    (by rw [zero_smul, add_zero]) (by simp only [Function.comp_apply, zero_smul, add_zero])
  refine h1.unique (h4.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_))
  simp only [suffix_castSucc, Pi.zero_apply, Matrix.mul_zero, zero_add, hχ]
  rfl

end Analytic

/-! ### Helpers: `𝓑_{>k+1}` does not depend on block `k` -/

/-- Helper: `𝓑_{>j}` depends only on the blocks after `h_j` and on `D`. -/
private theorem suffix_congr_st (A : Arch T d L) (θ θ' : Params A dIn dOut)
    (j : Fin (L + 1)) (h : Matrix T d ℝ)
    (hr : ∀ ℓ : Fin L, j ≤ ℓ.castSucc → θ'.read ℓ = θ.read ℓ)
    (hw : ∀ ℓ : Fin L, j ≤ ℓ.castSucc → θ'.write ℓ = θ.write ℓ) (hD : θ'.D = θ.D) :
    suffix A 0 θ' j h = suffix A 0 θ j h := by
  induction j using Fin.reverseInduction generalizing h with
  | last => rw [suffix_last, suffix_last, hD]
  | cast ℓ ih =>
    rw [suffix_castSucc, suffix_castSucc, hr ℓ le_rfl, hw ℓ le_rfl]
    exact ih _ (fun ℓ' hℓ' => hr ℓ' ((Fin.castSucc_le_succ ℓ).trans hℓ'))
      (fun ℓ' hℓ' => hw ℓ' ((Fin.castSucc_le_succ ℓ).trans hℓ'))

omit [Fintype T] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: the same for `NonzeroFrom`. -/
private theorem nonzeroFrom_congr_st (A : Arch T d L) (θ θ' : Params A dIn dOut)
    (j : Fin (L + 1)) (h : Matrix T d ℝ)
    (hr : ∀ ℓ : Fin L, j ≤ ℓ.castSucc → θ'.read ℓ = θ.read ℓ)
    (hw : ∀ ℓ : Fin L, j ≤ ℓ.castSucc → θ'.write ℓ = θ.write ℓ) :
    NonzeroFrom A θ' j h ↔ NonzeroFrom A θ j h := by
  induction j using Fin.reverseInduction generalizing h with
  | last => rw [nonzeroFrom_last, nonzeroFrom_last]
  | cast ℓ ih =>
    rw [nonzeroFrom_castSucc, nonzeroFrom_castSucc, hr ℓ le_rfl, hw ℓ le_rfl,
      ih _ (fun ℓ' hℓ' => hr ℓ' ((Fin.castSucc_le_succ ℓ).trans hℓ'))
        (fun ℓ' hℓ' => hw ℓ' ((Fin.castSucc_le_succ ℓ).trans hℓ'))]

omit [Fintype T] [Fintype dIn] [Fintype dOut] [Fintype d] [DecidableEq d] in
private theorem setBlock_read_of_ne_st {A : Arch T d L} (θ : Params A dIn dOut) (k : Fin L)
    (R : Matrix d (A.r k) ℝ) (V : Matrix (A.w k) d ℝ) {ℓ : Fin L} (hℓ : ℓ ≠ k) :
    (θ.setBlock k R V).read ℓ = θ.read ℓ ∧ (θ.setBlock k R V).write ℓ = θ.write ℓ := by
  simp only [Params.setBlock]
  exact ⟨Function.update_of_ne hℓ _ _, Function.update_of_ne hℓ _ _⟩

omit [Fintype T] [Fintype dIn] [Fintype dOut] [Fintype d] [DecidableEq d] in
private theorem setBlock_self_st {A : Arch T d L} (θ : Params A dIn dOut) (k : Fin L)
    (R : Matrix d (A.r k) ℝ) (V : Matrix (A.w k) d ℝ) :
    (θ.setBlock k R V).read k = R ∧ (θ.setBlock k R V).write k = V := by
  simp only [Params.setBlock]
  exact ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩

/-- Helper: a block after `h_{k+1}` is not block `k`. -/
private theorem ne_of_succ_le_st {k ℓ : Fin L} (h : k.succ ≤ ℓ.castSucc) : ℓ ≠ k := by
  rintro rfl
  exact absurd h (not_le.2 (Fin.castSucc_lt_succ))

/-- Helper: `dJ` at `k+1` does not depend on the weights of block `k`, nor on the part of the
direction at block `k`. -/
private theorem dJ_setBlock_st {A : Arch T d L} {z : Bool} (hχ : A.χ = chi0 z)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (k : Fin L)
    (R R' : Matrix d (A.r k) ℝ) (V V' : Matrix (A.w k) d ℝ) {h : Matrix T d ℝ}
    (hh : NonzeroFrom A θ k.succ h) (η : Params A dIn dOut) (u : Matrix T d ℝ) :
    dJ_st A (θ.setBlock k R V) k.succ h (η.setBlock k R' V') u = dJ_st A θ k.succ h η u := by
  have hh' : NonzeroFrom A (θ.setBlock k R V) k.succ h :=
    (nonzeroFrom_congr_st A θ _ k.succ h
      (fun ℓ hℓ => (setBlock_read_of_ne_st θ k R V (ne_of_succ_le_st hℓ)).1)
      (fun ℓ hℓ => (setBlock_read_of_ne_st θ k R V (ne_of_succ_le_st hℓ)).2)).2 hh
  have h1 := hasDerivAt_dJ_st hχ hf θ k.succ hh (hasDerivAt_line_st θ η)
    (hasDerivAt_line_st h u) (by rw [zero_smul, add_zero]) (by rw [zero_smul, add_zero])
  have h2 := hasDerivAt_dJ_st hχ hf _ k.succ hh'
    (hasDerivAt_line_st (θ.setBlock k R V) (η.setBlock k R' V'))
    (hasDerivAt_line_st h u) (by rw [zero_smul, add_zero]) (by rw [zero_smul, add_zero])
  refine h2.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun τ => ?_))
  refine suffix_congr_st A _ _ k.succ _ (fun ℓ hℓ => ?_) (fun ℓ hℓ => ?_) rfl
  · rw [Params.add_read, Params.smul_read, Params.add_read, Params.smul_read,
      (setBlock_read_of_ne_st θ k R V (ne_of_succ_le_st hℓ)).1,
      (setBlock_read_of_ne_st η k R' V' (ne_of_succ_le_st hℓ)).1]
  · rw [Params.add_write, Params.smul_write, Params.add_write, Params.smul_write,
      (setBlock_read_of_ne_st θ k R V (ne_of_succ_le_st hℓ)).2,
      (setBlock_read_of_ne_st η k R' V' (ne_of_succ_le_st hℓ)).2]

/-! ### Helpers: where the kernel of `𝐃𝓑_{>j}(h)` is contained in `Rad(h)` -/

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper (as in `Depth/SuffixZeroDeriv.lean`): an analytic family of linear maps on a connected
open set `D` that is injective at one point `x₀ ∈ D` is injective on an open set `V ⊆ D` that
contains `x₀` and meets every open set that meets `D`. -/
private theorem exists_open_injective_st
    {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : Set X} (hDo : IsOpen D) (hDc : IsPreconnected D) {J : X → E →ₗ[ℝ] F}
    (hJ : ∀ w, AnalyticOnNhd ℝ (fun x => J x w) D) {x₀ : X} (hx₀ : x₀ ∈ D)
    (h₀ : Function.Injective (J x₀)) :
    ∃ V : Set X, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ D ∧ (∀ x ∈ V, Function.Injective (J x)) ∧
      ∀ O : Set X, IsOpen O → (O ∩ D).Nonempty → (O ∩ V).Nonempty := by
  -- a left inverse `K` of `J x₀`, and the determinant `φ x` of `K ∘ J x`
  obtain ⟨K, hK⟩ := (J x₀).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h₀)
  let b := Module.finBasis ℝ E
  have hentry : ∀ i j, AnalyticOnNhd ℝ (fun x => LinearMap.toMatrix b b (K ∘ₗ J x) i j) D := by
    intro i j
    have e : (fun x => LinearMap.toMatrix b b (K ∘ₗ J x) i j)
        = fun x => LinearMap.toContinuousLinearMap (b.coord i ∘ₗ K) (J x (b j)) := by
      funext x
      rw [LinearMap.toMatrix_apply]
      rfl
    rw [e]
    intro x hx
    have hc := ((LinearMap.toContinuousLinearMap (b.coord i ∘ₗ K)).analyticAt _).comp
      (hJ (b j) x hx)
    exact hc
  let φ : X → ℝ := fun x => (LinearMap.toMatrix b b (K ∘ₗ J x)).det
  have hφ : AnalyticOnNhd ℝ φ D := by
    show AnalyticOnNhd ℝ (fun x => (LinearMap.toMatrix b b (K ∘ₗ J x)).det) D
    simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => hentry (σ i) i)
  have hφ₀ : φ x₀ = 1 := by
    show (LinearMap.toMatrix b b (K ∘ₗ J x₀)).det = 1
    rw [hK, LinearMap.toMatrix_id, Matrix.det_one]
  have hφinj : ∀ x, φ x ≠ 0 → Function.Injective (J x) := by
    intro x hx
    have hdet : LinearMap.det (K ∘ₗ J x) ≠ 0 := by
      rw [← LinearMap.det_toMatrix b]
      exact hx
    have hinj := ((Module.End.isUnit_iff _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))).1
    rw [LinearMap.coe_comp] at hinj
    exact hinj.of_comp
  refine ⟨D ∩ φ ⁻¹' {0}ᶜ, hφ.continuousOn.isOpen_inter_preimage hDo isOpen_compl_singleton,
    ⟨hx₀, by rw [Set.mem_preimage, hφ₀]; exact one_ne_zero⟩, Set.inter_subset_left,
    fun x hx => hφinj x hx.2, ?_⟩
  -- if `φ` vanished on a nonempty open subset of `D`, it would vanish on `D`
  rintro O hO ⟨y, hyO, hyD⟩
  by_contra hne
  have hzero : φ =ᶠ[𝓝 y] 0 :=
    Filter.eventually_of_mem ((hO.inter hDo).mem_nhds ⟨hyO, hyD⟩) fun x hx => by
      by_contra hx'
      exact hne ⟨x, hx.1, hx.2, hx'⟩
  have h1 := hφ.eqOn_zero_of_preconnected_of_eventuallyEq_zero hDc hyD hzero hx₀
  rw [hφ₀] at h1
  exact one_ne_zero h1

/-- Helper: `u ↦ (⟨u_t, h_t⟩)_t` in the case (0), and `0` in the case (n). -/
private def radLin_st (z : Bool) (h : Matrix T d ℝ) : Matrix T d ℝ →ₗ[ℝ] (T → ℝ) where
  toFun u := fun t => if z then u t ⬝ᵥ h t else 0
  map_add' u w := funext fun t => by
    cases z
    · exact (add_zero 0).symm
    · exact add_dotProduct (u t) (w t) (h t)
  map_smul' r u := funext fun t => by
    cases z
    · exact (mul_zero r).symm
    · exact smul_dotProduct r (u t) (h t)

omit [Fintype T] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
private theorem radLin_comm_st (z : Bool) (h u : Matrix T d ℝ) :
    radLin_st z h u = radLin_st z u h := by
  funext t
  cases z
  · rfl
  · exact dotProduct_comm _ _

omit [Fintype T] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: `‖v‖² ≠ 0` for a row `v ≠ 0`. -/
private theorem dotProduct_self_ne_zero_st {v : d → ℝ} (hv : v ≠ 0) : v ⬝ᵥ v ≠ 0 :=
  fun h => hv (dotProduct_self_eq_zero.1 h)

omit [Fintype T] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: `u ∈ Rad(h)` with the additional condition `radLin h u = 0` is `0`. -/
private theorem eq_zero_of_rad0_st {z : Bool} {h u : Matrix T d ℝ} (hh : ∀ t, h t ≠ 0)
    (hu : Rad0 z h u) (hr : radLin_st z h u = 0) : u = 0 := by
  have hrow : ∀ t, u t = 0 := fun t => by
    obtain ⟨a, ha, ha0⟩ := hu t
    cases z
    · rw [ha, ha0 rfl, zero_smul]
    · have e : u t ⬝ᵥ h t = 0 := congrFun hr t
      rw [ha, smul_dotProduct, smul_eq_mul] at e
      rw [ha, (mul_eq_zero.1 e).resolve_right (dotProduct_self_ne_zero_st (hh t)), zero_smul]
  ext t i
  exact congrFun (hrow t) i

omit [Fintype T] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: every `u` is the sum of an element of `Rad(h)` and of a `w` with `radLin h w = 0`. -/
private theorem exists_rad_split_st (z : Bool) {h : Matrix T d ℝ} (hh : ∀ t, h t ≠ 0)
    (u : Matrix T d ℝ) : ∃ w, Rad0 z h w ∧ radLin_st z h (u - w) = 0 := by
  cases z
  · exact ⟨0, fun t => ⟨0, by rw [zero_smul]; rfl, fun _ => rfl⟩, rfl⟩
  · refine ⟨Matrix.of fun t => ((u t ⬝ᵥ h t) / (h t ⬝ᵥ h t)) • h t,
      fun t => ⟨_, rfl, fun h0 => by cases h0⟩, funext fun t => ?_⟩
    show (u t - ((u t ⬝ᵥ h t) / (h t ⬝ᵥ h t)) • h t) ⬝ᵥ h t = 0
    rw [sub_dotProduct, smul_dotProduct, smul_eq_mul,
      div_mul_cancel₀ _ (dotProduct_self_ne_zero_st (hh t)), sub_self]

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: `Rad` is closed under differences. -/
private theorem Rad0.sub_st {z : Bool} {h u w : Matrix T d ℝ} (hu : Rad0 z h u)
    (hw : Rad0 z h w) : Rad0 z h (u - w) := fun t => by
  obtain ⟨a, ha, ha0⟩ := hu t
  obtain ⟨b, hb, hb0⟩ := hw t
  refine ⟨a - b, ?_, fun hz => by rw [ha0 hz, hb0 hz, sub_zero]⟩
  show u t - w t = _
  rw [ha, hb, sub_smul]

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: the inverse factors. -/
private theorem Adm_st.inv {z : Bool} {c : T → ℝ} (hc : Adm_st z c) :
    Adm_st z c⁻¹ ∧ ∀ u : Matrix T d ℝ, sc_st c (sc_st c⁻¹ u) = u ∧ sc_st c⁻¹ (sc_st c u) = u := by
  refine ⟨⟨fun t => inv_pos.2 (hc.1 t), fun hz => by rw [hc.2 hz, inv_one]⟩, fun u => ⟨?_, ?_⟩⟩
  · ext t i
    show c t * ((c t)⁻¹ * u t i) = u t i
    rw [← mul_assoc, mul_inv_cancel₀ (hc.1 t).ne', one_mul]
  · ext t i
    show (c t)⁻¹ * (c t * u t i) = u t i
    rw [← mul_assoc, inv_mul_cancel₀ (hc.1 t).ne', one_mul]

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: `Rad(c h) = c Rad(h) = Rad(h)`. -/
private theorem Rad0.scale_st {z : Bool} {h u : Matrix T d ℝ} (hu : Rad0 z h u) (c : T → ℝ) :
    Rad0 z (sc_st c h) (sc_st c u) := fun t => by
  obtain ⟨a, ha, ha0⟩ := hu t
  refine ⟨a, ?_, ha0⟩
  show c t • u t = a • c t • h t
  rw [ha, smul_comm]

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
private theorem Rad0.of_sc_st {z : Bool} {h u : Matrix T d ℝ} {c : T → ℝ}
    (hu : Rad0 z (sc_st c h) u) : Rad0 z h u := fun t => by
  obtain ⟨a, ha, ha0⟩ := hu t
  exact ⟨a * c t, ha.trans (mul_smul a (c t) (h t)).symm, fun hz => by rw [ha0 hz, zero_mul]⟩

/-- Helper: the set of the `h` where no later hidden state has a zero row and the kernel of
`𝐃𝓑_{>j}(h)` is contained in `Rad(h)`. -/
private def goodSet_st (A : Arch T d L) (z : Bool) (θ : Params A dIn dOut) (j : Fin (L + 1)) :
    Set (Matrix T d ℝ) :=
  {h | NonzeroFrom A θ j h ∧ ∀ u, dJ_st A θ j h 0 u = 0 → Rad0 z h u}

/-- Helper: `u ↦ (𝐃𝓑_{>j}(h) u, radLin h u)`. -/
private noncomputable def kerLin_st (A : Arch T d L) (z : Bool) (θ : Params A dIn dOut)
    (j : Fin (L + 1)) (h : Matrix T d ℝ) :
    Matrix T d ℝ →ₗ[ℝ] Matrix T dOut ℝ × (T → ℝ) where
  toFun u := (dJ_st A θ j h 0 u, radLin_st z h u)
  map_add' u w := by
    have e := dJ_add_st A θ j h 0 0 u w
    rw [add_zero] at e
    rw [e, map_add]
    rfl
  map_smul' r u := by
    have e := dJ_smul_st A θ j h r 0 u
    rw [smul_zero] at e
    rw [e, map_smul]
    rfl

section Kernel

variable {A : Arch T d L} {z : Bool} (hχ : A.χ = chi0 z)
  (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut)

include hχ hf

omit [Fintype T] hχ hf in
private theorem dJ_sub_st (j : Fin (L + 1)) (h : Matrix T d ℝ) (η : Params A dIn dOut)
    (u w : Matrix T d ℝ) : dJ_st A θ j h 0 (u - w) = dJ_st A θ j h η u - dJ_st A θ j h η w := by
  have e := dJ_add_st A θ j h 0 η (u - w) w
  rw [zero_add, sub_add_cancel] at e
  exact (sub_eq_of_eq_add e).symm

/-- Helper: the kernel is contained in `Rad(h)` if and only if `kerLin` is injective. -/
private theorem mem_goodSet_iff_st (j : Fin (L + 1)) {h : Matrix T d ℝ}
    (hh : NonzeroFrom A θ j h) :
    h ∈ goodSet_st A z θ j ↔ Function.Injective (kerLin_st A z θ j h) := by
  constructor
  · intro hg
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    exact eq_zero_of_rad0_st hh.rows_st (hg.2 u (congrArg Prod.fst hu)) (congrArg Prod.snd hu)
  · intro hinj
    refine ⟨hh, fun u hu => ?_⟩
    obtain ⟨w, hw, hw0⟩ := exists_rad_split_st z hh.rows_st u
    have h0 : kerLin_st A z θ j h (u - w) = 0 := by
      refine Prod.ext ?_ hw0
      show dJ_st A θ j h 0 (u - w) = 0
      rw [dJ_sub_st θ j h 0, hu, dJ_rad_st hχ hf θ j hh hw, sub_zero]
    have h1 := hinj (h0.trans (map_zero _).symm)
    rw [sub_eq_zero.1 h1]
    exact hw

/-- Helper: `kerLin` is analytic in `h`. -/
private theorem analyticAt_kerLin_st {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (j : Fin (L + 1)) {H : X → Matrix T d ℝ} {x : X} (hh : NonzeroFrom A θ j (H x))
    (hH : AnalyticAt ℝ H x) (w : Matrix T d ℝ) :
    AnalyticAt ℝ (fun y => kerLin_st A z θ j (H y) w) x := by
  have h1 : AnalyticAt ℝ (fun y => radLin_st z w (H y)) x :=
    ((LinearMap.toContinuousLinearMap (radLin_st z w)).analyticAt _).comp hH
  have e : (fun y => kerLin_st A z θ j (H y) w)
      = fun y => (dJ_st A θ j (H y) 0 w, radLin_st z w (H y)) := by
    funext y
    exact Prod.ext rfl (radLin_comm_st z _ _)
  rw [e]
  exact (analyticAt_dJ_st hχ hf θ j hh hH analyticAt_const analyticAt_const).prod h1

/-- Helper: on a connected open set `D` with a point of the good set, the good set contains an open
subset of `D` that meets every open set that meets `D`. -/
private theorem exists_open_goodSet_st (j : Fin (L + 1)) {D : Set (Matrix T d ℝ)}
    (hDo : IsOpen D) (hDc : IsPreconnected D) (hD : ∀ h ∈ D, NonzeroFrom A θ j h)
    {h₁ : Matrix T d ℝ} (h1D : h₁ ∈ D) (h1 : h₁ ∈ goodSet_st A z θ j) :
    ∃ V, IsOpen V ∧ h₁ ∈ V ∧ V ⊆ D ∧ V ⊆ goodSet_st A z θ j ∧
      ∀ O : Set (Matrix T d ℝ), IsOpen O → (O ∩ D).Nonempty → (O ∩ V).Nonempty := by
  obtain ⟨V, hVo, h1V, hVD, hV, hmeet⟩ := exists_open_injective_st hDo hDc
    (J := kerLin_st A z θ j)
    (fun w h hh => analyticAt_kerLin_st hχ hf θ j (H := fun h => h) (hD h hh) analyticAt_id w) h1D
    ((mem_goodSet_iff_st hχ hf θ j (hD _ h1D)).1 h1)
  exact ⟨V, hVo, h1V, hVD, fun h hh => (mem_goodSet_iff_st hχ hf θ j (hD h (hVD hh))).2 (hV h hh),
    hmeet⟩

/-- Helper: the good set is open. -/
private theorem isOpen_goodSet_st (j : Fin (L + 1)) : IsOpen (goodSet_st A z θ j) := by
  rw [isOpen_iff_forall_mem_open]
  intro h hh
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_nonzeroFrom_st hχ hf θ j) h hh.1
  obtain ⟨V, hVo, hhV, -, hV, -⟩ := exists_open_goodSet_st hχ hf θ j Metric.isOpen_ball
    (convex_ball h ε).isPreconnected (fun h' hh' => hball hh') (Metric.mem_ball_self hε) hh
  exact ⟨V, hV, hVo, hhV⟩

/-- Helper: the good set does not change under admissible factors of the rows. -/
private theorem goodSet_sc_st (j : Fin (L + 1)) {h : Matrix T d ℝ} (hh : h ∈ goodSet_st A z θ j)
    {c : T → ℝ} (hc : Adm_st z c) : sc_st c h ∈ goodSet_st A z θ j := by
  refine ⟨nonzeroFrom_sc_st hχ θ hc j hh.1, fun u hu => ?_⟩
  obtain ⟨-, hinv⟩ := hc.inv (d := d)
  rw [← (hinv u).1, dJ_sc_st hχ hf θ j hh.1 hc] at hu
  have h1 := (hh.2 _ hu).scale_st c
  rwa [(hinv u).1] at h1

/-- Helper: a solution `u` of `𝐃𝓑_{>j}(h) u = -𝐃_θ𝓑_{>j}(h) η`, or `0` if there is none. -/
private theorem exists_sol_st (j : Fin (L + 1)) (η : Params A dIn dOut) :
    ∃ F : Matrix T d ℝ → Matrix T d ℝ,
      (∀ h, (∃ u, dJ_st A θ j h η u = 0) → dJ_st A θ j h η (F h) = 0) ∧
      ∀ h ∈ goodSet_st A z θ j, ∀ c : T → ℝ, Adm_st z c →
        Rad0 z h (F (sc_st c h) - sc_st c (F h)) := by
  classical
  let F : Matrix T d ℝ → Matrix T d ℝ := fun h =>
    if H : ∃ u, dJ_st A θ j h η u = 0 then H.choose else 0
  have hF : ∀ h, (∃ u, dJ_st A θ j h η u = 0) → dJ_st A θ j h η (F h) = 0 := fun h H => by
    simp only [F, H, dite_true]
    exact H.choose_spec
  refine ⟨F, hF, fun h hh c hc => ?_⟩
  obtain ⟨-, hinv⟩ := hc.inv (d := d)
  by_cases H : ∃ u, dJ_st A θ j h η u = 0
  · -- both are solutions at `c h`
    have h1 : dJ_st A θ j (sc_st c h) η (sc_st c (F h)) = 0 := by
      rw [dJ_sc_st hχ hf θ j hh.1 hc]
      exact hF h H
    refine Rad0.of_sc_st (c := c) ((goodSet_sc_st hχ hf θ j hh hc).2 _ ?_)
    rw [dJ_sub_st θ j _ η, hF _ ⟨_, h1⟩, h1, sub_zero]
  · -- no solution at `h`, so none at `c h`
    have H' : ¬∃ u, dJ_st A θ j (sc_st c h) η u = 0 := by
      rintro ⟨u, hu⟩
      rw [← (hinv u).1, dJ_sc_st hχ hf θ j hh.1 hc] at hu
      exact H ⟨_, hu⟩
    have e1 : F h = 0 := by simp only [F, H, dite_false]
    have e2 : F (sc_st c h) = 0 := by simp only [F, H', dite_false]
    rw [e1, e2]
    intro t
    refine ⟨0, ?_, fun _ => rfl⟩
    show (0 : d → ℝ) - c t • (0 : d → ℝ) = (0 : ℝ) • h t
    rw [smul_zero, zero_smul, sub_zero]

end Kernel

/-! ### Helpers: the dimension of the common kernel with free variables -/

omit [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper (as in `Depth/StepZeroValues.lean`): `𝐃N(h)(hZ) = nZ − (⟨nZ, n⟩/d) n`, `n = N(h)`. -/
private theorem fderiv_rmsNorm_zero_mul_st (Z : Matrix d d ℝ) (h : Matrix T d ℝ)
    (hh : ∀ t, h t ≠ 0) :
    fderiv ℝ (rmsNorm 0 : Matrix T d ℝ → Matrix T d ℝ) h (h * Z)
      = tangentRMS Z (rmsNorm 0 h) := by
  have hrow : ∀ t, rmsNorm 0 h t
      = (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)))⁻¹ • h t := fun t => by
    show rmsRow 0 (h t) = _
    unfold rmsRow
    rw [add_zero]
  have hrowZ : ∀ t, (rmsNorm 0 h * Z) t
      = (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)))⁻¹ • (h * Z) t := fun t => by
    rw [Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul, hrow]
    exact Matrix.smul_vecMul (R := ℝ) _ (h t) Z
  rw [fderiv_rmsNorm_zero_apply h (h * Z) hh]
  ext t i
  show (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)))⁻¹ * (h * Z) t i
      - ((h t ⬝ᵥ (h * Z) t) / (Fintype.card d : ℝ)
        * (Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ)))⁻¹ ^ 3) * h t i
    = (rmsNorm 0 h * Z) t i
      - ((rmsNorm 0 h * Z) t ⬝ᵥ rmsNorm 0 h t) / (Fintype.card d : ℝ) * rmsNorm 0 h t i
  rw [hrowZ, hrow, smul_dotProduct, dotProduct_smul,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm ((h * Z) t) (h t)]
  ring

omit [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: the derivative of `chi0 z` along `h Z`. -/
private theorem fderiv_chi0_mul_st (z : Bool) (Z : Matrix d d ℝ) {h : Matrix T d ℝ}
    (hh : ∀ t, h t ≠ 0) : fderiv ℝ (chi0 z) h (h * Z) = tangent0 z Z (chi0 z h) := by
  cases z
  · have e : fderiv ℝ (chi0 false : Matrix T d ℝ → Matrix T d ℝ) h
        = ContinuousLinearMap.id ℝ _ := fderiv_id
    rw [e]
    rfl
  · exact fderiv_rmsNorm_zero_mul_st Z h hh

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: the admissible multiples of the elements of a connected set form a connected set. -/
private theorem isPreconnected_cone_st (z : Bool) {O : Set (Matrix T d ℝ)}
    (hO : IsPreconnected O) :
    IsPreconnected {h' : Matrix T d ℝ | ∃ c, Adm_st z c ∧ ∃ h ∈ O, h' = sc_st c h} := by
  have hC : IsPreconnected {c : T → ℝ | Adm_st z c} := by
    refine Convex.isPreconnected fun c hc c' hc' a b ha hb hab => ⟨fun t => ?_, fun hz => ?_⟩
    · show 0 < a * c t + b * c' t
      rcases ha.eq_or_lt with h0 | h0
      · have hb1 : b = 1 := by rw [← h0, zero_add] at hab; exact hab
        rw [← h0, hb1, zero_mul, zero_add, one_mul]
        exact hc'.1 t
      · exact add_pos_of_pos_of_nonneg (mul_pos h0 (hc.1 t)) (mul_nonneg hb (hc'.1 t).le)
    · rw [hc.2 hz, hc'.2 hz, ← add_smul, hab, one_smul]
  have hcont : Continuous fun q : (T → ℝ) × Matrix T d ℝ => sc_st q.1 q.2 := by
    refine continuous_pi fun t => continuous_pi fun i => ?_
    exact ((continuous_apply t).comp continuous_fst).mul
      ((continuous_apply i).comp ((continuous_apply t).comp continuous_snd))
  have h1 := (hC.prod hO).image _ hcont.continuousOn
  convert h1 using 1
  ext h'
  constructor
  · rintro ⟨c, hc, h, hh, rfl⟩
    exact ⟨(c, h), ⟨hc, hh⟩, rfl⟩
  · rintro ⟨⟨c, h⟩, ⟨hc, hh⟩, rfl⟩
    exact ⟨c, hc, h, hh, rfl⟩

/-- Helper: the direction `η` without its part at block `k`. -/
private def cutLin_st {A : Arch T d L} (k : Fin L) :
    Params A dIn dOut →ₗ[ℝ] Params A dIn dOut where
  toFun η := η.setBlock k 0 0
  map_add' η η' := by
    refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl <;> by_cases hℓ : ℓ = k
    · subst hℓ
      rw [Params.add_read, (setBlock_self_st _ _ _ _).1, (setBlock_self_st _ _ _ _).1,
        (setBlock_self_st _ _ _ _).1, add_zero]
    · rw [Params.add_read, (setBlock_read_of_ne_st _ k _ _ hℓ).1,
        (setBlock_read_of_ne_st _ k _ _ hℓ).1, (setBlock_read_of_ne_st _ k _ _ hℓ).1]
      rfl
    · subst hℓ
      rw [Params.add_write, (setBlock_self_st _ _ _ _).2, (setBlock_self_st _ _ _ _).2,
        (setBlock_self_st _ _ _ _).2, add_zero]
    · rw [Params.add_write, (setBlock_read_of_ne_st _ k _ _ hℓ).2,
        (setBlock_read_of_ne_st _ k _ _ hℓ).2, (setBlock_read_of_ne_st _ k _ _ hℓ).2]
      rfl
  map_smul' r η := by
    refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl <;> by_cases hℓ : ℓ = k
    · subst hℓ
      rw [RingHom.id_apply, Params.smul_read, (setBlock_self_st _ _ _ _).1,
        (setBlock_self_st _ _ _ _).1, smul_zero]
    · rw [RingHom.id_apply, Params.smul_read, (setBlock_read_of_ne_st _ k _ _ hℓ).1,
        (setBlock_read_of_ne_st _ k _ _ hℓ).1]
      rfl
    · subst hℓ
      rw [RingHom.id_apply, Params.smul_write, (setBlock_self_st _ _ _ _).2,
        (setBlock_self_st _ _ _ _).2, smul_zero]
    · rw [RingHom.id_apply, Params.smul_write, (setBlock_read_of_ne_st _ k _ _ hℓ).2,
        (setBlock_read_of_ne_st _ k _ _ hℓ).2]
      rfl

/-- Helper: `(Z, η) ↦ (Z, η_read^k, η_write^k)`. -/
private def blockLin_st {A : Arch T d L} (k : Fin L) :
    (Matrix d d ℝ × Params A dIn dOut) →ₗ[ℝ]
      Matrix d d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ where
  toFun p := (p.1, p.2.read k, p.2.write k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Helper: the count for the network** (the note's (2) with the network after the
block): with `FreeCount`, the `(Z, η)` for which the identity holds with free variables form a space
of dimension at most `r + N`. -/
private theorem finrank_le_of_freeCount_st {A : Arch T d L} {z : Bool} (hχ : A.χ = chi0 z)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (k : Fin L)
    {v' : d → ℝ} {r N : ℕ} (hr : Module.finrank ℝ (FlatAt A θ k.succ (rowsEq T v')) ≤ r)
    {Y : Type*} {B O : Set (Matrix T d ℝ)} {W : Set Y} (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0)
    (hOo : IsOpen O) (hOc : IsPreconnected O) (hvO : rowsEq T v' ∈ O)
    (hO : ∀ h ∈ O, NonzeroFrom A θ k.succ h) (hOd : O ⊆ closure (goodSet_st A z θ k.succ))
    {out : Matrix T d ℝ × Y → Matrix T d ℝ}
    {dotl : Matrix T d ℝ × Y → Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ →
      Matrix T d ℝ}
    (hout : ∀ h ∈ B, ∀ y ∈ W, out (chi0 z h, y) ∈ O)
    (hopen : (interior {h' : Matrix T d ℝ | ∃ c : T → ℝ, (∀ t, 0 < c t) ∧ (z = false → c = 1) ∧
      ∃ h ∈ B, ∃ y ∈ W, h' = Matrix.of fun t => c t • out (chi0 z h, y) t}).Nonempty)
    (hcount : FreeCount z B W out dotl O N)
    (P : Submodule ℝ (Matrix d d ℝ × Params A dIn dOut))
    (hP : ∀ p ∈ P, p.2.E = 0 ∧
      (∀ ℓ : Fin L, ℓ.castSucc < k.castSucc → p.2.read ℓ = 0 ∧ p.2.write ℓ = 0) ∧
      ∀ h ∈ B, ∀ y ∈ W, dJ_st A θ k.succ (out (chi0 z h, y)) p.2
        (dotl (chi0 z h, y) (fderiv ℝ (chi0 z) h (h * p.1), p.2.read k, p.2.write k)) = 0) :
    Module.finrank ℝ P ≤ r + N := by
  obtain ⟨Zp, K, hK, H⟩ := hcount
  -- `FreeCount` with the good set as `U`, and `F` a solution of `𝐃𝓑(h) u = -𝐃_θ𝓑(h) η`
  have key : ∀ p ∈ P, (∀ h ∈ B, ∀ y ∈ W, Rad0 z (out (chi0 z h, y))
      (dotl (chi0 z h, y) (fderiv ℝ (chi0 z) h (h * p.1), p.2.read k, p.2.write k)
        - out (chi0 z h, y) * Zp (blockLin_st k p)))
      ∧ (Zp (blockLin_st k p) = 0 → blockLin_st k p ∈ K) := by
    intro p hp
    obtain ⟨F, hF, hFc⟩ := exists_sol_st hχ hf θ k.succ p.2
    obtain ⟨h1, h2⟩ := H (blockLin_st k p) (goodSet_st A z θ k.succ) F
      (isOpen_goodSet_st hχ hf θ k.succ) hOd
      (fun hz h hh c hc => by
        have hadm : Adm_st z c := ⟨hc, fun h0 => by rw [hz] at h0; cases h0⟩
        exact ⟨goodSet_sc_st hχ hf θ k.succ hh hadm, hFc h hh c hadm⟩)
      (fun h hh y hy hU => by
        have e := (hP p hp).2.2 h hh y hy
        rw [fderiv_chi0_mul_st z p.1 (hB0 h hh)] at e
        refine hU.2 _ ?_
        rw [dJ_sub_st θ k.succ _ p.2, hF _ ⟨_, e⟩, sub_zero]
        exact e)
    refine ⟨fun h hh y hy => ?_, h2⟩
    rw [fderiv_chi0_mul_st z p.1 (hB0 h hh)]
    exact h1 h hh y hy
  -- `(Z', η')` lies in `Flat_{k+1}(θ, 1 v')`
  have hcut : ∀ (h : Matrix T d ℝ), NonzeroFrom A θ k.succ h → ∀ (η : Params A dIn dOut) u,
      dJ_st A θ k.succ h (cutLin_st k η) u = dJ_st A θ k.succ h η u := by
    intro h hh η u
    have e : θ.setBlock k (θ.read k) (θ.write k) = θ := by
      refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl
      · show Function.update θ.read k (θ.read k) ℓ = _
        rw [Function.update_eq_self]
      · show Function.update θ.write k (θ.write k) ℓ = _
        rw [Function.update_eq_self]
    have e1 := dJ_setBlock_st hχ hf θ k (θ.read k) 0 (θ.write k) 0 hh η u
    rw [e] at e1
    exact e1
  have hflat : ∀ p ∈ P, (Zp (blockLin_st k p), cutLin_st k p.2)
      ∈ FlatAt A θ k.succ (rowsEq T v') := by
    intro p hp
    refine ⟨(hP p hp).1, fun ℓ hℓ => ?_, ?_⟩
    · by_cases hk : ℓ = k
      · subst hk
        exact setBlock_self_st _ _ _ _
      · have hlt : ℓ.castSucc < k.castSucc := by
          rw [Fin.lt_def] at hℓ ⊢
          have hne : (ℓ : ℕ) ≠ k := fun h0 => hk (Fin.ext h0)
          simp only [Fin.val_castSucc, Fin.val_succ] at hℓ ⊢
          omega
        have h1 := setBlock_read_of_ne_st p.2 k 0 0 hk
        exact ⟨h1.1.trans ((hP p hp).2.1 ℓ hlt).1, h1.2.trans ((hP p hp).2.1 ℓ hlt).2⟩
    · -- on the connected set of the admissible multiples of the elements of `O` ...
      have hCO : ∀ h' ∈ {h' : Matrix T d ℝ | ∃ c, Adm_st z c ∧ ∃ h ∈ O, h' = sc_st c h},
          NonzeroFrom A θ k.succ h' := by
        rintro _ ⟨c, hc, h, hh, rfl⟩
        exact nonzeroFrom_sc_st hχ θ hc _ (hO h hh)
      have hOC : ∀ h ∈ O, h ∈ {h' : Matrix T d ℝ | ∃ c, Adm_st z c ∧ ∃ h ∈ O, h' = sc_st c h} :=
        fun h hh => ⟨1, ⟨fun _ => one_pos, fun _ => rfl⟩, h, hh, (sc_one_st h).symm⟩
      let G : Matrix T d ℝ → Matrix T dOut ℝ := fun h =>
        dJ_st A θ k.succ h (cutLin_st k p.2) (h * Zp (blockLin_st k p))
      have hG : AnalyticOnNhd ℝ G
          {h' : Matrix T d ℝ | ∃ c, Adm_st z c ∧ ∃ h ∈ O, h' = sc_st c h} := fun h hh =>
        analyticAt_dJ_st hχ hf θ k.succ (H := fun h => h) (hCO h hh) analyticAt_id
          analyticAt_const (analyticAt_matrix_mul_st analyticAt_id analyticAt_const)
      -- ... the identity holds near a point, at the multiples of the outputs of the block
      obtain ⟨h₀, hh₀⟩ := hopen
      have hzero : ∀ h' ∈ {h' : Matrix T d ℝ | ∃ c : T → ℝ, (∀ t, 0 < c t) ∧
          (z = false → c = 1) ∧
          ∃ h ∈ B, ∃ y ∈ W, h' = Matrix.of fun t => c t • out (chi0 z h, y) t}, G h' = 0 := by
        rintro _ ⟨c, hc0, hc1, h, hh, y, hy, rfl⟩
        have hc : Adm_st z c := ⟨hc0, hc1⟩
        have hn := hO _ (hout h hh y hy)
        show dJ_st A θ k.succ (sc_st c (out (chi0 z h, y))) (cutLin_st k p.2)
          (sc_st c (out (chi0 z h, y)) * Zp (blockLin_st k p)) = 0
        have e : sc_st c (out (chi0 z h, y)) * Zp (blockLin_st k p)
            = sc_st c (out (chi0 z h, y) * Zp (blockLin_st k p)) := by
          ext t i
          simp only [Matrix.mul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
            Finset.mul_sum, mul_assoc]
        rw [e, dJ_sc_st hχ hf θ k.succ hn hc, hcut _ hn]
        have e1 := dJ_rad_st hχ hf θ k.succ hn ((key p hp).1 h hh y hy)
        rw [dJ_sub_st θ k.succ _ p.2, (hP p hp).2.2 h hh y hy, zero_sub] at e1
        exact neg_eq_zero.1 e1
      have hh₀C : h₀ ∈ {h' : Matrix T d ℝ | ∃ c, Adm_st z c ∧ ∃ h ∈ O, h' = sc_st c h} := by
        obtain ⟨c, hc0, hc1, h, hh, y, hy, rfl⟩ := interior_subset hh₀
        exact ⟨c, ⟨hc0, hc1⟩, _, hout h hh y hy, rfl⟩
      have hall := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (isPreconnected_cone_st z hOc) hh₀C
        (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.1 hh₀) hzero)
      filter_upwards [hOo.mem_nhds hvO] with h hh
      exact (flatLHS_eq_st hχ hf θ k.succ (hO h hh) _).trans (hall (hOC h hh))
  -- the linear map `(Z, η) ↦ (Z', η')`; its kernel lies in `K`
  let Λ : P →ₗ[ℝ] FlatAt A θ k.succ (rowsEq T v') :=
    (((Zp ∘ₗ blockLin_st k).prod (cutLin_st k ∘ₗ LinearMap.snd ℝ _ _)) ∘ₗ P.subtype).codRestrict _
      fun p => hflat p.1 p.2
  have hΛ : ∀ p : P, Λ p = 0 → Zp (blockLin_st k p.1) = 0 ∧ cutLin_st k p.1.2 = 0 := fun p hp =>
    ⟨congrArg (fun q => q.1.1) hp, congrArg (fun q => q.1.2) hp⟩
  let κ : LinearMap.ker Λ →ₗ[ℝ] K :=
    (blockLin_st k ∘ₗ P.subtype ∘ₗ (LinearMap.ker Λ).subtype).codRestrict K fun p =>
      (key p.1.1 p.1.2).2 (hΛ p.1 (LinearMap.mem_ker.1 p.2)).1
  have hκ : Function.Injective κ := by
    intro p q hpq
    have h0 : Λ (p.1 - q.1) = 0 := by
      rw [map_sub, LinearMap.mem_ker.1 p.2, LinearMap.mem_ker.1 q.2, sub_zero]
    have h2 := (hΛ _ h0).2
    have h1 : blockLin_st k (p.1.1 - q.1.1) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val hpq
    have h3 : p.1.1 - q.1.1 = 0 := by
      have h4 : (p.1.1 - q.1.1).1 = 0 := congrArg (fun q => q.1) h1
      have h5 : (p.1.1 - q.1.1).2.E = 0 := congrArg (fun η => η.E) h2
      have h6 : (p.1.1 - q.1.1).2.D = 0 := congrArg (fun η => η.D) h2
      refine Prod.ext h4 ?_
      refine Params.ext' h5 (fun ℓ => ?_) (fun ℓ => ?_) h6 <;> by_cases hℓ : ℓ = k
      · subst hℓ
        exact congrArg (fun q => q.2.1) h1
      · exact (setBlock_read_of_ne_st (p.1.1 - q.1.1).2 k 0 0 hℓ).1.symm.trans
          (congrArg (fun η => η.read ℓ) h2)
      · subst hℓ
        exact congrArg (fun q => q.2.2) h1
      · exact (setBlock_read_of_ne_st (p.1.1 - q.1.1).2 k 0 0 hℓ).2.symm.trans
          (congrArg (fun η => η.write ℓ) h2)
    exact Subtype.ext (Subtype.ext (sub_eq_zero.1 h3))
  have h1 := LinearMap.finrank_range_add_finrank_ker Λ
  have h2 := (Submodule.finrank_le (LinearMap.range Λ)).trans hr
  have h3 := (LinearMap.finrank_le_finrank_of_injective hκ).trans hK
  omega

/-! ### Helpers: Laurent polynomials in `λ` with analytic coefficients (as in `FreeFamily.lean`) -/

/-- Helper: `f(λ, p) = ∑_a λ^a ψ_a(p)` for `λ > 0` and `p ∈ D`, with `ψ_a` analytic on `D`. -/
private def IsLaurent_st {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (D : Set Z)
    (f : ℝ → Z → ℝ) : Prop :=
  ∃ (S : Finset ℤ) (ψ : ℤ → Z → ℝ), (∀ a ∈ S, AnalyticOnNhd ℝ (ψ a) D) ∧
    ∀ lam : ℝ, 0 < lam → ∀ p ∈ D, f lam p = ∑ a ∈ S, lam ^ a * ψ a p

section Laurent_st

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d]

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {D : Set Z}

private theorem isLaurent_const_st (c : ℝ) : IsLaurent_st D fun _ _ => c :=
  ⟨{0}, fun _ _ => c, fun _ _ => analyticOnNhd_const, fun lam _ p _ => by simp⟩

/-- Helper: sums of two Laurent polynomials. -/
private theorem IsLaurent_st.add {f g : ℝ → Z → ℝ} (hf : IsLaurent_st D f)
    (hg : IsLaurent_st D g) : IsLaurent_st D fun lam p => f lam p + g lam p := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  refine ⟨S ∪ S', fun a p => (if a ∈ S then ψ a p else 0) + (if a ∈ S' then ψ' a p else 0),
    fun a _ => AnalyticOnNhd.add ?_ ?_, fun lam hl p hp => ?_⟩
  · by_cases ha : a ∈ S
    · simpa only [ha, ite_true] using hψ a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · by_cases ha : a ∈ S'
    · simpa only [ha, ite_true] using hψ' a ha
    · simpa only [ha, ite_false] using analyticOnNhd_const
  · beta_reduce
    rw [ef lam hl p hp, eg lam hl p hp]
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_mem,
      Finset.union_inter_cancel_left, Finset.union_inter_cancel_right]

/-- Helper: products of two Laurent polynomials. -/
private theorem IsLaurent_st.mul {f g : ℝ → Z → ℝ} (hf : IsLaurent_st D f)
    (hg : IsLaurent_st D g) : IsLaurent_st D fun lam p => f lam p * g lam p := by
  classical
  obtain ⟨S, ψ, hψ, ef⟩ := hf
  obtain ⟨S', ψ', hψ', eg⟩ := hg
  -- the coefficient of `λ^c` is the sum of the products over the pairs `(a, b)` with `a + b = c`
  refine ⟨(S ×ˢ S').image fun q => q.1 + q.2,
    fun c p => ∑ q ∈ (S ×ˢ S').filter fun q => q.1 + q.2 = c, ψ q.1 p * ψ' q.2 p,
    fun c _ => Finset.analyticOnNhd_fun_sum _ fun q hq => ?_, fun lam hl p hp => ?_⟩
  · have h1 := Finset.mem_product.1 (Finset.mem_filter.1 hq).1
    exact (hψ _ h1.1).mul (hψ' _ h1.2)
  · beta_reduce
    rw [ef lam hl p hp, eg lam hl p hp, Finset.sum_mul_sum, ← Finset.sum_product',
      ← Finset.sum_fiberwise_of_maps_to (g := fun q : ℤ × ℤ => q.1 + q.2)
        (t := (S ×ˢ S').image fun q => q.1 + q.2) fun q hq => Finset.mem_image_of_mem _ hq]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← (Finset.mem_filter.1 hq).2, zpow_add₀ hl.ne']
    ring

private theorem isLaurent_sum_st {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLaurent_st D (f i)) : IsLaurent_st D fun lam p => ∑ i ∈ s, f i lam p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_const_st (D := D) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem isLaurent_prod_st {ι : Type*} (s : Finset ι) {f : ι → ℝ → Z → ℝ}
    (hf : ∀ i ∈ s, IsLaurent_st D (f i)) : IsLaurent_st D fun lam p => ∏ i ∈ s, f i lam p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurent_const_st (D := D) 1
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Helper: the determinant of a matrix of Laurent polynomials. -/
private theorem isLaurent_det_st {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Z → Matrix n n ℝ} (hM : ∀ i j, IsLaurent_st D fun lam p => M lam p i j) :
    IsLaurent_st D fun lam p => (M lam p).det := by
  simp only [Matrix.det_apply']
  exact isLaurent_sum_st _ fun σ _ => (isLaurent_const_st _).mul
    (isLaurent_prod_st _ fun i _ => hM (σ i) i)

end Laurent_st

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: a family of linear maps that is analytic at every vector, applied to an analytic
vector. -/
private theorem analyticAt_clm_apply_st {X X' E F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : X' → E →L[ℝ] F} {a : X → X'} {b : X → E} {x : X}
    (hD : ∀ q, AnalyticAt ℝ (fun p => D p q) (a x)) (ha : AnalyticAt ℝ a x)
    (hb : AnalyticAt ℝ b x) : AnalyticAt ℝ (fun y => D (a y) (b y)) x := by
  let e := Module.finBasis ℝ E
  have h1 : (fun y => D (a y) (b y))
      = fun y => ∑ i, LinearMap.toContinuousLinearMap (e.coord i) (b y) • D (a y) (e i) := by
    funext y
    conv_lhs => rw [← e.sum_repr (b y), map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h1]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (((LinearMap.toContinuousLinearMap (e.coord i)).analyticAt _).comp hb).smul
      ((hD (e i)).comp ha)

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: a family of linear maps on a finite-dimensional space is analytic if its values at
every vector are. -/
private theorem analyticAt_clm_of_apply_st {X E F : Type*} [NormedAddCommGroup X]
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

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
private theorem sum_smul_clm_apply_st {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousConstSMul ℝ F] (S : Finset ℤ) (c : ℤ → ℝ)
    (D : ℤ → E →L[ℝ] F) (q : E) : (∑ a ∈ S, c a • D a) q = ∑ a ∈ S, c a • D a q := by
  rw [_root_.sum_apply]
  rfl

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: the lemma "Dimension" for linear maps that are analytic at every vector. -/
private theorem freeFamily_finrank_st {X Y V E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : Set X} {W : Set Y} {wf : ℝ → X → Y} (hfree : FreeFamily B W wf) (S : Finset ℤ)
    (Φ : ℤ → X × Y → V →ₗ[ℝ] E)
    (hΦ : ∀ a ∈ S, ∀ q, AnalyticOnNhd ℝ (fun x => Φ a x q) (B ×ˢ W)) (r : ℕ)
    (lam₁ : ℝ) (hlam₁ : 0 < lam₁)
    (hr : Module.finrank ℝ (⨅ p : (B ×ˢ W : Set (X × Y)),
      LinearMap.ker (∑ a ∈ S, lam₁ ^ a • Φ a p) : Submodule ℝ V) ≤ r)
    (S' : Finset ℤ) (g : ℤ → X × Y → ℝ) (hg : ∀ a ∈ S', AnalyticOnNhd ℝ (g a) (B ×ˢ W))
    (lam₂ : ℝ) (hlam₂ : 0 < lam₂) (p₂ : X × Y) (hp₂ : p₂ ∈ B ×ˢ W)
    (hg₂ : ∑ a ∈ S', lam₂ ^ a * g a p₂ ≠ 0) :
    ∃ᶠ lam : ℝ in atTop,
      Module.finrank ℝ (⨅ h : B, LinearMap.ker (∑ a ∈ S, lam ^ a • Φ a (h, wf lam h)) :
          Submodule ℝ V) ≤ r ∧
      ∃ h ∈ B, ∑ a ∈ S', lam ^ a * g a (h, wf lam h) ≠ 0 := by
  have e : ∀ (lam : ℝ) (x : X × Y),
      (∑ a ∈ S, lam ^ a • LinearMap.toContinuousLinearMap (Φ a x)).toLinearMap
        = ∑ a ∈ S, lam ^ a • Φ a x := by
    intro lam x
    ext q
    refine (sum_smul_clm_apply_st S (fun a => lam ^ a) _ q).trans ?_
    rw [LinearMap.sum_apply]
    rfl
  have h1 := hfree.exists_finrank_iInf_ker_le S
    (fun a x => LinearMap.toContinuousLinearMap (Φ a x))
    (fun a ha x hx => analyticAt_clm_of_apply_st fun q => hΦ a ha q x hx) r lam₁ hlam₁
    ((congrArg (fun N : Submodule ℝ V => Module.finrank ℝ N)
      (iInf_congr fun p : (B ×ˢ W : Set (X × Y)) =>
        congrArg LinearMap.ker (e lam₁ p))).trans_le hr)
    S' g hg lam₂ hlam₂ p₂ hp₂ hg₂
  refine h1.mono fun lam h2 => ⟨?_, h2.2⟩
  exact (congrArg (fun N : Submodule ℝ V => Module.finrank ℝ N)
    (iInf_congr fun h : B => congrArg LinearMap.ker (e lam (h, wf lam h)))).symm.trans_le h2.1

omit [Fintype T] in
private theorem dJ_sum_st (A : Arch T d L) (θ : Params A dIn dOut) (j : Fin (L + 1))
    (h : Matrix T d ℝ) (S : Finset ℤ) (c : ℤ → ℝ) (η : ℤ → Params A dIn dOut)
    (u : ℤ → Matrix T d ℝ) :
    ∑ a ∈ S, c a • dJ_st A θ j h (η a) (u a)
      = dJ_st A θ j h (∑ a ∈ S, c a • η a) (∑ a ∈ S, c a • u a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (dJ_zero_st A θ j h).symm
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.sum_insert hi, dJ_add_st, dJ_smul_st, ih]

/-- Helper: the `(Z, η)` with `η = 0` at `E` and at the blocks before `h_j`. -/
private def laterDir_st (A : Arch T d L) (dIn dOut : Type*) [Fintype dIn] [Fintype dOut]
    (j : Fin (L + 1)) : Submodule ℝ (Matrix d d ℝ × Params A dIn dOut) where
  carrier := {p | p.2.E = 0 ∧ ∀ ℓ : Fin L, ℓ.castSucc < j → p.2.read ℓ = 0 ∧ p.2.write ℓ = 0}
  zero_mem' := ⟨rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  add_mem' := by
    rintro p q ⟨h1, h2⟩ ⟨h1', h2'⟩
    refine ⟨?_, fun ℓ hℓ => ⟨?_, ?_⟩⟩
    · show p.2.E + q.2.E = 0
      rw [h1, h1', add_zero]
    · show p.2.read ℓ + q.2.read ℓ = 0
      rw [(h2 ℓ hℓ).1, (h2' ℓ hℓ).1, add_zero]
    · show p.2.write ℓ + q.2.write ℓ = 0
      rw [(h2 ℓ hℓ).2, (h2' ℓ hℓ).2, add_zero]
  smul_mem' := by
    rintro c p ⟨h1, h2⟩
    refine ⟨?_, fun ℓ hℓ => ⟨?_, ?_⟩⟩
    · show c • p.2.E = 0
      rw [h1, smul_zero]
    · show c • p.2.read ℓ = 0
      rw [(h2 ℓ hℓ).1, smul_zero]
    · show c • p.2.write ℓ = 0
      rw [(h2 ℓ hℓ).2, smul_zero]

/-- Helper: the coefficient of `λ^a` in the left side of the note's (1) before block `k`, written
with the free variables: `o` is the output of the block, `Dχ` the derivative of `chi0 z` at `h`, and
`D` the coefficient of `λ^a` in the derivative of the block. -/
private noncomputable def coefLin_st (A : Arch T d L) (θ : Params A dIn dOut) (k : Fin L)
    (h o : Matrix T d ℝ) (Dχ : Matrix T d ℝ →L[ℝ] Matrix T d ℝ) (b b' : Bool)
    (D : (Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) →L[ℝ] Matrix T d ℝ) :
    laterDir_st A dIn dOut k.castSucc →ₗ[ℝ] Matrix T dOut ℝ where
  toFun p := dJ_st A θ k.succ o (if b then p.1.2 else 0)
    (if b' then D (Dχ (h * p.1.1), p.1.2.read k, p.1.2.write k) else 0)
  map_add' p q := by
    have e : (Dχ (h * (p + q).1.1), (p + q).1.2.read k, (p + q).1.2.write k)
        = (Dχ (h * p.1.1), p.1.2.read k, p.1.2.write k)
          + (Dχ (h * q.1.1), q.1.2.read k, q.1.2.write k) := by
      refine Prod.ext ?_ rfl
      show Dχ (h * (p.1.1 + q.1.1)) = _
      rw [Matrix.mul_add, map_add]
      rfl
    rw [← dJ_add_st, e, map_add]
    cases b <;> cases b' <;> simp
  map_smul' c p := by
    have e : (Dχ (h * (c • p).1.1), (c • p).1.2.read k, (c • p).1.2.write k)
        = c • (Dχ (h * p.1.1), p.1.2.read k, p.1.2.write k) := by
      refine Prod.ext ?_ rfl
      show Dχ (h * (c • p.1.1)) = _
      rw [Matrix.mul_smul, map_smul]
      rfl
    rw [RingHom.id_apply, ← dJ_smul_st, e, map_smul]
    cases b <;> cases b' <;> simp

/-- Helper: `u ↦ (𝐃𝓑(o) (D (Dχ u, 0, 0)), radLin h u)`, the map that is to be injective for
goodness (b). -/
private noncomputable def goodLin_st (A : Arch T d L) (z : Bool) (θ : Params A dIn dOut)
    (k : Fin L) (h o : Matrix T d ℝ) (Dχ : Matrix T d ℝ →L[ℝ] Matrix T d ℝ)
    (D : (Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) →L[ℝ] Matrix T d ℝ) :
    Matrix T d ℝ →ₗ[ℝ] Matrix T dOut ℝ × (T → ℝ) :=
  ((LinearMap.fst ℝ _ _) ∘ₗ kerLin_st A z θ k.succ o ∘ₗ D.toLinearMap ∘ₗ
    LinearMap.inl ℝ _ _ ∘ₗ Dχ.toLinearMap).prod (radLin_st z h)

/-- Helper: `(u, α) ↦ (D (Dχ u, 0, 0) - (α_t o_t)_t, radLin h u)` in the case (0) and
`(u, α) ↦ (D (Dχ u, 0, 0), α)` in the case (n). -/
private noncomputable def auxLin_st {r w : Type} [Fintype r] [Fintype w] (z : Bool)
    (h o : Matrix T d ℝ) (Dχ : Matrix T d ℝ →L[ℝ] Matrix T d ℝ)
    (D : (Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ) →L[ℝ] Matrix T d ℝ) :
    Matrix T d ℝ × (T → ℝ) →ₗ[ℝ] Matrix T d ℝ × (T → ℝ) where
  toFun q := (D (Dχ q.1, 0, 0) - (if z then sc_st q.2 o else 0),
    radLin_st z h q.1 + if z then 0 else q.2)
  map_add' q q' := by
    have e : ((Dχ (q.1 + q'.1), 0, 0) : Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ)
        = (Dχ q.1, 0, 0) + (Dχ q'.1, 0, 0) := by
      rw [map_add]
      simp
    refine Prod.ext ?_ ?_
    · show D (Dχ (q.1 + q'.1), 0, 0) - _ = (D (Dχ q.1, 0, 0) - _) + (D (Dχ q'.1, 0, 0) - _)
      have e' : (if z then sc_st (q + q').2 o else 0)
          = (if z then sc_st q.2 o else 0) + (if z then sc_st q'.2 o else 0) := by
        cases z
        · exact (add_zero 0).symm
        · ext t i
          show (q.2 t + q'.2 t) * o t i = q.2 t * o t i + q'.2 t * o t i
          ring
      rw [e, map_add, e', add_sub_add_comm]
    · show radLin_st z h (q.1 + q'.1) + _ = (radLin_st z h q.1 + _) + (radLin_st z h q'.1 + _)
      rw [map_add, add_add_add_comm]
      congr 1
      cases z <;> simp
  map_smul' c q := by
    have e : ((Dχ (c • q.1), 0, 0) : Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ)
        = c • (Dχ q.1, 0, 0) := by
      rw [map_smul]
      simp
    refine Prod.ext ?_ ?_
    · show D (Dχ (c • q.1), 0, 0) - _ = c • (D (Dχ q.1, 0, 0) - _)
      rw [e, map_smul, smul_sub]
      congr 1
      cases z
      · simp
      · ext t i
        show (c * q.2 t) * o t i = c * (q.2 t * o t i)
        ring
    · show radLin_st z h (c • q.1) + _ = c • (radLin_st z h q.1 + _)
      rw [map_smul, smul_add]
      congr 1
      cases z <;> simp

omit [Fintype T] [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: `auxLin` is injective if `D (Dχ u, 0, 0) ∈ Rad(o)` only for `u ∈ Rad(h)`. -/
private theorem injective_auxLin_st {r w : Type} [Fintype r] [Fintype w] {z : Bool}
    {h o : Matrix T d ℝ} (hh : ∀ t, h t ≠ 0) (ho : ∀ t, o t ≠ 0)
    {Dχ : Matrix T d ℝ →L[ℝ] Matrix T d ℝ}
    {D : (Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ) →L[ℝ] Matrix T d ℝ}
    (hD : ∀ u, Rad0 z o (D (Dχ u, 0, 0)) → Rad0 z h u) :
    Function.Injective (auxLin_st z h o Dχ D) := by
  refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun q hq => ?_)
  obtain ⟨u, α⟩ := q
  have h1 : D (Dχ u, 0, 0) - (if z then sc_st α o else 0) = 0 :=
    congrArg Prod.fst (LinearMap.mem_ker.1 hq)
  have h2 : radLin_st z h u + (if z then 0 else α) = 0 :=
    congrArg Prod.snd (LinearMap.mem_ker.1 hq)
  have h1' := sub_eq_zero.1 h1
  have hrad : radLin_st z h u = 0 := by
    cases z
    · rfl
    · exact (add_zero _).symm.trans h2
  have hu : u = 0 := by
    refine eq_zero_of_rad0_st hh (hD u ?_) hrad
    rw [h1']
    cases z
    · exact fun t => ⟨0, (zero_smul ℝ (o t)).symm, fun _ => rfl⟩
    · exact fun t => ⟨α t, rfl, fun h0 => by cases h0⟩
  subst hu
  refine Prod.ext rfl ?_
  show α = 0
  cases z
  · rw [map_zero, zero_add] at h2
    exact h2
  · have e : ((Dχ 0, 0, 0) : Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ) = 0 := by
      rw [map_zero]; rfl
    rw [e, map_zero] at h1'
    funext t
    have h3 : (0 : d → ℝ) = α t • o t := congrFun h1' t
    exact (smul_eq_zero.1 h3.symm).resolve_right (ho t)

omit [Fintype T] in
/-- Helper: `goodLin` is injective if `auxLin` is and `o` is in the good set. -/
private theorem injective_goodLin_st {A : Arch T d L} {z : Bool} {θ : Params A dIn dOut}
    {k : Fin L} {h o : Matrix T d ℝ} {Dχ : Matrix T d ℝ →L[ℝ] Matrix T d ℝ}
    {D : (Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) →L[ℝ] Matrix T d ℝ}
    (ho : o ∈ goodSet_st A z θ k.succ) (hD : Function.Injective (auxLin_st z h o Dχ D)) :
    Function.Injective (goodLin_st A z θ k h o Dχ D) := by
  refine LinearMap.ker_eq_bot.1 ((Submodule.eq_bot_iff _).2 fun u hu => ?_)
  have h1 : dJ_st A θ k.succ o 0 (D (Dχ u, 0, 0)) = 0 := congrArg Prod.fst (LinearMap.mem_ker.1 hu)
  have h2 : radLin_st z h u = 0 := congrArg Prod.snd (LinearMap.mem_ker.1 hu)
  choose α hα hα0 using ho.2 _ h1
  have h3 : auxLin_st z h o Dχ D (u, α) = 0 := by
    refine Prod.ext ?_ ?_
    · show D (Dχ u, 0, 0) - (if z then sc_st α o else 0) = 0
      rw [sub_eq_zero]
      cases z
      · ext t i
        have e := congrFun (hα t) i
        rw [hα0 t rfl, zero_smul] at e
        exact e
      · ext t i
        exact congrFun (hα t) i
    · show radLin_st z h u + (if z then 0 else α) = 0
      rw [h2, zero_add]
      cases z
      · exact funext fun t => hα0 t rfl
      · rfl
  exact congrArg Prod.fst (hD (h3.trans (map_zero _).symm))

omit [Fintype dIn] [Fintype dOut] [DecidableEq d] in
/-- Helper: `auxLin` is analytic along analytic maps. -/
private theorem analyticAt_auxLin_st {r w : Type} [Fintype r] [Fintype w] {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (z : Bool) {H o : X → Matrix T d ℝ}
    {Dχ : X → Matrix T d ℝ →L[ℝ] Matrix T d ℝ}
    {D : X → (Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ) →L[ℝ] Matrix T d ℝ}
    (q : Matrix T d ℝ × (T → ℝ)) {x : X} (hH : AnalyticAt ℝ H x) (ho : AnalyticAt ℝ o x)
    (hD : AnalyticAt ℝ (fun y => D y (Dχ y q.1, 0, 0)) x) :
    AnalyticAt ℝ (fun y => auxLin_st z (H y) (o y) (Dχ y) (D y) q) x := by
  have h3 : AnalyticAt ℝ (fun y => radLin_st z q.1 (H y)) x :=
    ((LinearMap.toContinuousLinearMap (radLin_st z q.1)).analyticAt _).comp hH
  cases z
  · -- the case (n)
    have e : (fun y => auxLin_st false (H y) (o y) (Dχ y) (D y) q)
        = fun y => (D y (Dχ y q.1, 0, 0) - 0, radLin_st false q.1 (H y) + q.2) := by
      funext y
      rw [radLin_comm_st]
      rfl
    rw [e]
    exact (hD.sub analyticAt_const).prod (h3.add analyticAt_const)
  · -- the case (0): `o ↦ (α_t o_t)_t` is linear
    let l : Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ :=
      { toFun := fun h => sc_st q.2 h
        map_add' := fun h h' => by
          ext t i
          exact mul_add _ _ _
        map_smul' := fun c h => by
          ext t i
          exact mul_left_comm _ _ _ }
    have h2 : AnalyticAt ℝ (fun y => l (o y)) x :=
      ((LinearMap.toContinuousLinearMap l).analyticAt _).comp ho
    have e : (fun y => auxLin_st true (H y) (o y) (Dχ y) (D y) q)
        = fun y => (D y (Dχ y q.1, 0, 0) - l (o y), radLin_st true q.1 (H y) + 0) := by
      funext y
      rw [radLin_comm_st]
      rfl
    rw [e]
    exact (hD.sub h2).prod (h3.add analyticAt_const)

/-- Helper: some output of the block lies in the good set, if this set is dense in `O`, and the
outputs lie in `O` and contain an open set up to admissible factors of the rows. -/
private theorem exists_out_mem_goodSet_st {A : Arch T d L} {z : Bool} (hχ : A.χ = chi0 z)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (k : Fin L)
    {O : Set (Matrix T d ℝ)} (hOd : O ⊆ closure (goodSet_st A z θ k.succ))
    {Y : Type*} {B : Set (Matrix T d ℝ)} {W : Set Y} {out : Matrix T d ℝ × Y → Matrix T d ℝ}
    (hout : ∀ h ∈ B, ∀ y ∈ W, out (chi0 z h, y) ∈ O)
    (hopen : (interior {h' : Matrix T d ℝ | ∃ c : T → ℝ, (∀ t, 0 < c t) ∧ (z = false → c = 1) ∧
      ∃ h ∈ B, ∃ y ∈ W, h' = Matrix.of fun t => c t • out (chi0 z h, y) t}).Nonempty) :
    ∃ x ∈ B ×ˢ W, out (chi0 z x.1, x.2) ∈ goodSet_st A z θ k.succ := by
  obtain ⟨h₀, hh₀⟩ := hopen
  obtain ⟨c, hc0, hc1, h, hh, y, hy, e₀⟩ := interior_subset hh₀
  have hcl : h₀ ∈ closure (goodSet_st A z θ k.succ) := by
    rw [e₀]
    show sc_st c (out (chi0 z h, y)) ∈ _
    have hcont : Continuous fun h : Matrix T d ℝ => sc_st c h := by
      refine continuous_pi fun t => continuous_pi fun i => ?_
      exact continuous_const.mul ((continuous_apply i).comp (continuous_apply t))
    exact map_mem_closure (f := fun h => sc_st c h) hcont (hOd (hout h hh y hy)) fun g hg =>
      goodSet_sc_st hχ hf θ k.succ hg ⟨hc0, hc1⟩
  obtain ⟨g, hg1, hg2⟩ := mem_closure_iff.1 hcl _ isOpen_interior hh₀
  obtain ⟨c', hc0', hc1', h', hh', y', hy', rfl⟩ := interior_subset hg1
  have hc' : Adm_st z c' := ⟨hc0', hc1'⟩
  obtain ⟨hi, hinv⟩ := hc'.inv (d := d)
  refine ⟨(h', y'), ⟨hh', hy'⟩, ?_⟩
  have h1 := goodSet_sc_st hχ hf θ k.succ hg2 hi
  have h2 := (hinv (out (chi0 z h', y'))).2
  exact h2 ▸ h1

/-- Helper: `goodLin` is injective at some point `x` of a connected open set, if at one point `o`
is in the good set and at another point `auxLin` is injective. -/
private theorem exists_injective_goodLin_st {A : Arch T d L} {z : Bool} (hχ : A.χ = chi0 z)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (k : Fin L) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U)
    {H o : X → Matrix T d ℝ} {Dχ : X → Matrix T d ℝ →L[ℝ] Matrix T d ℝ}
    {D : X → (Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) →L[ℝ] Matrix T d ℝ}
    (hon : ∀ x ∈ U, NonzeroFrom A θ k.succ (o x)) (hH : ∀ x ∈ U, AnalyticAt ℝ H x)
    (ho : ∀ x ∈ U, AnalyticAt ℝ o x)
    (hD : ∀ u, ∀ x ∈ U, AnalyticAt ℝ (fun y => D y (Dχ y u, 0, 0)) x)
    {x₃ : X} (hx₃ : x₃ ∈ U) (hg₃ : o x₃ ∈ goodSet_st A z θ k.succ) {x₂ : X} (hx₂ : x₂ ∈ U)
    (hinj : Function.Injective (auxLin_st z (H x₂) (o x₂) (Dχ x₂) (D x₂))) :
    ∃ x ∈ U, Function.Injective (goodLin_st A z θ k (H x) (o x) (Dχ x) (D x)) := by
  obtain ⟨V₁, -, -, -, hV₁, hmeet⟩ := exists_open_injective_st hU hUc
    (J := fun x => kerLin_st A z θ k.succ (o x))
    (fun w x hx => analyticAt_kerLin_st hχ hf θ k.succ (hon x hx) (ho x hx) w) hx₃
    ((mem_goodSet_iff_st hχ hf θ k.succ (hon x₃ hx₃)).1 hg₃)
  obtain ⟨V₂, hV₂o, hx₂V, hV₂D, hV₂, -⟩ := exists_open_injective_st hU hUc
    (J := fun x => auxLin_st z (H x) (o x) (Dχ x) (D x))
    (fun w x hx => analyticAt_auxLin_st z w (hH x hx) (ho x hx) (hD w.1 x hx)) hx₂ hinj
  obtain ⟨x, hx1, hx2⟩ := hmeet V₂ hV₂o ⟨_, hx₂V, hx₂⟩
  have hx := hV₂D hx1
  exact ⟨x, hx, injective_goodLin_st
    ((mem_goodSet_iff_st hχ hf θ k.succ (hon x hx)).2 (hV₁ x hx2)) (hV₂ x hx1)⟩

/-- **Helper: the step,** with the data of the block as separate hypotheses. -/
private theorem step_core_st {A : Arch T d L} {z : Bool} (hχ : A.χ = chi0 z)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) {θ : Params A dIn dOut} {k : Fin L} {v' : d → ℝ}
    {r N : ℕ} (hr : Module.finrank ℝ (FlatAt A θ k.succ (rowsEq T v')) ≤ r)
    {O : Set (Matrix T d ℝ)} (hOo : IsOpen O) (hOc : IsPreconnected O) (hvO : rowsEq T v' ∈ O)
    (hO : ∀ h ∈ O, NonzeroFrom A θ k.succ h) (hOd : O ⊆ closure (goodSet_st A z θ k.succ))
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {v : d → ℝ} {B : Set (Matrix T d ℝ)}
    (hBo : IsOpen B) (hBc : IsPreconnected B) (hvB : rowsEq T v ∈ B)
    (hB0 : ∀ h ∈ B, ∀ t, h t ≠ 0) {W : Set Y} (hWo : IsOpen W) (hWc : IsPreconnected W)
    {R : ℝ → Matrix d (A.r k) ℝ} {V : ℝ → Matrix (A.w k) d ℝ} {wf : ℝ → Matrix T d ℝ → Y}
    (hfree : FreeFamily B W wf) {out : Matrix T d ℝ × Y → Matrix T d ℝ}
    (houta : AnalyticOnNhd ℝ out Set.univ) {S : Finset ℤ}
    {dot : ℤ → Matrix T d ℝ × Y →
      (Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) →L[ℝ] Matrix T d ℝ}
    (hdota : ∀ a ∈ S, ∀ q, AnalyticOnNhd ℝ (fun p => dot a p q) Set.univ)
    (hout_eq : ∀ᶠ lam : ℝ in atTop, ∀ h ∈ B,
      A.f k (chi0 z h * R lam) * V lam = out (chi0 z h, wf lam h))
    (hdot_eq : ∀ᶠ lam : ℝ in atTop, ∀ h ∈ B,
      fderiv ℝ (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
          A.f k (q.1 * q.2.1) * q.2.2) (chi0 z h, R lam, V lam)
        = ∑ a ∈ S, lam ^ a • dot a (chi0 z h, wf lam h))
    (hout : ∀ h ∈ B, ∀ y ∈ W, out (chi0 z h, y) ∈ O)
    (hopen : (interior {h' : Matrix T d ℝ | ∃ c : T → ℝ, (∀ t, 0 < c t) ∧ (z = false → c = 1) ∧
      ∃ h ∈ B, ∃ y ∈ W, h' = Matrix.of fun t => c t • out (chi0 z h, y) t}).Nonempty)
    {lam₂ : ℝ} (hlam₂ : 0 < lam₂) {h₂ : Matrix T d ℝ} (hh₂ : h₂ ∈ B) {y₂ : Y} (hy₂ : y₂ ∈ W)
    (hinj : ∀ u : Matrix T d ℝ, Rad0 z (out (chi0 z h₂, y₂))
      ((∑ a ∈ S, lam₂ ^ a • dot a (chi0 z h₂, y₂)) (fderiv ℝ (chi0 z) h₂ u, 0, 0)) →
        Rad0 z h₂ u)
    {lam₁ : ℝ} (hlam₁ : 0 < lam₁)
    (hcount : FreeCount z B W out (fun p q => (∑ a ∈ S, lam₁ ^ a • dot a p) q) O N) :
    ∃ (R : Matrix d (A.r k) ℝ) (V : Matrix (A.w k) d ℝ),
      GoodAt A z (θ.setBlock k R V) k.castSucc v (r + N) := by
  classical
  -- the maps of `x = (h, w)`: the arguments of `out`, `out` itself, the derivative of `chi0 z`
  have hBW : IsOpen (B ×ˢ W) := hBo.prod hWo
  have hBWc : IsPreconnected (B ×ˢ W) := hBc.prod hWc
  have hχa : ∀ x ∈ B ×ˢ W, AnalyticAt ℝ (fun x : Matrix T d ℝ × Y => (chi0 z x.1, x.2)) x :=
    fun x hx => by
      have hc := (analyticAt_chi0_st z x.1 (hB0 _ hx.1)).comp (analyticAt_fst (𝕜 := ℝ) (p := x))
      exact AnalyticAt.prod hc analyticAt_snd
  have hoa : ∀ x ∈ B ×ˢ W, AnalyticAt ℝ (fun x : Matrix T d ℝ × Y => out (chi0 z x.1, x.2)) x :=
    fun x hx => (houta _ (Set.mem_univ _)).comp (hχa x hx)
  have hon : ∀ x ∈ B ×ˢ W, NonzeroFrom A θ k.succ (out (chi0 z x.1, x.2)) :=
    fun x hx => hO _ (hout _ hx.1 _ hx.2)
  have hDχ : ∀ {b : Matrix T d ℝ × Y → Matrix T d ℝ}, ∀ x ∈ B ×ˢ W, AnalyticAt ℝ b x →
      AnalyticAt ℝ (fun x : Matrix T d ℝ × Y => fderiv ℝ (chi0 z) x.1 (b x)) x :=
    fun x hx hb => analyticAt_fderiv_apply_st (analyticAt_chi0_st z x.1 (hB0 _ hx.1))
      analyticAt_fst hb
  have hdq : ∀ a ∈ S, ∀ {q : Matrix T d ℝ × Y →
      Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ}, ∀ x ∈ B ×ˢ W, AnalyticAt ℝ q x →
      AnalyticAt ℝ (fun x => dot a (chi0 z x.1, x.2) (q x)) x := fun a ha q x hx hq =>
    analyticAt_clm_apply_st (fun q => hdota a ha q _ (Set.mem_univ _)) (hχa x hx) hq
  -- the coefficients `Φ_a` of the left side of the note's (1), on the directions of the later
  -- blocks
  let Φ : ℤ → Matrix T d ℝ × Y → laterDir_st A dIn dOut k.castSucc →ₗ[ℝ] Matrix T dOut ℝ :=
    fun a x => coefLin_st A θ k x.1 (out (chi0 z x.1, x.2))
      (fderiv ℝ (chi0 z) x.1) (decide (a = 0)) (decide (a ∈ S)) (dot a (chi0 z x.1, x.2))
  have hΦ : ∀ a ∈ insert 0 S, ∀ p, AnalyticOnNhd ℝ (fun x => Φ a x p) (B ×ˢ W) :=
      fun a _ p x hx => by
    refine analyticAt_dJ_st hχ hf θ k.succ (hon x hx) (hoa x hx) analyticAt_const ?_
    by_cases ha : a ∈ S
    · simp only [ha, decide_true, ite_true]
      refine hdq a ha x hx (AnalyticAt.prod (hDχ x hx ?_) analyticAt_const)
      exact analyticAt_matrix_mul_st analyticAt_fst analyticAt_const
    · simp only [ha, decide_false, Bool.false_eq_true, ite_false]
      exact analyticAt_const
  -- their sum is the left side of the note's (1)
  have hΦs : ∀ (lam : ℝ) (x : Matrix T d ℝ × Y) (p : laterDir_st A dIn dOut k.castSucc),
      (∑ a ∈ insert 0 S, lam ^ a • Φ a x) p
        = dJ_st A θ k.succ (out (chi0 z x.1, x.2)) p.1.2
          ((∑ a ∈ S, lam ^ a • dot a (chi0 z x.1, x.2))
            (fderiv ℝ (chi0 z) x.1 (x.1 * p.1.1), p.1.2.read k, p.1.2.write k)) := by
    intro lam x p
    rw [LinearMap.sum_apply]
    refine (dJ_sum_st A θ k.succ (out (chi0 z x.1, x.2)) (insert 0 S) (fun a => lam ^ a)
      (fun a => if decide (a = 0) then p.1.2 else 0)
      (fun a => if decide (a ∈ S) then dot a (chi0 z x.1, x.2)
        (fderiv ℝ (chi0 z) x.1 (x.1 * p.1.1), p.1.2.read k, p.1.2.write k) else 0)).trans ?_
    congr 1
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_insert_self 0 S) fun a _ ha => by
        simp only [ha, decide_false, Bool.false_eq_true, ite_false, smul_zero]]
      simp only [decide_true, ite_true, zpow_zero, one_smul]
    · rw [sum_smul_clm_apply_st]
      rw [← Finset.sum_subset (Finset.subset_insert 0 S) fun a _ ha => by
        simp only [ha, decide_false, Bool.false_eq_true, ite_false, smul_zero]]
      exact Finset.sum_congr rfl fun a ha => by simp only [ha, decide_true, ite_true]
  -- the common kernel with free variables
  have hker : Module.finrank ℝ (⨅ p : (B ×ˢ W : Set (Matrix T d ℝ × Y)),
      LinearMap.ker (∑ a ∈ insert 0 S, lam₁ ^ a • Φ a p) :
        Submodule ℝ (laterDir_st A dIn dOut k.castSucc)) ≤ r + N := by
    rw [← Submodule.finrank_map_subtype_eq]
    refine finrank_le_of_freeCount_st hχ hf θ k hr hB0 hOo hOc hvO hO hOd hout hopen hcount _ ?_
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨p.2.1, p.2.2, fun h hh y hy => ?_⟩
    have e : (∑ a ∈ insert 0 S, lam₁ ^ a • Φ a (h, y)) p = 0 :=
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hp ⟨(h, y), hh, hy⟩)
    rw [hΦs] at e
    exact e
  -- goodness (b) with free variables: `M(λ, x)` is injective at `λ₂` and some `x₄`
  let M : ℝ → Matrix T d ℝ × Y → Matrix T d ℝ →ₗ[ℝ] Matrix T dOut ℝ × (T → ℝ) := fun lam x =>
    goodLin_st A z θ k x.1 (out (chi0 z x.1, x.2)) (fderiv ℝ (chi0 z) x.1)
      (∑ a ∈ S, lam ^ a • dot a (chi0 z x.1, x.2))
  obtain ⟨x₄, hx₄, hM₄⟩ : ∃ x ∈ B ×ˢ W, Function.Injective (M lam₂ x) := by
    -- some output lies in the good set, as this set is dense in `O`
    obtain ⟨x₃, hx₃, hg₃⟩ := exists_out_mem_goodSet_st hχ hf θ k hOd hout hopen
    have hx₂ : (h₂, y₂) ∈ B ×ˢ W := ⟨hh₂, hy₂⟩
    have haux := injective_auxLin_st (hB0 _ hh₂) (hon _ hx₂).rows_st hinj
    have hDa : ∀ u, ∀ x ∈ B ×ˢ W, AnalyticAt ℝ (fun x : Matrix T d ℝ × Y =>
        (∑ a ∈ S, lam₂ ^ a • dot a (chi0 z x.1, x.2)) (fderiv ℝ (chi0 z) x.1 u, 0, 0)) x := by
      intro u x hx
      simp only [sum_smul_clm_apply_st]
      exact Finset.analyticAt_fun_sum _ fun a ha => analyticAt_const.fun_smul
        (hdq a ha x hx (AnalyticAt.prod (hDχ x hx analyticAt_const) analyticAt_const))
    exact exists_injective_goodLin_st hχ hf θ k hBW hBWc hon (fun x _ => analyticAt_fst) hoa hDa
      hx₃ hg₃ hx₂ haux
  -- with a left inverse `Q`, the determinant of `Q ∘ M(λ, x)`: the second expression
  obtain ⟨Q, hQ⟩ := (M lam₂ x₄).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hM₄)
  let b := Module.finBasis ℝ (Matrix T d ℝ)
  have hdetL : IsLaurent_st (B ×ˢ W) fun lam x => (LinearMap.toMatrix b b (Q ∘ₗ M lam x)).det := by
    refine isLaurent_det_st fun i j => ?_
    -- the entry is a Laurent polynomial plus a term without `λ`
    let l := LinearMap.toContinuousLinearMap (b.coord i ∘ₗ Q)
    have h1 : IsLaurent_st (B ×ˢ W) fun lam x => ∑ a ∈ S, lam ^ a * l
        (dJ_st A θ k.succ (out (chi0 z x.1, x.2)) 0
          (dot a (chi0 z x.1, x.2) (fderiv ℝ (chi0 z) x.1 (b j), 0, 0)), 0) := by
      refine ⟨S, _, fun a ha x hx => ?_, fun _ _ _ _ => rfl⟩
      exact (l.analyticAt _).comp (AnalyticAt.prod (analyticAt_dJ_st hχ hf θ k.succ (hon x hx)
        (hoa x hx) analyticAt_const (hdq a ha x hx
          (AnalyticAt.prod (hDχ x hx analyticAt_const) analyticAt_const))) analyticAt_const)
    have h2 : IsLaurent_st (B ×ˢ W) fun (_ : ℝ) x => l (0, radLin_st z (b j) x.1) := by
      refine ⟨{0}, fun _ x => l (0, radLin_st z (b j) x.1), fun a _ x _ => ?_, fun _ _ _ _ => by
        simp only [Finset.sum_singleton, zpow_zero, one_mul]⟩
      exact (l.analyticAt _).comp (AnalyticAt.prod analyticAt_const
        (((LinearMap.toContinuousLinearMap (radLin_st z (b j))).analyticAt _).comp analyticAt_fst))
    obtain ⟨S₀, ψ, hψ, eψ⟩ := h1.add h2
    refine ⟨S₀, ψ, hψ, fun lam hl x hx => ?_⟩
    rw [← eψ lam hl x hx]
    beta_reduce
    rw [LinearMap.toMatrix_apply]
    show l (M lam x (b j)) = _
    have e1 : M lam x (b j) = (∑ a ∈ S, lam ^ a • ((dJ_st A θ k.succ (out (chi0 z x.1, x.2)) 0
          (dot a (chi0 z x.1, x.2) (fderiv ℝ (chi0 z) x.1 (b j), 0, 0)), 0) :
            Matrix T dOut ℝ × (T → ℝ))) + (0, radLin_st z (b j) x.1) := by
      refine Prod.ext ?_ ?_
      · show dJ_st A θ k.succ _ 0 ((∑ a ∈ S, lam ^ a • dot a (chi0 z x.1, x.2)) _) = _
        rw [Prod.fst_add, Prod.fst_sum]
        have e2 := dJ_sum_st A θ k.succ (out (chi0 z x.1, x.2)) S (fun a => lam ^ a)
          (fun _ => 0) fun a => dot a (chi0 z x.1, x.2) (fderiv ℝ (chi0 z) x.1 (b j), 0, 0)
        simp only [smul_zero, Finset.sum_const_zero] at e2
        refine (congrArg (dJ_st A θ k.succ (out (chi0 z x.1, x.2)) 0)
          (sum_smul_clm_apply_st S (fun a => lam ^ a) _ _)).trans (e2.symm.trans ?_)
        exact (add_zero _).symm
      · show radLin_st z x.1 (b j) = _
        rw [radLin_comm_st, Prod.snd_add, Prod.snd_sum]
        simp only [Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add]
    rw [e1, map_add, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
  obtain ⟨S', g, hg, eg⟩ := hdetL
  have hg₂ : ∑ a ∈ S', lam₂ ^ a * g a x₄ ≠ 0 := by
    rw [← eg lam₂ hlam₂ x₄ hx₄]
    beta_reduce
    rw [hQ, LinearMap.toMatrix_id, Matrix.det_one]
    exact one_ne_zero
  -- the lemma "Dimension": one large `λ` for (b) and (c)
  have hfreq := freeFamily_finrank_st hfree (insert 0 S) Φ hΦ (r + N) lam₁ hlam₁ hker S' g hg
    lam₂ hlam₂ x₄ hx₄ hg₂
  obtain ⟨lam, ⟨hfin, h₅, hh₅, hne₅⟩, eout, edot, hwf, hlam⟩ := (hfreq.and_eventually
    (hout_eq.and (hdot_eq.and (hfree.mem.and (eventually_gt_atTop 0))))).exists
  refine ⟨R lam, V lam, ?_⟩
  obtain ⟨eR, eV⟩ := setBlock_self_st θ k (R lam) (V lam)
  -- (a), at all `h ∈ B`
  have hNZ : ∀ h ∈ B, NonzeroFrom A (θ.setBlock k (R lam) (V lam)) k.castSucc h := by
    intro h hh
    rw [nonzeroFrom_castSucc, eR, eV, hχ, eout h hh]
    exact ⟨hB0 h hh, (nonzeroFrom_congr_st A θ _ k.succ _
      (fun ℓ hℓ => (setBlock_read_of_ne_st θ k _ _ (ne_of_succ_le_st hℓ)).1)
      (fun ℓ hℓ => (setBlock_read_of_ne_st θ k _ _ (ne_of_succ_le_st hℓ)).2)).2
      (hO _ (hout h hh _ (hwf h hh)))⟩
  -- the chain rule, with the free variables at `w_λ(h)`
  have hchain : ∀ h ∈ B, ∀ (η : Params A dIn dOut) (u : Matrix T d ℝ),
      dJ_st A (θ.setBlock k (R lam) (V lam)) k.castSucc h η u
        = dJ_st A θ k.succ (out (chi0 z h, wf lam h)) η
          ((∑ a ∈ S, lam ^ a • dot a (chi0 z h, wf lam h))
            (fderiv ℝ (chi0 z) h u, η.read k, η.write k)) := by
    intro h hh η u
    have hη : η.setBlock k (η.read k) (η.write k) = η := by
      refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl
      · show Function.update η.read k (η.read k) ℓ = _
        rw [Function.update_eq_self]
      · show Function.update η.write k (η.write k) ℓ = _
        rw [Function.update_eq_self]
    have e1 := dJ_castSucc_st hχ hf _ k (hNZ h hh) η u
    rw [eR, eV, eout h hh, edot h hh] at e1
    have e2 := dJ_setBlock_st hχ hf θ k (R lam) (η.read k) (V lam) (η.write k)
      (hO _ (hout h hh _ (hwf h hh))) η
      ((∑ a ∈ S, lam ^ a • dot a (chi0 z h, wf lam h))
        (fderiv ℝ (chi0 z) h u, η.read k, η.write k))
    rw [hη] at e2
    exact e1.trans e2
  refine ⟨hNZ _ hvB, fun hnot => ?_, ?_⟩
  · -- (b): the good set contains `h₅ ∈ B`, so it is dense in `B`
    have hM₅ : Function.Injective (M lam (h₅, wf lam h₅)) := by
      have hdet : LinearMap.det (Q ∘ₗ M lam (h₅, wf lam h₅)) ≠ 0 := by
        rw [← LinearMap.det_toMatrix b]
        have e1 := eg lam hlam (h₅, wf lam h₅) ⟨hh₅, hwf h₅ hh₅⟩
        exact fun h0 => hne₅ (e1.symm.trans h0)
      have h1 := ((Module.End.isUnit_iff _).1
        ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))).1
      rw [LinearMap.coe_comp] at h1
      exact h1.of_comp
    have hg₅ : h₅ ∈ goodSet_st A z (θ.setBlock k (R lam) (V lam)) k.castSucc := by
      refine (mem_goodSet_iff_st hχ hf _ k.castSucc (hNZ h₅ hh₅)).2 fun u u' huu => hM₅ ?_
      have e1 : ∀ u, M lam (h₅, wf lam h₅) u
          = kerLin_st A z (θ.setBlock k (R lam) (V lam)) k.castSucc h₅ u := fun u =>
        Prod.ext (hchain h₅ hh₅ 0 u).symm rfl
      rw [e1, e1]
      exact huu
    obtain ⟨V', -, -, hVB, hVg, hmeet⟩ := exists_open_goodSet_st hχ hf _ k.castSucc hBo hBc hNZ
      hh₅ hg₅
    obtain ⟨o, ho, hoo, hvo⟩ := mem_nhds_iff.1 hnot
    obtain ⟨h, hh1, hh2⟩ := hmeet o hoo ⟨_, hvo, hvB⟩
    refine ho hh1 fun u hu => (hVg hh2).2 u ?_
    rw [← fderiv_suffix_eq_st hχ hf _ k.castSucc (hNZ h (hVB hh2))]
    exact hu
  · -- (c): a flat direction at `1 v` lies in the common kernel
    refine le_trans ?_ hfin
    rw [← Submodule.finrank_map_subtype_eq]
    refine Submodule.finrank_mono fun p hp => ?_
    refine ⟨⟨p, hp.1, hp.2.1⟩, (Submodule.mem_iInf _).2 fun h => LinearMap.mem_ker.2 ?_, rfl⟩
    have hG : AnalyticOnNhd ℝ (fun h : Matrix T d ℝ =>
        dJ_st A (θ.setBlock k (R lam) (V lam)) k.castSucc h p.2 (h * p.1)) B := fun h hh =>
      analyticAt_dJ_st hχ hf _ k.castSucc (H := fun h => h) (hNZ h hh) analyticAt_id
        analyticAt_const (analyticAt_matrix_mul_st analyticAt_id analyticAt_const)
    have hzero := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero hBc hvB (by
      filter_upwards [hp.2.2, hBo.mem_nhds hvB] with h h1 h2
      rw [flatLHS_eq_st hχ hf _ k.castSucc (hNZ h h2)] at h1
      exact h1) h.2
    exact (hΦs lam (h.1, wf lam h.1) ⟨p, hp.1, hp.2.1⟩).trans
      ((hchain h.1 h.2 p.2 (h.1 * p.1)).symm.trans hzero)

end Helpers

/-- **The step** (the note's proposition): let the blocks be analytic, and let `θ` be good at the
hidden state after block `k` with the number `r`, at the row `v'`. If block `k` has `BlockData` with
the number `N` for all neighbourhoods `O` of `1 v'`, then it can be given weights with which `θ` is
good at the hidden state before the block with the number `r + N`, at some row. -/
theorem GoodAt.exists_setBlock [DecidableEq d] [Nonempty T] {A : Arch T d L} {z : Bool}
    (hχ : A.χ = chi0 z) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    {θ : Params A dIn dOut} {k : Fin L} {v' : d → ℝ} {r N : ℕ} (h : GoodAt A z θ k.succ v' r)
    (hdata : ∀ O ∈ 𝓝 (rowsEq T v'), Nonempty (BlockData A k z N O)) :
    ∃ (R : Matrix d (A.r k) ℝ) (V : Matrix (A.w k) d ℝ) (v : d → ℝ),
      GoodAt A z (θ.setBlock k R V) k.castSucc v (r + N) := by
  -- a ball `O` around `1 v'` on which no later hidden state has a zero row
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_nonzeroFrom_st hχ hf θ k.succ) _ h.nonzero
  have hOc := (convex_ball (rowsEq T v') ε).isPreconnected
  have hO : ∀ h' ∈ Metric.ball (rowsEq T v') ε, NonzeroFrom A θ k.succ h' := fun h' hh => hball hh
  -- the good set is dense in `O`, by goodness (b) after the block
  have hOd : Metric.ball (rowsEq T v') ε ⊆ closure (goodSet_st A z θ k.succ) := by
    obtain ⟨h₁, hk₁, hh₁⟩ :=
      (h.deriv.and_eventually (Metric.ball_mem_nhds (rowsEq T v') hε)).exists
    obtain ⟨V, -, -, -, hVg, hmeet⟩ := exists_open_goodSet_st hχ hf θ k.succ Metric.isOpen_ball
      hOc hO hh₁ ⟨hO _ hh₁, fun u hu =>
        hk₁ u ((fderiv_suffix_eq_st hχ hf θ k.succ (hO _ hh₁) u).trans hu)⟩
    intro x hx
    refine mem_closure_iff.2 fun o ho hxo => ?_
    obtain ⟨y, hy1, hy2⟩ := hmeet o ho ⟨x, hxo, hx⟩
    exact ⟨y, hy1, hVg hy2⟩
  obtain ⟨D⟩ := hdata _ (Metric.ball_mem_nhds (rowsEq T v') hε)
  let _ := D.normedY
  let _ := D.spaceY
  obtain ⟨lam₂, hlam₂, h₂, hh₂, y₂, hy₂, hinj⟩ := D.injective
  obtain ⟨lam₁, hlam₁, hcount⟩ := D.count
  obtain ⟨R, V, hg⟩ := step_core_st hχ hf h.finrank_le Metric.isOpen_ball hOc
    (Metric.mem_ball_self hε) hO hOd D.isOpen_B D.isPreconnected_B D.mem_B D.ne_zero_B D.isOpen_W
    D.isPreconnected_W D.isFree D.analytic_out D.analytic_dot D.out_eq D.dot_eq D.out_mem
    D.out_open hlam₂ hh₂ hy₂ hinj hlam₁ hcount
  exact ⟨R, V, D.v, hg⟩

/-- **All blocks, one after the other:** if every block has `BlockData` with the numbers
`g + s_ℓ` around every `1 v'`, `v' ≠ 0`, then some `θ` is good at `0` with the number
`(L + 1) g + ∑ s_ℓ`. -/
theorem exists_goodAt_zero [DecidableEq d] [Nonempty T] (A : Arch T d L) (z : Bool)
    (hχ : A.χ = chi0 z) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (s : Fin L → ℕ)
    (hdata : ∀ (k : Fin L) (v' : d → ℝ), v' ≠ 0 → ∀ O ∈ 𝓝 (rowsEq T v'),
      Nonempty (BlockData A k z (symDim z d + s k) O)) :
    ∃ (θ : Params A dIn dOut) (v : d → ℝ),
      GoodAt A z θ 0 v ((L + 1) * symDim z d + ∑ ℓ, s ℓ) := by
  classical
  -- at every hidden state: weights that are good there, with the number for the later blocks
  have key : ∀ j : Fin (L + 1), ∃ (θ : Params A dIn dOut) (v : d → ℝ) (n : ℕ),
      GoodAt A z θ j v n ∧
        n + (j : ℕ) * symDim z d + ∑ ℓ : Fin L, (if ℓ.castSucc < j then s ℓ else 0)
          = (L + 1) * symDim z d + ∑ ℓ, s ℓ := by
    intro j
    induction j using Fin.reverseInduction with
    | last =>
      -- a readout of rank `d`, and any row `v ≠ 0`
      obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hdOut
      obtain ⟨θ, hD⟩ : ∃ θ : Params A dIn dOut, θ.D.rank = Fintype.card d := by
        refine ⟨⟨0, fun _ => 0, fun _ => 0, Matrix.of fun i o => if o = ι i then 1 else 0⟩, ?_⟩
        refine Matrix.mulVec_surjective_iff_rank_eq_card.1
          (Matrix.mulVec_surjective_iff_exists_right_inverse.2
            ⟨Matrix.of fun o i => if o = ι i then 1 else 0, ?_⟩)
        ext i i'
        show ∑ o, (if o = ι i then (1 : ℝ) else 0) * (if o = ι i' then 1 else 0) = _
        rw [Finset.sum_eq_single_of_mem (ι i) (Finset.mem_univ _) fun o _ ho => by
          simp only [ho, ite_false, zero_mul]]
        simp only [ite_true, one_mul, ι.apply_eq_iff_eq, Matrix.one_apply]
      obtain ⟨i₀⟩ : Nonempty d := Fintype.card_pos_iff.1 (by omega)
      refine ⟨θ, fun _ => 1, symDim z d,
        goodAt_last A z hχ θ hD hd _ fun h0 => one_ne_zero (congrFun h0 i₀), ?_⟩
      simp only [Fin.castSucc_lt_last, ite_true, Fin.val_last]
      ring
    | cast k ih =>
      obtain ⟨θ, v', n, hgood, hn⟩ := ih
      obtain ⟨t₀⟩ := ‹Nonempty T›
      have hv' : v' ≠ 0 := hgood.nonzero.rows_st t₀
      obtain ⟨R, V, v, hg⟩ := hgood.exists_setBlock hχ hf hd (hdata k v' hv')
      refine ⟨_, v, _, hg, ?_⟩
      -- the sum over the blocks before `h_{k+1}` has one more term, `s k`
      have hsum : ∑ ℓ : Fin L, (if ℓ.castSucc < k.succ then s ℓ else 0)
          = s k + ∑ ℓ : Fin L, (if ℓ.castSucc < k.castSucc then s ℓ else 0) := by
        have e : ∀ ℓ : Fin L, (if ℓ.castSucc < k.succ then s ℓ else 0)
            = (if ℓ = k then s ℓ else 0) + (if ℓ.castSucc < k.castSucc then s ℓ else 0) := by
          intro ℓ
          rcases lt_trichotomy ℓ k with h | h | h
          · have h1 : ℓ.castSucc < k.succ := (Fin.castSucc_lt_castSucc_iff.2 h).trans
              (Fin.castSucc_lt_succ)
            simp only [h1, h.ne, Fin.castSucc_lt_castSucc_iff.2 h, ite_true, ite_false, zero_add]
          · subst h
            simp only [Fin.castSucc_lt_succ, lt_irrefl, ite_true, ite_false, add_zero]
          · have h1 : ¬ℓ.castSucc < k.succ := by
              rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
              have := Fin.lt_def.1 h
              omega
            have h2 : ¬ℓ.castSucc < k.castSucc := fun h0 =>
              absurd (Fin.castSucc_lt_castSucc_iff.1 h0) h.not_gt
            simp only [h1, h.ne', h2, ite_false, zero_add]
        rw [Finset.sum_congr rfl fun ℓ _ => e ℓ, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ite_true]
      rw [hsum, Fin.val_succ] at hn
      rw [Fin.val_castSucc, ← hn]
      ring
  obtain ⟨θ, v, n, hg, hn⟩ := key 0
  have e : n = (L + 1) * symDim z d + ∑ ℓ, s ℓ := by
    rw [← hn]
    simp
  exact ⟨θ, v, e ▸ hg⟩

end Skips
