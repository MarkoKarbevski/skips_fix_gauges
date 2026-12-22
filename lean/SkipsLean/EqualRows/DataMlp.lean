import SkipsLean.EqualRows.CountMlp
import SkipsLean.EqualRows.FreeUnits
import SkipsLean.OneBlock.Common
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-!
# The data of the step for an MLP block

The note's "Proof of the step", for `tanh`, GELU, SwiGLU and GeGLU blocks with at least `d` hidden
units.
-/

namespace Skips

open Matrix Filter
open scoped Matrix.Norms.Elementwise Topology

universe u

/-! ### Analytic matrix-valued maps -/

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n p : Type*} [Fintype m]
  [Fintype n] [Fintype p] {s : Set E}

/-- Helper: the product of two analytic matrix-valued maps is analytic. -/
theorem analyticOnNhd_mul_b7 {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ}
    (hf : AnalyticOnNhd ℝ f s) (hg : AnalyticOnNhd ℝ g s) :
    AnalyticOnNhd ℝ (fun y => f y * g y) s := by
  let B : Matrix m n ℝ →ₗ[ℝ] Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
      Matrix.mul_add (fun c a b => Matrix.mul_smul a c b)
  let B' : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap :
        (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ B)
  have hB : (fun y => f y * g y) = fun y => B' (f y) (g y) := rfl
  rw [hB]
  exact fun y hy => (B'.analyticAt_bilinear (f y, g y)).comp₂ (hf y hy) (hg y hy)

/-- Helper: the entrywise product `M ⊙ N`. -/
def had_b7 {m n : Type*} (M N : Matrix m n ℝ) : Matrix m n ℝ := Matrix.of fun t j => M t j * N t j

omit [Fintype m] [Fintype n] in
theorem had_add_b7 (M N N' : Matrix m n ℝ) : had_b7 M (N + N') = had_b7 M N + had_b7 M N' := by
  ext t j
  exact mul_add _ _ _

omit [Fintype m] [Fintype n] in
theorem had_smul_b7 (b : ℝ) (M N : Matrix m n ℝ) : had_b7 M (b • N) = b • had_b7 M N := by
  ext t j
  exact mul_left_comm (M t j) b (N t j)

/-- Helper: a matrix-valued map is analytic if its entries are. -/
theorem analyticOnNhd_of_entry_b7 {f : E → Matrix m n ℝ}
    (hf : ∀ i j, AnalyticOnNhd ℝ (fun y => f y i j) s) : AnalyticOnNhd ℝ f s := by
  have h : AnalyticOnNhd ℝ (fun y => (fun i j => f y i j : m → n → ℝ)) s := fun y hy =>
    AnalyticAt.pi fun i => AnalyticAt.pi fun j => hf i j y hy
  exact h

/-- Helper: the entries of an analytic matrix-valued map are analytic. -/
theorem analyticOnNhd_entry_b7 {f : E → Matrix m n ℝ} (hf : AnalyticOnNhd ℝ f s) (i : m) (j : n) :
    AnalyticOnNhd ℝ (fun y => f y i j) s := by
  let l : Matrix m n ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact fun y hy => (l.analyticAt (f y)).comp (hf y hy)

/-- Helper: the entrywise product of two analytic matrix-valued maps is analytic. -/
theorem analyticOnNhd_had_b7 {f g : E → Matrix m n ℝ}
    (hf : AnalyticOnNhd ℝ f s) (hg : AnalyticOnNhd ℝ g s) :
    AnalyticOnNhd ℝ (fun y => had_b7 (f y) (g y)) s :=
  analyticOnNhd_of_entry_b7 fun i j =>
    (analyticOnNhd_entry_b7 hf i j).mul (analyticOnNhd_entry_b7 hg i j)

end Analytic

variable {T : Type u} {d : Type*} {L : ℕ} [Fintype T] [Fintype d]

/-! ### The hidden state with the rows `v`, `‖v‖² = d` -/

omit [Fintype T] in
/-- Helper: `chi0 z` fixes the hidden state with equal rows `v`, `‖v‖² = d`. -/
theorem chi0_rowsEq_b7 [Nonempty d] (z : Bool) {v : d → ℝ} (hv : v ⬝ᵥ v = Fintype.card d) :
    chi0 z (rowsEq T v) = rowsEq T v := by
  cases z
  · rfl
  · have hc : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    ext t i
    show (Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ) + 0))⁻¹ * v i = v i
    rw [hv, div_self hc, add_zero, Real.sqrt_one, inv_one, one_mul]

/-- Helper: `chi0 z` is analytic where no row vanishes. -/
theorem analyticAt_chi0_b7 (z : Bool) (h : Matrix T d ℝ) (hh : ∀ t, h t ≠ 0) :
    AnalyticAt ℝ (chi0 z : Matrix T d ℝ → Matrix T d ℝ) h := by
  cases z
  · exact analyticAt_id
  · exact analyticAt_rmsNorm_zero h hh

/-- Helper: the derivative of `chi0 z` at the hidden state with equal rows `v`, `‖v‖² = d`: in the
case (0) its rows are orthogonal to `v`, and where it vanishes `u` lies in `Rad`. -/
theorem fderiv_chi0_rowsEq_b7 [Nonempty d] (z : Bool) {v : d → ℝ} (hv : v ⬝ᵥ v = Fintype.card d)
    (hv0 : v ≠ 0) (u : Matrix T d ℝ) :
    (z = true → ∀ t, fderiv ℝ (chi0 z) (rowsEq T v) u t ⬝ᵥ v = 0) ∧
      (fderiv ℝ (chi0 z) (rowsEq T v) u = 0 → Rad0 z (rowsEq T v) u) := by
  have hc : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  cases z
  · refine ⟨fun h => (Bool.false_ne_true h).elim, fun hu t => ⟨0, ?_, fun _ => rfl⟩⟩
    have e : fderiv ℝ (chi0 false : Matrix T d ℝ → Matrix T d ℝ) (rowsEq T v)
      = ContinuousLinearMap.id ℝ _ := fderiv_id
    rw [e] at hu
    rw [zero_smul]
    exact congrFun hu t
  · -- row `t` is `u_t - (⟨v, u_t⟩ / d) v`
    have e : ∀ t, fderiv ℝ (chi0 true : Matrix T d ℝ → Matrix T d ℝ) (rowsEq T v) u t
        = u t - ((v ⬝ᵥ u t) / (Fintype.card d : ℝ)) • v := fun t => by
      have h1 := congrFun (fderiv_rmsNorm_zero_apply (rowsEq T v) u fun _ => hv0) t
      refine h1.trans ?_
      show (Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ)))⁻¹ • u t
        - ((v ⬝ᵥ u t) / (Fintype.card d : ℝ)
            * (Real.sqrt ((v ⬝ᵥ v) / (Fintype.card d : ℝ)))⁻¹ ^ 3) • v = _
      rw [hv, div_self hc, Real.sqrt_one, inv_one, one_smul, one_pow, mul_one]
    refine ⟨fun _ t => ?_, fun hu t => ⟨(v ⬝ᵥ u t) / (Fintype.card d : ℝ), ?_,
      fun h => (Bool.false_ne_true h.symm).elim⟩⟩
    · rw [e, sub_dotProduct, smul_dotProduct, hv, dotProduct_comm (u t) v, smul_eq_mul,
        div_mul_cancel₀ _ hc, sub_self]
    · exact sub_eq_zero.1 ((e t).symm.trans (congrFun hu t))

/-! ### The names of the columns of the read and of the rows of the write -/

/-- Helper: a direction of the block, with the columns of the read and the rows of the write
renamed. -/
def reindex_b7 {r w r' w' : Type} (er : r' ≃ r) (ew : w' ≃ w) :
    (Matrix T d ℝ × Matrix d r' ℝ × Matrix w' d ℝ) →ₗ[ℝ] Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ
    where
  toFun q := (q.1, q.2.1.submatrix id er.symm, q.2.2.submatrix ew.symm id)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype T] [Fintype d] in
/-- Helper: renaming is injective. -/
theorem reindex_injective_b7 {r w r' w' : Type} (er : r' ≃ r) (ew : w' ≃ w) :
    Function.Injective (reindex_b7 (T := T) (d := d) er ew) := by
  intro p q h
  have h0 : (reindex_b7 er ew p).1 = (reindex_b7 er ew q).1 := congrArg Prod.fst h
  refine Prod.ext h0 (Prod.ext ?_ ?_)
  · ext i j
    have e := congrFun (congrFun
      (congrArg (fun x : Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ => x.2.1) h) i) (er j)
    have e' : p.2.1 i (er.symm (er j)) = q.2.1 i (er.symm (er j)) := e
    rwa [Equiv.symm_apply_apply] at e'
  · ext j i
    have e := congrFun (congrFun
      (congrArg (fun x : Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ => x.2.2) h) (ew j)) i
    have e' : p.2.2 (ew.symm (ew j)) i = q.2.2 (ew.symm (ew j)) i := e
    rwa [Equiv.symm_apply_apply] at e'

omit [Fintype T] in
/-- Helper: `FreeCount` does not depend on the names. -/
theorem FreeCount.reindex_b7 {z : Bool} {r w r' w' : Type} [Fintype r] [Fintype w] [Fintype r']
    [Fintype w'] (er : r' ≃ r) (ew : w' ≃ w) {Y : Type*} {B : Set (Matrix T d ℝ)} {W : Set Y}
    {out : Matrix T d ℝ × Y → Matrix T d ℝ}
    {dotl : Matrix T d ℝ × Y → Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ → Matrix T d ℝ}
    {O : Set (Matrix T d ℝ)} {N : ℕ} (h : FreeCount z B W out dotl O N) :
    FreeCount z B W out (fun p q => dotl p (Skips.reindex_b7 er ew q)) O N := by
  obtain ⟨Zp, K, hK, H⟩ := h
  refine ⟨Zp ∘ₗ Skips.reindex_b7 er ew, K.comap (Skips.reindex_b7 er ew), ?_,
    fun p U F hU hOU hF hp => H (Skips.reindex_b7 er ew p) U F hU hOU hF hp⟩
  let l : K.comap (Skips.reindex_b7 (T := d) (d := d) er ew) →ₗ[ℝ] K :=
    ((Skips.reindex_b7 er ew) ∘ₗ Submodule.subtype _).codRestrict K fun p => p.2
  refine (LinearMap.finrank_le_finrank_of_injective (f := l) fun p q e => ?_).trans hK
  exact Subtype.ext (reindex_injective_b7 er ew (congrArg Subtype.val e))

/-! ### The data of the step for a block with hidden units -/

/-- Helper: the derivative of the block in its input, read and write, applied to a direction, is the
derivative along the line in this direction. -/
theorem fderiv_block_b7 {r w : Type} [Fintype r] [Fintype w]
    {f : Matrix T r ℝ → Matrix T w ℝ} (hfa : AnalyticOnNhd ℝ f Set.univ)
    (p q : Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ) (D : Matrix T d ℝ)
    (hD : ∀ t i, HasDerivAt (fun τ : ℝ =>
      (f ((p.1 + τ • q.1) * (p.2.1 + τ • q.2.1)) * (p.2.2 + τ • q.2.2)) t i) (D t i) 0) :
    DifferentiableAt ℝ (fun q : Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ =>
      f (q.1 * q.2.1) * q.2.2) p ∧
    fderiv ℝ (fun q : Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ => f (q.1 * q.2.1) * q.2.2) p q
      = D := by
  have h1 : AnalyticOnNhd ℝ (fun q : Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ => q.1 * q.2.1)
      Set.univ :=
    analyticOnNhd_mul_b7 analyticOnNhd_fst (analyticOnNhd_fst.comp analyticOnNhd_snd
      (Set.mapsTo_univ _ _))
  have h2 : AnalyticOnNhd ℝ (fun q : Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ =>
      f (q.1 * q.2.1) * q.2.2) Set.univ :=
    analyticOnNhd_mul_b7 (hfa.comp h1 (Set.mapsTo_univ _ _))
      (analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _))
  have h3 := (h2 p (Set.mem_univ _)).differentiableAt
  refine ⟨h3, ?_⟩
  have hl : HasDerivAt (fun τ : ℝ => p + τ • q) q 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add p
    rw [one_smul] at h
    exact h
  have h4 := h3.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by rw [zero_smul, add_zero])
  ext t i
  exact (hasDerivAt_pi.1 (hasDerivAt_pi.1 h4 t) i).unique (hD t i)

/-- **The data of the step for a block with hidden units**, in the names of the hidden units: `v` is
the row of the hidden state before the block, `‖v‖² = d`, the read columns `c_j` have `v c_j > 0`,
and the free variables tend to `y₀`, where the output is `1 v'`. -/
theorem nonempty_blockData_of_units_b7 [Nonempty d] {A : Arch T d L} {k : Fin L} (z : Bool)
    {hid r w : Type} [Fintype hid] [Fintype r] [Fintype w] (er : A.r k ≃ r) (ew : A.w k ≃ w)
    {f : Matrix T r ℝ → Matrix T w ℝ} (hfa : AnalyticOnNhd ℝ f Set.univ)
    (hf : ∀ M, A.f k M = (f (M.submatrix id er.symm)).submatrix id ew) {Y : Type u}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (y₀ : Y) {v v' : d → ℝ}
    (hv : v ⬝ᵥ v = Fintype.card d) {c : Matrix d hid ℝ} (hc : ∀ j, 0 < (v ᵥ* c) j)
    {O : Set (Matrix T d ℝ)} (hO : O ∈ 𝓝 (rowsEq T v')) {N : ℕ}
    (R : ℝ → Matrix d r ℝ) (V : ℝ → Matrix w d ℝ) (wf : ℝ → Matrix T d ℝ → Y)
    {out : Matrix T d ℝ × Y → Matrix T d ℝ} (hout : AnalyticOnNhd ℝ out Set.univ)
    (hout0 : out (rowsEq T v, y₀) = rowsEq T v') (S : Finset ℤ)
    (dot : ℤ → Matrix T d ℝ × Y →
      (Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ) →L[ℝ] Matrix T d ℝ)
    (hdot : ∀ a ∈ S, ∀ q, AnalyticOnNhd ℝ (fun p => dot a p q) Set.univ)
    (out_eq : ∀ lam : ℝ, 0 < lam → ∀ n, f (n * R lam) * V lam = out (n, wf lam n))
    (dot_eq : ∀ lam : ℝ, 0 < lam → ∀ n q t i, HasDerivAt (fun τ : ℝ =>
      (f ((n + τ • q.1) * (R lam + τ • q.2.1)) * (V lam + τ • q.2.2)) t i)
        ((∑ a ∈ S, lam ^ a • dot a (n, wf lam n)) q t i) 0)
    (hfree : ∀ B : Set (Matrix T d ℝ), IsOpen B → (∀ h ∈ B, ∀ t, h t ≠ 0) → ∀ δ : ℝ, 0 < δ →
      (∀ h ∈ B, ∀ t j, δ ≤ (chi0 z h * c) t j) → ∀ W : Set Y, IsOpen W → IsPreconnected W →
        y₀ ∈ W → FreeFamily B W fun lam h => wf lam (chi0 z h))
    (hopen : ∀ W : Set Y, IsOpen W → IsOpen ((fun y => out (rowsEq T v, y)) '' W))
    (hinj : ∀ W : Set Y, IsOpen W → y₀ ∈ W → ∃ lam : ℝ, 0 < lam ∧ ∃ y ∈ W, ∀ X : Matrix T d ℝ,
      (z = true → ∀ t, X t ⬝ᵥ v = 0) → Rad0 z (out (rowsEq T v, y))
        ((∑ a ∈ S, lam ^ a • dot a (rowsEq T v, y)) (X, 0, 0)) → X = 0)
    (hcount : ∀ (B : Set (Matrix T d ℝ)) (W : Set Y), IsOpen B → IsPreconnected B → B.Nonempty →
      (∀ h ∈ B, ∀ t, h t ≠ 0) → IsOpen W → W.Nonempty →
      (∀ h ∈ B, ∀ y ∈ W, out (chi0 z h, y) ∈ O) → ∃ lam : ℝ, 0 < lam ∧
        FreeCount z B W out (fun p q => (∑ a ∈ S, lam ^ a • dot a p) q) O N) :
    Nonempty (BlockData A k z N O) := by
  classical
  have hv0 : v ≠ 0 := fun h => by
    rw [h, zero_dotProduct] at hv
    exact Fintype.card_ne_zero (Nat.cast_eq_zero.1 hv.symm)
  have hχv : chi0 z (rowsEq T v) = rowsEq T v := chi0_rowsEq_b7 z hv
  have hχc : ContinuousAt (chi0 z : Matrix T d ℝ → Matrix T d ℝ) (rowsEq T v) :=
    (analyticAt_chi0_b7 z _ fun _ => hv0).continuousAt
  -- a lower bound `δ` of the numbers `v c_j`
  obtain ⟨δ, hδ, hδc⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ j, δ < (v ᵥ* c) j := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ j, δ < (v ᵥ* c) j :=
      eventually_all.2 fun j => mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hc j))
    obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  -- near `1 v` no row vanishes, and the entries of `chi0 z h * c` are at least `δ`
  have hN1 : ∀ᶠ h in 𝓝 (rowsEq T v), ∀ t, h t ≠ 0 := eventually_all.2 fun t =>
    (continuous_apply t).continuousAt.eventually_ne (y := (0 : d → ℝ)) hv0
  have hN2 : ∀ᶠ h in 𝓝 (rowsEq T v), ∀ t j, δ ≤ (chi0 z h * c) t j := by
    refine eventually_all.2 fun t => eventually_all.2 fun j => ?_
    have h1 : Continuous fun n : Matrix T d ℝ => (n * c) t j := by
      show Continuous fun n : Matrix T d ℝ => ∑ i, n t i * c i j
      fun_prop
    have h2 : ContinuousAt (fun h => (chi0 z h * c) t j) (rowsEq T v) :=
      ContinuousAt.comp (f := chi0 z) (g := fun n : Matrix T d ℝ => (n * c) t j)
        h1.continuousAt hχc
    have h3 : δ < (chi0 z (rowsEq T v) * c) t j := by rw [hχv]; exact hδc j
    exact (h2.eventually (lt_mem_nhds h3)).mono fun h hh => hh.le
  -- the outputs lie in `O` near `(1 v, y₀)`
  have hN3 : ∀ᶠ p : Matrix T d ℝ × Y in 𝓝 (rowsEq T v) ×ˢ 𝓝 y₀, out (chi0 z p.1, p.2) ∈ O := by
    have h1 : Tendsto (fun p : Matrix T d ℝ × Y => (chi0 z p.1, p.2)) (𝓝 (rowsEq T v) ×ˢ 𝓝 y₀)
        (𝓝 (rowsEq T v, y₀)) := by
      rw [nhds_prod_eq]
      have h2 := hχc.tendsto
      rw [hχv] at h2
      exact h2.prodMap tendsto_id
    have h3 := (hout (rowsEq T v, y₀) (Set.mem_univ _)).continuousAt.tendsto
    rw [hout0] at h3
    exact (h3.comp h1).eventually hO
  obtain ⟨P1, hP1, P2, hP2, hP⟩ := eventually_prod_iff.1 hN3
  obtain ⟨ρ₁, hρ₁, hB⟩ := Metric.eventually_nhds_iff_ball.1 ((hN1.and hN2).and hP1)
  obtain ⟨ρ₂, hρ₂, hW⟩ := Metric.eventually_nhds_iff_ball.1 hP2
  have hBv : rowsEq T v ∈ Metric.ball (rowsEq T v) ρ₁ := Metric.mem_ball_self hρ₁
  have hWy : y₀ ∈ Metric.ball y₀ ρ₂ := Metric.mem_ball_self hρ₂
  have hBc : IsPreconnected (Metric.ball (rowsEq T v) ρ₁) := (convex_ball _ _).isPreconnected
  have hWc : IsPreconnected (Metric.ball y₀ ρ₂) := (convex_ball _ _).isPreconnected
  have hmem : ∀ h ∈ Metric.ball (rowsEq T v) ρ₁, ∀ y ∈ Metric.ball y₀ ρ₂,
      out (chi0 z h, y) ∈ O := fun h hh y hy => hP (hB h hh).2 (hW y hy)
  -- the names of the columns of the read and of the rows of the write
  let e : (Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ) →L[ℝ]
      Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ := LinearMap.toContinuousLinearMap
    (reindex_b7 er ew)
  have hmul : ∀ q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ,
      A.f k (q.1 * q.2.1) * q.2.2 = f ((e q).1 * (e q).2.1) * (e q).2.2 := fun q => by
    rw [hf]
    have h1 : q.2.2 = (e q).2.2.submatrix ew id := by
      ext j i
      show q.2.2 j i = q.2.2 (ew.symm (ew j)) i
      rw [Equiv.symm_apply_apply]
    rw [h1, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    rfl
  have heR : ∀ (n : Matrix T d ℝ) lam, e (n, (R lam).submatrix id er, (V lam).submatrix ew id)
      = (n, R lam, V lam) := fun n lam => by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · ext i j
      show R lam i (er (er.symm j)) = R lam i j
      rw [Equiv.apply_symm_apply]
    · ext j i
      show V lam (ew (ew.symm j)) i = V lam j i
      rw [Equiv.apply_symm_apply]
  have hsum : ∀ (lam : ℝ) p q, (∑ a ∈ S, lam ^ a • (dot a p).comp e) q
      = (∑ a ∈ S, lam ^ a • dot a p) (e q) := fun lam p q => by
    simp only [_root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply]
  obtain ⟨lam₁, hlam₁, hcnt⟩ := hcount _ _ Metric.isOpen_ball hBc ⟨_, hBv⟩
    (fun h hh => (hB h hh).1.1) Metric.isOpen_ball ⟨_, hWy⟩ hmem
  obtain ⟨lam₂, hlam₂, y₂, hy₂, hinj₂⟩ := hinj _ Metric.isOpen_ball hWy
  exact ⟨{
    Y := Y
    v := v
    B := Metric.ball (rowsEq T v) ρ₁
    isOpen_B := Metric.isOpen_ball
    isPreconnected_B := hBc
    mem_B := hBv
    ne_zero_B := fun h hh => (hB h hh).1.1
    W := Metric.ball y₀ ρ₂
    isOpen_W := Metric.isOpen_ball
    isPreconnected_W := hWc
    nonempty_W := ⟨_, hWy⟩
    R := fun lam => (R lam).submatrix id er
    V := fun lam => (V lam).submatrix ew id
    wf := fun lam h => wf lam (chi0 z h)
    isFree := hfree _ Metric.isOpen_ball (fun h hh => (hB h hh).1.1) δ hδ
      (fun h hh => (hB h hh).1.2) _ Metric.isOpen_ball hWc hWy
    out := out
    analytic_out := hout
    S := S
    dot := fun a p => (dot a p).comp e
    analytic_dot := fun a ha q => hdot a ha (e q)
    out_eq := by
      filter_upwards [eventually_gt_atTop 0] with lam hlam h _
      rw [← out_eq lam hlam]
      have h1 := hmul (chi0 z h, (R lam).submatrix id er, (V lam).submatrix ew id)
      rw [heR] at h1
      exact h1
    dot_eq := by
      filter_upwards [eventually_gt_atTop 0] with lam hlam h _
      refine ContinuousLinearMap.ext fun q => ?_
      refine Eq.trans ?_ (hsum lam _ q).symm
      have h1 := fderiv_block_b7 hfa (chi0 z h, R lam, V lam) (e q) _
        (dot_eq lam hlam (chi0 z h) (e q))
      have h2 : DifferentiableAt ℝ (fun q : Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ =>
          f (q.1 * q.2.1) * q.2.2)
          (e (chi0 z h, (R lam).submatrix id er, (V lam).submatrix ew id)) := by
        rw [heR]
        exact h1.1
      have h3 := h2.hasFDerivAt.comp _ e.hasFDerivAt
      have h4 : (fun q : Matrix T d ℝ × Matrix d (A.r k) ℝ × Matrix (A.w k) d ℝ =>
          A.f k (q.1 * q.2.1) * q.2.2) = (fun q : Matrix T d ℝ × Matrix d r ℝ × Matrix w d ℝ =>
          f (q.1 * q.2.1) * q.2.2) ∘ e := funext hmul
      rw [h4]
      refine (DFunLike.congr_fun h3.fderiv q).trans (Eq.trans ?_ h1.2)
      show fderiv ℝ _ (e _) (e q) = _
      rw [heR]
    out_mem := hmem
    out_open := by
      refine ((Set.Nonempty.image (fun y => out (rowsEq T v, y)) ⟨_, hWy⟩).mono
        (interior_maximal ?_ (hopen _ Metric.isOpen_ball)))
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨1, fun _ => one_pos, fun _ => rfl, _, hBv, y, hy, ?_⟩
      rw [hχv]
      ext t i
      exact (one_mul _).symm
    injective := by
      refine ⟨lam₂, hlam₂, _, hBv, y₂, hy₂, fun u hu => ?_⟩
      obtain ⟨h1, h2⟩ := fderiv_chi0_rowsEq_b7 (T := T) z hv hv0 u
      refine h2 (hinj₂ _ h1 ?_)
      rw [hsum, hχv] at hu
      exact hu
    count := by
      refine ⟨lam₁, hlam₁, ?_⟩
      have h1 := hcnt.reindex_b7 er ew
      have h2 : (fun p q => (∑ a ∈ S, lam₁ ^ a • (dot a p).comp e) q)
          = fun p q => (∑ a ∈ S, lam₁ ^ a • dot a p) (reindex_b7 er ew q) :=
        funext fun p => funext fun q => hsum lam₁ p q
      rw [h2]
      exact h1 }⟩

/-! ### The weights of the block

With a map `π` of the hidden units onto the coordinates: `v = 1`, the read columns
`c_j = e_{π j} + μ_j 1` with generic `μ_j > 0`, the value columns `e_j = e_{π j}`, and as write rows
positive multiples of the images of the `e_{π j}` under an invertible map that maps `1` to `v'`. -/

/-- Helper: positive numbers `μ_j` such that `1` and the `μ_j` and `μ_j²` are linearly independent
over `ℚ`: the powers of a transcendental number with the exponents `4 i + 2`. -/
theorem exists_mu_b7 (hid : Type) [Fintype hid] : ∃ μ : hid → ℝ, (∀ j, 0 < μ j) ∧
    ∀ (a : ℚ) (κ κ' : hid → ℚ), (a : ℝ) + ∑ j, (κ j : ℝ) * μ j + ∑ j, (κ' j : ℝ) * μ j ^ 2 = 0 →
      a = 0 ∧ κ = 0 ∧ κ' = 0 := by
  classical
  let ν := Fintype.equivFin hid
  have hτ : Transcendental ℚ (liouvilleNumber (2 : ℕ)) := fun h =>
    transcendental_liouvilleNumber le_rfl ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).2 h)
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, Transcendental ℚ τ := ⟨_, hτ⟩
  have hτ0 : τ ≠ 0 := fun h => hτ (h ▸ isAlgebraic_zero)
  let ex : hid → ℕ := fun j => 4 * (ν j : ℕ) + 2
  have hex : ∀ j j', ex j = ex j' → j = j' := fun j j' h => by
    have h1 : 4 * (ν j : ℕ) + 2 = 4 * (ν j' : ℕ) + 2 := h
    exact ν.injective (Fin.ext (by omega))
  refine ⟨fun j => τ ^ ex j, fun j => ?_, fun a κ κ' h => ?_⟩
  · have h1 : Even (ex j) := ⟨2 * (ν j : ℕ) + 1, by show 4 * (ν j : ℕ) + 2 = _; ring⟩
    exact h1.pow_pos hτ0
  · -- the polynomial with these coefficients vanishes at `τ`
    let P : Polynomial ℚ := Polynomial.C a + ∑ j, Polynomial.C (κ j) * Polynomial.X ^ ex j
      + ∑ j, Polynomial.C (κ' j) * Polynomial.X ^ (ex j * 2)
    have hP : P = 0 := by
      by_contra hne
      refine hτ ⟨P, hne, ?_⟩
      rw [← h]
      simp only [P, map_add, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
        eq_ratCast, pow_mul]
    have hco : ∀ m : ℕ, (if m = 0 then a else 0) + ∑ j, (if m = ex j then κ j else 0)
        + ∑ j, (if m = ex j * 2 then κ' j else 0) = 0 := fun m => by
      have h1 := congrArg (fun q : Polynomial ℚ => q.coeff m) hP
      simpa only [P, Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
        Polynomial.coeff_zero] using h1
    refine ⟨?_, funext fun j => ?_, funext fun j => ?_⟩
    · have h1 := hco 0
      rw [ite_eq_left rfl, Finset.sum_eq_zero fun j _ => ite_eq_right (by
        show ¬ 0 = 4 * (ν j : ℕ) + 2; omega), Finset.sum_eq_zero fun j _ => ite_eq_right (by
        show ¬ 0 = (4 * (ν j : ℕ) + 2) * 2; omega), add_zero, add_zero] at h1
      exact h1
    · have h1 := hco (ex j)
      rw [ite_eq_right (by show ¬ 4 * (ν j : ℕ) + 2 = 0; omega),
        Finset.sum_eq_single j (fun j' _ hj' => ite_eq_right fun e => hj' (hex _ _ e).symm)
          (fun hj => absurd (Finset.mem_univ j) hj), ite_eq_left rfl,
        Finset.sum_eq_zero fun j' _ => ite_eq_right (by
          show ¬ 4 * (ν j : ℕ) + 2 = (4 * (ν j' : ℕ) + 2) * 2; omega), add_zero, zero_add] at h1
      exact h1
    · have h1 := hco (ex j * 2)
      rw [ite_eq_right (by show ¬ (4 * (ν j : ℕ) + 2) * 2 = 0; omega),
        Finset.sum_eq_zero fun j' _ => ite_eq_right (by
          show ¬ (4 * (ν j : ℕ) + 2) * 2 = 4 * (ν j' : ℕ) + 2; omega),
        Finset.sum_eq_single j (fun j' _ hj' => ite_eq_right fun e =>
          hj' (hex _ _ (Nat.eq_of_mul_eq_mul_right two_pos e)).symm)
          (fun hj => absurd (Finset.mem_univ j) hj), ite_eq_left rfl, zero_add, zero_add] at h1
      exact h1

section Weights

variable [DecidableEq d] {hid : Type} [Fintype hid]

/-- Helper: the read columns `e_{π j} + μ_j 1`. -/
def readCol_b7 (π : hid → d) (μ : hid → ℝ) : Matrix d hid ℝ :=
  Matrix.of fun i j => (if i = π j then 1 else 0) + μ j

/-- Helper: the value columns `e_{π j}`. -/
def valCol_b7 (π : hid → d) : Matrix d hid ℝ := Matrix.of fun i j => if i = π j then 1 else 0

/-- Helper: the number of hidden units over a coordinate. -/
def fibre_b7 (π : hid → d) (i : d) : ℝ := ((Finset.univ.filter fun j => π j = i).card : ℝ)

/-- Helper: the write rows. -/
noncomputable def writeRow_b7 (π : hid → d) (A₀ : (d → ℝ) ≃L[ℝ] (d → ℝ)) (ω : hid → ℝ) :
    Matrix hid d ℝ :=
  Matrix.of fun j => (ω j * fibre_b7 π (π j))⁻¹ • A₀ (Pi.single (π j) 1)

omit [Fintype hid] in
theorem vecMul_readCol_b7 (π : hid → d) (μ : hid → ℝ) (x : d → ℝ) (j : hid) :
    (x ᵥ* readCol_b7 π μ) j = x (π j) + μ j * ∑ i, x i := by
  show ∑ i, x i * ((if i = π j then 1 else 0) + μ j) = _
  rw [Finset.mul_sum]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, mul_comm (μ j)]

omit [Fintype hid] in
theorem vecMul_valCol_b7 (π : hid → d) (x : d → ℝ) (j : hid) :
    (x ᵥ* valCol_b7 π) j = x (π j) := by
  show ∑ i, x i * (if i = π j then 1 else 0) = _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype d] in
theorem fibre_pos_b7 (π : hid → d) (j : hid) : 0 < fibre_b7 π (π j) :=
  Nat.cast_pos.2 (Finset.card_pos.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩⟩)

omit [Fintype d] in
/-- Helper: a combination of the write rows, coordinate by coordinate. -/
theorem sum_writeRow_b7 (π : hid → d) (A₀ : (d → ℝ) ≃L[ℝ] (d → ℝ)) (ω : hid → ℝ) (s : hid → ℝ) :
    s ᵥ* writeRow_b7 π A₀ ω
      = A₀ fun i => ∑ j ∈ Finset.univ.filter (fun j => π j = i),
        s j * (ω j * fibre_b7 π (π j))⁻¹ := by
  rw [Matrix.vecMul_eq_sum]
  have h1 : (fun i => ∑ j ∈ Finset.univ.filter (fun j => π j = i),
      s j * (ω j * fibre_b7 π (π j))⁻¹)
      = ∑ j, (s j * (ω j * fibre_b7 π (π j))⁻¹) • (Pi.single (π j) 1 : d → ℝ) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp only [eq_comm]
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, mul_smul]
  rfl

omit [Fintype d] in
/-- Helper: `∑_j ω_j g_{π j} a_j` is the image of `g`. -/
theorem sum_mul_writeRow_b7 {π : hid → d} (hπ : Function.Surjective π)
    (A₀ : (d → ℝ) ≃L[ℝ] (d → ℝ)) {ω : hid → ℝ} (hω : ∀ j, 0 < ω j) (g : d → ℝ) :
    (fun j => ω j * g (π j)) ᵥ* writeRow_b7 π A₀ ω = A₀ g := by
  rw [sum_writeRow_b7]
  congr 1
  funext i
  obtain ⟨j₀, rfl⟩ := hπ i
  have h1 : ∀ j ∈ Finset.univ.filter (fun j => π j = π j₀),
      ω j * g (π j) * (ω j * fibre_b7 π (π j))⁻¹ = g (π j₀) * (fibre_b7 π (π j₀))⁻¹ :=
      fun j hj => by
    rw [(Finset.mem_filter.1 hj).2]
    have := (hω j).ne'
    have := (fibre_pos_b7 π j₀).ne'
    field_simp
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  have h2 := (fibre_pos_b7 π j₀).ne'
  show fibre_b7 π (π j₀) * (g (π j₀) * (fibre_b7 π (π j₀))⁻¹) = _
  field_simp

theorem rank_writeRow_b7 {π : hid → d} (hπ : Function.Surjective π)
    (A₀ : (d → ℝ) ≃L[ℝ] (d → ℝ)) {ω : hid → ℝ} (hω : ∀ j, 0 < ω j) :
    (writeRow_b7 π A₀ ω).rank = Fintype.card d :=
  Matrix.vecMul_surjective_iff_rank_eq_card.1 fun y =>
    ⟨_, (sum_mul_writeRow_b7 hπ A₀ hω (A₀.symm y)).trans (A₀.apply_symm_apply y)⟩

omit [Fintype d] in
theorem writeRow_ne_zero_b7 (π : hid → d) (A₀ : (d → ℝ) ≃L[ℝ] (d → ℝ)) {ω : hid → ℝ}
    (hω : ∀ j, 0 < ω j) (j : hid) : writeRow_b7 π A₀ ω j ≠ 0 := by
  have h1 : (ω j * fibre_b7 π (π j))⁻¹ ≠ 0 := inv_ne_zero (mul_pos (hω j) (fibre_pos_b7 π j)).ne'
  refine smul_ne_zero h1 fun h => ?_
  have h2 := congrFun (A₀.map_eq_zero_iff.1 h) (π j)
  rw [Pi.single_eq_same] at h2
  exact one_ne_zero h2

/-- Helper: **the derivative of the block is invertible, and maps only `Rad` into `Rad`.** Let
`p_j > 0`, `q_j ≥ 0`, `r_j > 0`. If `∑_j (p_j x_{π j} + q_j ∑ x) a_j = s ∑_j r_j a_j`, and
`∑ x = 0` or `s = 0`, then `x = 0`: with positive numbers `P_i`, `R_i` and `Q_i ≥ 0`,
`P_i x_i + Q_i ∑ x = s R_i`. -/
theorem eq_zero_of_writeRow_b7 {π : hid → d} (hπ : Function.Surjective π)
    (A₀ : (d → ℝ) ≃L[ℝ] (d → ℝ)) {ω p q r : hid → ℝ} (hω : ∀ j, 0 < ω j) (hp : ∀ j, 0 < p j)
    (hq : ∀ j, 0 ≤ q j) (hr : ∀ j, 0 < r j) {x : d → ℝ} {s : ℝ}
    (h : (fun j => p j * x (π j) + q j * ∑ i, x i) ᵥ* writeRow_b7 π A₀ ω
      = s • (r ᵥ* writeRow_b7 π A₀ ω)) (h0 : ∑ i, x i = 0 ∨ s = 0) : x = 0 := by
  let F : (hid → ℝ) → d → ℝ := fun g i => ∑ j ∈ Finset.univ.filter (fun j => π j = i),
    g j * (ω j * fibre_b7 π (π j))⁻¹
  have hw : ∀ j, 0 < (ω j * fibre_b7 π (π j))⁻¹ := fun j =>
    inv_pos.2 (mul_pos (hω j) (fibre_pos_b7 π j))
  have hF : ∀ g : hid → ℝ, (∀ j, 0 < g j) → ∀ i, 0 < F g i := fun g hg i => by
    obtain ⟨j₀, hj₀⟩ := hπ i
    exact Finset.sum_pos (fun j _ => mul_pos (hg j) (hw j))
      ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₀⟩⟩
  have hF' : ∀ i, 0 ≤ F q i := fun i =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hq j) (hw j).le
  -- coordinate `i` of the equation
  have hi : ∀ i, F p i * x i + F q i * ∑ l, x l = s * F r i := fun i => by
    rw [sum_writeRow_b7, sum_writeRow_b7, ← map_smul] at h
    have h1 := congrFun (A₀.injective h) i
    refine Eq.trans ?_ h1
    show (∑ j ∈ _, _) * _ + (∑ j ∈ _, _) * _ = _
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
    ring
  have hsum0 : ∀ g : d → ℝ, (∀ i, 0 ≤ g i) → ∀ e : ℝ, (∀ i, x i = e * g i) → (∑ i, x i = 0) →
      (∀ i, 0 < g i) → x = 0 := fun g _ e he hs hg => by
    funext i
    have h1 : e * ∑ i, g i = 0 := by
      rw [Finset.mul_sum, ← hs]
      exact Finset.sum_congr rfl fun i _ => (he i).symm
    have h2 : 0 < ∑ i, g i := Finset.sum_pos (fun i _ => hg i) ⟨i, Finset.mem_univ i⟩
    rw [he i, (mul_eq_zero.1 h1).resolve_right h2.ne', zero_mul]
    rfl
  rcases h0 with h0 | h0
  · refine hsum0 (fun i => F r i / F p i) (fun i => (div_pos (hF r hr i) (hF p hp i)).le) s
      (fun i => ?_) h0 fun i => div_pos (hF r hr i) (hF p hp i)
    have h1 := hi i
    rw [h0, mul_zero, add_zero] at h1
    have := (hF p hp i).ne'
    field_simp
    linarith
  · -- `s = 0`: `x_i = -(∑ x) Q_i / P_i`, so `(∑ x) (1 + ∑ Q_i / P_i) = 0`
    have h1 : ∀ i, x i = -(∑ l, x l) * (F q i / F p i) := fun i => by
      have h2 := hi i
      rw [h0, zero_mul] at h2
      have := (hF p hp i).ne'
      field_simp
      linarith
    have h2 : (∑ l, x l) * (1 + ∑ i, F q i / F p i) = 0 := by
      have h3 : ∑ i, x i = -(∑ l, x l) * ∑ i, F q i / F p i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => h1 i
      linarith
    have h3 : 0 < 1 + ∑ i, F q i / F p i :=
      add_pos_of_pos_of_nonneg one_pos
        (Finset.sum_nonneg fun i _ => div_nonneg (hF' i) (hF p hp i).le)
    have h4 := (mul_eq_zero.1 h2).resolve_right h3.ne'
    funext i
    rw [h1 i, h4, neg_zero, zero_mul]
    rfl

/-- Helper: the value columns have rank `d`. -/
theorem rank_valCol_b7 {π : hid → d} (hπ : Function.Surjective π) :
    Fintype.card d ≤ (valCol_b7 π).rank := by
  classical
  obtain ⟨σ, hσ⟩ := hπ.hasRightInverse
  have h1 : valCol_b7 π * (Matrix.of fun j i => if j = σ i then (1 : ℝ) else 0) = 1 := by
    ext i i'
    show ∑ j, (if i = π j then (1 : ℝ) else 0) * (if j = σ i' then 1 else 0) = _
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hσ i',
      Matrix.one_apply]
  have h2 := Matrix.rank_mul_le_left (valCol_b7 π)
    (Matrix.of fun j i => if j = σ i then (1 : ℝ) else 0)
  rw [h1, Matrix.rank_one] at h2
  exact h2

omit [Fintype d] in
/-- Helper: the read columns are linearly independent over `ℚ`. Coordinate `i` of a relation is
`∑_{π j = i} κ_j + ∑_j κ_j μ_j = 0`. -/
theorem linearIndependent_readCol_b7 [Nonempty d] (π : hid → d) {μ : hid → ℝ}
    (hμ : ∀ (a : ℚ) (κ κ' : hid → ℚ),
      (a : ℝ) + ∑ j, (κ j : ℝ) * μ j + ∑ j, (κ' j : ℝ) * μ j ^ 2 = 0 → a = 0 ∧ κ = 0 ∧ κ' = 0) :
    LinearIndependent ℚ fun j : hid => fun i : d => readCol_b7 π μ i j := by
  rw [Fintype.linearIndependent_iff]
  intro κ hκ
  obtain ⟨i⟩ := ‹Nonempty d›
  have h1 := congrFun hκ i
  rw [Finset.sum_apply, Pi.zero_apply] at h1
  refine congrFun (hμ (∑ j, if i = π j then κ j else 0) κ 0 ?_).2.1
  rw [← h1]
  simp only [Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  show _ = κ j • ((if i = π j then 1 else 0) + μ j)
  rw [Rat.smul_def]
  split_ifs <;> simp [mul_add]

/-- Helper: no rational combination of the matrices `c_j c_jᵀ` of the read columns is a multiple of
the identity, for `d ≥ 2`: an entry off the diagonal is
`∑_j κ_j μ_j² + ∑_j κ_j ([i = π j] + [i' = π j]) μ_j = 0`. -/
theorem outer_readCol_b7 (hd : 2 ≤ Fintype.card d) (π : hid → d) {μ : hid → ℝ}
    (hμ : ∀ (a : ℚ) (κ κ' : hid → ℚ),
      (a : ℝ) + ∑ j, (κ j : ℝ) * μ j + ∑ j, (κ' j : ℝ) * μ j ^ 2 = 0 → a = 0 ∧ κ = 0 ∧ κ' = 0)
    (κ : hid → ℚ) (h : ∃ x : ℝ, ∑ j, (κ j : ℝ) • Matrix.vecMulVec (fun i => readCol_b7 π μ i j)
      (fun i => readCol_b7 π μ i j) = x • (1 : Matrix d d ℝ)) : κ = 0 := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨i, i', hi⟩ := Fintype.exists_pair_of_one_lt_card (α := d) (by omega)
  have h1 := congrFun (congrFun hx i) i'
  rw [Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply_ne hi, smul_zero] at h1
  refine (hμ 0 (fun j => κ j * ((if i = π j then 1 else 0) + (if i' = π j then 1 else 0))) κ
    ?_).2.2
  rw [← h1, Rat.cast_zero, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  show _ = (κ j : ℝ) * (((if i = π j then 1 else 0) + μ j) * ((if i' = π j then 1 else 0) + μ j))
  by_cases h2 : i = π j <;> by_cases h3 : i' = π j
  · exact absurd (h2.trans h3.symm) hi
  all_goals simp only [h2, h3, ite_true, ite_false]; push_cast; ring

end Weights

/-! ### The derivative of the output, in powers of `λ` -/

section Pieces

variable {hid r : Type} [Fintype hid] [Fintype r]

/-- Helper: the part `(M ⊙ (u c)) a` of the derivative along `(u, ρ, ω)`. -/
noncomputable def pieceX_b7 (M : Matrix T hid ℝ) (c : Matrix d hid ℝ) (a : Matrix hid d ℝ) :
    (Matrix T d ℝ × Matrix d r ℝ × Matrix hid d ℝ) →L[ℝ] Matrix T d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => had_b7 M (q.1 * c) * a
      map_add' := fun p q => by
        rw [Prod.fst_add, Matrix.add_mul, had_add_b7, Matrix.add_mul]
      map_smul' := fun b q => by
        rw [Prod.smul_fst, Matrix.smul_mul, had_smul_b7, Matrix.smul_mul, RingHom.id_apply] }

/-- Helper: the part `(M ⊙ (n ρ)) a`, with the columns `φ` of `ρ`. -/
noncomputable def pieceR_b7 (M : Matrix T hid ℝ) (n : Matrix T d ℝ) (φ : hid → r)
    (a : Matrix hid d ℝ) :
    (Matrix T d ℝ × Matrix d r ℝ × Matrix hid d ℝ) →L[ℝ] Matrix T d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => had_b7 M ((n * q.2.1).submatrix id φ) * a
      map_add' := fun p q => by
        rw [Prod.snd_add, Prod.fst_add, Matrix.mul_add, ← Matrix.add_mul, ← had_add_b7]
        rfl
      map_smul' := fun b q => by
        rw [Prod.smul_snd, Prod.smul_fst, Matrix.mul_smul, RingHom.id_apply]
        show had_b7 M (b • (n * q.2.1).submatrix id φ) * a = _
        rw [had_smul_b7, Matrix.smul_mul] }

/-- Helper: the part `U ω`. -/
noncomputable def pieceW_b7 (U : Matrix T hid ℝ) :
    (Matrix T d ℝ × Matrix d r ℝ × Matrix hid d ℝ) →L[ℝ] Matrix T d ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => U * q.2.2
      map_add' := fun _ _ => Matrix.mul_add _ _ _
      map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem analyticOnNhd_pieceX_b7 {M : E → Matrix T hid ℝ} (hM : AnalyticOnNhd ℝ M Set.univ)
    (c : Matrix d hid ℝ) (a : Matrix hid d ℝ)
    (q : Matrix T d ℝ × Matrix d r ℝ × Matrix hid d ℝ) :
    AnalyticOnNhd ℝ (fun p => pieceX_b7 (M p) c a q) Set.univ :=
  analyticOnNhd_mul_b7 (analyticOnNhd_had_b7 hM analyticOnNhd_const) analyticOnNhd_const

theorem analyticOnNhd_pieceR_b7 {M : E → Matrix T hid ℝ} (hM : AnalyticOnNhd ℝ M Set.univ)
    {n : E → Matrix T d ℝ} (hn : AnalyticOnNhd ℝ n Set.univ) (φ : hid → r) (a : Matrix hid d ℝ)
    (q : Matrix T d ℝ × Matrix d r ℝ × Matrix hid d ℝ) :
    AnalyticOnNhd ℝ (fun p => pieceR_b7 (M p) (n p) φ a q) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (fun p => n p * q.2.1) Set.univ :=
    analyticOnNhd_mul_b7 hn analyticOnNhd_const
  have h2 : AnalyticOnNhd ℝ (fun p => (n p * q.2.1).submatrix id φ) Set.univ :=
    analyticOnNhd_of_entry_b7 fun t j => analyticOnNhd_entry_b7 h1 t (φ j)
  exact analyticOnNhd_mul_b7 (analyticOnNhd_had_b7 hM h2) analyticOnNhd_const

theorem analyticOnNhd_pieceW_b7 {U : E → Matrix T hid ℝ} (hU : AnalyticOnNhd ℝ U Set.univ)
    (q : Matrix T d ℝ × Matrix d r ℝ × Matrix hid d ℝ) :
    AnalyticOnNhd ℝ (fun p => pieceW_b7 (U p) q) Set.univ :=
  analyticOnNhd_mul_b7 hU analyticOnNhd_const

/-- Helper: the coefficients of `λ⁻¹ D₋ + D₀ + λ D₁`. -/
def laurent_b7 {F : Type*} (Dm D0 D1 : F) (a : ℤ) : F :=
  if a = 1 then D1 else if a = 0 then D0 else Dm

theorem sum_laurent_b7 {E₁ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Dm D0 D1 : E₁ →L[ℝ] F) (lam : ℝ) (q : E₁) :
    (∑ a ∈ ({-1, 0, 1} : Finset ℤ), lam ^ a • laurent_b7 Dm D0 D1 a) q
      = lam⁻¹ • Dm q + D0 q + lam • D1 q := by
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [laurent_b7, _root_.add_apply, _root_.smul_apply]
  norm_num
  exact (add_assoc _ _ _).symm

/-- Helper: the coefficients are analytic if the three parts are. -/
theorem analyticOnNhd_laurent_b7 {E₁ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Dm D0 D1 : E → E₁ →L[ℝ] F} {q : E₁}
    (hm : AnalyticOnNhd ℝ (fun p => Dm p q) Set.univ)
    (h0 : AnalyticOnNhd ℝ (fun p => D0 p q) Set.univ)
    (h1 : AnalyticOnNhd ℝ (fun p => D1 p q) Set.univ) (a : ℤ) :
    AnalyticOnNhd ℝ (fun p => laurent_b7 (Dm p) (D0 p) (D1 p) a q) Set.univ := by
  unfold laurent_b7
  split_ifs
  · exact h1
  · exact h0
  · exact hm

end Pieces

/-! ### Derivatives along lines -/

omit [Fintype T] in
/-- Helper: the derivative of a product along a line. -/
theorem hasDerivAt_mul_line_b7 {r : Type*} (n x : Matrix T d ℝ) (R ρ : Matrix d r ℝ)
    (t : T) (j : r) :
    HasDerivAt (fun τ : ℝ => ((n + τ • x) * (R + τ • ρ)) t j) ((x * R + n * ρ) t j) 0 := by
  have hl : ∀ a b : ℝ, HasDerivAt (fun τ : ℝ => a + τ * b) b 0 := fun a b => by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    rw [one_mul] at h
    exact h
  have h1 : HasDerivAt (fun τ : ℝ => ∑ i, (n t i + τ * x t i) * (R i j + τ * ρ i j))
      (∑ i, (x t i * (R i j + 0 * ρ i j) + (n t i + 0 * x t i) * ρ i j)) 0 :=
    HasDerivAt.fun_sum fun i _ => (hl _ _).fun_mul (hl _ _)
  refine h1.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  simp only [zero_mul, add_zero]
  rfl

omit [Fintype T] [Fintype d] in
/-- Helper: the derivative of `F(τ) (V + τ ω)` at `τ = 0`. -/
theorem hasDerivAt_mul_write_b7 {w : Type} [Fintype w] {F : ℝ → Matrix T w ℝ} {F' : Matrix T w ℝ}
    (hF : ∀ t j, HasDerivAt (fun τ => F τ t j) (F' t j) 0) (V ω : Matrix w d ℝ) (t : T) (i : d) :
    HasDerivAt (fun τ : ℝ => (F τ * (V + τ • ω)) t i) ((F' * V + F 0 * ω) t i) 0 := by
  have hl : ∀ a b : ℝ, HasDerivAt (fun τ : ℝ => a + τ * b) b 0 := fun a b => by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    rw [one_mul] at h
    exact h
  have h1 : HasDerivAt (fun τ : ℝ => ∑ j, F τ t j * (V j i + τ * ω j i))
      (∑ j, (F' t j * (V j i + 0 * ω j i) + F 0 t j * ω j i)) 0 :=
    HasDerivAt.fun_sum fun j _ => (hF t j).fun_mul (hl _ _)
  refine h1.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  simp only [zero_mul, add_zero]
  rfl

/-! ### The outputs, and the derivative in the input -/

section Out

variable {hid : Type} [Fintype hid]

/-- Helper: for a matrix `a` of rank `d` and numbers `Z_{tj} ≠ 0`, the map `y ↦ (Z ⊙ y) a` is
open. -/
theorem isOpenMap_had_mul_b7 [DecidableEq d] {a : Matrix hid d ℝ} (ha : a.rank = Fintype.card d)
    {Z : Matrix T hid ℝ} (hZ : ∀ t j, Z t j ≠ 0) :
    IsOpenMap fun y : Matrix T hid ℝ => had_b7 Z y * a := by
  classical
  obtain ⟨a', ha'⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.1
    (Matrix.vecMul_surjective_iff_rank_eq_card.2 ha)
  let l : Matrix T hid ℝ →L[ℝ] Matrix T d ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun y => had_b7 Z y * a
      map_add' := fun p q => by
        rw [had_add_b7, Matrix.add_mul]
      map_smul' := fun b q => by
        rw [had_smul_b7, Matrix.smul_mul, RingHom.id_apply] }
  refine l.isOpenMap fun y => ⟨Matrix.of fun t j => (Z t j)⁻¹ * (y * a') t j, ?_⟩
  have h1 : had_b7 Z (Matrix.of fun t j => (Z t j)⁻¹ * (y * a') t j) = y * a' := by
    ext t j
    exact mul_inv_cancel_left₀ (hZ t j) _
  show had_b7 Z _ * a = y
  rw [h1, Matrix.mul_assoc, ha', Matrix.mul_one]

omit [Fintype T] in
/-- Helper: the condition "only `Rad` is mapped into `Rad`" at the hidden state with the rows `1`,
for all tokens. -/
theorem eq_zero_of_rad_b7 [DecidableEq d] {z : Bool} {π : hid → d} (hπ : Function.Surjective π)
    (A₀ : (d → ℝ) ≃L[ℝ] (d → ℝ)) {ω p q r : hid → ℝ} (hω : ∀ j, 0 < ω j) (hp : ∀ j, 0 < p j)
    (hq : ∀ j, 0 ≤ q j) (hr : ∀ j, 0 < r j) {X : Matrix T d ℝ} {M M' : Matrix T hid ℝ}
    (hM : ∀ t j, M t j = p j * X t (π j) + q j * ∑ i, X t i) (hM' : ∀ t j, M' t j = r j)
    (hX : z = true → ∀ t, X t ⬝ᵥ (1 : d → ℝ) = 0)
    (h : Rad0 z (M' * writeRow_b7 π A₀ ω) (M * writeRow_b7 π A₀ ω)) : X = 0 := by
  funext t
  obtain ⟨s, h1, h2⟩ := h t
  have e1 : M t = fun j => p j * X t (π j) + q j * ∑ i, X t i := funext (hM t)
  have e2 : M' t = r := funext (hM' t)
  have h3 : M t ᵥ* writeRow_b7 π A₀ ω = s • (M' t ᵥ* writeRow_b7 π A₀ ω) := h1
  rw [e1, e2] at h3
  refine eq_zero_of_writeRow_b7 hπ A₀ hω hp hq hr h3 ?_
  cases z
  · exact Or.inr (h2 rfl)
  · refine Or.inl ?_
    have h4 := hX rfl t
    rwa [dotProduct_one] at h4

end Out

/-! ### `tanh` -/

variable [DecidableEq d]

omit [Fintype T] [Fintype d] [DecidableEq d] in
/-- Helper: the map of an MLP block, in the names of the hidden units. -/
theorem mlp_f_eq_b7 {A : Arch T d L} {k : Fin L} {σ : ℝ → ℝ} {hid : Type}
    (hb : IsMlpBlock A k σ hid) (M : Matrix T (A.r k) ℝ) :
    A.f k M = ((M.submatrix id hb.er.symm).map σ).submatrix id hb.ew := by
  ext t p
  rw [hb.f_eq]
  rfl

omit [DecidableEq d] in
/-- Helper: `M ↦ σ(M)`, entry by entry, is analytic if `σ` is. -/
theorem analyticOnNhd_map_b7 {r : Type} [Fintype r] {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ Set.univ) :
    AnalyticOnNhd ℝ (fun M : Matrix T r ℝ => M.map σ) Set.univ :=
  analyticOnNhd_of_entry_b7 fun t j => hσ.comp (analyticOnNhd_entry_b7 analyticOnNhd_id t j)
    (Set.mapsTo_univ _ _)

omit [Fintype T] [DecidableEq d] in
/-- Helper: the derivative of the output of an MLP block along a line. -/
theorem hasDerivAt_mlp_b7 {hid : Type} [Fintype hid] {σ σ' : ℝ → ℝ}
    (hσ : ∀ x, HasDerivAt σ (σ' x) x) (n x : Matrix T d ℝ) (R ρ : Matrix d hid ℝ)
    (V ω : Matrix hid d ℝ) (t : T) (i : d) :
    HasDerivAt (fun τ : ℝ => (((n + τ • x) * (R + τ • ρ)).map σ * (V + τ • ω)) t i)
      (((Matrix.of fun t j => σ' ((n * R) t j) * (x * R + n * ρ) t j) * V
        + (n * R).map σ * ω) t i) 0 := by
  have h0 : (n + (0 : ℝ) • x) * (R + (0 : ℝ) • ρ) = n * R := by
    rw [zero_smul, zero_smul, add_zero, add_zero]
  have h1 := hasDerivAt_mul_write_b7
    (F := fun τ : ℝ => ((n + τ • x) * (R + τ • ρ)).map σ)
    (F' := Matrix.of fun t j => σ' ((n * R) t j) * (x * R + n * ρ) t j) (fun t j => by
      have h2 := hasDerivAt_mul_line_b7 n x R ρ t j
      exact HasDerivAt.comp_of_eq (0 : ℝ) (hσ _) h2 (by rw [h0])) V ω t i
  simp only [h0] at h1
  exact h1

/-- **A `tanh` block has the data of the step** around every hidden state with equal rows `v' ≠ 0`,
with `N = g`. -/
theorem nonempty_blockData_tanh [Nonempty T] {A : Arch T d L} {k : Fin L} (z : Bool) (hid : Type)
    [Fintype hid] (hb : IsMlpBlock A k Real.tanh hid) (hd : 2 ≤ Fintype.card d)
    (hW : Fintype.card d ≤ Fintype.card hid) (v' : d → ℝ) (hv' : v' ≠ 0) (O : Set (Matrix T d ℝ))
    (hO : O ∈ 𝓝 (rowsEq T v')) : Nonempty (BlockData A k z (symDim z d) O) := by
  classical
  have hdn : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights: `v = 1`, `c_j = e_{π j} + μ_j 1`, and `a_j` with `∑ a_j = v'`
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hW
  obtain ⟨π, hπ⟩ : ∃ π : hid → d, Function.Surjective π :=
    ⟨_, Function.invFun_surjective ι.injective⟩
  obtain ⟨μ, hμ0, hμ⟩ := exists_mu_b7 hid
  obtain ⟨A₀, hA₀⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (one_ne_zero : (1 : d → ℝ) ≠ 0) hv'
  obtain ⟨c, hcdef⟩ : ∃ c, c = readCol_b7 π μ := ⟨_, rfl⟩
  have hω : ∀ j : hid, (0 : ℝ) < (fun _ => 1) j := fun _ => one_pos
  obtain ⟨a, hadef⟩ : ∃ a, a = writeRow_b7 π A₀ (fun _ => 1) := ⟨_, rfl⟩
  have har : a.rank = Fintype.card d := hadef ▸ rank_writeRow_b7 hπ A₀ hω
  have ha0 : ∀ j, a j ≠ 0 := hadef ▸ writeRow_ne_zero_b7 π A₀ hω
  have hv : (1 : d → ℝ) ⬝ᵥ 1 = Fintype.card d := by simp
  have hc : ∀ j, 0 < ((1 : d → ℝ) ᵥ* c) j := fun j => by
    rw [hcdef, vecMul_readCol_b7]
    have := hμ0 j
    simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    positivity
  have hc0 : ∀ j, (fun i => c i j) ≠ 0 := fun j h => by
    have h1 : ((1 : d → ℝ) ᵥ* c) j = (1 : d → ℝ) ⬝ᵥ fun i => c i j := rfl
    have h2 := hc j
    rw [h1, h, dotProduct_zero] at h2
    exact lt_irrefl _ h2
  -- the derivative of the output, `λ (1 - y²) (u c) a + ((1 - y²) (n ρ) a + y ω)`
  let M₁ : Matrix T d ℝ × Matrix T hid ℝ → Matrix T hid ℝ := fun p =>
    Matrix.of fun t j => 1 - p.2 t j ^ 2
  let dot : ℤ → Matrix T d ℝ × Matrix T hid ℝ →
      (Matrix T d ℝ × Matrix d hid ℝ × Matrix hid d ℝ) →L[ℝ] Matrix T d ℝ := fun b p =>
    laurent_b7 0 (pieceR_b7 (M₁ p) p.1 id a + pieceW_b7 p.2) (pieceX_b7 (M₁ p) c a) b
  have hdotE : ∀ lam : ℝ, 0 < lam → ∀ p q, (∑ b ∈ ({-1, 0, 1} : Finset ℤ), lam ^ b • dot b p) q
      = dotTanh c a lam p q := fun lam _ p q => by
    refine (sum_laurent_b7 _ _ _ lam q).trans ?_
    ext t i
    show lam⁻¹ * 0 + ((∑ j, (1 - p.2 t j ^ 2) * (p.1 * q.2.1) t j * a j i) + (p.2 * q.2.2) t i)
      + lam * ∑ j, (1 - p.2 t j ^ 2) * (q.1 * c) t j * a j i
      = (∑ j, (1 - p.2 t j ^ 2) * ((q.1 * (lam • c)) t j + (p.1 * q.2.1) t j) * a j i)
        + (p.2 * q.2.2) t i
    have h1 : ∑ j, (1 - p.2 t j ^ 2) * ((q.1 * (lam • c)) t j + (p.1 * q.2.1) t j) * a j i
        = lam * (∑ j, (1 - p.2 t j ^ 2) * (q.1 * c) t j * a j i)
          + ∑ j, (1 - p.2 t j ^ 2) * (p.1 * q.2.1) t j * a j i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h1]
    ring
  have hfst : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Matrix T hid ℝ => p.1) Set.univ :=
    analyticOnNhd_fst
  have hsnd : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × Matrix T hid ℝ => p.2) Set.univ :=
    analyticOnNhd_snd
  have hM₁ : AnalyticOnNhd ℝ M₁ Set.univ := analyticOnNhd_of_entry_b7 fun t j =>
    analyticOnNhd_const.sub ((analyticOnNhd_entry_b7 hsnd t j).pow 2)
  have hread : ∀ (n : Matrix T d ℝ) (lam : ℝ) t j, (n * (lam • c)) t j = lam * (n * c) t j :=
    fun n lam t j => by rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  have hmap : ∀ (n : Matrix T d ℝ) (lam : ℝ), (n * (lam • c)).map Real.tanh
      = Matrix.of fun t j => Real.tanh (lam * (n * c) t j) := fun n lam => by
    ext t j
    exact congrArg Real.tanh (hread n lam t j)
  refine nonempty_blockData_of_units_b7 z hb.er hb.ew (analyticOnNhd_map_b7 analyticOnNhd_tanh)
    (mlp_f_eq_b7 hb) (Matrix.of fun _ _ => (1 : ℝ) : Matrix T hid ℝ) hv hc hO
    (fun lam => lam • c) (fun _ => a)
    (fun lam n => Matrix.of fun t j => Real.tanh (lam * (n * c) t j))
    (out := fun p => p.2 * a) (analyticOnNhd_mul_b7 hsnd analyticOnNhd_const) ?_ {-1, 0, 1} dot
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the output at `y = 1`
    funext t
    show (fun _ : hid => (1 : ℝ)) ᵥ* a = v'
    have h1 := sum_mul_writeRow_b7 hπ A₀ hω 1
    rw [hA₀] at h1
    rw [hadef, ← h1]
    have h2 : (fun _ : hid => (1 : ℝ)) = fun j => (1 : ℝ) * (1 : d → ℝ) (π j) :=
      funext fun _ => (mul_one _).symm
    rw [h2]
  · intro b _ q
    refine analyticOnNhd_laurent_b7 analyticOnNhd_const ?_ (analyticOnNhd_pieceX_b7 hM₁ c a q) b
    exact (analyticOnNhd_pieceR_b7 hM₁ hfst id a q).add (analyticOnNhd_pieceW_b7 hsnd q)
  · intro lam _ n
    exact congrArg (fun y : Matrix T hid ℝ => y * a) (hmap n lam)
  · intro lam hlam n q t i
    have h1 := hasDerivAt_mlp_b7 hasDerivAt_tanh n q.1 (lam • c) q.2.1 a q.2.2 t i
    simp only [hread, hmap] at h1
    refine h1.congr_deriv (Eq.symm ?_)
    exact congrFun (congrFun (hdotE lam hlam (n, _) q) t) i
  · intro B hB hB0 δ hδ hBδ W hWo hWc hW1
    exact freeFamily_tanh z hd c (hcdef ▸ linearIndependent_readCol_b7 π hμ) B hB hB0 δ hδ hBδ W
      hWo hWc hW1
  · -- `y ↦ y a` is open
    intro W hWo
    have h1 := isOpenMap_had_mul_b7 har (Z := (Matrix.of fun _ _ => 1 : Matrix T hid ℝ))
      (fun _ _ => one_ne_zero) W hWo
    have h2 : (fun y : Matrix T hid ℝ => had_b7 (Matrix.of fun _ _ => 1) y * a)
        = fun y => y * a := funext fun y => by
      have h3 : had_b7 (Matrix.of fun _ _ => 1) y = y := by
        ext t j
        exact one_mul _
      rw [h3]
    rw [h2] at h1
    exact h1
  · -- all `y_{tj}` equal to a number a little below `1`
    intro W hWo hW1
    obtain ⟨s, hs0, hs1, hsW⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧
        (Matrix.of fun _ _ => 1 - s : Matrix T hid ℝ) ∈ W := by
      have h1 : Continuous fun s : ℝ => (Matrix.of fun _ _ => 1 - s : Matrix T hid ℝ) :=
        continuous_pi fun _ => continuous_pi fun _ => continuous_const.sub continuous_id
      have h2 : ∀ᶠ s in 𝓝 (0 : ℝ), (Matrix.of fun _ _ => 1 - s : Matrix T hid ℝ) ∈ W := by
        refine h1.continuousAt.eventually_mem (hWo.mem_nhds ?_)
        simpa only [sub_zero] using hW1
      obtain ⟨s, h3, h4⟩ := (((h2.and (gt_mem_nhds (zero_lt_one' ℝ))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
      exact ⟨s, h4, h3.2, h3.1⟩
    refine ⟨1, one_pos, _, hsW, fun X hX h => ?_⟩
    rw [hdotE 1 one_pos] at h
    have h1 : dotTanh c a 1 (rowsEq T 1, Matrix.of fun _ _ => 1 - s) (X, 0, 0)
        = (Matrix.of fun t j => (1 - (1 - s) ^ 2) * (X * c) t j) * a := by
      show (Matrix.of fun t j => (1 - (1 - s) ^ 2) * (X * ((1 : ℝ) • c)
        + rowsEq T 1 * (0 : Matrix d hid ℝ) : Matrix T hid ℝ) t j) * a
        + _ * (0 : Matrix hid d ℝ) = _
      rw [Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero, one_smul]
    rw [h1, hadef] at h
    have h2 : 0 < 1 - (1 - s) ^ 2 := by nlinarith
    refine eq_zero_of_rad_b7 hπ A₀ (p := fun _ => 1 - (1 - s) ^ 2)
      (q := fun j => (1 - (1 - s) ^ 2) * μ j) (r := fun _ => 1 - s) hω (fun _ => h2)
      (fun j => (mul_pos h2 (hμ0 j)).le) (fun _ => by linarith) (fun t j => ?_) (fun _ _ => rfl)
      hX h
    show (1 - (1 - s) ^ 2) * (X t ᵥ* c) j = _
    rw [hcdef, vecMul_readCol_b7]
    ring
  · intro B W hBo hBc hBn hB0 hWo hWn hBW
    refine ⟨1, one_pos, ?_⟩
    have h1 : (fun p q => (∑ b ∈ ({-1, 0, 1} : Finset ℤ), (1 : ℝ) ^ b • dot b p) q)
        = dotTanh c a 1 := funext fun p => funext fun q => hdotE 1 one_pos p q
    rw [h1]
    obtain ⟨h, hh⟩ := hBn
    exact freeCount_tanh z hd c a hc0 ha0 har 1 one_pos B hBo hBc ⟨h, hh⟩ hB0 W hWo hWn O
      fun y hy => hBW h hh y hy

/-! ### GELU -/

omit [Fintype T] [DecidableEq d] in
/-- Helper: the derivative of the output of a GELU block in the input, at `P = 1`, `f = 0`,
`λ = 1`. -/
private theorem dotGelu_limit_b7 {hid : Type} [Fintype hid] (c : Matrix d hid ℝ)
    (a : Matrix hid d ℝ) (n X : Matrix T d ℝ) :
    dotGelu c a 1 (n, (Matrix.of fun _ _ => 1, 0)) (X, 0, 0) = (X * c) * a := by
  have e1 : n * (0 : Matrix d hid ℝ) = 0 := Matrix.mul_zero _
  have e2 : scaledUnits c n (Matrix.of fun _ _ => 1) * (0 : Matrix hid d ℝ) = 0 :=
    Matrix.mul_zero _
  ext t i
  show (∑ j, ((1 : ℝ) + 1 * (n * c) t j * 0)
      * ((X * c) t j + (1 : ℝ)⁻¹ * (n * (0 : Matrix d hid ℝ)) t j) * a j i)
    + 1 * (scaledUnits c n (Matrix.of fun _ _ => 1) * (0 : Matrix hid d ℝ)) t i
      = ∑ j, (X * c) t j * a j i
  rw [e1, e2]
  have e3 : ∀ j, (0 : Matrix T hid ℝ) t j = 0 := fun _ => rfl
  have e4 : (0 : Matrix T d ℝ) t i = 0 := rfl
  rw [e4, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e3]
  ring

/-- **A GELU block has the data of the step,** with `N = g`. -/
theorem nonempty_blockData_gelu [Nonempty T] {A : Arch T d L} {k : Fin L} (z : Bool) (hid : Type)
    [Fintype hid] (hb : IsMlpBlock A k gelu hid) (hd : 2 ≤ Fintype.card d)
    (hW : Fintype.card d ≤ Fintype.card hid) (v' : d → ℝ) (hv' : v' ≠ 0) (O : Set (Matrix T d ℝ))
    (hO : O ∈ 𝓝 (rowsEq T v')) : Nonempty (BlockData A k z (symDim z d) O) := by
  classical
  have hdn : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the weights: `v = 1`, `c_j = e_{π j} + μ_j 1`, and `a_j` with `∑ (v c_j) a_j = v'`
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hW
  obtain ⟨π, hπ⟩ : ∃ π : hid → d, Function.Surjective π :=
    ⟨_, Function.invFun_surjective ι.injective⟩
  obtain ⟨μ, hμ0, hμ⟩ := exists_mu_b7 hid
  obtain ⟨A₀, hA₀⟩ := SeparatingDual.exists_continuousLinearEquiv_apply_eq (R := ℝ)
    (one_ne_zero : (1 : d → ℝ) ≠ 0) hv'
  obtain ⟨c, hcdef⟩ : ∃ c, c = readCol_b7 π μ := ⟨_, rfl⟩
  have hc : ∀ j, 0 < ((1 : d → ℝ) ᵥ* c) j := fun j => by
    rw [hcdef, vecMul_readCol_b7]
    have := hμ0 j
    simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    positivity
  obtain ⟨a, hadef⟩ : ∃ a, a = writeRow_b7 π A₀ ((1 : d → ℝ) ᵥ* c) := ⟨_, rfl⟩
  have har : a.rank = Fintype.card d := hadef ▸ rank_writeRow_b7 hπ A₀ hc
  have ha0 : ∀ j, a j ≠ 0 := hadef ▸ writeRow_ne_zero_b7 π A₀ hc
  have hv : (1 : d → ℝ) ⬝ᵥ 1 = Fintype.card d := by simp
  have hc0 : ∀ j, (fun i => c i j) ≠ 0 := fun j h => by
    have h1 : ((1 : d → ℝ) ᵥ* c) j = (1 : d → ℝ) ⬝ᵥ fun i => c i j := rfl
    have h2 := hc j
    rw [h1, h, dotProduct_zero] at h2
    exact lt_irrefl _ h2
  -- the derivative of the output, by powers of `λ`, with `zP = z ⊙ P` and `zf = z ⊙ f`
  let zP : Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ) → Matrix T hid ℝ := fun p =>
    scaledUnits c p.1 p.2.1
  let zf : Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ) → Matrix T hid ℝ := fun p =>
    scaledUnits c p.1 p.2.2
  let dot : ℤ → Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ) →
      (Matrix T d ℝ × Matrix d hid ℝ × Matrix hid d ℝ) →L[ℝ] Matrix T d ℝ := fun b p =>
    laurent_b7 (pieceR_b7 p.2.1 p.1 id a) (pieceX_b7 p.2.1 c a + pieceR_b7 (zf p) p.1 id a)
      (pieceX_b7 (zf p) c a + pieceW_b7 (zP p)) b
  have hdotE : ∀ lam : ℝ, 0 < lam → ∀ p q, (∑ b ∈ ({-1, 0, 1} : Finset ℤ), lam ^ b • dot b p) q
      = dotGelu c a lam p q := fun lam hlam p q => by
    refine (sum_laurent_b7 _ _ _ lam q).trans ?_
    ext t i
    show lam⁻¹ * (∑ j, p.2.1 t j * (p.1 * q.2.1) t j * a j i)
      + ((∑ j, p.2.1 t j * (q.1 * c) t j * a j i)
        + ∑ j, (p.1 * c) t j * p.2.2 t j * (p.1 * q.2.1) t j * a j i)
      + lam * ((∑ j, (p.1 * c) t j * p.2.2 t j * (q.1 * c) t j * a j i) + (zP p * q.2.2) t i)
      = (∑ j, (p.2.1 t j + lam * (p.1 * c) t j * p.2.2 t j)
          * ((q.1 * c) t j + lam⁻¹ * (p.1 * q.2.1) t j) * a j i)
        + lam * (zP p * q.2.2) t i
    have h1 : ∑ j, (p.2.1 t j + lam * (p.1 * c) t j * p.2.2 t j)
          * ((q.1 * c) t j + lam⁻¹ * (p.1 * q.2.1) t j) * a j i
        = lam⁻¹ * (∑ j, p.2.1 t j * (p.1 * q.2.1) t j * a j i)
          + (∑ j, p.2.1 t j * (q.1 * c) t j * a j i)
          + (∑ j, (p.1 * c) t j * p.2.2 t j * (p.1 * q.2.1) t j * a j i)
          + lam * ∑ j, (p.1 * c) t j * p.2.2 t j * (q.1 * c) t j * a j i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
      linear_combination ((p.1 * c) t j * p.2.2 t j * (p.1 * q.2.1) t j * a j i) * h2
    rw [h1]
    ring
  have hfst : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ) => p.1)
      Set.univ := analyticOnNhd_fst
  have hP : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ) => p.2.1)
      Set.univ := analyticOnNhd_fst.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have hf : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ) => p.2.2)
      Set.univ := analyticOnNhd_snd.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  have hz : AnalyticOnNhd ℝ (fun p : Matrix T d ℝ × (Matrix T hid ℝ × Matrix T hid ℝ) => p.1 * c)
      Set.univ := analyticOnNhd_mul_b7 hfst analyticOnNhd_const
  have hzP : AnalyticOnNhd ℝ zP Set.univ := analyticOnNhd_had_b7 hz hP
  have hzf : AnalyticOnNhd ℝ zf Set.univ := analyticOnNhd_had_b7 hz hf
  have hread : ∀ (n : Matrix T d ℝ) (lam : ℝ) t j, (n * (lam • c)) t j = lam * (n * c) t j :=
    fun n lam t j => by rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
  -- `gelu(λ z) = λ z Φ(λ z)`
  have hmap : ∀ (n : Matrix T d ℝ) (lam : ℝ), (n * (lam • c)).map gelu
      = lam • scaledUnits c n (Matrix.of fun t j => gaussCdf (lam * (n * c) t j)) :=
    fun n lam => by
      ext t j
      show (n * (lam • c)) t j * gaussCdf ((n * (lam • c)) t j)
        = lam * ((n * c) t j * gaussCdf (lam * (n * c) t j))
      rw [hread, mul_assoc]
  refine nonempty_blockData_of_units_b7 z hb.er hb.ew (analyticOnNhd_map_b7 analyticOnNhd_gelu)
    (mlp_f_eq_b7 hb)
    ((Matrix.of fun _ _ => (1 : ℝ), 0) : Matrix T hid ℝ × Matrix T hid ℝ) hv hc hO
    (fun lam => lam • c) (fun lam => lam⁻¹ • a)
    (fun lam n => (Matrix.of fun t j => gaussCdf (lam * (n * c) t j),
      Matrix.of fun t j => gaussPdf (lam * (n * c) t j)))
    (out := fun p => zP p * a) (analyticOnNhd_mul_b7 hzP analyticOnNhd_const) ?_ {-1, 0, 1} dot
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the output at `P = 1`
    funext t
    show (fun j : hid => ((1 : d → ℝ) ᵥ* c) j * 1) ᵥ* a = v'
    rw [hadef]
    exact (sum_mul_writeRow_b7 hπ A₀ hc 1).trans hA₀
  · intro b _ q
    refine analyticOnNhd_laurent_b7 (analyticOnNhd_pieceR_b7 hP hfst id a q) ?_ ?_ b
    · exact (analyticOnNhd_pieceX_b7 hP c a q).add (analyticOnNhd_pieceR_b7 hzf hfst id a q)
    · exact (analyticOnNhd_pieceX_b7 hzf c a q).add (analyticOnNhd_pieceW_b7 hzP q)
  · intro lam hlam n
    refine (congrArg (fun y : Matrix T hid ℝ => y * (lam⁻¹ • a)) (hmap n lam)).trans ?_
    show (lam • scaledUnits c n _) * (lam⁻¹ • a) = scaledUnits c n _ * a
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
  · intro lam hlam n q t i
    have h1 := hasDerivAt_mlp_b7 hasDerivAt_gelu n q.1 (lam • c) q.2.1 (lam⁻¹ • a) q.2.2 t i
    simp only [hread, hmap] at h1
    refine h1.congr_deriv (Eq.symm ?_)
    refine (congrFun (congrFun (hdotE lam hlam (n, _) q) t) i).trans ?_
    show (∑ j, (gaussCdf (lam * (n * c) t j) + lam * (n * c) t j * gaussPdf (lam * (n * c) t j))
          * ((q.1 * c) t j + lam⁻¹ * (n * q.2.1) t j) * a j i)
        + (lam • (scaledUnits c n _ * q.2.2)) t i
      = (∑ j, (gaussCdf (lam * (n * c) t j) + lam * (n * c) t j * gaussPdf (lam * (n * c) t j))
          * ((q.1 * (lam • c)) t j + (n * q.2.1) t j) * (lam⁻¹ * a j i))
        + ((lam • scaledUnits c n _) * q.2.2) t i
    rw [Matrix.smul_mul]
    refine congrArg (fun x : ℝ => x + _) (Finset.sum_congr rfl fun j _ => ?_)
    rw [hread]
    have h2 : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam.ne'
    linear_combination (-(gaussCdf (lam * (n * c) t j)
      + lam * (n * c) t j * gaussPdf (lam * (n * c) t j)) * (q.1 * c) t j * a j i) * h2
  · intro B hB hB0 δ hδ hBδ W hWo hWc hW1
    exact freeFamily_gauss z hd c (hcdef ▸ outer_readCol_b7 hd π hμ) B hB hB0 δ hδ hBδ W
      hWo hWc hW1
  · -- `P ↦ (z ⊙ P) a` is open
    intro W hWo
    have h1 := isOpenMap_had_mul_b7 har (Z := (rowsEq T 1 * c : Matrix T hid ℝ))
      (fun _ j => (hc j).ne') _ (isOpenMap_fst W hWo)
    rw [Set.image_image] at h1
    exact h1
  · -- at `P = 1`, `f = 0`
    intro W hWo hW1
    refine ⟨1, one_pos, _, hW1, fun X hX h => ?_⟩
    rw [hdotE 1 one_pos] at h
    have h1 : dotGelu c a 1 (rowsEq T 1, (Matrix.of fun _ _ => 1, 0)) (X, 0, 0) = (X * c) * a :=
      dotGelu_limit_b7 c a _ X
    rw [h1, hadef] at h
    refine eq_zero_of_rad_b7 hπ A₀ (p := fun _ => 1) (q := μ) (r := (1 : d → ℝ) ᵥ* c) hc
      (fun _ => one_pos) (fun j => (hμ0 j).le) hc (fun t j => ?_) (fun t j => ?_) hX h
    · show (X t ᵥ* c) j = _
      rw [hcdef, vecMul_readCol_b7, one_mul]
    · exact mul_one _
  · intro B W hBo hBc hBn hB0 hWo hWn hBW
    refine ⟨1, one_pos, ?_⟩
    have h1 : (fun p q => (∑ b ∈ ({-1, 0, 1} : Finset ℤ), (1 : ℝ) ^ b • dot b p) q)
        = dotGelu c a 1 := funext fun p => funext fun q => hdotE 1 one_pos p q
    rw [h1]
    exact freeCount_gelu z hd c a hc0 ha0 har 1 one_pos B hBo hBc hBn hB0 W hWo hWn O hBW

end Skips
