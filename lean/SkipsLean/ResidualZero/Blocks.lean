import SkipsLean.ResidualZero.Defs
import SkipsLean.ResidualZero.Units
import SkipsLean.ResidualZero.Heads
import SkipsLean.PositionDepth.Theorem

/-!
# The directions left on the spheres, for networks of attention and MLP blocks

For one choice of weights the space `sphereDirs` is that of the symmetries inside the blocks: `0`
for `tanh` and GELU blocks, one dimension for every hidden unit of SwiGLU and GeGLU blocks, and
`c + d_h²` for every attention head. First take inputs with equal tokens: there the attention blocks
of the wide block contribute a fixed matrix, and `ResidualZero/Units.lean` settles the hidden units
of all blocks together. What is left is the condition of `ResidualZero/Heads.lean` on the heads of
all blocks together.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

universe u

section Common

variable {T d : Type*} {L : ℕ} [Fintype T] [Fintype d]

/-! ### The derivative of one block along its read and its write -/

/-- Helper: the derivative of `s ↦ f(n (R + s ρ)) (W + s ω)` at `s = 0`. -/
private noncomputable def blockDot_rz5 {r w : Type} [Fintype r] [Fintype w]
    (f : Matrix T r ℝ → Matrix T w ℝ) (n : Matrix T d ℝ) (R ρ : Matrix d r ℝ)
    (W ω : Matrix w d ℝ) : Matrix T d ℝ :=
  fderiv ℝ f (n * R) (n * ρ) * W + f (n * R) * ω

/-- Helper: `blockDot_rz5` is this derivative. -/
private theorem hasDerivAt_block_rz5 {r w : Type} [Fintype r] [Fintype w]
    {f : Matrix T r ℝ → Matrix T w ℝ} (hf : Differentiable ℝ f) (n : Matrix T d ℝ)
    (R ρ : Matrix d r ℝ) (W ω : Matrix w d ℝ) (t : T) (i : d) :
    HasDerivAt (fun s : ℝ => (f (n * (R + s • ρ)) * (W + s • ω)) t i)
      (blockDot_rz5 f n R ρ W ω t i) 0 := by
  -- the argument of `f` moves along a line
  have hl : HasDerivAt (fun s : ℝ => n * R + s • (n * ρ)) (n * ρ) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (n * ρ)).const_add (n * R)
    rw [one_smul] at h
    exact h
  have h1 := (hf (n * R)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl
    (by rw [zero_smul, add_zero])
  have h2 : ∀ s : ℝ, n * (R + s • ρ) = n * R + s • (n * ρ) := fun s => by
    rw [Matrix.mul_add, Matrix.mul_smul]
  have h3 := hasDerivAt_mul_write_b7 (F := fun s : ℝ => f (n * R + s • (n * ρ)))
    (F' := fderiv ℝ f (n * R) (n * ρ))
    (fun t j => hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 t) j) W ω t i
  simp only [zero_smul, add_zero] at h3
  simp only [h2]
  exact h3

/-- Helper: the derivative of a block of a sum of architectures is the sum of the derivatives of the
two blocks. -/
private theorem blockDot_sum_rz5 (A B : Arch T d L) (ℓ : Fin L) (hA : Differentiable ℝ (A.f ℓ))
    (hB : Differentiable ℝ (B.f ℓ)) (n : Matrix T d ℝ) (R ρ : Matrix d (A.r ℓ ⊕ B.r ℓ) ℝ)
    (W ω : Matrix (A.w ℓ ⊕ B.w ℓ) d ℝ) :
    blockDot_rz5 ((A.sum B).f ℓ) n R ρ W ω
      = blockDot_rz5 (A.f ℓ) n (R.submatrix id Sum.inl) (ρ.submatrix id Sum.inl)
          (W.submatrix Sum.inl id) (ω.submatrix Sum.inl id)
        + blockDot_rz5 (B.f ℓ) n (R.submatrix id Sum.inr) (ρ.submatrix id Sum.inr)
          (W.submatrix Sum.inr id) (ω.submatrix Sum.inr id) := by
  ext t i
  have h0 := hasDerivAt_block_rz5 (differentiable_f_sum hA hB) n R ρ W ω t i
  have h1 := (hasDerivAt_block_rz5 hA n (R.submatrix id Sum.inl) (ρ.submatrix id Sum.inl)
    (W.submatrix Sum.inl id) (ω.submatrix Sum.inl id) t i).fun_add
    (hasDerivAt_block_rz5 hB n (R.submatrix id Sum.inr) (ρ.submatrix id Sum.inr)
    (W.submatrix Sum.inr id) (ω.submatrix Sum.inr id) t i)
  refine h0.unique (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  exact congrFun (congrFun (f_sum_mul A B ℓ n (R + s • ρ) (W + s • ω)) t) i

/-! ### Hidden units -/

/-- Helper: row `t` of the derivative of a block of hidden units. -/
private theorem blockDot_mlp_rz5 {hid : Type} [Fintype hid] {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ Set.univ) (n : Matrix T d ℝ) (R ρ : Matrix d hid ℝ)
    (W ω : Matrix hid d ℝ) (t : T) :
    blockDot_rz5 (fun M : Matrix T hid ℝ => M.map σ) n R ρ W ω t
      = ∑ j, ((deriv σ (n t ⬝ᵥ fun i => R i j) * (n t ⬝ᵥ fun i => ρ i j)) • W j
          + σ (n t ⬝ᵥ fun i => R i j) • ω j) := by
  funext i
  have hf : Differentiable ℝ (fun M : Matrix T hid ℝ => M.map σ) := fun M =>
    (analyticOnNhd_map_b7 hσ M (Set.mem_univ _)).differentiableAt
  have h1 := hasDerivAt_mlp_b7 (fun x => (hσ x (Set.mem_univ _)).differentiableAt.hasDerivAt)
    n 0 R ρ W ω t i
  simp only [smul_zero, add_zero, Matrix.zero_mul, zero_add] at h1
  refine ((hasDerivAt_block_rz5 hf n R ρ W ω t i).unique h1).trans ?_
  rw [Finset.sum_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  rfl

/-- Helper: row `t` of the derivative of a block of gated hidden units. -/
private theorem blockDot_gated_rz5 {hid : Type} [Fintype hid] {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ Set.univ) (n : Matrix T d ℝ) (R ρ : Matrix d (hid ⊕ hid) ℝ)
    (W ω : Matrix hid d ℝ) (t : T) :
    blockDot_rz5 (fun M : Matrix T (hid ⊕ hid) ℝ =>
        (Matrix.of fun t i => σ (M t (Sum.inl i)) * M t (Sum.inr i) : Matrix T hid ℝ)) n R ρ W ω t
      = ∑ j, ((deriv σ (n t ⬝ᵥ fun i => R i (Sum.inl j)) * (n t ⬝ᵥ fun i => ρ i (Sum.inl j))
              * (n t ⬝ᵥ fun i => R i (Sum.inr j))
            + σ (n t ⬝ᵥ fun i => R i (Sum.inl j)) * (n t ⬝ᵥ fun i => ρ i (Sum.inr j))) • W j
          + (σ (n t ⬝ᵥ fun i => R i (Sum.inl j)) * (n t ⬝ᵥ fun i => R i (Sum.inr j))) • ω j) := by
  funext i
  have hf : Differentiable ℝ (fun M : Matrix T (hid ⊕ hid) ℝ =>
      (Matrix.of fun t i => σ (M t (Sum.inl i)) * M t (Sum.inr i) : Matrix T hid ℝ)) := fun M =>
    (analyticOnNhd_of_entry_b7 (fun t j => (hσ.comp (analyticOnNhd_entry_b7 analyticOnNhd_id t
      (Sum.inl j)) (Set.mapsTo_univ _ _)).mul (analyticOnNhd_entry_b7 analyticOnNhd_id t
      (Sum.inr j))) M (Set.mem_univ _)).differentiableAt
  -- the entries of `n (R + s ρ)` and their derivatives
  have h0 : n * (R + (0 : ℝ) • ρ) = n * R := by rw [zero_smul, add_zero]
  have hl : ∀ t j, HasDerivAt (fun s : ℝ => (n * (R + s • ρ)) t j) ((n * ρ) t j) 0 := fun t j => by
    have h := hasDerivAt_mul_line_b7 n 0 R ρ t j
    simp only [smul_zero, add_zero, Matrix.zero_mul, zero_add] at h
    exact h
  have h1 := hasDerivAt_mul_write_b7
    (F := fun s : ℝ => (Matrix.of fun t j => σ ((n * (R + s • ρ)) t (Sum.inl j))
        * (n * (R + s • ρ)) t (Sum.inr j) : Matrix T hid ℝ))
    (F' := Matrix.of fun t j => deriv σ ((n * R) t (Sum.inl j)) * (n * ρ) t (Sum.inl j)
            * (n * R) t (Sum.inr j)
          + σ ((n * R) t (Sum.inl j)) * (n * ρ) t (Sum.inr j)) (fun t j => by
      have h4 : HasDerivAt (fun s : ℝ => σ ((n * (R + s • ρ)) t (Sum.inl j)))
          (deriv σ ((n * R) t (Sum.inl j)) * (n * ρ) t (Sum.inl j)) 0 :=
        HasDerivAt.comp_of_eq (0 : ℝ) (hσ _ (Set.mem_univ _)).differentiableAt.hasDerivAt
          (hl t (Sum.inl j)) (by rw [h0])
      have h5 := h4.fun_mul (hl t (Sum.inr j))
      simp only [h0] at h5
      exact h5) W ω t i
  simp only [h0] at h1
  refine ((hasDerivAt_block_rz5 hf n R ρ W ω t i).unique h1).trans ?_
  rw [Finset.sum_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply,
    ← Finset.sum_add_distrib]
  rfl

variable {dIn dOut : Type*} [Fintype dIn] [Fintype dOut]

/-- Helper: the weights `θ` of the blocks of hidden units `B` are good at token `t`. If a direction
`ψ` and a matrix `M` move the output at every row `v` of the sphere by a multiple of `v`, then the
hidden units do not move the output at any `n`, and `ψ` is determined by the numbers `l ψ`, one for
every element of `U`. -/
private def GoodUnits_rz5 (B : Arch T d L) (t : T) (θ : Params B dIn dOut) {U : Type} [Fintype U]
    (l : Params B dIn dOut →ₗ[ℝ] U → ℝ) : Prop :=
  ∀ (ψ : Params B dIn dOut) (M : Matrix d d ℝ),
    (∀ v : d → ℝ, v ⬝ᵥ v = Fintype.card d → ∃ m : ℝ,
      v ᵥ* M + wideDir B θ ψ (rowsEq T v) t = m • v) →
    (∀ n t', wideDir B θ ψ n t' = 0) ∧
      (l ψ = 0 → (∀ ℓ, ψ.read ℓ = 0) ∧ ∀ ℓ, ψ.write ℓ = 0)

omit [Fintype dIn] [Fintype dOut] in
/-- Helper: `tanh` and GELU units have good weights, with no number left. -/
private theorem exists_goodUnits_mlp_rz5 [DecidableEq d] {hid : Fin L → Type}
    [∀ ℓ, Fintype (hid ℓ)] {σ : ℝ → ℝ} (hσ : σ = Real.tanh ∨ σ = gelu)
    (hd : 2 ≤ Fintype.card d) (χ : Matrix T d ℝ → Matrix T d ℝ) (t : T) :
    ∃ (θ : Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut)
      (l : Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut →ₗ[ℝ] Empty → ℝ),
      GoodUnits_rz5 (Arch.mlp (T := T) (d := d) σ χ hid) t θ l := by
  have hσa : AnalyticOnNhd ℝ σ Set.univ := by
    rcases hσ with rfl | rfl
    · exact analyticOnNhd_tanh
    · exact analyticOnNhd_gelu
  -- the weights of the hidden units of all blocks together
  obtain ⟨c, a, h⟩ := exists_units_sphere hd hσ (Σ ℓ, hid ℓ)
  refine ⟨⟨0, fun ℓ => Matrix.of fun i j => c ⟨ℓ, j⟩ i, fun ℓ => Matrix.of fun j => a ⟨ℓ, j⟩, 0⟩, 0,
    fun ψ M hψ => ?_⟩
  -- the derivative of the wide block, unit by unit
  have hrow : ∀ (n : Matrix T d ℝ) (t' : T), wideDir (Arch.mlp (T := T) (d := d) σ χ hid)
      (⟨0, fun ℓ => Matrix.of fun i j => c ⟨ℓ, j⟩ i, fun ℓ => Matrix.of fun j => a ⟨ℓ, j⟩, 0⟩ :
        Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut) ψ n t'
      = ∑ p : Σ ℓ, hid ℓ, ((deriv σ (n t' ⬝ᵥ c p) * (n t' ⬝ᵥ fun i => ψ.read p.1 i p.2)) • a p
          + σ (n t' ⬝ᵥ c p) • ψ.write p.1 p.2) := fun n t' => by
    rw [Fintype.sum_sigma]
    refine (Finset.sum_apply t' _ _).trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    exact blockDot_mlp_rz5 hσa n (Matrix.of fun i j => c ⟨ℓ, j⟩ i) (ψ.read ℓ)
      (Matrix.of fun j => a ⟨ℓ, j⟩) (ψ.write ℓ) t'
  obtain ⟨h1, h2⟩ := h (fun p i => ψ.read p.1 i p.2) (fun p => ψ.write p.1 p.2) M fun v hv => by
    obtain ⟨m, hm⟩ := hψ v hv
    rw [hrow] at hm
    exact ⟨m, hm⟩
  have h1' : ∀ p : Σ ℓ, hid ℓ, (fun i => ψ.read p.1 i p.2) = 0 := fun p => congrFun h1 p
  have h2' : ∀ p : Σ ℓ, hid ℓ, ψ.write p.1 p.2 = 0 := fun p => congrFun h2 p
  refine ⟨fun n t' => ?_, fun _ => ⟨fun ℓ => ?_, fun ℓ => ?_⟩⟩
  · rw [hrow]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [h1' p, h2' p, dotProduct_zero, mul_zero, zero_smul, smul_zero, add_zero]
  · ext i j
    exact congrFun (h1' ⟨ℓ, j⟩) i
  · funext j
    exact h2' ⟨ℓ, j⟩

omit [Fintype dIn] [Fintype dOut] in
/-- Helper: SwiGLU and GeGLU units have good weights, with one number left for every unit. -/
private theorem exists_goodUnits_gated_rz5 [DecidableEq d] {hid : Fin L → Type}
    [∀ ℓ, Fintype (hid ℓ)] {σ : ℝ → ℝ} (hσ : σ = silu ∨ σ = gelu)
    (hd : 2 ≤ Fintype.card d) (χ : Matrix T d ℝ → Matrix T d ℝ) (t : T) :
    ∃ (θ : Params (Arch.gated (T := T) (d := d) σ χ hid) dIn dOut)
      (l : Params (Arch.gated (T := T) (d := d) σ χ hid) dIn dOut →ₗ[ℝ] (Σ ℓ, hid ℓ) → ℝ),
      GoodUnits_rz5 (Arch.gated (T := T) (d := d) σ χ hid) t θ l := by
  have hσa : AnalyticOnNhd ℝ σ Set.univ := by
    rcases hσ with rfl | rfl
    · exact analyticOnNhd_silu
    · exact analyticOnNhd_gelu
  -- the weights of the hidden units of all blocks together
  obtain ⟨c, e, a, he, _, h⟩ := exists_gatedUnits_sphere hd hσ (Σ ℓ, hid ℓ)
  -- the number of a unit: `η_j ⬝ e_j`, which is `κ_j (e_j ⬝ e_j)` when `η_j = κ_j e_j`
  let l : Params (Arch.gated (T := T) (d := d) σ χ hid) dIn dOut →ₗ[ℝ] (Σ ℓ, hid ℓ) → ℝ :=
    { toFun := fun ψ p => (fun i => ψ.read p.1 i (Sum.inr p.2)) ⬝ᵥ e p
      map_add' := fun ψ ψ' => funext fun p => add_dotProduct _ _ _
      map_smul' := fun s ψ => funext fun p => smul_dotProduct s _ _ }
  refine ⟨⟨0, fun ℓ => Matrix.of fun i => Sum.elim (fun j => c ⟨ℓ, j⟩ i) fun j => e ⟨ℓ, j⟩ i,
    fun ℓ => Matrix.of fun j => a ⟨ℓ, j⟩, 0⟩, l, fun ψ M hψ => ?_⟩
  -- the derivative of the wide block, unit by unit
  have hrow : ∀ (n : Matrix T d ℝ) (t' : T), wideDir (Arch.gated (T := T) (d := d) σ χ hid)
      (⟨0, fun ℓ => Matrix.of fun i => Sum.elim (fun j => c ⟨ℓ, j⟩ i) fun j => e ⟨ℓ, j⟩ i,
        fun ℓ => Matrix.of fun j => a ⟨ℓ, j⟩, 0⟩ :
        Params (Arch.gated (T := T) (d := d) σ χ hid) dIn dOut) ψ n t'
      = ∑ p : Σ ℓ, hid ℓ, ((deriv σ (n t' ⬝ᵥ c p)
              * (n t' ⬝ᵥ fun i => ψ.read p.1 i (Sum.inl p.2)) * (n t' ⬝ᵥ e p)
            + σ (n t' ⬝ᵥ c p) * (n t' ⬝ᵥ fun i => ψ.read p.1 i (Sum.inr p.2))) • a p
          + (σ (n t' ⬝ᵥ c p) * (n t' ⬝ᵥ e p)) • ψ.write p.1 p.2) := fun n t' => by
    rw [Fintype.sum_sigma]
    refine (Finset.sum_apply t' _ _).trans (Finset.sum_congr rfl fun ℓ _ => ?_)
    exact blockDot_gated_rz5 hσa n
      (Matrix.of fun i => Sum.elim (fun j => c ⟨ℓ, j⟩ i) fun j => e ⟨ℓ, j⟩ i) (ψ.read ℓ)
      (Matrix.of fun j => a ⟨ℓ, j⟩) (ψ.write ℓ) t'
  obtain ⟨h1, h2⟩ := h (fun p i => ψ.read p.1 i (Sum.inl p.2))
    (fun p i => ψ.read p.1 i (Sum.inr p.2)) (fun p => ψ.write p.1 p.2) M fun v hv => by
      obtain ⟨m, hm⟩ := hψ v hv
      rw [hrow] at hm
      exact ⟨m, hm⟩
  have h1' : ∀ p : Σ ℓ, hid ℓ, (fun i => ψ.read p.1 i (Sum.inl p.2)) = 0 := fun p => congrFun h1 p
  have h2' : ∀ p : Σ ℓ, hid ℓ, ∃ κ : ℝ, (fun i => ψ.read p.1 i (Sum.inr p.2)) = κ • e p
      ∧ ψ.write p.1 p.2 = -κ • a p := h2
  refine ⟨fun n t' => ?_, fun hl => ?_⟩
  · -- along a rescaling the two terms cancel
    rw [hrow]
    refine Finset.sum_eq_zero fun p _ => ?_
    obtain ⟨κ, hη, hα⟩ := h2' p
    rw [h1' p, hη, hα, dotProduct_zero, mul_zero, zero_mul, zero_add, dotProduct_smul, smul_smul,
      ← add_smul, smul_eq_mul]
    have e0 : σ (n t' ⬝ᵥ c p) * (κ * (n t' ⬝ᵥ e p)) + σ (n t' ⬝ᵥ c p) * (n t' ⬝ᵥ e p) * -κ = 0 := by
      ring
    rw [e0, zero_smul]
  · -- the number of a unit is `κ_j (e_j ⬝ e_j)`, so `κ_j = 0`
    have h3 : ∀ p : Σ ℓ, hid ℓ, (fun i => ψ.read p.1 i (Sum.inr p.2)) = 0
        ∧ ψ.write p.1 p.2 = 0 := fun p => by
      obtain ⟨κ, hη, hα⟩ := h2' p
      have h4 : (fun i => ψ.read p.1 i (Sum.inr p.2)) ⬝ᵥ e p = 0 := congrFun hl p
      rw [hη, smul_dotProduct, smul_eq_mul] at h4
      have h5 : κ = 0 := (mul_eq_zero.1 h4).resolve_right fun h6 =>
        he p (dotProduct_self_eq_zero.1 h6)
      rw [hη, hα, h5, neg_zero, zero_smul, zero_smul]
      exact ⟨rfl, rfl⟩
    refine ⟨fun ℓ => ?_, fun ℓ => ?_⟩
    · ext i j
      rcases j with j | j
      · exact congrFun (h1' ⟨ℓ, j⟩) i
      · exact congrFun (h3 ⟨ℓ, j⟩).1 i
    · funext j
      exact (h3 ⟨ℓ, j⟩).2

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- Helper: a direction without components is `0`. -/
private theorem params_eq_zero_rz5 {A : Arch T d L} {ψ : Params A dIn dOut} (hE : ψ.E = 0)
    (hD : ψ.D = 0) (hr : ∀ ℓ, ψ.read ℓ = 0) (hw : ∀ ℓ, ψ.write ℓ = 0) : ψ = 0 := by
  obtain ⟨E, r, w, D⟩ := ψ
  obtain rfl : E = 0 := hE
  obtain rfl : D = 0 := hD
  obtain rfl : r = 0 := funext hr
  obtain rfl : w = 0 := funext hw
  rfl

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper: a network of hidden units with good weights has at most one dimension for every number
that is left. -/
private theorem finrank_sphereDirs_units_rz5 {B : Arch T d L} {t : T} {θ : Params B dIn dOut}
    {U : Type} [Fintype U] {l : Params B dIn dOut →ₗ[ℝ] U → ℝ} (h : GoodUnits_rz5 B t θ l) :
    Module.finrank ℝ (sphereDirs B θ) ≤ Fintype.card U := by
  have h1 : Function.Injective (l ∘ₗ (sphereDirs B θ).subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨ψ, hE, hD, hψ⟩ hl
    obtain ⟨-, h2⟩ := h ψ 0 fun v hv => by
      obtain ⟨m, hm⟩ := hψ (rowsEq T v) (fun _ => hv) t
      refine ⟨m, ?_⟩
      rw [Matrix.vecMul_zero, zero_add]
      exact hm
    obtain ⟨h3, h4⟩ := h2 hl
    exact Subtype.ext (params_eq_zero_rz5 hE hD h3 h4)
  exact (LinearMap.finrank_le_finrank_of_injective h1).trans (Module.finrank_pi ℝ).le

/-! ### Attention heads -/

section Heads

variable {sees : T → T → Prop} [DecidableRel sees] {H : Type*} [Fintype H] {b : H → T → T → ℝ}

/-- Helper: the line `τ ↦ a + τ b` has the velocity `b`. -/
private theorem hasDerivAt_line_rz5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : HasDerivAt (fun τ : ℝ => a + τ • b) b 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add a
  rw [one_smul] at h
  exact h

omit [Fintype T] [Fintype d] in
/-- Helper: the product rule for matrix-valued functions of one real variable. -/
private theorem hasDerivAt_matMul_rz5 {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ} {A' : Matrix m n ℝ} {B' : Matrix n p ℝ}
    {τ : ℝ} (hA : HasDerivAt A A' τ) (hB : HasDerivAt B B' τ) :
    HasDerivAt (fun s => A s * B s) (A' * B τ + A τ * B') τ := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun i => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivAt_pi.1 (hasDerivAt_pi.1 hA t) j).mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hB j) i)
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact h

omit [Fintype T] [Fintype d] in
/-- Helper: the transpose of a curve of matrices. -/
private theorem hasDerivAt_transpose_rz5 {m n : Type*} [Fintype m] [Fintype n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {τ : ℝ} (hA : HasDerivAt A A' τ) :
    HasDerivAt (fun s => (A s)ᵀ) A'ᵀ τ :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hasDerivAt_pi.1 (hasDerivAt_pi.1 hA j) i

omit [Fintype d] in
/-- Helper: **the derivative of the attention weights** along a curve of scores is `weightDot`. -/
private theorem hasDerivAt_attnWeights_rz5 {Z : ℝ → Matrix T T ℝ} {Z' : Matrix T T ℝ} {τ : ℝ}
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

omit [Fintype H] in
/-- Helper: **the derivative of the scores** along curves of `n` and `Γ_i(t, s)`; the bias is
constant. -/
private theorem hasDerivAt_pairScores_rz5 {n : ℝ → Matrix T d ℝ} {nd : Matrix T d ℝ}
    {Γ : ℝ → H → T → T → Matrix d d ℝ} {Γd : H → T → T → Matrix d d ℝ} {τ : ℝ}
    (hn : HasDerivAt n nd τ) (hΓ : ∀ i t s, HasDerivAt (fun σ => Γ σ i t s) (Γd i t s) τ) (i : H) :
    HasDerivAt (fun σ => pairScores (Γ σ i) (b i) (n σ)) (pairScoreDot (Γ τ) Γd nd (n τ) i) τ := by
  refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun s => ?_
  have h := (hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_matMul_rz5
    (hasDerivAt_matMul_rz5 hn (hΓ i t s)) (hasDerivAt_transpose_rz5 hn)) t) s).add_const (b i t s)
  refine HasDerivAt.congr_deriv h ?_
  show ((nd * Γ τ i t s + n τ * Γd i t s) * (n τ)ᵀ + n τ * Γ τ i t s * ndᵀ) t s
    = (nd * Γ τ i t s * (n τ)ᵀ) t s + (n τ * Γ τ i t s * ndᵀ) t s
      + (n τ * Γd i t s * (n τ)ᵀ) t s
  rw [Matrix.add_mul, Matrix.add_apply, Matrix.add_apply]
  ring

/-- Helper: **the derivative of the output of the heads** along curves of `n`, `Γ_i(t, s)` and `C_i`
is `pairHeadsDot`. -/
private theorem hasDerivAt_headsOut_rz5 {n : ℝ → Matrix T d ℝ} {nd : Matrix T d ℝ}
    {Γ : ℝ → H → T → T → Matrix d d ℝ} {C : ℝ → H → Matrix d d ℝ}
    {Γd : H → T → T → Matrix d d ℝ} {Cd : H → Matrix d d ℝ} {τ : ℝ} (hn : HasDerivAt n nd τ)
    (hΓ : ∀ i t s, HasDerivAt (fun σ => Γ σ i t s) (Γd i t s) τ)
    (hC : ∀ i, HasDerivAt (fun s => C s i) (Cd i) τ) :
    HasDerivAt (fun s => headsOut (C s) (pairWeights sees (Γ s) b (n s)) (n s))
      (pairHeadsDot (Γ τ) (C τ) Γd Cd (pairWeights sees (Γ τ) b (n τ)) nd (n τ)) τ := by
  unfold headsOut pairHeadsDot
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hP := hasDerivAt_attnWeights_rz5 (sees := sees) (hasDerivAt_pairScores_rz5 (b := b) hn hΓ i)
  have h := hasDerivAt_matMul_rz5 (hasDerivAt_matMul_rz5 hP hn) (hC i)
  refine h.congr_deriv ?_
  rw [Matrix.add_mul]
  rfl

/-- Helper: the derivative of an attention block with a kernel and a bias. -/
private theorem blockDot_attention_rz5 (sees : T → T → Prop) [DecidableRel sees]
    (χ : Matrix T d ℝ → Matrix T d ℝ) (H dh : Fin L → Type) [∀ ℓ, Fintype (H ℓ)]
    [∀ ℓ, Fintype (dh ℓ)] (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) (ℓ : Fin L) (n : Matrix T d ℝ)
    (R ρ : Matrix d (H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ))) ℝ) (W ω : Matrix (H ℓ × dh ℓ) d ℝ) :
    blockDot_rz5 ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ) n R ρ W ω
      = pairHeadsDot
        (fun i => kernelProd (K ℓ) (headPart Sum.inl R i) (headPart (Sum.inr ∘ Sum.inl) R i))
        (fun i => headPart (Sum.inr ∘ Sum.inr) R i * headOutPart W i)
        (fun i t s => kernelProd (K ℓ) (headPart Sum.inl ρ i) (headPart (Sum.inr ∘ Sum.inl) R i) t s
          + kernelProd (K ℓ) (headPart Sum.inl R i) (headPart (Sum.inr ∘ Sum.inl) ρ i) t s)
        (fun i => headPart (Sum.inr ∘ Sum.inr) ρ i * headOutPart W i
          + headPart (Sum.inr ∘ Sum.inr) R i * headOutPart ω i)
        (pairWeights sees (fun i => kernelProd (K ℓ) (headPart Sum.inl R i)
          (headPart (Sum.inr ∘ Sum.inl) R i)) (b ℓ) n) 0 n := by
  -- the derivative of the heads along the lines of their matrices
  have h2 := hasDerivAt_headsOut_rz5 (sees := sees) (b := b ℓ) (τ := 0)
    (n := fun _ : ℝ => n) (hasDerivAt_const (0 : ℝ) n)
    (Γ := fun τ i => kernelProd (K ℓ) (headPart Sum.inl R i + τ • headPart Sum.inl ρ i)
          (headPart (Sum.inr ∘ Sum.inl) R i + τ • headPart (Sum.inr ∘ Sum.inl) ρ i))
    (C := fun τ i => (headPart (Sum.inr ∘ Sum.inr) R i + τ • headPart (Sum.inr ∘ Sum.inr) ρ i)
          * (headOutPart W i + τ • headOutPart ω i))
    (Γd := fun i t s => kernelProd (K ℓ) (headPart Sum.inl ρ i)
          (headPart (Sum.inr ∘ Sum.inl) R i) t s
        + kernelProd (K ℓ) (headPart Sum.inl R i) (headPart (Sum.inr ∘ Sum.inl) ρ i) t s)
    (Cd := fun i => headPart (Sum.inr ∘ Sum.inr) ρ i * headOutPart W i
        + headPart (Sum.inr ∘ Sum.inr) R i * headOutPart ω i)
    (fun i t s => by
      have := (hasDerivAt_matMul_rz5 (hasDerivAt_matMul_rz5 (hasDerivAt_line_rz5
        (headPart Sum.inl R i) (headPart Sum.inl ρ i)) (hasDerivAt_const (0 : ℝ) (K ℓ t s)))
        (hasDerivAt_transpose_rz5 (hasDerivAt_line_rz5 (headPart (Sum.inr ∘ Sum.inl) R i)
          (headPart (Sum.inr ∘ Sum.inl) ρ i)))).const_smul
            ((Real.sqrt (Fintype.card (dh ℓ)))⁻¹)
      simp only [zero_smul, add_zero, Matrix.mul_zero, smul_add] at this
      exact this)
    (fun i => by
      have := hasDerivAt_matMul_rz5 (hasDerivAt_line_rz5 (headPart (Sum.inr ∘ Sum.inr) R i)
        (headPart (Sum.inr ∘ Sum.inr) ρ i)) (hasDerivAt_line_rz5 (headOutPart W i)
        (headOutPart ω i))
      simp only [zero_smul, add_zero] at this
      exact this)
  simp only [zero_smul, add_zero] at h2
  ext t i
  -- the two curves agree
  have hcurve : ∀ s : ℝ, (Arch.attentionPos (T := T) (d := d) sees χ H dh K b).f ℓ
      (n * (R + s • ρ)) * (W + s • ω) = _ := fun s =>
    (f_attentionPos_mul sees χ H dh K b ℓ n (R + s • ρ) (W + s • ω)).trans
      (attentionPosBlock_eq_headsOut sees (K ℓ) (b ℓ) _ _ _ _ n)
  refine (hasDerivAt_block_rz5 (differentiable_f_attentionPos sees χ H dh K b ℓ) n R ρ W ω t
    i).unique ((hasDerivAt_pi.1 (hasDerivAt_pi.1 h2 t) i).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_))
  exact congrFun (congrFun (hcurve s) t) i

/-- Helper: when all rows of `n` are `v`, row `t` of the derivative of the heads is `v ∑_i Ċ_i`, if
token `t` sees itself: its weights add up to `1`, and their derivatives to `0`. -/
private theorem pairHeadsDot_rowsEq_rz5 (Γ : H → T → T → Matrix d d ℝ) (C : H → Matrix d d ℝ)
    (Γd : H → T → T → Matrix d d ℝ) (Cd : H → Matrix d d ℝ) {t : T} (ht : sees t t) (v : d → ℝ) :
    pairHeadsDot Γ C Γd Cd (pairWeights sees Γ b (rowsEq T v)) 0 (rowsEq T v) t
      = v ᵥ* ∑ i, Cd i := by
  obtain ⟨P, hP⟩ : ∃ P, P = pairWeights sees Γ b (rowsEq T v) := ⟨_, rfl⟩
  -- the weights of token `t` add up to `1`
  have h1 : ∀ i, ∑ s, P i t s = 1 := fun i => by
    rw [hP]
    have hpos : 0 < ∑ s, if sees t s then
        Real.exp (pairScores (Γ i) (b i) (rowsEq T v) t s) else 0 :=
      Finset.sum_pos' (fun r _ => by split_ifs <;> positivity)
        ⟨t, Finset.mem_univ t, by rw [ite_eq_left ht]; positivity⟩
    have h2 : ∀ s, pairWeights sees Γ b (rowsEq T v) i t s
        = (if sees t s then Real.exp (pairScores (Γ i) (b i) (rowsEq T v) t s) else 0)
          / ∑ s', if sees t s' then
              Real.exp (pairScores (Γ i) (b i) (rowsEq T v) t s') else 0 := fun s => by
      by_cases hs : sees t s <;> simp [pairWeights, attnWeights, hs]
    rw [Finset.sum_congr rfl fun s _ => h2 s, ← Finset.sum_div, div_self hpos.ne']
  -- a row of `M (1 v)` is the row sum of `M` times `v`
  have h3 : ∀ M : Matrix T T ℝ, (M * rowsEq T v) t = (∑ s, M t s) • v := fun M => by
    funext a
    exact (Finset.sum_mul _ _ _).symm
  have h4 : ∀ (i : H) (Q : Matrix T T ℝ), ∑ s, weightDot (P i) Q t s = 0 := fun i Q => by
    show ∑ s, P i t s * (Q t s - ∑ r, P i t r * Q t r) = 0
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, h1, one_mul, sub_self]
  rw [← hP, pairHeadsDot, Matrix.vecMul_sum]
  refine (Finset.sum_apply t _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  -- one head: the weights move by `Pd`, with row sums `0`
  have h5 : ∀ Pd : Matrix T T ℝ, ∑ s, Pd t s = 0 →
      (Pd * rowsEq T v * C i + P i * (0 : Matrix T d ℝ) * C i + P i * rowsEq T v * Cd i
        : Matrix T d ℝ) t = v ᵥ* Cd i := fun Pd hPd => by
    have h6 : (Pd * rowsEq T v * C i + P i * rowsEq T v * Cd i : Matrix T d ℝ) t
        = (Pd * rowsEq T v) t ᵥ* C i + (P i * rowsEq T v) t ᵥ* Cd i := rfl
    rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, h6, h3, h3, hPd, h1, zero_smul, one_smul,
      Matrix.zero_vecMul, zero_add]
  exact h5 _ (h4 i _)

end Heads

/-! ### Heads and hidden units together -/

/-- Helper: the matrices of all heads of all blocks of a direction, as a family indexed by
`Σ ℓ, H ℓ`. -/
private def headDirs_rz5 {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
    {sees : T → T → Prop} [DecidableRel sees] {χ : Matrix T d ℝ → Matrix T d ℝ}
    {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ} :
    Params (Arch.attentionPos (T := T) (d := d) sees χ H dh K b) dIn dOut →ₗ[ℝ]
      (∀ i : Σ ℓ, H ℓ, (Matrix d (dh i.1) ℝ × Matrix d (dh i.1) ℝ)
        × (Matrix d (dh i.1) ℝ × Matrix (dh i.1) d ℝ)) where
  toFun ψ i := ((headPart Sum.inl (ψ.read i.1) i.2, headPart (Sum.inr ∘ Sum.inl) (ψ.read i.1) i.2),
    (headPart (Sum.inr ∘ Sum.inr) (ψ.read i.1) i.2, headOutPart (ψ.write i.1) i.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Helper: the weights of a network of attention blocks from the matrices of all heads. -/
private def ofHeads_rz5 {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
    {sees : T → T → Prop} [DecidableRel sees] {χ : Matrix T d ℝ → Matrix T d ℝ}
    {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
    (Q Km V : ∀ i : Σ ℓ, H ℓ, Matrix d (dh i.1) ℝ) (O : ∀ i : Σ ℓ, H ℓ, Matrix (dh i.1) d ℝ) :
    Params (Arch.attentionPos (T := T) (d := d) sees χ H dh K b) dIn dOut where
  E := 0
  read ℓ := Matrix.of fun a p =>
    Sum.elim (Q ⟨ℓ, p.1⟩ a) (Sum.elim (Km ⟨ℓ, p.1⟩ a) (V ⟨ℓ, p.1⟩ a)) p.2
  write ℓ := Matrix.of fun p => O ⟨ℓ, p.1⟩ p.2
  D := 0

omit [Fintype dIn] [Fintype dOut] in
/-- Helper: the derivative of the wide block of a network of attention blocks is that of one block
with the heads of all blocks. -/
private theorem wideDir_attention_rz5 {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)]
    [∀ ℓ, Fintype (dh ℓ)] (sees : T → T → Prop) [DecidableRel sees]
    (χ : Matrix T d ℝ → Matrix T d ℝ) (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) (Q Km V : ∀ i : Σ ℓ, H ℓ, Matrix d (dh i.1) ℝ)
    (O : ∀ i : Σ ℓ, H ℓ, Matrix (dh i.1) d ℝ)
    (ψ : Params (Arch.attentionPos (T := T) (d := d) sees χ H dh K b) dIn dOut)
    (n : Matrix T d ℝ) :
    wideDir (Arch.attentionPos (T := T) (d := d) sees χ H dh K b) (ofHeads_rz5 Q Km V O) ψ n
      = pairHeadsDot (fun i => kernelProd (K i.1) (Q i) (Km i)) (fun i => V i * O i)
        (fun i t s => kernelProd (K i.1) (headDirs_rz5 ψ i).1.1 (Km i) t s
          + kernelProd (K i.1) (Q i) (headDirs_rz5 ψ i).1.2 t s)
        (fun i => (headDirs_rz5 ψ i).2.1 * O i + V i * (headDirs_rz5 ψ i).2.2)
        (pairWeights sees (fun i => kernelProd (K i.1) (Q i) (Km i)) (fun i => b i.1 i.2) n)
        0 n := by
  unfold pairHeadsDot
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun ℓ _ => blockDot_attention_rz5 sees χ H dh K b ℓ n
    ((ofHeads_rz5 (dIn := dIn) (dOut := dOut) (sees := sees) (χ := χ) (K := K) (b := b)
      Q Km V O).read ℓ) (ψ.read ℓ)
    ((ofHeads_rz5 (dIn := dIn) (dOut := dOut) (sees := sees) (χ := χ) (K := K) (b := b)
      Q Km V O).write ℓ) (ψ.write ℓ)

/-- Helper: the weights of `A.sum B` with the weights `a` of `A` and `c` of `B`. -/
private def sumOf_rz5 {A B : Arch T d L} (a : Params A dIn dOut) (c : Params B dIn dOut) :
    Params (A.sum B) dIn dOut where
  E := 0
  read ℓ := Matrix.of fun i => Sum.elim (a.read ℓ i) (c.read ℓ i)
  write ℓ := Matrix.of (Sum.elim (a.write ℓ) (c.write ℓ))
  D := 0

omit [Fintype dIn] [Fintype dOut] in
/-- Helper: the derivative of the wide block of a sum of architectures. -/
private theorem wideDir_sum_rz5 {A B : Arch T d L} (hA : ∀ ℓ, Differentiable ℝ (A.f ℓ))
    (hB : ∀ ℓ, Differentiable ℝ (B.f ℓ)) (a : Params A dIn dOut) (c : Params B dIn dOut)
    (ψ : Params (A.sum B) dIn dOut) (n : Matrix T d ℝ) :
    wideDir (A.sum B) (sumOf_rz5 a c) ψ n = wideDir A a ψ.sumFst n + wideDir B c ψ.sumSnd n := by
  refine Eq.trans ?_ Finset.sum_add_distrib
  exact Finset.sum_congr rfl fun ℓ _ => blockDot_sum_rz5 A B ℓ (hA ℓ) (hB ℓ) n
    ((sumOf_rz5 a c).read ℓ) (ψ.read ℓ) ((sumOf_rz5 a c).write ℓ) (ψ.write ℓ)

end Common

/-- Helper: **attention blocks and hidden units with good weights:** `c + d_h²` dimensions for every
head, and one for every number that is left for the hidden units. -/
private theorem exists_sphereDirs_attention_rz5 {T : Type u} {d dIn dOut : Type*} {L : ℕ}
    [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] {H dh : Fin L → Type}
    [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, DecidableEq (dh ℓ)] {sees : T → T → Prop}
    [DecidableRel sees] {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
    {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ} (hd : 2 ≤ Fintype.card d)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t s₁ s₂ : T} (htt : sees t t)
    (hK : KernelAt sees K R t s₁ s₂) (χ : Matrix T d ℝ → Matrix T d ℝ) {B : Arch T d L}
    (hB : ∀ ℓ, Differentiable ℝ (B.f ℓ)) {θB : Params B dIn dOut} {U : Type} [Fintype U]
    {l : Params B dIn dOut →ₗ[ℝ] U → ℝ} (h : GoodUnits_rz5 B t θB l) :
    ∃ θ₀ : Params ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).sum B) dIn dOut,
      Module.finrank ℝ
          (sphereDirs ((Arch.attentionPos (T := T) (d := d) sees χ H dh K b).sum B) θ₀)
        ≤ ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + Fintype.card U := by
  -- the matrices of the heads of all blocks together
  obtain ⟨Q, Km, V, O, W, hW, hψW⟩ := exists_heads_sphere hd sees (Σ ℓ, H ℓ) (fun i => dh i.1)
    (fun i => hdh i.1) (fun i => K i.1) (fun i => b i.1 i.2) (fun i => R i.1) t s₁ s₂ hK.ne₁ hK.ne₂
    htt hK.sees₁ hK.sees₂ (fun i => hK.isUnit i.1) (fun i => hK.eq₁ i.1) (fun i => hK.eq₂ i.1)
    (fun i => hK.ne_zero i.1)
  let A : Arch T d L := Arch.attentionPos (T := T) (d := d) sees χ H dh K b
  let a : Params A dIn dOut := ofHeads_rz5 Q Km V O
  refine ⟨sumOf_rz5 a θB, ?_⟩
  -- the heads of a direction, and the numbers of its hidden units
  let hA : Params (A.sum B) dIn dOut →ₗ[ℝ] _ := headDirs_rz5 ∘ₗ
    ({ toFun := Params.sumFst, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Params (A.sum B) dIn dOut →ₗ[ℝ] Params A dIn dOut)
  let hU : Params (A.sum B) dIn dOut →ₗ[ℝ] U → ℝ := l ∘ₗ
    ({ toFun := Params.sumSnd, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      Params (A.sum B) dIn dOut →ₗ[ℝ] Params B dIn dOut)
  let S : Submodule ℝ (Params (A.sum B) dIn dOut) := sphereDirs (A.sum B) (sumOf_rz5 a θB)
  have hsum : ∀ (ψ : Params (A.sum B) dIn dOut) (n : Matrix T d ℝ),
      wideDir (A.sum B) (sumOf_rz5 a θB) ψ n t
        = wideDir A a ψ.sumFst n t + wideDir B θB ψ.sumSnd n t := fun ψ n =>
    congrFun (wideDir_sum_rz5 (fun ℓ => differentiable_f_attentionPos sees χ H dh K b ℓ) hB a θB
      ψ n) t
  -- with equal tokens the heads only contribute a matrix, so the hidden units do not move
  have hgood : ∀ ψ ∈ S, (∀ n t', wideDir B θB ψ.sumSnd n t' = 0) ∧
      (l ψ.sumSnd = 0 → (∀ ℓ, ψ.sumSnd.read ℓ = 0) ∧ ∀ ℓ, ψ.sumSnd.write ℓ = 0) := fun ψ hψ =>
    h ψ.sumSnd (∑ i, ((headDirs_rz5 ψ.sumFst i).2.1 * O i + V i * (headDirs_rz5 ψ.sumFst i).2.2))
      fun v hv => by
        obtain ⟨m, hm⟩ := hψ.2.2 (rowsEq T v) (fun _ => hv) t
        refine ⟨m, ?_⟩
        rw [hsum, wideDir_attention_rz5, pairHeadsDot_rowsEq_rz5 _ _ _ _ htt] at hm
        exact hm
  -- so the heads satisfy the condition on row `t` for all `n`
  have hmem : ∀ ψ : S, (hA ∘ₗ S.subtype) ψ ∈ W := fun ψ => hψW _ fun n hn => by
    obtain ⟨m, hm⟩ := ψ.2.2.2 n hn t
    refine ⟨m, ?_⟩
    rw [hsum, (hgood ψ.1 ψ.2).1 n t, add_zero, wideDir_attention_rz5] at hm
    exact hm
  -- the heads and the numbers of the hidden units determine the direction
  have hinj : Function.Injective (((hA ∘ₗ S.subtype).codRestrict W hmem).prod
      (hU ∘ₗ S.subtype)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ψ hψ
    have h1 : headDirs_rz5 ψ.1.sumFst = 0 := congrArg Subtype.val (congrArg Prod.fst hψ)
    have h2 : l ψ.1.sumSnd = 0 := congrArg Prod.snd hψ
    obtain ⟨h3, h4⟩ := (hgood ψ.1 ψ.2).2 h2
    refine Subtype.ext (params_eq_zero_rz5 ψ.2.1 ψ.2.2.1 (fun ℓ => ?_) fun ℓ => ?_)
    · ext i p
      rcases p with ⟨j, k | k | k⟩ | p
      · exact congrFun (congrFun (congrArg (fun x => x.1.1) (congrFun h1 ⟨ℓ, j⟩)) i) k
      · exact congrFun (congrFun (congrArg (fun x => x.1.2) (congrFun h1 ⟨ℓ, j⟩)) i) k
      · exact congrFun (congrFun (congrArg (fun x => x.2.1) (congrFun h1 ⟨ℓ, j⟩)) i) k
      · exact congrFun (congrFun (h3 ℓ) i) p
    · ext p i
      rcases p with ⟨j, k⟩ | p
      · exact congrFun (congrFun (congrArg (fun x => x.2.2) (congrFun h1 ⟨ℓ, j⟩)) k) i
      · exact congrFun (congrFun (h4 ℓ) p) i
  -- count
  refine (LinearMap.finrank_le_finrank_of_injective hinj).trans ?_
  rw [Module.finrank_prod, Module.finrank_pi]
  refine Nat.add_le_add_right (hW.trans (le_of_eq ?_)) _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  -- every head of block `ℓ` counts the same
  refine (Finset.sum_const (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)).trans ?_
  rw [Finset.card_univ, smul_eq_mul]

variable {d dIn dOut : Type*} {L : ℕ} [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut]

section Mlp

variable {T : Type*} [Fintype T] {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)] {σ : ℝ → ℝ}

omit [Fintype dIn] [Fintype dOut] in
/-- **`tanh` blocks and GELU blocks, of any widths:** no direction is left. -/
theorem exists_sphereDirs_mlp_le [Nonempty T] (hσ : σ = Real.tanh ∨ σ = gelu)
    (hd : 2 ≤ Fintype.card d) (χ : Matrix T d ℝ → Matrix T d ℝ) :
    ∃ θ₀ : Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut,
      Module.finrank ℝ (sphereDirs (Arch.mlp σ χ hid) θ₀) ≤ 0 := by
  obtain ⟨t⟩ := ‹Nonempty T›
  obtain ⟨θ, l, h⟩ := exists_goodUnits_mlp_rz5 (dIn := dIn) (dOut := dOut) (hid := hid) hσ hd χ t
  exact ⟨θ, (finrank_sphereDirs_units_rz5 h).trans (by rw [Fintype.card_empty])⟩

omit [Fintype dIn] [Fintype dOut] in
/-- **SwiGLU blocks and GeGLU blocks, of any widths:** one dimension for every hidden unit. -/
theorem exists_sphereDirs_gated_le [Nonempty T] (hσ : σ = silu ∨ σ = gelu)
    (hd : 2 ≤ Fintype.card d) (χ : Matrix T d ℝ → Matrix T d ℝ) :
    ∃ θ₀ : Params (Arch.gated (T := T) (d := d) σ χ hid) dIn dOut,
      Module.finrank ℝ (sphereDirs (Arch.gated σ χ hid) θ₀) ≤ ∑ ℓ, Fintype.card (hid ℓ) := by
  obtain ⟨t⟩ := ‹Nonempty T›
  obtain ⟨θ, l, h⟩ := exists_goodUnits_gated_rz5 (dIn := dIn) (dOut := dOut) (hid := hid) hσ hd χ t
  exact ⟨θ, (finrank_sphereDirs_units_rz5 h).trans (by rw [Fintype.card_sigma])⟩

end Mlp

variable {T : Type u} [Fintype T] {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)]
  [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)] {sees : T → T → Prop}
  [DecidableRel sees] {σ : ℝ → ℝ} {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ}
  {b : ∀ ℓ, H ℓ → T → T → ℝ} {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ}

/-- **Attention blocks with a position kernel and a position bias, and `tanh` blocks or GELU
blocks:** `c + d_h²` dimensions for every head, `c` the dimension of the matrices that commute with
`R`. Only the token `t` of `KernelAt` has to see itself. -/
theorem exists_sphereDirs_attentionPosMlp_le (hσ : σ = Real.tanh ∨ σ = gelu)
    (hd : 2 ≤ Fintype.card d) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t s₁ s₂ : T}
    (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂) (χ : Matrix T d ℝ → Matrix T d ℝ) :
    ∃ θ₀ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) dIn dOut,
      Module.finrank ℝ (sphereDirs (Arch.attentionPosMlp sees σ χ H dh hid K b) θ₀)
        ≤ ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
  have hσa : AnalyticOnNhd ℝ σ Set.univ := by
    rcases hσ with rfl | rfl
    · exact analyticOnNhd_tanh
    · exact analyticOnNhd_gelu
  obtain ⟨θ, l, h⟩ := exists_goodUnits_mlp_rz5 (dIn := dIn) (dOut := dOut) (hid := hid) hσ hd χ t
  obtain ⟨θ₀, h₀⟩ := exists_sphereDirs_attention_rz5 (b := b) hd hdh htt hK χ
    (fun ℓ M => (analyticOnNhd_f_mlp hσa ℓ M (Set.mem_univ M)).differentiableAt) h
  exact ⟨θ₀, h₀.trans (by rw [Fintype.card_empty, add_zero])⟩

/-- **Attention blocks with a position kernel and a position bias, and SwiGLU blocks or GeGLU
blocks:** `c + d_h²` dimensions for every head and one for every hidden unit. -/
theorem exists_sphereDirs_attentionPosGated_le (hσ : σ = silu ∨ σ = gelu)
    (hd : 2 ≤ Fintype.card d) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) {t s₁ s₂ : T}
    (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂) (χ : Matrix T d ℝ → Matrix T d ℝ) :
    ∃ θ₀ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) dIn dOut,
      Module.finrank ℝ (sphereDirs (Arch.attentionPosGated sees σ χ H dh hid K b) θ₀)
        ≤ ∑ ℓ, Fintype.card (H ℓ)
            * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ) := by
  have hσa : AnalyticOnNhd ℝ σ Set.univ := by
    rcases hσ with rfl | rfl
    · exact analyticOnNhd_silu
    · exact analyticOnNhd_gelu
  obtain ⟨θ, l, h⟩ := exists_goodUnits_gated_rz5 (dIn := dIn) (dOut := dOut) (hid := hid) hσ hd χ t
  obtain ⟨θ₀, h₀⟩ := exists_sphereDirs_attention_rz5 (b := b) hd hdh htt hK χ
    (fun ℓ M => (analyticOnNhd_f_gated hσa ℓ M (Set.mem_univ M)).differentiableAt) h
  exact ⟨θ₀, h₀.trans (by rw [Fintype.card_sigma])⟩

end Skips
