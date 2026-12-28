import LSTM.Layers
import LSTM.Cells.Lstm
import LSTM.Cells.Slstm
import LSTM.Cells.Gru

/-!
# Theorem 1, Corollary 2 and Proposition 3

Paper, **Theorem 1** (Functional dimension of LSTM networks): "Let every layer be a plain or a
projected LSTM layer, with any of the three kinds of skips, and let `F` be the number of free
segments. For sequences of at least two tokens, `d_in, d_out ≥ d` and almost all weights, the
functional dimension is `Params - F d²` without normalization and `Params - F d (d - 1)/2` under
pre-RMSNorm."

**Proposition 3** (Other recurrent layers): "Let every layer be an LSTM layer with or without
peephole weights, a GRU layer or an sLSTM layer. Then Theorem 1 holds with `Params - n_s` in the
place of `Params`, where `n_s` is the number of all sLSTM cells."

The functional dimension at the weights `θ` is `Skips.funDimOf F θ`, the largest rank of the
Jacobian of `θ ↦ (F θ x_1, …, F θ x_m)` over all finite batches of inputs. "For almost all weights"
is `∀ᵐ θ ∂μ`, for any additive Haar measure `μ` on the weights, such as the Lebesgue measure. As in
Appendix A, `d ≥ 1`, and the number of cells of a projected layer is at least `d`.

* `Layer.block_hasSymmetries`, `Layer.block_passes`: every layer in the scope has the two properties
  from which the theorem follows.
* `finrank_weights`: the number of parameters.
* `funDim_recurrent`: Theorem 1 and Proposition 3 in one statement, for both normalizations.
* `funDim_lstm_none`, `funDim_lstm_rms`: **Theorem 1.**
* `funDim_recurrent_none`, `funDim_recurrent_rms`: **Proposition 3.**
* `funDim_identity_eq_plain`, `funDim_identity_eq_projected`: **Corollary 2,** for both
  normalizations.
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent
open scoped Matrix.Norms.Elementwise

variable {d dIn dOut L T : ℕ}

/-! ### Every layer has the two properties -/

/-- Helper: `R 0 = 0` and `R 1 = 1` do not move: a fixed value of the matrix `K` through which the
cells are read back. -/
private theorem exists_follow_const {ρ : Type} [Fintype ρ] {n : Type} [Fintype n]
    (K : Matrix n ρ ℝ) : ∃ Y : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix ρ ρ ℝ,
      ∀ (P : Matrix n (Fin d) ℝ) (Z' : Matrix (Fin d) (Fin d) ℝ),
        fderiv ℝ (fun _ : Matrix n (Fin d) ℝ => K) P (P * Z') = K * Y Z' :=
  ⟨0, fun P Z' => by
    rw [fderiv_fun_const, LinearMap.zero_apply, Matrix.mul_zero]
    rfl⟩

/-- Helper: a recurrent projection `K = P` moves with `P`. -/
private theorem exists_follow_id {n : Type} [Fintype n] :
    ∃ Y : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ,
      ∀ (P : Matrix n (Fin d) ℝ) (Z' : Matrix (Fin d) (Fin d) ℝ),
        fderiv ℝ (id : Matrix n (Fin d) ℝ → Matrix n (Fin d) ℝ) P (P * Z') = id P * Y Z' :=
  ⟨LinearMap.id, fun P Z' => by
    rw [fderiv_id]
    rfl⟩

/-- Helper: a plain layer has no projection that could follow a change of basis. -/
private theorem exists_write_fixed {k : Link} (hk : k.plain)
    (p : (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).Q) :
    ∃ π : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).Q,
      ∀ Z' : Matrix (Fin d) (Fin d) ℝ, (k.plain → Z' = 0) →
        (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).lin (π Z')
          = (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).val p * Z' :=
  ⟨0, fun Z' hZ => by rw [hZ hk, Matrix.mul_zero, LinearMap.zero_apply, map_zero]⟩

/-- Helper: a trained projection follows a change of basis, `Ṗ = P Z'`. -/
private theorem exists_write_trained {n : Type} [Fintype n] {k : Link}
    (p : (Slot.trained (E := Matrix n (Fin d) ℝ)).Q) :
    ∃ π : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Slot.trained (E := Matrix n (Fin d) ℝ)).Q,
      ∀ Z' : Matrix (Fin d) (Fin d) ℝ, (k.plain → Z' = 0) →
        (Slot.trained (E := Matrix n (Fin d) ℝ)).lin (π Z')
          = (Slot.trained (E := Matrix n (Fin d) ℝ)).val p * Z' :=
  ⟨{ toFun := fun Z' => (Slot.trained (E := Matrix n (Fin d) ℝ)).val p * Z'
     map_add' := fun _ _ => Matrix.mul_add _ _ _
     map_smul' := fun _ _ => Matrix.mul_smul _ _ _ }, fun _ _ => rfl⟩

/-- Helper: every skip follows the changes of basis that it lets through, `Ȧ = A Z' - Z A`. -/
private theorem exists_skip_follow (s : Skip) (p : Prop) (a : (s.slot d).Q) :
    ∃ α : (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) →ₗ[ℝ] (s.slot d).Q,
      ∀ Z Z' : Matrix (Fin d) (Fin d) ℝ, (⟨p, s = .identity⟩ : Link).Rel Z Z' →
        (s.slot d).lin (α (Z, Z')) = (s.slot d).val a * Z' - Z * (s.slot d).val a := by
  cases s with
  | none =>
    refine ⟨0, fun Z Z' _ => ?_⟩
    have h1 : (Skip.none.slot d).val a = 0 := Slot.val_fixed _ a
    rw [h1, Matrix.zero_mul, Matrix.mul_zero, sub_zero, LinearMap.zero_apply, map_zero]
  | identity =>
    refine ⟨0, fun Z Z' h => ?_⟩
    have h1 : (Skip.identity.slot d).val a = 1 := Slot.val_fixed _ a
    rw [h1, Matrix.one_mul, Matrix.mul_one, h.2 rfl, sub_self, LinearMap.zero_apply, map_zero]
  | learned =>
    exact ⟨{ toFun := fun x => (Skip.learned.slot d).val a * x.2 - x.1 * (Skip.learned.slot d).val a
             map_add' := fun x y => by
              rw [Prod.snd_add, Prod.fst_add, Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
              rfl
             map_smul' := fun c x => by
              rw [Prod.smul_snd, Prod.smul_fst, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
              rfl }, fun _ _ _ => rfl⟩

/-- The skip at a layer is zero and fixed, or has an invertible value. -/
theorem exists_skip_value (s : Skip) : ∃ a : (s.slot d).Q,
    ((s.slot d).val a = 0 ∧ (s.slot d).lin = 0 ∨ IsUnit ((s.slot d).val a).det)
      ∧ (s = .identity → (s.slot d).val a = 1 ∧ (s.slot d).lin = 0) := by
  cases s with
  | none => exact ⟨0, Or.inl ⟨Slot.val_fixed _ _, rfl⟩, fun h => by cases h⟩
  | identity =>
    have h1 : (Skip.identity.slot d).val 0 = 1 := Slot.val_fixed _ _
    exact ⟨0, Or.inr (by rw [h1, Matrix.det_one]; exact isUnit_one), fun _ => ⟨h1, rfl⟩⟩
  | learned =>
    have h1 : (Skip.learned.slot d).val (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := Slot.val_trained _
    exact ⟨(1 : Matrix (Fin d) (Fin d) ℝ), Or.inr (by rw [h1, Matrix.det_one]; exact isUnit_one),
      fun h => by cases h⟩

/-- **The symmetries of every layer in the scope.** -/
theorem Layer.block_hasSymmetries (l : Layer) (s : Skip) {χ : Normalization} (hχ : χ.Pos) :
    (l.block d χ s).HasSymmetries (χ.lie (Fin d)) ⟨l.IsPlain, s = .identity⟩ (l.numSlstm d) := by
  cases l with
  | lstm p =>
    exact cellBlock_hasSymmetries (lstm_symmetric _) analyticOnNhd_const (exists_follow_const 1)
      (exists_write_fixed trivial) (exists_skip_follow s _) hχ
  | projectedLstm n r p =>
    cases r with
    | true =>
      exact cellBlock_hasSymmetries (lstm_symmetric _) analyticOnNhd_id exists_follow_id
        exists_write_trained (exists_skip_follow s _) hχ
    | false =>
      exact cellBlock_hasSymmetries (lstm_symmetric _) analyticOnNhd_const (exists_follow_const 1)
        exists_write_trained (exists_skip_follow s _) hχ
  | gru =>
    exact cellBlock_hasSymmetries gru_symmetric analyticOnNhd_const (exists_follow_const 1)
      (exists_write_fixed trivial) (exists_skip_follow s _) hχ
  | slstm =>
    have h1 := cellBlock_hasSymmetries (χ := χ) (k := ⟨Layer.slstm.IsPlain, s = .identity⟩)
      (slstm_symmetric (d := Fin d) (n := Fin d) (ρ := Fin d)) analyticOnNhd_const
        (exists_follow_const 1) (exists_write_fixed trivial) (exists_skip_follow s _) hχ
    rw [Fintype.card_fin] at h1
    exact h1
  | projectedSlstm n r =>
    cases r with
    | true =>
      have h1 := cellBlock_hasSymmetries (χ := χ)
        (k := ⟨(Layer.projectedSlstm n true).IsPlain, s = .identity⟩)
          (slstm_symmetric (d := Fin d) (n := Fin n) (ρ := Fin d)) analyticOnNhd_id
            exists_follow_id exists_write_trained (exists_skip_follow s _) hχ
      rw [Fintype.card_fin] at h1
      exact h1
    | false =>
      have h1 := cellBlock_hasSymmetries (χ := χ)
        (k := ⟨(Layer.projectedSlstm n false).IsPlain, s = .identity⟩)
          (slstm_symmetric (d := Fin d) (n := Fin n) (ρ := Fin n)) analyticOnNhd_const
            (exists_follow_const 1) exists_write_trained (exists_skip_follow s _) hχ
      rw [Fintype.card_fin] at h1
      exact h1

/-- **A projection of rank `d` without a zero row,** for at least `d` cells: its first `d` rows are
those of the identity. -/
theorem exists_projection {n : ℕ} (hd : 1 ≤ d) (h : d ≤ n) : ∃ P : Matrix (Fin n) (Fin d) ℝ,
    P.submatrix (Fin.castLE h) id = 1 ∧ (∃ P' : Matrix (Fin d) (Fin n) ℝ, P' * P = 1) ∧
      ∀ j, P j ≠ 0 := by
  -- the identity in the first `d` rows, and ones in the others
  refine ⟨Matrix.of fun j k => if (j : ℕ) < d then (if (j : ℕ) = k then 1 else 0) else 1,
    Matrix.ext fun i k => ?_,
    ⟨Matrix.of fun k j => if j = Fin.castLE h k then 1 else 0, Matrix.ext fun i k => ?_⟩,
    fun j hj => ?_⟩
  · simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_castLE, i.2, ite_true, id_eq,
      Matrix.one_apply, Fin.ext_iff]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE h i)]
    · simp only [Matrix.of_apply, ite_true, Fin.val_castLE, i.2, one_mul, Matrix.one_apply,
        Fin.ext_iff]
    · intro j _ hj
      simp only [Matrix.of_apply, ite_eq_right hj, zero_mul]
    · exact fun h1 => absurd (Finset.mem_univ _) h1
  · by_cases h1 : (j : ℕ) < d
    · have h2 := congrFun hj ⟨j, h1⟩
      simp only [Matrix.of_apply, ite_eq_left h1, ite_true, Pi.zero_apply] at h2
      exact one_ne_zero h2
    · have h2 := congrFun hj ⟨0, by omega⟩
      simp only [Matrix.of_apply, ite_eq_right h1, Pi.zero_apply] at h2
      exact one_ne_zero h2

/-- **Every layer in the scope passes (G1) and (G2)** to the hidden state before it. -/
theorem Layer.block_passes (l : Layer) (hd : 1 ≤ d) (hl : l.InScope d) (s : Skip)
    {χ : Normalization} (hχ : χ.Pos) :
    (l.block d χ s).Passes (χ.dim d) ⟨l.IsPlain, s = .identity⟩ (l.numSlstm d) := by
  classical
  have hd0 : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨a₀, hA, htied⟩ := exists_skip_value (d := d) s
  have hdim : χ.dim (Fintype.card (Fin d)) = χ.dim d := by rw [Fintype.card_fin]
  -- a plain layer: the matrix behind the cells is the identity
  have h1 : (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).val 0 = 1 := Slot.val_fixed _ _
  have hP1 : ∃ P' : Matrix (Fin d) (Fin d) ℝ,
      P' * (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).val 0 = 1 := ⟨1, by rw [h1, one_mul]⟩
  have hrow1 : ∀ j, (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).val 0 j ≠ 0 := fun j h => by
    have h2 := congrFun h j
    rw [h1, Matrix.one_apply_eq] at h2
    exact one_ne_zero h2
  have hK1 : ∀ n : ℕ, ∃ K' : Matrix (Fin n) (Fin n) ℝ, K' * (1 : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    fun n => ⟨1, one_mul 1⟩
  have hpeep : ∀ n p, (peepholeSlot n p).base = 0 := fun n p => by cases p <;> rfl
  rw [← hdim]
  cases l with
  | lstm p =>
    obtain ⟨F⟩ := exists_lstm_form (d := Fin d) (hpeep d p) hP1 hrow1 (hK1 d)
    exact cellBlock_passes ((lstm_symmetric _).analytic 2) (differentiable_const _) hχ hP1 F hA
      (fun _ => rfl) htied
  | projectedLstm n r p =>
    obtain ⟨P, -, hP, hrow⟩ := exists_projection hd hl
    have h2 : (Slot.trained (E := Matrix (Fin n) (Fin d) ℝ)).val P = P := Slot.val_trained P
    cases r with
    | true =>
      obtain ⟨F⟩ := exists_lstm_form (hpeep n p) (h2.symm ▸ hP) (h2.symm ▸ hrow) (h2.symm ▸ hP)
      exact cellBlock_passes ((lstm_symmetric _).analytic 2) differentiable_id hχ (h2.symm ▸ hP) F
        hA (fun h => h.elim) htied
    | false =>
      obtain ⟨F⟩ := exists_lstm_form (hpeep n p) (h2.symm ▸ hP) (h2.symm ▸ hrow) (hK1 n)
      exact cellBlock_passes ((lstm_symmetric _).analytic 2) (differentiable_const _) hχ
        (h2.symm ▸ hP) F hA (fun h => h.elim) htied
  | gru =>
    obtain ⟨F⟩ := exists_gru_form (d := Fin d) 1
    rw [← h1] at F
    exact cellBlock_passes (gru_symmetric.analytic 2) (differentiable_const _) hχ hP1 F hA
      (fun _ => rfl) htied
  | slstm =>
    obtain ⟨F⟩ := exists_slstm_form (d := Fin d) hP1 hrow1 (hK1 d)
    rw [Fintype.card_fin] at F
    exact cellBlock_passes (slstm_symmetric.analytic 2) (differentiable_const _) hχ hP1 F hA
      (fun _ => rfl) htied
  | projectedSlstm n r =>
    obtain ⟨P, -, hP, hrow⟩ := exists_projection hd hl
    have h2 : (Slot.trained (E := Matrix (Fin n) (Fin d) ℝ)).val P = P := Slot.val_trained P
    cases r with
    | true =>
      obtain ⟨F⟩ := exists_slstm_form (h2.symm ▸ hP) (h2.symm ▸ hrow) (h2.symm ▸ hP)
      rw [Fintype.card_fin] at F
      exact cellBlock_passes (slstm_symmetric.analytic 2) differentiable_id hχ (h2.symm ▸ hP) F hA
        (fun h => h.elim) htied
    | false =>
      obtain ⟨F⟩ := exists_slstm_form (h2.symm ▸ hP) (h2.symm ▸ hrow) (hK1 n)
      rw [Fintype.card_fin] at F
      exact cellBlock_passes (slstm_symmetric.analytic 2) (differentiable_const _) hχ
        (h2.symm ▸ hP) F hA (fun h => h.elim) htied

/-! ### The number of parameters -/

/-- Helper: the dimension of a space of matrices with rows and columns numbered by finite types. -/
private theorem finrank_matrix' (m n : Type) [Fintype m] [Fintype n] :
    Module.finrank ℝ (Matrix m n ℝ) = Fintype.card m * Fintype.card n := by
  rw [Module.finrank_matrix, Module.finrank_self, mul_one]

/-- Helper: the dimension of a space of functions on a finite type. -/
private theorem finrank_fun' (n : Type) [Fintype n] :
    Module.finrank ℝ (n → ℝ) = Fintype.card n := Module.finrank_fintype_fun_eq_card ℝ

/-- Helper: the number of trained entries of a skip. -/
private theorem finrank_skip (s : Skip) : Module.finrank ℝ (s.slot d).Q = s.numParams d := by
  cases s with
  | none => exact Slot.finrank_fixed _
  | identity => exact Slot.finrank_fixed _
  | learned =>
    rw [show Module.finrank ℝ (Skip.learned.slot d).Q
      = Module.finrank ℝ (Matrix (Fin d) (Fin d) ℝ) from rfl, finrank_matrix', Fintype.card_fin]
    rfl

/-- Helper: the number of trained peephole weights of `n` cells. -/
private theorem finrank_peepholes (n : ℕ) (p : Bool) :
    Module.finrank ℝ (peepholeSlot n p).Q = if p then 3 * n else 0 := by
  cases p with
  | true =>
    rw [show Module.finrank ℝ (peepholeSlot n true).Q
      = Module.finrank ℝ (Peep × Fin n → ℝ) from rfl, finrank_fun', Fintype.card_prod,
        Fintype.card_fin]
    rfl
  | false => exact Slot.finrank_fixed _

/-- Helper: the weights of LSTM cells. -/
private theorem finrank_lstm (n ρ : ℕ) (p : Bool) :
    Module.finrank ℝ (lstm (d := Fin d) (n := Fin n) (ρ := Fin ρ) (peepholeSlot n p)).Wt
      = 4 * n * (d + ρ + 1) + if p then 3 * n else 0 := by
  rw [show Module.finrank ℝ (lstm (d := Fin d) (n := Fin n) (ρ := Fin ρ) (peepholeSlot n p)).Wt
    = Module.finrank ℝ (Matrix (Fin d) (Gate × Fin n) ℝ × Matrix (Fin ρ) (Gate × Fin n) ℝ
      × (Gate × Fin n → ℝ) × (peepholeSlot n p).Q) from rfl]
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, finrank_matrix',
    finrank_matrix', finrank_fun', finrank_peepholes, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin, show Fintype.card Gate = 4 from rfl]
  ring

/-- Helper: the weights of sLSTM cells. -/
private theorem finrank_slstm (n ρ : ℕ) :
    Module.finrank ℝ (slstm (d := Fin d) (n := Fin n) (ρ := Fin ρ)).Wt
      = 4 * n * (d + ρ + 1) := by
  rw [show Module.finrank ℝ (slstm (d := Fin d) (n := Fin n) (ρ := Fin ρ)).Wt
    = Module.finrank ℝ (Matrix (Fin d) (Gate × Fin n) ℝ × Matrix (Fin ρ) (Gate × Fin n) ℝ
      × (Gate × Fin n → ℝ)) from rfl]
  rw [Module.finrank_prod, Module.finrank_prod, finrank_matrix', finrank_matrix', finrank_fun',
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    show Fintype.card Gate = 4 from rfl]
  ring

/-- Helper: the weights of GRU cells. -/
private theorem finrank_gru :
    Module.finrank ℝ (gru (d := Fin d) (n := Fin d)).Wt = 3 * d * (d + d + 1) := by
  rw [show Module.finrank ℝ (gru (d := Fin d) (n := Fin d)).Wt
    = Module.finrank ℝ (Matrix (Fin d) (GruGate × Fin d) ℝ × Matrix (Fin d) (GruGate × Fin d) ℝ
      × (GruGate × Fin d → ℝ)) from rfl]
  rw [Module.finrank_prod, Module.finrank_prod, finrank_matrix', finrank_fun',
    Fintype.card_prod, Fintype.card_fin, show Fintype.card GruGate = 3 from rfl]
  ring

/-- Helper: the weights of a layer with its skip are those of the cells, the projection and the
skip. -/
private theorem finrank_cellBlock {n ρ : Type} [Fintype n] [Fintype ρ] (C : Cells (Fin d) n ρ)
    (read : Matrix n (Fin d) ℝ → Matrix n ρ ℝ) (write : Slot (Matrix n (Fin d) ℝ)) (s : Skip)
    (χ : Normalization) : Module.finrank ℝ (cellBlock C read write (s.slot d) χ).Wt
      = Module.finrank ℝ C.Wt + (Module.finrank ℝ write.Q + s.numParams d) := by
  rw [show Module.finrank ℝ (cellBlock C read write (s.slot d) χ).Wt
    = Module.finrank ℝ (C.Wt × write.Q × (s.slot d).Q) from rfl, Module.finrank_prod,
    Module.finrank_prod, finrank_skip]

/-- **The number of parameters of a layer** with its skip is the dimension of the space of their
weights. -/
theorem Layer.finrank_block (l : Layer) (s : Skip) (χ : Normalization) :
    Module.finrank ℝ (l.block d χ s).Wt = l.numParams d + s.numParams d := by
  have h1 : Module.finrank ℝ (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).Q = 0 :=
    Slot.finrank_fixed _
  have h2 : ∀ n, Module.finrank ℝ (Slot.trained (E := Matrix (Fin n) (Fin d) ℝ)).Q = n * d :=
    fun n => by rw [Slot.finrank_trained, finrank_matrix', Fintype.card_fin, Fintype.card_fin]
  cases l with
  | lstm p =>
    refine (finrank_cellBlock (LSTM.lstm (n := Fin d) (ρ := Fin d) (peepholeSlot d p)) (fun _ => 1)
      (.fixed 1) s χ).trans ?_
    rw [finrank_lstm, h1, zero_add]
    rfl
  | projectedLstm n r p =>
    cases r with
    | true =>
      refine (finrank_cellBlock (LSTM.lstm (n := Fin n) (ρ := Fin d) (peepholeSlot n p)) id .trained
        s χ).trans ?_
      rw [finrank_lstm, h2, ← add_assoc]
      rfl
    | false =>
      refine (finrank_cellBlock (LSTM.lstm (n := Fin n) (ρ := Fin n) (peepholeSlot n p))
        (fun _ => 1) .trained s χ).trans ?_
      rw [finrank_lstm, h2, ← add_assoc]
      rfl
  | gru =>
    refine (finrank_cellBlock (LSTM.gru (n := Fin d)) (fun _ => 1) (.fixed 1) s χ).trans ?_
    rw [finrank_gru, h1, zero_add]
    rfl
  | slstm =>
    refine (finrank_cellBlock (LSTM.slstm (n := Fin d) (ρ := Fin d)) (fun _ => 1) (.fixed 1)
      s χ).trans ?_
    rw [finrank_slstm, h1, zero_add]
    rfl
  | projectedSlstm n r =>
    cases r with
    | true =>
      refine (finrank_cellBlock (LSTM.slstm (n := Fin n) (ρ := Fin d)) id .trained s χ).trans ?_
      rw [finrank_slstm, h2, ← add_assoc]
      rfl
    | false =>
      refine (finrank_cellBlock (LSTM.slstm (n := Fin n) (ρ := Fin n)) (fun _ => 1) .trained
        s χ).trans ?_
      rw [finrank_slstm, h2, ← add_assoc]
      rfl

/-- **The number of parameters** is the dimension of the space of the weights. -/
theorem finrank_weights (χ : HiddenNorm L) (layers : Fin L → Layer) (skips : Fin L → Skip) :
    Module.finrank ℝ (Weights d dIn dOut χ layers skips) = numParams d dIn dOut layers skips := by
  rw [show Module.finrank ℝ (Weights d dIn dOut χ layers skips)
    = Module.finrank ℝ (Matrix (Fin dIn) (Fin d) ℝ
      × (∀ ℓ, ((layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)).Wt) × Matrix (Fin d) (Fin dOut) ℝ)
    from rfl]
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype, finrank_matrix',
    finrank_matrix', Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, ← add_assoc,
    Finset.sum_congr rfl fun ℓ _ => (layers ℓ).finrank_block (skips ℓ) (χ ℓ.castSucc)]
  rfl

/-! ### Theorem 1 and Proposition 3 -/

/-- **Theorem 1 and Proposition 3** for both normalizations, with `dim 𝔤` in the place of `d²` and
`d (d - 1)/2`. -/
theorem funDim_recurrent (hd : 1 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hT : 2 ≤ T)
    {layers : Fin L → Layer} (hl : ∀ ℓ, (layers ℓ).InScope d) (skips : Fin L → Skip)
    {χ : HiddenNorm L} (hχ : χ.Pos) (μ : Measure (Weights d dIn dOut χ layers skips))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (network χ layers skips T) θ
        + (numFree layers skips * χ.dim d + ∑ ℓ, (layers ℓ).numSlstm d)
      = numParams d dIn dOut layers skips := by
  have h1 : ∀ ℓ : Fin L, ((layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)).HasSymmetries
      ((χ (Fin.last L)).lie (Fin d)) (links layers skips ℓ) ((layers ℓ).numSlstm d) := fun ℓ => by
    rw [HiddenNorm.lie_get, ← HiddenNorm.lie_get (Fin d) χ ℓ.castSucc]
    exact (layers ℓ).block_hasSymmetries (skips ℓ) (hχ _)
  have h2 : ∀ ℓ : Fin L, ((layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)).Passes
      ((χ (Fin.last L)).dim (Fintype.card (Fin d))) (links layers skips ℓ)
        ((layers ℓ).numSlstm d) := fun ℓ => by
    rw [Fintype.card_fin, HiddenNorm.dim_get, ← HiddenNorm.dim_get χ ℓ.castSucc]
    exact (layers ℓ).block_passes hd (hl ℓ) (skips ℓ) (hχ _)
  have h3 := ae_funDimOf_chainFam (hχ (Fin.last L)) hT
    (by rwa [Fintype.card_fin, Fintype.card_fin]) (by rwa [Fintype.card_fin, Fintype.card_fin])
      h1 h2 μ
  filter_upwards [h3] with θ h4
  rw [Fintype.card_fin, HiddenNorm.dim_get] at h4
  exact h4.trans (finrank_weights χ layers skips)

/-- **Proposition 3 without normalization.** -/
theorem funDim_recurrent_none (hd : 1 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hT : 2 ≤ T)
    {layers : Fin L → Layer} (hl : ∀ ℓ, (layers ℓ).InScope d) (skips : Fin L → Skip)
    (μ : Measure (Weights d dIn dOut .none layers skips)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (network .none layers skips T) θ
        + (numFree layers skips * d ^ 2 + ∑ ℓ, (layers ℓ).numSlstm d)
      = numParams d dIn dOut layers skips :=
  funDim_recurrent hd hIn hOut hT hl skips (χ := .none) (fun _ => trivial) μ

/-- **Proposition 3 under pre-RMSNorm.** -/
theorem funDim_recurrent_rms (hd : 1 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hT : 2 ≤ T)
    {layers : Fin L → Layer} (hl : ∀ ℓ, (layers ℓ).InScope d) (skips : Fin L → Skip)
    {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (μ : Measure (Weights d dIn dOut (.rms ε) layers skips)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (network (.rms ε) layers skips T) θ
        + (numFree layers skips * (d * (d - 1) / 2) + ∑ ℓ, (layers ℓ).numSlstm d)
      = numParams d dIn dOut layers skips :=
  funDim_recurrent hd hIn hOut hT hl skips (χ := .rms ε) hε μ

/-- The layer is a plain or a projected LSTM layer of equation (1), without peephole weights. -/
def Layer.IsLstm : Layer → Prop
  | .lstm false | .projectedLstm _ _ false => True
  | _ => False

/-- Helper: LSTM layers have no sLSTM cells. -/
private theorem sum_numSlstm_of_isLstm {layers : Fin L → Layer} (h : ∀ ℓ, (layers ℓ).IsLstm) :
    ∑ ℓ, (layers ℓ).numSlstm d = 0 := by
  refine Finset.sum_eq_zero fun ℓ _ => ?_
  have h1 := h ℓ
  revert h1
  cases layers ℓ with
  | slstm => exact fun h2 => h2.elim
  | projectedSlstm n r => exact fun h2 => h2.elim
  | _ => exact fun _ => rfl

/-- **Theorem 1 without normalization.** -/
theorem funDim_lstm_none (hd : 1 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hT : 2 ≤ T)
    {layers : Fin L → Layer} (hlstm : ∀ ℓ, (layers ℓ).IsLstm) (hl : ∀ ℓ, (layers ℓ).InScope d)
    (skips : Fin L → Skip) (μ : Measure (Weights d dIn dOut .none layers skips))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (network .none layers skips T) θ + numFree layers skips * d ^ 2
      = numParams d dIn dOut layers skips := by
  filter_upwards [funDim_recurrent_none hd hIn hOut hT hl skips μ] with θ h
  rwa [sum_numSlstm_of_isLstm hlstm, add_zero] at h

/-- **Theorem 1 under pre-RMSNorm.** -/
theorem funDim_lstm_rms (hd : 1 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hT : 2 ≤ T)
    {layers : Fin L → Layer} (hlstm : ∀ ℓ, (layers ℓ).IsLstm) (hl : ∀ ℓ, (layers ℓ).InScope d)
    (skips : Fin L → Skip) {ε : Fin (L + 1) → ℝ} (hε : ∀ ℓ, 0 < ε ℓ)
    (μ : Measure (Weights d dIn dOut (.rms ε) layers skips)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, Skips.funDimOf (network (.rms ε) layers skips T) θ
        + numFree layers skips * (d * (d - 1) / 2)
      = numParams d dIn dOut layers skips := by
  filter_upwards [funDim_recurrent_rms hd hIn hOut hT hl skips hε μ] with θ h
  rwa [sum_numSlstm_of_isLstm hlstm, add_zero] at h

/-! ### Corollary 2 -/

/-- Helper: networks with identity skips and without skips have the same number of parameters. -/
private theorem numParams_identity (layers : Fin L → Layer) :
    numParams d dIn dOut layers (fun _ => .identity)
      = numParams d dIn dOut layers fun _ => .none := rfl

/-- **Corollary 2 without projections:** "Let all layers be plain […]. Identity skips raise the
functional dimension by exactly `d²`", and by `d (d - 1)/2` under pre-RMSNorm. -/
theorem funDim_identity_eq_plain (hL : 1 ≤ L) (hd : 1 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut)
    (hT : 2 ≤ T) {layers : Fin L → Layer} (hp : ∀ ℓ, (layers ℓ).IsPlain) {χ : HiddenNorm L}
    (hχ : χ.Pos) (μ : Measure (Weights d dIn dOut χ layers fun _ => .identity)) [μ.IsAddHaarMeasure]
    (ν : Measure (Weights d dIn dOut χ layers fun _ => .none)) [ν.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᵐ θ' ∂ν, Skips.funDimOf (network χ layers (fun _ => .identity) T) θ
      = Skips.funDimOf (network χ layers (fun _ => .none) T) θ' + χ.dim d := by
  have hl : ∀ ℓ, (layers ℓ).InScope d := fun ℓ => by
    have h1 := hp ℓ
    revert h1
    cases layers ℓ with
    | projectedLstm n r p => exact fun h2 => h2.elim
    | projectedSlstm n r => exact fun h2 => h2.elim
    | _ => exact fun _ => trivial
  have h1 : numFree layers (fun _ => .identity) = 0 :=
    freeSegments_of_tied_plain (fun _ => rfl) ⟨⟨0, hL⟩, hp _⟩
  have h2 : numFree layers (fun _ => .none) = 1 :=
    freeSegments_of_plain hp fun _ h => by cases h
  filter_upwards [funDim_recurrent hd hIn hOut hT hl (fun _ => .identity) hχ μ] with θ h3
  filter_upwards [funDim_recurrent hd hIn hOut hT hl (fun _ => .none) hχ ν] with θ' h4
  rw [h1, zero_mul, zero_add, numParams_identity] at h3
  rw [h2, one_mul] at h4
  omega

/-- **Corollary 2 with projections:** "Let all layers be […] projected. Identity skips raise the
functional dimension by exactly […] `L d²`", and by `L d (d - 1)/2` under pre-RMSNorm. -/
theorem funDim_identity_eq_projected (hd : 1 ≤ d) (hIn : d ≤ dIn) (hOut : d ≤ dOut) (hT : 2 ≤ T)
    {layers : Fin L → Layer} (hl : ∀ ℓ, (layers ℓ).InScope d) (hp : ∀ ℓ, ¬ (layers ℓ).IsPlain)
    {χ : HiddenNorm L} (hχ : χ.Pos) (μ : Measure (Weights d dIn dOut χ layers fun _ => .identity))
    [μ.IsAddHaarMeasure] (ν : Measure (Weights d dIn dOut χ layers fun _ => .none))
    [ν.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∀ᵐ θ' ∂ν, Skips.funDimOf (network χ layers (fun _ => .identity) T) θ
      = Skips.funDimOf (network χ layers (fun _ => .none) T) θ' + L * χ.dim d := by
  have h1 : numFree layers (fun _ => .identity) = 1 :=
    freeSegments_of_tied_projected (fun _ => rfl) hp
  have h2 : numFree layers (fun _ => .none) = L + 1 :=
    freeSegments_of_projected hp fun _ h => by cases h
  filter_upwards [funDim_recurrent hd hIn hOut hT hl (fun _ => .identity) hχ μ] with θ h3
  filter_upwards [funDim_recurrent hd hIn hOut hT hl (fun _ => .none) hχ ν] with θ' h4
  rw [h1, one_mul, numParams_identity] at h3
  rw [h2, add_mul, one_mul] at h4
  omega

end LSTM
