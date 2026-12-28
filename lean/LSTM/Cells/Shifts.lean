import LSTM.Layers
import LSTM.Main
import LSTM.Words.SkipDefs

/-!
# Shifts of the hidden states

Paper, Proposition 8 (b): "In (b) all word vectors move by the same row `a`, and with them the
hidden states `h_ℓ` by `a A_1 ⋯ A_ℓ`, until the biases of a layer without a skip or the bias of the
readout absorb the change." This is the case (id), without normalization: the biases of a layer move
by `ḃ_g = -a W_g`, for all of its gates, and then the arguments of the gates stand still.

* `Layer.skipValue`: the skip `A` of a layer at its weights: zero without a skip, the identity, or
  the learned matrix.
* `Layer.block_hasShifts`: **every layer lets a shift through, up to its skip.**
* `Layer.generically_skipValue`: the skip of a layer that has one is invertible at generic weights.
-/

namespace LSTM

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

variable {d : ℕ}

/-- **The value of the skip** of a layer at its weights. -/
noncomputable def Layer.skipValue (χ : Normalization) (s : Skip) :
    ∀ l : Layer, (l.block d χ s).Wt → Matrix (Fin d) (Fin d) ℝ
  | .lstm _ => fun q => (s.slot d).val q.2.2
  | .projectedLstm _ true _ => fun q => (s.slot d).val q.2.2
  | .projectedLstm _ false _ => fun q => (s.slot d).val q.2.2
  | .gru => fun q => (s.slot d).val q.2.2
  | .slstm => fun q => (s.slot d).val q.2.2
  | .projectedSlstm _ true => fun q => (s.slot d).val q.2.2
  | .projectedSlstm _ false => fun q => (s.slot d).val q.2.2

/-! ### Cells that let a shift of their inputs through -/

section Cells

variable {D n ρ : Type} [Fintype D] [Fintype n] [Fintype ρ]

/-- **Cells that do not see a shift:** if all inputs `v_t` move by the same row `a`, a motion of the
weights that is linear in `a` keeps the outputs of the cells. -/
private def Cells.Shifts (C : Cells D n ρ) : Prop :=
  ∀ w : C.Wt, ∃ τ : (D → ℝ) →ₗ[ℝ] C.Wt, ∀ (a : D → ℝ) (T : ℕ) (K : Matrix n ρ ℝ)
    (v : Matrix (Fin T) D ℝ), C.out T (w + τ a) K (v + Matrix.of fun _ => a) = C.out T w K v

omit [Fintype n] in
/-- The biases `b - a W` undo the shift `a` of the input of the gates. -/
private theorem arg_shift {J : Type} (W : Matrix D J ℝ) (R : Matrix ρ J ℝ) (b : J → ℝ)
    (a v : D → ℝ) (r : ρ → ℝ) : arg W R (b + -(a ᵥ* W)) (v + a) r = arg W R b v r := by
  rw [arg, arg, Matrix.add_vecMul]
  abel

/-- The same for the token `t` of a sequence that is shifted as a whole. -/
private theorem arg_shift_row {J : Type} {T : ℕ} (W : Matrix D J ℝ) (R : Matrix ρ J ℝ)
    (b : J → ℝ) (a : D → ℝ) (v : Matrix (Fin T) D ℝ) (t : Fin T) (r : ρ → ℝ) :
    arg W R (b + -(a ᵥ* W)) ((v + Matrix.of fun _ => a : Matrix (Fin T) D ℝ) t) r
      = arg W R b (v t) r :=
  arg_shift W R b a (v t) r

/-- Helper: LSTM cells before the first token. -/
private theorem lstmStates_zero_shift {T : ℕ} (W : Matrix D (Gate × n) ℝ)
    (R : Matrix ρ (Gate × n) ℝ) (b : Gate × n → ℝ) (π : Peep × n → ℝ) (K : Matrix n ρ ℝ)
    (v : Matrix (Fin T) D ℝ) : lstmStates W R b π K v 0 = (0, 0) := rfl

/-- Helper: the recursion of LSTM cells. -/
private theorem lstmStates_succ_shift {T : ℕ} (W : Matrix D (Gate × n) ℝ)
    (R : Matrix ρ (Gate × n) ℝ) (b : Gate × n → ℝ) (π : Peep × n → ℝ) (K : Matrix n ρ ℝ)
    (v : Matrix (Fin T) D ℝ) (t : Fin T) :
    lstmStates W R b π K v t.succ = lstmStep (arg W R b (v t)
      ((lstmStates W R b π K v t.castSucc).2 ᵥ* K)) π (lstmStates W R b π K v t.castSucc).1 :=
  Fin.induction_succ _ _ t

/-- Helper: sLSTM cells before the first token. -/
private theorem slstmStates_zero_shift {T : ℕ} (W : Matrix D (Gate × n) ℝ)
    (R : Matrix ρ (Gate × n) ℝ) (b : Gate × n → ℝ) (K : Matrix n ρ ℝ) (v : Matrix (Fin T) D ℝ) :
    slstmStates W R b K v 0 = (0, 0, 0) := rfl

/-- Helper: the recursion of sLSTM cells. -/
private theorem slstmStates_succ_shift {T : ℕ} (W : Matrix D (Gate × n) ℝ)
    (R : Matrix ρ (Gate × n) ℝ) (b : Gate × n → ℝ) (K : Matrix n ρ ℝ) (v : Matrix (Fin T) D ℝ)
    (t : Fin T) : slstmStates W R b K v t.succ = slstmStep (arg W R b (v t)
      ((slstmStates W R b K v t.castSucc).2.2 ᵥ* K)) (slstmStates W R b K v t.castSucc).1
        (slstmStates W R b K v t.castSucc).2.1 :=
  Fin.induction_succ _ _ t

/-- Helper: GRU cells before the first token. -/
private theorem gruStates_zero_shift {T : ℕ} (W : Matrix D (GruGate × n) ℝ)
    (R : Matrix n (GruGate × n) ℝ) (b : GruGate × n → ℝ) (v : Matrix (Fin T) D ℝ) :
    gruStates W R b v 0 = 0 := rfl

/-- Helper: the recursion of GRU cells. -/
private theorem gruStates_succ_shift {T : ℕ} (W : Matrix D (GruGate × n) ℝ)
    (R : Matrix n (GruGate × n) ℝ) (b : GruGate × n → ℝ) (v : Matrix (Fin T) D ℝ) (t : Fin T) :
    gruStates W R b v t.succ = gruStep W R b (v t) (gruStates W R b v t.castSucc) :=
  Fin.induction_succ _ _ t

/-- The motion `-a W` of the biases, linear in the row `a`. -/
private def shiftBias {J : Type} (W : Matrix D J ℝ) : (D → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun a := -(a ᵥ* W)
  map_add' a a' := by rw [Matrix.add_vecMul, neg_add]
  map_smul' c a := by rw [Matrix.smul_vecMul, RingHom.id_apply, smul_neg]

/-- LSTM cells do not see a shift. -/
private theorem lstm_shifts (p : Slot (Peep × n → ℝ)) : (lstm p : Cells D n ρ).Shifts := by
  intro w
  let τ : (D → ℝ) →ₗ[ℝ] (lstm p : Cells D n ρ).Wt :=
    LinearMap.prod (0 : (D → ℝ) →ₗ[ℝ] Matrix D (Gate × n) ℝ)
      (LinearMap.prod (0 : (D → ℝ) →ₗ[ℝ] Matrix ρ (Gate × n) ℝ)
        (LinearMap.prod (shiftBias w.1) (0 : (D → ℝ) →ₗ[ℝ] p.Q)))
  refine ⟨τ, fun a T K v => ?_⟩
  have hw : w + τ a = (w.1, w.2.1, w.2.2.1 + -(a ᵥ* w.1), w.2.2.2) :=
    Prod.ext (add_zero w.1) (Prod.ext (add_zero w.2.1) (Prod.ext rfl (add_zero w.2.2.2)))
  rw [hw]
  -- the contents and the outputs after every token are the same
  have key : ∀ t : Fin (T + 1), lstmStates w.1 w.2.1 (w.2.2.1 + -(a ᵥ* w.1)) (p.val w.2.2.2) K
      (v + Matrix.of fun _ => a) t = lstmStates w.1 w.2.1 w.2.2.1 (p.val w.2.2.2) K v t := by
    intro t
    induction t using Fin.induction with
    | zero => rw [lstmStates_zero_shift, lstmStates_zero_shift]
    | succ t ih => rw [lstmStates_succ_shift, lstmStates_succ_shift, ih, arg_shift_row]
  exact Matrix.ext fun t j => congrFun (congrArg Prod.snd (key t.succ)) j

/-- sLSTM cells do not see a shift. -/
private theorem slstm_shifts : (slstm : Cells D n ρ).Shifts := by
  intro w
  let τ : (D → ℝ) →ₗ[ℝ] (slstm : Cells D n ρ).Wt :=
    LinearMap.prod (0 : (D → ℝ) →ₗ[ℝ] Matrix D (Gate × n) ℝ)
      (LinearMap.prod (0 : (D → ℝ) →ₗ[ℝ] Matrix ρ (Gate × n) ℝ) (shiftBias w.1))
  refine ⟨τ, fun a T K v => ?_⟩
  have hw : w + τ a = (w.1, w.2.1, w.2.2 + -(a ᵥ* w.1)) :=
    Prod.ext (add_zero w.1) (Prod.ext (add_zero w.2.1) rfl)
  rw [hw]
  -- the contents, the normalizers and the outputs after every token are the same
  have key : ∀ t : Fin (T + 1), slstmStates w.1 w.2.1 (w.2.2 + -(a ᵥ* w.1)) K
      (v + Matrix.of fun _ => a) t = slstmStates w.1 w.2.1 w.2.2 K v t := by
    intro t
    induction t using Fin.induction with
    | zero => rw [slstmStates_zero_shift, slstmStates_zero_shift]
    | succ t ih => rw [slstmStates_succ_shift, slstmStates_succ_shift, ih, arg_shift_row]
  exact Matrix.ext fun t j => congrFun (congrArg (fun s => s.2.2) (key t.succ)) j

/-- GRU cells do not see a shift. -/
private theorem gru_shifts : (gru : Cells D n n).Shifts := by
  intro w
  let τ : (D → ℝ) →ₗ[ℝ] (gru : Cells D n n).Wt :=
    LinearMap.prod (0 : (D → ℝ) →ₗ[ℝ] Matrix D (GruGate × n) ℝ)
      (LinearMap.prod (0 : (D → ℝ) →ₗ[ℝ] Matrix n (GruGate × n) ℝ) (shiftBias w.1))
  refine ⟨τ, fun a T K v => ?_⟩
  have hw : w + τ a = (w.1, w.2.1, w.2.2 + -(a ᵥ* w.1)) :=
    Prod.ext (add_zero w.1) (Prod.ext (add_zero w.2.1) rfl)
  rw [hw]
  -- the outputs after every token are the same
  have key : ∀ t : Fin (T + 1), gruStates w.1 w.2.1 (w.2.2 + -(a ᵥ* w.1))
      (v + Matrix.of fun _ => a) t = gruStates w.1 w.2.1 w.2.2 v t := by
    intro t
    induction t using Fin.induction with
    | zero => rw [gruStates_zero_shift, gruStates_zero_shift]
    | succ t ih =>
      rw [gruStates_succ_shift, gruStates_succ_shift, ih]
      simp only [gruStep, arg_shift_row]
  exact Matrix.ext fun t j => congrFun (key t.succ) j

end Cells

/-! ### Layers -/

/-- **A block lets shifts through** if a motion `τ a` of its weights and the shift `a` of the hidden
state before it together shift its output by exactly `a A`. -/
private theorem hasShifts_of_forall {b : Block (Fin d)}
    (hb : ∀ T, AnalyticOnNhd ℝ (fun p : b.Wt × Matrix (Fin T) (Fin d) ℝ => b.out T p.1 p.2)
      Set.univ) {A : b.Wt → Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ q : b.Wt, ∃ τ : (Fin d → ℝ) →ₗ[ℝ] b.Wt, ∀ (a : Fin d → ℝ) (T : ℕ)
      (h : Matrix (Fin T) (Fin d) ℝ), b.out T (q + τ a) (h + Matrix.of fun _ => a)
        = b.out T q h + Matrix.of fun _ => a ᵥ* A q) : b.HasShifts A := by
  intro q
  obtain ⟨τ, hτ⟩ := h q
  refine ⟨τ, fun a T h => ?_⟩
  -- the derivative along the line `(q + s τ a, h + s 1 a)`, by the chain rule
  have h1 := hasDerivAt_comp_prod (F := fun p : b.Wt × Matrix (Fin T) (Fin d) ℝ => b.out T p.1 p.2)
    (hb T _ (Set.mem_univ _)).differentiableAt (hasDerivAt_line q (τ a))
    (hasDerivAt_line h (Matrix.of fun _ => a))
  simp only [zero_smul, add_zero] at h1
  -- and by the formula for the output
  refine h1.unique ((hasDerivAt_line (b.out T q h) _).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_))
  have h2 := hτ (s • a) T h
  rw [map_smul, Matrix.smul_vecMul] at h2
  exact h2

/-- A layer whose cells do not see a shift lets it through up to its skip. -/
private theorem cellBlock_hasShifts {n ρ : Type} [Fintype n] [Fintype ρ] {C : Cells (Fin d) n ρ}
    (hC : C.Shifts) {read : Matrix n (Fin d) ℝ → Matrix n ρ ℝ} {write : Slot (Matrix n (Fin d) ℝ)}
    {skip : Slot (Matrix (Fin d) (Fin d) ℝ)}
    (hb : ∀ T, AnalyticOnNhd ℝ (fun p : (cellBlock C read write skip .none).Wt
      × Matrix (Fin T) (Fin d) ℝ => (cellBlock C read write skip .none).out T p.1 p.2) Set.univ) :
    (cellBlock C read write skip .none).HasShifts fun q => skip.val q.2.2 := by
  refine hasShifts_of_forall hb fun q => ?_
  obtain ⟨τ, hτ⟩ := hC q.1
  let τ' : (Fin d → ℝ) →ₗ[ℝ] (cellBlock C read write skip .none).Wt :=
    (LinearMap.inl ℝ C.Wt (write.Q × skip.Q)).comp τ
  refine ⟨τ', fun a T h => ?_⟩
  have hq : q + τ' a = (q.1 + τ a, q.2) :=
    Prod.ext rfl (add_zero q.2)
  rw [hq]
  show (h + Matrix.of fun _ => a) * skip.val q.2.2
      + C.out T (q.1 + τ a) (read (write.val q.2.1)) (h + Matrix.of fun _ => a) * write.val q.2.1
    = h * skip.val q.2.2 + C.out T q.1 (read (write.val q.2.1)) h * write.val q.2.1
      + Matrix.of fun _ => a ᵥ* skip.val q.2.2
  have h1 : (Matrix.of fun _ : Fin T => a) * skip.val q.2.2
      = Matrix.of fun _ => a ᵥ* skip.val q.2.2 := rfl
  rw [hτ, Matrix.add_mul, h1, add_right_comm]

/-- **Every layer lets a shift of the hidden state through, up to its skip,** without
normalization. -/
theorem Layer.block_hasShifts (l : Layer) (s : Skip) :
    (l.block d .none s).HasShifts (l.skipValue .none s) := by
  have hb := fun l : Layer => (l.block_hasSymmetries (d := d) s (χ := .none) trivial).analytic
  cases l with
  | lstm p =>
    exact cellBlock_hasShifts (C := LSTM.lstm (n := Fin d) (ρ := Fin d) (peepholeSlot d p))
      (read := fun _ => 1) (write := .fixed 1) (skip := s.slot d) (lstm_shifts _) (hb (.lstm p))
  | projectedLstm n r p =>
    cases r with
    | true =>
      exact cellBlock_hasShifts (C := LSTM.lstm (n := Fin n) (ρ := Fin d) (peepholeSlot n p))
        (read := id) (write := .trained) (skip := s.slot d) (lstm_shifts _)
        (hb (.projectedLstm n true p))
    | false =>
      exact cellBlock_hasShifts (C := LSTM.lstm (n := Fin n) (ρ := Fin n) (peepholeSlot n p))
        (read := fun _ => 1) (write := .trained) (skip := s.slot d) (lstm_shifts _)
        (hb (.projectedLstm n false p))
  | gru =>
    exact cellBlock_hasShifts (C := LSTM.gru (n := Fin d)) (read := fun _ => 1)
      (write := .fixed 1) (skip := s.slot d) gru_shifts (hb .gru)
  | slstm =>
    exact cellBlock_hasShifts (C := LSTM.slstm (n := Fin d) (ρ := Fin d)) (read := fun _ => 1)
      (write := .fixed 1) (skip := s.slot d) slstm_shifts (hb .slstm)
  | projectedSlstm n r =>
    cases r with
    | true =>
      exact cellBlock_hasShifts (C := LSTM.slstm (n := Fin n) (ρ := Fin d)) (read := id)
        (write := .trained) (skip := s.slot d) slstm_shifts (hb (.projectedSlstm n true))
    | false =>
      exact cellBlock_hasShifts (C := LSTM.slstm (n := Fin n) (ρ := Fin n)) (read := fun _ => 1)
        (write := .trained) (skip := s.slot d) slstm_shifts (hb (.projectedSlstm n false))

/-- A layer without a skip lets nothing through. -/
theorem Layer.skipValue_none (l : Layer) (χ : Normalization) (q : (l.block d χ .none).Wt) :
    l.skipValue χ .none q = 0 := by
  cases l with
  | projectedLstm n r p => cases r <;> exact Slot.val_fixed _ _
  | projectedSlstm n r => cases r <;> exact Slot.val_fixed _ _
  | _ => exact Slot.val_fixed _ _

/-- The value of a skip other than none is invertible at generic weights of the skip. -/
private theorem generically_isUnit_skip {s : Skip} (hs : s ≠ .none) :
    Generically fun a : (s.slot d).Q => IsUnit ((s.slot d).val a).det := by
  cases s with
  | none => exact absurd rfl hs
  | identity =>
    refine Generically.of_forall fun a => ?_
    have h1 : (Skip.identity.slot d).val a = 1 := Slot.val_fixed _ a
    rw [h1, Matrix.det_one]
    exact isUnit_one
  | learned =>
    -- a square matrix of full rank is invertible
    refine Generically.mono (E := Matrix (Fin d) (Fin d) ℝ) (generically_rank_eq_card le_rfl)
      fun A hA => ?_
    obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin d) (Fin d) ℝ, B * A = 1 :=
      Matrix.vecMul_surjective_iff_exists_left_inverse.1
        (Matrix.vecMul_surjective_iff_rank_eq_card.2 hA)
    have h1 : (Skip.learned.slot d).val A = A := Slot.val_trained A
    rw [h1]
    exact Matrix.isUnit_det_of_left_inverse hB

/-- The same at generic weights of a layer, whose last coordinate is the skip. -/
private theorem generically_isUnit_last {W Q : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {s : Skip} (hs : s ≠ .none) :
    Generically fun q : W × Q × (s.slot d).Q => IsUnit ((s.slot d).val q.2.2).det :=
  (generically_isUnit_skip hs).comp_linearMap ((ContinuousLinearMap.snd ℝ Q (s.slot d).Q).comp
    (ContinuousLinearMap.snd ℝ W (Q × (s.slot d).Q))) fun a => ⟨(0, 0, a), rfl⟩

/-- The skip of a layer that has one is invertible at generic weights. -/
theorem Layer.generically_skipValue (l : Layer) (χ : Normalization) {s : Skip} (hs : s ≠ .none) :
    Generically fun q : (l.block d χ s).Wt => IsUnit (l.skipValue χ s q).det := by
  cases l with
  | projectedLstm n r p => cases r <;> exact generically_isUnit_last hs
  | projectedSlstm n r => cases r <;> exact generically_isUnit_last hs
  | _ => exact generically_isUnit_last hs

end LSTM
