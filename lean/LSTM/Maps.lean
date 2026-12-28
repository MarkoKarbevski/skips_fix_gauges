import HyperLatent.Networks.ChangeOfBasis
import LSTM.Main

/-!
# The changes of the weights that the paper names

Paper, Section 3: "Replace a hidden state `h_ℓ` by `h_ℓ G_ℓ` with an invertible matrix `G_ℓ`. […] A
plain layer has no matrix behind its cells, so we set `G_ℓ = I` there. At an identity skip
`G_ℓ = G_{ℓ-1}`. Then the maps

  `E ↦ E G_0`, `W^ℓ ↦ G_{ℓ-1}⁻¹ W^ℓ`, `P_ℓ ↦ P_ℓ G_ℓ`, `A_ℓ ↦ G_{ℓ-1}⁻¹ A_ℓ G_ℓ`, `D ↦ G_L⁻¹ D`

preserve the function, for the four matrices `W^ℓ` of every layer and every learned skip `A_ℓ`. If
layer `ℓ` reads back `m_t P_ℓ`, its four matrices `R^ℓ` become `G_ℓ⁻¹ R^ℓ`. Under pre-RMSNorm the
`G_ℓ` are orthogonal, and then `N(h G) = N(h) G`." This is equation (3). Section 4: "A common factor
of all input gates of a cell cancels in `c_t/ν_t`, so the bias `b_i` has no effect."

* `Layer.Change`: the maps (3) for one layer and its skip, with the matrices `G` before and `G'`
  behind it, together with any change of the biases `b_i` of sLSTM cells. The conditions `G' = I`
  for a plain layer and `G' = G` for an identity skip are the maps `P ↦ P G'` and `A ↦ G⁻¹ A G'` at
  the fixed values `P = I` and `A = I`: `Layer.Change.eq_one`, `Layer.Change.eq_of_identity`.
* `Named`: **the maps (3) for a network,** with the changes of the biases `b_i`.
* `Named.network_eq`: **they preserve the function.**
-/

namespace LSTM

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

/-! ### The maps for one layer -/

section Cells

variable {d n ρ : Type} [Fintype d] [Fintype n] [Fintype ρ]

/-- The maps for LSTM cells: `W ↦ B W` and `R ↦ Y R`. -/
def changeLstm (p : Slot (Peep × n → ℝ)) (B : Matrix d d ℝ) (Y : Matrix ρ ρ ℝ)
    (w w' : (lstm p : Cells d n ρ).Wt) : Prop :=
  w' = (B * w.1, Y * w.2.1, w.2.2)

/-- The maps for sLSTM cells: `W ↦ B W` and `R ↦ Y R`, and any change of the biases `b_i`. -/
def changeSlstm (B : Matrix d d ℝ) (Y : Matrix ρ ρ ℝ) (w w' : (slstm : Cells d n ρ).Wt) : Prop :=
  w'.1 = B * w.1 ∧ w'.2.1 = Y * w.2.1 ∧ ∀ g j, g ≠ .i → w'.2.2 (g, j) = w.2.2 (g, j)

/-- The maps for GRU cells: `W ↦ B W`. -/
def changeGru (B : Matrix d d ℝ) (w w' : (gru : Cells d n n).Wt) : Prop :=
  w' = (B * w.1, w.2)

/-- The maps for a layer with the cells `C` and with its skip: `cells` for the weights of the cells,
`P ↦ P G'` and `A ↦ G⁻¹ A G'`. -/
def ChangeBlock [DecidableEq d] (C : Cells d n ρ) (write : Slot (Matrix n d ℝ))
    (skip : Slot (Matrix d d ℝ)) (cells : C.Wt → C.Wt → Prop) (G G' : Matrix d d ℝ)
    (q q' : C.Wt × write.Q × skip.Q) : Prop :=
  cells q.1 q'.1 ∧ write.val q'.2.1 = write.val q.2.1 * G'
    ∧ skip.val q'.2.2 = G⁻¹ * skip.val q.2.2 * G'

end Cells

variable {d dIn dOut L T : ℕ}

/-- **The maps (3) for one layer and its skip,** with the change of basis `G` before and `G'` behind
the layer. If the layer reads back `m_t P`, its matrices `R` become `G'⁻¹ R`. -/
def Layer.Change (χ : Normalization) (s : Skip) (G G' : Matrix (Fin d) (Fin d) ℝ) :
    ∀ l : Layer, (l.block d χ s).Wt → (l.block d χ s).Wt → Prop
  | .lstm p => ChangeBlock (LSTM.lstm (n := Fin d) (ρ := Fin d) (peepholeSlot d p)) (.fixed 1)
      (s.slot d) (changeLstm (peepholeSlot d p) G⁻¹ 1) G G'
  | .projectedLstm n true p => ChangeBlock (LSTM.lstm (n := Fin n) (ρ := Fin d) (peepholeSlot n p))
      .trained (s.slot d) (changeLstm (peepholeSlot n p) G⁻¹ G'⁻¹) G G'
  | .projectedLstm n false p => ChangeBlock (LSTM.lstm (n := Fin n) (ρ := Fin n) (peepholeSlot n p))
      .trained (s.slot d) (changeLstm (peepholeSlot n p) G⁻¹ 1) G G'
  | .gru => ChangeBlock (LSTM.gru (n := Fin d)) (.fixed 1) (s.slot d) (changeGru G⁻¹) G G'
  | .slstm => ChangeBlock (LSTM.slstm (n := Fin d) (ρ := Fin d)) (.fixed 1) (s.slot d)
      (changeSlstm G⁻¹ 1) G G'
  | .projectedSlstm n true => ChangeBlock (LSTM.slstm (n := Fin n) (ρ := Fin d)) .trained
      (s.slot d) (changeSlstm G⁻¹ G'⁻¹) G G'
  | .projectedSlstm n false => ChangeBlock (LSTM.slstm (n := Fin n) (ρ := Fin n)) .trained
      (s.slot d) (changeSlstm G⁻¹ 1) G G'

/-- "A plain layer has no matrix behind its cells, so we set `G_ℓ = I` there." -/
theorem Layer.Change.eq_one {χ : Normalization} {s : Skip} {G G' : Matrix (Fin d) (Fin d) ℝ}
    {l : Layer} {q q' : (l.block d χ s).Wt} (h : l.Change χ s G G' q q') (hl : l.IsPlain) :
    G' = 1 := by
  have key : ∀ p p' : (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).Q,
      (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).val p'
        = (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).val p * G' → G' = 1 := by
    intro p p' h
    rw [Slot.val_fixed, Slot.val_fixed, Matrix.one_mul] at h
    exact h.symm
  cases l with
  | lstm p => exact key _ _ h.2.1
  | projectedLstm n r p => exact hl.elim
  | gru => exact key _ _ h.2.1
  | slstm => exact key _ _ h.2.1
  | projectedSlstm n r => exact hl.elim

/-- Helper: the maps for the skip, for any layer. -/
private theorem Layer.Change.skip {χ : Normalization} {s : Skip}
    {G G' : Matrix (Fin d) (Fin d) ℝ} {l : Layer} {q q' : (l.block d χ s).Wt}
    (h : l.Change χ s G G' q q') :
    ∃ a a' : (s.slot d).Q, (s.slot d).val a' = G⁻¹ * (s.slot d).val a * G' := by
  cases l with
  | lstm p => exact ⟨_, _, h.2.2⟩
  | projectedLstm n r p => cases r <;> exact ⟨_, _, h.2.2⟩
  | gru => exact ⟨_, _, h.2.2⟩
  | slstm => exact ⟨_, _, h.2.2⟩
  | projectedSlstm n r => cases r <;> exact ⟨_, _, h.2.2⟩

/-- "At an identity skip `G_ℓ = G_{ℓ-1}`." -/
theorem Layer.Change.eq_of_identity {χ : Normalization} {s : Skip}
    {G G' : Matrix (Fin d) (Fin d) ℝ} (hG : IsUnit G.det) {l : Layer} {q q' : (l.block d χ s).Wt}
    (h : l.Change χ s G G' q q') (hs : s = .identity) : G' = G := by
  subst hs
  obtain ⟨a, a', h1⟩ := h.skip
  have h2 : ∀ a : (Skip.identity.slot d).Q, (Skip.identity.slot d).val a = 1 := fun a =>
    Slot.val_fixed _ a
  rw [h2, h2, Matrix.mul_one] at h1
  calc G' = G * (G⁻¹ * G') := (Matrix.mul_nonsing_inv_cancel_left G G' hG).symm
    _ = G := by rw [← h1, Matrix.mul_one]

section Cells

variable {d n ρ : Type} [Fintype d] [Fintype n] [Fintype ρ]

/-- Helper: the arguments of the gates stay the same. -/
private theorem arg_change {J : Type} {B : Matrix d d ℝ} {Y : Matrix ρ ρ ℝ} (W : Matrix d J ℝ)
    (R : Matrix ρ J ℝ) (b : J → ℝ) {v v' : d → ℝ} (hv : v' ᵥ* B = v) {r r' : ρ → ℝ}
    (hr : r' ᵥ* Y = r) : arg (B * W) (Y * R) b v' r' = arg W R b v r := by
  rw [arg, arg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hv, hr]

/-- Helper: the rows of `v' B = v`. -/
private theorem row_mul {T : Type} {B : Matrix d d ℝ} {v v' : Matrix T d ℝ} (h : v' * B = v)
    (t : T) : v' t ᵥ* B = v t := by
  subst h
  exact (Matrix.mul_apply_eq_vecMul v' B t).symm

/-- Helper: LSTM cells before the first token. -/
private theorem lstmStates_zero_map {T : ℕ} (W : Matrix d (Gate × n) ℝ) (R : Matrix ρ (Gate × n) ℝ)
    (b : Gate × n → ℝ) (π : Peep × n → ℝ) (K : Matrix n ρ ℝ) (v : Matrix (Fin T) d ℝ) :
    lstmStates W R b π K v 0 = (0, 0) := rfl

/-- Helper: the recursion of LSTM cells. -/
private theorem lstmStates_succ_map {T : ℕ} (W : Matrix d (Gate × n) ℝ) (R : Matrix ρ (Gate × n) ℝ)
    (b : Gate × n → ℝ) (π : Peep × n → ℝ) (K : Matrix n ρ ℝ) (v : Matrix (Fin T) d ℝ) (t : Fin T) :
    lstmStates W R b π K v t.succ = lstmStep (arg W R b (v t)
      ((lstmStates W R b π K v t.castSucc).2 ᵥ* K)) π (lstmStates W R b π K v t.castSucc).1 :=
  Fin.induction_succ _ _ t

/-- Helper: sLSTM cells before the first token. -/
private theorem slstmStates_zero_map {T : ℕ} (W : Matrix d (Gate × n) ℝ)
    (R : Matrix ρ (Gate × n) ℝ) (b : Gate × n → ℝ) (K : Matrix n ρ ℝ) (v : Matrix (Fin T) d ℝ) :
    slstmStates W R b K v 0 = (0, 0, 0) := rfl

/-- Helper: the recursion of sLSTM cells. -/
private theorem slstmStates_succ_map {T : ℕ} (W : Matrix d (Gate × n) ℝ)
    (R : Matrix ρ (Gate × n) ℝ) (b : Gate × n → ℝ) (K : Matrix n ρ ℝ) (v : Matrix (Fin T) d ℝ)
    (t : Fin T) : slstmStates W R b K v t.succ = slstmStep (arg W R b (v t)
      ((slstmStates W R b K v t.castSucc).2.2 ᵥ* K)) (slstmStates W R b K v t.castSucc).1
        (slstmStates W R b K v t.castSucc).2.1 :=
  Fin.induction_succ _ _ t

/-- Helper: GRU cells before the first token. -/
private theorem gruStates_zero_map {T : ℕ} (W : Matrix d (GruGate × n) ℝ)
    (R : Matrix n (GruGate × n) ℝ) (b : GruGate × n → ℝ) (v : Matrix (Fin T) d ℝ) :
    gruStates W R b v 0 = 0 := rfl

/-- Helper: the recursion of GRU cells. -/
private theorem gruStates_succ_map {T : ℕ} (W : Matrix d (GruGate × n) ℝ)
    (R : Matrix n (GruGate × n) ℝ) (b : GruGate × n → ℝ) (v : Matrix (Fin T) d ℝ) (t : Fin T) :
    gruStates W R b v t.succ = gruStep W R b (v t) (gruStates W R b v t.castSucc) :=
  Fin.induction_succ _ _ t

/-- LSTM cells compute the same outputs after the maps, from the inputs `v'` with `v' B = v` and the
matrix `K'` with `K' Y = K`. -/
theorem lstm_out_change {p : Slot (Peep × n → ℝ)} {B : Matrix d d ℝ} {Y : Matrix ρ ρ ℝ}
    {w w' : (lstm p : Cells d n ρ).Wt} (h : changeLstm p B Y w w') {K K' : Matrix n ρ ℝ}
    (hK : K' * Y = K) {T : ℕ} {v v' : Matrix (Fin T) d ℝ} (hv : v' * B = v) :
    (lstm p).out T w' K' v' = (lstm p).out T w K v := by
  subst h
  have key : ∀ t : Fin (T + 1), lstmStates (B * w.1) (Y * w.2.1) w.2.2.1 (p.val w.2.2.2) K' v' t
      = lstmStates w.1 w.2.1 w.2.2.1 (p.val w.2.2.2) K v t := by
    intro t
    induction t using Fin.induction with
    | zero => rw [lstmStates_zero_map, lstmStates_zero_map]
    | succ t ih =>
      rw [lstmStates_succ_map, lstmStates_succ_map, ih, arg_change w.1 w.2.1 w.2.2.1 (row_mul hv t)
        (by rw [Matrix.vecMul_vecMul, hK])]
  exact Matrix.ext fun t j => congrFun (congrArg Prod.snd (key t.succ)) j

/-- GRU cells compute the same outputs after the maps. -/
theorem gru_out_change {B : Matrix d d ℝ} {w w' : (gru : Cells d n n).Wt} (h : changeGru B w w')
    {K K' : Matrix n n ℝ} {T : ℕ} {v v' : Matrix (Fin T) d ℝ} (hv : v' * B = v) :
    gru.out T w' K' v' = gru.out T w K v := by
  classical
  subst h
  have h1 : ∀ (v v' : d → ℝ), v' ᵥ* B = v → ∀ m : n → ℝ,
      arg (B * w.1) w.2.1 w.2.2 v' m = arg w.1 w.2.1 w.2.2 v m := fun v v' hv m => by
    have h2 := arg_change (Y := (1 : Matrix n n ℝ)) w.1 w.2.1 w.2.2 hv (Matrix.vecMul_one m)
    rwa [Matrix.one_mul] at h2
  have key : ∀ t : Fin (T + 1), gruStates (B * w.1) w.2.1 w.2.2 v' t
      = gruStates w.1 w.2.1 w.2.2 v t := by
    intro t
    induction t using Fin.induction with
    | zero => rw [gruStates_zero_map, gruStates_zero_map]
    | succ t ih =>
      rw [gruStates_succ_map, gruStates_succ_map, ih]
      simp only [gruStep, h1 _ _ (row_mul hv t)]
  exact Matrix.ext fun t j => congrFun (key t.succ) j

omit [Fintype n] in
/-- Helper: one token of sLSTM cells, if the input gate, the content and the normalizer of every
cell are multiplied by the same number `k j`. -/
private theorem slstmStep_mul {e e' : Gate × n → ℝ} {k : n → ℝ} (hk : ∀ j, k j ≠ 0)
    (hi : ∀ j, Real.exp (e' (.i, j)) = k j * Real.exp (e (.i, j)))
    (he : ∀ g j, g ≠ .i → e' (g, j) = e (g, j)) (c ν : n → ℝ) :
    slstmStep e' (fun j => k j * c j) (fun j => k j * ν j)
      = (fun j => k j * (slstmStep e c ν).1 j, fun j => k j * (slstmStep e c ν).2.1 j,
        (slstmStep e c ν).2.2) := by
  have e1 : ∀ j, (slstmStep e' (fun j => k j * c j) (fun j => k j * ν j)).1 j
      = k j * (slstmStep e c ν).1 j := fun j => by
    show Real.sigmoid (e' (.f, j)) * (k j * c j) + Real.exp (e' (.i, j)) * Real.tanh (e' (.z, j))
      = k j * (Real.sigmoid (e (.f, j)) * c j + Real.exp (e (.i, j)) * Real.tanh (e (.z, j)))
    rw [he .f j (by decide), he .z j (by decide), hi]
    ring
  have e2 : ∀ j, (slstmStep e' (fun j => k j * c j) (fun j => k j * ν j)).2.1 j
      = k j * (slstmStep e c ν).2.1 j := fun j => by
    show Real.sigmoid (e' (.f, j)) * (k j * ν j) + Real.exp (e' (.i, j))
      = k j * (Real.sigmoid (e (.f, j)) * ν j + Real.exp (e (.i, j)))
    rw [he .f j (by decide), hi]
    ring
  refine Prod.ext (funext e1) (Prod.ext (funext e2) (funext fun j => ?_))
  show Real.sigmoid (e' (.o, j)) * ((slstmStep e' (fun j => k j * c j) (fun j => k j * ν j)).1 j
      / (slstmStep e' (fun j => k j * c j) (fun j => k j * ν j)).2.1 j)
    = Real.sigmoid (e (.o, j)) * ((slstmStep e c ν).1 j / (slstmStep e c ν).2.1 j)
  rw [e1, e2, he .o j (by decide), mul_div_mul_left _ _ (hk j)]

/-- sLSTM cells compute the same outputs after the maps: a change of `b_i` multiplies the content
and the normalizer of a cell by the same positive number at every token. -/
theorem slstm_out_change {B : Matrix d d ℝ} {Y : Matrix ρ ρ ℝ} {w w' : (slstm : Cells d n ρ).Wt}
    (h : changeSlstm B Y w w') {K K' : Matrix n ρ ℝ} (hK : K' * Y = K) {T : ℕ}
    {v v' : Matrix (Fin T) d ℝ} (hv : v' * B = v) :
    slstm.out T w' K' v' = slstm.out T w K v := by
  obtain ⟨h1, h2, h3⟩ := h
  -- the factor of the cell `j`
  let k : n → ℝ := fun j => Real.exp (w'.2.2 (.i, j) - w.2.2 (.i, j))
  have hk : ∀ j, k j ≠ 0 := fun j => (Real.exp_pos _).ne'
  have harg : ∀ t (m : n → ℝ) g j, arg w'.1 w'.2.1 w'.2.2 (v' t) (m ᵥ* K') (g, j)
      = arg w.1 w.2.1 w.2.2 (v t) (m ᵥ* K) (g, j) + (w'.2.2 (g, j) - w.2.2 (g, j)) := by
    intro t m g j
    have h4 := congrFun (arg_change w.1 w.2.1 0 (row_mul hv t)
      (show (m ᵥ* K') ᵥ* Y = m ᵥ* K by rw [Matrix.vecMul_vecMul, hK])) (g, j)
    rw [h1, h2]
    simp only [arg, Pi.add_apply, Pi.zero_apply, add_zero] at h4 ⊢
    linarith
  have key : ∀ t : Fin (T + 1), slstmStates w'.1 w'.2.1 w'.2.2 K' v' t
      = (fun j => k j * (slstmStates w.1 w.2.1 w.2.2 K v t).1 j,
        fun j => k j * (slstmStates w.1 w.2.1 w.2.2 K v t).2.1 j,
        (slstmStates w.1 w.2.1 w.2.2 K v t).2.2) := by
    intro t
    induction t using Fin.induction with
    | zero =>
      rw [slstmStates_zero_map, slstmStates_zero_map]
      exact Prod.ext (funext fun j => (mul_zero _).symm)
        (Prod.ext (funext fun j => (mul_zero _).symm) rfl)
    | succ t ih =>
      rw [slstmStates_succ_map, slstmStates_succ_map, ih]
      refine slstmStep_mul hk (fun j => ?_) (fun g j hg => ?_) _ _
      · rw [harg, Real.exp_add, mul_comm]
      · rw [harg, h3 g j hg, sub_self, add_zero]
  exact Matrix.ext fun t j => congrFun (congrArg (fun s => s.2.2) (key t.succ)) j

omit [Fintype ρ] in
/-- Helper: a layer in the new bases, if its cells compute the same outputs. -/
private theorem changeBlock_out_eq [DecidableEq d] {C : Cells d n ρ}
    {read : Matrix n d ℝ → Matrix n ρ ℝ} {write : Slot (Matrix n d ℝ)} {skip : Slot (Matrix d d ℝ)}
    {χ : Normalization} {cells : C.Wt → C.Wt → Prop} {G G' : Matrix d d ℝ} (hG : χ.Passes G)
    {T : ℕ} (hcells : ∀ w w' (P : Matrix n d ℝ) (v : Matrix (Fin T) d ℝ), cells w w' →
      C.out T w' (read (P * G')) (v * G) = C.out T w (read P) v)
    {q q' : C.Wt × write.Q × skip.Q} (h : ChangeBlock C write skip cells G G' q q')
    (H : Matrix (Fin T) d ℝ) : (cellBlock C read write skip χ).out T q' (H * G)
      = (cellBlock C read write skip χ).out T q H * G' := by
  obtain ⟨h1, h2, h3⟩ := h
  show H * G * skip.val q'.2.2 + C.out T q'.1 (read (write.val q'.2.1)) (χ.map (H * G))
      * write.val q'.2.1
    = (H * skip.val q.2.2 + C.out T q.1 (read (write.val q.2.1)) (χ.map H) * write.val q.2.1) * G'
  rw [h2, h3, Normalization.map_mul hG, hcells _ _ _ _ h1, Matrix.add_mul]
  congr 1
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _
      hG.isUnit_det]
  · exact (Matrix.mul_assoc _ _ _).symm

end Cells

/-- **A layer in the new bases:** it maps `h G` to `y G'` if it mapped `h` to `y`. -/
theorem Layer.Change.out_eq {χ : Normalization} {s : Skip} {G G' : Matrix (Fin d) (Fin d) ℝ}
    (hG : χ.Passes G) (hG' : IsUnit G'.det) {l : Layer} {q q' : (l.block d χ s).Wt}
    (h : l.Change χ s G G' q q') (H : Matrix (Fin T) (Fin d) ℝ) :
    (l.block d χ s).out T q' (H * G) = (l.block d χ s).out T q H * G' := by
  have hv : ∀ v : Matrix (Fin T) (Fin d) ℝ, v * G * G⁻¹ = v := fun v =>
    Matrix.mul_nonsing_inv_cancel_right G v hG.isUnit_det
  have hP : ∀ {n : ℕ} (P : Matrix (Fin n) (Fin d) ℝ), P * G' * G'⁻¹ = P := fun P =>
    Matrix.mul_nonsing_inv_cancel_right G' P hG'
  cases l with
  | lstm p =>
    exact changeBlock_out_eq (C := LSTM.lstm (n := Fin d) (ρ := Fin d) (peepholeSlot d p))
      (read := fun _ => 1) (write := .fixed 1) (skip := s.slot d) hG
      (fun w w' P v hw => lstm_out_change (Y := 1) hw (Matrix.mul_one _) (hv v)) h H
  | projectedLstm n r p =>
    cases r with
    | true =>
      exact changeBlock_out_eq (C := LSTM.lstm (n := Fin n) (ρ := Fin d) (peepholeSlot n p))
        (read := id) (write := .trained) (skip := s.slot d) hG
        (fun w w' P v hw => lstm_out_change (Y := G'⁻¹) hw (hP P) (hv v)) h H
    | false =>
      exact changeBlock_out_eq (C := LSTM.lstm (n := Fin n) (ρ := Fin n) (peepholeSlot n p))
        (read := fun _ => 1) (write := .trained) (skip := s.slot d) hG
        (fun w w' P v hw => lstm_out_change (Y := 1) hw (Matrix.mul_one _) (hv v)) h H
  | gru =>
    exact changeBlock_out_eq (C := LSTM.gru (n := Fin d)) (read := fun _ => 1) (write := .fixed 1)
      (skip := s.slot d) hG (fun w w' P v hw => gru_out_change hw (hv v)) h H
  | slstm =>
    exact changeBlock_out_eq (C := LSTM.slstm (n := Fin d) (ρ := Fin d)) (read := fun _ => 1)
      (write := .fixed 1) (skip := s.slot d) hG
      (fun w w' P v hw => slstm_out_change (Y := 1) hw (Matrix.mul_one _) (hv v)) h H
  | projectedSlstm n r =>
    cases r with
    | true =>
      exact changeBlock_out_eq (C := LSTM.slstm (n := Fin n) (ρ := Fin d)) (read := id)
        (write := .trained) (skip := s.slot d) hG
        (fun w w' P v hw => slstm_out_change (Y := G'⁻¹) hw (hP P) (hv v)) h H
    | false =>
      exact changeBlock_out_eq (C := LSTM.slstm (n := Fin n) (ρ := Fin n)) (read := fun _ => 1)
        (write := .trained) (skip := s.slot d) hG
        (fun w w' P v hw => slstm_out_change (Y := 1) hw (Matrix.mul_one _) (hv v)) h H

/-! ### The maps for a network -/

/-- **The changes of the weights that the paper names:** the maps (3) with matrices `G_0, …, G_L`,
invertible without normalization and orthogonal under pre-RMSNorm, and any changes of the biases
`b_i` of the sLSTM layers. -/
def Named (χ : HiddenNorm L) (layers : Fin L → Layer) (skips : Fin L → Skip)
    (θ θ' : Weights d dIn dOut χ layers skips) : Prop :=
  ∃ G : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ, (∀ k, χ.Passes (G k)) ∧ θ'.1 = θ.1 * G 0
    ∧ (∀ ℓ, (layers ℓ).Change (χ ℓ.castSucc) (skips ℓ) (G ℓ.castSucc) (G ℓ.succ) (θ.2.1 ℓ)
      (θ'.2.1 ℓ))
    ∧ θ'.2.2 = (G (Fin.last L))⁻¹ * θ.2.2

/-- **The maps (3) preserve the function,** and so do changes of the biases `b_i`. -/
theorem Named.network_eq {χ : HiddenNorm L} {layers : Fin L → Layer} {skips : Fin L → Skip}
    {θ θ' : Weights d dIn dOut χ layers skips} (h : Named χ layers skips θ θ') (T : ℕ) :
    network χ layers skips T θ' = network χ layers skips T θ := by
  obtain ⟨G, hG, hE, hw, hD⟩ := h
  have hdet : ∀ k, IsUnit (G k).det := fun k => ((hG k).get 0).isUnit_det
  funext x
  -- the hidden state `h_ℓ` becomes `h_ℓ G_ℓ`
  let b : Fin L → Block (Fin d) := fun ℓ => (layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)
  have hh : ∀ k, hidden b T θ'.2.1 (x * θ'.1) k = hidden b T θ.2.1 (x * θ.1) k * G k := by
    intro k
    induction k using Fin.induction with
    | zero =>
      show x * θ'.1 = x * θ.1 * G 0
      rw [hE, Matrix.mul_assoc]
    | succ ℓ ih =>
      show (b ℓ).out T (θ'.2.1 ℓ) (hidden b T θ'.2.1 (x * θ'.1) ℓ.castSucc) = _
      rw [ih]
      exact (hw ℓ).out_eq ((hG _).get _) (hdet _) _
  show (χ (Fin.last L)).map (hidden b T θ'.2.1 (x * θ'.1) (Fin.last L)) * θ'.2.2
    = (χ (Fin.last L)).map (hidden b T θ.2.1 (x * θ.1) (Fin.last L)) * θ.2.2
  rw [hh, hD, Normalization.map_mul ((hG _).get _), Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left _ _ (hdet _)]

end LSTM
