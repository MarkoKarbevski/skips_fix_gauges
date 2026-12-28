import LSTM.MainWords
import LSTM.Numbers
import LSTM.Reductions

/-!
# The exact reductions at the first layer and at the readout

Paper, Appendix D, "The first layer": "If the first layer has no skip, one can reduce one of its
matrices in the place of `E`. Let `W'` and `b'` be the first `d` columns of `W_z` and the first `d`
entries of `b_z`. In the case (id), `G_0 = W'` turns these columns into the identity. For a network
that reads words, the map `e ↦ e W' + b'` of all word vectors also makes `b' = 0`. […] Under
pre-RMSNorm the same map acts on the normalized word vectors `v`, up to a factor:
`v ↦ (v W' + b')/τ` turns `W'` into `τ I` and `b'` into `0`, where `τ` is so large that all new
vectors lie in the ball `‖v‖² < d`."

"The readout": "In front of a softmax, subtract the last column of `D` and the last entry of `b_D`
from all the others and from themselves. The last output is then constant."

* `Layer.content`: the matrix `W'` and the row `b'` of a layer of any kind.
* `exists_content_eq_one`, `exists_content_triangular`: the first layer of a network of equation
  (2), with the maps (3).
* `exists_content_words_none`, `exists_content_words_rms`: the first layer of a network that reads
  words.
* `languageModel_subtract`: the readout in front of a softmax.
* `languageModelEntries`: the entries that the reduction of a language model without normalization
  fixes: those of `W'` and `b'` in the first layer, those of a column of the readout, and those of
  the steps of `Reductions.lean` for the other free segments.
* `ae_exists_reduced_languageModel`: **the reduction of a language model.**
* `count_languageModelEntries`, `distinct_languageModelEntries`: the number of these entries, and
  that they are linearly independent.
* `exists_funDimWords_add_count`: **it fixes as many entries as Theorem 5 calls redundant.**
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent LinearHybrid
open scoped Matrix.Norms.Elementwise

variable {d dIn dOut nV L : ℕ}

/-! ### The matrix `W'` and the row `b'` -/

/-- **The first `d` columns `W'` of `W_z` and the first `d` entries `b'` of `b_z`,** for a layer of
any kind. -/
noncomputable def Layer.content (χ : Normalization) (s : Skip) : ∀ l : Layer, l.InScope d →
    (l.block d χ s).Wt → Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)
  | .lstm _, _ => fun q => (Matrix.of fun i j => q.1.1 i (.z, j), fun j => q.1.2.2.1 (.z, j))
  | .projectedLstm _ true _, h => fun q =>
      (Matrix.of fun i j => q.1.1 i (.z, Fin.castLE h j), fun j => q.1.2.2.1 (.z, Fin.castLE h j))
  | .projectedLstm _ false _, h => fun q =>
      (Matrix.of fun i j => q.1.1 i (.z, Fin.castLE h j), fun j => q.1.2.2.1 (.z, Fin.castLE h j))
  | .gru, _ => fun q => (Matrix.of fun i j => q.1.1 i (.z, j), fun j => q.1.2.2 (.z, j))
  | .slstm, _ => fun q => (Matrix.of fun i j => q.1.1 i (.z, j), fun j => q.1.2.2 (.z, j))
  | .projectedSlstm _ true, h => fun q =>
      (Matrix.of fun i j => q.1.1 i (.z, Fin.castLE h j), fun j => q.1.2.2 (.z, Fin.castLE h j))
  | .projectedSlstm _ false, h => fun q =>
      (Matrix.of fun i j => q.1.1 i (.z, Fin.castLE h j), fun j => q.1.2.2 (.z, Fin.castLE h j))

/-- **The rows `r i` and columns `c j` of a generic matrix form an invertible matrix.** -/
private theorem generically_det_submatrix {m n : Type} [Fintype m] [Fintype n] {r : Fin d → m}
    {c : Fin d → n} (hr : Function.Injective r) (hc : Function.Injective c) :
    Generically fun M : Matrix m n ℝ => IsUnit (M.submatrix r c).det := by
  classical
  refine ⟨fun M => (M.submatrix r c).det, ?_,
    ⟨Matrix.of fun i j => if ∃ k, r k = i ∧ c k = j then 1 else 0, ?_⟩,
      fun _ h => isUnit_iff_ne_zero.2 h⟩
  · -- the determinant is a polynomial in the entries
    simp only [Matrix.det_apply', Matrix.submatrix_apply]
    exact Finset.analyticOnNhd_fun_sum _ fun s _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => ((LinearMap.toContinuousLinearMap
        (Matrix.entryLinearMap ℝ ℝ (r (s i)) (c i))).analyticOnNhd _))
  · -- it is `1` at a matrix with the identity at these places
    have h0 : (Matrix.of fun (i : m) (j : n) =>
        if ∃ k, r k = i ∧ c k = j then (1 : ℝ) else 0).submatrix r c = 1 := by
      ext i j
      rw [Matrix.one_apply]
      refine if_congr ⟨?_, ?_⟩ rfl rfl
      · rintro ⟨k, h1, h2⟩
        exact (hr h1).symm.trans (hc h2)
      · rintro rfl
        exact ⟨i, rfl, rfl⟩
    show Matrix.det _ ≠ 0
    rw [h0, Matrix.det_one]
    exact one_ne_zero

/-- At generic weights of a layer the matrix `W'` is invertible. -/
theorem Layer.generically_content (l : Layer) (χ : Normalization) (s : Skip) (h : l.InScope d) :
    Generically fun q : (l.block d χ s).Wt => IsUnit (l.content χ s h q).1.det := by
  -- `W'` is a block of the first matrix of the cells
  have key : ∀ {J A B : Type} [Fintype J] [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup B] [NormedSpace ℝ B] {c : Fin d → J}, Function.Injective c →
      Generically fun q : (Matrix (Fin d) J ℝ × A) × B => IsUnit (q.1.1.submatrix id c).det := by
    intro J A B _ _ _ _ _ c hc
    exact (generically_det_submatrix Function.injective_id hc).comp_linearMap
      ((ContinuousLinearMap.fst ℝ (Matrix (Fin d) J ℝ) A).comp
        (ContinuousLinearMap.fst ℝ (Matrix (Fin d) J ℝ × A) B)) fun W => ⟨((W, 0), 0), rfl⟩
  have h1 : Function.Injective fun j : Fin d => ((.z, j) : Gate × Fin d) :=
    fun _ _ h => (Prod.ext_iff.1 h).2
  have h2 : ∀ {n : ℕ} (h : d ≤ n),
      Function.Injective fun j : Fin d => ((.z, Fin.castLE h j) : Gate × Fin n) :=
    fun h _ _ h3 => Fin.castLE_injective h (Prod.ext_iff.1 h3).2
  have h3 : Function.Injective fun j : Fin d => ((.z, j) : GruGate × Fin d) :=
    fun _ _ h => (Prod.ext_iff.1 h).2
  cases l with
  | lstm p => exact key h1
  | projectedLstm n r p => cases r <;> exact key (h2 h)
  | gru => exact key h3
  | slstm => exact key h1
  | projectedSlstm n r => cases r <;> exact key (h2 h)

/-! ### The first layer -/

/-! ### Helpers: cells with the same arguments of the gates -/

section Cells

variable {D D' n ρ : Type} [Fintype D] [Fintype n] [Fintype ρ]

/-- LSTM cells depend on `W`, `R`, `b` and their inputs only through the arguments of the gates. -/
private theorem lstmStates_congr {T : ℕ} {W W' : Matrix D (Gate × n) ℝ}
    {R R' : Matrix ρ (Gate × n) ℝ} {b b' : Gate × n → ℝ} (π : Peep × n → ℝ) (K : Matrix n ρ ℝ)
    {v v' : Matrix (Fin T) D ℝ} (h : ∀ t r, arg W' R' b' (v' t) r = arg W R b (v t) r)
    (t : Fin (T + 1)) : lstmStates W' R' b' π K v' t = lstmStates W R b π K v t := by
  have e : ∀ (W : Matrix D (Gate × n) ℝ) (R : Matrix ρ (Gate × n) ℝ) (b : Gate × n → ℝ)
      (v : Matrix (Fin T) D ℝ) (t : Fin T), lstmStates W R b π K v t.succ = lstmStep (arg W R b
        (v t) ((lstmStates W R b π K v t.castSucc).2 ᵥ* K)) π
          (lstmStates W R b π K v t.castSucc).1 :=
    fun W R b v t => Fin.induction_succ _ _ t
  have z : ∀ (W : Matrix D (Gate × n) ℝ) (R : Matrix ρ (Gate × n) ℝ) (b : Gate × n → ℝ)
      (v : Matrix (Fin T) D ℝ), lstmStates W R b π K v 0 = (0, 0) := fun _ _ _ _ => rfl
  induction t using Fin.induction with
  | zero => rw [z, z]
  | succ t ih => rw [e, e, ih, h]

/-- The same for sLSTM cells. -/
private theorem slstmStates_congr {T : ℕ} {W W' : Matrix D (Gate × n) ℝ}
    {R R' : Matrix ρ (Gate × n) ℝ} {b b' : Gate × n → ℝ} (K : Matrix n ρ ℝ)
    {v v' : Matrix (Fin T) D ℝ} (h : ∀ t r, arg W' R' b' (v' t) r = arg W R b (v t) r)
    (t : Fin (T + 1)) : slstmStates W' R' b' K v' t = slstmStates W R b K v t := by
  have e : ∀ (W : Matrix D (Gate × n) ℝ) (R : Matrix ρ (Gate × n) ℝ) (b : Gate × n → ℝ)
      (v : Matrix (Fin T) D ℝ) (t : Fin T), slstmStates W R b K v t.succ = slstmStep (arg W R b
        (v t) ((slstmStates W R b K v t.castSucc).2.2 ᵥ* K)) (slstmStates W R b K v t.castSucc).1
          (slstmStates W R b K v t.castSucc).2.1 :=
    fun W R b v t => Fin.induction_succ _ _ t
  have z : ∀ (W : Matrix D (Gate × n) ℝ) (R : Matrix ρ (Gate × n) ℝ) (b : Gate × n → ℝ)
      (v : Matrix (Fin T) D ℝ), slstmStates W R b K v 0 = (0, 0, 0) := fun _ _ _ _ => rfl
  induction t using Fin.induction with
  | zero => rw [z, z]
  | succ t ih => rw [e, e, ih, h]

/-- The same for GRU cells. -/
private theorem gruStates_congr {T : ℕ} {W W' : Matrix D (GruGate × n) ℝ}
    {R R' : Matrix n (GruGate × n) ℝ} {b b' : GruGate × n → ℝ}
    {v v' : Matrix (Fin T) D ℝ} (h : ∀ t r, arg W' R' b' (v' t) r = arg W R b (v t) r)
    (t : Fin (T + 1)) : gruStates W' R' b' v' t = gruStates W R b v t := by
  have e : ∀ (W : Matrix D (GruGate × n) ℝ) (R : Matrix n (GruGate × n) ℝ) (b : GruGate × n → ℝ)
      (v : Matrix (Fin T) D ℝ) (t : Fin T),
        gruStates W R b v t.succ = gruStep W R b (v t) (gruStates W R b v t.castSucc) :=
    fun W R b v t => Fin.induction_succ _ _ t
  have z : ∀ (W : Matrix D (GruGate × n) ℝ) (R : Matrix n (GruGate × n) ℝ) (b : GruGate × n → ℝ)
      (v : Matrix (Fin T) D ℝ), gruStates W R b v 0 = 0 := fun _ _ _ _ => rfl
  induction t using Fin.induction with
  | zero => rw [z, z]
  | succ t ih =>
    rw [e, e, ih]
    simp only [gruStep, h]

omit [Fintype n] in
/-- **The maps `W ↦ B⁻¹ W` and `b ↦ b - a B⁻¹ W` undo the map `v ↦ v B + a`** in the arguments of
the gates. -/
private theorem arg_move [DecidableEq D] {J : Type} {T : ℕ} {B : Matrix D D ℝ} (hB : IsUnit B.det)
    (a : D → ℝ) (W : Matrix D J ℝ) (R : Matrix ρ J ℝ) (b : J → ℝ) (v : Matrix (Fin T) D ℝ)
    (t : Fin T) (r : ρ → ℝ) :
    arg (B⁻¹ * W) R (b - a ᵥ* (B⁻¹ * W)) ((v * B + Matrix.of fun _ => a : Matrix (Fin T) D ℝ) t) r
      = arg W R b (v t) r := by
  have h1 : (v * B + Matrix.of fun _ => a : Matrix (Fin T) D ℝ) t = v t ᵥ* B + a :=
    congrArg (· + a) (Matrix.mul_apply_eq_vecMul v B t)
  have h2 : (v t ᵥ* B) ᵥ* (B⁻¹ * W) = v t ᵥ* W := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv_cancel_left _ _ hB]
  rw [h1, arg, arg, Matrix.add_vecMul, h2]
  abel

end Cells

/-! ### Helpers: the first layer -/

/-- **The first `d` rows of the projection of a layer.** A plain layer has the projection `I`. -/
private noncomputable def Layer.topRows (χ : Normalization) (s : Skip) : ∀ l : Layer,
    l.InScope d → (l.block d χ s).Wt → Matrix (Fin d) (Fin d) ℝ
  | .projectedLstm n true _, h => fun q =>
      ((q.2.1 : Matrix (Fin n) (Fin d) ℝ)).submatrix (Fin.castLE h) id
  | .projectedLstm n false _, h => fun q =>
      ((q.2.1 : Matrix (Fin n) (Fin d) ℝ)).submatrix (Fin.castLE h) id
  | .projectedSlstm n true, h => fun q =>
      ((q.2.1 : Matrix (Fin n) (Fin d) ℝ)).submatrix (Fin.castLE h) id
  | .projectedSlstm n false, h => fun q =>
      ((q.2.1 : Matrix (Fin n) (Fin d) ℝ)).submatrix (Fin.castLE h) id
  | .lstm _, _ => fun _ => 1
  | .gru, _ => fun _ => 1
  | .slstm, _ => fun _ => 1

/-- A layer without a skip maps `H'` to the same output as `H`, if its cells do. -/
private theorem cellBlock_out_move {n ρ : Type} [Fintype n] [Fintype ρ] {C : Cells (Fin d) n ρ}
    (read : Matrix n (Fin d) ℝ → Matrix n ρ ℝ) (write : Slot (Matrix n (Fin d) ℝ))
    {χ : Normalization} {w w' : C.Wt} (p : write.Q × (Skip.none.slot d).Q) {T : ℕ}
    {H H' : Matrix (Fin T) (Fin d) ℝ}
    (h : ∀ K, C.out T w' K (χ.map H') = C.out T w K (χ.map H)) :
    (cellBlock C read write (Skip.none.slot d) χ).out T (w', p) H'
      = (cellBlock C read write (Skip.none.slot d) χ).out T (w, p) H := by
  have h0 : (Skip.none.slot d).val p.2 = 0 := Slot.val_fixed _ _
  show H' * (Skip.none.slot d).val p.2 + C.out T w' (read (write.val p.1)) (χ.map H')
      * write.val p.1
    = H * (Skip.none.slot d).val p.2 + C.out T w (read (write.val p.1)) (χ.map H) * write.val p.1
  rw [h, h0, Matrix.mul_zero, Matrix.mul_zero]

/-- **The first layer absorbs the map `v ↦ v B + a`** of its normalized inputs `v = χ(h)`, with
`W ↦ B⁻¹ W` and `b ↦ b - a B⁻¹ W`. For `a = 0` these are the maps (3). -/
private theorem Layer.exists_move (l : Layer) (χ : Normalization) {s : Skip} (hs : s = .none)
    (h : l.InScope d) (q : (l.block d χ s).Wt) {B : Matrix (Fin d) (Fin d) ℝ} (hB : IsUnit B.det)
    (a : Fin d → ℝ) :
    ∃ q' : (l.block d χ s).Wt, (∀ (T : ℕ) (H H' : Matrix (Fin T) (Fin d) ℝ),
        χ.map H' = χ.map H * B + Matrix.of (fun _ => a) →
          (l.block d χ s).out T q' H' = (l.block d χ s).out T q H)
      ∧ l.content χ s h q' = (B⁻¹ * (l.content χ s h q).1,
        (l.content χ s h q).2 - a ᵥ* (B⁻¹ * (l.content χ s h q).1))
      ∧ l.topRows χ s h q' = l.topRows χ s h q ∧ (a = 0 → l.Change χ s B 1 q q') := by
  subst hs
  -- the maps of the projection and of the skip
  have hP : ∀ {n : ℕ} (P : Matrix (Fin n) (Fin d) ℝ), P = P * (1 : Matrix (Fin d) (Fin d) ℝ) :=
    fun P => (Matrix.mul_one P).symm
  have hA : ∀ x : (Skip.none.slot d).Q, (Skip.none.slot d).val x
      = B⁻¹ * (Skip.none.slot d).val x * 1 := fun x => by
    have h0 : (Skip.none.slot d).val x = 0 := Slot.val_fixed _ _
    rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  have hb : ∀ {J : Type} (b : J → ℝ) (W : Matrix (Fin d) J ℝ), a = 0 → b - a ᵥ* W = b :=
    fun b W h0 => by rw [h0, Matrix.zero_vecMul, sub_zero]
  have h1 : ∀ {m n : ℕ} (R : Matrix (Fin m) (Gate × Fin n) ℝ),
      R = (1 : Matrix (Fin m) (Fin m) ℝ) * R := fun R => (Matrix.one_mul R).symm
  have h1' : ∀ {n : ℕ} (R : Matrix (Fin d) (Gate × Fin n) ℝ),
      R = (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ * R := fun R => by rw [inv_one, Matrix.one_mul]
  -- the cells compute the same outputs
  have hl : ∀ {n ρ : ℕ} (p : Slot (Peep × Fin n → ℝ))
      (w : (LSTM.lstm p : Cells (Fin d) (Fin n) (Fin ρ)).Wt) (T : ℕ) (K : Matrix (Fin n) (Fin ρ) ℝ)
      (v v' : Matrix (Fin T) (Fin d) ℝ), v' = v * B + Matrix.of (fun _ => a) →
      (LSTM.lstm p : Cells (Fin d) (Fin n) (Fin ρ)).out T
        (B⁻¹ * w.1, w.2.1, w.2.2.1 - a ᵥ* (B⁻¹ * w.1), w.2.2.2) K v'
          = (LSTM.lstm p : Cells (Fin d) (Fin n) (Fin ρ)).out T w K v := by
    intro n ρ p w T K v v' hv
    subst hv
    exact Matrix.ext fun t j => congrFun (congrArg Prod.snd (lstmStates_congr (p.val w.2.2.2) K
      (fun t r => arg_move hB a w.1 w.2.1 w.2.2.1 v t r) t.succ)) j
  have hsl : ∀ {n ρ : ℕ} (w : (LSTM.slstm : Cells (Fin d) (Fin n) (Fin ρ)).Wt) (T : ℕ)
      (K : Matrix (Fin n) (Fin ρ) ℝ) (v v' : Matrix (Fin T) (Fin d) ℝ),
      v' = v * B + Matrix.of (fun _ => a) →
      (LSTM.slstm : Cells (Fin d) (Fin n) (Fin ρ)).out T
        (B⁻¹ * w.1, w.2.1, w.2.2 - a ᵥ* (B⁻¹ * w.1)) K v'
          = (LSTM.slstm : Cells (Fin d) (Fin n) (Fin ρ)).out T w K v := by
    intro n ρ w T K v v' hv
    subst hv
    exact Matrix.ext fun t j => congrFun (congrArg (fun s => s.2.2) (slstmStates_congr K
      (fun t r => arg_move hB a w.1 w.2.1 w.2.2 v t r) t.succ)) j
  have hg : ∀ (w : (LSTM.gru : Cells (Fin d) (Fin d) (Fin d)).Wt) (T : ℕ)
      (K : Matrix (Fin d) (Fin d) ℝ) (v v' : Matrix (Fin T) (Fin d) ℝ),
      v' = v * B + Matrix.of (fun _ => a) →
      (LSTM.gru : Cells (Fin d) (Fin d) (Fin d)).out T
        (B⁻¹ * w.1, w.2.1, w.2.2 - a ᵥ* (B⁻¹ * w.1)) K v'
          = (LSTM.gru : Cells (Fin d) (Fin d) (Fin d)).out T w K v := by
    intro w T K v v' hv
    subst hv
    exact Matrix.ext fun t j => congrFun (gruStates_congr
      (fun t r => arg_move hB a w.1 w.2.1 w.2.2 v t r) t.succ) j
  cases l with
  | lstm p =>
    refine ⟨((B⁻¹ * q.1.1, q.1.2.1, q.1.2.2.1 - a ᵥ* (B⁻¹ * q.1.1), q.1.2.2.2), q.2),
      fun T H H' hH => cellBlock_out_move (C := LSTM.lstm (peepholeSlot d p)) (fun _ => 1)
        (.fixed 1) q.2 fun K => hl _ q.1 T K _ _ hH, rfl, rfl, fun h0 => ⟨?_, hP _, hA _⟩⟩
    exact Prod.ext rfl (Prod.ext (h1 _) (Prod.ext (hb _ _ h0) rfl))
  | projectedLstm n r p =>
    cases r with
    | true =>
      refine ⟨((B⁻¹ * q.1.1, q.1.2.1, q.1.2.2.1 - a ᵥ* (B⁻¹ * q.1.1), q.1.2.2.2), q.2),
        fun T H H' hH => cellBlock_out_move (C := LSTM.lstm (peepholeSlot n p)) id .trained q.2
          fun K => hl _ q.1 T K _ _ hH, rfl, rfl, fun h0 => ⟨?_, hP _, hA _⟩⟩
      exact Prod.ext rfl (Prod.ext (h1' _) (Prod.ext (hb _ _ h0) rfl))
    | false =>
      refine ⟨((B⁻¹ * q.1.1, q.1.2.1, q.1.2.2.1 - a ᵥ* (B⁻¹ * q.1.1), q.1.2.2.2), q.2),
        fun T H H' hH => cellBlock_out_move (C := LSTM.lstm (peepholeSlot n p)) (fun _ => 1)
          .trained q.2 fun K => hl _ q.1 T K _ _ hH, rfl, rfl, fun h0 => ⟨?_, hP _, hA _⟩⟩
      exact Prod.ext rfl (Prod.ext (h1 _) (Prod.ext (hb _ _ h0) rfl))
  | gru =>
    refine ⟨((B⁻¹ * q.1.1, q.1.2.1, q.1.2.2 - a ᵥ* (B⁻¹ * q.1.1)), q.2),
      fun T H H' hH => cellBlock_out_move (C := LSTM.gru) (fun _ => 1) (.fixed 1) q.2
        fun K => hg q.1 T K _ _ hH, rfl, rfl, fun h0 => ⟨?_, hP _, hA _⟩⟩
    exact Prod.ext rfl (Prod.ext rfl (hb _ _ h0))
  | slstm =>
    exact ⟨((B⁻¹ * q.1.1, q.1.2.1, q.1.2.2 - a ᵥ* (B⁻¹ * q.1.1)), q.2),
      fun T H H' hH => cellBlock_out_move (C := LSTM.slstm) (fun _ => 1) (.fixed 1) q.2
        fun K => hsl q.1 T K _ _ hH, rfl, rfl, fun h0 =>
          ⟨⟨rfl, h1 _, fun g j _ => congrFun (hb _ _ h0) (g, j)⟩, hP _, hA _⟩⟩
  | projectedSlstm n r =>
    cases r with
    | true =>
      exact ⟨((B⁻¹ * q.1.1, q.1.2.1, q.1.2.2 - a ᵥ* (B⁻¹ * q.1.1)), q.2),
        fun T H H' hH => cellBlock_out_move (C := LSTM.slstm) id .trained q.2
          fun K => hsl q.1 T K _ _ hH, rfl, rfl, fun h0 =>
            ⟨⟨rfl, h1' _, fun g j _ => congrFun (hb _ _ h0) (g, j)⟩, hP _, hA _⟩⟩
    | false =>
      exact ⟨((B⁻¹ * q.1.1, q.1.2.1, q.1.2.2 - a ᵥ* (B⁻¹ * q.1.1)), q.2),
        fun T H H' hH => cellBlock_out_move (C := LSTM.slstm) (fun _ => 1) .trained q.2
          fun K => hsl q.1 T K _ _ hH, rfl, rfl, fun h0 =>
            ⟨⟨rfl, h1 _, fun g j _ => congrFun (hb _ _ h0) (g, j)⟩, hP _, hA _⟩⟩

/-- The maps (3) with `G = G' = 1` keep the weights. -/
private theorem Layer.change_refl (l : Layer) (χ : Normalization) (s : Skip)
    (q : (l.block d χ s).Wt) : l.Change χ s 1 1 q q := by
  have h1 : ∀ {m : ℕ} {J : Type} (M : Matrix (Fin m) J ℝ),
      M = (1 : Matrix (Fin m) (Fin m) ℝ) * M := fun M => (Matrix.one_mul M).symm
  have h2 : ∀ {J : Type} (M : Matrix (Fin d) J ℝ),
      M = (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ * M := fun M => by rw [inv_one, Matrix.one_mul]
  have h3 : ∀ {J : Type} (M : Matrix J (Fin d) ℝ),
      M = M * (1 : Matrix (Fin d) (Fin d) ℝ) := fun M => (Matrix.mul_one M).symm
  have h4 : ∀ M : Matrix (Fin d) (Fin d) ℝ, M = (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ * M * 1 :=
    fun M => by rw [Matrix.mul_one, inv_one, Matrix.one_mul]
  cases l with
  | lstm p => exact ⟨Prod.ext (h2 _) (Prod.ext (h1 _) rfl), h3 _, h4 _⟩
  | projectedLstm n r p =>
    cases r with
    | true => exact ⟨Prod.ext (h2 _) (Prod.ext (h2 _) rfl), h3 _, h4 _⟩
    | false => exact ⟨Prod.ext (h2 _) (Prod.ext (h1 _) rfl), h3 _, h4 _⟩
  | gru => exact ⟨Prod.ext (h2 _) rfl, h3 _, h4 _⟩
  | slstm => exact ⟨⟨h2 _, h1 _, fun _ _ _ => rfl⟩, h3 _, h4 _⟩
  | projectedSlstm n r =>
    cases r with
    | true => exact ⟨⟨h2 _, h2 _, fun _ _ _ => rfl⟩, h3 _, h4 _⟩
    | false => exact ⟨⟨h2 _, h1 _, fun _ _ _ => rfl⟩, h3 _, h4 _⟩

/-- **"In the case (id), `G_0 = W'` turns these columns into the identity."** The weights behind the
first layer stay the same. -/
theorem exists_content_eq_one {layers : Fin (L + 1) → Layer} (hl : (layers 0).InScope d)
    {skips : Fin (L + 1) → Skip} (hs : skips 0 = .none)
    (θ : Weights d dIn dOut .none layers skips)
    (hW : IsUnit ((layers 0).content .none (skips 0) hl (θ.2.1 0)).1.det) :
    ∃ θ' : Weights d dIn dOut .none layers skips, Named .none layers skips θ θ'
      ∧ ((layers 0).content .none (skips 0) hl (θ'.2.1 0)).1 = 1
      ∧ (∀ ℓ : Fin L, θ'.2.1 ℓ.succ = θ.2.1 ℓ.succ) ∧ θ'.2.2 = θ.2.2 := by
  let W : Matrix (Fin d) (Fin d) ℝ := ((layers 0).content .none (skips 0) hl (θ.2.1 0)).1
  obtain ⟨q', -, h1, -, h2⟩ := (layers 0).exists_move .none hs hl (θ.2.1 0) hW 0
  refine ⟨(θ.1 * W, Fin.cons q' fun ℓ => θ.2.1 ℓ.succ, θ.2.2),
    ⟨Fin.cons W fun _ => 1, fun k => ?_, rfl, fun ℓ => ?_, ?_⟩, ?_, fun ℓ => rfl, rfl⟩
  · -- the matrices `G` are invertible
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
    · exact hW
    · show IsUnit (1 : Matrix (Fin d) (Fin d) ℝ).det
      rw [Matrix.det_one]
      exact isUnit_one
  · -- the maps of the layers
    rcases Fin.eq_zero_or_eq_succ ℓ with rfl | ⟨ℓ, rfl⟩
    · exact h2 rfl
    · exact (layers ℓ.succ).change_refl _ _ _
  · show θ.2.2 = (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ * θ.2.2
    rw [inv_one, Matrix.one_mul]
  · exact (congrArg Prod.fst h1).trans (Matrix.nonsing_inv_mul _ hW)

/-- **"Under pre-RMSNorm these blocks become triangular"** (Section 6), here `W'`: with an
orthogonal matrix `G_0` it becomes upper triangular. The weights behind the first layer stay the
same. -/
theorem exists_content_triangular {layers : Fin (L + 1) → Layer} (hl : (layers 0).InScope d)
    {skips : Fin (L + 1) → Skip} (hs : skips 0 = .none) {ε : Fin (L + 1 + 1) → ℝ}
    (θ : Weights d dIn dOut (.rms ε) layers skips) :
    ∃ θ' : Weights d dIn dOut (.rms ε) layers skips, Named (.rms ε) layers skips θ θ'
      ∧ (∀ i j, j < i → ((layers 0).content _ (skips 0) hl (θ'.2.1 0)).1 i j = 0)
      ∧ (∀ ℓ : Fin L, θ'.2.1 ℓ.succ = θ.2.1 ℓ.succ) ∧ θ'.2.2 = θ.2.2 := by
  -- the QR factorization of `W'`
  obtain ⟨Q, hQ, hQW⟩ := Skips.exists_orthogonal_transpose_mul_upperTriangular
    ((layers 0).content _ (skips 0) hl (θ.2.1 0)).1
  have hdet : IsUnit Q.det :=
    ((show (HiddenNorm.rms ε : HiddenNorm (L + 1)).Passes Q from hQ).get 0).isUnit_det
  have hinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_left_inv ((Matrix.mem_orthogonalGroup_iff' _ _).1 hQ)
  obtain ⟨q', -, h1, -, h2⟩ := (layers 0).exists_move _ hs hl (θ.2.1 0) hdet 0
  refine ⟨(θ.1 * Q, Fin.cons q' fun ℓ => θ.2.1 ℓ.succ, θ.2.2),
    ⟨Fin.cons Q fun _ => 1, fun k => ?_, rfl, fun ℓ => ?_, ?_⟩, fun i j hij => ?_, fun ℓ => rfl,
      rfl⟩
  · -- the matrices `G` are orthogonal
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
    · exact hQ
    · exact one_mem (Matrix.orthogonalGroup (Fin d) ℝ)
  · -- the maps of the layers
    rcases Fin.eq_zero_or_eq_succ ℓ with rfl | ⟨ℓ, rfl⟩
    · exact h2 rfl
    · exact (layers ℓ.succ).change_refl _ _ _
  · show θ.2.2 = (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ * θ.2.2
    rw [inv_one, Matrix.one_mul]
  · have h3 := congrFun (congrFun (congrArg Prod.fst h1) i) j
    rw [hinv] at h3
    exact h3.trans (hQW hij)

/-- The rows of `h_0 = x E` are the word vectors of the sequence. -/
private theorem oneHot_mul_red {T : ℕ} (c : Fin T → Fin nV) (E : Matrix (Fin nV) (Fin d) ℝ) :
    Skips.oneHot c * E = E.submatrix c id := by
  ext t j
  rw [Matrix.mul_apply]
  simp [Skips.oneHot]

/-- The normalization acts on every word vector by itself. -/
private theorem map_oneHot_mul {T : ℕ} (χ : Normalization) (c : Fin T → Fin nV)
    (E : Matrix (Fin nV) (Fin d) ℝ) :
    χ.map (Skips.oneHot c * E) = (χ.map E).submatrix c id := by
  rw [oneHot_mul_red]
  cases χ <;> rfl

/-- **The hidden states behind the first layer stay the same,** if its output does and the later
weights are the same. -/
private theorem hidden_succ_congr {b : Fin (L + 1) → Block (Fin d)} {T : ℕ} {w w' : BlockWts b}
    {u u' : Matrix (Fin T) (Fin d) ℝ} (h0 : (b 0).out T (w' 0) u' = (b 0).out T (w 0) u)
    (h1 : ∀ ℓ : Fin L, w' ℓ.succ = w ℓ.succ) (k : Fin (L + 1)) :
    hidden b T w' u' k.succ = hidden b T w u k.succ := by
  induction k using Fin.induction with
  | zero => exact h0
  | succ k ih =>
    show (b k.succ).out T (w' k.succ) (hidden b T w' u' k.castSucc.succ)
      = (b k.succ).out T (w k.succ) (hidden b T w u k.castSucc.succ)
    rw [ih, h1]

/-- **The first layer of a network that reads words:** a new table whose normalized word vectors are
`v B + a` gives the same outputs, with new weights of the first layer only. -/
private theorem exists_words_move {χ : HiddenNorm (L + 1)} {layers : Fin (L + 1) → Layer}
    (hl : (layers 0).InScope d) {skips : Fin (L + 1) → Skip} (hs : skips 0 = .none) {bias : Bool}
    (θ : WordWeights d nV dOut bias χ layers skips) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : IsUnit B.det) (a : Fin d → ℝ) {E' : Matrix (Fin nV) (Fin d) ℝ}
    (hE : (χ (0 : Fin (L + 1)).castSucc).map E'
      = (χ (0 : Fin (L + 1)).castSucc).map θ.1.1 * B + Matrix.of fun _ => a) :
    ∃ θ' : WordWeights d nV dOut bias χ layers skips,
      (∀ (T : ℕ) (c : Fin T → Fin nV), wordNetwork bias χ layers skips T θ' (Skips.oneHot c)
        = wordNetwork bias χ layers skips T θ (Skips.oneHot c))
      ∧ (layers 0).content _ (skips 0) hl (θ'.1.2 0)
        = (B⁻¹ * ((layers 0).content _ (skips 0) hl (θ.1.2 0)).1,
          ((layers 0).content _ (skips 0) hl (θ.1.2 0)).2
            - a ᵥ* (B⁻¹ * ((layers 0).content _ (skips 0) hl (θ.1.2 0)).1))
      ∧ (layers 0).topRows _ (skips 0) hl (θ'.1.2 0) = (layers 0).topRows _ (skips 0) hl (θ.1.2 0)
      ∧ (∀ ℓ : Fin L, θ'.1.2 ℓ.succ = θ.1.2 ℓ.succ) ∧ θ'.2 = θ.2 := by
  obtain ⟨q', h1, h2, h3, -⟩ := (layers 0).exists_move (χ (0 : Fin (L + 1)).castSucc) hs hl
    (θ.1.2 0) hB a
  let w' : BlockWts fun ℓ => (layers ℓ).block d (χ ℓ.castSucc) (skips ℓ) :=
    Fin.cons q' fun ℓ => θ.1.2 ℓ.succ
  refine ⟨((E', w'), θ.2), fun T c => ?_, h2, h3, fun ℓ => rfl, rfl⟩
  -- the output of the first layer is the same
  have h4 := hidden_succ_congr (b := fun ℓ => (layers ℓ).block d (χ ℓ.castSucc) (skips ℓ))
    (w := θ.1.2) (w' := w') (h1 T (Skips.oneHot c * θ.1.1) (Skips.oneHot c * E') (by
      rw [map_oneHot_mul, map_oneHot_mul, hE]
      rfl)) (fun ℓ => rfl) (Fin.last L)
  exact congrArg (fun h => withOnes (Fin bias.toNat) ((χ (Fin.last (L + 1))).map h) * θ.2) h4

/-- **"For a network that reads words, the map `e ↦ e W' + b'` of all word vectors also makes
`b' = 0`."** Without normalization; the weights behind the first layer stay the same. -/
theorem exists_content_words_none {layers : Fin (L + 1) → Layer} (hl : (layers 0).InScope d)
    {skips : Fin (L + 1) → Skip} (hs : skips 0 = .none) {bias : Bool}
    (θ : WordWeights d nV dOut bias .none layers skips)
    (hW : IsUnit ((layers 0).content .none (skips 0) hl (θ.1.2 0)).1.det) :
    ∃ θ' : WordWeights d nV dOut bias .none layers skips,
      (∀ (T : ℕ) (c : Fin T → Fin nV), wordNetwork bias .none layers skips T θ' (Skips.oneHot c)
        = wordNetwork bias .none layers skips T θ (Skips.oneHot c))
      ∧ (layers 0).content .none (skips 0) hl (θ'.1.2 0) = (1, 0)
      ∧ (∀ ℓ : Fin L, θ'.1.2 ℓ.succ = θ.1.2 ℓ.succ) ∧ θ'.2 = θ.2 := by
  let W : Matrix (Fin d) (Fin d) ℝ := ((layers 0).content .none (skips 0) hl (θ.1.2 0)).1
  let b : Fin d → ℝ := ((layers 0).content .none (skips 0) hl (θ.1.2 0)).2
  obtain ⟨θ', h1, h2, -, h3, h4⟩ := exists_words_move hl hs θ hW b rfl
  have h5 : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hW
  refine ⟨θ', h1, h2.trans (Prod.ext h5 ?_), h3, h4⟩
  show b - b ᵥ* (W⁻¹ * W) = 0
  rw [h5, Matrix.vecMul_one, sub_self]

/-- **RMSNorm maps onto the ball `‖v‖² < d`** in every row. -/
private theorem exists_rmsNorm_eq_red {ε : ℝ} (hε : 0 < ε) (n : Matrix (Fin nV) (Fin d) ℝ)
    (hn : ∀ t, n t ⬝ᵥ n t / (d : ℝ) < 1) : ∃ h, Skips.rmsNorm ε h = n := by
  refine ⟨Matrix.of fun t => (√ε / √(1 - n t ⬝ᵥ n t / (d : ℝ))) • n t, ?_⟩
  refine funext fun t => ?_
  -- with `a = ‖n_t‖² / d < 1` and `c = √ε / √(1 - a)`: `‖c n_t‖² / d + ε = c²`
  obtain ⟨a, ha⟩ : ∃ a, a = n t ⬝ᵥ n t / (d : ℝ) := ⟨_, rfl⟩
  have h1a : 0 < 1 - a := by have := hn t; rw [← ha] at this; linarith
  obtain ⟨c, hc⟩ : ∃ c, c = √ε / √(1 - a) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact div_pos (Real.sqrt_pos.2 hε) (Real.sqrt_pos.2 h1a)
  have hc2 : c ^ 2 = ε / (1 - a) := by
    rw [hc, div_pow, Real.sq_sqrt hε.le, Real.sq_sqrt h1a.le]
  have hε' : ε = c ^ 2 * (1 - a) := by rw [hc2]; field_simp
  have hrad : (c • n t) ⬝ᵥ (c • n t) / (Fintype.card (Fin d) : ℝ) + ε = c ^ 2 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Fintype.card_fin]
    have : c * (c * (n t ⬝ᵥ n t)) / (d : ℝ) = c ^ 2 * a := by rw [ha]; ring
    rw [this, hε']
    ring
  -- so `N(c n_t) = c⁻¹ c n_t = n_t`
  show Skips.rmsRow ε ((√ε / √(1 - n t ⬝ᵥ n t / (d : ℝ))) • n t) = n t
  rw [← ha, ← hc]
  unfold Skips.rmsRow
  rw [hrad, Real.sqrt_sq hc0.le, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]

/-- Finitely many rows lie in the ball after division by any large number. -/
private theorem exists_scale (M : Matrix (Fin nV) (Fin d) ℝ) :
    ∃ τ₀ : ℝ, ∀ τ ≥ τ₀, 0 < τ ∧ ∀ t, (τ⁻¹ • M) t ⬝ᵥ (τ⁻¹ • M) t / (d : ℝ) < 1 := by
  have h0 : ∀ t, 0 ≤ M t ⬝ᵥ M t / (d : ℝ) := fun t =>
    div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg _) d.cast_nonneg
  refine ⟨1 + ∑ t, M t ⬝ᵥ M t / (d : ℝ), fun τ hτ => ?_⟩
  have hS : 0 ≤ ∑ t, M t ⬝ᵥ M t / (d : ℝ) := Finset.sum_nonneg fun t _ => h0 t
  have h1 : 1 ≤ τ := by linarith
  have hτ0 : 0 < τ := by linarith
  refine ⟨hτ0, fun t => ?_⟩
  have h2 : M t ⬝ᵥ M t / (d : ℝ) ≤ ∑ t, M t ⬝ᵥ M t / (d : ℝ) :=
    Finset.single_le_sum (fun t _ => h0 t) (Finset.mem_univ t)
  have h3 : (τ⁻¹ • M) t ⬝ᵥ (τ⁻¹ • M) t / (d : ℝ) = (M t ⬝ᵥ M t / (d : ℝ)) / τ ^ 2 := by
    show (τ⁻¹ • M t) ⬝ᵥ (τ⁻¹ • M t) / (d : ℝ) = _
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp
  rw [h3, div_lt_one (pow_pos hτ0 2)]
  nlinarith

/-- **Under pre-RMSNorm** `v ↦ (v W' + b')/τ` "turns `W'` into `τ I` and `b'` into `0`", for every
number `τ` that is large enough. The weights behind the first layer stay the same. -/
theorem exists_content_words_rms {layers : Fin (L + 1) → Layer} (hl : (layers 0).InScope d)
    {skips : Fin (L + 1) → Skip} (hs : skips 0 = .none) {ε : Fin (L + 1 + 1) → ℝ}
    (hε : ∀ ℓ, 0 < ε ℓ) {bias : Bool} (θ : WordWeights d nV dOut bias (.rms ε) layers skips)
    (hW : IsUnit ((layers 0).content _ (skips 0) hl (θ.1.2 0)).1.det) :
    ∃ τ₀ : ℝ, ∀ τ ≥ τ₀, ∃ θ' : WordWeights d nV dOut bias (.rms ε) layers skips,
      (∀ (T : ℕ) (c : Fin T → Fin nV), wordNetwork bias (.rms ε) layers skips T θ' (Skips.oneHot c)
        = wordNetwork bias (.rms ε) layers skips T θ (Skips.oneHot c))
      ∧ (layers 0).content _ (skips 0) hl (θ'.1.2 0) = (τ • 1, 0)
      ∧ (∀ ℓ : Fin L, θ'.1.2 ℓ.succ = θ.1.2 ℓ.succ) ∧ θ'.2 = θ.2 := by
  let W : Matrix (Fin d) (Fin d) ℝ := ((layers 0).content _ (skips 0) hl (θ.1.2 0)).1
  let b : Fin d → ℝ := ((layers 0).content _ (skips 0) hl (θ.1.2 0)).2
  -- the rows `N(e) W' + b'` of all word vectors
  let M : Matrix (Fin nV) (Fin d) ℝ :=
    Skips.rmsNorm (ε 0) θ.1.1 * W + Matrix.of fun _ => b
  obtain ⟨τ₀, h0⟩ := exists_scale M
  refine ⟨τ₀, fun τ hτ => ?_⟩
  obtain ⟨hτ0, hball⟩ := h0 τ hτ
  obtain ⟨E', hE'⟩ := exists_rmsNorm_eq_red (hε 0) (τ⁻¹ • M) hball
  -- the matrix `W'/τ` and its inverse
  have hinv : (τ • W⁻¹) * (τ⁻¹ • W) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hτ0.ne', one_smul,
      Matrix.nonsing_inv_mul _ hW]
  have hB : IsUnit (τ⁻¹ • W).det := Matrix.isUnit_det_of_left_inverse hinv
  have hBi : (τ⁻¹ • W)⁻¹ * W = τ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.inv_eq_left_inv hinv, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hW]
  obtain ⟨θ', h1, h2, -, h3, h4⟩ := exists_words_move hl hs θ hB (τ⁻¹ • b) (E' := E') (by
    refine hE'.trans ?_
    show τ⁻¹ • (Skips.rmsNorm (ε 0) θ.1.1 * W + Matrix.of fun _ => b)
      = Skips.rmsNorm (ε 0) θ.1.1 * (τ⁻¹ • W) + Matrix.of fun _ => τ⁻¹ • b
    rw [smul_add, Matrix.mul_smul]
    rfl)
  refine ⟨θ', h1, h2.trans (Prod.ext hBi ?_), h3, h4⟩
  show b - (τ⁻¹ • b) ᵥ* ((τ⁻¹ • W)⁻¹ * W) = 0
  rw [hBi, Matrix.vecMul_smul, Matrix.vecMul_one, smul_smul, mul_inv_cancel₀ hτ0.ne', one_smul,
    sub_self]

/-! ### The readout -/

/-- **"The last output is then constant."** Here `j₀` is the column of the readout, with the entry
of the bias, that is subtracted from all others and from itself. The softmax does not change. -/
theorem languageModel_subtract {bias : Bool} {χ : HiddenNorm L} {layers : Fin L → Layer}
    {skips : Fin L → Skip} (θ : WordWeights d nV dOut bias χ layers skips) (j₀ : Fin dOut)
    {θ' : WordWeights d nV dOut bias χ layers skips} (h1 : θ'.1 = θ.1)
    (h2 : ∀ i j, θ'.2 i j = θ.2 i j - θ.2 i j₀) (T : ℕ) (x : Matrix (Fin T) (Fin nV) ℝ) :
    languageModel bias χ layers skips T θ' x = languageModel bias χ layers skips T θ x
      ∧ ∀ t, wordNetwork bias χ layers skips T θ' x t j₀ = 0 := by
  -- all entries of a row of the output change by the same number
  have key : ∀ t j, wordNetwork bias χ layers skips T θ' x t j
      = wordNetwork bias χ layers skips T θ x t j
        - wordNetwork bias χ layers skips T θ x t j₀ := fun t j => by
    show ∑ i, withOnes (Fin bias.toNat) (wordRead _ _ T θ'.1 x) t i * θ'.2 i j
      = ∑ i, withOnes (Fin bias.toNat) (wordRead _ _ T θ.1 x) t i * θ.2 i j
        - ∑ i, withOnes (Fin bias.toNat) (wordRead _ _ T θ.1 x) t i * θ.2 i j₀
    rw [h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [h2, mul_sub]
  refine ⟨Matrix.ext fun t j => ?_, fun t => by rw [key, sub_self]⟩
  -- the softmax divides by the factor `exp` of this number
  show Real.exp (wordNetwork bias χ layers skips T θ' x t j)
      / ∑ k, Real.exp (wordNetwork bias χ layers skips T θ' x t k)
    = Real.exp (wordNetwork bias χ layers skips T θ x t j)
      / ∑ k, Real.exp (wordNetwork bias χ layers skips T θ x t k)
  simp only [key, Real.exp_sub]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ (Real.exp_pos _).ne']

/-! ### A language model without normalization -/

open Classical in
/-- **The entries that the steps of `Reductions.lean` fix in the layer `ℓ`:** those in the first `d`
rows of a projection that writes the first hidden state of a free segment, and the biases `b_i`. -/
noncomputable def stepEntries (layers : Fin (L + 1) → Layer) (skips : Fin (L + 1) → Skip)
    (hl : ∀ ℓ, (layers ℓ).InScope d) (ℓ : Fin (L + 1)) :
    Entries ((layers ℓ).block d .none (skips ℓ)).Wt :=
  (layers ℓ).entries (.none : HiddenNorm (L + 1)) .none (skips ℓ)
    (StartsSegment (links layers skips) ℓ.succ ∧ FreeFrom (links layers skips) ℓ.succ) (hl ℓ)

/-! ### Helpers: one matrix for every free segment -/

/-- The first hidden state starts its segment. -/
private theorem startsSegment_zero_rw (κ : Fin L → Link) : StartsSegment κ 0 :=
  fun ℓ h => absurd h (Fin.succ_ne_zero ℓ)

/-- A hidden state is in its own segment. -/
private theorem sameSegment_self_rw (κ : Fin L → Link) (k : Fin (L + 1)) : SameSegment κ k k :=
  ⟨le_rfl, fun _ h1 h2 => absurd (h2.trans h1) (Fin.castSucc_lt_succ).not_ge⟩

/-- A plain layer does not write a hidden state whose segment is free. -/
private theorem not_plain_of_freeFrom_rw {κ : Fin L → Link} {ℓ : Fin L} (h : FreeFrom κ ℓ.succ) :
    ¬ (κ ℓ).plain := h ℓ (sameSegment_self_rw κ _)

/-- A hidden state belongs to one segment only: two hidden states that start segments and from which
identity skips lead to `m` are equal. -/
private theorem eq_of_sameSegment_rw {κ : Fin L → Link} {k k' m : Fin (L + 1)}
    (hk : StartsSegment κ k) (hk' : StartsSegment κ k') (h : SameSegment κ k m)
    (h' : SameSegment κ k' m) : k = k' := by
  -- the later one of two different ones does not start a segment
  have key : ∀ {k k' : Fin (L + 1)}, StartsSegment κ k' → SameSegment κ k m → SameSegment κ k' m →
      ¬ k < k' := by
    intro k k' hk' h h' hlt
    obtain ⟨ℓ, hℓ⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hlt)
    refine hk' ℓ hℓ (h.2 ℓ ?_ (hℓ.le.trans h'.1))
    rw [← hℓ] at hlt
    exact Fin.le_castSucc_iff.2 hlt
  exact le_antisymm (not_lt.1 (key hk h' h)) (not_lt.1 (key hk' h h'))

/-- **One element for every free segment:** elements `g k`, put at all hidden states of the free
segments that start at `k`, with a fixed element `e` at the other hidden states. Behind a plain
layer there is `e`, and an identity skip keeps the element. -/
private theorem exists_segment_choice_rw (κ : Fin L → Link) {M : Type} (e : M)
    (g : Fin (L + 1) → M) :
    ∃ G : Fin (L + 1) → M, (∀ k, StartsSegment κ k → FreeFrom κ k → G k = g k)
      ∧ (∀ ℓ, (κ ℓ).plain → G ℓ.succ = e) ∧ (∀ ℓ, (κ ℓ).tied → G ℓ.succ = G ℓ.castSucc)
      ∧ ∀ m, G m = e ∨ ∃ k, G m = g k := by
  classical
  let P : Fin (L + 1) → Fin (L + 1) → Prop := fun m k =>
    (StartsSegment κ k ∧ FreeFrom κ k) ∧ SameSegment κ k m
  let G : Fin (L + 1) → M := fun m => if h : ∃ k, P m k then g h.choose else e
  -- the start of the segment is unique
  have hG : ∀ m k, P m k → G m = g k := fun m k hk => by
    have h : ∃ k, P m k := ⟨k, hk⟩
    have h1 : G m = g h.choose := dite_eq_left h
    rw [h1, eq_of_sameSegment_rw h.choose_spec.1.1 hk.1.1 h.choose_spec.2 hk.2]
  have hG0 : ∀ m, (¬ ∃ k, P m k) → G m = e := fun m h => dite_eq_right h
  refine ⟨G, fun k h1 h2 => hG k k ⟨⟨h1, h2⟩, sameSegment_self_rw κ k⟩, fun ℓ hp => ?_,
    fun ℓ ht => ?_, fun m => ?_⟩
  · -- no free segment contains the hidden state behind a plain layer
    exact hG0 _ fun ⟨k, hk⟩ => hk.1.2 ℓ hk.2 hp
  · -- the hidden states before and behind an identity skip belong to the same segments
    have h : ∀ k, P ℓ.succ k ↔ P ℓ.castSucc k := fun k => by
      refine and_congr_right fun hk => ⟨fun h => ?_, fun h => ?_⟩
      · have hne : k ≠ ℓ.succ := fun e => hk.1 ℓ e.symm ht
        exact ⟨Fin.le_castSucc_iff.2 (lt_of_le_of_ne h.1 hne), fun m h2 h3 =>
          h.2 m h2 (h3.trans Fin.castSucc_lt_succ.le)⟩
      · refine ⟨h.1.trans Fin.castSucc_lt_succ.le, fun m h2 h3 => ?_⟩
        rcases (Fin.succ_le_succ_iff.1 h3).eq_or_lt with e | hlt
        · exact e ▸ ht
        · exact h.2 m h2 (Fin.succ_le_castSucc_iff.2 hlt)
    by_cases h1 : ∃ k, P ℓ.castSucc k
    · obtain ⟨k, hk⟩ := h1
      rw [hG _ k ((h k).2 hk), hG _ k hk]
    · rw [hG0 _ h1, hG0 _ fun ⟨k, hk⟩ => h1 ⟨k, (h k).1 hk⟩]
  · by_cases h1 : ∃ k, P m k
    · exact .inr ⟨h1.choose, hG _ _ h1.choose_spec⟩
    · exact .inl (hG0 _ h1)

/-! ### Helpers: the maps of all layers -/

/-- **The maps (3) of one layer without normalization,** with the biases `b_i = 0`: the new weights
have the fixed values, if the first `d` rows of the new projection have them or the layer does not
write the first hidden state of a free segment. For `G = 1` the matrix `W'` and the row `b'` stay
the same. -/
private theorem Layer.exists_change_fixed (l : Layer) (s : Skip) (h : l.InScope d)
    (q : (l.block d .none s).Wt) (first : Prop) [Decidable first]
    {G G' : Matrix (Fin d) (Fin d) ℝ} (hG : IsUnit G.det) (hp : l.IsPlain → G' = 1)
    (hs : s = .identity → G' = G) (hf : first → l.topRows .none s h q * G' = 1) :
    ∃ q', l.Change .none s G G' q q'
      ∧ (l.entries (.none : HiddenNorm (L + 1)) .none s first h).Fixed q'
      ∧ (G = 1 → l.content .none s h q' = l.content .none s h q) := by
  -- the new skip
  have hA : ∀ a : (s.slot d).Q, ∃ a', (s.slot d).val a' = G⁻¹ * (s.slot d).val a * G' := by
    intro a
    cases s with
    | none =>
      have h2 : (Skip.none.slot d).val a = 0 := Slot.val_fixed _ a
      exact ⟨a, by rw [h2, Matrix.mul_zero, Matrix.zero_mul]⟩
    | identity =>
      have h2 : (Skip.identity.slot d).val a = 1 := Slot.val_fixed _ a
      exact ⟨a, by rw [h2, hs rfl, Matrix.mul_one, Matrix.nonsing_inv_mul G hG]⟩
    | learned => exact ⟨G⁻¹ * (Skip.learned.slot d).val a * G', Slot.val_trained _⟩
  -- the new projection
  have hP : ∀ {n : ℕ} (P : Matrix (Fin n) (Fin d) ℝ),
      (Slot.trained (E := Matrix (Fin n) (Fin d) ℝ)).val (P * G')
        = (Slot.trained (E := Matrix (Fin n) (Fin d) ℝ)).val P * G' := fun P =>
    (Slot.val_trained _).trans (congrArg (· * G') (Slot.val_trained P).symm)
  have hP1 : l.IsPlain → ∀ p : (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).Q,
      (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).val p
        = (Slot.fixed (1 : Matrix (Fin d) (Fin d) ℝ)).val p * G' := fun h1 p => by
    rw [hp h1, Matrix.mul_one]
  have hE : ∀ {n : ℕ} (h : d ≤ n) (P : Matrix (Fin n) (Fin d) ℝ),
      (first → P.submatrix (Fin.castLE h) id * G' = 1) →
        (projectionEntries (.none : HiddenNorm (L + 1)) first h).Fixed (P * G') := by
    intro n h P hf
    rw [projectionEntries]
    split_ifs with h1
    · exact Entries.fixed_mat.2 fun x =>
        (congrFun (congrFun (hf h1) x.1) x.2).trans Matrix.one_apply
    · exact Entries.fixed_none _
  -- the new biases of sLSTM cells
  let β : ∀ {n : ℕ}, (Gate × Fin n → ℝ) → Gate × Fin n → ℝ := fun b x =>
    if x.1 = .i then 0 else b x
  have hβ : ∀ {n ρ : ℕ} (W : Matrix (Fin d) (Gate × Fin n) ℝ)
      (R : Matrix (Fin ρ) (Gate × Fin n) ℝ) (b : Gate × Fin n → ℝ),
      (biasEntries d n ρ).Fixed (W, R, β b) := fun W R b =>
    Entries.fixed_prod.2 ⟨Entries.fixed_none _, Entries.fixed_prod.2
      ⟨Entries.fixed_none _, Entries.fixed_row.2 fun j =>
        show (if Gate.i = Gate.i then (0 : ℝ) else b (.i, j)) = 0 from ite_eq_left rfl⟩⟩
  have hβ' : ∀ {n : ℕ} (b : Gate × Fin n → ℝ) (g : Gate) (j : Fin n), g ≠ .i →
      β b (g, j) = b (g, j) := fun b g j hg => ite_eq_right hg
  -- `W'` stays the same for `G = 1`
  have hW : G = 1 → ∀ {J : Type} (W : Matrix (Fin d) J ℝ), G⁻¹ * W = W := fun h1 J W => by
    rw [h1, inv_one, Matrix.one_mul]
  cases l with
  | lstm p =>
    obtain ⟨a', ha⟩ := hA q.2.2
    refine ⟨((G⁻¹ * q.1.1, 1 * q.1.2.1, q.1.2.2), q.2.1, a'), ⟨rfl, hP1 trivial _, ha⟩,
      Entries.fixed_none _, fun h1 => Prod.ext ?_ rfl⟩
    exact congrArg (fun W => Matrix.of fun i (j : Fin d) => W i (.z, j)) (hW h1 q.1.1)
  | projectedLstm n r p =>
    cases r with
    | true =>
      obtain ⟨a', ha⟩ := hA q.2.2
      let P : Matrix (Fin n) (Fin d) ℝ := q.2.1
      refine ⟨((G⁻¹ * q.1.1, G'⁻¹ * q.1.2.1, q.1.2.2), P * G', a'), ⟨rfl, hP P, ha⟩,
        Entries.fixed_prod.2 ⟨Entries.fixed_none _, Entries.fixed_prod.2
          ⟨hE h P hf, Entries.fixed_none _⟩⟩, fun h1 => Prod.ext ?_ rfl⟩
      exact congrArg (fun W => Matrix.of fun i (j : Fin d) => W i (.z, Fin.castLE h j))
        (hW h1 q.1.1)
    | false =>
      obtain ⟨a', ha⟩ := hA q.2.2
      let P : Matrix (Fin n) (Fin d) ℝ := q.2.1
      refine ⟨((G⁻¹ * q.1.1, 1 * q.1.2.1, q.1.2.2), P * G', a'), ⟨rfl, hP P, ha⟩,
        Entries.fixed_prod.2 ⟨Entries.fixed_none _, Entries.fixed_prod.2
          ⟨hE h P hf, Entries.fixed_none _⟩⟩, fun h1 => Prod.ext ?_ rfl⟩
      exact congrArg (fun W => Matrix.of fun i (j : Fin d) => W i (.z, Fin.castLE h j))
        (hW h1 q.1.1)
  | gru =>
    obtain ⟨a', ha⟩ := hA q.2.2
    refine ⟨((G⁻¹ * q.1.1, q.1.2), q.2.1, a'), ⟨rfl, hP1 trivial _, ha⟩,
      Entries.fixed_none _, fun h1 => Prod.ext ?_ rfl⟩
    exact congrArg (fun W => Matrix.of fun i (j : Fin d) => W i (.z, j)) (hW h1 q.1.1)
  | slstm =>
    obtain ⟨a', ha⟩ := hA q.2.2
    refine ⟨((G⁻¹ * q.1.1, 1 * q.1.2.1, β q.1.2.2), q.2.1, a'),
      ⟨⟨rfl, rfl, hβ' _⟩, hP1 trivial _, ha⟩,
      Entries.fixed_prod.2 ⟨hβ _ _ _, Entries.fixed_none _⟩,
      fun h1 => Prod.ext ?_ (funext fun j => hβ' q.1.2.2 .z j (by decide))⟩
    exact congrArg (fun W => Matrix.of fun i (j : Fin d) => W i (.z, j)) (hW h1 q.1.1)
  | projectedSlstm n r =>
    cases r with
    | true =>
      obtain ⟨a', ha⟩ := hA q.2.2
      let P : Matrix (Fin n) (Fin d) ℝ := q.2.1
      refine ⟨((G⁻¹ * q.1.1, G'⁻¹ * q.1.2.1, β q.1.2.2), P * G', a'),
        ⟨⟨rfl, rfl, hβ' _⟩, hP P, ha⟩,
        Entries.fixed_prod.2 ⟨hβ _ _ _, Entries.fixed_prod.2 ⟨hE h P hf, Entries.fixed_none _⟩⟩,
        fun h1 => Prod.ext ?_ (funext fun j => hβ' q.1.2.2 .z _ (by decide))⟩
      exact congrArg (fun W => Matrix.of fun i (j : Fin d) => W i (.z, Fin.castLE h j))
        (hW h1 q.1.1)
    | false =>
      obtain ⟨a', ha⟩ := hA q.2.2
      let P : Matrix (Fin n) (Fin d) ℝ := q.2.1
      refine ⟨((G⁻¹ * q.1.1, 1 * q.1.2.1, β q.1.2.2), P * G', a'),
        ⟨⟨rfl, rfl, hβ' _⟩, hP P, ha⟩,
        Entries.fixed_prod.2 ⟨hβ _ _ _, Entries.fixed_prod.2 ⟨hE h P hf, Entries.fixed_none _⟩⟩,
        fun h1 => Prod.ext ?_ (funext fun j => hβ' q.1.2.2 .z _ (by decide))⟩
      exact congrArg (fun W => Matrix.of fun i (j : Fin d) => W i (.z, Fin.castLE h j))
        (hW h1 q.1.1)

/-- The first `d` rows of the projection are invertible at generic weights of a layer. -/
private theorem Layer.generically_topRows (l : Layer) (χ : Normalization) (s : Skip)
    (h : l.InScope d) : Generically fun q : (l.block d χ s).Wt =>
      IsUnit (l.topRows χ s h q).det := by
  have key : ∀ {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
      [NormedSpace ℝ B] {n : ℕ} (h : d ≤ n),
      Generically fun q : A × Matrix (Fin n) (Fin d) ℝ × B =>
        IsUnit (q.2.1.submatrix (Fin.castLE h) id).det := by
    intro A B _ _ _ _ n h
    exact (generically_det_submatrix (Fin.castLE_injective h) Function.injective_id).comp_linearMap
      ((ContinuousLinearMap.fst ℝ (Matrix (Fin n) (Fin d) ℝ) B).comp
        (ContinuousLinearMap.snd ℝ A (Matrix (Fin n) (Fin d) ℝ × B))) fun P => ⟨(0, P, 0), rfl⟩
  have h1 : IsUnit (1 : Matrix (Fin d) (Fin d) ℝ).det := by
    rw [Matrix.det_one]
    exact isUnit_one
  cases l with
  | projectedLstm n r p => cases r <;> exact key h
  | projectedSlstm n r => cases r <;> exact key h
  | _ => exact Generically.of_forall fun _ => h1

/-- **The readout with a bias** is that without one, plus the row of the bias. -/
private theorem wordNetwork_eq_add {bias : Bool} {χ : HiddenNorm L} {layers : Fin L → Layer}
    {skips : Fin L → Skip} (θ : WordWeights d nV dOut bias χ layers skips) (T : ℕ)
    (x : Matrix (Fin T) (Fin nV) ℝ) : wordNetwork bias χ layers skips T θ x
      = network χ layers skips T ((θ.1.1, θ.1.2, θ.2.submatrix Sum.inl id) :
          Weights d nV dOut χ layers skips) x
        + Matrix.of fun _ j => ∑ k, θ.2 (.inr k) j := by
  ext t j
  -- the entries of the last hidden state with those of the bias
  let v : Fin d ⊕ Fin bias.toNat → ℝ := withOnes (Fin bias.toNat) (wordRead
    (fun ℓ => (layers ℓ).block d (χ ℓ.castSucc) (skips ℓ)) (χ (Fin.last L)) T θ.1 x) t
  have h1 : ∑ i, v i * θ.2 i j
      = ∑ i, v (.inl i) * θ.2 (.inl i) j + ∑ k, v (.inr k) * θ.2 (.inr k) j :=
    Fintype.sum_sum_type _
  have h2 : ∑ k, v (.inr k) * θ.2 (.inr k) j = ∑ k, θ.2 (.inr k) j :=
    Finset.sum_congr rfl fun k _ => one_mul _
  exact h1.trans (congrArg (fun r : ℝ => ∑ i, v (.inl i) * θ.2 (.inl i) j + r) h2)

/-- Helper: for almost all weights there are weights with the same function on all sequences of
words for which `W' = I` and `b' = 0` in the first layer, all layers have the fixed values of
`stepEntries`, and one column of the readout, with its entry of the bias, is zero. -/
private theorem ae_exists_reduced_parts {layers : Fin (L + 1) → Layer}
    (hl : ∀ ℓ, (layers ℓ).InScope d) {skips : Fin (L + 1) → Skip} (hs : skips 0 = .none)
    (bias : Bool) (j₀ : Fin dOut)
    (μ : Measure (WordWeights d nV dOut bias .none layers skips)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : WordWeights d nV dOut bias .none layers skips,
      (∀ (T : ℕ) (c : Fin T → Fin nV), languageModel bias .none layers skips T θ' (Skips.oneHot c)
        = languageModel bias .none layers skips T θ (Skips.oneHot c))
      ∧ (layers 0).content .none (skips 0) (hl 0) (θ'.1.2 0) = (1, 0)
      ∧ (∀ ℓ, (stepEntries layers skips hl ℓ).Fixed (θ'.1.2 ℓ))
      ∧ ∀ i, θ'.2 i j₀ = 0 := by
  classical
  -- generic weights: `W'` and the first `d` rows of all projections are invertible
  have hgen : Generically fun θ : WordWeights d nV dOut bias .none layers skips =>
      IsUnit ((layers 0).content .none (skips 0) (hl 0) (θ.1.2 0)).1.det
        ∧ ∀ ℓ, IsUnit ((layers ℓ).topRows .none (skips ℓ) (hl ℓ) (θ.1.2 ℓ)).det := by
    let Wt : Fin (L + 1) → Type := fun ℓ => ((layers ℓ).block d .none (skips ℓ)).Wt
    let lw : ∀ ℓ, WordWeights d nV dOut bias .none layers skips →L[ℝ] Wt ℓ := fun ℓ =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := Wt) ℓ).comp
        ((ContinuousLinearMap.snd ℝ (Matrix (Fin nV) (Fin d) ℝ) (∀ ℓ, Wt ℓ)).comp
          (ContinuousLinearMap.fst ℝ (Matrix (Fin nV) (Fin d) ℝ × ∀ ℓ, Wt ℓ)
            (Matrix (Fin d ⊕ Fin bias.toNat) (Fin dOut) ℝ)))
    have hlw : ∀ ℓ, Function.Surjective (lw ℓ) := fun ℓ q =>
      ⟨((0, Pi.single ℓ q), 0), Pi.single_eq_same (M := Wt) ℓ q⟩
    exact (((layers 0).generically_content .none (skips 0) (hl 0)).comp_linearMap (lw 0)
      (hlw 0)).and (Generically.all fun ℓ => ((layers ℓ).generically_topRows .none (skips ℓ)
        (hl ℓ)).comp_linearMap (lw ℓ) (hlw ℓ))
  filter_upwards [hgen.ae μ] with θ hθ
  obtain ⟨hW, hP⟩ := hθ
  -- first the map `e ↦ e W' + b'` of the word vectors
  let W : Matrix (Fin d) (Fin d) ℝ := ((layers 0).content .none (skips 0) (hl 0) (θ.1.2 0)).1
  let b : Fin d → ℝ := ((layers 0).content .none (skips 0) (hl 0) (θ.1.2 0)).2
  obtain ⟨θ₁, h1, h2, h3, h4, -⟩ := exists_words_move (hl 0) hs θ hW b rfl
  have h5 : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hW
  have h6 : (layers 0).content .none (skips 0) (hl 0) (θ₁.1.2 0) = (1, 0) := by
    refine h2.trans (Prod.ext h5 ?_)
    show b - b ᵥ* (W⁻¹ * W) = 0
    rw [h5, Matrix.vecMul_one, sub_self]
  -- the first rows of the projections are still invertible
  let P : Fin (L + 1) → Matrix (Fin d) (Fin d) ℝ := fun ℓ =>
    (layers ℓ).topRows .none (skips ℓ) (hl ℓ) (θ₁.1.2 ℓ)
  have hP₁ : ∀ ℓ, IsUnit (P ℓ).det := fun ℓ => by
    rcases Fin.eq_zero_or_eq_succ ℓ with rfl | ⟨ℓ, rfl⟩
    · have h7 : P 0 = (layers 0).topRows .none (skips 0) (hl 0) (θ.1.2 0) := h3
      rw [h7]
      exact hP 0
    · have h7 : P ℓ.succ = (layers ℓ.succ).topRows .none (skips ℓ.succ) (hl _) (θ.1.2 ℓ.succ) :=
        congrArg ((layers ℓ.succ).topRows .none (skips ℓ.succ) (hl _)) (h4 ℓ)
      rw [h7]
      exact hP ℓ.succ
  -- one change of basis for every free segment, and `G_0 = 1`
  have hone : IsUnit (1 : Matrix (Fin d) (Fin d) ℝ).det := by
    rw [Matrix.det_one]
    exact isUnit_one
  let g : Fin (L + 1 + 1) → Matrix (Fin d) (Fin d) ℝ := Fin.cons 1 fun ℓ => (P ℓ)⁻¹
  have hg : ∀ k, IsUnit (g k).det := fun k => by
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨ℓ, rfl⟩
    · exact hone
    · exact Matrix.isUnit_nonsing_inv_det_iff.2 (hP₁ ℓ)
  obtain ⟨G, hG1, hG2, hG3, hG4⟩ := exists_segment_choice_rw (links layers skips)
    (1 : Matrix (Fin d) (Fin d) ℝ) g
  have hdet : ∀ k, IsUnit (G k).det := fun k => by
    rcases hG4 k with h | ⟨k', h⟩
    · rw [h]
      exact hone
    · rw [h]
      exact hg k'
  have hfree : FreeFrom (links layers skips) 0 := (firstFree_succ _).2 fun h => by
    have h8 : skips 0 = .identity := h
    rw [hs] at h8
    cases h8
  have hG0 : G 0 = 1 := hG1 0 (startsSegment_zero_rw _) hfree
  -- the new weights of every layer
  have hstep := fun ℓ : Fin (L + 1) => (layers ℓ).exists_change_fixed (L := L) (skips ℓ) (hl ℓ)
    (θ₁.1.2 ℓ) (StartsSegment (links layers skips) ℓ.succ ∧ FreeFrom (links layers skips) ℓ.succ)
    (hdet ℓ.castSucc) (hG2 ℓ) (hG3 ℓ) fun h => by
      rw [hG1 _ h.1 h.2]
      exact Matrix.mul_nonsing_inv (P ℓ) (hP₁ ℓ)
  choose w hw hfix hcont using hstep
  -- the readout after the maps (3), with the same bias
  let D : Matrix (Fin d ⊕ Fin bias.toNat) (Fin dOut) ℝ := Matrix.of fun i j =>
    Sum.elim (fun i => ((G (Fin.last (L + 1)))⁻¹ * θ₁.2.submatrix Sum.inl id) i j)
      (fun k => θ₁.2 (.inr k) j) i
  let θ₂ : WordWeights d nV dOut bias .none layers skips := ((θ₁.1.1 * G 0, w), D)
  have hnamed : Named .none layers skips
      ((θ₁.1.1, θ₁.1.2, θ₁.2.submatrix Sum.inl id) : Weights d nV dOut .none layers skips)
      ((θ₂.1.1, θ₂.1.2, θ₂.2.submatrix Sum.inl id) : Weights d nV dOut .none layers skips) :=
    ⟨G, hdet, rfl, hw, rfl⟩
  have h7 : ∀ T x, wordNetwork bias .none layers skips T θ₂ x
      = wordNetwork bias .none layers skips T θ₁ x := fun T x => by
    rw [wordNetwork_eq_add, wordNetwork_eq_add, hnamed.network_eq]
    rfl
  -- at last the column `j₀` of the readout
  let θ₃ : WordWeights d nV dOut bias .none layers skips :=
    (θ₂.1, Matrix.of fun i j => D i j - D i j₀)
  refine ⟨θ₃, fun T c => ?_, (hcont 0 hG0).trans h6, hfix, fun i => sub_self _⟩
  rw [(languageModel_subtract θ₂ j₀ (θ' := θ₃) rfl (fun _ _ => rfl) T _).1, languageModel,
    languageModel, h7, h1]

/-- Helper: the number of the entries of `stepEntries` in all layers, with `d² + d` entries of `W'`
and `b'` and `d + 1` entries of a column of the readout. -/
private theorem count_stepEntries {layers : Fin (L + 1) → Layer}
    (hl : ∀ ℓ, (layers ℓ).InScope d) {skips : Fin (L + 1) → Skip} (hs : skips 0 = .none) :
    (d ^ 2 + d) + ∑ ℓ, (stepEntries layers skips hl ℓ).count + (d + 1)
      = redundant d layers skips := by
  classical
  -- the segment `{h_0}` is free
  have hfree : FreeFrom (links layers skips) 0 := (firstFree_succ _).2 fun h => by
    have h1 : skips 0 = .identity := h
    rw [hs] at h1
    cases h1
  have hF : 1 ≤ numFree layers skips := by
    rw [numFree, freeSegments_eq, ite_eq_left (show firstFree (links layers skips) from hfree)]
    exact Nat.le_add_left 1 _
  -- the steps of `Reductions.lean` for inputs of width `d` fix `d²` entries more
  have h1 := count_reducedEntries (dIn := d) (dOut := 0) .none layers skips le_rfl hl
  rw [reducedEntries, Entries.count_net, Entries.count_none, add_zero, ite_eq_left hfree,
    count_topEntries] at h1
  have h2 : d ^ 2 + ∑ ℓ, (stepEntries layers skips hl ℓ).count
      = numFree layers skips * d ^ 2 + ∑ ℓ, (layers ℓ).numSlstm d :=
    (congrArg (d ^ 2 + ·) (Entries.count_pi _).symm).trans h1
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hF
  rw [redundant, hm, Nat.add_sub_cancel_left]
  rw [hm] at h2
  linarith

/-- Helper: the entries of `stepEntries` are linearly independent. -/
private theorem distinct_stepEntries (layers : Fin (L + 1) → Layer) (skips : Fin (L + 1) → Skip)
    (hl : ∀ ℓ, (layers ℓ).InScope d) (ℓ : Fin (L + 1)) :
    (stepEntries layers skips hl ℓ).Distinct := by
  classical
  -- they are among the entries of `Reductions.lean`, for inputs of width `d`
  have h1 := distinct_reducedEntries (dIn := d) (dOut := 0) .none layers skips le_rfl hl
  have h2 := h1.comp (fun i : (stepEntries layers skips hl ℓ).I => Sum.inr (Sum.inl ⟨ℓ, i⟩))
    fun i j h => eq_of_heq (Sigma.mk.inj (Sum.inl_injective (Sum.inr_injective h))).2
  -- a relation between them would be one between those entries
  let p : Weights d d 0 .none layers skips →ₗ[ℝ] ((layers ℓ).block d .none (skips ℓ)).Wt :=
    (LinearMap.proj ℓ).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _))
  exact LinearIndependent.of_comp p.dualMap h2

/-- **Two families of entries of the same weights, together.** -/
def _root_.LinearHybrid.Entries.union {E : Type} [AddCommGroup E] [Module ℝ E] (F F' : Entries E) :
    Entries E where
  I := F.I ⊕ F'.I
  entry := Sum.elim F.entry F'.entry
  value := Sum.elim F.value F'.value

section Union

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Two families of entries have the fixed values if each of them has. -/
private theorem fixed_union {F F' : Entries E} {θ : E} :
    (F.union F').Fixed θ ↔ F.Fixed θ ∧ F'.Fixed θ :=
  ⟨fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩, fun h i => by
    rcases i with i | i
    · exact h.1 i
    · exact h.2 i⟩

/-- The number of the entries of two families. -/
private theorem count_union (F F' : Entries E) : (F.union F').count = F.count + F'.count :=
  Fintype.card_sum

/-- Two families of linearly independent entries are linearly independent together if the entries of
the first one can take any values without a change of those of the second one. -/
private theorem distinct_union {F F' : Entries E} (h : F.Distinct) (h' : F'.Distinct)
    (hsep : ∀ x y : E, ∃ z : E, (∀ i, F.entry i z = F.entry i x) ∧
      ∀ i, F'.entry i z = F'.entry i y) : (F.union F').Distinct := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have h1 : ∀ θ : E, ∑ i, g (.inl i) * F.entry i θ + ∑ i, g (.inr i) * F'.entry i θ = 0 := by
    intro θ
    have h2 := LinearMap.congr_fun hg θ
    rw [LinearMap.sum_apply] at h2
    exact (Fintype.sum_sum_type _).symm.trans h2
  -- choose weights with zeros at one of the two families
  have h3 := Fintype.linearIndependent_iff.1 h (fun i => g (.inl i)) (LinearMap.ext fun x => by
    obtain ⟨z, hz, hz'⟩ := hsep x 0
    have h4 := h1 z
    simp only [hz, hz', map_zero, mul_zero, Finset.sum_const_zero, add_zero] at h4
    rw [LinearMap.sum_apply]
    exact h4)
  have h5 := Fintype.linearIndependent_iff.1 h' (fun i => g (.inr i)) (LinearMap.ext fun x => by
    obtain ⟨z, hz, hz'⟩ := hsep 0 x
    have h4 := h1 z
    simp only [hz, hz', map_zero, mul_zero, Finset.sum_const_zero, zero_add] at h4
    rw [LinearMap.sum_apply]
    exact h4)
  rintro (i | i)
  · exact h3 i
  · exact h5 i

end Union

/-- The matrix `W'` and the row `b'` as a linear function of the weights of the layer. -/
noncomputable def Layer.contentMap (χ : Normalization) (s : Skip) (l : Layer) (h : l.InScope d) :
    (l.block d χ s).Wt →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) where
  toFun := l.content χ s h
  map_add' x y := by
    cases l with
    | projectedLstm n r p => cases r <;> rfl
    | projectedSlstm n r => cases r <;> rfl
    | _ => rfl
  map_smul' c x := by
    cases l with
    | projectedLstm n r p => cases r <;> rfl
    | projectedSlstm n r => cases r <;> rfl
    | _ => rfl

/-- **The entries of `W'` and `b'`** of a layer, with the values of `W' = I` and `b' = 0`. -/
noncomputable def Layer.contentEntries (χ : Normalization) (s : Skip) (l : Layer)
    (h : l.InScope d) : Entries (l.block d χ s).Wt :=
  (Entries.prod (.mat (I := Fin d × Fin d) id fun x => if x.1 = x.2 then 1 else 0)
    (.row (I := Fin d) id fun _ => 0)).comap (l.contentMap χ s h)

/-- What the values of `contentEntries` say. -/
private theorem fixed_contentEntries {χ : Normalization} {s : Skip} {l : Layer} {h : l.InScope d}
    {q : (l.block d χ s).Wt} :
    (l.contentEntries χ s h).Fixed q ↔ l.content χ s h q = (1, 0) := by
  refine Entries.fixed_comap.trans (Entries.fixed_prod.trans ?_)
  rw [Entries.fixed_mat, Entries.fixed_row, Prod.ext_iff]
  refine and_congr ⟨fun h1 => Matrix.ext fun i j => ?_, fun h1 x => ?_⟩
    ⟨fun h1 => funext h1, fun h1 i => congrFun h1 i⟩
  · exact (h1 (i, j)).trans Matrix.one_apply.symm
  · exact (congrFun (congrFun h1 x.1) x.2).trans Matrix.one_apply

/-- The number of the entries of `W'` and `b'`. -/
private theorem count_contentEntries (χ : Normalization) (s : Skip) (l : Layer)
    (h : l.InScope d) : (l.contentEntries χ s h).count = d ^ 2 + d := by
  refine (Entries.count_comap _ _).trans ((Entries.count_prod _ _).trans ?_)
  rw [Entries.count_mat, Entries.count_row, Fintype.card_prod, Fintype.card_fin, pow_two]

/-- The row `b` with the values `y` at the first `d` cells of the gate `g`. -/
private def setRow {J : Type} [DecidableEq J] (g : J) {N : ℕ} (b : J × Fin N → ℝ)
    (y : Fin d → ℝ) : J × Fin N → ℝ :=
  fun x => if h : x.1 = g ∧ (x.2 : ℕ) < d then y ⟨x.2, h.2⟩ else b x

/-- The new values. -/
private theorem setRow_new {J : Type} [DecidableEq J] (g : J) {N : ℕ} (h : d ≤ N)
    (b : J × Fin N → ℝ) (y : Fin d → ℝ) (j : Fin d) : setRow g b y (g, Fin.castLE h j) = y j :=
  dite_eq_left (⟨rfl, j.2⟩ : g = g ∧ ((Fin.castLE h j : Fin N) : ℕ) < d)

/-- The values of the other gates stay the same. -/
private theorem setRow_old {J : Type} [DecidableEq J] {g g' : J} (hg : g' ≠ g) {N : ℕ}
    (b : J × Fin N → ℝ) (y : Fin d → ℝ) (j : Fin N) : setRow g b y (g', j) = b (g', j) :=
  dite_eq_right fun h => hg h.1

/-- **The matrix `W'` and the row `b'` can have any values,** and this does not change the entries
that the steps of `Reductions.lean` fix. -/
private theorem Layer.exists_set_content (l : Layer) (s : Skip) (h : l.InScope d) (first : Prop)
    [Decidable first] (y : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)) (q : (l.block d .none s).Wt) :
    ∃ q' : (l.block d .none s).Wt, l.content .none s h q' = y ∧
      ∀ i, (l.entries (.none : HiddenNorm (L + 1)) .none s first h).entry i q'
        = (l.entries (.none : HiddenNorm (L + 1)) .none s first h).entry i q := by
  have hz : Gate.i ≠ .z := by decide
  cases l with
  | lstm p =>
    refine ⟨((Matrix.of fun i => setRow Gate.z (q.1.1 i) (y.1 i), q.1.2.1,
      setRow Gate.z q.1.2.2.1 y.2, q.1.2.2.2), q.2), Prod.ext (Matrix.ext fun i j => ?_)
        (funext fun j => ?_), ?_⟩
    · exact setRow_new Gate.z le_rfl (q.1.1 i) (y.1 i) j
    · exact setRow_new Gate.z le_rfl q.1.2.2.1 y.2 j
    · exact fun i => Empty.elim i
  | projectedLstm n r p =>
    cases r with
    | true =>
      refine ⟨((Matrix.of fun i => setRow Gate.z (q.1.1 i) (y.1 i), q.1.2.1,
        setRow Gate.z q.1.2.2.1 y.2, q.1.2.2.2), q.2), Prod.ext (Matrix.ext fun i j => ?_)
          (funext fun j => ?_), ?_⟩
      · exact setRow_new Gate.z h (q.1.1 i) (y.1 i) j
      · exact setRow_new Gate.z h q.1.2.2.1 y.2 j
      · rintro (i | i | i)
        · exact Empty.elim i
        · rfl
        · exact Empty.elim i
    | false =>
      refine ⟨((Matrix.of fun i => setRow Gate.z (q.1.1 i) (y.1 i), q.1.2.1,
        setRow Gate.z q.1.2.2.1 y.2, q.1.2.2.2), q.2), Prod.ext (Matrix.ext fun i j => ?_)
          (funext fun j => ?_), ?_⟩
      · exact setRow_new Gate.z h (q.1.1 i) (y.1 i) j
      · exact setRow_new Gate.z h q.1.2.2.1 y.2 j
      · rintro (i | i | i)
        · exact Empty.elim i
        · rfl
        · exact Empty.elim i
  | gru =>
    refine ⟨((Matrix.of fun i => setRow GruGate.z (q.1.1 i) (y.1 i), q.1.2.1,
      setRow GruGate.z q.1.2.2 y.2), q.2), Prod.ext (Matrix.ext fun i j => ?_)
        (funext fun j => ?_), ?_⟩
    · exact setRow_new GruGate.z le_rfl (q.1.1 i) (y.1 i) j
    · exact setRow_new GruGate.z le_rfl q.1.2.2 y.2 j
    · exact fun i => Empty.elim i
  | slstm =>
    refine ⟨((Matrix.of fun i => setRow Gate.z (q.1.1 i) (y.1 i), q.1.2.1,
      setRow Gate.z q.1.2.2 y.2), q.2), Prod.ext (Matrix.ext fun i j => ?_)
        (funext fun j => ?_), ?_⟩
    · exact setRow_new Gate.z le_rfl (q.1.1 i) (y.1 i) j
    · exact setRow_new Gate.z le_rfl q.1.2.2 y.2 j
    · rintro ((i | i | i) | i)
      · exact Empty.elim i
      · exact Empty.elim i
      · exact setRow_old hz q.1.2.2 y.2 i
      · exact Empty.elim i
  | projectedSlstm n r =>
    cases r with
    | true =>
      refine ⟨((Matrix.of fun i => setRow Gate.z (q.1.1 i) (y.1 i), q.1.2.1,
        setRow Gate.z q.1.2.2 y.2), q.2), Prod.ext (Matrix.ext fun i j => ?_)
          (funext fun j => ?_), ?_⟩
      · exact setRow_new Gate.z h (q.1.1 i) (y.1 i) j
      · exact setRow_new Gate.z h q.1.2.2 y.2 j
      · rintro ((i | i | i) | i | i)
        · exact Empty.elim i
        · exact Empty.elim i
        · exact setRow_old hz q.1.2.2 y.2 i
        · rfl
        · exact Empty.elim i
    | false =>
      refine ⟨((Matrix.of fun i => setRow Gate.z (q.1.1 i) (y.1 i), q.1.2.1,
        setRow Gate.z q.1.2.2 y.2), q.2), Prod.ext (Matrix.ext fun i j => ?_)
          (funext fun j => ?_), ?_⟩
      · exact setRow_new Gate.z h (q.1.1 i) (y.1 i) j
      · exact setRow_new Gate.z h q.1.2.2 y.2 j
      · rintro ((i | i | i) | i | i)
        · exact Empty.elim i
        · exact Empty.elim i
        · exact setRow_old hz q.1.2.2 y.2 i
        · rfl
        · exact Empty.elim i

/-- **The entries that the reduction of a language model without normalization fixes:** in the first
layer those of `W'` and `b'`, in all layers those of `stepEntries`, and in the readout those of the
column `j₀` with its entry of the bias, which are zero. -/
noncomputable def languageModelEntries (layers : Fin (L + 1) → Layer) (skips : Fin (L + 1) → Skip)
    (hl : ∀ ℓ, (layers ℓ).InScope d) (bias : Bool) (j₀ : Fin dOut) :
    Entries (WordWeights d nV dOut bias .none layers skips) :=
  let layerEntries : Entries (BlockWts fun ℓ =>
      (layers ℓ).block d ((.none : HiddenNorm (L + 1)) ℓ.castSucc) (skips ℓ)) :=
    (((layers 0).contentEntries .none (skips 0) (hl 0)).comap (LinearMap.proj 0)).union
      (.pi fun ℓ => stepEntries layers skips hl ℓ)
  .prod (E := Matrix (Fin nV) (Fin d) ℝ × BlockWts fun ℓ =>
      (layers ℓ).block d ((.none : HiddenNorm (L + 1)) ℓ.castSucc) (skips ℓ))
    (.prod .none layerEntries)
    (.mat (I := Fin d ⊕ Fin bias.toNat) (fun i => (i, j₀)) fun _ => 0)

/-- What the fixed values say. -/
theorem fixed_languageModelEntries {layers : Fin (L + 1) → Layer} {skips : Fin (L + 1) → Skip}
    {hl : ∀ ℓ, (layers ℓ).InScope d} {bias : Bool} {j₀ : Fin dOut}
    {θ : WordWeights d nV dOut bias .none layers skips} :
    (languageModelEntries layers skips hl bias j₀).Fixed θ
      ↔ (layers 0).content .none (skips 0) (hl 0) (θ.1.2 0) = (1, 0)
        ∧ (∀ ℓ, (stepEntries layers skips hl ℓ).Fixed (θ.1.2 ℓ)) ∧ ∀ i, θ.2 i j₀ = 0 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Entries.fixed_prod.1 h
    obtain ⟨h3, h4⟩ := fixed_union.1 (Entries.fixed_prod.1 h1).2
    exact ⟨fixed_contentEntries.1 h3, fun ℓ => Entries.fixed_pi.1 h4 ℓ, fun i => h2 i⟩
  · rintro ⟨h1, h2, h3⟩
    exact Entries.fixed_prod.2 ⟨Entries.fixed_prod.2 ⟨Entries.fixed_none _,
      fixed_union.2 ⟨fixed_contentEntries.2 h1, Entries.fixed_pi.2 h2⟩⟩, h3⟩

/-- **The number of these entries** is that of Theorem 5 and Proposition 8 (a) and (c). -/
theorem count_languageModelEntries {layers : Fin (L + 1) → Layer}
    (hl : ∀ ℓ, (layers ℓ).InScope d) {skips : Fin (L + 1) → Skip} (hs : skips 0 = .none)
    (bias : Bool) (j₀ : Fin dOut) :
    (languageModelEntries (nV := nV) layers skips hl bias j₀).count
      = (numFree layers skips - 1) * d ^ 2 + ∑ ℓ, (layers ℓ).numSlstm d + (d ^ 2 + d)
        + (d + bias.toNat) := by
  have h1 := count_stepEntries hl hs
  rw [redundant] at h1
  have h2 : Fintype.card (Fin d ⊕ Fin bias.toNat) = d + bias.toNat := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  refine ((Entries.count_prod _ _).trans (congrArg₂ (· + ·) ((Entries.count_prod _ _).trans
    (congrArg₂ (· + ·) Entries.count_none ((count_union _ _).trans (congrArg₂ (· + ·)
      ((Entries.count_comap _ _).trans (count_contentEntries _ _ _ _)) (Entries.count_pi _)))))
    ((Entries.count_mat _ _).trans h2))).trans ?_
  show 0 + (d ^ 2 + d + ∑ ℓ, (stepEntries layers skips hl ℓ).count) + (d + bias.toNat) = _
  omega

/-- **These entries are linearly independent,** so no entry is counted twice. -/
theorem distinct_languageModelEntries (layers : Fin (L + 1) → Layer) (skips : Fin (L + 1) → Skip)
    (hl : ∀ ℓ, (layers ℓ).InScope d) (bias : Bool) (j₀ : Fin dOut) :
    (languageModelEntries (nV := nV) layers skips hl bias j₀).Distinct := by
  classical
  have hproj : Function.Surjective (LinearMap.proj (R := ℝ)
      (φ := fun ℓ => ((layers ℓ).block d .none (skips ℓ)).Wt) (0 : Fin (L + 1))) := fun q =>
    ⟨Pi.single 0 q, Pi.single_eq_same (M := fun ℓ => ((layers ℓ).block d .none (skips ℓ)).Wt) 0 q⟩
  have hcont : Function.Surjective ((layers 0).contentMap .none (skips 0) (hl 0)) := fun y => by
    obtain ⟨q, h1, -⟩ := (layers 0).exists_set_content (L := L) (skips 0) (hl 0) False y 0
    exact ⟨q, h1⟩
  refine Entries.distinct_prod (Entries.distinct_prod Entries.distinct_none (distinct_union
    (Entries.distinct_comap (Entries.distinct_comap (Entries.distinct_prod
      (Entries.distinct_mat Function.injective_id _) (Entries.distinct_row Function.injective_id _))
        hcont) hproj)
      (Entries.distinct_pi fun ℓ => distinct_stepEntries layers skips hl ℓ) fun x y => ?_))
    (Entries.distinct_mat (fun i j h => (Prod.ext_iff.1 h).1) _)
  -- the weights `y` with the matrix `W'` and the row `b'` of `x` in the first layer
  obtain ⟨q, h1, h2⟩ := (layers 0).exists_set_content (L := L) (skips 0) (hl 0)
    (StartsSegment (links layers skips) (0 : Fin (L + 1)).succ
      ∧ FreeFrom (links layers skips) (0 : Fin (L + 1)).succ)
    ((layers 0).content .none (skips 0) (hl 0) (x 0)) (y 0)
  have h3 : Function.update y 0 q 0 = q := Function.update_self _ _ _
  refine ⟨Function.update y 0 q, fun i => ?_, ?_⟩
  · have h4 : (layers 0).content .none (skips 0) (hl 0) (Function.update y 0 q 0)
        = (layers 0).content .none (skips 0) (hl 0) (x 0) := by rw [h3, h1]
    exact congrArg ((Entries.prod (.mat (I := Fin d × Fin d) id fun x => if x.1 = x.2 then 1 else 0)
      (.row (I := Fin d) id fun _ => 0)).entry i) h4
  · rintro ⟨ℓ, i⟩
    rcases Fin.eq_zero_or_eq_succ ℓ with rfl | ⟨ℓ, rfl⟩
    · exact (congrArg ((stepEntries layers skips hl 0).entry i) h3).trans (h2 i)
    · have h4 : Function.update y 0 q ℓ.succ = y ℓ.succ :=
        Function.update_of_ne (Fin.succ_ne_zero ℓ) q y
      exact congrArg ((stepEntries layers skips hl ℓ.succ).entry i) h4

/-- **The reduction of a language model without normalization.** The first layer has no skip. For
almost all weights there are weights with the same function on all sequences of words that have the
fixed values at all entries of `languageModelEntries`. -/
theorem ae_exists_reduced_languageModel {layers : Fin (L + 1) → Layer}
    (hl : ∀ ℓ, (layers ℓ).InScope d) {skips : Fin (L + 1) → Skip} (hs : skips 0 = .none)
    (bias : Bool) (j₀ : Fin dOut)
    (μ : Measure (WordWeights d nV dOut bias .none layers skips)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : WordWeights d nV dOut bias .none layers skips,
      (∀ (T : ℕ) (c : Fin T → Fin nV), languageModel bias .none layers skips T θ' (Skips.oneHot c)
        = languageModel bias .none layers skips T θ (Skips.oneHot c))
      ∧ (languageModelEntries layers skips hl bias j₀).Fixed θ' := by
  filter_upwards [ae_exists_reduced_parts hl hs bias j₀ μ] with θ hθ
  obtain ⟨θ', h1, h2⟩ := hθ
  exact ⟨θ', h1, fixed_languageModelEntries.2 h2⟩

/-- **"[…] as many entries as" Theorem 5 "calls redundant":** for a large vocabulary and almost all
weights the functional dimension and the number of the fixed entries add up to the number of
parameters. -/
theorem exists_funDimWords_add_count {T : ℕ} (hd : 1 ≤ d) (hT : 2 ≤ T)
    {layers : Fin (L + 1) → Layer} (hl : ∀ ℓ, (layers ℓ).InScope d) (h0 : (layers 0).IsLstm)
    {skips : Fin (L + 1) → Skip} (hs : skips 0 = .none) :
    ∃ n₀ : ℕ, ∀ nV ≥ n₀, ∀ dOut ≥ d + 1, ∀ (bias : Bool) (j₀ : Fin dOut)
      (μ : Measure (WordWeights d nV dOut bias .none layers skips)) [μ.IsAddHaarMeasure],
      ∀ᵐ θ ∂μ, funDimWords (languageModel bias .none layers skips T) θ
          + (languageModelEntries (nV := nV) layers skips hl bias j₀).count
        = numWordParams d nV dOut bias layers skips := by
  obtain ⟨n₀, h⟩ := exists_funDimWords hd hT hl h0 hs (χ := .none) fun _ => trivial
  refine ⟨n₀, fun nV hV dOut hOut bias j₀ μ _ => ?_⟩
  filter_upwards [(h nV hV dOut bias μ).2 hOut] with θ h1
  rw [count_languageModelEntries hl hs]
  exact h1

end LSTM
