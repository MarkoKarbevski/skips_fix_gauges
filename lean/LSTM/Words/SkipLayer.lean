import LSTM.Words.FirstLayer
import LSTM.Words.SkipDefs

/-!
# An LSTM layer with a skip that reads words

Paper, Appendix C.3, for the first layer of a network that reads words, an LSTM layer without
peephole weights and with a skip. "Now the rows of `h_1` are `e_a A + m_1 P` and `e_b A + m_2 P`
with an invertible matrix `A`. […] We call a word *closed* if `o = 0`." Here `A = I` at the chosen
weights, which an identity skip has and a learned skip can have.

* `lstm_readsWordsSkip`: **such a layer has the property that the theorem on words needs.**
-/

namespace LSTM

open Matrix HyperLatent LinearHybrid Filter Topology WordLayer
open scoped Matrix.Norms.Elementwise

section Rows

variable {d n : Type} [Fintype d] [Fintype n]

/-! ### The motion of the hidden state behind a layer with a skip -/

/-- A closed word with the word vector `e`: its output is zero. -/
private def shut (n : Type) (e : d → ℝ) : Word d n := ⟨e, fun _ => 1, 0, 0, fun _ => 1⟩

/-- **What a flat direction does on all sequences of two good words, behind a layer with a skip.**
The word vectors move by `δ`, the arguments of the gates by `α`, the outputs that are read back by
`L`, the skip by `A'` and the matrix behind the cells by `P'`. The rows of the hidden state are
`e + m P`; sequences with the same hidden state move it by the same amount. Good are the closed
words with word vectors of norm less than `R`, those with `i = z = 1` and `o ∈ {0, 1}`, and those
near `i = z = o = 1`, with word vectors of norm less than `1`. -/
private structure Moved (P : Matrix n d ℝ) (Good : Word d n → Prop) (R : ℝ)
    (α : Word d n → Gate → n → ℝ) (L : Gate → Matrix n n ℝ) (δ : Word d n → d → ℝ)
    (A' : Matrix d d ℝ) (P' : Matrix n d ℝ) : Prop where
  row : ∀ j, P j ≠ 0
  closed : ∀ (e : d → ℝ) (i f x : n → ℝ), ‖e‖ < R → (∀ j, i j ≠ 0) → Good ⟨e, i, f, 0, x⟩
  ones : ∀ (e : d → ℝ) (f o : n → ℝ), ‖e‖ < 1 → (∀ j, o j = 0 ∨ o j = 1) →
    Good ⟨e, fun _ => 1, f, o, fun _ => 1⟩
  near : ∀ (e : d → ℝ) (f : n → ℝ), ‖e‖ < 1 → ∃ ε : ℝ, 0 < ε ∧ ∀ i o : n → ℝ,
    (∀ j, |i j - 1| < ε) → (∀ j, |o j - 1| < ε) → (∀ j, |o j| ≤ 1) →
      (∀ j, i j ≠ 0) ∧ Good ⟨e, i, f, o, fun _ => 1⟩
  o_le : ∀ w, Good w → ∀ j, |w.o j| ≤ 1
  bound : ∀ (e : d → ℝ) (m : n → ℝ), ‖e‖ < 1 → (∀ j, |m j| ≤ 1) → ‖e + m ᵥ* P‖ < R
  same : ∀ a b a' b', Good a → Good b → Good a' → Good b' →
    a.e + out₁ a ᵥ* P = a'.e + out₁ a' ᵥ* P → b.e + out₂ a b ᵥ* P = b'.e + out₂ a' b' ᵥ* P →
      (δ a + a.e ᵥ* A' + first a (α a) ᵥ* P + out₁ a ᵥ* P'
        = δ a' + a'.e ᵥ* A' + first a' (α a') ᵥ* P + out₁ a' ᵥ* P') ∧
      δ b + b.e ᵥ* A' + sec α L a b ᵥ* P + out₂ a b ᵥ* P'
        = δ b' + b'.e ᵥ* A' + sec α L a' b' ᵥ* P + out₂ a' b' ᵥ* P'
  det : ∀ w w', w.e = w'.e → δ w = δ w' → α w = α w'

namespace Moved

variable {P : Matrix n d ℝ} {Good : Word d n → Prop} {R : ℝ} {α : Word d n → Gate → n → ℝ}
  {L : Gate → Matrix n n ℝ} {δ : Word d n → d → ℝ} {A' : Matrix d d ℝ} {P' : Matrix n d ℝ}

/-- The motion of a row of the hidden state, as a function of this row. -/
private def push (δ : Word d n → d → ℝ) (A' : Matrix d d ℝ) (e : d → ℝ) : d → ℝ :=
  δ (shut n e) + e ᵥ* A'

omit [Fintype d] [Fintype n] in
/-- The output of a closed word is zero. -/
private theorem out₁_closed {w : Word d n} (hw : w.o = 0) : out₁ w = 0 :=
  funext fun j => by rw [out₁, hw]; exact zero_mul _

omit [Fintype d] [Fintype n] in
/-- The output of a closed second word is zero. -/
private theorem out₂_closed (a : Word d n) {w : Word d n} (hw : w.o = 0) : out₂ a w = 0 :=
  funext fun j => by rw [out₂, hw]; exact zero_mul _

omit [Fintype d] [Fintype n] in
/-- The output of a closed word stands still. -/
private theorem first_closed {w : Word d n} (hw : w.o = 0) (β : Gate → n → ℝ) : first w β = 0 :=
  funext fun j => by
    rw [first, hw]
    simp

omit [Fintype d] in
/-- The output of a closed second word stands still. -/
private theorem sec_shut (a : Word d n) {w : Word d n} (hw : w.o = 0) : sec α L a w = 0 :=
  funext fun j => by
    rw [sec, hw]
    simp

omit [Fintype d] [Fintype n] in
/-- The output of a first word with `i = z = 1` and `o ∈ {0, 1}` stands still. -/
private theorem first_ones {w : Word d n} (hi : ∀ j, w.i j = 1) (hx : ∀ j, w.x j = 1)
    (ho : ∀ j, w.o j = 0 ∨ w.o j = 1) (β : Gate → n → ℝ) : first w β = 0 :=
  funext fun j => by
    rw [first, hi, hx]
    rcases ho j with h | h <;>
    · rw [h]
      simp

omit [Fintype d] in
/-- Behind a word without output, the numbers that are read back stand still. -/
private theorem back_closed {w : Word d n} (hw : w.o = 0) (g : Gate) (j : n) :
    back L w g j = 0 := by
  rw [back, out₁_closed hw, zero_vecMul]
  rfl

/-- Closed words with `‖e‖ < R` are good. -/
private theorem good_shut (h : Moved P Good R α L δ A' P') {e : d → ℝ} (he : ‖e‖ < R) :
    Good (shut n e) := h.closed _ _ _ _ he fun _ => one_ne_zero

/-- Step 1: every row of the hidden state moves as if it were a closed word. -/
private theorem star (h : Moved P Good R α L δ A' P') {a b : Word d n} (ha : Good a) (hb : Good b)
    (h1 : ‖a.e + out₁ a ᵥ* P‖ < R) (h2 : ‖b.e + out₂ a b ᵥ* P‖ < R) :
    δ a + a.e ᵥ* A' + first a (α a) ᵥ* P + out₁ a ᵥ* P' = push δ A' (a.e + out₁ a ᵥ* P) ∧
      δ b + b.e ᵥ* A' + sec α L a b ᵥ* P + out₂ a b ᵥ* P' = push δ A' (b.e + out₂ a b ᵥ* P) := by
  have h3 : ∀ e : d → ℝ, (shut n e).o = 0 := fun _ => rfl
  obtain ⟨h4, h5⟩ := h.same a b (shut n (a.e + out₁ a ᵥ* P)) (shut n (b.e + out₂ a b ᵥ* P)) ha hb
    (h.good_shut h1) (h.good_shut h2)
    (by rw [out₁_closed (h3 _), zero_vecMul, add_zero]; rfl)
    (by rw [out₂_closed _ (h3 _), zero_vecMul, add_zero]; rfl)
  rw [first_closed (h3 _), out₁_closed (h3 _), zero_vecMul, zero_vecMul, add_zero, add_zero] at h4
  rw [sec_shut _ (h3 _), out₂_closed _ (h3 _), zero_vecMul, zero_vecMul, add_zero, add_zero] at h5
  exact ⟨h4, h5⟩

/-- The motion of a closed word depends only on its word vector. -/
private theorem closed_eq (h : Moved P Good R α L δ A' P') {w : Word d n} (hw : Good w)
    (ho : w.o = 0) (he : ‖w.e‖ < R) : δ w = δ (shut n w.e) := by
  have h1 : w.e + out₁ w ᵥ* P = w.e := by rw [out₁_closed ho, zero_vecMul, add_zero]
  have h2 : w.e + out₂ w w ᵥ* P = w.e := by rw [out₂_closed _ ho, zero_vecMul, add_zero]
  obtain ⟨h3, -⟩ := h.star hw hw (by rwa [h1]) (by rwa [h2])
  rw [h1, first_closed ho, out₁_closed ho, zero_vecMul, zero_vecMul, add_zero, add_zero] at h3
  exact add_right_cancel h3

/-- Two motions that differ only at the cell `k` are equal there, too. -/
private theorem eq_at_cell (h : Moved P Good R α L δ A' P') {u v : n → ℝ}
    (huv : u ᵥ* P = v ᵥ* P) (k : n) (hoff : ∀ j, j ≠ k → u j = v j) : u k = v k := by
  have h1 : (u - v) ᵥ* P = 0 := by rw [sub_vecMul, huv, sub_self]
  by_contra hne
  refine h.row k (funext fun l => ?_)
  have h2 := congrFun h1 l
  simp only [vecMul, dotProduct, Pi.sub_apply, Pi.zero_apply] at h2
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [hoff j hj, sub_self, zero_mul])
    (fun hk => absurd (Finset.mem_univ k) hk)] at h2
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)

omit [Fintype d] in
/-- The motion of the output of an open word with `i = z = 1`. -/
private theorem sec_ones (a : Word d n) {b : Word d n} (hi : ∀ j, b.i j = 1) (hx : ∀ j, b.x j = 1)
    (ho : ∀ j, b.o j = 1) (j : n) :
    sec α L a b j = (1 - Real.tanh (b.f j * a.x j + 1) ^ 2)
      * (b.f j * (1 - b.f j) * a.x j * (α b .f j + back L a .f j) + b.f j * xi α a j) := by
  rw [sec, cont₂, xi, xi, hi, hx, ho]
  ring

/-- The outputs of good second words lie in `(-1, 1)`. -/
private theorem out₂_lt (h : Moved P Good R α L δ A' P') (a : Word d n) {b : Word d n}
    (hb : Good b) (j : n) : |out₂ a b j| < 1 := by
  rw [out₂, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h.o_le b hb j)).trans_lt (Real.abs_tanh_lt_one _)

/-- The outputs of good first words lie in `(-1, 1)`. -/
private theorem out₁_lt (h : Moved P Good R α L δ A' P') {a : Word d n}
    (ha : Good a) (j : n) : |out₁ a j| < 1 := by
  rw [out₁, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (h.o_le a ha j)).trans_lt (Real.abs_tanh_lt_one _)

/-- Step 2: the motion of the content of a closed word depends only on the content. -/
private theorem xi_closed_eq (h : Moved P Good R α L δ A' P') {a a' : Word d n} (ha : Good a)
    (ha' : Good a') (ho : a.o = 0) (ho' : a'.o = 0) (he : ‖a.e‖ < R) (he' : ‖a'.e‖ < R)
    (hx : a.x = a'.x) (k : n) : xi α a k = xi α a' k := by
  classical
  obtain ⟨b, hbe⟩ : ∃ b : Word d n,
    b = ⟨0, fun _ => 1, fun j => if j = k then 1 else 0, fun _ => 1, fun _ => 1⟩ := ⟨_, rfl⟩
  have hb : Good b := by
    rw [hbe]
    exact h.ones 0 _ _ (by simp) fun _ => Or.inr rfl
  have bi : ∀ j, b.i j = 1 := fun j => by rw [hbe]
  have bx : ∀ j, b.x j = 1 := fun j => by rw [hbe]
  have bo : ∀ j, b.o j = 1 := fun j => by rw [hbe]
  have bf : ∀ j, b.f j = if j = k then 1 else 0 := fun j => by rw [hbe]
  have h1 : out₂ a b = out₂ a' b := funext fun j => by rw [out₂, out₂, cont₂, cont₂, hx]
  have h2 : ∀ a₁, Good a₁ → a₁.o = 0 → ‖a₁.e‖ < R → δ b + b.e ᵥ* A' + sec α L a₁ b ᵥ* P
      + out₂ a₁ b ᵥ* P' = push δ A' (b.e + out₂ a₁ b ᵥ* P) := fun a₁ g₁ o₁ e₁ =>
    (h.star g₁ hb (by rwa [out₁_closed o₁, zero_vecMul, add_zero])
      (h.bound _ _ (by rw [hbe]; simp) fun j => (h.out₂_lt a₁ hb j).le)).2
  have h3 := h2 a ha ho he
  rw [h1, ← h2 a' ha' ho' he'] at h3
  have h4 := h.eq_at_cell (add_left_cancel (add_right_cancel h3)) k fun j hj => by
    rw [sec_ones a bi bx bo, sec_ones a' bi bx bo, bf, ite_eq_right hj]
    ring
  rw [sec_ones a bi bx bo, sec_ones a' bi bx bo, bf, ite_eq_left rfl, hx] at h4
  have h5 := mul_left_cancel₀ (Still.slope_ne _) h4
  linarith

/-- Step 2: the arguments of the input gates and of the new contents stand still at closed words. -/
private theorem arg_i_z (h : Moved P Good R α L δ A' P') {e : d → ℝ} (he : ‖e‖ < R) (k : n) :
    α (shut n e) .i k = 0 ∧ α (shut n e) .z k = 0 := by
  classical
  refine eq_zero_of_vary (x := 1) (i := 1) one_ne_zero one_pos fun i' hi' => ?_
  have h0 : i' ≠ 0 := by
    rintro rfl
    norm_num at hi'
  refine ⟨h0, ?_⟩
  obtain ⟨w, hw⟩ : ∃ w : Word d n, w = ⟨e, fun _ => i', 0, 0, fun _ => 1⟩ := ⟨_, rfl⟩
  have gw : Good w := by
    rw [hw]
    exact h.closed _ _ _ _ he fun _ => h0
  have wo : w.o = 0 := by rw [hw]
  have we : w.e = e := by rw [hw]
  have h1 := h.xi_closed_eq gw (h.good_shut he) wo rfl (by rwa [we]) he (by rw [hw]; rfl) k
  have h2 : δ w = δ (shut n e) := by
    rw [h.closed_eq gw wo (by rwa [we]), we]
  rw [xi, xi, h.det w (shut n e) we h2, hw] at h1
  exact h1

/-- Step 2: the contents of closed words stand still. -/
private theorem xi_closed (h : Moved P Good R α L δ A' P') {w : Word d n} (hw : Good w)
    (ho : w.o = 0) (he : ‖w.e‖ < R) (k : n) : xi α w k = 0 := by
  rw [xi, h.det w (shut n w.e) rfl (h.closed_eq hw ho he), (h.arg_i_z he k).1, (h.arg_i_z he k).2,
    mul_zero, mul_zero, add_zero]

/-- Step 3: the motion of a row `e + m P` of the hidden state. -/
private theorem push_add (h : Moved P Good R α L δ A' P') {e : d → ℝ} (he : ‖e‖ < 1) {m : n → ℝ}
    (hm : ∀ j, |m j| < 1) : push δ A' (e + m ᵥ* P) = push δ A' e + m ᵥ* P' := by
  have hR : (0 : ℝ) < R := (norm_nonneg _).trans_lt (h.bound 0 0 (by simp) fun j => by simp)
  obtain ⟨b, hbe⟩ : ∃ b : Word d n,
    b = ⟨e, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1⟩ := ⟨_, rfl⟩
  have hb : Good b := by
    rw [hbe]
    exact h.ones e _ _ he fun _ => Or.inr rfl
  have bi : ∀ j, b.i j = 1 := fun j => by rw [hbe]
  have bx : ∀ j, b.x j = 1 := fun j => by rw [hbe]
  have bo : ∀ j, b.o j = 1 := fun j => by rw [hbe]
  have bf : ∀ j, b.f j = 1 := fun j => by rw [hbe]
  have be : b.e = e := by rw [hbe]
  -- all outputs occur behind closed words, and stand still
  have key : ∀ m : n → ℝ, (∀ j, |m j| < 1) →
      push δ A' (e + m ᵥ* P) = δ b + e ᵥ* A' + m ᵥ* P' := by
    intro m hm
    obtain ⟨a, hae⟩ : ∃ a : Word d n,
      a = ⟨0, fun _ => 1, 0, 0, fun j => Real.artanh (m j) - 1⟩ := ⟨_, rfl⟩
    have ae : ‖a.e‖ < R := by
      rw [hae]
      simpa using hR
    have ao : a.o = 0 := by rw [hae]
    have ha : Good a := by
      rw [hae]
      exact h.closed _ _ _ _ (by simpa using hR) fun _ => one_ne_zero
    have h1 : out₂ a b = m := funext fun j => by
      rw [out₂, cont₂, bo, bf, bx, hae, one_mul, one_mul, sub_add_cancel,
        Real.tanh_artanh (abs_lt.1 (hm j))]
    have h2 : sec α L a b = 0 := funext fun j => by
      rw [sec_ones a bi bx bo, bf, h.xi_closed ha ao ae]
      simp
    have h3 := (h.star ha hb (by rwa [out₁_closed ao, zero_vecMul, add_zero])
      (h.bound _ _ (by rwa [be]) fun j => (h.out₂_lt a hb j).le)).2
    rw [h1, h2, be, zero_vecMul, add_zero] at h3
    exact h3.symm
  have h1 := key 0 fun j => by simp
  rw [zero_vecMul, zero_vecMul, add_zero, add_zero] at h1
  rw [key m hm, h1]

/-- Step 3: the word vector and the output of a second word move together like a closed word. -/
private theorem second_eq (h : Moved P Good R α L δ A' P') {a b : Word d n} (ha : Good a)
    (hb : Good b) (h1 : ‖a.e + out₁ a ᵥ* P‖ < R) (he : ‖b.e‖ < 1) :
    δ b + sec α L a b ᵥ* P = δ (shut n b.e) := by
  have h2 := (h.star ha hb h1 (h.bound _ _ he fun j => (h.out₂_lt a hb j).le)).2
  rw [h.push_add he (h.out₂_lt a hb)] at h2
  have h3 := add_right_cancel h2
  rw [push, add_right_comm] at h3
  exact add_right_cancel h3

/-- Step 3: the word vector and the output of a first word move together like a closed word. -/
private theorem first_eq (h : Moved P Good R α L δ A' P') {a : Word d n} (ha : Good a)
    (he : ‖a.e‖ < 1) : δ a + first a (α a) ᵥ* P = δ (shut n a.e) := by
  have h2 := (h.star ha ha (h.bound _ _ he fun j => (h.out₁_lt ha j).le)
    (h.bound _ _ he fun j => (h.out₂_lt a ha j).le)).1
  rw [h.push_add he (h.out₁_lt ha)] at h2
  have h3 := add_right_cancel h2
  rw [push, add_right_comm] at h3
  exact add_right_cancel h3

/-- A good word near `i = z = o = 1` whose output gate is not open at the cell `k`, and which moves
like a closed word. -/
private theorem near_word (h : Moved P Good R α L δ A' P') {e : d → ℝ} (he : ‖e‖ < 1) (k : n) :
    ∃ b : Word d n, Good b ∧ b.e = e ∧ (∀ j, b.i j = 1) ∧ (∀ j, b.x j = 1) ∧ (∀ j, b.f j = 1) ∧
      (b.o k ≠ 0 ∧ b.o k ≠ 1) ∧ (∀ j, j ≠ k → b.o j = 1) ∧ δ b = δ (shut n e) := by
  classical
  have hR : (0 : ℝ) < R := (norm_nonneg _).trans_lt (h.bound 0 0 (by simp) fun j => by simp)
  obtain ⟨ε, hε, h1⟩ := h.near e (fun _ => 1) he
  obtain ⟨t, ht0, ht1, ht⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ |t - 1| < ε := by
    have h2 := min_le_left (ε / 2) (1 / 2)
    have h3 := min_le_right (ε / 2) (1 / 2)
    have h4 : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
    refine ⟨1 - min (ε / 2) (1 / 2), by linarith, by linarith, ?_⟩
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos h4]
    linarith
  obtain ⟨-, hb⟩ := h1 (fun _ => 1) (fun j => if j = k then t else 1) (fun j => by simpa using hε)
    (fun j => by split_ifs <;> [exact ht; simpa using hε])
    (fun j => by split_ifs <;> [exact (abs_of_pos ht0).le.trans ht1.le; simp])
  obtain ⟨b, hbe⟩ : ∃ b : Word d n,
    b = ⟨e, fun _ => 1, fun _ => 1, fun j => if j = k then t else 1, fun _ => 1⟩ := ⟨_, rfl⟩
  rw [← hbe] at hb
  have be : b.e = e := by rw [hbe]
  have bi : ∀ j, b.i j = 1 := fun j => by rw [hbe]
  have bx : ∀ j, b.x j = 1 := fun j => by rw [hbe]
  have bf : ∀ j, b.f j = 1 := fun j => by rw [hbe]
  have bo : ∀ j, b.o j = if j = k then t else 1 := fun j => by rw [hbe]
  refine ⟨b, hb, be, bi, bx, bf, ?_, fun j hj => by rw [bo, ite_eq_right hj], ?_⟩
  · rw [bo, ite_eq_left rfl]
    exact ⟨ht0.ne', ht1.ne⟩
  -- behind a closed word with the content `-1` the content is zero
  obtain ⟨a, hae⟩ : ∃ a : Word d n, a = ⟨0, fun _ => 1, 0, 0, fun _ => -1⟩ := ⟨_, rfl⟩
  have ae : ‖a.e‖ < R := by
    rw [hae]
    simpa using hR
  have ao : a.o = 0 := by rw [hae]
  have ax : ∀ j, a.x j = -1 := fun j => by rw [hae]
  have ha : Good a := by
    rw [hae]
    exact h.closed _ _ _ _ (by simpa using hR) fun _ => one_ne_zero
  have h2 : sec α L a b = 0 := funext fun j => by
    rw [sec, cont₂, h.xi_closed ha ao ae, xi, bi, bx, bf, ax]
    norm_num
  have h3 := h.second_eq ha hb (by rwa [out₁_closed ao, zero_vecMul, add_zero]) (by rwa [be])
  rwa [h2, zero_vecMul, add_zero, be] at h3

/-- Good words with `i = z = 1` and `o ∈ {0, 1}` move like closed words. -/
private theorem ones_eq (h : Moved P Good R α L δ A' P') {w : Word d n} (hw : Good w)
    (he : ‖w.e‖ < 1) (hi : ∀ j, w.i j = 1) (hx : ∀ j, w.x j = 1)
    (ho : ∀ j, w.o j = 0 ∨ w.o j = 1) : δ w = δ (shut n w.e) := by
  have h1 := h.first_eq hw he
  rwa [first_ones hi hx ho, zero_vecMul, add_zero] at h1

/-- Step 5: no argument moves at a closed word. -/
private theorem arg_closed (h : Moved P Good R α L δ A' P') {e : d → ℝ} (he : ‖e‖ < 1) :
    α (shut n e) = 0 := by
  classical
  have hR : (0 : ℝ) < R := (norm_nonneg _).trans_lt (h.bound 0 0 (by simp) fun j => by simp)
  have he' : ‖e‖ < R := by
    have h1 := h.bound e 0 he fun j => by simp
    rwa [zero_vecMul, add_zero] at h1
  -- closed words with any content
  have hc : ∀ x : n → ℝ, Good (⟨0, fun _ => 1, 0, 0, x⟩ : Word d n) := fun x =>
    h.closed _ _ _ _ (by simpa using hR) fun _ => one_ne_zero
  have hce : ∀ x : n → ℝ, ‖(⟨0, fun _ => 1, 0, 0, x⟩ : Word d n).e
      + out₁ (⟨0, fun _ => 1, 0, 0, x⟩ : Word d n) ᵥ* P‖ < R := fun x => by
    rw [out₁_closed rfl, zero_vecMul, add_zero]
    simpa using hR
  have hcx : ∀ (x : n → ℝ) (k : n), xi α (⟨0, fun _ => 1, 0, 0, x⟩ : Word d n) k = 0 := fun x k =>
    h.xi_closed (hc x) rfl (by simpa using hR) k
  funext g k
  cases g with
  | i => exact (h.arg_i_z he' k).1
  | z => exact (h.arg_i_z he' k).2
  | f =>
    obtain ⟨b, hbe⟩ : ∃ b : Word d n,
      b = ⟨e, fun _ => 1, fun j => if j = k then 2 else 0, fun _ => 1, fun _ => 1⟩ := ⟨_, rfl⟩
    have hb : Good b := by
      rw [hbe]
      exact h.ones e _ _ he fun _ => Or.inr rfl
    have be : b.e = e := by rw [hbe]
    have bi : ∀ j, b.i j = 1 := fun j => by rw [hbe]
    have bx : ∀ j, b.x j = 1 := fun j => by rw [hbe]
    have bf : ∀ j, b.f j = if j = k then 2 else 0 := fun j => by rw [hbe]
    have bo : ∀ j, b.o j = 1 := fun j => by rw [hbe]
    have h1 := h.ones_eq hb (by rwa [be]) bi bx fun j => Or.inr (bo j)
    have h2 := h.second_eq (hc fun _ => 1) hb (hce _) (by rwa [be])
    have h3 := add_eq_left.1 (h2.trans h1.symm)
    have h4 := h.eq_at_cell (h3.trans (zero_vecMul P).symm) k fun j hj => by
      rw [sec_ones _ bi bx bo, bf, ite_eq_right hj]
      simp
    rw [sec_ones _ bi bx bo, hcx, bf, ite_eq_left rfl, back_closed rfl,
      h.det b (shut n e) be (h1.trans (by rw [be]))] at h4
    have h5 := (mul_eq_zero.1 h4).resolve_left (Still.slope_ne _)
    simp only [mul_one, mul_zero, add_zero] at h5
    exact (mul_eq_zero.1 h5).resolve_left (by norm_num)
  | o =>
    obtain ⟨b, hb, be, bi, bx, bf, ⟨bo, bo'⟩, boj, hδ⟩ := h.near_word he k
    have h2 := h.second_eq (hc fun _ => 0) hb (hce _) (by rwa [be])
    rw [be] at h2
    have h3 := add_eq_left.1 (h2.trans hδ.symm)
    have h6 : ∀ j, sec α L (⟨0, fun _ => 1, 0, 0, fun _ => 0⟩ : Word d n) b j
        = b.o j * (1 - b.o j) * Real.tanh 1 * α b .o j := fun j => by
      rw [sec, cont₂, hcx, xi, bi, bx, bf, back_closed rfl, back_closed rfl, back_closed rfl,
        back_closed rfl, mul_zero, zero_add]
      ring
    have h4 := h.eq_at_cell (h3.trans (zero_vecMul P).symm) k fun j hj => by
      rw [h6, boj j hj]
      simp
    rw [h6, h.det b (shut n e) be hδ] at h4
    exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (mul_ne_zero bo (sub_ne_zero.2 bo'.symm))
      (tanh_pos_lstm one_pos).ne')

/-- Step 6: no gate reads back the outputs. -/
private theorem read_zero (h : Moved P Good R α L δ A' P') (g : Gate) : L g = 0 := by
  classical
  have h0 : ‖(0 : d → ℝ)‖ < 1 := by simp
  have hR : (0 : ℝ) < R := (norm_nonneg _).trans_lt (h.bound 0 0 h0 fun j => by simp)
  refine Matrix.ext fun l k => ?_
  have ht := (tanh_pos_lstm one_pos).ne'
  -- a first word whose only output is at the cell `l`
  obtain ⟨a, hae⟩ : ∃ a : Word d n,
    a = ⟨0, fun _ => 1, 0, fun j => if j = l then 1 else 0, fun _ => 1⟩ := ⟨_, rfl⟩
  have ha : Good a := by
    rw [hae]
    exact h.ones 0 _ _ h0 fun j => by
      by_cases hj : j = l
      · exact Or.inr (ite_eq_left hj)
      · exact Or.inl (ite_eq_right hj)
  have ae : ‖a.e‖ < 1 := by
    rw [hae]
    exact h0
  have ax : ∀ j, a.x j = 1 := fun j => by rw [hae]
  have a1 : ‖a.e + out₁ a ᵥ* P‖ < R := h.bound _ _ ae fun j => (h.out₁_lt ha j).le
  have axi : ∀ j, xi α a j = 0 := fun j => by
    rw [xi, hae]
    simp
  have aback : ∀ g j, back L a g j = Real.tanh 1 * L g l j := by
    intro g j
    simp only [back, out₁, vecMul, dotProduct]
    rw [Finset.sum_eq_single l (fun j _ hj => by rw [hae]; simp [hj])
      (fun hk => absurd (Finset.mem_univ l) hk), hae]
    simp
  -- it is enough that the gate `g` of the cell `k` stands still behind this word
  have hfin : ∀ g, back L a g k = 0 → L g l k = 0 := fun g hg => by
    rw [aback] at hg
    exact (mul_eq_zero.1 hg).resolve_left ht
  -- the input gate and the new content
  have hiz : back L a .i k = 0 ∧ back L a .z k = 0 := by
    obtain ⟨ε, hε, h1⟩ := h.near 0 0 h0
    refine eq_zero_of_vary (x := 1) (i := 1) one_ne_zero hε fun i' hi' => ?_
    obtain ⟨n1, hb⟩ := h1 (fun j => if j = k then i' else 1) (fun _ => 1)
      (fun j => by split_ifs <;> [exact hi'; simpa using hε]) (fun j => by simpa using hε)
      fun j => by simp
    refine ⟨by simpa using n1 k, ?_⟩
    obtain ⟨b, hbe⟩ : ∃ b : Word d n,
      b = ⟨0, fun j => if j = k then i' else 1, 0, fun _ => 1, fun _ => 1⟩ := ⟨_, rfl⟩
    rw [← hbe] at hb
    have be : ‖b.e‖ < 1 := by
      rw [hbe]
      exact h0
    have bi : ∀ j, b.i j = if j = k then i' else 1 := fun j => by rw [hbe]
    have bx : ∀ j, b.x j = 1 := fun j => by rw [hbe]
    have bf : ∀ j, b.f j = 0 := fun j => by rw [hbe]; rfl
    have bo : ∀ j, b.o j = 1 := fun j => by rw [hbe]
    have h2 := h.second_eq ha hb a1 be
    have h3 := h.second_eq (h.good_shut (e := (0 : d → ℝ)) (by simpa using hR)) hb (by
      rw [out₁_closed rfl, zero_vecMul, add_zero]
      show ‖(0 : d → ℝ)‖ < R
      simpa using hR) be
    have h4 := add_left_cancel (h2.trans h3.symm)
    have h5 : ∀ (a₁ : Word d n) j, sec α L a₁ b j = (1 - Real.tanh 1 ^ 2) * (xi α b j
        + (1 - b.i j) * 1 * back L a₁ .i j + (b.i j - 1 ^ 2 / b.i j) * back L a₁ .z j) := by
      intro a₁ j
      rw [sec, cont₂, bf, bo, bx, zero_mul, zero_add]
      ring
    have h6 := h.eq_at_cell h4 k fun j hj => by
      rw [h5, h5, bi, ite_eq_right hj]
      ring
    have h8 : ∀ g j, back L (shut n (0 : d → ℝ)) g j = 0 := fun g j => back_closed rfl g j
    rw [h5, h5, h8, h8, bi, ite_eq_left rfl] at h6
    have h7 := mul_left_cancel₀ (Still.slope_ne _) h6
    norm_num at h7 ⊢
    linarith
  cases g with
  | i => exact hfin _ hiz.1
  | z => exact hfin _ hiz.2
  | f =>
    refine hfin _ ?_
    obtain ⟨b, hbe⟩ : ∃ b : Word d n,
      b = ⟨0, fun _ => 1, fun j => if j = k then 2 else 0, fun _ => 1, fun _ => 1⟩ := ⟨_, rfl⟩
    have hb : Good b := by
      rw [hbe]
      exact h.ones 0 _ _ h0 fun _ => Or.inr rfl
    have be : ‖b.e‖ < 1 := by
      rw [hbe]
      exact h0
    have bi : ∀ j, b.i j = 1 := fun j => by rw [hbe]
    have bx : ∀ j, b.x j = 1 := fun j => by rw [hbe]
    have bf : ∀ j, b.f j = if j = k then 2 else 0 := fun j => by rw [hbe]
    have bo : ∀ j, b.o j = 1 := fun j => by rw [hbe]
    have h1 := h.ones_eq hb be bi bx fun j => Or.inr (bo j)
    have h3 := add_eq_left.1 ((h.second_eq ha hb a1 be).trans h1.symm)
    have h4 := h.eq_at_cell (h3.trans (zero_vecMul P).symm) k fun j hj => by
      rw [sec_ones _ bi bx bo, bf, ite_eq_right hj]
      simp
    rw [sec_ones _ bi bx bo, axi, bf, ite_eq_left rfl, ax, h.det b (shut n b.e) rfl h1,
      h.arg_closed be] at h4
    have h5 := (mul_eq_zero.1 h4).resolve_left (Still.slope_ne _)
    simp only [Pi.zero_apply, zero_add, mul_one, mul_zero, add_zero] at h5
    exact (mul_eq_zero.1 h5).resolve_left (by norm_num)
  | o =>
    refine hfin _ ?_
    obtain ⟨b, hb, be, bi, bx, bf, ⟨bo, bo'⟩, boj, hδ⟩ := h.near_word h0 k
    have h3 := h.second_eq ha hb a1 (by rwa [be])
    rw [be] at h3
    have h3 := add_eq_left.1 (h3.trans hδ.symm)
    have h6 : ∀ j, sec α L a b j = b.o j * (1 - b.o j) * Real.tanh (1 + 1) * back L a .o j :=
      fun j => by
        rw [sec, cont₂, axi, xi, bi, bx, bf, ax, one_mul, h.det b (shut n 0) be hδ,
          h.arg_closed h0]
        simp only [Pi.zero_apply]
        ring
    have h4 := h.eq_at_cell (h3.trans (zero_vecMul P).symm) k fun j hj => by
      rw [h6, boj j hj]
      simp
    rw [h6] at h4
    exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (mul_ne_zero bo (sub_ne_zero.2 bo'.symm))
      (tanh_pos_lstm (by norm_num)).ne')

/-- A matrix that takes all small rows to zero is zero. -/
private theorem eq_zero_of_small {l m : Type} [Fintype l] {M : Matrix l m ℝ}
    (h : ∀ᶠ x in 𝓝 (0 : l → ℝ), x ᵥ* M = 0) : M = 0 := by
  classical
  refine Matrix.ext fun i j => ?_
  have h1 : Tendsto (fun s : ℝ => s • (Pi.single i 1 : l → ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Continuous fun s : ℝ => s • (Pi.single i 1 : l → ℝ) :=
      continuous_id.smul continuous_const
    have h3 := h2.tendsto 0
    rw [zero_smul] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs, hs0⟩ := ((h1.eventually h).and self_mem_nhdsWithin).exists
  rw [smul_vecMul, single_one_vecMul] at hs
  exact (mul_eq_zero.1 (congrFun hs j)).resolve_left (ne_of_gt hs0)

/-- Steps 3 and 7: near zero, a row `e` of the hidden state moves by `e Z' + a'`, with
`P Z' = P'`. -/
private theorem push_affine [DecidableEq d] (h : Moved P Good R α L δ A' P') {Q : Matrix d n ℝ}
    (hQ : Q * P = 1) : P' = P * (Q * P') ∧
      ∀ᶠ e in 𝓝 (0 : d → ℝ), push δ A' e = e ᵥ* (Q * P') + push δ A' 0 := by
  -- the rows with small entries
  have hs : ∀ {l m : Type} [Fintype l] [Fintype m] (M : Matrix l m ℝ),
      ∀ᶠ x in 𝓝 (0 : l → ℝ), ∀ j, |(x ᵥ* M) j| < 1 := by
    intro l m _ _ M
    refine eventually_all.2 fun j => ?_
    have h1 : Continuous fun x : l → ℝ => |(x ᵥ* M) j| :=
      ((continuous_apply j).comp (continuous_id.matrix_vecMul continuous_const)).abs
    refine h1.continuousAt.eventually_lt continuousAt_const ?_
    rw [zero_vecMul]
    simp
  have h1 : ∀ᶠ e in 𝓝 (0 : d → ℝ), push δ A' e = e ᵥ* (Q * P') + push δ A' 0 := by
    filter_upwards [hs Q] with e he
    have h2 := h.push_add (e := 0) (by simp) he
    rw [vecMul_vecMul, hQ, vecMul_one, zero_add, vecMul_vecMul] at h2
    rw [h2, add_comm]
  refine ⟨?_, h1⟩
  have h2 : Tendsto (fun m : n → ℝ => m ᵥ* P) (𝓝 0) (𝓝 0) := by
    have h3 : Continuous fun m : n → ℝ => m ᵥ* P := continuous_id.matrix_vecMul continuous_const
    simpa using h3.tendsto 0
  have h3 : P' - P * (Q * P') = 0 := by
    classical
    refine eq_zero_of_small ?_
    filter_upwards [h2.eventually h1, hs (1 : Matrix n n ℝ)] with m hm hm'
    rw [vecMul_one] at hm'
    have h4 := h.push_add (e := 0) (by simp) hm'
    rw [zero_add, hm, add_comm] at h4
    rw [vecMul_sub, ← vecMul_vecMul, sub_eq_zero]
    exact (add_left_cancel h4).symm
  exact sub_eq_zero.1 h3

end Moved

end Rows

section Affine

variable {d n : Type} [Fintype d] [Fintype n]

/-! ### Affine motions of the word vectors and of the normalized word vectors -/

omit [Fintype d] in
/-- The multiples `s x` tend to zero with `s`. -/
private theorem tendsto_ray (x : d → ℝ) : Tendsto (fun s : ℝ => s • x) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Continuous fun s : ℝ => s • x := continuous_id.smul continuous_const
  have h2 := h1.tendsto 0
  simp only [zero_smul] at h2
  exact h2.mono_left nhdsWithin_le_nhds

/-- The derivative of an RMSNorm of one row. -/
private theorem fderiv_rmsRow {ε : ℝ} (hε : 0 < ε) (x u : d → ℝ) :
    fderiv ℝ (rowMap (.rms ε)) x u = (Real.sqrt ((x ⬝ᵥ x) / (Fintype.card d : ℝ) + ε))⁻¹ •
      (u - (((x ⬝ᵥ x) / (Fintype.card d : ℝ) + ε)⁻¹ * ((x ⬝ᵥ u) / (Fintype.card d : ℝ))) • x) := by
  have h1 : HasDerivAt (fun s : ℝ => x + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have h2 := (differentiableAt_rowMap (χ := .rms ε) hε x).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) h1 (by simp)
  have h3 := hasDerivAt_rmsRow hε (v := fun s : ℝ => x + s • u) (s := 0)
    fun l => hasDerivAt_pi.1 h1 l
  funext l
  have h4 := (hasDerivAt_pi.1 h2 l).unique (h3 l)
  rw [h4]
  simp only [zero_smul, add_zero, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

/-- **Step 4:** if near `e = 0` the normalized word vectors move by an affine map when the word
vectors do so, then the affine maps are the same, the matrix passes the normalization, and under
RMSNorm no row is added. -/
private theorem eq_of_affine [DecidableEq d] {χ : Normalization} (hχ : χ.Pos) {Y Z : Matrix d d ℝ}
    {y a : d → ℝ} (h : ∀ᶠ e in 𝓝 (0 : d → ℝ),
      fderiv ℝ (rowMap χ) e (e ᵥ* Y + y) = rowMap χ e ᵥ* Z + a) :
    Z ∈ χ.lie d ∧ Y = Z ∧ y = a ∧ (χ ≠ .none → a = 0) := by
  cases χ with
  | none =>
    have h1 : ∀ᶠ e in 𝓝 (0 : d → ℝ), e ᵥ* Y + y = e ᵥ* Z + a := by
      filter_upwards [h] with e he
      have h2 : (rowMap .none : (d → ℝ) → d → ℝ) = fun x => x := rfl
      rw [h2, fderiv_fun_id] at he
      exact he
    have h2 := h1.self_of_nhds
    rw [zero_vecMul, zero_vecMul, zero_add, zero_add] at h2
    have h3 : Y - Z = 0 := Moved.eq_zero_of_small (by
      filter_upwards [h1] with e he
      rw [h2] at he
      rw [vecMul_sub, add_right_cancel he, sub_self])
    exact ⟨Submodule.mem_top, sub_eq_zero.1 h3, h2, fun hne => absurd rfl hne⟩
  | rms ε =>
    have hε : 0 < ε := hχ
    let c : ℝ := Fintype.card d
    let M : (d → ℝ) → ℝ := fun e => (e ⬝ᵥ e) / c + ε
    have hc : 0 ≤ c := Nat.cast_nonneg _
    have hsq : ∀ e : d → ℝ, 0 ≤ e ⬝ᵥ e := fun e => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hM : ∀ e, 0 < M e := fun e => add_pos_of_nonneg_of_pos (div_nonneg (hsq e) hc) hε
    -- the equation times the root
    have h1 : ∀ᶠ e in 𝓝 (0 : d → ℝ), e ᵥ* Y + y - ((M e)⁻¹ * ((e ⬝ᵥ (e ᵥ* Y + y)) / c)) • e
        = e ᵥ* Z + Real.sqrt (M e) • a := by
      filter_upwards [h] with e he
      have hs : Real.sqrt (M e) ≠ 0 := (Real.sqrt_pos.2 (hM e)).ne'
      have h2 : rowMap (.rms ε) e = (Real.sqrt (M e))⁻¹ • e := rfl
      rw [fderiv_rmsRow hε, h2, smul_vecMul] at he
      have h3 := congrArg (fun x => Real.sqrt (M e) • x) he
      simp only [smul_add, smul_smul] at h3
      rw [mul_inv_cancel₀ hs, one_smul, one_smul] at h3
      exact h3
    have hneg : Tendsto (fun e : d → ℝ => -e) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := d → ℝ)).tendsto 0
    have hhalf : Tendsto (fun e : d → ℝ => (1 / 2 : ℝ) • e) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_smul (T := d → ℝ) (1 / 2 : ℝ)).tendsto 0
    have hMn : ∀ e, M (-e) = M e := fun e => by
      simp only [M, neg_dotProduct, dotProduct_neg, neg_neg]
    -- the even and the odd part
    have h2 : ∀ᶠ e in 𝓝 (0 : d → ℝ), (y - ((M e)⁻¹ * ((e ⬝ᵥ y) / c)) • e = Real.sqrt (M e) • a) ∧
        M e • (e ᵥ* Y - e ᵥ* Z) = ((e ⬝ᵥ (e ᵥ* Y)) / c) • e := by
      filter_upwards [h1, hneg.eventually h1] with e he he'
      rw [hMn] at he'
      constructor
      · funext l
        have e1 := congrFun he l
        have e2 := congrFun he' l
        simp only [neg_vecMul, dotProduct_add, neg_dotProduct, dotProduct_neg, neg_neg,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at e1 e2 ⊢
        linear_combination (1 / 2) * e1 + (1 / 2) * e2
      · funext l
        have e1 := congrFun he l
        have e2 := congrFun he' l
        have e3 := mul_inv_cancel₀ (hM e).ne'
        simp only [neg_vecMul, dotProduct_add, neg_dotProduct, dotProduct_neg, neg_neg,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at e1 e2 ⊢
        linear_combination (M e / 2) * e1 - (M e / 2) * e2
          + ((e ⬝ᵥ e ᵥ* Y) / c * e l) * e3
    -- no row is added
    have hy : y = 0 := by
      by_contra hne
      have hy2 : 0 < y ⬝ᵥ y := lt_of_le_of_ne (hsq y) fun h0 =>
        hne (dotProduct_self_eq_zero.1 h0.symm)
      have hc' : 0 < c := by
        rcases isEmpty_or_nonempty d with hd | hd
        · exact absurd (Subsingleton.elim _ _) hne
        · exact Nat.cast_pos.2 Fintype.card_pos
      have h0 := h2.self_of_nhds.1
      have hM0 : M 0 = ε := by simp [M]
      rw [hM0, smul_zero, sub_zero] at h0
      have hray : Tendsto (fun s : ℝ => s • y) (𝓝[>] 0) (𝓝 0) := tendsto_ray y
      obtain ⟨s, hs, hs0⟩ := ((hray.eventually h2).and self_mem_nhdsWithin).exists
      have hs0' : 0 < s := hs0
      have h4 := congrArg (fun x => x ⬝ᵥ y) hs.1
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul] at h4
      have h5 : y ⬝ᵥ y = Real.sqrt ε * (a ⬝ᵥ y) := by
        conv_lhs => rw [h0]
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        conv_rhs => rw [h0]
        rw [dotProduct_smul, smul_eq_mul]
      have h6 : Real.sqrt ε ≤ Real.sqrt (M (s • y)) := Real.sqrt_le_sqrt
        (le_add_of_nonneg_left (div_nonneg (hsq _) hc))
      have h7 : 0 < a ⬝ᵥ y := by
        by_contra h8
        have := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg ε) (not_lt.1 h8)
        linarith
      have h8 := mul_le_mul_of_nonneg_right h6 h7.le
      have h9 : 0 < (M (s • y))⁻¹ * (s * (y ⬝ᵥ y) / c) * (s * (y ⬝ᵥ y)) := by
        have := inv_pos.2 (hM (s • y))
        positivity
      linarith
    have ha : a = 0 := by
      have h0 := h2.self_of_nhds.1
      have hM0 : M 0 = ε := by simp [M]
      rw [hM0, smul_zero, sub_zero, hy] at h0
      exact (smul_eq_zero.1 h0.symm).resolve_left (Real.sqrt_pos.2 hε).ne'
    -- the matrices
    have h3 : ∀ᶠ e in 𝓝 (0 : d → ℝ), e ᵥ* Y - e ᵥ* Z = 0 ∧ e ⬝ᵥ (e ᵥ* Y) = 0 := by
      filter_upwards [h2, hhalf.eventually h2] with e he he'
      have h4 : e ᵥ* Y - e ᵥ* Z = 0 := by
        funext l
        have e1 := congrFun he.2 l
        have e2 := congrFun he'.2 l
        simp only [M, smul_vecMul, dotProduct_smul, smul_dotProduct, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply] at e1 e2 ⊢
        have e3 : (3 * ε) * ((e ᵥ* Y) l - (e ᵥ* Z) l) = 0 := by
          linear_combination 8 * e2 - e1
        exact (mul_eq_zero.1 e3).resolve_left (by positivity)
      refine ⟨h4, ?_⟩
      by_cases hd : e = 0
      · rw [hd, zero_dotProduct]
      · have h5 := he.2
        rw [h4, smul_zero] at h5
        have h6 := (smul_eq_zero.1 h5.symm).resolve_right hd
        rcases div_eq_zero_iff.1 h6 with h7 | h7
        · exact h7
        · have h8 : IsEmpty d := Fintype.card_eq_zero_iff.1 (Nat.cast_eq_zero.1 h7)
          exact absurd (Subsingleton.elim _ _) hd
    have h4 : Y - Z = 0 := Moved.eq_zero_of_small (by
      filter_upwards [h3] with e he
      rw [vecMul_sub, he.1])
    have h5 : Y = Z := sub_eq_zero.1 h4
    refine ⟨?_, h5, by rw [hy, ha], fun _ => ha⟩
    rw [← h5]
    show Y ∈ Skips.antisymmetric d
    refine mem_antisymmetric_of_forall fun x => ?_
    have hray : Tendsto (fun s : ℝ => s • x) (𝓝[>] 0) (𝓝 0) := tendsto_ray x
    obtain ⟨s, hs, hs0⟩ := ((hray.eventually h3).and self_mem_nhdsWithin).exists
    have hs0' : s ≠ 0 := ne_of_gt hs0
    have h6 := hs.2
    rw [smul_vecMul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h6
    rw [dotProduct_comm]
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left hs0')).resolve_left hs0'

omit [Fintype n] in
/-- **The weights of the gates,** if no argument moves at the word vectors near `0`: they follow an
affine map `v ↦ v Z + a` of the normalized word vectors, which the columns of the forget gates
determine. -/
private theorem weights_of_still [DecidableEq d] {χ : Normalization} (hχ : χ.Pos)
    {W W' : Matrix d (Gate × n) ℝ} {b' : Gate × n → ℝ} {ι : d → n} {A : Matrix d d ℝ}
    (hA : A = Matrix.of fun l k => W l (Gate.f, ι k)) (hdet : A.det ≠ 0) {δ : (d → ℝ) → d → ℝ}
    {Z : Matrix d d ℝ} {a : d → ℝ} (hZ : Z = -((Matrix.of fun l k => W' l (Gate.f, ι k)) * A⁻¹))
    (ha : a = -((fun k => b' (Gate.f, ι k)) ᵥ* A⁻¹))
    (h : ∀ᶠ e in 𝓝 (0 : d → ℝ), ∀ i,
      (fderiv ℝ (rowMap χ) e (δ e) ᵥ* W + rowMap χ e ᵥ* W') i + b' i = 0) :
    W' = -(Z * W) ∧ b' = -(a ᵥ* W) ∧
      ∀ᶠ e in 𝓝 (0 : d → ℝ), fderiv ℝ (rowMap χ) e (δ e) = rowMap χ e ᵥ* Z + a := by
  have hAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
  -- the motion of the normalized word vector
  have h1 : ∀ᶠ e in 𝓝 (0 : d → ℝ), fderiv ℝ (rowMap χ) e (δ e) = rowMap χ e ᵥ* Z + a := by
    filter_upwards [h] with e he
    have h6 : fderiv ℝ (rowMap χ) e (δ e) ᵥ* A
        = -(rowMap χ e ᵥ* (Matrix.of fun l k => W' l (Gate.f, ι k))
          + fun k => b' (Gate.f, ι k)) := by
      funext k
      have h7 := he (Gate.f, ι k)
      have h8 : (fderiv ℝ (rowMap χ) e (δ e) ᵥ* A) k
          = (fderiv ℝ (rowMap χ) e (δ e) ᵥ* W) (Gate.f, ι k) := by rw [hA]; rfl
      have h9 : (rowMap χ e ᵥ* (Matrix.of fun l k => W' l (Gate.f, ι k))) k
          = (rowMap χ e ᵥ* W') (Gate.f, ι k) := rfl
      rw [Pi.add_apply] at h7
      rw [Pi.neg_apply, Pi.add_apply, h8, h9]
      linarith
    have h8 := congrArg (· ᵥ* A⁻¹) h6
    simp only [vecMul_vecMul, hAi, vecMul_one, neg_vecMul, add_vecMul] at h8
    rw [h8, hZ, ha, vecMul_neg, neg_add]
  -- an affine function of the normalized word vector vanishes near `0`, hence everywhere
  have h2 : ∀ (v : d → ℝ) (i : Gate × n), (v ᵥ* (Z * W + W')) i + (a ᵥ* W + b') i = 0 := by
    intro v i
    let g : Matrix Unit d ℝ → ℝ := fun M => (M () ᵥ* (Z * W + W')) i + (a ᵥ* W + b') i
    have hg : AnalyticOnNhd ℝ g Set.univ := fun M _ =>
      (Finset.analyticAt_fun_sum _ fun l _ => (analyticAt_entry analyticAt_id () l).mul
        analyticAt_const).fun_add analyticAt_const
    refine eq_zero_of_comp_map (T := Unit) hχ hg (fun M => ?_) (Matrix.of fun _ => v)
    refine (hg.comp (Normalization.analyticOnNhd_map hχ)
      (Set.mapsTo_univ _ _)).eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ (0 : Matrix Unit d ℝ)) ?_ (Set.mem_univ M)
    have h3 : Tendsto (fun M : Matrix Unit d ℝ => M ()) (𝓝 0) (𝓝 0) :=
      (continuous_apply ()).tendsto (0 : Matrix Unit d ℝ)
    filter_upwards [h3.eventually h, h3.eventually h1] with M hM hM'
    show ((χ.map M) () ᵥ* (Z * W + W')) i + (a ᵥ* W + b') i = 0
    have h4 := hM i
    rw [hM', add_vecMul, vecMul_vecMul] at h4
    rw [map_eq_rowMap, vecMul_add]
    simp only [Pi.add_apply] at h4 ⊢
    linarith
  have h3 : ∀ i, (a ᵥ* W + b') i = 0 := fun i => by
    have h4 := h2 0 i
    rwa [zero_vecMul, Pi.zero_apply, zero_add] at h4
  refine ⟨Matrix.ext fun l i => ?_, funext fun i => ?_, h1⟩
  · have h4 := h2 (Pi.single l 1) i
    rw [h3, add_zero, single_one_vecMul] at h4
    have h5 : (Z * W) l i + W' l i = 0 := h4
    show W' l i = -(Z * W) l i
    linarith
  · have h4 := h3 i
    rw [Pi.add_apply] at h4
    show b' i = -(a ᵥ* W) i
    linarith

end Affine

section Skip

variable {d n ρ : Type} [Fintype d] [Fintype n] [Fintype ρ]

/-! ### Words at which the first row of the hidden state determines the motion of the word vector -/

/-- **A word that is seen through the skip:** the motion of the row `e + m P` behind the layer
determines the motion of the word vector. -/
private def Seen (χ : Normalization) (W : Matrix d (Gate × n) ℝ) (P : Matrix n d ℝ)
    (w : Word d n) : Prop :=
  ∀ u : d → ℝ, u + first w (fun g j => (fderiv ℝ (rowMap χ) w.e u ᵥ* W) (g, j)) ᵥ* P = 0 → u = 0

/-- The words that are used: no number `i` vanishes, the numbers `o` lie in `[-1, 1]`, the word
vector has norm less than `R`, and they are seen. -/
private structure Fine (χ : Normalization) (W : Matrix d (Gate × n) ℝ) (P : Matrix n d ℝ) (R : ℝ)
    (w : Word d n) : Prop where
  i_ne : ∀ j, w.i j ≠ 0
  o_le : ∀ j, |w.o j| ≤ 1
  e_lt : ‖w.e‖ < R
  seen : Seen χ W P w

/-- A word whose output stands still is seen. -/
private theorem seen_of_first {χ : Normalization} {W : Matrix d (Gate × n) ℝ} {P : Matrix n d ℝ}
    {w : Word d n} (h : ∀ β, first w β = 0) : Seen χ W P w := by
  intro u hu
  rwa [h, zero_vecMul, add_zero] at hu

/-- **Words near `i = z = o = 1` are seen.** -/
private theorem exists_seen [DecidableEq d] (χ : Normalization) (W : Matrix d (Gate × n) ℝ)
    (P : Matrix n d ℝ) (e : d → ℝ) (f : n → ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ i o : n → ℝ,
      (∀ j, |i j - 1| < ε) → (∀ j, |o j - 1| < ε) →
        (∀ j, i j ≠ 0) ∧ Seen χ W P ⟨e, i, f, o, fun _ => 1⟩ := by
  -- the matrix of the derivative of the normalization
  let J : Matrix d d ℝ := LinearMap.toMatrix' (fderiv ℝ (rowMap χ) e).toLinearMap |>.transpose
  have hJ : ∀ u, u ᵥ* J = fderiv ℝ (rowMap χ) e u := fun u => by
    rw [vecMul_transpose, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  let N : (n → ℝ) × (n → ℝ) → Matrix d d ℝ := fun q => 1 + J * visMat W P q.2 (fun _ => 1) q.1
  -- a word is seen if the matrix is invertible
  have h1 : ∀ i o : n → ℝ, (N (i, o)).det ≠ 0 → Seen χ W P ⟨e, i, f, o, fun _ => 1⟩ := by
    intro i o h u hu
    refine Matrix.eq_zero_of_vecMul_eq_zero h ?_
    rw [← hu]
    show u ᵥ* (1 + J * visMat W P o (fun _ => 1) i) = _
    rw [vecMul_add, vecMul_one, ← vecMul_vecMul, hJ]
    refine congrArg (u + ·) (funext fun m => ?_)
    generalize fderiv ℝ (rowMap χ) e u = u'
    simp only [vecMul, dotProduct, visMat, first, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul,
      mul_add, add_mul, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_) <;>
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  -- at `i = o = 1` it is the identity
  have h2 : N (fun _ => 1, fun _ => 1) = 1 := by
    have h3 : visMat W P (fun _ => 1) (fun _ => 1) (fun _ => 1) = 0 := by
      refine Matrix.ext fun l m => Finset.sum_eq_zero fun j _ => ?_
      norm_num
    show 1 + J * visMat W P (fun _ => 1) (fun _ => 1) (fun _ => 1) = 1
    rw [h3, Matrix.mul_zero, add_zero]
  have h3 : ContinuousAt N (fun _ => 1, fun _ => 1) := by
    have h4 : Continuous fun M : Matrix d d ℝ => 1 + J * M :=
      continuous_const.add (continuous_const.matrix_mul continuous_id)
    refine h4.continuousAt.comp (f := fun q : (n → ℝ) × (n → ℝ) =>
      visMat W P q.2 (fun _ => 1) q.1) ?_
    refine continuousAt_pi.2 fun l => continuousAt_pi.2 fun m => tendsto_finsetSum _ fun j _ => ?_
    have hi : ContinuousAt (fun q : (n → ℝ) × (n → ℝ) => q.1 j) (fun _ => 1, fun _ => 1) :=
      ((continuous_apply j).comp continuous_fst).continuousAt
    have ho : ContinuousAt (fun q : (n → ℝ) × (n → ℝ) => q.2 j) (fun _ => 1, fun _ => 1) :=
      ((continuous_apply j).comp continuous_snd).continuousAt
    exact ((((ho.mul (continuousAt_const.sub ho)).mul continuousAt_const).mul
      continuousAt_const).add ((ho.mul continuousAt_const).mul
        ((((continuousAt_const.sub hi).mul continuousAt_const).mul continuousAt_const).add
          ((hi.sub (continuousAt_const.div hi one_ne_zero)).mul continuousAt_const)))).mul
            continuousAt_const
  have h4 : ∀ᶠ q in 𝓝 ((fun _ => 1, fun _ => 1) : (n → ℝ) × (n → ℝ)), (N q).det ≠ 0 := by
    refine ContinuousAt.eventually_ne
      ((Continuous.matrix_det continuous_id).continuousAt.comp h3) ?_
    show (N (fun _ => 1, fun _ => 1)).det ≠ 0
    rw [h2, Matrix.det_one]
    exact one_ne_zero
  have h5 : ∀ᶠ q in 𝓝 ((fun _ => 1, fun _ => 1) : (n → ℝ) × (n → ℝ)), ∀ j, q.1 j ≠ 0 :=
    eventually_all.2 fun j =>
      ((continuous_apply j).comp continuous_fst).continuousAt.eventually_ne one_ne_zero
  obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff.1 (h4.and h5)
  refine ⟨ε, hε, fun i o hi ho => ?_⟩
  have h7 := @h6 (i, o) (by
    rw [Prod.dist_eq]
    exact max_lt ((dist_pi_lt_iff hε).2 fun j => by rw [Real.dist_eq]; exact hi j)
      ((dist_pi_lt_iff hε).2 fun j => by rw [Real.dist_eq]; exact ho j))
  exact ⟨h7.2, h1 i o h7.1⟩

/-! ### The equation of a flat direction on two words, with independent numbers -/

/-- **The motion of the output of the network on two tokens,** times `μ`, if the first layer has a
skip whose value is the identity, as a function of `μ`, of the hidden state and of the numbers. -/
private noncomputable def skipStep (p : Slot (Peep × n → ℝ)) (write : Slot (Matrix n d ℝ))
    (skip : Slot (Matrix d d ℝ)) (r : Rest (Fin 2) d) (W : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) (P : Matrix n d ℝ) (χ : Normalization)
    (x : ℝ × Matrix (Fin 2) d ℝ × (Fin 2 × (Gate × n) → ℝ)) :
    (Matrix (Fin 2) d ℝ × Dir ρ p write skip r) →ₗ[ℝ] r.Y where
  toFun y := fderiv ℝ r.B (x.2.1 + lstmM x.2.2 * P)
      (lstmMove p W K (χ.map x.2.1) x.2.2 (fderiv ℝ χ.map x.2.1 y.1, y.2.1.1) * P
        + x.1 • (y.1 + x.2.1 * skip.lin y.2.1.2.2 + lstmM x.2.2 * write.lin y.2.1.2.1))
    + x.1 • r.R (x.2.1 + lstmM x.2.2 * P) y.2.2
  map_add' y y' := by
    have h1 : (fderiv ℝ χ.map x.2.1 (y + y').1, (y + y').2.1.1)
        = (fderiv ℝ χ.map x.2.1 y.1, y.2.1.1) + (fderiv ℝ χ.map x.2.1 y'.1, y'.2.1.1) :=
      Prod.ext (map_add _ _ _) rfl
    have h2 : write.lin (y + y').2.1.2.1 = write.lin y.2.1.2.1 + write.lin y'.2.1.2.1 :=
      map_add _ _ _
    have h3 : r.R (x.2.1 + lstmM x.2.2 * P) (y + y').2.2
        = r.R (x.2.1 + lstmM x.2.2 * P) y.2.2 + r.R (x.2.1 + lstmM x.2.2 * P) y'.2.2 :=
      map_add _ _ _
    have h4 : skip.lin (y + y').2.1.2.2 = skip.lin y.2.1.2.2 + skip.lin y'.2.1.2.2 :=
      map_add _ _ _
    have h5 : (y + y').1 = y.1 + y'.1 := rfl
    have h6 : ∀ (a a' b b' c c' : Matrix (Fin 2) d ℝ),
        a + a' + (b + b') + (c + c') = a + b + c + (a' + b' + c') := fun _ _ _ _ _ _ => by abel
    rw [h1, h2, h3, h4, h5, map_add (lstmMove p W K (χ.map x.2.1) x.2.2), Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, h6, smul_add x.1 (y.1 + _ + _), smul_add x.1 (r.R _ _),
      add_add_add_comm, map_add, add_add_add_comm]
  map_smul' a y := by
    have h1 : (fderiv ℝ χ.map x.2.1 (a • y).1, (a • y).2.1.1)
        = a • (fderiv ℝ χ.map x.2.1 y.1, y.2.1.1) := Prod.ext (map_smul _ _ _) rfl
    have h2 : write.lin (a • y).2.1.2.1 = a • write.lin y.2.1.2.1 := map_smul _ _ _
    have h3 : r.R (x.2.1 + lstmM x.2.2 * P) (a • y).2.2
        = a • r.R (x.2.1 + lstmM x.2.2 * P) y.2.2 := map_smul _ _ _
    have h4 : skip.lin (a • y).2.1.2.2 = a • skip.lin y.2.1.2.2 := map_smul _ _ _
    have h5 : (a • y).1 = a • y.1 := rfl
    rw [h1, h2, h3, h4, h5, map_smul (lstmMove p W K (χ.map x.2.1) x.2.2), Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, ← smul_add, ← smul_add, smul_comm x.1 a, ← smul_add,
      map_smul, smul_comm x.1 a, ← smul_add, RingHom.id_apply]

variable {p : Slot (Peep × n → ℝ)} {write : Slot (Matrix n d ℝ)} {skip : Slot (Matrix d d ℝ)}
  {r : Rest (Fin 2) d} {W : Matrix d (Gate × n) ℝ} {K : Matrix n ρ ℝ} {P : Matrix n d ℝ}
  {χ : Normalization}

/-- The motion of the output of the network on two words, with independent numbers and `μ = 1`. -/
private theorem skipStep_nums (hp : p.lin = 0) (hχ : χ.Pos) {a : Fin 2 → Word d n}
    (ha : ∀ t j, (a t).i j ≠ 0) (δ : Word d n → d → ℝ) (η : Dir ρ p write skip r) :
    skipStep p write skip r W K P χ (1, Matrix.of fun t => (a t).e, nums a)
        (Matrix.of fun t => δ (a t), η)
      = fderiv ℝ r.B ((Matrix.of fun t => (a t).e) + outs (a 0) (a 1) * P)
          (moves (argMove χ W η.1.1.1 η.1.1.2.2.1 δ) (colsOf (K * η.1.1.2.1)) (a 0) (a 1) * P
            + ((Matrix.of fun t => δ (a t)) + (Matrix.of fun t => (a t).e) * skip.lin η.1.2.2
              + outs (a 0) (a 1) * write.lin η.1.2.1))
        + r.R ((Matrix.of fun t => (a t).e) + outs (a 0) (a 1) * P) η.2 := by
  have h2 : lstmM (nums a) = outs (a 0) (a 1) := lstmM_nums ha
  have h3 := lstmMove_nums (W := W) (K := K) hp hχ ha δ η.1.1
  show fderiv ℝ r.B ((Matrix.of fun t => (a t).e) + lstmM (nums a) * P)
      (lstmMove p W K (χ.map (Matrix.of fun t => (a t).e)) (nums a)
        (fderiv ℝ χ.map (Matrix.of fun t => (a t).e) (Matrix.of fun t => δ (a t)),
          η.1.1) * P + (1 : ℝ) • ((Matrix.of fun t => δ (a t))
            + (Matrix.of fun t => (a t).e) * skip.lin η.1.2.2
              + lstmM (nums a) * write.lin η.1.2.1))
      + (1 : ℝ) • r.R ((Matrix.of fun t => (a t).e) + lstmM (nums a) * P) η.2 = _
  rw [h3, h2, one_smul, one_smul]
  rfl

/-- A direction `η` that is flat, with the motions `δ` of the word vectors, on all sequences of two
fine words. -/
private def SkipFlat (W : Matrix d (Gate × n) ℝ) (K : Matrix n ρ ℝ) (P : Matrix n d ℝ)
    (χ : Normalization) (R : ℝ) (δ : Word d n → d → ℝ) (η : Dir ρ p write skip r) : Prop :=
  ∀ a : Fin 2 → Word d n, (∀ t, Fine χ W P R (a t)) → skipStep p write skip r W K P χ
    (1, Matrix.of fun t => (a t).e, nums a) (Matrix.of fun t => δ (a t), η) = 0

/-- The equation of a flat direction on two words. -/
private theorem SkipFlat.eq (hp : p.lin = 0) (hχ : χ.Pos) {R : ℝ} {δ : Word d n → d → ℝ}
    {η : Dir ρ p write skip r} (h : SkipFlat W K P χ R δ η) {a b : Word d n}
    (ha : Fine χ W P R a) (hb : Fine χ W P R b) :
    fderiv ℝ r.B (Matrix.of ![a.e, b.e] + outs a b * P)
        (moves (argMove χ W η.1.1.1 η.1.1.2.2.1 δ) (colsOf (K * η.1.1.2.1)) a b * P
          + (Matrix.of ![δ a, δ b] + Matrix.of ![a.e, b.e] * skip.lin η.1.2.2
            + outs a b * write.lin η.1.2.1))
      + r.R (Matrix.of ![a.e, b.e] + outs a b * P) η.2 = 0 := by
  have h0 : ∀ t, Fine χ W P R ((![a, b] : Fin 2 → Word d n) t) := by
    intro t
    fin_cases t
    · exact ha
    · exact hb
  have h1 := (skipStep_nums hp hχ (fun t j => (h0 t).i_ne j) δ η).symm.trans (h ![a, b] h0)
  have h2 : (Matrix.of fun t => ((![a, b] : Fin 2 → Word d n) t).e) = Matrix.of ![a.e, b.e] := by
    refine Matrix.ext fun t j => ?_
    fin_cases t <;> rfl
  have h3 : (Matrix.of fun t => δ ((![a, b] : Fin 2 → Word d n) t)) = Matrix.of ![δ a, δ b] := by
    refine Matrix.ext fun t j => ?_
    fin_cases t <;> rfl
  rw [h2, h3] at h1
  exact h1

/-- A flat direction moves the rows of the hidden state as in the steps above. -/
private theorem SkipFlat.moved [DecidableEq d] (hp : p.lin = 0) (hχ : χ.Pos)
    (hrow : ∀ j, P j ≠ 0) {R : ℝ}
    (hR : ∀ (e : d → ℝ) (m : n → ℝ), ‖e‖ < 1 → (∀ j, |m j| ≤ 1) → ‖e + m ᵥ* P‖ < R)
    (hinj : ∀ (e : Matrix (Fin 2) d ℝ) (m : Matrix (Fin 2) n ℝ), (∀ t, ‖e t‖ < R) →
      (∀ t j, |m t j| ≤ 1) → Function.Injective (fderiv ℝ r.B (e + m * P)))
    {δ : Word d n → d → ℝ} {η : Dir ρ p write skip r} (h : SkipFlat W K P χ R δ η) :
    Moved P (Fine χ W P R) R (argMove χ W η.1.1.1 η.1.1.2.2.1 δ) (colsOf (K * η.1.1.2.1)) δ
      (skip.lin η.1.2.2) (write.lin η.1.2.1) := by
  have he : ∀ e : d → ℝ, ‖e‖ < 1 → ‖e‖ < R := fun e he => by
    have h1 := hR e 0 he fun j => by simp
    rwa [zero_vecMul, add_zero] at h1
  refine ⟨hrow, fun e i f x h1 h2 => ⟨h2, fun j => by simp, h1,
      seen_of_first (Moved.first_closed rfl)⟩,
    fun e f o h1 h2 => ⟨fun _ => one_ne_zero, fun j => ?_, he e h1,
      seen_of_first (Moved.first_ones (fun _ => rfl) (fun _ => rfl) h2)⟩,
    fun e f h1 => ?_, fun w hw => hw.o_le, hR, fun a b a' b' ha hb ha' hb' h1 h2 => ?_,
    fun w w' h1 h2 => ?_⟩
  · rcases h2 j with h3 | h3 <;>
    · show |o j| ≤ 1
      rw [h3]
      norm_num
  · obtain ⟨ε, hε, h2⟩ := exists_seen χ W P e f
    exact ⟨ε, hε, fun i o hi ho ho' => ⟨(h2 i o hi ho).1, (h2 i o hi ho).1, ho', he e h1,
      (h2 i o hi ho).2⟩⟩
  · -- equal hidden states move by the same amount
    have h3 : Matrix.of ![a.e, b.e] + outs a b * P
        = Matrix.of ![a'.e, b'.e] + outs a' b' * P := by
      refine Matrix.ext fun t l => ?_
      fin_cases t
      · exact congrFun h1 l
      · exact congrFun h2 l
    have h4 := h.eq hp hχ ha hb
    have h5 := h.eq hp hχ ha' hb'
    rw [← h3] at h5
    have h6 := hinj _ _ (fun t => by
      fin_cases t
      · exact ha.e_lt
      · exact hb.e_lt) (outs_le ha.o_le hb.o_le) (add_right_cancel (h4.trans h5.symm))
    have h7 : ∀ x y z u : d → ℝ, x + y + u + z = u + (x + y + z) := fun _ _ _ _ => by abel
    rw [h7, h7, h7, h7]
    exact ⟨congrFun h6 0, congrFun h6 1⟩
  · funext g j
    rw [argMove, argMove, h1, h2]

/-- The columns `ι` of the forget gates. -/
private def forgetCols (W : Matrix d (Gate × n) ℝ) (ι : d → n) : Matrix d d ℝ :=
  Matrix.of fun l k => W l (Gate.f, ι k)

/-- The matrix `Z` of the change of basis of the normalized word vectors that belongs to a
direction. -/
private noncomputable def basisOf [DecidableEq d] (W : Matrix d (Gate × n) ℝ) (ι : d → n)
    (η : Dir ρ p write skip r) : Matrix d d ℝ :=
  -((Matrix.of fun l k => η.1.1.1 l (Gate.f, ι k)) * (forgetCols W ι)⁻¹)

/-- The row by which the normalized word vectors move together, for a direction. -/
private noncomputable def shiftOf [DecidableEq d] (W : Matrix d (Gate × n) ℝ) (ι : d → n)
    (η : Dir ρ p write skip r) : d → ℝ :=
  -((fun k => η.1.1.2.2.1 (Gate.f, ι k)) ᵥ* (forgetCols W ι)⁻¹)

omit [Fintype d] [Fintype n] in
/-- The outputs of two closed words are zero. -/
private theorem outs_shut (e e' : d → ℝ) : outs (shut n e) (shut n e') = 0 := by
  have h1 := Moved.out₁_closed (w := shut n e) rfl
  have h2 := Moved.out₂_closed (shut n e) (w := shut n e') rfl
  unfold outs
  rw [h1, h2]
  refine Matrix.ext fun t j => ?_
  fin_cases t <;> rfl

omit [Fintype d] in
/-- The outputs of two closed words stand still. -/
private theorem moves_shut (α : Word d n → Gate → n → ℝ) (L : Gate → Matrix n n ℝ)
    (e e' : d → ℝ) : moves α L (shut n e) (shut n e') = 0 := by
  have h1 := Moved.first_closed (w := shut n e) rfl (α (shut n e))
  have h2 := Moved.sec_shut (α := α) (L := L) (shut n e) (w := shut n e') rfl
  unfold moves
  rw [h1, h2]
  refine Matrix.ext fun t j => ?_
  fin_cases t <;> rfl

/-- **What is flat on all sequences of two fine words:** no recurrent weight moves; the weights of
the gates follow an affine map `v ↦ v Z + a` of the normalized word vectors; the matrix behind the
cells moves by `P Z'` and the skip by `Z' - Z`; and `h ↦ h Z' + a` is flat for the layers after the
first one. -/
private theorem SkipFlat.facts [DecidableEq d] [DecidableEq ρ] (hp : p.lin = 0) (hχ : χ.Pos)
    (hrow : ∀ j, P j ≠ 0) (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1) {ι : d → n}
    (hdet : (forgetCols W ι).det ≠ 0) {Q : Matrix d n ℝ} (hQ : Q * P = 1) (hr : r.Analytic) {R : ℝ}
    (hR : ∀ (e : d → ℝ) (m : n → ℝ), ‖e‖ < 1 → (∀ j, |m j| ≤ 1) → ‖e + m ᵥ* P‖ < R)
    (hinj : ∀ (e : Matrix (Fin 2) d ℝ) (m : Matrix (Fin 2) n ℝ), (∀ t, ‖e t‖ < R) →
      (∀ t j, |m t j| ≤ 1) → Function.Injective (fderiv ℝ r.B (e + m * P)))
    {δ : Word d n → d → ℝ} {η : Dir ρ p write skip r} (h : SkipFlat W K P χ R δ η) :
    η.1.1.2.1 = 0 ∧ η.1.1.1 = -(basisOf W ι η * W) ∧ η.1.1.2.2.1 = -(shiftOf W ι η ᵥ* W) ∧
      write.lin η.1.2.1 = P * (Q * write.lin η.1.2.1) ∧ basisOf W ι η ∈ χ.lie d ∧
      Q * write.lin η.1.2.1 - skip.lin η.1.2.2 = basisOf W ι η ∧
      (χ ≠ .none → shiftOf W ι η = 0) ∧
      ∀ x, fderiv ℝ r.B x (x * (Q * write.lin η.1.2.1) + Matrix.of fun _ => shiftOf W ι η)
        + r.R x η.2 = 0 := by
  have hm := h.moved hp hχ hrow hR hinj
  -- the recurrent weights
  have h1 : η.1.1.2.1 = 0 := by
    obtain ⟨K', hK'⟩ := hK
    have h3 : K * η.1.1.2.1 = 0 :=
      Matrix.ext fun l i => congrFun (congrFun (hm.read_zero i.1) l) i.2
    have h4 := congrArg (K' * ·) h3
    simp only [← Matrix.mul_assoc, hK', Matrix.one_mul, Matrix.mul_zero] at h4
    exact h4
  have hball : ∀ᶠ e in 𝓝 (0 : d → ℝ), ‖e‖ < 1 := by
    have h2 := (continuous_norm (E := d → ℝ)).continuousAt (x := 0)
    exact h2.eventually_lt continuousAt_const (by simp)
  -- the weights of the gates
  obtain ⟨h2, h3, h4⟩ := weights_of_still (W := W) (W' := η.1.1.1) (b' := η.1.1.2.2.1) hχ
    (A := forgetCols W ι) rfl hdet (δ := fun e => δ (shut n e)) (Z := basisOf W ι η)
    (a := shiftOf W ι η) rfl rfl (by
      filter_upwards [hball] with e he i
      exact congrFun (congrFun (hm.arg_closed he) i.1) i.2)
  -- the motion of the closed words
  obtain ⟨h5, h6⟩ := hm.push_affine hQ
  have h7 : ∀ᶠ e in 𝓝 (0 : d → ℝ), fderiv ℝ (rowMap χ) e
      (e ᵥ* (Q * write.lin η.1.2.1 - skip.lin η.1.2.2) + Moved.push δ (skip.lin η.1.2.2) 0)
        = rowMap χ e ᵥ* basisOf W ι η + shiftOf W ι η := by
    filter_upwards [h4, h6] with e he he'
    rw [← he]
    refine congrArg (fderiv ℝ (rowMap χ) e) ?_
    rw [Moved.push] at he'
    rw [vecMul_sub, sub_add_eq_add_sub, ← he', add_sub_cancel_right]
  obtain ⟨h8, h9, h10, h11⟩ := eq_of_affine hχ h7
  refine ⟨h1, h2, h3, h5, h8, h9, h11, fun x₀ => ?_⟩
  -- the later layers, first near `h_1 = 0`
  have h12 : AnalyticOnNhd ℝ (fun x => fderiv ℝ r.B x (x * (Q * write.lin η.1.2.1)
      + Matrix.of fun _ => shiftOf W ι η) + r.R x η.2) Set.univ := fun x _ =>
    (analyticAt_fderiv_apply (hr.output _ (Set.mem_univ _)) analyticAt_id
      ((analyticAt_matrix_mul analyticAt_id analyticAt_const).fun_add analyticAt_const)).fun_add
        (hr.motion _ _ (Set.mem_univ _))
  refine h12.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0)
    ?_ (Set.mem_univ x₀)
  have hrows : ∀ t : Fin 2, Tendsto (fun x : Matrix (Fin 2) d ℝ => x t) (𝓝 0) (𝓝 0) := fun t =>
    (continuous_apply t).tendsto (0 : Matrix (Fin 2) d ℝ)
  filter_upwards [(hrows 0).eventually (hball.and h6), (hrows 1).eventually (hball.and h6)]
    with x hx0 hx1
  have he : ∀ e : d → ℝ, ‖e‖ < 1 → ‖e‖ < R := fun e he => by
    have h1 := hR e 0 he fun j => by simp
    rwa [zero_vecMul, add_zero] at h1
  have h13 := h.eq hp hχ (hm.good_shut (he _ hx0.1)) (hm.good_shut (he _ hx1.1))
  have h16 : (Matrix.of ![(shut n (x 0)).e, (shut n (x 1)).e] : Matrix (Fin 2) d ℝ) = x := by
    refine Matrix.ext fun t j => ?_
    fin_cases t <;> rfl
  have h17 : (Matrix.of ![δ (shut n (x 0)), δ (shut n (x 1))] : Matrix (Fin 2) d ℝ)
      + x * skip.lin η.1.2.2 = x * (Q * write.lin η.1.2.1) + Matrix.of fun _ => shiftOf W ι η := by
    refine Matrix.ext fun t j => ?_
    rw [← h10]
    fin_cases t
    · exact congrFun hx0.2 j
    · exact congrFun hx1.2 j
  rw [outs_shut, moves_shut, h16, h17, Matrix.zero_mul, Matrix.zero_mul, add_zero, add_zero,
    zero_add] at h13
  exact h13

/-- The directions that are flat on all sequences of two fine words, with some motions of the word
vectors. -/
private noncomputable def skipDirs (p : Slot (Peep × n → ℝ)) (write : Slot (Matrix n d ℝ))
    (skip : Slot (Matrix d d ℝ)) (r : Rest (Fin 2) d) (W : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) (P : Matrix n d ℝ) (χ : Normalization) (R : ℝ) :
    Submodule ℝ (Dir ρ p write skip r) where
  carrier := {η | ∃ δ : Word d n → d → ℝ, SkipFlat W K P χ R δ η}
  zero_mem' := ⟨0, fun _ _ => map_zero _⟩
  add_mem' := by
    rintro η η' ⟨δ, h⟩ ⟨δ', h'⟩
    refine ⟨δ + δ', fun a ha => ?_⟩
    refine (map_add (skipStep p write skip r W K P χ (1, Matrix.of fun t => (a t).e, nums a))
      (Matrix.of fun t => δ (a t), η) (Matrix.of fun t => δ' (a t), η')).trans ?_
    rw [h a ha, h' a ha, add_zero]
  smul_mem' := by
    rintro x η ⟨δ, h⟩
    refine ⟨x • δ, fun a ha => ?_⟩
    refine (map_smul (skipStep p write skip r W K P χ (1, Matrix.of fun t => (a t).e, nums a)) x
      (Matrix.of fun t => δ (a t), η)).trans ?_
    rw [h a ha, smul_zero]

/-- The dimension of a space that a linear map takes into `S`. -/
private theorem finrank_le_add_ker {M A : Type*} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    {N : Submodule ℝ M} (f : M →ₗ[ℝ] A) {S : Submodule ℝ A} (hS : ∀ x ∈ N, f x ∈ S) :
    Module.finrank ℝ N
      ≤ Module.finrank ℝ S + Module.finrank ℝ (N ⊓ LinearMap.ker f : Submodule ℝ M) := by
  let l : N →ₗ[ℝ] S := LinearMap.codRestrict S (f ∘ₗ N.subtype) fun x => hS x x.2
  have h1 := LinearMap.finrank_range_add_finrank_ker l
  have h2 := Submodule.finrank_le (LinearMap.range l)
  let g : LinearMap.ker l →ₗ[ℝ] (N ⊓ LinearMap.ker f : Submodule ℝ M) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val (LinearMap.mem_ker.1 x.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h3 : Module.finrank ℝ (LinearMap.ker l)
      ≤ Module.finrank ℝ (N ⊓ LinearMap.ker f : Submodule ℝ M) :=
    LinearMap.finrank_le_finrank_of_injective (f := g) fun x y hxy =>
      Subtype.ext (Subtype.ext (congrArg
        (fun z : (N ⊓ LinearMap.ker f : Submodule ℝ M) => (z : M)) hxy))
  omega

open Classical in
/-- **The dimension of the flat directions with independent numbers,** behind a layer with a
skip. -/
private theorem finrank_skipDirs_le [DecidableEq d] [DecidableEq ρ] (hp : p.lin = 0) (hχ : χ.Pos)
    (hrow : ∀ j, P j ≠ 0) (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1) {ι : d → n}
    (hdet : (forgetCols W ι).det ≠ 0) {Q : Matrix d n ℝ} (hQ : Q * P = 1) (hr : r.Analytic) {R : ℝ}
    (hR : ∀ (e : d → ℝ) (m : n → ℝ), ‖e‖ < 1 → (∀ j, |m j| ≤ 1) → ‖e + m ᵥ* P‖ < R)
    (hinj : ∀ (e : Matrix (Fin 2) d ℝ) (m : Matrix (Fin 2) n ℝ), (∀ t, ‖e t‖ < R) →
      (∀ t j, |m t j| ≤ 1) → Function.Injective (fderiv ℝ r.B (e + m * P)))
    {k : Link} (hplain : k.plain → write.lin = 0) (htied : k.tied → skip.lin = 0) :
    Module.finrank ℝ (skipDirs p write skip r W K P χ R)
      ≤ (if k.tied then 0 else χ.dim (Fintype.card d))
        + (if k.plain then Module.finrank ℝ (commonKer r.R) else Module.finrank ℝ r.pairs)
        + if χ = .none then Fintype.card d else 0 := by
  have key := fun (η : Dir ρ p write skip r) (hη : η ∈ skipDirs p write skip r W K P χ R) =>
    SkipFlat.facts (ι := ι) hp hχ hrow hK hdet hQ hr hR hinj hη.choose_spec
  -- the linear maps that give `Z`, `a` and `(Z', u)`
  let f₁ : Dir ρ p write skip r →ₗ[ℝ] Matrix d d ℝ :=
    { toFun := fun η => basisOf W ι η
      map_add' := fun x y => by
        rw [basisOf, basisOf, basisOf, ← neg_add, ← Matrix.add_mul]
        rfl
      map_smul' := fun a x => by
        rw [basisOf, basisOf, smul_neg, ← Matrix.smul_mul]
        rfl }
  let f₂ : Dir ρ p write skip r →ₗ[ℝ] (d → ℝ) :=
    { toFun := fun η => shiftOf W ι η
      map_add' := fun x y => by
        rw [shiftOf, shiftOf, shiftOf, ← neg_add, ← add_vecMul]
        rfl
      map_smul' := fun a x => by
        rw [shiftOf, shiftOf, smul_neg, ← smul_vecMul]
        rfl }
  let g : Dir ρ p write skip r →ₗ[ℝ] Matrix d d ℝ × r.U :=
    { toFun := fun η => (Q * write.lin η.1.2.1, η.2)
      map_add' := fun x y => by
        have h1 : write.lin (x + y).1.2.1 = write.lin x.1.2.1 + write.lin y.1.2.1 := map_add _ _ _
        rw [h1, Matrix.mul_add]
        rfl
      map_smul' := fun a x => by
        have h1 : write.lin (a • x).1.2.1 = a • write.lin x.1.2.1 := map_smul _ _ _
        rw [h1, Matrix.mul_smul]
        rfl }
  -- a direction with `a = 0`, `Z' = 0`, `u = 0`, and `Z = 0` if the skip is trained, is zero
  have hzero : ∀ η ∈ skipDirs p write skip r W K P χ R, (¬ k.tied → basisOf W ι η = 0) →
      shiftOf W ι η = 0 → Q * write.lin η.1.2.1 = 0 → η.2 = 0 → η = 0 := by
    intro η hη h1 h2 h3 h4
    obtain ⟨e1, e2, e3, e4, -, e6, -, -⟩ := key η hη
    have h5 : basisOf W ι η = 0 := by
      by_cases ht : k.tied
      · rw [← e6, h3, htied ht, LinearMap.zero_apply, sub_zero]
      · exact h1 ht
    rw [h5, Matrix.zero_mul, neg_zero] at e2
    rw [h2, zero_vecMul, neg_zero] at e3
    rw [h3, Matrix.mul_zero] at e4
    rw [h3, h5, zero_sub, neg_eq_zero] at e6
    obtain ⟨⟨⟨W', R', b', q'⟩, p', a'⟩, u'⟩ := η
    simp only at h4 e1 e2 e3 e4 e6
    have h6 : q' = 0 := p.lin_injective (by rw [hp]; rfl)
    have h7 : p' = 0 := write.lin_injective (e4.trans (map_zero _).symm)
    have h8 : a' = 0 := skip.lin_injective (e6.trans (map_zero _).symm)
    rw [h4, e1, e2, e3, h6, h7, h8]
    rfl
  -- the row `a`
  have c₁ : Module.finrank ℝ (skipDirs p write skip r W K P χ R)
      ≤ (if χ = .none then Fintype.card d else 0) + Module.finrank ℝ
        (skipDirs p write skip r W K P χ R ⊓ LinearMap.ker f₂ :
          Submodule ℝ (Dir ρ p write skip r)) := by
    split_ifs with hn
    · refine (finrank_le_add_ker f₂ (S := ⊤) fun _ _ => Submodule.mem_top).trans (le_of_eq ?_)
      rw [finrank_top, Module.finrank_fintype_fun_eq_card]
    · refine (finrank_le_add_ker f₂ (S := ⊥) fun η hη => (Submodule.mem_bot ℝ).2
        ((key η hη).2.2.2.2.2.2.1 hn)).trans (le_of_eq ?_)
      rw [finrank_bot]
  -- the matrix `Z`
  have c₂ : ∃ N : Submodule ℝ (Dir ρ p write skip r), (∀ η ∈ N,
      η ∈ skipDirs p write skip r W K P χ R ∧ shiftOf W ι η = 0 ∧
        (¬ k.tied → basisOf W ι η = 0)) ∧ Module.finrank ℝ
        (skipDirs p write skip r W K P χ R ⊓ LinearMap.ker f₂ :
          Submodule ℝ (Dir ρ p write skip r))
      ≤ (if k.tied then 0 else χ.dim (Fintype.card d)) + Module.finrank ℝ N := by
    split_ifs with ht
    · exact ⟨skipDirs p write skip r W K P χ R ⊓ LinearMap.ker f₂,
        fun η hη => ⟨hη.1, hη.2, fun h => absurd ht h⟩, (zero_add _).ge⟩
    · refine ⟨skipDirs p write skip r W K P χ R ⊓ LinearMap.ker f₂ ⊓ LinearMap.ker f₁,
        fun η hη => ⟨hη.1.1, hη.1.2, fun _ => hη.2⟩, (finrank_le_add_ker f₁
        (S := χ.lie d) fun η (hη : η ∈ skipDirs p write skip r W K P χ R ⊓ LinearMap.ker f₂) =>
          (key η hη.1).2.2.2.2.1).trans (le_of_eq ?_)⟩
      rw [Normalization.finrank_lie]
  obtain ⟨N, hN, c₂⟩ := c₂
  -- the pairs of the layers after the first one
  have hpair : ∀ η ∈ N, (Q * write.lin η.1.2.1, η.2) ∈ r.pairs := by
    intro η hη x
    have h1 := (key η (hN η hη).1).2.2.2.2.2.2.2 x
    rw [(hN η hη).2.1] at h1
    have h2 : (Matrix.of fun _ => 0 : Matrix (Fin 2) d ℝ) = 0 := rfl
    rw [h2, add_zero] at h1
    exact h1
  have c₃ : Module.finrank ℝ N
      ≤ if k.plain then Module.finrank ℝ (commonKer r.R) else Module.finrank ℝ r.pairs := by
    have h0 : Module.finrank ℝ (Fin 0 → ℝ) = 0 := Module.finrank_fin_fun ℝ
    split_ifs with hpl
    · have h3 : ∀ η : Dir ρ p write skip r, Q * write.lin η.1.2.1 = 0 := fun η => by
        rw [hplain hpl, LinearMap.zero_apply, Matrix.mul_zero]
      have h1 := finrank_le_of_pair (N := N) (S := commonKer r.R)
        (0 : Dir ρ p write skip r →ₗ[ℝ] (Fin 0 → ℝ)) (LinearMap.snd ℝ _ r.U)
        (fun η hη => mem_commonKer.2 fun x => by
          have h2 := hpair η hη x
          simp only [h3, Matrix.mul_zero, map_zero, zero_add] at h2
          exact h2)
        fun η hη _ h2 => hzero η (hN η hη).1 (hN η hη).2.2 (hN η hη).2.1 (h3 η) h2
      rwa [h0, zero_add] at h1
    · have h1 := finrank_le_of_pair (N := N) (S := r.pairs)
        (0 : Dir ρ p write skip r →ₗ[ℝ] (Fin 0 → ℝ)) g hpair
        fun η hη _ h2 => hzero η (hN η hη).1 (hN η hη).2.2 (hN η hη).2.1
          (congrArg Prod.fst h2) (congrArg Prod.snd h2)
      rwa [h0, zero_add] at h1
  omega

end Skip

section SkipTable

variable {d n ρ : Type} [Fintype d] [Fintype n] [Fintype ρ]
  {p : Slot (Peep × n → ℝ)} {write : Slot (Matrix n d ℝ)} {skip : Slot (Matrix d d ℝ)}
  {r : Rest (Fin 2) d} {W : Matrix d (Gate × n) ℝ} {K : Matrix n ρ ℝ} {P : Matrix n d ℝ}
  {χ : Normalization}

/-! ### From independent numbers to the numbers of a table, with a skip -/

/-- The motion of the output on two tokens is analytic in `μ`, the hidden state and the numbers. -/
private theorem analyticAt_skipStep (hχ : χ.Pos) (hr : r.Analytic)
    (y : Matrix (Fin 2) d ℝ × Dir ρ p write skip r)
    (x₀ : ℝ × Matrix (Fin 2) d ℝ × (Fin 2 × (Gate × n) → ℝ)) :
    AnalyticAt ℝ (fun x => skipStep p write skip r W K P χ x y) x₀ := by
  have hμ : AnalyticAt ℝ (fun x : ℝ × Matrix (Fin 2) d ℝ × (Fin 2 × (Gate × n) → ℝ) => x.1) x₀ :=
    analyticAt_fst
  have hh : AnalyticAt ℝ (fun x : ℝ × Matrix (Fin 2) d ℝ × (Fin 2 × (Gate × n) → ℝ) => x.2.1) x₀ :=
    analyticAt_fst.comp analyticAt_snd
  have hς : AnalyticAt ℝ (fun x : ℝ × Matrix (Fin 2) d ℝ × (Fin 2 × (Gate × n) → ℝ) => x.2.2) x₀ :=
    analyticAt_snd.comp analyticAt_snd
  have hm := analyticAt_lstmM hς
  have hmP := hh.fun_add (analyticAt_matrix_mul hm (analyticAt_const (v := P)))
  have hv := (Normalization.analyticOnNhd_map hχ x₀.2.1 (Set.mem_univ _)).comp_of_eq hh rfl
  have hv' : AnalyticAt ℝ (fun x : ℝ × Matrix (Fin 2) d ℝ × (Fin 2 × (Gate × n) → ℝ) =>
      (fderiv ℝ χ.map x.2.1 y.1, y.2.1.1)) x₀ :=
    (analyticAt_fderiv_apply
      (b := fun x : ℝ × Matrix (Fin 2) d ℝ × (Fin 2 × (Gate × n) → ℝ) => x.2.1)
      (Normalization.analyticOnNhd_map hχ x₀.2.1 (Set.mem_univ _)) hh
        analyticAt_const).prod analyticAt_const
  have hmove := analyticAt_linear_flr (fun x' => analyticAt_lstmMove p W K x' hv hς) hv'
  exact (analyticAt_fderiv_apply (hr.output _ (Set.mem_univ _)) hmP
    ((analyticAt_matrix_mul hmove analyticAt_const).fun_add
      (hμ.fun_smul ((analyticAt_const.fun_add (analyticAt_matrix_mul hh analyticAt_const)).fun_add
        (analyticAt_matrix_mul hm analyticAt_const))))).fun_add
          (hμ.fun_smul ((hr.motion y.2.2 _ (Set.mem_univ _)).comp_of_eq hmP rfl))

/-- **The equations of a flat direction on all sequences of two words** of a table with the word
vectors `x.2.1` and the numbers `x.2.2`, times `μ = x.1`, behind a layer with a skip. -/
private noncomputable def skipWords (p : Slot (Peep × n → ℝ)) (write : Slot (Matrix n d ℝ))
    (skip : Slot (Matrix d d ℝ)) (r : Rest (Fin 2) d) (W : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) (P : Matrix n d ℝ) (χ : Normalization) (V : Type)
    (x : ℝ × Matrix V d ℝ × (V × (Gate × n) → ℝ)) :
    (Matrix V d ℝ × Dir ρ p write skip r) →ₗ[ℝ] ((Fin 2 → V) → r.Y) where
  toFun y c := skipStep p write skip r W K P χ
    (x.1, x.2.1.submatrix c id, fun i => x.2.2 (c i.1, i.2)) (y.1.submatrix c id, y.2)
  map_add' y y' := funext fun c => map_add (skipStep p write skip r W K P χ
    (x.1, x.2.1.submatrix c id, fun i => x.2.2 (c i.1, i.2)))
      (y.1.submatrix c id, y.2) (y'.1.submatrix c id, y'.2)
  map_smul' a y := funext fun c => map_smul (skipStep p write skip r W K P χ
    (x.1, x.2.1.submatrix c id, fun i => x.2.2 (c i.1, i.2))) a (y.1.submatrix c id, y.2)

/-- These equations are analytic in `μ`, the table and the numbers. -/
private theorem analyticAt_skipWords (hχ : χ.Pos) (hr : r.Analytic) {V : Type} [Fintype V]
    (y : Matrix V d ℝ × Dir ρ p write skip r) (x₀ : ℝ × Matrix V d ℝ × (V × (Gate × n) → ℝ)) :
    AnalyticAt ℝ (fun x => skipWords p write skip r W K P χ V x y) x₀ := by
  classical
  refine analyticAt_pi_iff.2 fun c => ?_
  have h1 : AnalyticAt ℝ (fun x : ℝ × Matrix V d ℝ × (V × (Gate × n) → ℝ) =>
      ((x.1, x.2.1.submatrix c id, fun i : Fin 2 × (Gate × n) => x.2.2 (c i.1, i.2)) :
        ℝ × Matrix (Fin 2) d ℝ × (Fin 2 × (Gate × n) → ℝ))) x₀ := by
    refine analyticAt_fst.prod (AnalyticAt.prod ?_ ?_)
    · exact analyticAt_matrix fun t l => analyticAt_entry
        (analyticAt_fst.comp analyticAt_snd) (c t) l
    · exact analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.1
        (analyticAt_snd.comp analyticAt_snd) (c i.1, i.2)
  exact (analyticAt_skipStep hχ hr (y.1.submatrix c id, y.2) _).comp_of_eq h1 rfl

/-- **From a table with free numbers to one with the true numbers,** for any linear maps that are
analytic in `μ`, the table and the numbers: if the kernel has dimension at most `k` for `μ = 1`,
some table and some free numbers, then so it has for `μ = 1/λ`, some large `λ`, some table and its
true numbers. -/
private theorem exists_table_of_analytic (hχ : χ.Pos) {c : Matrix d (Gate × n) ℝ} {y : d → ℝ}
    (hy : ∀ i, 0 < (y ᵥ* c) i) (hyi : LinearIndependent ℚ (y ᵥ* c)) {V : Type} [Fintype V]
    {M E : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℝ × Matrix V d ℝ × (V × (Gate × n) → ℝ) → M →ₗ[ℝ] E}
    (hF : ∀ m x, AnalyticAt ℝ (fun x => F x m) x) {E₀ : Matrix V d ℝ}
    {ς₀ : V × (Gate × n) → ℝ} {k : ℕ}
    (hk : Module.finrank ℝ (LinearMap.ker (F (1, E₀, ς₀))) ≤ k) :
    ∃ (E : Matrix V d ℝ) (lam : ℝ), 0 < lam ∧ Module.finrank ℝ (LinearMap.ker
      (F (lam⁻¹, E, fun i => Real.sigmoid (lam * (χ.map E * c) i.1 i.2)))) ≤ k := by
  classical
  obtain ⟨𝒳, h𝒳, h𝒳c, hne, hz, -⟩ := exists_nhd_of_gates (T := V) (ι := Unit) hχ hy
    (f := fun _ _ => 1) (fun _ => analyticOnNhd_const) fun _ => ⟨0, one_ne_zero⟩
  -- a complement of the kernel at `μ = 1`
  set N₀ := LinearMap.ker (F (1, E₀, ς₀)) with hN₀
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl N₀
  have hU₀ : Function.Injective ((F (1, E₀, ς₀)) ∘ₗ U.subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
    have h1 : (x : M) ∈ N₀ ⊓ U := ⟨hx, x.2⟩
    rwa [hU.inf_eq_bot, Submodule.mem_bot] at h1
  -- at `μ = 1` the maps are injective on it for generic tables and numbers
  have h1 := generically_injective (P := Matrix V d ℝ × (V × (Gate × n) → ℝ))
    (fun q => (F (1, q)) ∘ₗ U.subtype)
    (fun x q _ => (hF x.1 (1, q)).comp_of_eq
      (f := fun q : Matrix V d ℝ × (V × (Gate × n) → ℝ) => ((1 : ℝ), q))
        (analyticAt_const.prod analyticAt_id) rfl) (p₀ := (E₀, ς₀)) hU₀
  obtain ⟨⟨E₁, ς₁⟩, ⟨hE₁, -⟩, h2⟩ := exists_mem_open_of_generically h1
    (h𝒳.prod (isOpen_univ (X := V × (Gate × n) → ℝ))) (hne.prod ⟨fun _ => 1, Set.mem_univ _⟩)
  -- so they are at the true numbers of some table, for large weights of the gates
  have h3 := eventually_exists_injective_of_gates (T := V) hχ hyi h𝒳 h𝒳c hz isPreconnected_univ
    (Set.mem_univ _) (𝒯 := fun q => (F q) ∘ₗ U.subtype)
    (fun x q _ => hF x.1 q) ⟨E₁, hE₁, ς₁, Set.mem_univ _, h2⟩
  obtain ⟨lam, ⟨E, -, hinj⟩, hlam⟩ := (h3.and (eventually_gt_atTop 0)).exists
  refine ⟨E, lam, hlam, ?_⟩
  refine (finrank_le_of_disjoint_compl hU ((Submodule.eq_bot_iff _).2 fun x hx => ?_)).trans hk
  have h5 : (⟨x, hx.2⟩ : U) = 0 := (injective_iff_map_eq_zero _).1 hinj ⟨x, hx.2⟩ hx.1
  exact congrArg Subtype.val h5

/-- **`skipStep` at the true numbers:** the motion of the output of the part of the network before
the layer, times `μ = 1/λ`, if the weights of the cells move by `λ w'`. -/
private theorem skipStep_true [DecidableEq d] (hp : p.base = 0) {read : Matrix n d ℝ → Matrix n ρ ℝ}
    (hread : Differentiable ℝ read) (p₀ : write.Q) {a₀ : skip.Q} (hA : skip.val a₀ = 1)
    (hχ : χ.Pos) (hr : r.Analytic) (c : Matrix d (Gate × n) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (h h' : Matrix (Fin 2) d ℝ) (w' : (lstm p : Cells d n ρ).Wt) (p' : write.Q) (a' : skip.Q)
    (u : r.U) :
    skipStep p write skip r (halfZ c) (read (write.val p₀)) (write.val p₀) χ
        (lam⁻¹, h, gateSig c lam (χ.map h)) (h', (w', p', a'), u)
      = lam⁻¹ • (fderiv ℝ (beforeBlock r (cellBlock (lstm p : Cells d n ρ) read write skip χ)
            ((lam • halfZ c, 0, 0, 0), p₀, a₀)).B h h'
          + (beforeBlock r (cellBlock (lstm p : Cells d n ρ) read write skip χ)
            ((lam • halfZ c, 0, 0, 0), p₀, a₀)).R h ((lam • w', p', a'), u)) := by
  obtain ⟨ς, hς⟩ : ∃ ς, ς = gateSig c lam (χ.map h) := ⟨_, rfl⟩
  have hp0 : p.val 0 = 0 := by rw [Slot.val, hp, map_zero, add_zero]
  obtain ⟨wt, hwt⟩ : ∃ wt : (lstm p : Cells d n ρ).Wt, wt = (lam • halfZ c, 0, 0, 0) := ⟨_, rfl⟩
  have e1 : (lstm p : Cells d n ρ).out 2 wt (read (write.val p₀)) (χ.map h) = lstmM ς := by
    refine Matrix.ext fun t j => ?_
    rw [hwt, hς]
    show (lstmStates (lam • halfZ c) 0 0 (p.val 0) (read (write.val p₀)) (χ.map h) t.succ).2 j
      = lstmM (gateSig c lam (χ.map h)) t j
    rw [hp0]
    have h1 := lstmStates_eq c lam (read (write.val p₀)) (χ.map h) j
    fin_cases t
    · exact h1.1.2
    · exact h1.2
  obtain ⟨X, hX⟩ : ∃ X, X = lstmMove p (halfZ c) (read (write.val p₀)) (χ.map h) ς
    (fderiv ℝ χ.map h h', w') := ⟨_, rfl⟩
  have e2 : fderiv ℝ (fun x : (lstm p : Cells d n ρ).Wt × Matrix n ρ ℝ × Matrix (Fin 2) d ℝ =>
        (lstm p : Cells d n ρ).out 2 x.1 x.2.1 x.2.2) (wt, read (write.val p₀), χ.map h)
        (lam • w', fderiv ℝ read (write.val p₀) (write.lin p'), fderiv ℝ χ.map h h')
      = lam • X := by
    rw [hwt, hX, hς]
    exact fderiv_lstm_eq p ((lam • halfZ c, 0, 0, 0), read (write.val p₀), χ.map h)
      (lam • w', fderiv ℝ read (write.val p₀) (write.lin p'), fderiv ℝ χ.map h h')
      fun t j => hasDerivAt_lstm_out hp c lam _ _ _ _ w' t j
  have e3 := fderiv_cellBlock_flr (write := write) (skip := skip) (analytic_cells p 2) hread hχ wt
    (lam • w') p₀ p' a₀ a' h h'
  have e4 : (cellBlock (lstm p : Cells d n ρ) read write skip χ).out 2 (wt, p₀, a₀) h
      = h + lstmM ς * write.val p₀ := by
    rw [← e1]
    show h * skip.val a₀ + _ = _
    rw [hA, Matrix.mul_one]
  have e5 := fderiv_beforeBlock_flr (q' := (lam • w', p', a')) (h' := h') hr
    (differentiable_cellBlock_out_flr (analytic_cells p 2) hread hχ (wt, p₀, a₀) h) e4 u
  rw [← hς, ← hwt, e5, e3, e2, e1, hA]
  show fderiv ℝ r.B (h + lstmM ς * write.val p₀) (lstmMove p (halfZ c) (read (write.val p₀))
      (χ.map h) ς (fderiv ℝ χ.map h h', w') * write.val p₀
        + lam⁻¹ • (h' + h * skip.lin a' + lstmM ς * write.lin p'))
    + lam⁻¹ • r.R (h + lstmM ς * write.val p₀) u = _
  have e6 : ∀ x y z w : Matrix (Fin 2) d ℝ, x + y + (z + w) = z + (x + y + w) :=
    fun _ _ _ _ => by abel
  rw [← hX, Matrix.mul_one, Matrix.smul_mul, e6]
  exact map_scale_flr hlam.ne' _ _ _ _

/-- **The flat directions of the network on all sequences of two words** are, up to the factor `λ`
of the weights of the cells, those of `skipWords` at the true numbers. -/
private theorem finrank_wordPairs_skip [DecidableEq d] (hp : p.base = 0)
    {read : Matrix n d ℝ → Matrix n ρ ℝ} (hread : Differentiable ℝ read) (p₀ : write.Q)
    {a₀ : skip.Q} (hA : skip.val a₀ = 1) (hχ : χ.Pos) (hr : r.Analytic)
    (c : Matrix d (Gate × n) ℝ) {lam : ℝ} (hlam : 0 < lam)
    {V : Type} [Fintype V] (E : Matrix V d ℝ) :
    Module.finrank ℝ ((beforeBlock r (cellBlock (lstm p : Cells d n ρ) read write skip χ)
        ((lam • halfZ c, 0, 0, 0), p₀, a₀)).wordPairs E)
      ≤ Module.finrank ℝ (LinearMap.ker (skipWords p write skip r (halfZ c) (read (write.val p₀))
        (write.val p₀) χ V
          (lam⁻¹, E, fun i => Real.sigmoid (lam * (χ.map E * c) i.1 i.2)))) := by
  let Λ : (Matrix V d ℝ × Dir ρ p write skip r) →ₗ[ℝ] (Matrix V d ℝ × Dir ρ p write skip r) :=
    LinearMap.id.prodMap (((lam⁻¹ • LinearMap.id).prodMap LinearMap.id).prodMap LinearMap.id)
  have hΛ : Function.Injective Λ := by
    refine (injective_iff_map_eq_zero Λ).2 ?_
    rintro ⟨δ, ⟨w, v⟩, u⟩ hx
    have h1 : δ = 0 := congrArg (fun x => x.1) hx
    have h2 : lam⁻¹ • w = 0 := congrArg (fun x => x.2.1.1) hx
    have h3 : v = 0 := congrArg (fun x => x.2.1.2) hx
    have h4 : u = 0 := congrArg (fun x => x.2.2) hx
    rw [h1, (smul_eq_zero.1 h2).resolve_left (inv_ne_zero hlam.ne'), h3, h4]
    rfl
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℝ (Matrix V d ℝ × Dir ρ p write skip r), N =
    (beforeBlock r (cellBlock (lstm p : Cells d n ρ) read write skip χ)
        ((lam • halfZ c, 0, 0, 0), p₀, a₀)).wordPairs E := ⟨_, rfl⟩
  have h1 : N.map Λ ≤ LinearMap.ker (skipWords p write skip r (halfZ c) (read (write.val p₀))
      (write.val p₀) χ V (lam⁻¹, E, fun i => Real.sigmoid (lam * (χ.map E * c) i.1 i.2))) := by
    rintro _ ⟨⟨δ, ⟨w, v, a⟩, u⟩, hx, rfl⟩
    refine LinearMap.mem_ker.2 (funext fun s => ?_)
    have h2 : (fun i : Fin 2 × (Gate × n) => Real.sigmoid (lam * (χ.map E * c) (s i.1) i.2))
        = gateSig c lam (χ.map (E.submatrix s id)) := by
      funext i
      have h3 : χ.map (E.submatrix s id) = (χ.map E).submatrix s id := by cases χ <;> rfl
      rw [h3, Real.sigmoid_def]
      rfl
    obtain ⟨w₁, hw₁, hw₁'⟩ : ∃ w₁ : (lstm p : Cells d n ρ).Wt, lam • w₁ = w ∧ w₁ = lam⁻¹ • w :=
      ⟨_, smul_inv_smul₀ hlam.ne' _, rfl⟩
    have h3 := skipStep_true hp hread p₀ hA hχ hr c hlam (E.submatrix s id)
      (δ.submatrix s id) w₁ v a u
    rw [hN] at hx
    have h4 := hx s
    rw [hw₁, ← h2, hw₁'] at h3
    have h5 : lam⁻¹ • (0 : r.Y) = 0 := smul_zero _
    exact h3.trans ((congrArg (fun z : r.Y => lam⁻¹ • z) h4).trans h5)
  have h2 : Module.finrank ℝ N ≤ _ := (Submodule.equivMapOfInjective Λ hΛ N).finrank_eq.trans_le
    (Submodule.finrank_mono h1)
  rw [hN] at h2
  exact h2

/-- On a sequence of one repeated fine word, only the motion `0` of the word vector is flat with
`η = 0`. -/
private theorem eq_zero_of_repeat_skip (hp : p.lin = 0) (hχ : χ.Pos) {R : ℝ}
    (hinj : ∀ (e : Matrix (Fin 2) d ℝ) (m : Matrix (Fin 2) n ℝ), (∀ t, ‖e t‖ < R) →
      (∀ t j, |m t j| ≤ 1) → Function.Injective (fderiv ℝ r.B (e + m * P)))
    {w : Word d n} (hw : Fine χ W P R w) {δ : d → ℝ}
    (h : skipStep p write skip r W K P χ (1, Matrix.of fun _ => w.e, nums fun _ => w)
      (Matrix.of fun _ => δ, 0) = 0) : δ = 0 := by
  have h1 := (skipStep_nums (K := K) hp hχ (a := fun _ => w) (fun _ => hw.i_ne) (fun _ => δ)
    (0 : Dir ρ p write skip r)).symm.trans h
  have h2 : write.lin (0 : Dir ρ p write skip r).1.2.1 = 0 := map_zero _
  have h3 : ∀ x, r.R x (0 : Dir ρ p write skip r).2 = 0 := fun x => map_zero _
  have h4 : skip.lin (0 : Dir ρ p write skip r).1.2.2 = 0 := map_zero _
  rw [h2, h3, h4, Matrix.mul_zero, Matrix.mul_zero, add_zero, add_zero, add_zero] at h1
  have h5 := hinj _ _ (fun _ => hw.e_lt) (outs_le hw.o_le hw.o_le)
    (h1.trans (map_zero _).symm)
  have h6 : first w (argMove χ W 0 0 (fun _ => δ) w) ᵥ* P + δ = 0 := congrFun h5 0
  have h7 : argMove χ W 0 0 (fun _ => δ) w
      = fun g j => (fderiv ℝ (rowMap χ) w.e δ ᵥ* W) (g, j) := by
    funext g j
    rw [argMove, vecMul_zero, add_zero, Pi.zero_apply, add_zero]
  rw [h7, add_comm] at h6
  exact hw.seen δ h6

end SkipTable

variable {d n ρ : Type} [Fintype d] [Fintype n] [Fintype ρ]

/-- **An LSTM layer with a skip as the first layer of a network that reads words,** Proposition 8
(b): for large vocabularies nothing is flat but a change of basis of the word vectors, a motion of
all word vectors by the same row, and what the later layers let through. -/
theorem lstm_readsWordsSkip [DecidableEq d] [DecidableEq n] [DecidableEq ρ]
    {p : Slot (Peep × n → ℝ)} (hp : p.base = 0) (hp' : p.lin = 0)
    {read : Matrix n d ℝ → Matrix n ρ ℝ} (hread : AnalyticOnNhd ℝ read Set.univ)
    {write : Slot (Matrix n d ℝ)} {p₀ : write.Q} {ι : d → n}
    (hι : (write.val p₀).submatrix ι id = 1) (hrow : ∀ j, write.val p₀ j ≠ 0)
    (hK : ∃ K' : Matrix ρ n ℝ, K' * read (write.val p₀) = 1)
    {skip : Slot (Matrix d d ℝ)} {a₀ : skip.Q} (hA : skip.val a₀ = 1) {χ : Normalization}
    (hχ : χ.Pos) {k : Link} (hplain : k.plain → write.lin = 0) (htied : k.tied → skip.lin = 0) :
    (cellBlock (lstm p : Cells d n ρ) read write skip χ).ReadsWordsSkip k χ := by
  classical
  have hread' : Differentiable ℝ read := fun x => (hread x (Set.mem_univ _)).differentiableAt
  -- the weights of the gates
  have hP : ∀ k m, write.val p₀ (ι k) m = (1 : Matrix d d ℝ) k m := fun k m => by
    rw [← hι]
    rfl
  have hinj : Function.Injective ι := by
    intro k k' h
    by_contra hne
    have h2 := hP k k
    rw [h, hP, Matrix.one_apply_eq, Matrix.one_apply_ne (Ne.symm hne)] at h2
    exact zero_ne_one h2
  obtain ⟨c, y, hy, hyi, hdet⟩ := exists_columns_flr hinj
    fun hd => ⟨fun j => hrow j (Subsingleton.elim _ _)⟩
  have hQ : pick ι * write.val p₀ = 1 := by
    refine Matrix.ext fun k l => ?_
    rw [← hP]
    simp only [pick, Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  -- a bound for what the cells write
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ m : n → ℝ, (∀ j, |m j| ≤ 1) →
      ‖m ᵥ* write.val p₀‖ ≤ B := by
    let l := LinearMap.toContinuousLinearMap (Matrix.vecMulLinear (write.val p₀))
    refine ⟨‖l‖, norm_nonneg _, fun m hm => ?_⟩
    have h1 : ‖m‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 hm
    exact (l.le_opNorm m).trans (mul_le_of_le_one_right (norm_nonneg _) h1)
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = B + 1 := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; linarith
  have hbound : ∀ (e : d → ℝ) (m : n → ℝ), ‖e‖ < 1 → (∀ j, |m j| ≤ 1) →
      ‖e + m ᵥ* write.val p₀‖ < R := fun e m he hm => by
    have h1 := norm_add_le e (m ᵥ* write.val p₀)
    have h2 := hB m hm
    rw [hR]
    linarith
  refine ⟨Metric.closedBall 0 (R + B), isCompact_closedBall _ _, fun r hr hreg => ?_⟩
  have hreg' : ∀ (e : Matrix (Fin 2) d ℝ) (m : Matrix (Fin 2) n ℝ), (∀ t, ‖e t‖ < R) →
      (∀ t j, |m t j| ≤ 1) → Function.Injective (fderiv ℝ r.B (e + m * write.val p₀)) := by
    intro e m he hm
    refine hreg _ (mem_closedBall_zero_iff.2 ?_)
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun t => ?_
    exact (norm_add_le (e t) (m t ᵥ* write.val p₀)).trans (add_le_add (he t).le (hB _ (hm t)))
  -- there is a fine word
  have : Nonempty {w : Word d n // Fine χ (halfZ c) (write.val p₀) R w} :=
    ⟨⟨shut n 0, fun _ => one_ne_zero, fun j => by simp [shut], by simpa [shut] using hR0,
      seen_of_first (Moved.first_closed rfl)⟩⟩
  -- finitely many words are enough
  obtain ⟨n₀, hn₀⟩ := exists_words_finrank_le (T := Fin 2)
    (X := {w : Word d n // Fine χ (halfZ c) (write.val p₀) R w}) (D := d → ℝ)
    (M := Dir ρ p write skip r) (Y := r.Y)
    (fun a => skipStep p write skip r (halfZ c) (read (write.val p₀)) (write.val p₀) χ
      (1, Matrix.of fun t => (a t).1.e, nums fun t => (a t).1))
    (fun x δ hx => eq_zero_of_repeat_skip hp' hχ hreg' x.2 hx)
    (N := skipDirs p write skip r (halfZ c) (read (write.val p₀)) (write.val p₀) χ R)
    (fun δ η h => ⟨fun w => if hw : Fine χ (halfZ c) (write.val p₀) R w then δ ⟨w, hw⟩ else 0,
      fun a ha => by
        have h1 := h fun t => ⟨a t, ha t⟩
        have h2 : (Matrix.of fun t => if hw : Fine χ (halfZ c) (write.val p₀) R (a t)
            then δ ⟨a t, hw⟩ else 0) = Matrix.of fun t => δ ⟨a t, ha t⟩ :=
          congrArg Matrix.of (funext fun t => dite_eq_left (ha t))
        exact (congrArg (fun m => skipStep p write skip r (halfZ c) (read (write.val p₀))
          (write.val p₀) χ (1, Matrix.of fun t => (a t).e, nums a) (m, η)) h2).trans h1⟩)
  refine ⟨n₀, fun V _ _ hV => ?_⟩
  obtain ⟨w, hw⟩ := hn₀ V hV
  -- the table of these words, with independent numbers
  have h1 := hw (LinearMap.ker (skipWords p write skip r (halfZ c) (read (write.val p₀))
    (write.val p₀) χ V (1, Matrix.of fun v => (w v).1.e, fun i => num (w i.1).1 i.2.2 i.2.1)))
    fun x hx a => congrFun (LinearMap.mem_ker.1 hx) a
  have h2 := h1.trans (finrank_skipDirs_le hp' hχ hrow hK (hdet .f) hQ hr hbound hreg' hplain
    htied)
  -- a table with its true numbers, for large weights
  obtain ⟨E, lam, hlam, h3⟩ := exists_table_of_analytic hχ hy hyi
    (F := skipWords p write skip r (halfZ c) (read (write.val p₀)) (write.val p₀) χ V)
    (fun x q => analyticAt_skipWords hχ hr x q) h2
  refine ⟨E, ((lam • halfZ c, 0, 0, 0), p₀, a₀), ?_⟩
  refine ((finrank_wordPairs_skip hp hread' p₀ hA hχ hr c hlam E).trans h3).trans (le_of_eq ?_)
  congr

end LSTM
