import LSTM.Words.Defs
import LSTM.Cells.Lstm
import LinearHybrid.Words.Finite
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# An LSTM layer that reads words

Paper, Appendix C.2 and C.3, for the first layer of a network that reads words, an LSTM layer
without peephole weights and without a skip. "From now on a *word* is a word vector `e` together
with rows `i, f, o, z ∈ ℝ^{1 × n}`, where the entries of `o` lie in `[-1, 1]`. Let `x = i ⊙ z`. For
a sequence of two words `a, b` we have `m_1 = o_a tanh(x_a)`, `m_2 = o_b tanh(c)`, `c = f_b x_a +
x_b`."

The layer writes `m P`. The rows `ι` of `P` are those of the identity, no row of `P` is zero, and
the rows `m K` fill their space.

* `lstm_readsWords`: **such a layer has the property that the theorem on words needs.**
-/

namespace LSTM

open Matrix HyperLatent LinearHybrid Filter Topology
open scoped Matrix.Norms.Elementwise

section Words

variable {d n : Type} [Fintype n]

/-! ### Words and the motion of the outputs on two words -/

/-- A word: a word vector `e` with the numbers `i, f, o` of the gates and the content `x = i z` of
every cell. -/
private structure Word (d n : Type) where
  e : d → ℝ
  i : n → ℝ
  f : n → ℝ
  o : n → ℝ
  x : n → ℝ

/-- The motion of the content of a first word, when the arguments of the gates move by `α`. -/
private noncomputable def xi (α : Word d n → Gate → n → ℝ) (w : Word d n) (j : n) : ℝ :=
  (1 - w.i j) * w.x j * α w .i j + (w.i j - w.x j ^ 2 / w.i j) * α w .z j

/-- The output of a first word. -/
private noncomputable def out₁ (w : Word d n) (j : n) : ℝ := w.o j * Real.tanh (w.x j)

/-- The content after a second word `b`, if `a` is the first one. -/
private def cont₂ (a b : Word d n) (j : n) : ℝ := b.f j * a.x j + b.x j

/-- The output of a second word `b`, if `a` is the first one. -/
private noncomputable def out₂ (a b : Word d n) (j : n) : ℝ := b.o j * Real.tanh (cont₂ a b j)

/-- What the outputs of the first word add to the motion of the arguments of the second one. -/
private noncomputable def back (L : Gate → Matrix n n ℝ) (a : Word d n) (g : Gate) : n → ℝ :=
  out₁ a ᵥ* L g

/-- The motion of the output of the second word `b` behind the first word `a`. -/
private noncomputable def sec (α : Word d n → Gate → n → ℝ) (L : Gate → Matrix n n ℝ)
    (a b : Word d n) (j : n) : ℝ :=
  b.o j * (1 - b.o j) * Real.tanh (cont₂ a b j) * (α b .o j + back L a .o j)
    + b.o j * (1 - Real.tanh (cont₂ a b j) ^ 2)
      * (b.f j * (1 - b.f j) * a.x j * (α b .f j + back L a .f j) + b.f j * xi α a j + xi α b j
        + (1 - b.i j) * b.x j * back L a .i j + (b.i j - b.x j ^ 2 / b.i j) * back L a .z j)

/-- **What a flat direction does on all sequences of two good words.** The arguments of the gates
move by `α`, and the outputs that are read back by `L`. There are good words with any word vector,
any numbers `f` and `o ≠ 0` and any content, and their numbers `i` can be varied a little; words
with equal outputs move them, times `P`, by the same amount; and `α` is a function of the word
vector where it does not move the forget gates. -/
private structure Still (P : Matrix n d ℝ) (Good : Word d n → Prop)
    (α : Word d n → Gate → n → ℝ) (L : Gate → Matrix n n ℝ) : Prop where
  row : ∀ j, P j ≠ 0
  ex : ∀ (e : d → ℝ) (f o x : n → ℝ), (∀ j, o j ≠ 0) → (∀ j, |o j| ≤ 1) → ∃ (i : n → ℝ) (ε : ℝ),
    0 < ε ∧ ∀ i' : n → ℝ, (∀ j, |i' j - i j| < ε) → (∀ j, i' j ≠ 0) ∧ Good ⟨e, i', f, o, x⟩
  same : ∀ a b a' b', Good a → Good b → Good a' → Good b' → out₁ a = out₁ a' →
    out₂ a b = out₂ a' b' → sec α L a b ᵥ* P = sec α L a' b' ᵥ* P
  det : ∀ w w', w.e = w'.e → (∀ j, α w .f j = 0) → (∀ j, α w' .f j = 0) → α w = α w'

/-- If `i ↦ (1 - i) x A + (i - x² / i) B` is constant near a point, then `A = B = 0`. -/
private theorem eq_zero_of_vary {x A B i ε : ℝ} (hx : x ≠ 0) (hε : 0 < ε)
    (h : ∀ i', |i' - i| < ε → i' ≠ 0 ∧ (1 - i') * x * A + (i' - x ^ 2 / i') * B
      = (1 - i) * x * A + (i - x ^ 2 / i) * B) : A = 0 ∧ B = 0 := by
  obtain ⟨h0, -⟩ := h i (by simpa using hε)
  -- the quotient of the difference by `i' - i`
  have h1 : ∀ i', |i' - i| < ε → i' ≠ i → i' ≠ 0 ∧ -(x * A) + B + x ^ 2 * B / (i * i') = 0 := by
    intro i' hi' hne
    obtain ⟨h2, h3⟩ := h i' hi'
    refine ⟨h2, (mul_eq_zero.1 (show (i' - i) * (-(x * A) + B + x ^ 2 * B / (i * i')) = 0 from
      ?_)).resolve_left (sub_ne_zero.2 hne)⟩
    have h4 : (i' - i) * (-(x * A) + B + x ^ 2 * B / (i * i'))
        = ((1 - i') * x * A + (i' - x ^ 2 / i') * B)
          - ((1 - i) * x * A + (i - x ^ 2 / i) * B) := by
      field_simp
      ring
    rw [h4, h3, sub_self]
  obtain ⟨a1, a2⟩ := h1 (i + ε / 2) (by rw [add_sub_cancel_left, abs_of_pos] <;> linarith)
    (by simpa using hε.ne')
  obtain ⟨b1, b2⟩ := h1 (i + ε / 3) (by rw [add_sub_cancel_left, abs_of_pos] <;> linarith)
    (by simpa using hε.ne')
  have h5 : B = 0 := by
    have h6 : x ^ 2 * B / (i * (i + ε / 2)) = x ^ 2 * B / (i * (i + ε / 3)) := by linarith
    have h7 : x ^ 2 * B * ε = 0 := by
      rw [div_eq_div_iff (mul_ne_zero h0 a1) (mul_ne_zero h0 b1)] at h6
      have h8 : i * (x ^ 2 * B * ε) = 0 := by linear_combination (-6 : ℝ) * h6
      exact (mul_eq_zero.1 h8).resolve_left h0
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h7).resolve_right hε.ne')).resolve_left
      (pow_ne_zero 2 hx)
  refine ⟨?_, h5⟩
  rw [h5, mul_zero, zero_div, add_zero, add_zero, neg_eq_zero] at a2
  exact (mul_eq_zero.1 a2).resolve_left hx

namespace Still

variable {P : Matrix n d ℝ} {Good : Word d n → Prop} {α : Word d n → Gate → n → ℝ}
  {L : Gate → Matrix n n ℝ}

/-- The factor `1 - tanh²` is not zero. -/
private theorem slope_ne (x : ℝ) : 1 - Real.tanh x ^ 2 ≠ 0 := (one_sub_tanh_sq_pos_lstm x).ne'

/-- Two motions that differ only at the cell `k` are equal there, too. -/
private theorem eq_at (h : Still P Good α L) {u v : n → ℝ} (huv : u ᵥ* P = v ᵥ* P) (k : n)
    (hoff : ∀ j, j ≠ k → u j = v j) : u k = v k := by
  classical
  have h1 : (u - v) ᵥ* P = 0 := by rw [sub_vecMul, huv, sub_self]
  by_contra hne
  refine h.row k (funext fun l => ?_)
  have h2 := congrFun h1 l
  simp only [vecMul, dotProduct, Pi.sub_apply, Pi.zero_apply] at h2
  rw [Finset.sum_eq_single k (fun j _ hj => by rw [hoff j hj, sub_self, zero_mul])
    (fun hk => absurd (Finset.mem_univ k) hk)] at h2
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hne)

/-- A good word with the given word vector, numbers and content. -/
private theorem word (h : Still P Good α L) (e : d → ℝ) (f x : n → ℝ) :
    ∃ i, Good ⟨e, i, f, fun _ => 1, x⟩ := by
  obtain ⟨i, ε, hε, h1⟩ := h.ex e f (fun _ => 1) x (fun _ => one_ne_zero) (fun _ => by simp)
  exact ⟨i, (h1 i fun j => by simpa using hε).2⟩

/-- The motion of the output of an open word. -/
private theorem sec_open (a : Word d n) {b : Word d n} (hb : b.o = fun _ => 1) (j : n) :
    sec α L a b j = (1 - Real.tanh (cont₂ a b j) ^ 2)
      * (b.f j * (1 - b.f j) * a.x j * (α b .f j + back L a .f j) + b.f j * xi α a j + xi α b j
        + (1 - b.i j) * b.x j * back L a .i j + (b.i j - b.x j ^ 2 / b.i j) * back L a .z j) := by
  have h1 : b.o j = 1 := by rw [hb]
  rw [sec, h1]
  ring

/-- Step 1: open words with the same content have the same motion of their content. -/
private theorem xi_eq (h : Still P Good α L) {a a' : Word d n} (ha : Good a) (ha' : Good a')
    (ho : a.o = fun _ => 1) (ho' : a'.o = fun _ => 1) (hx : a.x = a'.x) (k : n) :
    xi α a k = xi α a' k := by
  classical
  obtain ⟨i, hb⟩ := h.word 0 (fun j => if j = k then 1 else 0) 0
  obtain ⟨b, hbe⟩ : ∃ b : Word d n, b = ⟨0, i, fun j => if j = k then 1 else 0, fun _ => 1, 0⟩ :=
    ⟨_, rfl⟩
  rw [← hbe] at hb
  have hbo : b.o = fun _ => 1 := by rw [hbe]
  have hbf : ∀ j, b.f j = if j = k then 1 else 0 := fun j => by rw [hbe]
  have h1 : out₁ a = out₁ a' := funext fun j => by rw [out₁, out₁, ho, ho', hx]
  have h2 : ∀ j, cont₂ a b j = cont₂ a' b j := fun j => by rw [cont₂, cont₂, hx]
  have h3 := h.same a b a' b ha hb ha' hb h1 (funext fun j => by rw [out₂, out₂, h2])
  have h4 : ∀ g, back L a g = back L a' g := fun g => by rw [back, back, h1]
  have h5 := h.eq_at h3 k fun j hj => by
    rw [sec_open _ hbo, sec_open _ hbo, h2, h4, h4, h4, hbf, ite_eq_right hj]
    ring
  rw [sec_open _ hbo, sec_open _ hbo, h2, h4, h4, h4, hbf, ite_eq_left rfl] at h5
  have h6 := mul_left_cancel₀ (slope_ne _) h5
  linarith

/-- What is read back vanishes if it does so behind all open words. -/
private theorem read_eq_zero (h : Still P Good α L) {g : Gate} {k : n}
    (hk : ∀ a, Good a → (a.o = fun _ => 1) → back L a g k = 0) (l : n) : L g l k = 0 := by
  classical
  obtain ⟨i, ha⟩ := h.word 0 0 (fun j => if j = l then 1 else 0)
  have h1 := hk _ ha rfl
  simp only [back, out₁, vecMul, dotProduct, one_mul] at h1
  rw [Finset.sum_eq_single l (fun j _ hj => by rw [ite_eq_right hj, Real.tanh_zero, zero_mul])
    (fun hk => absurd (Finset.mem_univ l) hk), ite_eq_left rfl] at h1
  exact (mul_eq_zero.1 h1).resolve_left (tanh_pos_lstm one_pos).ne'

/-- Step 2: the input gates and the new contents do not read back the outputs. -/
private theorem read_i_z (h : Still P Good α L) (l k : n) : L .i l k = 0 ∧ L .z l k = 0 := by
  classical
  have key : ∀ a, Good a → (a.o = fun _ => 1) → back L a .i k = 0 ∧ back L a .z k = 0 := by
    intro a ha ho
    obtain ⟨i, ε, hε, h1⟩ := h.ex 0 0 (fun _ => 1) (fun _ => 1) (fun _ => one_ne_zero)
      (fun _ => by simp)
    refine eq_zero_of_vary (i := i k) one_ne_zero hε fun i' hi' => ?_
    have hi1 : ∀ j, |i j - i j| < ε := fun j => by simpa using hε
    have hi2 : ∀ j, |(if j = k then i' else i j) - i j| < ε := fun j => by
      by_cases hj : j = k
      · rw [ite_eq_left hj, hj]
        exact hi'
      · rw [ite_eq_right hj]
        exact hi1 j
    obtain ⟨-, g1⟩ := h1 _ hi1
    obtain ⟨n2, g2⟩ := h1 _ hi2
    refine ⟨by simpa using n2 k, ?_⟩
    obtain ⟨b, hb⟩ : ∃ b : Word d n, b = ⟨0, i, 0, fun _ => 1, fun _ => 1⟩ := ⟨_, rfl⟩
    obtain ⟨b', hb'⟩ : ∃ b : Word d n,
      b = ⟨0, fun j => if j = k then i' else i j, 0, fun _ => 1, fun _ => 1⟩ := ⟨_, rfl⟩
    rw [← hb] at g1
    rw [← hb'] at g2
    have bo : b.o = fun _ => 1 := by rw [hb]
    have bo' : b'.o = fun _ => 1 := by rw [hb']
    have hc : ∀ j, cont₂ a b' j = cont₂ a b j := fun j => by rw [cont₂, cont₂, hb, hb']
    have hxi : ∀ j, xi α b' j = xi α b j := h.xi_eq g2 g1 bo' bo (by rw [hb, hb'])
    have bf : ∀ j, b.f j = 0 := fun j => by rw [hb]; rfl
    have bf' : ∀ j, b'.f j = 0 := fun j => by rw [hb']; rfl
    have bx : ∀ j, b.x j = 1 := fun j => by rw [hb]
    have bx' : ∀ j, b'.x j = 1 := fun j => by rw [hb']
    have bi : ∀ j, b.i j = i j := fun j => by rw [hb]
    have bi' : ∀ j, b'.i j = if j = k then i' else i j := fun j => by rw [hb']
    have h3 := h.same a b' a b ha g2 ha g1 rfl (funext fun j => by rw [out₂, out₂, hc, bo, bo'])
    have h5 := h.eq_at h3 k fun j hj => by
      rw [sec_open _ bo, sec_open _ bo', hc, bf, bf', hxi, bx, bx', bi, bi', ite_eq_right hj]
      ring
    rw [sec_open _ bo, sec_open _ bo', hc, bf, bf', hxi, bx, bx', bi, bi', ite_eq_left rfl] at h5
    have h6 := mul_left_cancel₀ (slope_ne _) h5
    linarith
  exact ⟨h.read_eq_zero (fun a ha ho => (key a ha ho).1) l,
    h.read_eq_zero (fun a ha ho => (key a ha ho).2) l⟩

/-- The input gates and the new contents do not move with the outputs before them. -/
private theorem back_i_z (h : Still P Good α L) (a : Word d n) (k : n) :
    back L a .i k = 0 ∧ back L a .z k = 0 := by
  constructor
  · exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (h.read_i_z l k).1
  · exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (h.read_i_z l k).2

/-- The motion of the output of an open word, after step 2. -/
private theorem sec_open' (h : Still P Good α L) (a : Word d n) {b : Word d n}
    (hb : b.o = fun _ => 1) (j : n) :
    sec α L a b j = (1 - Real.tanh (cont₂ a b j) ^ 2)
      * (b.f j * (1 - b.f j) * a.x j * (α b .f j + back L a .f j) + b.f j * xi α a j
        + xi α b j) := by
  rw [sec_open a hb, (h.back_i_z a j).1, (h.back_i_z a j).2]
  ring

/-- Step 3: the motion of the content of an open word is, for every cell, an additive function of
the content of this cell. -/
private theorem exists_additive (h : Still P Good α L) : ∃ X : n → ℝ → ℝ,
    (∀ a, Good a → (a.o = fun _ => 1) → ∀ k, xi α a k = X k (a.x k)) ∧
      ∀ k s t, X k (s + t) = X k s + X k t := by
  classical
  -- behind an open word `a` stands a word that keeps the content of the cell `k`
  have h1 : ∀ (k : n) (t : ℝ), ∃ b b' : Word d n, Good b ∧ Good b' ∧ (b.o = fun _ => 1) ∧
      (b'.o = fun _ => 1) ∧ (∀ j, b.f j = 0) ∧ (∀ j, b'.f j = if j = k then 1 else 0) ∧
      (∀ j, b.x j = if j = k then t else 0) ∧ ∀ j, b'.x j = 0 := by
    intro k t
    obtain ⟨i, g⟩ := h.word 0 0 (fun j => if j = k then t else 0)
    obtain ⟨i', g'⟩ := h.word 0 (fun j => if j = k then 1 else 0) 0
    exact ⟨_, _, g, g', rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have h2 : ∀ (k : n) (a a' : Word d n), Good a → Good a' → (a.o = fun _ => 1) →
      (a'.o = fun _ => 1) → a.x k = a'.x k → xi α a k = xi α a' k := by
    intro k a a' ha ha' ho ho' hx
    obtain ⟨b, b', g, g', bo, bo', bf, bf', bx, bx'⟩ := h1 k (a.x k)
    have hc : ∀ a₁ : Word d n, a₁.x k = a.x k → ∀ j, cont₂ a₁ b' j = cont₂ a₁ b j := by
      intro a₁ h3 j
      rw [cont₂, cont₂, bf, bf', bx, bx']
      split_ifs with hj
      · rw [hj, h3]
        ring
      · ring
    have hs : ∀ a₁, Good a₁ → a₁.x k = a.x k → sec α L a₁ b' ᵥ* P = sec α L a₁ b ᵥ* P :=
      fun a₁ g₁ h3 => h.same _ _ _ _ g₁ g' g₁ g rfl
        (funext fun j => by rw [out₂, out₂, hc a₁ h3, bo, bo'])
    have h4 : sec α L a b = sec α L a' b := funext fun j => by
      rw [h.sec_open' _ bo, h.sec_open' _ bo, cont₂, cont₂, bf]
      ring_nf
    have h5 := (hs a ha rfl).trans ((congrArg (· ᵥ* P) h4).trans (hs a' ha' hx.symm).symm)
    have hc' : ∀ j, cont₂ a b' j = cont₂ a' b' j := by
      intro j
      rw [hc a rfl, hc a' hx.symm, cont₂, cont₂, bf, zero_mul, zero_mul]
    have h6 := h.eq_at h5 k fun j hj => by
      rw [h.sec_open' _ bo', h.sec_open' _ bo', hc', bf', ite_eq_right hj]
      ring
    rw [h.sec_open' _ bo', h.sec_open' _ bo', hc', bf', ite_eq_left rfl] at h6
    have h7 := mul_left_cancel₀ (slope_ne _) h6
    linarith
  -- one open word for every content
  choose I hI using fun (k : n) (s : ℝ) => h.word 0 0 (fun j => if j = k then s else 0)
  refine ⟨fun k s => xi α ⟨0, I k s, 0, fun _ => 1, fun j => if j = k then s else 0⟩ k,
    fun a ha ho k => h2 k _ _ ha (hI k _) ho rfl (ite_eq_left rfl).symm, fun k s t => ?_⟩
  obtain ⟨b, -, g, -, bo, -, bf, -, bx, -⟩ := h1 k (s + t)
  obtain ⟨i', g'⟩ := h.word 0 (fun j => if j = k then 1 else 0) (fun j => if j = k then t else 0)
  obtain ⟨b', hb'⟩ : ∃ b' : Word d n, b' = ⟨0, i', fun j => if j = k then 1 else 0, fun _ => 1,
    fun j => if j = k then t else 0⟩ := ⟨_, rfl⟩
  rw [← hb'] at g'
  have bo' : b'.o = fun _ => 1 := by rw [hb']
  have bf' : ∀ j, b'.f j = if j = k then 1 else 0 := fun j => by rw [hb']
  have bx' : ∀ j, b'.x j = if j = k then t else 0 := fun j => by rw [hb']
  obtain ⟨a, ha⟩ : ∃ a : Word d n, a = ⟨0, I k s, 0, fun _ => 1, fun j => if j = k then s else 0⟩ :=
    ⟨_, rfl⟩
  have ga : Good a := ha ▸ hI k s
  have ao : a.o = fun _ => 1 := by rw [ha]
  have ax : a.x k = s := by rw [ha]; exact ite_eq_left rfl
  have hc : ∀ j, cont₂ a b' j = cont₂ a b j := by
    intro j
    rw [cont₂, cont₂, bf, bf', bx, bx']
    split_ifs with hj
    · rw [hj, ax]
      ring
    · ring
  have h3 := h.eq_at (h.same a b' a b ga g' ga g rfl
    (funext fun j => by rw [out₂, out₂, hc, bo, bo'])) k fun j hj => by
      rw [h.sec_open' _ bo, h.sec_open' _ bo', hc, bf, bf', ite_eq_right hj,
        h2 j b b' g g' bo bo' (by rw [bx, bx', ite_eq_right hj, ite_eq_right hj])]
      ring
  rw [h.sec_open' _ bo, h.sec_open' _ bo', hc, bf, bf', ite_eq_left rfl] at h3
  have h4 := mul_left_cancel₀ (slope_ne _) h3
  have h5 := h2 k b _ g (hI k (s + t)) bo rfl (by simp [bx])
  have h6 := h2 k b' _ g' (hI k t) bo' rfl (by simp [bx'])
  rw [ha, h5, h6] at h4
  linarith

/-- Step 4: behind an open word, the forget gates with the numbers `0`, `1` and `2` give an equation
for the motion of their arguments. -/
private theorem forget_eq (h : Still P Good α L) {a b : Word d n} (ha : Good a) (hb : Good b)
    (ho : a.o = fun _ => 1) (hbo : b.o = fun _ => 1)
    (hf : ∀ j, b.f j = 0 ∨ b.f j = 1 ∨ b.f j = 2) :
    (fun j => (1 - Real.tanh (cont₂ a b j) ^ 2)
      * (b.f j * (1 - b.f j) * a.x j * (α b .f j + back L a .f j))) ᵥ* P = 0 := by
  obtain ⟨X, hX, hadd⟩ := h.exists_additive
  obtain ⟨i, g⟩ := h.word 0 0 (cont₂ a b)
  obtain ⟨b', hb'⟩ : ∃ b' : Word d n, b' = ⟨0, i, 0, fun _ => 1, cont₂ a b⟩ := ⟨_, rfl⟩
  rw [← hb'] at g
  have bo' : b'.o = fun _ => 1 := by rw [hb']
  have bf' : ∀ j, b'.f j = 0 := fun j => by rw [hb']; rfl
  have bx' : ∀ j, b'.x j = cont₂ a b j := fun j => by rw [hb']
  have hc : ∀ j, cont₂ a b' j = cont₂ a b j := fun j => by
    rw [cont₂, bf', bx', zero_mul, zero_add]
  have h1 := h.same a b a b' ha hb ha g rfl (funext fun j => by rw [out₂, out₂, hc, hbo, bo'])
  have h2 : (fun j => (1 - Real.tanh (cont₂ a b j) ^ 2)
      * (b.f j * (1 - b.f j) * a.x j * (α b .f j + back L a .f j)))
        = sec α L a b - sec α L a b' := by
    funext j
    have h0 : X j 0 = 0 := by
      have h3 := hadd j 0 0
      rw [add_zero] at h3
      linarith
    have h3 : X j (cont₂ a b j) = b.f j * X j (a.x j) + X j (b.x j) := by
      rw [cont₂, hadd]
      rcases hf j with h4 | h4 | h4
      · rw [h4, zero_mul, zero_mul, h0]
      · rw [h4, one_mul, one_mul]
      · rw [h4, two_mul, two_mul, hadd]
    rw [Pi.sub_apply, h.sec_open' _ hbo, h.sec_open' _ bo', hc, bf', hX a ha ho, hX b hb hbo,
      hX b' g bo', bx', h3]
    ring
  rw [h2, sub_vecMul, h1, sub_self]

/-- Step 4 (i): the forget gates do not read back the outputs. -/
private theorem read_f (h : Still P Good α L) (l k : n) : L .f l k = 0 := by
  classical
  obtain ⟨i, hb⟩ := h.word 0 (fun j => if j = k then 2 else 0) 0
  obtain ⟨b, hbe⟩ : ∃ b : Word d n, b = ⟨0, i, fun j => if j = k then 2 else 0, fun _ => 1, 0⟩ :=
    ⟨_, rfl⟩
  rw [← hbe] at hb
  have hbo : b.o = fun _ => 1 := by rw [hbe]
  have hbf : ∀ j, b.f j = if j = k then 2 else 0 := fun j => by rw [hbe]
  -- the motion of the argument at the cell `k`
  have h1 : ∀ x : n → ℝ, x k ≠ 0 →
      α b .f k + ((fun j => Real.tanh (x j)) ᵥ* L .f) k = 0 := by
    intro x hx
    obtain ⟨i', ha⟩ := h.word 0 0 x
    have h2 := h.forget_eq ha hb rfl hbo fun j => by
      rw [hbf]
      split_ifs
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    have h3 := h.eq_at (h2.trans (zero_vecMul P).symm) k fun j hj => by
      rw [hbf, ite_eq_right hj]
      simp
    simp only [hbf, ite_true, Pi.zero_apply] at h3
    have h4 := (mul_eq_zero.1 h3).resolve_left (slope_ne _)
    have h5 := (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (by norm_num) hx)
    have h6 : out₁ (⟨0, i', 0, fun _ => 1, x⟩ : Word d n) = fun j => Real.tanh (x j) :=
      funext fun j => one_mul _
    rwa [back, h6] at h5
  have ht := (tanh_pos_lstm one_pos).ne'
  -- a row with one entry, and its negative
  have h2 : ∀ (y : ℝ), ((fun j => Real.tanh ((if j = k then y else 0 : ℝ))) ᵥ* L .f) k
      = Real.tanh y * L .f k k := by
    intro y
    simp only [vecMul, dotProduct]
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [ite_eq_right hj, Real.tanh_zero, zero_mul])
      (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left rfl]
  have h3 := h1 (fun j => if j = k then 1 else 0) (by simp)
  have h4 := h1 (fun j => if j = k then -1 else 0) (by simp)
  rw [h2] at h3 h4
  rw [Real.tanh_neg] at h4
  have h5 : α b .f k = 0 := by linarith
  have h6 : L .f k k = 0 := (mul_eq_zero.1 (show Real.tanh 1 * L .f k k = 0 by
    linarith)).resolve_left ht
  by_cases hl : l = k
  · rw [hl, h6]
  · -- a row with two entries
    have h7 := h1 (fun j => if j = k then 1 else if j = l then 1 else 0) (by simp)
    have h8 : ((fun j => Real.tanh ((if j = k then 1 else if j = l then 1 else 0 : ℝ))) ᵥ* L .f) k
        = Real.tanh 1 * L .f k k + Real.tanh 1 * L .f l k := by
      simp only [vecMul, dotProduct]
      rw [Fintype.sum_eq_add k l (Ne.symm hl) (fun j hj => by
        rw [ite_eq_right hj.1, ite_eq_right hj.2, Real.tanh_zero, zero_mul]), ite_eq_left rfl,
        ite_eq_right hl, ite_eq_left rfl]
    rw [h8, h5, h6, mul_zero, zero_add, zero_add] at h7
    exact (mul_eq_zero.1 h7).resolve_left ht

/-- The forget gates do not move with the outputs before them. -/
private theorem back_f (h : Still P Good α L) (a : Word d n) (k : n) : back L a .f k = 0 :=
  Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (h.read_f l k)

/-- Step 4 (ii): the arguments of the forget gates stand still at open words with `f = 2`. -/
private theorem arg_f (h : Still P Good α L) {b : Word d n} (hb : Good b)
    (hbo : b.o = fun _ => 1) (hbf : ∀ j, b.f j = 2) (k : n) : α b .f k = 0 := by
  classical
  obtain ⟨i', ha⟩ := h.word 0 0 (fun j => if j = k then 1 else 0)
  have h2 := h.forget_eq ha hb rfl hbo fun j => Or.inr (Or.inr (hbf j))
  have h3 := h.eq_at (h2.trans (zero_vecMul P).symm) k fun j hj => by
    simp [ite_eq_right hj]
  simp only [hbf, ite_true, Pi.zero_apply, h.back_f] at h3
  have h4 := (mul_eq_zero.1 h3).resolve_left (slope_ne _)
  have h5 : (2 * (1 - 2) * 1 : ℝ) * α b .f k = 0 := by simpa using h4
  exact (mul_eq_zero.1 h5).resolve_left (by norm_num)

/-- Step 5: at every word vector there is an open word whose arguments of `i`, `f` and `z` stand
still, and the contents of all open words stand still. -/
private theorem open_still (h : Still P Good α L) :
    (∀ e, ∃ b, b.e = e ∧ Good b ∧ (b.o = fun _ => 1) ∧ (∀ j, b.f j = 2) ∧
      ∀ j, α b .f j = 0 ∧ α b .i j = 0 ∧ α b .z j = 0) ∧
    ∀ a, Good a → (a.o = fun _ => 1) → ∀ k, xi α a k = 0 := by
  classical
  obtain ⟨X, hX, hadd⟩ := h.exists_additive
  have key : ∀ (e : d → ℝ) (s : ℝ), s ≠ 0 → ∃ b, b.e = e ∧ Good b ∧ (b.o = fun _ => 1) ∧
      (∀ j, b.f j = 2) ∧ (∀ j, b.x j = s) ∧
        ∀ j, α b .f j = 0 ∧ α b .i j = 0 ∧ α b .z j = 0 := by
    intro e s hs
    obtain ⟨i, ε, hε, h1⟩ := h.ex e (fun _ => 2) (fun _ => 1) (fun _ => s) (fun _ => one_ne_zero)
      (fun _ => by simp)
    obtain ⟨-, g⟩ := h1 i fun j => by simpa using hε
    refine ⟨_, rfl, g, rfl, fun _ => rfl, fun _ => rfl, fun k => ?_⟩
    have hf := h.arg_f g rfl fun _ => rfl
    refine ⟨hf k, eq_zero_of_vary (i := i k) hs hε fun i' hi' => ?_⟩
    obtain ⟨n2, g2⟩ := h1 (fun j => if j = k then i' else i j) fun j => by
      by_cases hj : j = k
      · rw [hj]
        simpa using hi'
      · simpa [hj] using hε
    refine ⟨by simpa using n2 k, ?_⟩
    have h2 := (hX _ g2 rfl k).trans (hX _ g rfl k).symm
    have hf' := h.arg_f g2 rfl fun _ => rfl
    have h3 := h.det _ _ (by rfl) hf' hf
    rw [xi, xi, h3] at h2
    simpa using h2
  refine ⟨fun e => ?_, fun a ha ho k => ?_⟩
  · obtain ⟨b, h1, h2, h3, h4, -, h5⟩ := key e 1 one_ne_zero
    exact ⟨b, h1, h2, h3, h4, h5⟩
  · rw [hX a ha ho]
    by_cases hs : a.x k = 0
    · have h3 := hadd k 0 0
      rw [add_zero] at h3
      rw [hs]
      linarith
    · obtain ⟨b, -, h2, h3, -, h4, h5⟩ := key 0 (a.x k) hs
      have h6 := hX b h2 h3 k
      rw [h4] at h6
      rw [← h6, xi, (h5 k).2.1, (h5 k).2.2, mul_zero, mul_zero, add_zero]

/-- Behind any good word, nothing moves at an open word with `f = 0`. -/
private theorem sec_closed (h : Still P Good α L) (a : Word d n) {b : Word d n} (hb : Good b)
    (hbo : b.o = fun _ => 1) (hbf : ∀ j, b.f j = 0) : sec α L a b = 0 := by
  funext j
  rw [h.sec_open' a hbo, hbf, h.open_still.2 b hb hbo]
  simp

/-- Step 6 (i): the contents of all good words stand still. -/
private theorem xi_eq_zero (h : Still P Good α L) {b : Word d n} (hb : Good b) (k : n) :
    xi α b k = 0 := by
  classical
  obtain ⟨i₁, g₁⟩ := h.word 0 (fun j => if j = k then 1 else 0)
    (fun j => if j = k then -(b.x k) else 0)
  obtain ⟨i₂, g₂⟩ := h.word 0 0 0
  have h1 := h.same b _ b _ hb g₁ hb g₂ rfl (funext fun j => by
    simp only [out₂, cont₂, Pi.zero_apply, zero_mul, add_zero]
    split_ifs with hj
    · rw [hj, one_mul, one_mul, one_mul, add_neg_cancel]
    · rw [zero_mul, add_zero])
  rw [h.sec_closed b g₂ rfl fun _ => rfl] at h1
  have h2 := h.eq_at h1 k fun j hj => by
    rw [h.sec_open' _ rfl, h.open_still.2 _ g₁ rfl]
    simp [hj]
  rw [h.sec_open' _ rfl, h.open_still.2 _ g₁ rfl] at h2
  have h3 := (mul_eq_zero.1 h2).resolve_left (slope_ne _)
  simpa using h3

/-- Half of a value of `tanh` is a value of `tanh`. -/
private theorem exists_tanh_half (x : ℝ) : ∃ y, Real.tanh y = 1 / 2 * Real.tanh x := by
  have h1 : Real.tanh x < 1 := Real.tanh_lt_one x
  have h2 : -1 < Real.tanh x := Real.neg_one_lt_tanh x
  exact ⟨Real.artanh (1 / 2 * Real.tanh x), Real.tanh_artanh ⟨by linarith, by linarith⟩⟩

/-- Step 6: a word `b` with the numbers `o = 1`, but `1/2` at the cell `k`, stands behind an open
word `a` with the same motion as if nothing moved. -/
private theorem half_eq (h : Still P Good α L) {a b : Word d n} (ha : Good a) (hb : Good b)
    {k : n} (hk : b.o k = 1 / 2) (hj : ∀ j, j ≠ k → b.o j = 1) : sec α L a b ᵥ* P = 0 := by
  have h1 : ∀ j, ∃ y, Real.tanh y = b.o j * Real.tanh (cont₂ a b j) := by
    intro j
    by_cases hj' : j = k
    · rw [hj', hk]
      exact exists_tanh_half _
    · rw [hj j hj', one_mul]
      exact ⟨_, rfl⟩
  choose y hy using h1
  obtain ⟨i, g⟩ := h.word 0 0 y
  have h2 := h.same a b a _ ha hb ha g rfl (funext fun j => by
    simp only [out₂, cont₂, Pi.zero_apply, zero_mul, zero_add, one_mul]
    exact (hy j).symm)
  rw [h2, h.sec_closed a g rfl fun _ => rfl, zero_vecMul]

/-- The motion of the output of a second word, when all contents stand still. -/
private theorem sec_good (h : Still P Good α L) {a b : Word d n} (ha : Good a) (hb : Good b)
    (j : n) : sec α L a b j
      = b.o j * (1 - b.o j) * Real.tanh (cont₂ a b j) * (α b .o j + back L a .o j)
        + b.o j * (1 - Real.tanh (cont₂ a b j) ^ 2)
          * (b.f j * (1 - b.f j) * a.x j * α b .f j) := by
  rw [sec, h.xi_eq_zero ha, h.xi_eq_zero hb, h.back_f, (h.back_i_z a j).1, (h.back_i_z a j).2]
  ring

/-- Step 6 (ii): the output gates do not read back the outputs. -/
private theorem read_o (h : Still P Good α L) (l k : n) : L .o l k = 0 := by
  classical
  have ho : ∀ j, (if j = k then 1 / 2 else 1 : ℝ) ≠ 0 := fun j => by split_ifs <;> norm_num
  have ho' : ∀ j, |(if j = k then 1 / 2 else 1 : ℝ)| ≤ 1 := fun j => by
    split_ifs <;> norm_num [abs_le]
  obtain ⟨i, ε, hε, h1⟩ := h.ex 0 0 (fun j => if j = k then 1 / 2 else 1) (fun _ => 1) ho ho'
  obtain ⟨-, g⟩ := h1 i fun j => by simpa using hε
  obtain ⟨b, hb⟩ : ∃ b : Word d n,
    b = ⟨0, i, 0, fun j => if j = k then 1 / 2 else 1, fun _ => 1⟩ := ⟨_, rfl⟩
  rw [← hb] at g
  have bo : ∀ j, b.o j = if j = k then 1 / 2 else 1 := fun j => by rw [hb]
  have bf : ∀ j, b.f j = 0 := fun j => by rw [hb]; rfl
  have bx : ∀ j, b.x j = 1 := fun j => by rw [hb]
  have h2 : ∀ a, Good a → α b .o k + back L a .o k = 0 := by
    intro a ha
    have h3 := h.half_eq ha g (k := k) (by rw [bo, ite_eq_left rfl])
      (fun j hj => by rw [bo, ite_eq_right hj])
    have h4 := h.eq_at (h3.trans (zero_vecMul P).symm) k fun j hj => by
      rw [h.sec_good ha g, bf, bo, ite_eq_right hj]
      simp
    rw [h.sec_good ha g, bf, bo, ite_eq_left rfl, cont₂, bf, bx, zero_mul, zero_add] at h4
    have h5 := (tanh_pos_lstm one_pos).ne'
    simp only [Pi.zero_apply, zero_mul, mul_zero, add_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (by norm_num) h5)
  have h3 : α b .o k = 0 := by
    obtain ⟨i', ha⟩ := h.word 0 0 0
    have h4 := h2 _ ha
    have h5 : back L (⟨0, i', 0, fun _ => 1, 0⟩ : Word d n) .o k = 0 :=
      Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left (by simp [out₁]) _
    rwa [h5, add_zero] at h4
  exact h.read_eq_zero (fun a ha _ => by simpa [h3] using h2 a ha) l

/-- Step 6 (iii): at every word vector and every cell `k` there is a word at which the arguments of
the forget gates and that of the output gate of `k` stand still. -/
private theorem arg_o (h : Still P Good α L) (e : d → ℝ) (k : n) :
    ∃ b, b.e = e ∧ (∀ j, α b .f j = 0) ∧ α b .o k = 0 := by
  classical
  have ho : ∀ j, (if j = k then 1 / 2 else 1 : ℝ) ≠ 0 := fun j => by split_ifs <;> norm_num
  have ho' : ∀ j, |(if j = k then 1 / 2 else 1 : ℝ)| ≤ 1 := fun j => by
    split_ifs <;> norm_num [abs_le]
  obtain ⟨i, ε, hε, h1⟩ := h.ex e (fun _ => 2) (fun j => if j = k then 1 / 2 else 1)
    (fun _ => 1) ho ho'
  obtain ⟨-, g⟩ := h1 i fun j => by simpa using hε
  obtain ⟨b, hb⟩ : ∃ b : Word d n,
    b = ⟨e, i, fun _ => 2, fun j => if j = k then 1 / 2 else 1, fun _ => 1⟩ := ⟨_, rfl⟩
  rw [← hb] at g
  have bo : ∀ j, b.o j = if j = k then 1 / 2 else 1 := fun j => by rw [hb]
  have bo' : ∀ j, b.o j ≠ 0 := fun j => by rw [bo]; exact ho j
  have bf : ∀ j, b.f j = 2 := fun j => by rw [hb]
  have bx : ∀ j, b.x j = 1 := fun j => by rw [hb]
  have hbk : ∀ a : Word d n, back L a .o k = 0 := fun a =>
    Finset.sum_eq_zero fun l _ => mul_eq_zero_of_right _ (h.read_o l k)
  have h2 := fun a (ha : Good a) => (h.half_eq ha g (k := k) (by rw [bo, ite_eq_left rfl])
      (fun j hj => by rw [bo, ite_eq_right hj])).trans (zero_vecMul P).symm
  -- behind a word without content
  have h3 : α b .o k = 0 := by
    obtain ⟨i', ha⟩ := h.word 0 0 0
    have h4 := h.eq_at (h2 _ ha) k fun j hj => by
      rw [h.sec_good ha g, bo, ite_eq_right hj]
      simp
    rw [h.sec_good ha g, hbk, bo, ite_eq_left rfl, cont₂, bx] at h4
    have h5 := (tanh_pos_lstm one_pos).ne'
    simp only [Pi.zero_apply, zero_mul, mul_zero, add_zero, zero_add] at h4
    exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (by norm_num) h5)
  refine ⟨b, by rw [hb], fun l => ?_, h3⟩
  -- behind a word with content at the cell `l`
  obtain ⟨i', ha⟩ := h.word 0 0 (fun j => if j = l then 1 else 0)
  have h5 : ∀ j, b.o j * (1 - b.o j) * (α b .o j +
      back L (⟨0, i', 0, fun _ => 1, fun j => if j = l then 1 else 0⟩ : Word d n) .o j) = 0 := by
    intro j
    by_cases hj : j = k
    · rw [hj, h3, hbk, add_zero, mul_zero]
    · rw [bo, ite_eq_right hj]
      ring
  have h6 : ∀ j, sec α L ⟨0, i', 0, fun _ => 1, fun j => if j = l then 1 else 0⟩ b j
      = b.o j * (1 - Real.tanh (cont₂ (⟨0, i', 0, fun _ => 1, fun j => if j = l then 1 else 0⟩ :
        Word d n) b j) ^ 2) * (b.f j * (1 - b.f j) * (if j = l then 1 else 0) * α b .f j) := by
    intro j
    rw [h.sec_good ha g]
    linear_combination Real.tanh (cont₂ (⟨0, i', 0, fun _ => 1,
      fun j => if j = l then 1 else 0⟩ : Word d n) b j) * h5 j
  have h7 := h.eq_at (h2 _ ha) l fun j hj => by
    rw [h6, ite_eq_right hj]
    simp
  rw [h6, ite_eq_left rfl, bf] at h7
  have h8 := (mul_eq_zero.1 h7).resolve_left (mul_ne_zero (bo' l) (slope_ne _))
  exact (mul_eq_zero.1 h8).resolve_left (by norm_num)

/-- **What part C gives:** no gate reads back the outputs, at every word vector there is a word at
which no argument moves, and the contents of all good words stand still. -/
private theorem conclusion (h : Still P Good α L) : (∀ g, L g = 0) ∧
    (∀ e, ∃ w, w.e = e ∧ α w = 0) ∧ ∀ w, Good w → ∀ j, xi α w j = 0 := by
  refine ⟨fun g => Matrix.ext fun l k => ?_, fun e => ?_, fun w hw => h.xi_eq_zero hw⟩
  · cases g with
    | i => exact (h.read_i_z l k).1
    | f => exact h.read_f l k
    | o => exact h.read_o l k
    | z => exact (h.read_i_z l k).2
  · obtain ⟨b, h1, -, -, -, h2⟩ := h.open_still.1 e
    refine ⟨b, h1, funext fun g => funext fun j => ?_⟩
    cases g with
    | i => exact (h2 j).2.1
    | f => exact (h2 j).1
    | o =>
      obtain ⟨b', h3, h4, h5⟩ := h.arg_o e j
      rw [h.det b b' (h1.trans h3.symm) (fun j => (h2 j).1) h4]
      exact h5
    | z => exact (h2 j).2.2

end Still

end Words

section Visible

variable {d n : Type} [Fintype d] [Fintype n]

/-! ### Words at which the first output determines the motion of the word vector -/

/-- The motion of the output of a first word `w`, when the arguments of the gates move by `a`. -/
private noncomputable def first (w : Word d n) (a : Gate → n → ℝ) (j : n) : ℝ :=
  w.o j * (1 - w.o j) * Real.tanh (w.x j) * a .o j
    + w.o j * (1 - Real.tanh (w.x j) ^ 2)
      * ((1 - w.i j) * w.x j * a .i j + (w.i j - w.x j ^ 2 / w.i j) * a .z j)

/-- **A visible word:** the motion of its output, times `P`, determines the motion of the word
vector. -/
private def Visible (W : Matrix d (Gate × n) ℝ) (P : Matrix n d ℝ) (w : Word d n) : Prop :=
  ∀ u : d → ℝ, first w (fun g j => (u ᵥ* W) (g, j)) ᵥ* P = 0 → u = 0

/-- The matrix of the map from the motion of the word vector to that of the output, times `P`. -/
private noncomputable def visMat (W : Matrix d (Gate × n) ℝ) (P : Matrix n d ℝ) (o x i : n → ℝ) :
    Matrix d d ℝ :=
  Matrix.of fun l m => ∑ j, (o j * (1 - o j) * Real.tanh (x j) * W l (.o, j)
    + o j * (1 - Real.tanh (x j) ^ 2)
      * ((1 - i j) * x j * W l (.i, j) + (i j - x j ^ 2 / i j) * W l (.z, j))) * P j m

/-- A word is visible if this matrix is invertible. -/
private theorem visible_of_det [DecidableEq d] {W : Matrix d (Gate × n) ℝ} {P : Matrix n d ℝ}
    {e : d → ℝ} {i f o x : n → ℝ} (h : (visMat W P o x i).det ≠ 0) :
    Visible W P ⟨e, i, f, o, x⟩ := by
  intro u hu
  refine Matrix.eq_zero_of_vecMul_eq_zero h ?_
  rw [← hu]
  funext m
  simp only [vecMul, dotProduct, visMat, first, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul,
    mul_add, add_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_) <;>
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

/-- The numbers `i` that make the output of a word visible, for small `t > 0`. -/
private noncomputable def goodI (R : n → Prop) [DecidablePred R] (x : n → ℝ) (t : ℝ) (j : n) : ℝ :=
  if R j then (if x j = 0 then t⁻¹ else t) else if x j = 0 then t else |x j|

/-- The factor of the columns of the input gates, times `t`. -/
private noncomputable def polyI (R : n → Prop) [DecidablePred R] (o x : n → ℝ) (t : ℝ) (j : n) :
    ℝ :=
  o j * (1 - Real.tanh (x j) ^ 2)
    * (if x j = 0 then 0 else if R j then t * (1 - t) * x j else t * (1 - |x j|) * x j)

/-- The factor of the columns of the new contents, times `t`. -/
private noncomputable def polyZ (R : n → Prop) [DecidablePred R] (o x : n → ℝ) (t : ℝ) (j : n) :
    ℝ :=
  o j * (1 - Real.tanh (x j) ^ 2)
    * (if R j then (if x j = 0 then 1 else t ^ 2 - x j ^ 2) else if x j = 0 then t ^ 2 else 0)

/-- **There are visible words** with any word vector, any numbers `f` and `o ≠ 0` and any content,
and their numbers `i` can be varied a little. -/
private theorem exists_visible [DecidableEq d] {W : Matrix d (Gate × n) ℝ} {P : Matrix n d ℝ}
    {ι : d → n} (hι : P.submatrix ι id = 1)
    (hdet : (Matrix.of fun l k => W l (Gate.z, ι k)).det ≠ 0) (e : d → ℝ) (f o x : n → ℝ)
    (ho : ∀ j, o j ≠ 0) : ∃ (i : n → ℝ) (ε : ℝ), 0 < ε ∧ ∀ i' : n → ℝ, (∀ j, |i' j - i j| < ε) →
      (∀ j, i' j ≠ 0) ∧ Visible W P ⟨e, i', f, o, x⟩ := by
  classical
  have hP : ∀ k m, P (ι k) m = (1 : Matrix d d ℝ) k m := fun k m => by rw [← hι]; rfl
  have hinj : Function.Injective ι := by
    intro k k' h
    by_contra hne
    have h1 := hP k k
    rw [h, hP, Matrix.one_apply_eq, Matrix.one_apply_ne (Ne.symm hne)] at h1
    exact zero_ne_one h1
  -- `t` times the matrix is a polynomial in `t`
  let R : n → Prop := fun j => j ∈ Set.range ι
  let N : ℝ → Matrix d d ℝ := fun t => Matrix.of fun l m =>
    ∑ j, (t * (o j * (1 - o j) * Real.tanh (x j)) * W l (.o, j) + polyI R o x t j * W l (.i, j)
      + polyZ R o x t j * W l (.z, j)) * P j m
  have hN : ∀ t, 0 < t → N t = t • visMat W P o x (goodI R x t) := by
    intro t ht
    refine Matrix.ext fun l m => ?_
    simp only [N, visMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : polyI R o x t j
        = t * (o j * (1 - Real.tanh (x j) ^ 2) * ((1 - goodI R x t j) * x j)) := by
      unfold polyI goodI
      by_cases hx : x j = 0
      · simp [hx]
      · by_cases hR : R j
        · simp only [hx, hR, ite_true, ite_false]
          ring
        · simp only [hx, hR, ite_false]
          ring
    have h2 : polyZ R o x t j = t * (o j * (1 - Real.tanh (x j) ^ 2)
        * (goodI R x t j - x j ^ 2 / goodI R x t j)) := by
      have ht' := ht.ne'
      unfold polyZ goodI
      by_cases hx : x j = 0
      · by_cases hR : R j
        · simp only [hx, hR, ite_true]
          field_simp
          simp
        · simp only [hx, hR, ite_true, ite_false]
          field_simp
          simp
      · by_cases hR : R j
        · simp only [hx, hR, ite_true, ite_false]
          field_simp
        · simp only [hx, hR, ite_false]
          have h3 : |x j| ≠ 0 := abs_ne_zero.2 hx
          rw [← sq_abs (x j)]
          field_simp
          simp
    rw [h1, h2]
    ring
  have hNc : Continuous fun t => (N t).det := by
    refine Continuous.matrix_det (continuous_matrix fun l m => ?_)
    refine continuous_finsetSum _ fun j _ => ?_
    unfold polyI polyZ
    split_ifs <;> fun_prop
  -- at `t = 0` it is invertible
  have hN0 : (N 0).det ≠ 0 := by
    let D : n → ℝ := fun j => o j * (1 - Real.tanh (x j) ^ 2) * if x j = 0 then 1 else -x j ^ 2
    have hD : ∀ j, D j ≠ 0 := by
      intro j
      refine mul_ne_zero (mul_ne_zero (ho j) (one_sub_tanh_sq_pos_lstm _).ne') ?_
      split_ifs with hx
      · exact one_ne_zero
      · exact neg_ne_zero.2 (pow_ne_zero 2 hx)
    have h1 : N 0 = (Matrix.of fun l k => W l (Gate.z, ι k))
        * Matrix.diagonal fun k => D (ι k) := by
      refine Matrix.ext fun l m => ?_
      rw [Matrix.mul_diagonal]
      show ∑ j, _ = W l (Gate.z, ι m) * D (ι m)
      rw [← Fintype.sum_of_injective ι hinj
        (fun k => D (ι k) * W l (Gate.z, ι k) * (1 : Matrix d d ℝ) k m)]
      · rw [Finset.sum_eq_single m (fun k _ hk => by rw [Matrix.one_apply_ne hk, mul_zero])
          (fun h => absurd (Finset.mem_univ m) h), Matrix.one_apply_eq]
        ring
      · intro j hj
        have h2 : ¬ R j := hj
        simp only [polyI, polyZ, h2, ite_false, zero_mul, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, ite_self, add_zero]
      · intro k
        have h2 : R (ι k) := ⟨k, rfl⟩
        simp only [polyI, polyZ, h2, ite_true, hP, D, zero_mul, ite_self, mul_zero, zero_add,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_sub]
    rw [h1, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero hdet (Finset.prod_ne_zero_iff.2 fun k _ => hD _)
  -- so it is for some small `t > 0`
  obtain ⟨t, ht, ht0⟩ : ∃ t : ℝ, (N t).det ≠ 0 ∧ 0 < t := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (N t).det ≠ 0 :=
      (hNc.continuousAt.eventually_ne hN0).filter_mono nhdsWithin_le_nhds
    exact (h1.and self_mem_nhdsWithin).exists
  obtain ⟨i, hi⟩ : ∃ i, i = goodI R x t := ⟨_, rfl⟩
  have hi0 : ∀ j, i j ≠ 0 := by
    intro j
    rw [hi, goodI]
    split_ifs with h1 h2 h2
    · exact inv_ne_zero ht0.ne'
    · exact ht0.ne'
    · exact ht0.ne'
    · exact abs_ne_zero.2 h2
  have hdet' : (visMat W P o x i).det ≠ 0 := by
    intro h0
    refine ht ?_
    rw [hN t ht0, Matrix.det_smul, ← hi, h0, mul_zero]
  -- and for all numbers near these
  have h1 : ∀ᶠ i' in 𝓝 i, (visMat W P o x i').det ≠ 0 := by
    refine ContinuousAt.eventually_ne ?_ hdet'
    have h2 : ContinuousAt (visMat W P o x) i := by
      refine continuousAt_pi.2 fun l => continuousAt_pi.2 fun m => ?_
      refine tendsto_finsetSum _ fun j _ => ?_
      have h3 : ContinuousAt (fun i' : n → ℝ => i' j) i := continuousAt_apply j i
      exact ((continuousAt_const.add (continuousAt_const.mul
        ((((continuousAt_const.sub h3).mul continuousAt_const).mul continuousAt_const).add
          ((h3.sub (continuousAt_const.div h3 (hi0 j))).mul continuousAt_const)))).mul
            continuousAt_const)
    exact (Continuous.matrix_det continuous_id).continuousAt.comp h2
  have h2 : ∀ᶠ i' in 𝓝 i, ∀ j, i' j ≠ 0 := eventually_all.2 fun j =>
    (continuousAt_apply j i).eventually_ne (hi0 j)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  refine ⟨i, ε, hε, fun i' hi' => ?_⟩
  have h4 := h3 ((dist_pi_lt_iff hε).2 fun j => by rw [Real.dist_eq]; exact hi' j)
  exact ⟨h4.2, visible_of_det h4.1⟩

end Visible

section Layer

variable {d n ρ : Type} [Fintype d] [Fintype n] [Fintype ρ]

/-! ### The normalization, row by row -/

/-- The normalization of one row. -/
private noncomputable def rowMap : Normalization → (d → ℝ) → d → ℝ
  | .none, x => x
  | .rms ε, x => Skips.rmsRow ε x

/-- A normalization acts on every row by itself. -/
private theorem map_eq_rowMap {T : Type} (χ : Normalization) (h : Matrix T d ℝ) (t : T) :
    χ.map h t = rowMap χ (h t) := by
  cases χ <;> rfl

/-- The normalization of one row is differentiable. -/
private theorem differentiableAt_rowMap {χ : Normalization} (hχ : χ.Pos) (x : d → ℝ) :
    DifferentiableAt ℝ (rowMap χ) x := by
  cases χ with
  | none => exact differentiableAt_id
  | rms ε =>
    exact (analyticAt_pi_iff.2 fun l => analyticAt_rmsRow (f := fun x : d → ℝ => x) hχ
      (fun l => analyticAt_pi_iff.1 analyticAt_id l) l).differentiableAt

/-- The motion of a row under a normalization depends only on this row and its motion. -/
private theorem fderiv_rowMap {T : Type} [Fintype T] {χ : Normalization} (hχ : χ.Pos)
    (h w : Matrix T d ℝ) (t : T) :
    fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) h w t = fderiv ℝ (rowMap χ) (h t) (w t) := by
  have h1 : (χ.map : Matrix T d ℝ → Matrix T d ℝ) = onRows (rowMap χ) := by
    cases χ <;> rfl
  rw [h1, (hasFDerivAt_onRows h fun t => differentiableAt_rowMap hχ (h t)).fderiv]
  rfl

/-- The derivative of the normalization of a row is injective. -/
private theorem injective_rowMap {χ : Normalization} (hχ : χ.Pos) (x : d → ℝ) :
    Function.Injective (fderiv ℝ (rowMap χ) x) := by
  intro u u' huu
  have h1 := injective_fderiv_map (T := Unit) hχ (Matrix.of fun _ => x)
    (a₁ := Matrix.of fun _ => u) (a₂ := Matrix.of fun _ => u')
    (Matrix.ext fun t l => by
      rw [fderiv_rowMap hχ, fderiv_rowMap hχ]
      exact congrFun huu l)
  exact funext fun l => congrFun (congrFun h1 ()) l

/-! ### The equation of a flat direction on two words, with independent numbers -/

/-- The directions of the weights of the layer and of the part of the network after it. -/
private abbrev Dir (ρ : Type) [Fintype ρ] (p : Slot (Peep × n → ℝ)) (write : Slot (Matrix n d ℝ))
    (skip : Slot (Matrix d d ℝ)) (r : Rest (Fin 2) d) : Type :=
  ((Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ) × p.Q) × write.Q × skip.Q) × r.U

/-- **The motion of the output of the network on two tokens,** times `μ`, as a function of `μ`, of
the hidden state and of the numbers. The first unknown is the motion of the hidden state. -/
private noncomputable def stepMap (p : Slot (Peep × n → ℝ)) (write : Slot (Matrix n d ℝ))
    (skip : Slot (Matrix d d ℝ)) (r : Rest (Fin 2) d) (W : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) (P : Matrix n d ℝ) (χ : Normalization)
    (x : ℝ × Matrix (Fin 2) d ℝ × (Fin 2 × (Gate × n) → ℝ)) :
    (Matrix (Fin 2) d ℝ × Dir ρ p write skip r) →ₗ[ℝ] r.Y where
  toFun y := fderiv ℝ r.B (lstmM x.2.2 * P)
      (lstmMove p W K (χ.map x.2.1) x.2.2 (fderiv ℝ χ.map x.2.1 y.1, y.2.1.1) * P
        + x.1 • (lstmM x.2.2 * write.lin y.2.1.2.1))
    + x.1 • r.R (lstmM x.2.2 * P) y.2.2
  map_add' y y' := by
    have h1 : (fderiv ℝ χ.map x.2.1 (y + y').1, (y + y').2.1.1)
        = (fderiv ℝ χ.map x.2.1 y.1, y.2.1.1) + (fderiv ℝ χ.map x.2.1 y'.1, y'.2.1.1) :=
      Prod.ext (map_add _ _ _) rfl
    have h2 : write.lin (y + y').2.1.2.1 = write.lin y.2.1.2.1 + write.lin y'.2.1.2.1 :=
      map_add _ _ _
    have h3 : r.R (lstmM x.2.2 * P) (y + y').2.2
        = r.R (lstmM x.2.2 * P) y.2.2 + r.R (lstmM x.2.2 * P) y'.2.2 := map_add _ _ _
    rw [h1, h2, h3, map_add (lstmMove p W K (χ.map x.2.1) x.2.2), Matrix.add_mul,
      Matrix.mul_add, smul_add, smul_add, add_add_add_comm, map_add, add_add_add_comm]
  map_smul' a y := by
    have h1 : (fderiv ℝ χ.map x.2.1 (a • y).1, (a • y).2.1.1)
        = a • (fderiv ℝ χ.map x.2.1 y.1, y.2.1.1) := Prod.ext (map_smul _ _ _) rfl
    have h2 : write.lin (a • y).2.1.2.1 = a • write.lin y.2.1.2.1 := map_smul _ _ _
    have h3 : r.R (lstmM x.2.2 * P) (a • y).2.2 = a • r.R (lstmM x.2.2 * P) y.2.2 :=
      map_smul _ _ _
    rw [h1, h2, h3, map_smul (lstmMove p W K (χ.map x.2.1) x.2.2), Matrix.smul_mul,
      Matrix.mul_smul, smul_comm x.1 a, ← smul_add, map_smul, smul_comm x.1 a, ← smul_add,
      RingHom.id_apply]

/-- The numbers of the cells at a word. -/
private noncomputable def num (w : Word d n) (j : n) : Gate → ℝ :=
  gateNum (w.i j) (w.f j) (w.o j) (w.x j / w.i j)

/-- The numbers of a sequence of two words. -/
private noncomputable def nums (a : Fin 2 → Word d n) (i : Fin 2 × (Gate × n)) : ℝ :=
  num (a i.1) i.2.2 i.2.1

/-- The words that are used: no number `i` vanishes, the numbers `o` lie in `[-1, 1]`, and they are
visible. -/
private structure Nice (W : Matrix d (Gate × n) ℝ) (P : Matrix n d ℝ) (w : Word d n) : Prop where
  i_ne : ∀ j, w.i j ≠ 0
  o_le : ∀ j, |w.o j| ≤ 1
  visible : Visible W P w

/-- The motion of the arguments of the gates at a word, when its word vector moves by `δ` and the
weights along `(Ẇ, ḃ)`. -/
private noncomputable def argMove (χ : Normalization) (W W' : Matrix d (Gate × n) ℝ)
    (b' : Gate × n → ℝ) (δ : Word d n → d → ℝ) (w : Word d n) (g : Gate) (j : n) : ℝ :=
  (fderiv ℝ (rowMap χ) w.e (δ w) ᵥ* W + rowMap χ w.e ᵥ* W') (g, j) + b' (g, j)

/-- The columns of a gate. -/
private def colsOf {l : Type} (R : Matrix l (Gate × n) ℝ) (g : Gate) : Matrix l n ℝ :=
  Matrix.of fun a j => R a (g, j)

omit [Fintype d] [Fintype n] in
/-- The content of a first word. -/
private theorem newC_num {w : Word d n} (hw : ∀ j, w.i j ≠ 0) (c : ℝ) (j : n) :
    newC (num w j) c = w.f j * c + w.x j := by
  rw [num, newC_gateNum, mul_div_cancel₀ _ (hw j)]

omit [Fintype d] [Fintype n] in
/-- The motion of the content of a word. -/
private theorem moveC_num {w : Word d n} (hw : ∀ j, w.i j ≠ 0) (c γ : ℝ) (a : Gate → ℝ) (j : n) :
    moveC (num w j) c a (fun _ => 0) γ = w.f j * (1 - w.f j) * a .f * c + w.f j * γ
      + ((1 - w.i j) * w.x j * a .i + (w.i j - w.x j ^ 2 / w.i j) * a .z) := by
  have h1 := hw j
  simp only [moveC, num, gateNum]
  field_simp
  ring

omit [Fintype d] [Fintype n] in
/-- The motion of the output of a word. -/
private theorem moveM_num {w : Word d n} (hw : ∀ j, w.i j ≠ 0) (c γ : ℝ) (a : Gate → ℝ) (j : n) :
    moveM (num w j) c a (fun _ => 0) γ
      = w.o j * (1 - w.o j) * Real.tanh (w.f j * c + w.x j) * a .o
        + w.o j * (1 - Real.tanh (w.f j * c + w.x j) ^ 2)
          * (w.f j * (1 - w.f j) * a .f * c + w.f j * γ
            + ((1 - w.i j) * w.x j * a .i + (w.i j - w.x j ^ 2 / w.i j) * a .z)) := by
  rw [moveM, moveC_num hw, newC_num hw]
  have h1 : num w j .o = w.o j := rfl
  rw [h1]
  ring

omit [Fintype d] [Fintype n] in
/-- The outputs on two words. -/
private theorem lstmM_nums {a : Fin 2 → Word d n} (h : ∀ t j, (a t).i j ≠ 0) :
    lstmM (nums a) = Matrix.of fun t => if t = 0 then out₁ (a 0) else out₂ (a 0) (a 1) := by
  refine Matrix.ext fun t j => ?_
  fin_cases t
  · show newM (num (a 0) j) 0 = _
    rw [newM, newC_num (h 0), mul_zero, zero_add]
    rfl
  · show newM (num (a 1) j) (newC (num (a 0) j) 0) = _
    rw [newM, newC_num (h 1), newC_num (h 0), mul_zero, zero_add]
    rfl

/-- The motion of the output of the first token. -/
private theorem cellMove_first (s₀ s₁ : Gate → ℝ) (a : Fin 2 → Gate → ℝ) (q : Peep → ℝ) :
    cellMove s₀ s₁ a q 0 = moveM s₀ 0 (a 0) q 0 := rfl

/-- The motion of the output of the second token. -/
private theorem cellMove_second (s₀ s₁ : Gate → ℝ) (a : Fin 2 → Gate → ℝ) (q : Peep → ℝ) :
    cellMove s₀ s₁ a q 1 = moveM s₁ (newC s₀ 0) (a 1) q (moveC s₀ 0 (a 0) q 0) := rfl

variable {p : Slot (Peep × n → ℝ)} {write : Slot (Matrix n d ℝ)} {skip : Slot (Matrix d d ℝ)}
  {r : Rest (Fin 2) d} {W : Matrix d (Gate × n) ℝ} {K : Matrix n ρ ℝ} {P : Matrix n d ℝ}
  {χ : Normalization}

/-- The motion of the outputs on two words. -/
private theorem lstmMove_nums (hp : p.lin = 0) (hχ : χ.Pos) {a : Fin 2 → Word d n}
    (h : ∀ t j, (a t).i j ≠ 0) (δ : Word d n → d → ℝ)
    (w' : Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ) × p.Q) :
    lstmMove p W K (χ.map (Matrix.of fun t => (a t).e)) (nums a)
        (fderiv ℝ χ.map (Matrix.of fun t => (a t).e) (Matrix.of fun t => δ (a t)), w')
      = Matrix.of fun t => if t = 0 then first (a 0) (argMove χ W w'.1 w'.2.2.1 δ (a 0))
        else sec (argMove χ W w'.1 w'.2.2.1 δ) (colsOf (K * w'.2.1)) (a 0) (a 1) := by
  -- the motion of the arguments
  have h1 : ∀ (t : Fin 2) (i : Gate × n),
      (fderiv ℝ χ.map (Matrix.of fun t => (a t).e) (Matrix.of fun t => δ (a t)) * W
        + χ.map (Matrix.of fun t => (a t).e) * w'.1) t i
        = (fderiv ℝ (rowMap χ) (a t).e (δ (a t)) ᵥ* W + rowMap χ (a t).e ᵥ* w'.1) i := by
    intro t i
    show (fderiv ℝ χ.map (Matrix.of fun t => (a t).e) (Matrix.of fun t => δ (a t)) t ᵥ* W
        + χ.map (Matrix.of fun t => (a t).e) t ᵥ* w'.1) i = _
    rw [fderiv_rowMap hχ, map_eq_rowMap]
    rfl
  have hq : ∀ (q : p.Q) (i : Peep × n), p.lin q i = 0 := fun q i => by rw [hp]; rfl
  have h2 : ∀ j, lstmArg W K (χ.map (Matrix.of fun t => (a t).e)) (lstmM (nums a) 0)
      (fderiv ℝ χ.map (Matrix.of fun t => (a t).e) (Matrix.of fun t => δ (a t)), w') j 0
        = fun g => argMove χ W w'.1 w'.2.2.1 δ (a 0) g j := by
    intro j
    funext g
    rw [lstmArg, h1, ite_eq_left rfl, add_zero]
    rfl
  have h3 : ∀ j, lstmArg W K (χ.map (Matrix.of fun t => (a t).e)) (lstmM (nums a) 0)
      (fderiv ℝ χ.map (Matrix.of fun t => (a t).e) (Matrix.of fun t => δ (a t)), w') j 1
        = fun g => argMove χ W w'.1 w'.2.2.1 δ (a 1) g j
          + back (colsOf (K * w'.2.1)) (a 0) g j := by
    intro j
    funext g
    rw [lstmArg, h1, ite_eq_right one_ne_zero, lstmM_nums h]
    rfl
  have hq' : ∀ j, (fun g => p.lin w'.2.2.2 (g, j)) = fun _ => 0 := fun j => funext fun g => hq _ _
  have e0 : ∀ j, lstmMove p W K (χ.map (Matrix.of fun t => (a t).e)) (nums a)
        (fderiv ℝ χ.map (Matrix.of fun t => (a t).e) (Matrix.of fun t => δ (a t)), w') 0 j
      = first (a 0) (argMove χ W w'.1 w'.2.2.1 δ (a 0)) j := by
    intro j
    rw [lstmMove_apply, hq', cellMove_first, h2]
    refine (moveM_num (h 0) 0 0 _ j).trans ?_
    rw [first]
    simp only [mul_zero, add_zero, zero_add]
  have e1 : ∀ j, lstmMove p W K (χ.map (Matrix.of fun t => (a t).e)) (nums a)
        (fderiv ℝ χ.map (Matrix.of fun t => (a t).e) (Matrix.of fun t => δ (a t)), w') 1 j
      = sec (argMove χ W w'.1 w'.2.2.1 δ) (colsOf (K * w'.2.1)) (a 0) (a 1) j := by
    intro j
    rw [lstmMove_apply, hq', cellMove_second, h2, h3]
    have h5 := newC_num (h 0) 0 j
    have h6 := moveC_num (h 0) 0 0 (fun g => argMove χ W w'.1 w'.2.2.1 δ (a 0) g j) j
    rw [mul_zero, zero_add] at h5
    refine (congrArg₂ (fun x y => moveM (num (a 1) j) x _ _ y) h5 h6).trans ?_
    refine (moveM_num (h 1) _ _ _ j).trans ?_
    rw [sec, cont₂, xi, xi]
    ring
  refine Matrix.ext fun t j => ?_
  fin_cases t
  · exact e0 j
  · exact e1 j

/-- The outputs on the words `a, b`. -/
private noncomputable def outs (a b : Word d n) : Matrix (Fin 2) n ℝ :=
  Matrix.of fun t => if t = 0 then out₁ a else out₂ a b

/-- The motion of the outputs on the words `a, b`. -/
private noncomputable def moves (α : Word d n → Gate → n → ℝ) (L : Gate → Matrix n n ℝ)
    (a b : Word d n) : Matrix (Fin 2) n ℝ :=
  Matrix.of fun t => if t = 0 then first a (α a) else sec α L a b

/-- The motion of the output of the network on two words, with independent numbers and `μ = 1`. -/
private theorem stepMap_nums (hp : p.lin = 0) (hχ : χ.Pos) {a : Fin 2 → Word d n}
    (ha : ∀ t j, (a t).i j ≠ 0) (δ : Word d n → d → ℝ) (η : Dir ρ p write skip r) :
    stepMap p write skip r W K P χ (1, Matrix.of fun t => (a t).e, nums a)
        (Matrix.of fun t => δ (a t), η)
      = fderiv ℝ r.B (outs (a 0) (a 1) * P) (moves (argMove χ W η.1.1.1 η.1.1.2.2.1 δ)
          (colsOf (K * η.1.1.2.1)) (a 0) (a 1) * P + outs (a 0) (a 1) * write.lin η.1.2.1)
        + r.R (outs (a 0) (a 1) * P) η.2 := by
  have h2 : lstmM (nums a) = outs (a 0) (a 1) := lstmM_nums ha
  have h3 := lstmMove_nums (W := W) (K := K) hp hχ ha δ η.1.1
  show fderiv ℝ r.B (lstmM (nums a) * P)
      (lstmMove p W K (χ.map (Matrix.of fun t => (a t).e)) (nums a)
        (fderiv ℝ χ.map (Matrix.of fun t => (a t).e) (Matrix.of fun t => δ (a t)),
          η.1.1) * P + (1 : ℝ) • (lstmM (nums a) * write.lin η.1.2.1))
      + (1 : ℝ) • r.R (lstmM (nums a) * P) η.2 = _
  rw [h3, h2, one_smul, one_smul]
  rfl

/-- A direction `η` that is flat, with the motions `δ` of the word vectors, on all sequences of two
nice words. -/
private def IsFlat (W : Matrix d (Gate × n) ℝ) (K : Matrix n ρ ℝ) (P : Matrix n d ℝ)
    (χ : Normalization) (δ : Word d n → d → ℝ) (η : Dir ρ p write skip r) : Prop :=
  ∀ a : Fin 2 → Word d n, (∀ t, Nice W P (a t)) → stepMap p write skip r W K P χ
    (1, Matrix.of fun t => (a t).e, nums a) (Matrix.of fun t => δ (a t), η) = 0

/-- The equation of a flat direction on two words. -/
private theorem IsFlat.eq (hp : p.lin = 0) (hχ : χ.Pos) {δ : Word d n → d → ℝ}
    {η : Dir ρ p write skip r} (h : IsFlat W K P χ δ η) {a b : Word d n} (ha : Nice W P a)
    (hb : Nice W P b) :
    fderiv ℝ r.B (outs a b * P) (moves (argMove χ W η.1.1.1 η.1.1.2.2.1 δ)
        (colsOf (K * η.1.1.2.1)) a b * P + outs a b * write.lin η.1.2.1)
      + r.R (outs a b * P) η.2 = 0 := by
  have h0 : ∀ t, Nice W P ((![a, b] : Fin 2 → Word d n) t) := by
    intro t
    fin_cases t
    · exact ha
    · exact hb
  exact (stepMap_nums hp hχ (fun t j => (h0 t).i_ne j) δ η).symm.trans (h ![a, b] h0)

omit [Fintype d] [Fintype n] in
/-- The outputs of the cells lie in `[-1, 1]`. -/
private theorem outs_le {a b : Word d n} (ha : ∀ j, |a.o j| ≤ 1) (hb : ∀ j, |b.o j| ≤ 1)
    (t : Fin 2) (j : n) : |outs a b t j| ≤ 1 := by
  have h1 : ∀ (o x : ℝ), |o| ≤ 1 → |o * Real.tanh x| ≤ 1 := by
    intro o x ho
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ho).trans (Real.abs_tanh_lt_one x).le
  fin_cases t
  · exact h1 _ _ (ha j)
  · exact h1 _ _ (hb j)

/-- A flat direction gives motions as in part C. -/
private theorem IsFlat.still [DecidableEq d] (hp : p.lin = 0) (hχ : χ.Pos) {ι : d → n}
    (hι : P.submatrix ι id = 1) (hrow : ∀ j, P j ≠ 0)
    (hdet : ∀ g : Gate, (Matrix.of fun l k => W l (g, ι k)).det ≠ 0)
    (hinj : ∀ m : Matrix (Fin 2) n ℝ, (∀ t j, |m t j| ≤ 1) →
      Function.Injective (fderiv ℝ r.B (m * P)))
    {δ : Word d n → d → ℝ} {η : Dir ρ p write skip r} (h : IsFlat W K P χ δ η) :
    Still P (Nice W P) (argMove χ W η.1.1.1 η.1.1.2.2.1 δ) (colsOf (K * η.1.1.2.1)) := by
  refine ⟨hrow, fun e f o x ho ho' => ?_, fun a b a' b' ha hb ha' hb' h1 h2 => ?_,
    fun w w' he hf hf' => ?_⟩
  · -- the visible words
    obtain ⟨i, ε, hε, h1⟩ := exists_visible hι (hdet .z) e f o x ho
    exact ⟨i, ε, hε, fun i' hi' => ⟨(h1 i' hi').1, (h1 i' hi').1, ho', (h1 i' hi').2⟩⟩
  · -- equal outputs move by the same amount
    have h3 : outs a b = outs a' b' := by
      unfold outs
      rw [h1, h2]
    have h4 := h.eq hp hχ ha hb
    have h5 := h.eq hp hχ ha' hb'
    rw [← h3] at h5
    have h6 := hinj _ (outs_le ha.o_le hb.o_le) (add_right_cancel (h4.trans h5.symm))
    exact funext fun l => add_right_cancel (congrFun (congrFun h6 1) l)
  · -- the motion of the word vector is determined by that of the arguments of the forget gates
    have h1 : fderiv ℝ (rowMap χ) w.e (δ w) = fderiv ℝ (rowMap χ) w'.e (δ w') := by
      refine sub_eq_zero.1 (Matrix.eq_zero_of_vecMul_eq_zero (hdet .f) (funext fun k => ?_))
      have h2 := (hf (ι k)).trans (hf' (ι k)).symm
      simp only [argMove, he, Pi.add_apply, add_left_inj] at h2
      rw [he, sub_vecMul, Pi.sub_apply, Pi.zero_apply]
      exact sub_eq_zero.2 h2
    funext g j
    rw [argMove, argMove, h1, he]

/-- **The weights of the gates in a flat direction:** no recurrent weight moves, and the others
follow an affine map of the normalized word vectors. -/
private theorem IsFlat.weights [DecidableEq d] [DecidableEq ρ] (hχ : χ.Pos) {ι : d → n}
    (hdet : (Matrix.of fun l k => W l (Gate.f, ι k)).det ≠ 0)
    (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1) {δ : Word d n → d → ℝ} {η : Dir ρ p write skip r}
    (h : Still P (Nice W P) (argMove χ W η.1.1.1 η.1.1.2.2.1 δ) (colsOf (K * η.1.1.2.1))) :
    η.1.1.2.1 = 0 ∧ ∃ (Z : Matrix d d ℝ) (a : d → ℝ), η.1.1.1 = Z * W ∧
      η.1.1.2.2.1 = a ᵥ* W := by
  obtain ⟨⟨⟨W', R', b', q'⟩, p', a'⟩, u'⟩ := η
  simp only at h ⊢
  obtain ⟨h1, h2, -⟩ := h.conclusion
  constructor
  · -- the recurrent weights
    obtain ⟨K', hK'⟩ := hK
    have h3 : K * R' = 0 := Matrix.ext fun l i => congrFun (congrFun (h1 i.1) l) i.2
    have h4 := congrArg (K' * ·) h3
    simp only [← Matrix.mul_assoc, hK', Matrix.one_mul, Matrix.mul_zero] at h4
    exact h4
  · obtain ⟨A, hA⟩ : ∃ A : Matrix d d ℝ, A = Matrix.of fun l k => W l (Gate.f, ι k) := ⟨_, rfl⟩
    rw [← hA] at hdet
    obtain ⟨B, hB⟩ : ∃ B : Matrix d d ℝ, B = Matrix.of fun l k => W' l (Gate.f, ι k) := ⟨_, rfl⟩
    refine ⟨B * A⁻¹, (fun k => b' (Gate.f, ι k)) ᵥ* A⁻¹, ?_⟩
    have hAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
    -- an affine map of the normalized word vector vanishes
    have h3 : ∀ e i, (rowMap χ e ᵥ* (W' - B * A⁻¹ * W)) i
        + (b' - ((fun k => b' (Gate.f, ι k)) ᵥ* A⁻¹) ᵥ* W) i = 0 := by
      intro e i
      obtain ⟨w, hw, h4⟩ := h2 e
      obtain ⟨u, hu⟩ : ∃ u, u = fderiv ℝ (rowMap χ) w.e (δ w) := ⟨_, rfl⟩
      have h5 : ∀ i, (u ᵥ* W + rowMap χ e ᵥ* W') i + b' i = 0 := by
        intro i
        rw [hu, ← hw]
        exact congrFun (congrFun h4 i.1) i.2
      have h6 : u ᵥ* A = -(rowMap χ e ᵥ* B + fun k => b' (Gate.f, ι k)) := by
        funext k
        have h7 := h5 (Gate.f, ι k)
        have h8 : (u ᵥ* A) k = (u ᵥ* W) (Gate.f, ι k) := by rw [hA]; rfl
        have h9 : (rowMap χ e ᵥ* B) k = (rowMap χ e ᵥ* W') (Gate.f, ι k) := by rw [hB]; rfl
        rw [Pi.add_apply] at h7
        rw [Pi.neg_apply, Pi.add_apply, h8, h9]
        linarith
      have h7 : u = -(rowMap χ e ᵥ* (B * A⁻¹) + (fun k => b' (Gate.f, ι k)) ᵥ* A⁻¹) := by
        have h8 := congrArg (· ᵥ* A⁻¹) h6
        simp only [vecMul_vecMul, hAi, vecMul_one, neg_vecMul, add_vecMul] at h8
        exact h8
      have h8 := h5 i
      rw [h7, neg_vecMul, add_vecMul, vecMul_vecMul] at h8
      simp only [Pi.add_apply, Pi.neg_apply] at h8
      simp only [vecMul_sub, Pi.sub_apply]
      linarith
    have h4 : ∀ (v : d → ℝ) (i : Gate × n), (v ᵥ* (W' - B * A⁻¹ * W)) i
        + (b' - ((fun k => b' (Gate.f, ι k)) ᵥ* A⁻¹) ᵥ* W) i = 0 := by
      intro v i
      refine eq_zero_of_comp_map (T := Unit) hχ (f := fun M : Matrix Unit d ℝ =>
        (M () ᵥ* (W' - B * A⁻¹ * W)) i + (b' - ((fun k => b' (Gate.f, ι k)) ᵥ* A⁻¹) ᵥ* W) i)
        (fun M _ => (Finset.analyticAt_fun_sum _ fun l _ =>
          (analyticAt_entry analyticAt_id () l).mul analyticAt_const).fun_add analyticAt_const)
            (fun M => ?_) (Matrix.of fun _ => v)
      show ((χ.map M) () ᵥ* _) i + _ = 0
      rw [map_eq_rowMap]
      exact h3 _ i
    have h5 : ∀ i, (b' - ((fun k => b' (Gate.f, ι k)) ᵥ* A⁻¹) ᵥ* W) i = 0 := fun i => by
      have h6 := h4 0 i
      rwa [zero_vecMul, Pi.zero_apply, zero_add] at h6
    refine ⟨Matrix.ext fun l i => ?_, funext fun i => sub_eq_zero.1 (h5 i)⟩
    have h6 := h4 (Pi.single l 1) i
    rw [h5, add_zero, single_one_vecMul] at h6
    exact sub_eq_zero.1 h6

/-- The matrix that picks the rows `ι`. -/
private def pick [DecidableEq n] (ι : d → n) : Matrix d n ℝ := (1 : Matrix n n ℝ).submatrix ι id

omit [Fintype d] in
/-- All outputs with entries in `(-1, 1)` are those of two good words at which nothing moves. -/
private theorem Still.exists_outs {Good : Word d n → Prop} {α : Word d n → Gate → n → ℝ}
    {L : Gate → Matrix n n ℝ} (h : Still P Good α L) {m : Matrix (Fin 2) n ℝ}
    (hm : ∀ t j, |m t j| < 1) :
    ∃ a b, Good a ∧ Good b ∧ outs a b = m ∧ moves α L a b = 0 := by
  obtain ⟨i, ha⟩ := h.word 0 0 (fun j => Real.artanh (m 0 j))
  obtain ⟨i', hb⟩ := h.word 0 0 (fun j => Real.artanh (m 1 j))
  refine ⟨_, _, ha, hb, Matrix.ext fun t j => ?_, Matrix.ext fun t j => ?_⟩
  · fin_cases t
    · show 1 * Real.tanh (Real.artanh (m 0 j)) = m 0 j
      rw [one_mul, Real.tanh_artanh (abs_lt.1 (hm 0 j))]
    · show 1 * Real.tanh (0 * Real.artanh (m 0 j) + Real.artanh (m 1 j)) = m 1 j
      rw [one_mul, zero_mul, zero_add, Real.tanh_artanh (abs_lt.1 (hm 1 j))]
  · fin_cases t
    · have h4 := h.xi_eq_zero ha j
      rw [xi] at h4
      show first _ _ j = 0
      rw [first, h4]
      ring
    · exact congrFun (h.sec_closed _ hb rfl fun _ => rfl) j

/-- **The later weights in a flat direction:** the matrix `P` moves by `P Z'`, and `Z'` forms a pair
with the direction of the weights after the layer. -/
private theorem IsFlat.later [DecidableEq d] [DecidableEq n] (hp : p.lin = 0) (hχ : χ.Pos)
    {ι : d → n} (hι : P.submatrix ι id = 1) (hr : r.Analytic)
    (hinj : ∀ m : Matrix (Fin 2) n ℝ, (∀ t j, |m t j| ≤ 1) →
      Function.Injective (fderiv ℝ r.B (m * P)))
    {δ : Word d n → d → ℝ} {η : Dir ρ p write skip r} (h : IsFlat W K P χ δ η)
    (hs : Still P (Nice W P) (argMove χ W η.1.1.1 η.1.1.2.2.1 δ) (colsOf (K * η.1.1.2.1))) :
    write.lin η.1.2.1 = P * (pick ι * write.lin η.1.2.1) ∧
      (pick ι * write.lin η.1.2.1, η.2) ∈ r.pairs := by
  -- the equation for all outputs with entries in `(-1, 1)`
  have h1 : ∀ m : Matrix (Fin 2) n ℝ, (∀ t j, |m t j| < 1) →
      fderiv ℝ r.B (m * P) (m * write.lin η.1.2.1) + r.R (m * P) η.2 = 0 := by
    intro m hm
    obtain ⟨a, b, ha, hb, h2, h3⟩ := hs.exists_outs hm
    have h4 := h.eq hp hχ ha hb
    rw [h2, h3, Matrix.zero_mul, zero_add] at h4
    exact h4
  -- a small multiple of any outputs
  have h2 : ∀ m : Matrix (Fin 2) n ℝ, m * P = 0 → m * write.lin η.1.2.1 = 0 := by
    intro m hm
    obtain ⟨s, hs0, hs1⟩ : ∃ s : ℝ, 0 < s ∧ ∀ t j, |(s • m) t j| < 1 := by
      refine ⟨(‖m‖ + 1)⁻¹, by positivity, fun t j => ?_⟩
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity),
        inv_mul_lt_iff₀ (by positivity), mul_one]
      have h3 : ‖m t j‖ ≤ ‖m‖ := Matrix.norm_apply_le_norm m
      rw [Real.norm_eq_abs] at h3
      linarith
    have h3 := h1 (s • m) hs1
    have h4 := h1 0 fun t j => by simp
    rw [Matrix.smul_mul, hm, smul_zero, Matrix.smul_mul] at h3
    rw [Matrix.zero_mul, Matrix.zero_mul, map_zero, zero_add] at h4
    rw [h4, add_zero] at h3
    have h5 := hinj 0 (fun t j => by simp)
    rw [Matrix.zero_mul] at h5
    have h6 := h5 (h3.trans (map_zero _).symm)
    exact (smul_eq_zero.1 h6).resolve_left hs0.ne'
  have hpick : pick ι * P = 1 := by
    rw [← hι]
    refine Matrix.ext fun k l => ?_
    simp only [pick, Matrix.mul_apply, Matrix.submatrix_apply, id, Matrix.one_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  constructor
  · -- the rows of `1 - P P'`
    refine Matrix.ext fun j l => ?_
    have h3 := h2 (Matrix.of fun _ => (1 - P * pick ι : Matrix n n ℝ) j) (by
      have h4 : (1 - P * pick ι : Matrix n n ℝ) * P = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hpick, Matrix.mul_one, sub_self]
      exact Matrix.ext fun t l => congrFun (congrFun h4 j) l)
    have h4 : ((1 - P * pick ι : Matrix n n ℝ) * write.lin η.1.2.1) j l = 0 :=
      congrFun (congrFun h3 0) l
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_assoc] at h4
    exact sub_eq_zero.1 h4
  · -- the hidden states near `0`
    intro h₀
    have h3 : AnalyticOnNhd ℝ (fun h => fderiv ℝ r.B h (h * (pick ι * write.lin η.1.2.1))
        + r.R h η.2) Set.univ := fun x _ =>
      (analyticAt_fderiv_apply (hr.output _ (Set.mem_univ _)) analyticAt_id
        (analyticAt_matrix_mul analyticAt_id analyticAt_const)).fun_add
          (hr.motion _ _ (Set.mem_univ _))
    refine h3.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0)
      ?_ (Set.mem_univ h₀)
    have h4 : ∀ᶠ h in 𝓝 (0 : Matrix (Fin 2) d ℝ), ∀ t j, |(h * pick ι) t j| < 1 := by
      refine eventually_all.2 fun t => eventually_all.2 fun j => ?_
      have h5 : Continuous fun h : Matrix (Fin 2) d ℝ => |(h * pick ι) t j| := by
        simp only [Matrix.mul_apply]
        exact (continuous_finsetSum _ fun l _ => ((continuous_apply l).comp
          (continuous_apply t)).mul continuous_const).abs
      refine h5.continuousAt.eventually_lt continuousAt_const ?_
      rw [Matrix.zero_mul]
      simp
    filter_upwards [h4] with x hx
    have h5 := h1 _ hx
    rw [Matrix.mul_assoc, hpick, Matrix.mul_one, Matrix.mul_assoc] at h5
    exact h5

/-- On a sequence of one repeated nice word, only the motion `0` of the word vector is flat with
`η = 0`. -/
private theorem eq_zero_of_repeat (hp : p.lin = 0) (hχ : χ.Pos)
    (hinj : ∀ m : Matrix (Fin 2) n ℝ, (∀ t j, |m t j| ≤ 1) →
      Function.Injective (fderiv ℝ r.B (m * P))) {w : Word d n} (hw : Nice W P w) {δ : d → ℝ}
    (h : stepMap p write skip r W K P χ (1, Matrix.of fun _ => w.e, nums fun _ => w)
      (Matrix.of fun _ => δ, 0) = 0) : δ = 0 := by
  have h1 := (stepMap_nums (K := K) hp hχ (a := fun _ => w) (fun _ => hw.i_ne) (fun _ => δ)
    (0 : Dir ρ p write skip r)).symm.trans h
  have h2 : write.lin (0 : Dir ρ p write skip r).1.2.1 = 0 := map_zero _
  have h3 : r.R (outs w w * P) (0 : Dir ρ p write skip r).2 = 0 := map_zero _
  rw [h2, h3, Matrix.mul_zero, add_zero, add_zero] at h1
  have h4 := hinj _ (outs_le hw.o_le hw.o_le) (h1.trans (map_zero _).symm)
  refine injective_rowMap hχ w.e ((hw.visible _ ?_).trans (map_zero _).symm)
  have h5 : first w (argMove χ W 0 0 (fun _ => δ) w) ᵥ* P = 0 := congrFun h4 0
  have h6 : argMove χ W 0 0 (fun _ => δ) w
      = fun g j => (fderiv ℝ (rowMap χ) w.e δ ᵥ* W) (g, j) := by
    funext g j
    rw [argMove, vecMul_zero, add_zero, Pi.zero_apply, add_zero]
  rwa [h6] at h5

/-- The directions that are flat on all sequences of two nice words, with some motions of the word
vectors. -/
private noncomputable def flatDirs (p : Slot (Peep × n → ℝ)) (write : Slot (Matrix n d ℝ))
    (skip : Slot (Matrix d d ℝ)) (r : Rest (Fin 2) d) (W : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) (P : Matrix n d ℝ) (χ : Normalization) :
    Submodule ℝ (Dir ρ p write skip r) where
  carrier := {η | ∃ δ : Word d n → d → ℝ, IsFlat W K P χ δ η}
  zero_mem' := ⟨0, fun _ _ => map_zero _⟩
  add_mem' := by
    rintro η η' ⟨δ, h⟩ ⟨δ', h'⟩
    refine ⟨δ + δ', fun a ha => ?_⟩
    refine (map_add (stepMap p write skip r W K P χ (1, Matrix.of fun t => (a t).e, nums a))
      (Matrix.of fun t => δ (a t), η) (Matrix.of fun t => δ' (a t), η')).trans ?_
    rw [h a ha, h' a ha, add_zero]
  smul_mem' := by
    rintro x η ⟨δ, h⟩
    refine ⟨x • δ, fun a ha => ?_⟩
    refine (map_smul (stepMap p write skip r W K P χ (1, Matrix.of fun t => (a t).e, nums a)) x
      (Matrix.of fun t => δ (a t), η)).trans ?_
    rw [h a ha, smul_zero]

/-- A space on which two linear maps are injective together, the second one with values in `S`. -/
private theorem finrank_le_of_pair {M A B : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A] [AddCommGroup B] [Module ℝ B]
    [FiniteDimensional ℝ B] {N : Submodule ℝ M} (f : M →ₗ[ℝ] A) (g : M →ₗ[ℝ] B)
    {S : Submodule ℝ B} (hS : ∀ x ∈ N, g x ∈ S) (h : ∀ x ∈ N, f x = 0 → g x = 0 → x = 0) :
    Module.finrank ℝ N ≤ Module.finrank ℝ A + Module.finrank ℝ S := by
  rw [← Module.finrank_prod]
  let l : N →ₗ[ℝ] A × S := (f ∘ₗ N.subtype).prod
    (LinearMap.codRestrict S (g ∘ₗ N.subtype) fun x => hS x x.2)
  refine LinearMap.finrank_le_finrank_of_injective (f := l) ((injective_iff_map_eq_zero l).2
    fun x hx => Subtype.ext (h x x.2 (congrArg Prod.fst hx) ?_))
  exact congrArg Subtype.val (congrArg Prod.snd hx)

open Classical in
/-- **The dimension of the flat directions with independent numbers.** -/
private theorem finrank_flatDirs_le [DecidableEq d] [DecidableEq n] [DecidableEq ρ]
    (hp : p.lin = 0) (hskip : skip.lin = 0) (hχ : χ.Pos) {ι : d → n}
    (hι : P.submatrix ι id = 1) (hrow : ∀ j, P j ≠ 0) (hK : ∃ K' : Matrix ρ n ℝ, K' * K = 1)
    (hdet : ∀ g : Gate, (Matrix.of fun l k => W l (g, ι k)).det ≠ 0) (hr : r.Analytic)
    (hinj : ∀ m : Matrix (Fin 2) n ℝ, (∀ t j, |m t j| ≤ 1) →
      Function.Injective (fderiv ℝ r.B (m * P)))
    {plain : Prop} (hplain : plain → write.lin = 0) :
    Module.finrank ℝ (flatDirs p write skip r W K P χ) ≤ Fintype.card d ^ 2 + Fintype.card d
      + if plain then Module.finrank ℝ (commonKer r.R) else Module.finrank ℝ r.pairs := by
  have key : ∀ η ∈ flatDirs p write skip r W K P χ, (η.1.1.2.1 = 0 ∧ ∃ (Z : Matrix d d ℝ)
      (a : d → ℝ), η.1.1.1 = Z * W ∧ η.1.1.2.2.1 = a ᵥ* W) ∧
      write.lin η.1.2.1 = P * (pick ι * write.lin η.1.2.1) ∧
      (pick ι * write.lin η.1.2.1, η.2) ∈ r.pairs := by
    rintro η ⟨δ, h⟩
    have h1 := h.still hp hχ hι hrow hdet hinj
    exact ⟨IsFlat.weights hχ (hdet .f) hK h1, h.later hp hχ hι hr hinj h1⟩
  -- the columns of the forget gates and the rows of `P` determine the direction
  let f : Dir ρ p write skip r →ₗ[ℝ] Matrix d d ℝ × (d → ℝ) :=
    { toFun := fun η => (Matrix.of fun l k => η.1.1.1 l (Gate.f, ι k),
        fun k => η.1.1.2.2.1 (Gate.f, ι k))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g : Dir ρ p write skip r →ₗ[ℝ] Matrix d d ℝ × r.U :=
    { toFun := fun η => (pick ι * write.lin η.1.2.1, η.2)
      map_add' := fun x y => by
        have h1 : write.lin (x + y).1.2.1 = write.lin x.1.2.1 + write.lin y.1.2.1 := map_add _ _ _
        rw [h1, Matrix.mul_add]
        rfl
      map_smul' := fun a x => by
        have h1 : write.lin (a • x).1.2.1 = a • write.lin x.1.2.1 := map_smul _ _ _
        rw [h1, Matrix.mul_smul]
        rfl }
  have hinj' : ∀ η ∈ flatDirs p write skip r W K P χ, f η = 0 → write.lin η.1.2.1 = 0 →
      η.2 = 0 → η = 0 := by
    intro η hη h1 h2 h3
    obtain ⟨⟨h4, Z, a, h5, h6⟩, -⟩ := key η hη
    obtain ⟨⟨⟨W', R', b', q'⟩, p', a'⟩, u'⟩ := η
    simp only at h2 h3 h4 h5 h6
    have h7 : Z * (Matrix.of fun l k => W l (Gate.f, ι k)) = 0 := by
      refine Eq.trans (Matrix.ext fun l k => ?_) (congrArg Prod.fst h1)
      show _ = W' l (Gate.f, ι k)
      rw [h5]
      rfl
    have h8 : a ᵥ* (Matrix.of fun l k => W l (Gate.f, ι k)) = 0 := by
      refine Eq.trans (funext fun k => ?_) (congrArg Prod.snd h1)
      show _ = b' (Gate.f, ι k)
      rw [h6]
      rfl
    have h9 : Z = 0 := by
      have e := congrArg (· * (Matrix.of fun l k => W l (Gate.f, ι k))⁻¹) h7
      simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hdet .f)),
        Matrix.mul_one, Matrix.zero_mul] using e
    have h10 : a = 0 := Matrix.eq_zero_of_vecMul_eq_zero (hdet .f) h8
    have h11 : q' = 0 := p.lin_injective (by rw [hp]; rfl)
    have h12 : p' = 0 := write.lin_injective (h2.trans (map_zero _).symm)
    have h13 : a' = 0 := skip.lin_injective (by rw [hskip]; rfl)
    rw [h9, Matrix.zero_mul] at h5
    rw [h10, zero_vecMul] at h6
    rw [h3, h4, h5, h6, h11, h12, h13]
    rfl
  have hdim : Module.finrank ℝ (Matrix d d ℝ × (d → ℝ)) = Fintype.card d ^ 2 + Fintype.card d := by
    rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card]
    ring
  rw [← hdim]
  split_ifs with hpl
  · -- a plain layer
    refine finrank_le_of_pair f (LinearMap.snd ℝ _ r.U) (fun η hη => ?_) fun η hη h1 h2 =>
      hinj' η hη h1 (by rw [hplain hpl]; rfl) h2
    refine mem_commonKer.2 fun x => ?_
    have h1 := (key η hη).2.2 x
    have h2 : write.lin η.1.2.1 = 0 := by rw [hplain hpl]; rfl
    simp only [h2, Matrix.mul_zero, map_zero, zero_add] at h1
    exact h1
  · refine finrank_le_of_pair f g (fun η hη => (key η hη).2.2) fun η hη h1 h2 =>
      hinj' η hη h1 ?_ (congrArg Prod.snd h2)
    have h3 : pick ι * write.lin η.1.2.1 = 0 := congrArg Prod.fst h2
    rw [(key η hη).2.1, h3, Matrix.mul_zero]

end Layer

section Table

variable {d n ρ : Type} [Fintype d] [Fintype n] [Fintype ρ]
  {p : Slot (Peep × n → ℝ)} {write : Slot (Matrix n d ℝ)} {skip : Slot (Matrix d d ℝ)}
  {r : Rest (Fin 2) d} {W : Matrix d (Gate × n) ℝ} {K : Matrix n ρ ℝ} {P : Matrix n d ℝ}
  {χ : Normalization}

/-! ### From independent numbers to the numbers of a table -/

/-- A linear map that depends analytically on a parameter, at a vector that does so too. -/
private theorem analyticAt_linear_flr {X V E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : X → V →ₗ[ℝ] E} {v : X → V} {x₀ : X}
    (hM : ∀ u, AnalyticAt ℝ (fun x => M x u) x₀) (hv : AnalyticAt ℝ v x₀) :
    AnalyticAt ℝ (fun x => M x (v x)) x₀ := by
  let b := Module.finBasis ℝ V
  have h1 : (fun x => M x (v x)) = fun x => ∑ i, b.repr (v x) i • M x (b i) := funext fun x => by
    conv_lhs => rw [← b.sum_repr (v x), map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [h1]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (((LinearMap.toContinuousLinearMap (b.coord i)).analyticAt _).comp_of_eq hv rfl).fun_smul
      (hM (b i))

/-- The motion of the output on two tokens is analytic in `μ`, the hidden state and the numbers. -/
private theorem analyticAt_stepMap (hχ : χ.Pos) (hr : r.Analytic)
    (y : Matrix (Fin 2) d ℝ × Dir ρ p write skip r)
    (x₀ : ℝ × Matrix (Fin 2) d ℝ × (Fin 2 × (Gate × n) → ℝ)) :
    AnalyticAt ℝ (fun x => stepMap p write skip r W K P χ x y) x₀ := by
  have hμ : AnalyticAt ℝ (fun x : ℝ × Matrix (Fin 2) d ℝ × (Fin 2 × (Gate × n) → ℝ) => x.1) x₀ :=
    analyticAt_fst
  have hh : AnalyticAt ℝ (fun x : ℝ × Matrix (Fin 2) d ℝ × (Fin 2 × (Gate × n) → ℝ) => x.2.1) x₀ :=
    analyticAt_fst.comp analyticAt_snd
  have hς : AnalyticAt ℝ (fun x : ℝ × Matrix (Fin 2) d ℝ × (Fin 2 × (Gate × n) → ℝ) => x.2.2) x₀ :=
    analyticAt_snd.comp analyticAt_snd
  have hm := analyticAt_lstmM hς
  have hmP := analyticAt_matrix_mul hm (analyticAt_const (v := P))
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
      (hμ.fun_smul (analyticAt_matrix_mul hm analyticAt_const)))).fun_add
        (hμ.fun_smul ((hr.motion y.2.2 _ (Set.mem_univ _)).comp_of_eq hmP rfl))

/-- **The equations of a flat direction on all sequences of two words** of a table with the word
vectors `x.2.1` and the numbers `x.2.2`, times `μ = x.1`. -/
private noncomputable def wordMap (p : Slot (Peep × n → ℝ)) (write : Slot (Matrix n d ℝ))
    (skip : Slot (Matrix d d ℝ)) (r : Rest (Fin 2) d) (W : Matrix d (Gate × n) ℝ)
    (K : Matrix n ρ ℝ) (P : Matrix n d ℝ) (χ : Normalization) (V : Type)
    (x : ℝ × Matrix V d ℝ × (V × (Gate × n) → ℝ)) :
    (Matrix V d ℝ × Dir ρ p write skip r) →ₗ[ℝ] ((Fin 2 → V) → r.Y) where
  toFun y c := stepMap p write skip r W K P χ
    (x.1, x.2.1.submatrix c id, fun i => x.2.2 (c i.1, i.2)) (y.1.submatrix c id, y.2)
  map_add' y y' := funext fun c => map_add (stepMap p write skip r W K P χ
    (x.1, x.2.1.submatrix c id, fun i => x.2.2 (c i.1, i.2)))
      (y.1.submatrix c id, y.2) (y'.1.submatrix c id, y'.2)
  map_smul' a y := funext fun c => map_smul (stepMap p write skip r W K P χ
    (x.1, x.2.1.submatrix c id, fun i => x.2.2 (c i.1, i.2))) a (y.1.submatrix c id, y.2)

/-- These equations are analytic in `μ`, the table and the numbers. -/
private theorem analyticAt_wordMap (hχ : χ.Pos) (hr : r.Analytic) {V : Type} [Fintype V]
    (y : Matrix V d ℝ × Dir ρ p write skip r) (x₀ : ℝ × Matrix V d ℝ × (V × (Gate × n) → ℝ)) :
    AnalyticAt ℝ (fun x => wordMap p write skip r W K P χ V x y) x₀ := by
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
  exact (analyticAt_stepMap hχ hr (y.1.submatrix c id, y.2) _).comp_of_eq h1 rfl

/-- **From a table with free numbers to one with the true numbers.** If the flat directions on all
sequences of two words form a space of dimension at most `k` for `μ = 1`, some table and some free
numbers, then they do so for `μ = 1/λ`, some large `λ`, some table and its true numbers. -/
private theorem exists_table_flr (hχ : χ.Pos) (hr : r.Analytic) {c : Matrix d (Gate × n) ℝ}
    {y : d → ℝ} (hy : ∀ i, 0 < (y ᵥ* c) i) (hyi : LinearIndependent ℚ (y ᵥ* c)) {V : Type}
    [Fintype V] {E₀ : Matrix V d ℝ} {ς₀ : V × (Gate × n) → ℝ} {k : ℕ}
    (hk : Module.finrank ℝ (LinearMap.ker (wordMap p write skip r W K P χ V (1, E₀, ς₀))) ≤ k) :
    ∃ (E : Matrix V d ℝ) (lam : ℝ), 0 < lam ∧
      Module.finrank ℝ (LinearMap.ker (wordMap p write skip r W K P χ V
        (lam⁻¹, E, fun i => Real.sigmoid (lam * (χ.map E * c) i.1 i.2)))) ≤ k := by
  classical
  obtain ⟨𝒳, h𝒳, h𝒳c, hne, hz, -⟩ := exists_nhd_of_gates (T := V) (ι := Unit) hχ hy
    (f := fun _ _ => 1) (fun _ => analyticOnNhd_const) fun _ => ⟨0, one_ne_zero⟩
  -- a complement of the kernel at `μ = 1`
  set N₀ := LinearMap.ker (wordMap p write skip r W K P χ V (1, E₀, ς₀)) with hN₀
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl N₀
  have hU₀ : Function.Injective ((wordMap p write skip r W K P χ V (1, E₀, ς₀)) ∘ₗ U.subtype) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
    have h1 : (x : Matrix V d ℝ × Dir ρ p write skip r) ∈ N₀ ⊓ U := ⟨hx, x.2⟩
    rwa [hU.inf_eq_bot, Submodule.mem_bot] at h1
  -- at `μ = 1` the equations are injective on it for generic tables and numbers
  have h1 := generically_injective (P := Matrix V d ℝ × (V × (Gate × n) → ℝ))
    (fun q => (wordMap p write skip r W K P χ V (1, q)) ∘ₗ U.subtype)
    (fun x q _ => (analyticAt_wordMap hχ hr x.1 (1, q)).comp_of_eq
      (f := fun q : Matrix V d ℝ × (V × (Gate × n) → ℝ) => ((1 : ℝ), q))
        (analyticAt_const.prod analyticAt_id) rfl) (p₀ := (E₀, ς₀)) hU₀
  obtain ⟨⟨E₁, ς₁⟩, ⟨hE₁, -⟩, h2⟩ := exists_mem_open_of_generically h1
    (h𝒳.prod (isOpen_univ (X := V × (Gate × n) → ℝ))) (hne.prod ⟨fun _ => 1, Set.mem_univ _⟩)
  -- so they are at the true numbers of some table, for large weights of the gates
  have h3 := eventually_exists_injective_of_gates (T := V) hχ hyi h𝒳 h𝒳c hz isPreconnected_univ
    (Set.mem_univ _) (𝒯 := fun q => (wordMap p write skip r W K P χ V q) ∘ₗ U.subtype)
    (fun x q _ => analyticAt_wordMap hχ hr x.1 q) ⟨E₁, hE₁, ς₁, Set.mem_univ _, h2⟩
  obtain ⟨lam, ⟨E, -, hinj⟩, hlam⟩ := (h3.and (eventually_gt_atTop 0)).exists
  refine ⟨E, lam, hlam, ?_⟩
  refine (finrank_le_of_disjoint_compl hU ((Submodule.eq_bot_iff _).2 fun x hx => ?_)).trans hk
  have h5 : (⟨x, hx.2⟩ : U) = 0 := (injective_iff_map_eq_zero _).1 hinj ⟨x, hx.2⟩ hx.1
  exact congrArg Subtype.val h5

end Table

section Block

variable {d n ρ : Type} [Fintype d] [Fintype n] [Fintype ρ]

/-! ### The motion of the output of a layer with its projection -/

/-- The product of two matrices that move along curves. -/
private theorem hasDerivAt_mul_matrix_flr {m k l : Type} [Fintype m] [Fintype k] [Fintype l]
    {f : ℝ → Matrix m k ℝ} {g : ℝ → Matrix k l ℝ} {f' : Matrix m k ℝ} {g' : Matrix k l ℝ} {s : ℝ}
    (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun r => f r * g r) (f' * g s + f s * g') s :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hasDerivAt_mul_apply
    (fun a => hasDerivAt_pi.1 (hasDerivAt_pi.1 hf i) a)
    fun a => hasDerivAt_pi.1 (hasDerivAt_pi.1 hg a) j

/-- A point that moves along a line. -/
private theorem hasDerivAt_line_flr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x x' : E) :
    HasDerivAt (fun s : ℝ => x + s • x') x' 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x').const_add x

/-- The value of a slot along a line of its trained numbers. -/
private theorem hasDerivAt_slot_flr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Slot E)
    (x x' : s.Q) : HasDerivAt (fun r : ℝ => s.val (x + r • x')) (s.lin x') 0 := by
  simp only [Slot.val_add_smul]
  exact hasDerivAt_line_flr _ _

/-- The two partial derivatives of a map of two variables add up to the derivative along a line in
both variables. -/
private theorem fderiv_add_fderiv_flr {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} (x x' : E) (y y' : F) {g' : G}
    (hf : DifferentiableAt ℝ (fun p : E × F => f p.1 p.2) (x, y))
    (h : HasDerivAt (fun s : ℝ => f (x + s • x') (y + s • y')) g' 0) :
    fderiv ℝ (fun q => f q y) x x' + fderiv ℝ (f x) y y' = g' := by
  have h2 : HasDerivAt (fun s : ℝ => f (x + s • x') (y + s • y'))
      (fderiv ℝ (fun p : E × F => f p.1 p.2) (x, y) (x', y')) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hf.hasFDerivAt
      ((hasDerivAt_line_flr x x').prodMk (hasDerivAt_line_flr y y')) (by simp)
  have h3 : HasFDerivAt (fun q => f q y) ((fderiv ℝ (fun p : E × F => f p.1 p.2) (x, y)).comp
      (ContinuousLinearMap.inl ℝ E F)) x :=
    HasFDerivAt.comp (g := fun p : E × F => f p.1 p.2) x hf.hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
  have h4 : HasFDerivAt (f x) ((fderiv ℝ (fun p : E × F => f p.1 p.2) (x, y)).comp
      (ContinuousLinearMap.inr ℝ E F)) y :=
    HasFDerivAt.comp (g := fun p : E × F => f p.1 p.2) y hf.hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
  rw [← h2.unique h, h3.fderiv, h4.fderiv]
  show fderiv ℝ _ (x, y) (x', 0) + fderiv ℝ _ (x, y) (0, y') = _
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- The layer with its skip is differentiable in its weights and the hidden state together. -/
private theorem differentiable_cellBlock_flr {C : Cells d n ρ} {T : ℕ}
    (hC : AnalyticOnNhd ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
      C.out T p.1 p.2.1 p.2.2) Set.univ)
    {read : Matrix n d ℝ → Matrix n ρ ℝ} (hread : Differentiable ℝ read)
    {write : Slot (Matrix n d ℝ)} {skip : Slot (Matrix d d ℝ)} {χ : Normalization} (hχ : χ.Pos) :
    Differentiable ℝ (fun x : (C.Wt × write.Q × skip.Q) × Matrix (Fin T) d ℝ =>
      x.2 * skip.val x.1.2.2 + C.out T x.1.1 (read (write.val x.1.2.1)) (χ.map x.2)
        * write.val x.1.2.1) := by
  have hval : Differentiable ℝ write.val := fun x =>
    (write.analyticOnNhd_val x (Set.mem_univ _)).differentiableAt
  have hvalA : Differentiable ℝ skip.val := fun x =>
    (skip.analyticOnNhd_val x (Set.mem_univ _)).differentiableAt
  have hmap : Differentiable ℝ (χ.map : Matrix (Fin T) d ℝ → Matrix (Fin T) d ℝ) := fun x =>
    (Normalization.analyticOnNhd_map hχ x (Set.mem_univ _)).differentiableAt
  have hCd : Differentiable ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
      C.out T p.1 p.2.1 p.2.2) := fun x => (hC x (Set.mem_univ _)).differentiableAt
  have hG : Differentiable ℝ (fun x : (C.Wt × write.Q × skip.Q) × Matrix (Fin T) d ℝ =>
      (x.1.1, read (write.val x.1.2.1), χ.map x.2)) := (differentiable_fst.fst).prodMk
    ((hread.comp (hval.comp (differentiable_fst.snd.fst))).prodMk (hmap.comp differentiable_snd))
  have hmul : Differentiable ℝ (fun x : Matrix (Fin T) d ℝ × Matrix d d ℝ => x.1 * x.2) :=
    fun x => (analyticAt_matrix_mul analyticAt_fst analyticAt_snd).differentiableAt
  have hmul' : Differentiable ℝ (fun x : Matrix (Fin T) n ℝ × Matrix n d ℝ => x.1 * x.2) :=
    fun x => (analyticAt_matrix_mul analyticAt_fst analyticAt_snd).differentiableAt
  exact (hmul.comp (differentiable_snd.prodMk (hvalA.comp differentiable_fst.snd.snd))).add
    (hmul'.comp ((hCd.comp hG).prodMk (hval.comp differentiable_fst.snd.fst)))

/-- **The motion of the output of a layer with its skip,** when its weights and the hidden state
move together. -/
private theorem fderiv_cellBlock_flr {C : Cells d n ρ} {T : ℕ}
    (hC : AnalyticOnNhd ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
      C.out T p.1 p.2.1 p.2.2) Set.univ)
    {read : Matrix n d ℝ → Matrix n ρ ℝ} (hread : Differentiable ℝ read)
    {write : Slot (Matrix n d ℝ)} {skip : Slot (Matrix d d ℝ)} {χ : Normalization} (hχ : χ.Pos)
    (w w' : C.Wt) (p p' : write.Q) (a a' : skip.Q) (h h' : Matrix (Fin T) d ℝ) :
    fderiv ℝ (fun q => (cellBlock C read write skip χ).out T q h) (w, p, a) (w', p', a')
        + fderiv ℝ ((cellBlock C read write skip χ).out T (w, p, a)) h h'
      = h' * skip.val a + h * skip.lin a'
        + (fderiv ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ => C.out T p.1 p.2.1 p.2.2)
            (w, read (write.val p), χ.map h)
            (w', fderiv ℝ read (write.val p) (write.lin p'), fderiv ℝ χ.map h h') * write.val p
          + C.out T w (read (write.val p)) (χ.map h) * write.lin p') := by
  -- the derivative along a line, computed by the rules for products
  have e1 := hasDerivAt_mul_matrix_flr (hasDerivAt_line_flr h h') (hasDerivAt_slot_flr skip a a')
  have eK : HasDerivAt (fun s : ℝ => read (write.val (p + s • p')))
      (fderiv ℝ read (write.val p) (write.lin p')) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hread (write.val p)).hasFDerivAt
      (hasDerivAt_slot_flr write p p') (by simp)
  have ev : HasDerivAt (fun s : ℝ => χ.map (h + s • h')) (fderiv ℝ χ.map h h') 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (Normalization.analyticOnNhd_map hχ h
      (Set.mem_univ _)).differentiableAt.hasFDerivAt (hasDerivAt_line_flr h h') (by simp)
  have eC := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (hC (w, read (write.val p), χ.map h) (Set.mem_univ _)).differentiableAt.hasFDerivAt
    ((hasDerivAt_line_flr w w').prodMk (eK.prodMk ev)) (by simp)
  have e3 := e1.add (hasDerivAt_mul_matrix_flr eC (hasDerivAt_slot_flr write p p'))
  simp only [zero_smul, add_zero, Function.comp_apply] at e3
  exact fderiv_add_fderiv_flr (E := C.Wt × write.Q × skip.Q)
    (f := (cellBlock C read write skip χ).out T) (w, p, a) (w', p', a') h h'
    (differentiable_cellBlock_flr hC hread hχ _) e3

/-- A differentiable map of two variables is differentiable in the second one. -/
private theorem differentiable_right_flr {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F → G} (hf : Differentiable ℝ (fun p : E × F => f p.1 p.2)) (x : E) :
    Differentiable ℝ (f x) := fun y =>
  (HasFDerivAt.comp (g := fun p : E × F => f p.1 p.2) y (hf (x, y)).hasFDerivAt
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)).differentiableAt

/-- The layer with its skip is differentiable in the hidden state. -/
private theorem differentiable_cellBlock_out_flr {C : Cells d n ρ} {T : ℕ}
    (hC : AnalyticOnNhd ℝ (fun p : C.Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
      C.out T p.1 p.2.1 p.2.2) Set.univ)
    {read : Matrix n d ℝ → Matrix n ρ ℝ} (hread : Differentiable ℝ read)
    {write : Slot (Matrix n d ℝ)} {skip : Slot (Matrix d d ℝ)} {χ : Normalization} (hχ : χ.Pos)
    (q : C.Wt × write.Q × skip.Q) :
    Differentiable ℝ ((cellBlock C read write skip χ).out T q) :=
  differentiable_right_flr (E := C.Wt × write.Q × skip.Q)
    (f := (cellBlock C read write skip χ).out T) (differentiable_cellBlock_flr hC hread hχ) q

omit [Fintype n] [Fintype ρ] in
/-- **The motion of the output of the part of the network before a block,** when the hidden state
and all weights move. -/
private theorem fderiv_beforeBlock_flr {b : Block d} {r : Rest (Fin 2) d} (hr : r.Analytic)
    {q q' : b.Wt} {h h' y : Matrix (Fin 2) d ℝ} (hb : DifferentiableAt ℝ (b.out 2 q) h)
    (hy : b.out 2 q h = y)
    (u : r.U) :
    fderiv ℝ (beforeBlock r b q).B h h' + (beforeBlock r b q).R h (q', u)
      = fderiv ℝ r.B y (fderiv ℝ (fun q => b.out 2 q h) q q' + fderiv ℝ (b.out 2 q) h h')
        + r.R y u := by
  subst hy
  have e1 : HasFDerivAt (fun h => r.B (b.out 2 q h)) _ h := HasFDerivAt.comp (g := r.B)
    (f := b.out 2 q) h (hr.output _ (Set.mem_univ (b.out 2 q h))).differentiableAt.hasFDerivAt
      hb.hasFDerivAt
  have e2 : fderiv ℝ (beforeBlock r b q).B h h'
      = fderiv ℝ r.B (b.out 2 q h) (fderiv ℝ (b.out 2 q) h h') := DFunLike.congr_fun e1.fderiv h'
  rw [map_add, add_comm (fderiv ℝ r.B (b.out 2 q h) _), add_assoc]
  exact congrArg₂ (fun x y : r.Y => x + y) e2 rfl

end Block

section Absorb

variable {d n ρ : Type} [Fintype d] [Fintype n] [Fintype ρ]

/-! ### Affine maps of the inputs, and the numbers of the layer -/

/-- **The cells absorb affine maps of their inputs:** if the inputs `v` move by `v Z + a` and the
weights by `Ẇ = -Z W`, `ḃ = -a W`, then the outputs stand still. -/
private theorem lstm_absorbs (p : Slot (Peep × n → ℝ)) {T : ℕ} (W : Matrix d (Gate × n) ℝ)
    (R : Matrix ρ (Gate × n) ℝ) (b : Gate × n → ℝ) (q : p.Q) (K : Matrix n ρ ℝ)
    (v v' : Matrix (Fin T) d ℝ) (Z : Matrix d d ℝ) (a : d → ℝ)
    (hv : v' = v * Z + Matrix.of fun _ => a) :
    fderiv ℝ (fun q : (lstm p : Cells d n ρ).Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
      (lstm p : Cells d n ρ).out T q.1 q.2.1 q.2.2) ((W, R, b, q), K, v)
        ((-(Z * W), 0, -(a ᵥ* W), 0), 0, v') = 0 := by
  have hv' : ∀ t, v' t = v t ᵥ* Z + a := fun t => by rw [hv]; rfl
  refine fderiv_lstm_eq p ((W, R, b, q), K, v)
    ((-(Z * W), 0, -(a ᵥ* W), 0), 0, v') fun t j => ?_
  -- the contents and the outputs stand still after every token
  have key : ∀ t : Fin (T + 1), (∀ j, HasDerivAt (fun s : ℝ => (lstmStates (W + s • -(Z * W))
        (R + s • (0 : Matrix ρ (Gate × n) ℝ)) (b + s • -(a ᵥ* W)) (p.val (q + s • (0 : p.Q)))
        (K + s • (0 : Matrix n ρ ℝ)) (v + s • v') t).1 j) 0 0) ∧
      ∀ j, HasDerivAt (fun s : ℝ => (lstmStates (W + s • -(Z * W))
        (R + s • (0 : Matrix ρ (Gate × n) ℝ)) (b + s • -(a ᵥ* W)) (p.val (q + s • (0 : p.Q)))
        (K + s • (0 : Matrix n ρ ℝ)) (v + s • v') t).2 j) 0 0 := by
    intro t
    induction t using Fin.induction with
    | zero => exact ⟨fun j => hasDerivAt_const _ _, fun j => hasDerivAt_const _ _⟩
    | succ t ih =>
      obtain ⟨hc, hm⟩ := ih
      have hline : ∀ x x' : ℝ, HasDerivAt (fun s : ℝ => x + s * x') x' 0 := fun x x' => by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x').const_add x
      -- the arguments of the gates stand still
      have he : ∀ i, HasDerivAt (fun s : ℝ => arg (W + s • -(Z * W))
          (R + s • (0 : Matrix ρ (Gate × n) ℝ)) (b + s • -(a ᵥ* W))
          ((v + s • v') t)
          ((lstmStates (W + s • -(Z * W)) (R + s • (0 : Matrix ρ (Gate × n) ℝ))
            (b + s • -(a ᵥ* W)) (p.val (q + s • (0 : p.Q))) (K + s • (0 : Matrix n ρ ℝ))
            (v + s • v') t.castSucc).2
              ᵥ* (K + s • (0 : Matrix n ρ ℝ))) i) 0 0 := by
        intro i
        have e1 := hasDerivAt_vecMul_lstm (j := i) (s := 0)
          (r := fun s => (v + s • v') t)
          (r' := v' t)
          (R := fun s => W + s • -(Z * W)) (R' := -(Z * W))
          (fun l => hline _ _) (fun l => hline _ _)
        have e2 := fun l => hasDerivAt_vecMul_lstm (j := l) (s := 0) (r' := 0)
          (R := fun s => K + s • (0 : Matrix n ρ ℝ)) (R' := 0) hm (fun l => hline _ _)
        have e3 := hasDerivAt_vecMul_lstm (j := i) (s := 0)
          (R := fun s => R + s • (0 : Matrix ρ (Gate × n) ℝ)) (R' := 0) e2 (fun l => hline _ _)
        refine ((e1.add e3).add (hline (b i) (-(a ᵥ* W) i))).congr_deriv ?_
        have e4 : (fun _ : ρ => (0 : ℝ)) ᵥ* R = 0 := zero_vecMul R
        simp only [hv', e4, zero_smul, add_zero, zero_vecMul, vecMul_zero, Pi.zero_apply,
          vecMul_neg, Pi.neg_apply, add_vecMul, Pi.add_apply, vecMul_vecMul]
        ring
      have hπ : ∀ i, HasDerivAt (fun s : ℝ => p.val (q + s • (0 : p.Q)) i) 0 0 := by
        intro i
        simp only [smul_zero, add_zero]
        exact hasDerivAt_const _ _
      have h1 := fun j => hasDerivAt_lstmStep (e' := 0) (π' := 0) (c' := 0) (C' := 0) j he hπ hc
        rfl rfl rfl (by simp)
      exact ⟨fun j => (h1 j).1, fun j => (h1 j).2.congr_deriv (by simp)⟩
  exact (key t.succ).2 j

/-- LSTM cells are analytic for two tokens or any number of tokens, in the form that the lemmas on
layers need. -/
private theorem analytic_cells (p : Slot (Peep × n → ℝ)) (T : ℕ) :
    AnalyticOnNhd ℝ (fun x : (lstm p : Cells d n ρ).Wt × Matrix n ρ ℝ × Matrix (Fin T) d ℝ =>
      (lstm p : Cells d n ρ).out T x.1 x.2.1 x.2.2) Set.univ := analyticOnNhd_lstm p T

/-- A factor of the argument of a linear map and of a second term, taken out. -/
private theorem map_scale_flr {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {lam : ℝ} (hlam : lam ≠ 0) (L : E →L[ℝ] Y) (a b : E)
    (y : Y) : L (a + lam⁻¹ • b) + lam⁻¹ • y = lam⁻¹ • (L (lam • a + b) + y) := by
  rw [smul_add, ← map_smul, smul_add, smul_smul, inv_mul_cancel₀ hlam, one_smul]

/-- **`stepMap` at the true numbers:** the motion of the output of the part of the network before
the layer, times `μ = 1/λ`, if the weights of the cells move by `λ w'`. -/
private theorem stepMap_true {p : Slot (Peep × n → ℝ)} (hp : p.base = 0)
    {read : Matrix n d ℝ → Matrix n ρ ℝ} (hread : Differentiable ℝ read)
    {write : Slot (Matrix n d ℝ)} (p₀ : write.Q) {skip : Slot (Matrix d d ℝ)}
    (hskip : skip.base = 0) (hskip' : skip.lin = 0) {χ : Normalization} (hχ : χ.Pos)
    {r : Rest (Fin 2) d} (hr : r.Analytic) (c : Matrix d (Gate × n) ℝ) {lam : ℝ} (hlam : 0 < lam)
    (h h' : Matrix (Fin 2) d ℝ) (w' : (lstm p : Cells d n ρ).Wt) (p' : write.Q) (a' : skip.Q)
    (u : r.U) :
    stepMap p write skip r (halfZ c) (read (write.val p₀)) (write.val p₀) χ
        (lam⁻¹, h, gateSig c lam (χ.map h)) (h', (w', p', a'), u)
      = lam⁻¹ • (fderiv ℝ (beforeBlock r (cellBlock (lstm p : Cells d n ρ) read write skip χ)
            ((lam • halfZ c, 0, 0, 0), p₀, 0)).B h h'
          + (beforeBlock r (cellBlock (lstm p : Cells d n ρ) read write skip χ)
            ((lam • halfZ c, 0, 0, 0), p₀, 0)).R h ((lam • w', p', a'), u)) := by
  obtain ⟨ς, hς⟩ : ∃ ς, ς = gateSig c lam (χ.map h) := ⟨_, rfl⟩
  have hp0 : p.val 0 = 0 := by rw [Slot.val, hp, map_zero, add_zero]
  have hs0 : skip.val 0 = 0 := by rw [Slot.val, hskip, map_zero, add_zero]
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
    (lam • w') p₀ p' 0 a' h h'
  have e4 : (cellBlock (lstm p : Cells d n ρ) read write skip χ).out 2 (wt, p₀, 0) h
      = lstmM ς * write.val p₀ := by
    rw [← e1]
    show h * skip.val 0 + _ = _
    rw [hs0, Matrix.mul_zero, zero_add]
  have e5 := fderiv_beforeBlock_flr (q' := (lam • w', p', a')) (h' := h') hr
    (differentiable_cellBlock_out_flr (analytic_cells p 2) hread hχ (wt, p₀, 0) h) e4 u
  rw [← hς, ← hwt, e5, e3, e2, e1, hs0, hskip']
  show fderiv ℝ r.B (lstmM ς * write.val p₀) (lstmMove p (halfZ c) (read (write.val p₀)) (χ.map h) ς
      (fderiv ℝ χ.map h h', w') * write.val p₀ + lam⁻¹ • (lstmM ς * write.lin p'))
    + lam⁻¹ • r.R (lstmM ς * write.val p₀) u = _
  rw [← hX, LinearMap.zero_apply, Matrix.mul_zero, Matrix.mul_zero, zero_add, zero_add,
    Matrix.smul_mul]
  exact map_scale_flr hlam.ne' _ _ _ _

end Absorb

section Final

variable {d n ρ : Type} [Fintype d] [Fintype n] [Fintype ρ]

/-! ### The weights of the layer, and the table -/

/-- **The columns of the gates:** at some input `y` all arguments are positive and linearly
independent over the rational numbers, and for every gate the columns `ι` are a basis. -/
private theorem exists_columns_flr [DecidableEq d] {ι : d → n} (hinj : Function.Injective ι)
    (hd : IsEmpty d → IsEmpty n) : ∃ (c : Matrix d (Gate × n) ℝ) (y : d → ℝ),
      (∀ i, 0 < (y ᵥ* c) i) ∧ LinearIndependent ℚ (y ᵥ* c) ∧
        ∀ g : Gate, (Matrix.of fun l k => halfZ c l (g, ι k)).det ≠ 0 := by
  classical
  -- the determinants are not zero for generic columns
  have hQ : Generically fun p : Matrix d (Gate × n) ℝ × (d → ℝ) =>
      ∀ g : Gate, (Matrix.of fun l k => halfZ p.1 l (g, ι k)).det ≠ 0 := by
    refine Generically.all fun g => ⟨_, fun p _ => analyticAt_det_lstm fun a b => ?_, ?_,
      fun p hp => hp⟩
    · show AnalyticAt ℝ (fun y : Matrix d (Gate × n) ℝ × (d → ℝ) =>
        if g = .z then y.1 a (g, ι b) / 2 else y.1 a (g, ι b)) p
      have h1 : AnalyticAt ℝ (fun y : Matrix d (Gate × n) ℝ × (d → ℝ) => y.1 a (g, ι b)) p :=
        analyticAt_entry analyticAt_fst a (g, ι b)
      split_ifs
      · exact h1.div_const
      · exact h1
    · refine ⟨(Matrix.of fun l i => if i.2 = ι l then (if i.1 = .z then 2 else 1) else 0, 0), ?_⟩
      have h1 : (Matrix.of fun l k => halfZ (Matrix.of fun l (i : Gate × n) =>
          if i.2 = ι l then (if i.1 = .z then 2 else 1) else 0) l (g, ι k))
            = (1 : Matrix d d ℝ) := by
        refine Matrix.ext fun l k => ?_
        simp only [halfZ, Matrix.of_apply, Matrix.one_apply, hinj.eq_iff, @eq_comm _ k l]
        split_ifs <;> norm_num
      show (Matrix.of fun l k => halfZ (Matrix.of fun l (i : Gate × n) =>
          if i.2 = ι l then (if i.1 = .z then 2 else 1) else 0) l (g, ι k)).det ≠ 0
      rw [h1, Matrix.det_one]
      exact one_ne_zero
  have hc : ∀ i, AnalyticOnNhd ℝ (fun p : Matrix d (Gate × n) ℝ × (d → ℝ) => (p.2 ᵥ* p.1) i)
      Set.univ := fun i p _ => Finset.analyticAt_fun_sum _ fun l _ =>
    (analyticAt_pi_iff.1 analyticAt_snd l).fun_mul (analyticAt_entry analyticAt_fst l i)
  -- some columns with positive and independent arguments
  obtain ⟨p₀, hpos, hind⟩ : ∃ p₀ : Matrix d (Gate × n) ℝ × (d → ℝ), (∀ i, 0 < (p₀.2 ᵥ* p₀.1) i) ∧
      LinearIndependent ℚ (p₀.2 ᵥ* p₀.1) := by
    rcases isEmpty_or_nonempty d with hde | ⟨⟨l₀⟩⟩
    · have hn := hd hde
      exact ⟨0, fun i => isEmptyElim i.2, linearIndependent_empty_type⟩
    · obtain ⟨r, hr, hri⟩ := exists_pos_independent (Gate × n)
      have h1 : (fun l => if l = l₀ then (1 : ℝ) else 0) ᵥ* (Matrix.of fun _ : d => r) = r := by
        funext i
        simp only [vecMul, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact ⟨(Matrix.of fun _ => r, fun l => if l = l₀ then 1 else 0),
        fun i => by simpa only [h1] using hr i, by simpa only [h1] using hri⟩
  obtain ⟨p, hp, hpos', hind'⟩ := exists_rates_and hc hpos hind hQ
  exact ⟨p.1, p.2, hpos', hind', hp⟩

/-- **The flat directions of the network on all sequences of two words** are, up to the factor `λ`
of the weights of the cells, those of `wordMap` at the true numbers. -/
private theorem finrank_wordPairs_flr {p : Slot (Peep × n → ℝ)} (hp : p.base = 0)
    {read : Matrix n d ℝ → Matrix n ρ ℝ} (hread : Differentiable ℝ read)
    {write : Slot (Matrix n d ℝ)} (p₀ : write.Q) {skip : Slot (Matrix d d ℝ)}
    (hskip : skip.base = 0) (hskip' : skip.lin = 0) {χ : Normalization} (hχ : χ.Pos)
    {r : Rest (Fin 2) d} (hr : r.Analytic) (c : Matrix d (Gate × n) ℝ) {lam : ℝ} (hlam : 0 < lam)
    {V : Type} [Fintype V] (E : Matrix V d ℝ) :
    Module.finrank ℝ ((beforeBlock r (cellBlock (lstm p : Cells d n ρ) read write skip χ)
        ((lam • halfZ c, 0, 0, 0), p₀, 0)).wordPairs E)
      ≤ Module.finrank ℝ (LinearMap.ker (wordMap p write skip r (halfZ c) (read (write.val p₀))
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
        ((lam • halfZ c, 0, 0, 0), p₀, 0)).wordPairs E := ⟨_, rfl⟩
  have h1 : N.map Λ ≤ LinearMap.ker (wordMap p write skip r (halfZ c) (read (write.val p₀))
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
    have h3 := stepMap_true hp hread p₀ hskip hskip' hχ hr c hlam (E.submatrix s id)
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

end Final

variable {d n ρ : Type} [Fintype d] [Fintype n] [Fintype ρ]

/-- **An LSTM layer without a skip as the first layer of a network that reads words,** Proposition 8
(a): it absorbs affine maps of the normalized word vectors, and for large vocabularies nothing else
is flat, up to what the later layers let through. -/
theorem lstm_readsWords [DecidableEq d] [DecidableEq n] [DecidableEq ρ]
    {p : Slot (Peep × n → ℝ)} (hp : p.base = 0) (hp' : p.lin = 0)
    {read : Matrix n d ℝ → Matrix n ρ ℝ} (hread : AnalyticOnNhd ℝ read Set.univ)
    {write : Slot (Matrix n d ℝ)} {p₀ : write.Q} {ι : d → n}
    (hι : (write.val p₀).submatrix ι id = 1) (hrow : ∀ j, write.val p₀ j ≠ 0)
    (hK : ∃ K' : Matrix ρ n ℝ, K' * read (write.val p₀) = 1)
    {skip : Slot (Matrix d d ℝ)} (hskip : skip.base = 0) (hskip' : skip.lin = 0)
    {χ : Normalization} (hχ : χ.Pos) {plain : Prop} (hplain : plain → write.lin = 0) :
    (cellBlock (lstm p : Cells d n ρ) read write skip χ).ReadsWords plain χ := by
  classical
  have hread' : Differentiable ℝ read := fun x => (hread x (Set.mem_univ _)).differentiableAt
  constructor
  · -- affine maps of the normalized word vectors
    rintro ⟨⟨W, R, b, q⟩, p₁, a₁⟩
    let τ : (Matrix d d ℝ × (d → ℝ)) →ₗ[ℝ]
        ((Matrix d (Gate × n) ℝ × Matrix ρ (Gate × n) ℝ × (Gate × n → ℝ) × p.Q)
          × write.Q × skip.Q) :=
      { toFun := fun x => ((-(x.1 * W), 0, -(x.2 ᵥ* W), 0), 0, 0)
        map_add' := fun x y => by
          simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, add_vecMul, neg_add,
            Prod.mk_add_mk, add_zero]
        map_smul' := fun a x => by
          simp only [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, smul_vecMul, Prod.smul_mk,
            smul_neg, smul_zero, RingHom.id_apply] }
    refine ⟨τ, fun Z a T h h' hh => ?_⟩
    have h1 := fderiv_cellBlock_flr (write := write) (skip := skip)
      (analytic_cells (d := d) (n := n) (ρ := ρ) p T) hread' hχ (W, R, b, q)
      (-(Z * W), 0, -(a ᵥ* W), 0) p₁ 0 a₁ 0 h h'
    refine h1.trans ?_
    have h2 := lstm_absorbs p W R b q (read (write.val p₁)) (χ.map h) _ Z a hh
    have h3 : skip.val a₁ = 0 := by rw [Slot.val, hskip, hskip', LinearMap.zero_apply, add_zero]
    rw [map_zero, map_zero, map_zero, h2, h3, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, add_zero]
  · -- the weights of the gates
    have hinj : Function.Injective ι := by
      intro k k' h
      by_contra hne
      have h1 : ∀ k m, write.val p₀ (ι k) m = (1 : Matrix d d ℝ) k m := fun k m => by
        rw [← hι]
        rfl
      have h2 := h1 k k
      rw [h, h1, Matrix.one_apply_eq, Matrix.one_apply_ne (Ne.symm hne)] at h2
      exact zero_ne_one h2
    obtain ⟨c, y, hy, hyi, hdet⟩ := exists_columns_flr hinj
      fun hd => ⟨fun j => hrow j (Subsingleton.elim _ _)⟩
    refine ⟨(fun m : Matrix (Fin 2) n ℝ => m * write.val p₀) '' {m | ∀ t j, |m t j| ≤ 1},
      ?_, fun r hr hreg => ?_⟩
    · -- the outputs of the layer lie in a compact set
      refine IsCompact.image ?_ (continuous_id.matrix_mul continuous_const)
      have h1 : {m : Matrix (Fin 2) n ℝ | ∀ t j, |m t j| ≤ 1}
          = Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1) 1 := by
        ext m
        exact ⟨fun h t _ j _ => abs_le.1 (h t j), fun h t j =>
          abs_le.2 (h t (Set.mem_univ _) j (Set.mem_univ _))⟩
      rw [h1]
      exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hreg' : ∀ m : Matrix (Fin 2) n ℝ, (∀ t j, |m t j| ≤ 1) →
        Function.Injective (fderiv ℝ r.B (m * write.val p₀)) := fun m hm => hreg _ ⟨m, hm, rfl⟩
    -- there is a nice word
    obtain ⟨w₀, hw₀⟩ : ∃ w : Word d n, Nice (halfZ c) (write.val p₀) w := by
      obtain ⟨i, ε, hε, h1⟩ := exists_visible hι (hdet .z) 0 0 (fun _ => 1) 0
        fun _ => one_ne_zero
      obtain ⟨h2, h3⟩ := h1 i fun j => by simpa using hε
      exact ⟨_, h2, fun j => by simp, h3⟩
    have : Nonempty {w : Word d n // Nice (halfZ c) (write.val p₀) w} := ⟨⟨w₀, hw₀⟩⟩
    -- finitely many words are enough
    obtain ⟨n₀, hn₀⟩ := exists_words_finrank_le (T := Fin 2)
      (X := {w : Word d n // Nice (halfZ c) (write.val p₀) w}) (D := d → ℝ)
      (M := Dir ρ p write skip r) (Y := r.Y)
      (fun a => stepMap p write skip r (halfZ c) (read (write.val p₀)) (write.val p₀) χ
        (1, Matrix.of fun t => (a t).1.e, nums fun t => (a t).1))
      (fun x δ hx => eq_zero_of_repeat hp' hχ hreg' x.2 hx)
      (N := flatDirs p write skip r (halfZ c) (read (write.val p₀)) (write.val p₀) χ)
      (fun δ η h => ⟨fun w => if hw : Nice (halfZ c) (write.val p₀) w then δ ⟨w, hw⟩ else 0,
        fun a ha => by
          have h1 := h fun t => ⟨a t, ha t⟩
          have h2 : (Matrix.of fun t => if hw : Nice (halfZ c) (write.val p₀) (a t)
              then δ ⟨a t, hw⟩ else 0) = Matrix.of fun t => δ ⟨a t, ha t⟩ :=
            congrArg Matrix.of (funext fun t => dite_eq_left (ha t))
          exact (congrArg (fun m => stepMap p write skip r (halfZ c) (read (write.val p₀))
            (write.val p₀) χ (1, Matrix.of fun t => (a t).e, nums a) (m, η)) h2).trans h1⟩)
    refine ⟨n₀, fun V _ _ hV => ?_⟩
    obtain ⟨w, hw⟩ := hn₀ V hV
    -- the table of these words, with independent numbers
    have h1 := hw (LinearMap.ker (wordMap p write skip r (halfZ c) (read (write.val p₀))
      (write.val p₀) χ V (1, Matrix.of fun v => (w v).1.e, fun i => num (w i.1).1 i.2.2 i.2.1)))
      fun x hx a => congrFun (LinearMap.mem_ker.1 hx) a
    have h2 := h1.trans (finrank_flatDirs_le hp' hskip' hχ hι hrow hK hdet hr hreg' hplain)
    -- a table with its true numbers, for large weights
    obtain ⟨E, lam, hlam, h3⟩ := exists_table_flr hχ hr hy hyi h2
    refine ⟨E, ((lam • halfZ c, 0, 0, 0), p₀, 0), ?_⟩
    refine ((finrank_wordPairs_flr hp hread' p₀ hskip hskip' hχ hr c hlam E).trans h3).trans
      (le_of_eq ?_)
    congr

end LSTM
