import Diffusion.Exact.Good

/-!
# The sequences of the release are rich

Paper, Appendix A ("The scope of Theorem 5"): "The inputs range over all sequences with at least two
text tokens and with target images that vary in height and in width". Theorem 5 asks of the set of
sequences that one of them is `Rich`. Here are the sequences of the published code for a text and a
target image, and the proof that they are rich, if the text has two tokens or more and the image has
two rows and two columns or more.
-/

namespace Diffusion.Qwen21

/-- **A text of `m` tokens and a target image of `h × w` tokens,** as in the published code. The
text token `i` has the position `i` on all three axes. The image has the position `m` on the frame
axis, and its rows and columns are numbered around zero. The mask is block-causal: "A text token
attends to itself and to the tokens before it. The tokens of an image attend to the tokens before
the image and to each other, so target tokens attend to all tokens." -/
def Layout.textImage (m h w : ℕ) : Layout where
  n := m + h * w
  kind i := if (i : ℕ) < m then .text else .target
  pos i := if (i : ℕ) < m then fun _ => ((i : ℕ) : ℤ)
    else ![(m : ℤ), (((i - m) / w : ℕ) : ℤ) - ((h - h / 2 : ℕ) : ℤ),
      (((i - m) % w : ℕ) : ℤ) - ((w - w / 2 : ℕ) : ℤ)]
  sees r q := q ≤ r ∨ (m ≤ (r : ℕ) ∧ m ≤ (q : ℕ))
  dec _ _ := inferInstanceAs (Decidable (_ ∨ _ ∧ _))

/-- These sequences are rich, for texts of two tokens or more and images with two rows and two
columns or more. -/
theorem nonempty_rich_textImage {m h w : ℕ} (hm : 2 ≤ m) (hh : 2 ≤ h) (hw : 2 ≤ w) :
    Nonempty (Rich (Layout.textImage m h w)) := by
  have hhw : 2 * w ≤ h * w := Nat.mul_le_mul_right w hh
  have hn : (Layout.textImage m h w).n = m + h * w := rfl
  -- the image tokens in the places `(0, 0)`, `(1, 0)` and `(0, 1)`
  let s : Fin 2 → Fin (m + h * w) := fun i => ⟨i, by omega⟩
  let r : Fin 3 → Fin (m + h * w) := ![⟨m, by omega⟩, ⟨m + w, by omega⟩, ⟨m + 1, by omega⟩]
  have hs : ∀ i, ((s i : Fin (m + h * w)) : ℕ) < m := fun i => lt_of_lt_of_le i.2 hm
  have hr : ∀ j, m ≤ ((r j : Fin (m + h * w)) : ℕ) := by
    intro j
    fin_cases j
    · exact le_rfl
    · exact Nat.le_add_right m w
    · exact Nat.le_add_right m 1
  have e0 : ((r 0 : Fin (m + h * w)) : ℕ) = m := rfl
  have e1 : ((r 1 : Fin (m + h * w)) : ℕ) = m + w := rfl
  have e2 : ((r 2 : Fin (m + h * w)) : ℕ) = m + 1 := rfl
  have hp : ∀ j, (Layout.textImage m h w).pos (r j)
      = ![(m : ℤ), ((((r j : Fin (m + h * w)) - m) / w : ℕ) : ℤ) - ((h - h / 2 : ℕ) : ℤ),
        ((((r j : Fin (m + h * w)) - m) % w : ℕ) : ℤ) - ((w - w / 2 : ℕ) : ℤ)] := fun j =>
    ite_eq_right (not_lt.2 (hr j))
  refine ⟨{ s := s, r := r, text := fun i => ite_eq_left (hs i)
            target := fun j => ite_eq_right (not_lt.2 (hr j))
            sees_text := fun j i => Or.inl (Fin.le_def.2 ((hs i).le.trans (hr j)))
            sees_target := fun j j' => Or.inr ⟨hr j, hr j'⟩
            sees_self := fun i => Or.inl le_rfl
            pos_text := fun a => ?_, pos_height := ?_, pos_width := ?_ }⟩
  · -- consecutive positions of the text
    have h1 : (Layout.textImage m h w).pos (s 1) = fun _ => (((s 1 : Fin (m + h * w)) : ℕ) : ℤ) :=
      ite_eq_left (hs 1)
    have h0 : (Layout.textImage m h w).pos (s 0) = fun _ => (((s 0 : Fin (m + h * w)) : ℕ) : ℤ) :=
      ite_eq_left (hs 0)
    rw [h1, h0]
    rfl
  · -- the next row
    rw [hp, hp, e0, e1, Nat.add_sub_cancel_left, Nat.sub_self, Nat.div_self (by omega),
      Nat.mod_self, Nat.zero_div, Nat.zero_mod]
    funext a
    fin_cases a <;> simp
    ring
  · -- the next column
    rw [hp, hp, e0, e2, Nat.add_sub_cancel_left, Nat.sub_self, Nat.div_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.zero_div, Nat.zero_mod]
    funext a
    fin_cases a <;> simp
    ring

end Diffusion.Qwen21
