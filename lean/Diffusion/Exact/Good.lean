import Diffusion.Exact.Directions
import Diffusion.Exact.Text

/-!
# Theorem 5: the scope, the layouts, and generic weights

* `InScope`: the scope of Theorem 5. Paper, Appendix A ("The scope of Theorem 5").
* `Rich`: a layout with two text tokens and three target tokens, whose positions tell the rotation
  planes apart. Paper, there: "The inputs range over all sequences with at least two text tokens and
  with target images that vary in height and in width".
* `Good`: the conditions on the weights that the proof uses, for the timestep `0` of the text tokens
  and finitely many timesteps `t j`. "*Generic* refers to the modulations and to all weights." They
  depend on the weights of the timestep pathway only through the modulations at these timesteps,
  `modsAt`.
-/

namespace Diffusion.Qwen21

open Matrix
open scoped Matrix.Norms.Elementwise

namespace Design

/-- **The scope of Theorem 5:** at least one block, two heads and one rotation plane; hidden states
of width at least `9` (the paper says `d ≥ 10`, which is the same, since `d = 2 p H` is even), texts
at least as wide, inputs of width at least `2`, outputs of width at
least `3`, and at least three hidden units; positive and different frequencies of the timestep
pathway; positive constants in all normalizations; an activation like GELU; and different
frequencies between `0` and `π` for the rotation planes of one axis. -/
structure InScope (N : Design) : Prop where
  B_pos : 0 < N.B
  two_le_H : 2 ≤ N.H
  p_pos : 0 < N.p
  le_d : 9 ≤ N.d
  d_le_text : N.d ≤ N.text
  two_le_dIn : 2 ≤ N.dIn
  three_le_dOut : 3 ≤ N.dOut
  three_le_hid : 3 ≤ N.hid
  R_pos : 0 < N.R
  ω_pos : ∀ i, 0 < N.ω i
  ω_injective : Function.Injective N.ω
  ε_pos : 0 < N.ε
  εq_pos : 0 < N.εq
  εt_pos : 0 < N.εt
  act : GeluLike N.act
  freq_pos : ∀ j, 0 < N.freq j
  freq_lt : ∀ j, N.freq j < Real.pi
  freq_ne : ∀ j j', j ≠ j' → N.axis j = N.axis j' → N.freq j ≠ N.freq j'

end Design

/-- **A rich layout:** two text tokens at consecutive positions on all three axes, and three target
tokens, two of them next to the first one in height and in width. The target tokens attend to these
five tokens, and the text tokens attend to themselves. -/
structure Rich (Λ : Layout) where
  /-- the text tokens -/
  s : Fin 2 → Fin Λ.n
  /-- the target tokens -/
  r : Fin 3 → Fin Λ.n
  text : ∀ i, Λ.kind (s i) = .text
  target : ∀ j, Λ.kind (r j) = .target
  sees_text : ∀ j i, Λ.sees (r j) (s i)
  sees_target : ∀ j j', Λ.sees (r j) (r j')
  sees_self : ∀ i, Λ.sees (s i) (s i)
  pos_text : ∀ a, Λ.pos (s 1) a = Λ.pos (s 0) a + 1
  pos_height : Λ.pos (r 1) = Λ.pos (r 0) + Pi.single 1 1
  pos_width : Λ.pos (r 2) = Λ.pos (r 0) + Pi.single 2 1

namespace Design

variable {N : Design}

/-- **The modulation at one timestep:** the scale of the attention layers for `k = 0`, their gate
for `k = 1`, the scale and the gate of the SwiGLU layers for `k = 2, 3`, the scale of the readout
for `k = 4`. -/
noncomputable def modAt (θ : N.Wts) (k : Fin 5) (t : ℝ) : Fin N.d → ℝ :=
  if k = 1 ∨ k = 3 then gates θ k t else scale θ k t

/-- The modulations at the timestep `0`, with the index `none`, and at the timesteps `t j`. -/
noncomputable def modsAt (θ : N.Wts) {T : Type*} (t : T → ℝ) (k : Fin 5) (j : Option T) :
    Fin N.d → ℝ := modAt θ k (j.elim 0 t)

variable [NeZero N.B]

/-- The matrix `W_{V,i} W_{O,i} [g]` of a head behind the gate `g`. -/
def headGate (θ : N.Wts) (b : Fin N.B) (i : Fin N.H) (g : Fin N.d → ℝ) :
    Matrix (Fin N.d) (Fin N.d) ℝ := mWV θ b i * mWO θ b i * diagonal g

/-- The matrix `P [s''] D` of the readout with the scale `s''`. -/
noncomputable def readout (θ : N.Wts) (s : Fin N.d → ℝ) : Matrix (Fin N.d) (Fin N.dOut) ℝ :=
  centering (Fin N.d) * diagonal s * mD θ

/-- **Generic weights and modulations.** The matrices are those of `θ`; `m k j` is the modulation
number `k` (see `modAt`) at the timestep `j`, and `none` stands for the timestep `0`. -/
structure GoodAt (θ : N.Wts) {T : Type*} (m : Fin 5 → Option T → Fin N.d → ℝ) : Prop where
  /-- no entry of a modulation is zero -/
  mod_ne : ∀ k j i, m k j i ≠ 0
  /-- the value matrices of the first layer, together, are invertible -/
  WV_unit : ∃ U : Fin N.H → Matrix N.Head (Fin N.d) ℝ,
    (∀ i i', U i * mWV θ 0 i' = if i = i' then 1 else 0) ∧ ∑ i, mWV θ 0 i * U i = 1
  /-- the output matrices of the first layer, together, are invertible -/
  WO_unit : ∃ R : Fin N.H → Matrix (Fin N.d) N.Head ℝ,
    (∀ i i', mWO θ 0 i * R i' = if i = i' then 1 else 0) ∧ ∑ i, R i * mWO θ 0 i = 1
  /-- the column `1/s_0` uses the value matrices of all heads -/
  inv_scale_heads : ∀ i (w : Fin N.H → N.Head → ℝ),
    (m 0 none)⁻¹ = ∑ i', mWV θ 0 i' *ᵥ w i' → w i ≠ 0
  /-- the rows `1/g` of two timesteps are independent -/
  inv_gate : ∀ j₁ j₂ : T, j₁ ≠ j₂ → LinearIndependent ℝ ![(m 1 (some j₁))⁻¹, (m 1 (some j₂))⁻¹]
  /-- `1/g` is not in the row space of the output matrix of one head -/
  gate_row : ∀ (j : T) i (r : N.Head → ℝ) (c : ℝ), r ᵥ* mWO θ 0 i = c • (m 1 (some j))⁻¹ → c = 0
  /-- the relation of Step 3 for four coordinates has only the trivial solution -/
  gate_mono : ∀ (Z : Matrix (Fin N.d) (Fin N.d) ℝ) (i j l q : Fin N.d), i ≠ j → i ≠ l → i ≠ q →
    j ≠ l → j ≠ q → l ≠ q →
    (∀ a : T, Z i j * (m 1 (some a) j / m 1 (some a) i) + Z j i * (m 1 (some a) i / m 1 (some a) j)
        + Z l q * (m 1 (some a) q / m 1 (some a) l) + Z q l * (m 1 (some a) l / m 1 (some a) q)
      = Z i l * (m 1 (some a) l / m 1 (some a) i) + Z l i * (m 1 (some a) i / m 1 (some a) l)
        + Z j q * (m 1 (some a) q / m 1 (some a) j) + Z q j * (m 1 (some a) j / m 1 (some a) q)) →
    Z i j = 0
  /-- the columns of `E P` are pairwise independent -/
  E_cols : ∀ i j, i ≠ j → LinearIndependent ℝ
    ![(mE θ * centering (Fin N.d))ᵀ i, (mE θ * centering (Fin N.d))ᵀ j]
  /-- without one entry, the scales `s` of the timesteps span everything -/
  scale_span : ∀ i (c : Fin N.d → ℝ), c i = 0 → (∀ j : T, m 0 (some j) ⬝ᵥ c = 0) → c = 0
  /-- any three rows of `D` are independent -/
  D_rows : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![mD θ i, mD θ j, mD θ l]
  /-- the ratios of the scales `s'`, the gates `g'` and the scales `s''` at two timesteps are
  different -/
  ratio : ∀ k : Fin 5, ∀ j₁ j₂ : T, j₁ ≠ j₂ → ∀ i i', i ≠ i' →
    m k (some j₂) i / m k (some j₁) i ≠ m k (some j₂) i' / m k (some j₁) i'
  /-- the text projection: `[γ] T_1` has rank `d`, `T_2` is invertible, `𝟏^⊤ T_2^{-1}` has no zero
  -/
  T_onto : Function.Surjective fun u : Fin N.text → ℝ =>
    u ᵥ* (diagonal (fun a => θ (.gain a)) * mT₁ θ)
  T₂_unit : IsUnit (mT₂ θ)
  T₂_row : ∀ p : Fin N.d → ℝ, p ᵥ* mT₂ θ = 1 → ∀ j, p j ≠ 0
  gain_ne : ∀ a, θ (.gain a) ≠ 0
  /-- the queries, keys and gains of every head -/
  WQ_rank : ∀ b i, (mWQ θ b i).rank = Fintype.card N.Head
  WK_onto : ∀ b i (k : N.Head → ℝ), ∃ y : Fin N.d → ℝ, y ⬝ᵥ (m 0 none)⁻¹ = 0 ∧ y ᵥ* mWK θ b i = k
  WQ_onto : ∀ b i (j : T) (k : N.Head → ℝ), ∃ y : Fin N.d → ℝ,
    y ⬝ᵥ (m 0 (some j))⁻¹ = 0 ∧ y ᵥ* mWQ θ b i = k
  gQ_ne : ∀ b x, θ (.gQ b x) ≠ 0
  gK_ne : ∀ b x, θ (.gK b x) ≠ 0
  gK_sq : ∀ b j, θ (.gK b (j, 0)) ^ 2 ≠ θ (.gK b (j, 1)) ^ 2
  /-- the rows `w E P ⊙ s` that the first layer reads at the target tokens, for all timesteps -/
  read_span : ∀ c : Fin N.d → ℝ, (∀ (j : T) (w : Fin N.dIn → ℝ),
    (w ᵥ* mE θ ᵥ* centering (Fin N.d) * m 0 (some j)) ⬝ᵥ c = 0) → c = 0
  read_diag : ∀ i (ξ : N.Head → ℝ), (∀ (j : T) (w : Fin N.dIn → ℝ), ∑ x, ξ x
    * ((w ᵥ* mE θ ᵥ* centering (Fin N.d) * m 0 (some j)) ᵥ* mWQ θ 0 i) x ^ 2 = 0) → ξ = 0
  read_out : ∀ j : T, ∃ w : Fin N.dIn → ℝ,
    (w ᵥ* mE θ ᵥ* centering (Fin N.d) * m 0 (some j)) ⬝ᵥ (m 0 none)⁻¹ ≠ 0
  /-- the rows `1/s` at two timesteps are independent, also at the timestep `0` -/
  inv_scale : ∀ j₁ j₂ : Option T, j₁ ≠ j₂ → LinearIndependent ℝ ![(m 0 j₁)⁻¹, (m 0 j₂)⁻¹]
  /-- the readout sees what every head writes -/
  head_out : ∀ (j : T) i,
    mWO θ 0 i * diagonal (m 1 (some j)) * readout θ (m 4 (some j)) ≠ 0
  /-- it tells every head of the first layer from another one, behind a text token … -/
  text_pair : ∀ (j : T) i, ∃ i', i ≠ i' ∧ ∃ y : Fin N.d → ℝ, LinearIndependent ℝ
    ![((y ᵥ* centering (Fin N.d) * m 0 none) ᵥ* headGate θ 0 i (m 1 (some j)))
        ᵥ* readout θ (m 4 (some j)),
      ((y ᵥ* centering (Fin N.d) * m 0 none) ᵥ* headGate θ 0 i' (m 1 (some j)))
        ᵥ* readout θ (m 4 (some j))]
  /-- … and behind a target token -/
  image_pair : ∀ (j : T) i, ∃ i', i ≠ i' ∧ ∃ w : Fin N.dIn → ℝ, LinearIndependent ℝ
    ![((w ᵥ* mE θ ᵥ* centering (Fin N.d) * m 0 (some j)) ᵥ* headGate θ 0 i (m 1 (some j)))
        ᵥ* readout θ (m 4 (some j)),
      ((w ᵥ* mE θ ᵥ* centering (Fin N.d) * m 0 (some j)) ᵥ* headGate θ 0 i' (m 1 (some j)))
        ᵥ* readout θ (m 4 (some j))]
  /-- a target token that attends to a text token takes all states -/
  fill_image : ∀ (j : T) (y : Fin N.d → ℝ), ∃ (w : Fin N.dIn → ℝ) (z : Fin N.d → ℝ),
    y = w ᵥ* mE θ
      + (z ᵥ* centering (Fin N.d) * m 0 none) ᵥ* ∑ i, headGate θ 0 i (m 1 (some j))
  /-- a text token that attends to itself takes all states near zero -/
  fill_text : IsUnit (1 + (Real.sqrt N.ε)⁻¹
    • (centering (Fin N.d) * diagonal (m 0 none) * ∑ i, headGate θ 0 i (m 1 none)))
  /-- the heads of all layers -/
  WV_inj : ∀ b i, ∃ U : Matrix N.Head (Fin N.d) ℝ, U * mWV θ b i = 1
  WO_surj : ∀ b i, ∃ R : Matrix (Fin N.d) N.Head ℝ, mWO θ b i * R = 1
  head_visible : ∀ b i (j : T) (j' : Option T), centering (Fin N.d) * diagonal (m 0 j')
    * headGate θ b i (m 1 (some j)) * readout θ (m 4 (some j)) ≠ 0
  /-- the hidden units -/
  gate_rows : ∀ b i j l, i ≠ j → i ≠ l → j ≠ l →
    LinearIndependent ℝ ![mGate θ b i, mGate θ b j, mGate θ b l]
  output_cols : ∀ b i j l, i ≠ j → i ≠ l → j ≠ l →
    LinearIndependent ℝ ![(mOutput θ b)ᵀ i, (mOutput θ b)ᵀ j, (mOutput θ b)ᵀ l]
  value_indep : ∀ b (j₁ j₂ : T), j₁ ≠ j₂ → ∀ a,
    LinearIndependent ℝ ![(m 2 (some j₁))⁻¹, (m 2 (some j₂))⁻¹, (mValue θ b)ᵀ a]
  gate_ne : ∀ b (j : T) a, centering (Fin N.d) *ᵥ ((mGate θ b)ᵀ a * m 2 (some j)) ≠ 0
  value_ne : ∀ b (j : T) a, centering (Fin N.d) *ᵥ ((mValue θ b)ᵀ a * m 2 (some j)) ≠ 0
  output_ne : ∀ b (j : T) a, (mOutput θ b a * m 3 (some j)) ᵥ* readout θ (m 4 (some j)) ≠ 0
  /-- the entries that the reduction fixes determine the symmetries -/
  WV_top : ∀ b i (X : Matrix N.Head N.Head ℝ),
    (∀ (a : Fin N.d) x, (a : ℕ) < 2 * N.p → (mWV θ b i * X) a x = 0) → X = 0
  value_top : ∀ b (i : Fin N.d) a, (i : ℕ) = 0 → mValue θ b i a ≠ 0
  WQ_row : ∀ a, ∃ i x, mWQ θ 0 i a x ≠ 0

/-- **Good weights** for the timesteps `t j`. -/
def Good (θ : N.Wts) {T : Type*} (t : T → ℝ) : Prop := GoodAt θ (modsAt θ t)

end Design

end Diffusion.Qwen21
