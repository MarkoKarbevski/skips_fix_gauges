import Diffusion.Design.Wan
import Diffusion.General.Generic
import Mathlib.Tactic.ProxyType

/-!
# The reduction of Wan 2.2

Paper, Appendix C ("The reductions"): "**Wan 2.2.** *(1) Bias of the projection.* It moves into the
constants `m_ℓ` of the blocks, and `m` becomes `0`. *(2) Constants of the shifts.* Those of the
blocks and of the readout move into the biases behind them, and become `0`. *(3) Text state.* The
matrix `T_2` and the bias `b_2` merge into the keys and values of all cross-attention layers, `W_K ↦
T_2 W_K`, `b_K ↦ b_K + b_2 W_K` and the same for the values, and become `I` and `0`. *(4) Norm of
the cross-attention.* The gain and the bias of its LayerNorm merge into the query matrix and its
bias, and become `1` and `0`. *(5) Rescalings.* The constants of the scales and gates of the first
block become `1`. *(6) Value biases.* A value bias moves into the output bias, `b_O ↦ b_O + b_V
W_O`, and becomes `0`, in both attention layers. *(7) Heads,* in both attention layers. *(8) Gains,*
one for each of the `d_h/2` planes of a head in the self-attention, and one for each of the `d`
coordinates in the cross-attention. *(9) Means in the cross-attention.* Its queries read a LayerNorm
without a scale, and its output has no gate. So the last row of its query matrix, the last column of
its output matrix and the last entry of its output bias become `0`. *(10) Embedding.* The last
column of `E` and the last entry of its bias become `0`."

* `fixed`: the entries that the reduction fixes, with their values. The rows of `β_i` are the first
  `d_h` rows.
* `ae_exists_reduced`: the reduction of Theorem 6 for Wan 2.2: for almost all weights there are weights
  with these entries and with the same function.
* `card_entry`, `card_fixed`: the number of parameters, and the number of the fixed entries.
* `params_releasedA14B` and the three theorems after it: the numbers at the released sizes.
-/

namespace Diffusion.Wan

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {N : Sizes}

/-- **The entries that the reduction fixes,** with their values; `none` stands for an entry that
stays free. -/
noncomputable def fixed : Entry N → Option ℝ
  -- (1) the bias of the projection
  | .m _ _ _ => some 0
  -- (2) the constants of the shifts, and (5) the rescalings: the scale is `1 + const + …`
  | .const _ _ .shift _ => some 0
  | .const b _ .scale _ => if (b : ℕ) = 0 then some 0 else none
  | .const b _ .gate _ => if (b : ℕ) = 0 then some 1 else none
  | .outShift _ => some 0
  -- (3) the text state
  | .T₂ i j => some (if i = j then 1 else 0)
  | .b₂ _ => some 0
  -- (4) the norm of the cross-attention
  | .gain _ _ => some 1
  | .bias _ _ => some 0
  -- (6) the value biases
  | .bV _ _ _ _ => some 0
  -- (7) the heads
  | .WV _ _ _ a x =>
      if (a : ℕ) < 2 * N.p then some (if (a : ℕ) = 2 * (x.1 : ℕ) + (x.2 : ℕ) then 1 else 0)
      else none
  -- (8) the gains
  | .gQ _ .self _ x => if x.2 = 0 then some 1 else none
  | .gQ _ .cross _ _ => some 1
  -- (9) the means in the cross-attention
  | .WQ _ .cross _ a _ => if (a : ℕ) + 1 = N.d then some 0 else none
  | .WO _ .cross _ _ a => if (a : ℕ) + 1 = N.d then some 0 else none
  | .bO _ .cross a => if (a : ℕ) + 1 = N.d then some 0 else none
  -- (10) the embedding
  | .E _ j => if (j : ℕ) + 1 = N.d then some 0 else none
  | .bE j => if (j : ℕ) + 1 = N.d then some 0 else none
  | _ => none

/-! ### The reduced weights -/

/-- The row `2 j + c` of `W_V` that belongs to the coordinate `(j, c)` of a head. -/
private def rowOf (hH : 0 < N.H) (x : Fin N.p × Fin 2) : Fin N.d :=
  ⟨2 * (x.1 : ℕ) + (x.2 : ℕ), by
    have h1 := x.1.isLt
    have h2 := x.2.isLt
    have h3 : 1 * (2 * N.p) ≤ N.H * (2 * N.p) := Nat.mul_le_mul_right _ hH
    unfold Sizes.d
    omega⟩

/-- The constant part `1 + m_ℓ + m` of the scale of a layer. -/
private def scale₀ (θ : Wts N) (b : Fin N.B) (l : Layer) (j : Fin N.d) : ℝ :=
  1 + θ (.const b l .scale j) + θ (.m l .scale j)

/-- The constant part `m_ℓ + m` of the shift of a layer. -/
private def shift₀ (θ : Wts N) (b : Fin N.B) (l : Layer) (j : Fin N.d) : ℝ :=
  θ (.const b l .shift j) + θ (.m l .shift j)

/-- The constant part `m_ℓ + m` of the gate of a layer. -/
private def gate₀ (θ : Wts N) (b : Fin N.B) (l : Layer) (j : Fin N.d) : ℝ :=
  θ (.const b l .gate j) + θ (.m l .gate j)

/-- The constant row in what the queries read. It moves into their biases. -/
private def rowQ (θ : Wts N) (b : Fin N.B) : Attn → Fin N.d → ℝ
  | .self => shift₀ θ b .attention
  | .cross => fun j => θ (.bias b j)

/-- The constant row in what the keys and values read. It moves into their biases. -/
private def rowV (θ : Wts N) (b : Fin N.B) : Attn → Fin N.d → ℝ
  | .self => shift₀ θ b .attention
  | .cross => fun j => θ (.b₂ j)

/-- What merges into the matrices `W` of the keys and values: the scale of the first block `o` in
the self-attention, and `T₂` in the cross-attention. -/
private def pre (o : Fin N.B) (θ : Wts N) :
    Attn → Matrix (Fin N.d) (Fin N.p × Fin 2) ℝ → Matrix (Fin N.d) (Fin N.p × Fin 2) ℝ
  | .self, W => Matrix.of fun a x => scale₀ θ o .attention a * W a x
  | .cross, W => (Matrix.of fun i j => θ (.T₂ i j)) * W

/-- The matrix `W_V` of a head. -/
private def matV (θ : Wts N) (b : Fin N.B) (z : Attn) (i : Fin N.H) :
    Matrix (Fin N.d) (Fin N.p × Fin 2) ℝ :=
  Matrix.of fun a x => θ (.WV b z i a x)

/-- The matrix `W_O` of a head. -/
private def matO (θ : Wts N) (b : Fin N.B) (z : Attn) (i : Fin N.H) :
    Matrix (Fin N.p × Fin 2) (Fin N.d) ℝ :=
  Matrix.of fun x a => θ (.WO b z i x a)

/-- The matrix `β_i`: the first `d_h` rows of the matrix of the values. -/
private def beta (hH : 0 < N.H) (o : Fin N.B) (θ : Wts N) (b : Fin N.B) (z : Attn) (i : Fin N.H) :
    Matrix (Fin N.p × Fin 2) (Fin N.p × Fin 2) ℝ :=
  Matrix.of fun x y => pre o θ z (matV θ b z i) (rowOf hH x) y

/-- The bias of the values, after the constant row has moved into it. -/
private def biasV (θ : Wts N) (b : Fin N.B) (z : Attn) (i : Fin N.H) : Fin N.p × Fin 2 → ℝ :=
  (fun x => θ (.bV b z i x)) + rowV θ b z ᵥ* matV θ b z i

/-- The bias of the output, after the biases of the values have moved into it. -/
private def biasO (θ : Wts N) (b : Fin N.B) (z : Attn) : Fin N.d → ℝ :=
  (∑ i, biasV θ b z i ᵥ* matO θ b z i) + fun a => θ (.bO b z a)

/-- The numbers by which the gains `γ_Q` are divided: one for every plane in the self-attention, and
one for every coordinate in the cross-attention. -/
private def del (θ : Wts N) (b : Fin N.B) : Attn → Fin N.H → Fin N.p × Fin 2 → ℝ
  | .self, i, x => θ (.gQ b .self i (x.1, 0))
  | .cross, i, x => θ (.gQ b .cross i x)

/-- The reduced weights: all steps of the reduction at once, with the first block `o` and the last
column `l`. -/
private noncomputable def red (hH : 0 < N.H) (o : Fin N.B) (l : Fin N.d) (θ : Wts N) : Wts N
  | .E a j => θ (.E a j) - θ (.E a l)
  | .bE j => θ (.bE j) - θ (.bE l)
  | .T₁ a j => θ (.T₁ a j)
  | .b₁ j => θ (.b₁ j)
  | .T₂ i j => if i = j then 1 else 0
  | .b₂ _ => 0
  | .A r j => θ (.A r j)
  | .bA j => θ (.bA j)
  | .B i j => θ (.B i j)
  | .bB j => θ (.bB j)
  | .M k .shift i j => θ (.M k .shift i j) / scale₀ θ o k j
  | .M k .scale i j => θ (.M k .scale i j) / scale₀ θ o k j
  | .M k .gate i j => θ (.M k .gate i j) / gate₀ θ o k j
  | .m _ _ _ => 0
  | .const _ _ .shift _ => 0
  | .const b k .scale j => scale₀ θ b k j / scale₀ θ o k j - 1
  | .const b k .gate j => gate₀ θ b k j / gate₀ θ o k j
  | .WQ b .self i a x => scale₀ θ o .attention a * θ (.WQ b .self i a x)
  | .WQ b .cross i a x => θ (.gain b a) * θ (.WQ b .cross i a x)
      - θ (.gain b l) * θ (.WQ b .cross i l x)
  | .bQ b z i x => θ (.bQ b z i x) + rowQ θ b z ⬝ᵥ fun a => θ (.WQ b z i a x)
  | .WK b z i a x => pre o θ z (Matrix.of fun a x => θ (.WK b z i a x)) a x
  | .bK b z i x => θ (.bK b z i x) + rowV θ b z ⬝ᵥ fun a => θ (.WK b z i a x)
  | .WV b z i a x => (pre o θ z (matV θ b z i) * (beta hH o θ b z i)⁻¹) a x
  | .bV _ _ _ _ => 0
  | .WO b .self i x a => (beta hH o θ b .self i * matO θ b .self i) x a * gate₀ θ o .attention a
  | .WO b .cross i x a => (beta hH o θ b .cross i * matO θ b .cross i) x a
      - (beta hH o θ b .cross i * matO θ b .cross i) x l
  | .bO b .self a => biasO θ b .self a * gate₀ θ o .attention a
  | .bO b .cross a => biasO θ b .cross a - biasO θ b .cross l
  | .gQ b z i x => θ (.gQ b z i x) / del θ b z i x
  | .gK b z i x => θ (.gK b z i x) * del θ b z i x
  | .gain _ _ => 1
  | .bias _ _ => 0
  | .read b a j => scale₀ θ o .mlp a * θ (.read b a j)
  | .bRead b j => θ (.bRead b j) + shift₀ θ b .mlp ⬝ᵥ fun a => θ (.read b a j)
  | .write b j a => θ (.write b j a) * gate₀ θ o .mlp a
  | .bWrite b a => θ (.bWrite b a) * gate₀ θ o .mlp a
  | .outScale j => θ (.outScale j)
  | .outShift _ => 0
  | .D a k => θ (.D a k)
  | .bD k => θ (.bD k) + (fun j => θ (.outShift j)) ⬝ᵥ fun a => θ (.D a k)

/-- The conditions on the weights: the numbers by which the reduction divides are not zero, and the
matrices `β_i` are invertible. -/
private structure Good (hH : 0 < N.H) (o : Fin N.B) (θ : Wts N) : Prop where
  scale : ∀ k j, scale₀ θ o k j ≠ 0
  gate : ∀ k j, gate₀ θ o k j ≠ 0
  del : ∀ b z i x, del θ b z i x ≠ 0
  beta : ∀ b z i, (beta hH o θ b z i).det ≠ 0

/-- Different coordinates of a head have different rows. -/
private theorem rowOf_inj (hH : 0 < N.H) (x y : Fin N.p × Fin 2) :
    rowOf hH x = rowOf hH y ↔ x = y := by
  constructor
  · intro h
    have h3 := congrArg Fin.val h
    simp only [rowOf] at h3
    ext <;> omega
  · rintro rfl
    rfl

/-- Weights at which all matrices `β_i` are the identity. -/
private def base (hH : 0 < N.H) : Wts N
  | .WV _ _ _ a y => if a = rowOf hH y then 1 else 0
  | .T₂ i j => if i = j then 1 else 0
  | _ => 0

/-- The conditions hold at generic weights. -/
private theorem generically_good (hH : 0 < N.H) (o : Fin N.B) :
    HyperLatent.Generically (Good (N := N) hH o) := by
  -- the numbers by which the reduction divides are polynomials, and at the weights `1` they are `3`
  -- (scales), `2` (gates) and `1` (gains)
  have h1 : HyperLatent.Generically fun θ : Wts N => ∀ k j, scale₀ θ o k j ≠ 0 :=
    HyperLatent.Generically.all fun k => HyperLatent.Generically.all fun j =>
      generically_ne_zero (G := fun θ : Wts N => scale₀ θ o k j) (by unfold scale₀; fun_prop)
        (x₀ := fun _ => 1) (by norm_num [scale₀])
  have h2 : HyperLatent.Generically fun θ : Wts N => ∀ k j, gate₀ θ o k j ≠ 0 :=
    HyperLatent.Generically.all fun k => HyperLatent.Generically.all fun j =>
      generically_ne_zero (G := fun θ : Wts N => gate₀ θ o k j) (by unfold gate₀; fun_prop)
        (x₀ := fun _ => 1) (by norm_num [gate₀])
  have h3 : HyperLatent.Generically fun θ : Wts N => ∀ b z i x, del θ b z i x ≠ 0 :=
    HyperLatent.Generically.all fun b => HyperLatent.Generically.all fun z =>
      HyperLatent.Generically.all fun i => HyperLatent.Generically.all fun x =>
        generically_ne_zero (G := fun θ : Wts N => del θ b z i x)
          (by cases z <;> (simp only [del]; fun_prop))
          (x₀ := fun _ => 1) (by cases z <;> norm_num [del])
  -- the determinants are polynomials, and they are `1` at the weights `base`
  have h4 : HyperLatent.Generically fun θ : Wts N => ∀ b z i, (beta hH o θ b z i).det ≠ 0 := by
    refine HyperLatent.Generically.all fun b => HyperLatent.Generically.all fun z =>
      HyperLatent.Generically.all fun i =>
        generically_ne_zero (G := fun θ : Wts N => (beta hH o θ b z i).det) ?_
          (x₀ := base hH) ?_
    · simp only [Matrix.det_apply']
      refine ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun x _ => ?_)
      cases z
      · simp only [beta, pre, matV, scale₀, Matrix.of_apply]
        fun_prop
      · simp only [beta, pre, matV, Matrix.mul_apply, Matrix.of_apply]
        fun_prop
    · have h5 : beta hH o (base hH) b z i = 1 := by
        ext x y
        cases z
        · simp [beta, pre, matV, scale₀, base, rowOf_inj, Matrix.one_apply]
        · simp [beta, pre, matV, base, rowOf_inj, Matrix.one_apply, Matrix.mul_apply]
      show (beta hH o (base hH) b z i).det ≠ 0
      rw [h5, Matrix.det_one]
      exact one_ne_zero
  exact (((h1.and h2).and h3).and h4).mono fun θ h => ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- The reduced weights have the fixed entries. -/
private theorem red_fixed (hH : 0 < N.H) {o : Fin N.B} {l : Fin N.d} (ho : (o : ℕ) = 0)
    (hl : (l : ℕ) + 1 = N.d) {θ : Wts N} (hθ : Good hH o θ) (e : Entry N) (v : ℝ)
    (h : fixed e = some v) : red hH o l θ e = v := by
  cases e with
  | m _ _ _ => simpa [fixed, red] using h
  | b₂ _ => simpa [fixed, red] using h
  | T₂ i j => simpa [fixed, red] using h
  | outShift _ => simpa [fixed, red] using h
  | gain _ _ => simpa [fixed, red] using h
  | bias _ _ => simpa [fixed, red] using h
  | bV _ _ _ _ => simpa [fixed, red] using h
  | const b k r j =>
    cases r with
    | shift => simpa [fixed, red] using h
    | scale =>
      simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain rfl : b = o := Fin.ext (by omega)
      simp only [red]
      rw [← h.2, div_self (hθ.scale k j), sub_self]
    | gate =>
      simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain rfl : b = o := Fin.ext (by omega)
      simp only [red]
      rw [← h.2, div_self (hθ.gate k j)]
  | E i j =>
    simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain rfl : j = l := Fin.ext (by omega)
    simp [red, ← h.2]
  | bE j =>
    simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain rfl : j = l := Fin.ext (by omega)
    simp [red, ← h.2]
  | gQ b z i x =>
    cases z with
    | self =>
      simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨j, c⟩ := x
      obtain ⟨rfl, rfl⟩ := h
      exact div_self (hθ.del b .self i (j, 0))
    | cross =>
      simp only [fixed, Option.some.injEq] at h
      rw [← h]
      exact div_self (hθ.del b .cross i x)
  | WQ b z i a x =>
    cases z with
    | self => simp [fixed] at h
    | cross =>
      simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain rfl : a = l := Fin.ext (by omega)
      simp [red, ← h.2]
  | WO b z i x a =>
    cases z with
    | self => simp [fixed] at h
    | cross =>
      simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain rfl : a = l := Fin.ext (by omega)
      simp [red, ← h.2]
  | bO b z a =>
    cases z with
    | self => simp [fixed] at h
    | cross =>
      simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain rfl : a = l := Fin.ext (by omega)
      simp [red, ← h.2]
  | WV b z i a x =>
    simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨ha, rfl⟩ := h
    -- the row `a` is a row of `β_i`, and `β_i β_i⁻¹ = 1`
    obtain ⟨y, rfl⟩ : ∃ y, rowOf hH y = a :=
      ⟨(⟨(a : ℕ) / 2, by omega⟩, ⟨(a : ℕ) % 2, by omega⟩), Fin.ext (by simp only [rowOf]; omega)⟩
    have h4 : red hH o l θ (.WV b z i (rowOf hH y) x)
        = (beta hH o θ b z i * (beta hH o θ b z i)⁻¹) y x := rfl
    rw [h4, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hθ.beta b z i)), Matrix.one_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro rfl
      rfl
    · intro h
      simp only [rowOf] at h
      ext <;> omega
  | _ => simp [fixed] at h

/-! ### The operations -/

/-- LayerNorm removes the mean: adding a number to all entries of a row changes nothing. -/
private theorem lnRow_add_const {d : Type*} [Fintype d] [Nonempty d] (ε : ℝ) (h : d → ℝ) (c : ℝ) :
    lnRow ε (h + fun _ => c) = lnRow ε h := by
  have h0 : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  unfold lnRow
  congr 1
  funext j
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

/-- The entries of a row behind LayerNorm add up to `0`. -/
private theorem sum_lnRow {d : Type*} [Fintype d] [Nonempty d] (ε : ℝ) (h : d → ℝ) :
    ∑ j, lnRow ε h j = 0 := by
  have h0 : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [lnRow, Skips.rmsRow, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ h0, sub_self, mul_zero]

/-- Subtracting the column `l` from all columns of a matrix adds a number to the row `v M`. -/
private theorem vecMul_sub_col {m n : Type*} [Fintype m] (v : m → ℝ) (M : m → n → ℝ) (l : n) :
    (v ᵥ* Matrix.of fun i j => M i j - M i l)
      = (v ᵥ* Matrix.of M) + fun _ => -(v ᵥ* Matrix.of M) l := by
  funext j
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.add_apply, mul_sub,
    Finset.sum_sub_distrib]
  ring

/-- Numbers on the columns of a matrix come out of the row `v M`. -/
private theorem vecMul_mul_col {m n : Type*} [Fintype m] (v : m → ℝ) (M : m → n → ℝ) (g : n → ℝ) :
    (v ᵥ* Matrix.of fun i j => M i j * g j) = (v ᵥ* Matrix.of M) * g := by
  funext j
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.mul_apply, Finset.sum_mul, mul_assoc]

/-- The attention weights of a token that sees some token add up to `1`. -/
private theorem sum_softmaxRow {Q : Type*} [Fintype Q] (sees : Q → Prop) [DecidablePred sees]
    (h : ∃ q, sees q) (z : Q → ℝ) : ∑ q, softmaxRow sees z q = 1 := by
  obtain ⟨q₀, hq₀⟩ := h
  -- the sum in the denominator is positive
  have h1 : 0 < ∑ q', if sees q' then Real.exp (z q') else 0 := by
    refine Finset.sum_pos' (fun q _ => ?_) ⟨q₀, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    · rw [ite_eq_left hq₀]
      exact Real.exp_pos _
  have h2 : ∀ q, softmaxRow sees z q = (if sees q then Real.exp (z q) else 0)
      / ∑ q', if sees q' then Real.exp (z q') else 0 := fun q => by
    unfold softmaxRow
    split_ifs
    · rfl
    · exact (zero_div _).symm
  simp only [h2]
  rw [← Finset.sum_div, div_self h1.ne']

/-- Numbers move from the queries to the keys without a change of the score, if the rotation has no
entries between coordinates with different numbers. -/
private theorem score_move {h : Type*} [Fintype h] (R : Matrix h h ℝ) (q k : h → ℝ) {δ : h → ℝ}
    (hδ : ∀ x, δ x ≠ 0) (hR : ∀ x y, R x y ≠ 0 → δ x = δ y) :
    ((fun x => q x / δ x) ᵥ* R) ⬝ᵥ (fun x => k x * δ x) = (q ᵥ* R) ⬝ᵥ k := by
  simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h0 : R x y = 0
  · simp [h0]
  · have h1 := hδ y
    rw [hR x y h0]
    field_simp

/-- A row with constants that are taken out, and with numbers that move into the matrix. -/
private theorem vecMul_shift_scale {m n : Type*} [Fintype m] (v u : m → ℝ) {s : m → ℝ}
    (hs : ∀ a, s a ≠ 0) (W : Matrix m n ℝ) :
    ((fun a => (v a - u a) / s a) ᵥ* Matrix.of fun a x => s a * W a x) = v ᵥ* W - u ᵥ* W := by
  funext x
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := hs a
  field_simp

/-! ### The function stays the same -/

/-- What a modulated layer reads: its constant shift is gone, and it is divided by the constant
scale of the first block. -/
private theorem reads_red (hH : 0 < N.H) {o : Fin N.B} (l : Fin N.d) {θ : Wts N}
    (hθ : Good hH o θ) (b : Fin N.B) (k : Layer) (t : ℝ) {h h' : Fin N.d → ℝ}
    (hh : lnRow N.ε h' = lnRow N.ε h) :
    reads (red hH o l θ) b k t h'
      = fun j => (reads θ b k t h j - shift₀ θ b k j) / scale₀ θ o k j := by
  funext j
  have h1 := hθ.scale k j
  have h2 : pathway N.ω (pathWts (red hH o l θ)) t = pathway N.ω (pathWts θ) t := rfl
  simp only [reads, mod, hh, h2, Pi.add_apply, Pi.mul_apply, Pi.one_apply, Matrix.vecMul,
    dotProduct, Matrix.of_apply, red, ← mul_div_assoc, ← Finset.sum_div]
  generalize lnRow N.ε h j = x
  generalize ∑ i, pathway N.ω (pathWts θ) t i * θ (.M k .scale i j) = y
  generalize ∑ i, pathway N.ω (pathWts θ) t i * θ (.M k .shift i j) = w
  field_simp
  simp only [scale₀, shift₀]
  ring

/-- The gates are divided by the constant gate of the first block. -/
private theorem gate_red (hH : 0 < N.H) (o : Fin N.B) (l : Fin N.d) (θ : Wts N) (b : Fin N.B)
    (k : Layer) (t : ℝ) :
    mod (red hH o l θ) b k .gate t = fun j => mod θ b k .gate t j / gate₀ θ o k j := by
  funext j
  have h2 : pathway N.ω (pathWts (red hH o l θ)) t = pathway N.ω (pathWts θ) t := rfl
  simp only [mod, h2, Pi.add_apply, Matrix.vecMul, dotProduct, Matrix.of_apply, red,
    ← mul_div_assoc, ← Finset.sum_div]
  rw [add_zero, ← add_div]
  congr 1
  simp only [gate₀]
  ring

/-- The queries, for a row `v'` that gives the products of `v` without the constant row: they are
divided by the numbers `del`. -/
private theorem query_red (hH : 0 < N.H) (o : Fin N.B) (l : Fin N.d) (θ : Wts N) (b : Fin N.B)
    (z : Attn) {v v' : Fin N.d → ℝ}
    (hv : ∀ i, (v' ᵥ* Matrix.of fun a x => red hH o l θ (.WQ b z i a x))
      = (v ᵥ* Matrix.of fun a x => θ (.WQ b z i a x))
        - rowQ θ b z ᵥ* Matrix.of fun a x => θ (.WQ b z i a x)) (i : Fin N.H)
    (x : Fin N.p × Fin 2) :
    query (red hH o l θ) b z v' (i, x) = query θ b z v (i, x) / del θ b z i x := by
  have h1 : (fun y : Fin N.H × (Fin N.p × Fin 2) =>
        (v' ⬝ᵥ fun a => red hH o l θ (.WQ b z y.1 a y.2)) + red hH o l θ (.bQ b z y.1 y.2))
      = fun y => (v ⬝ᵥ fun a => θ (.WQ b z y.1 a y.2)) + θ (.bQ b z y.1 y.2) := by
    funext y
    have h2 : (v' ⬝ᵥ fun a => red hH o l θ (.WQ b z y.1 a y.2))
        = (v ⬝ᵥ fun a => θ (.WQ b z y.1 a y.2))
          - rowQ θ b z ⬝ᵥ fun a => θ (.WQ b z y.1 a y.2) := congrFun (hv y.1) y.2
    rw [h2]
    simp only [red]
    ring
  unfold query
  rw [h1]
  simp only [Pi.mul_apply, red]
  exact (mul_div_assoc _ _ _).symm

/-- The keys, for a row `u'` that gives the products of `u` without the constant row: they are
multiplied by the numbers `del`. -/
private theorem key_red (hH : 0 < N.H) (o : Fin N.B) (l : Fin N.d) (θ : Wts N) (b : Fin N.B)
    (z : Attn) {u u' : Fin N.d → ℝ} (hu : ∀ W, u' ᵥ* pre o θ z W = u ᵥ* W - rowV θ b z ᵥ* W)
    (i : Fin N.H) (x : Fin N.p × Fin 2) :
    key (red hH o l θ) b z u' (i, x) = key θ b z u (i, x) * del θ b z i x := by
  have h1 : (fun y : Fin N.H × (Fin N.p × Fin 2) =>
        (u' ⬝ᵥ fun a => red hH o l θ (.WK b z y.1 a y.2)) + red hH o l θ (.bK b z y.1 y.2))
      = fun y => (u ⬝ᵥ fun a => θ (.WK b z y.1 a y.2)) + θ (.bK b z y.1 y.2) := by
    funext y
    have h2 : (u' ⬝ᵥ fun a => red hH o l θ (.WK b z y.1 a y.2))
        = (u ⬝ᵥ fun a => θ (.WK b z y.1 a y.2))
          - rowV θ b z ⬝ᵥ fun a => θ (.WK b z y.1 a y.2) :=
      congrFun (hu (Matrix.of fun a x => θ (.WK b z y.1 a x))) y.2
    rw [h2]
    simp only [red]
    ring
  unfold key
  rw [h1]
  simp only [Pi.mul_apply, red]
  exact (mul_assoc _ _ _).symm

/-- The values, for such a row `u'`: their bias is gone, and `β_i⁻¹` acts on them. -/
private theorem value_red (hH : 0 < N.H) (o : Fin N.B) (l : Fin N.d) (θ : Wts N) (b : Fin N.B)
    (z : Attn) {u u' : Fin N.d → ℝ} (hu : ∀ W, u' ᵥ* pre o θ z W = u ᵥ* W - rowV θ b z ᵥ* W)
    (i : Fin N.H) :
    value (red hH o l θ) b z i u' = (value θ b z i u - biasV θ b z i) ᵥ* (beta hH o θ b z i)⁻¹ := by
  have h1 : value (red hH o l θ) b z i u'
      = (u' ᵥ* (pre o θ z (matV θ b z i) * (beta hH o θ b z i)⁻¹)) + 0 := rfl
  have h2 : value θ b z i u = (u ᵥ* matV θ b z i) + fun x => θ (.bV b z i x) := rfl
  rw [h1, add_zero, ← Matrix.vecMul_vecMul, hu, h2, biasV]
  congr 1
  abel

/-- **An attention layer** with the reduced queries, keys and values, but with the output matrices
`β_i W_{O,i}` and the output bias `biasO`: it gives the same as before. -/
private theorem attention_core (hH : 0 < N.H) {o : Fin N.B} (l : Fin N.d) {θ : Wts N}
    (hθ : Good hH o θ) {Q : Type} [Fintype Q] (b : Fin N.B) (z : Attn) (sees : Q → Prop)
    [DecidablePred sees] (hsees : ∃ q, sees q) (rot : Q → Fin N.p → ℝ) {v v' : Fin N.d → ℝ}
    {u u' : Q → Fin N.d → ℝ}
    (hv : ∀ i, (v' ᵥ* Matrix.of fun a x => red hH o l θ (.WQ b z i a x))
      = (v ᵥ* Matrix.of fun a x => θ (.WQ b z i a x))
        - rowQ θ b z ᵥ* Matrix.of fun a x => θ (.WQ b z i a x))
    (hu : ∀ q W, u' q ᵥ* pre o θ z W = u q ᵥ* W - rowV θ b z ᵥ* W)
    (hrot : ∀ q i x y, rotPlanes (rot q) x y ≠ 0 → del θ b z i x = del θ b z i y) :
    (∑ i, (∑ q, softmaxRow sees (fun q =>
        (((fun x => query (red hH o l θ) b z v' (i, x)) ᵥ* rotPlanes (rot q))
          ⬝ᵥ fun x => key (red hH o l θ) b z (u' q) (i, x)) / Real.sqrt (2 * N.p : ℕ)) q
            • value (red hH o l θ) b z i (u' q)) ᵥ* (beta hH o θ b z i * matO θ b z i))
      + biasO θ b z = attention θ b z sees rot v u := by
  -- the scores stay the same
  have h1 : ∀ i q, ((fun x => query (red hH o l θ) b z v' (i, x)) ᵥ* rotPlanes (rot q))
        ⬝ᵥ (fun x => key (red hH o l θ) b z (u' q) (i, x))
      = ((fun x => query θ b z v (i, x)) ᵥ* rotPlanes (rot q))
        ⬝ᵥ fun x => key θ b z (u q) (i, x) := fun i q => by
    simp only [query_red hH o l θ b z hv, key_red hH o l θ b z (hu q)]
    exact score_move _ _ _ (hθ.del b z i) (hrot q i)
  simp only [h1, value_red hH o l θ b z (hu _)]
  unfold attention biasO
  rw [← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  -- one head: the weights add up to `1`, so the bias of the values comes out of the sum
  have h2 := sum_softmaxRow sees hsees fun q => (((fun x => query θ b z v (i, x))
    ᵥ* rotPlanes (rot q)) ⬝ᵥ fun x => key θ b z (u q) (i, x)) / Real.sqrt (2 * N.p : ℕ)
  generalize softmaxRow sees _ = w at h2 ⊢
  simp only [← Matrix.smul_vecMul]
  rw [← Matrix.sum_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_vecMul _ _ (beta hH o θ b z i),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hθ.beta b z i)), Matrix.vecMul_one]
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h2, one_smul]
  rw [← Matrix.add_vecMul, sub_add_cancel]
  rfl

/-- The self-attention layer: its output is multiplied by the constant gate of the first block. -/
private theorem attention_self_red (hH : 0 < N.H) {o : Fin N.B} (l : Fin N.d) {θ : Wts N}
    (hθ : Good hH o θ) {Q : Type} [Fintype Q] (b : Fin N.B) (sees : Q → Prop)
    [DecidablePred sees] (hsees : ∃ q, sees q) (rot : Q → Fin N.p → ℝ) (v : Fin N.d → ℝ)
    (u : Q → Fin N.d → ℝ) :
    attention (red hH o l θ) b .self sees rot
        (fun j => (v j - shift₀ θ b .attention j) / scale₀ θ o .attention j)
        (fun q j => (u q j - shift₀ θ b .attention j) / scale₀ θ o .attention j)
      = attention θ b .self sees rot v u * gate₀ θ o .attention := by
  rw [← attention_core hH l hθ b .self sees hsees rot
    (v' := fun j => (v j - shift₀ θ b .attention j) / scale₀ θ o .attention j)
    (u' := fun q j => (u q j - shift₀ θ b .attention j) / scale₀ θ o .attention j)
    (fun i => vecMul_shift_scale v _ (hθ.scale .attention) _)
    (fun q W => vecMul_shift_scale (u q) _ (hθ.scale .attention) W) ?_]
  · rw [add_mul, Finset.sum_mul]
    unfold attention
    congr 1
    exact Finset.sum_congr rfl fun i _ => vecMul_mul_col _ _ _
  · -- the rotation has no entries between different planes
    intro q i x y h
    have h1 : x.1 = y.1 := by
      by_contra hne
      exact h (by simp [rotPlanes, hne])
    simp only [del, h1]

/-- The cross-attention layer: its output changes by a multiple of `𝟏`. -/
private theorem attention_cross_red (hH : 0 < N.H) {o : Fin N.B} (l : Fin N.d) {θ : Wts N}
    (hθ : Good hH o θ) (y : Input N) (b : Fin N.B) (r : Fin y.Λ.n) {h h' : Fin N.d → ℝ}
    (hh : lnRow N.ε h' = lnRow N.ε h) :
    ∃ c : ℝ, attention (red hH o l θ) b .cross (y.Λ.seesText r) (fun _ => 0)
        (readsCross (red hH o l θ) b h') (fun q => textState (red hH o l θ) (y.c q))
      = attention θ b .cross (y.Λ.seesText r) (fun _ => 0) (readsCross θ b h)
          (fun q => textState θ (y.c q)) + fun _ => c := by
  have : Nonempty (Fin N.d) := ⟨l⟩
  refine ⟨-attention θ b .cross (y.Λ.seesText r) (fun _ => 0) (readsCross θ b h)
          (fun q => textState θ (y.c q)) l, ?_⟩
  rw [← attention_core hH l hθ b .cross (y.Λ.seesText r) (y.Λ.exists_seesText r) (fun _ => 0)
    (v' := readsCross (red hH o l θ) b h') (u' := fun q => textState (red hH o l θ) (y.c q))
    ?_ ?_ ?_]
  · -- the last column of the output matrix is subtracted
    unfold attention
    funext a
    simp only [Pi.add_apply, Finset.sum_apply]
    have h1 : ∀ (i : Fin N.H) (w : Fin N.p × Fin 2 → ℝ),
        (w ᵥ* Matrix.of fun x a => red hH o l θ (.WO b .cross i x a)) a
          = (w ᵥ* (beta hH o θ b .cross i * matO θ b .cross i)) a
            - (w ᵥ* (beta hH o θ b .cross i * matO θ b .cross i)) l := fun i w =>
      (congrFun (vecMul_sub_col w (beta hH o θ b .cross i * matO θ b .cross i) l) a).trans
        (sub_eq_add_neg _ _).symm
    simp only [h1, Finset.sum_sub_distrib]
    simp only [red]
    ring
  · -- the queries: the entries of a row behind LayerNorm add up to `0`
    intro i
    funext x
    have h2 := sum_lnRow N.ε h
    have h3 : ∑ a, lnRow N.ε h a * (θ (.gain b l) * θ (.WQ b .cross i l x)) = 0 := by
      rw [← Finset.sum_mul, h2, zero_mul]
    simp only [readsCross, hh, red, rowQ, Matrix.vecMul, dotProduct, Matrix.of_apply,
      Pi.sub_apply, Pi.add_apply, Pi.mul_apply, mul_one, add_zero, mul_sub,
      Finset.sum_sub_distrib, h3, sub_zero]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  · -- the text state: `T₂` and `b₂` have moved into the keys and values
    intro q W
    have h4 : textState (red hH o l θ) (y.c q)
        = fun i =>
          N.act (((y.c q ᵥ* Matrix.of fun a j => θ (.T₁ a j)) + fun j => θ (.b₁ j)) i) := by
      have h5 : (Matrix.of fun i j => red hH o l θ (.T₂ i j)) = 1 := by
        ext i j
        simp [red, Matrix.one_apply]
      have h6 : (fun j => red hH o l θ (.b₂ j)) = 0 := rfl
      unfold textState
      rw [h5, h6, Matrix.vecMul_one, add_zero]
      rfl
    simp only [h4]
    simp only [textState, pre, rowV]
    rw [← Matrix.vecMul_vecMul, Matrix.add_vecMul, add_sub_cancel_right]
  · -- the rotation by the angles `0` is the identity
    intro q i x x' h
    have h1 : x = x' := by
      by_contra hne
      refine h ?_
      simp only [rotPlanes, Matrix.of_apply, Pi.zero_apply, Real.cos_zero, Real.sin_zero, neg_zero,
        ite_self]
      by_cases h7 : x.1 = x'.1
      · have h8 : x.2 ≠ x'.2 := fun h8 => hne (Prod.ext h7 h8)
        simp [h7, h8]
      · simp [h7]
    rw [h1]

/-- The GELU layer: its output is multiplied by the constant gate of the first block. -/
private theorem mlp_red (hH : 0 < N.H) {o : Fin N.B} (l : Fin N.d) {θ : Wts N}
    (hθ : Good hH o θ) (b : Fin N.B) (v : Fin N.d → ℝ) :
    mlp (red hH o l θ) b (fun j => (v j - shift₀ θ b .mlp j) / scale₀ θ o .mlp j)
      = mlp θ b v * gate₀ θ o .mlp := by
  -- the arguments of the activation stay the same
  have h1 : ∀ j, ((fun j => (v j - shift₀ θ b .mlp j) / scale₀ θ o .mlp j)
        ⬝ᵥ fun a => red hH o l θ (.read b a j)) + red hH o l θ (.bRead b j)
      = (v ⬝ᵥ fun a => θ (.read b a j)) + θ (.bRead b j) := fun j => by
    have h2 : ((fun j => (v j - shift₀ θ b .mlp j) / scale₀ θ o .mlp j)
          ⬝ᵥ fun a => red hH o l θ (.read b a j))
        = (v ⬝ᵥ fun a => θ (.read b a j)) - shift₀ θ b .mlp ⬝ᵥ fun a => θ (.read b a j) :=
      congrFun (vecMul_shift_scale v (shift₀ θ b .mlp) (hθ.scale .mlp)
        (Matrix.of fun a j => θ (.read b a j))) j
    rw [h2]
    simp only [red]
    ring
  unfold mlp
  simp only [h1]
  rw [add_mul]
  congr 1
  exact vecMul_mul_col _ _ _

/-- A gated layer: the constant gate of the first block cancels. -/
private theorem gated (hH : 0 < N.H) {o : Fin N.B} (l : Fin N.d) {θ : Wts N}
    (hθ : Good hH o θ) (b : Fin N.B) (k : Layer) (t : ℝ) (w : Fin N.d → ℝ) :
    w * gate₀ θ o k * mod (red hH o l θ) b k .gate t = w * mod θ b k .gate t := by
  rw [gate_red]
  funext j
  have h1 := hθ.gate k j
  simp only [Pi.mul_apply]
  field_simp

/-- **The hidden states** change by multiples of `𝟏`. -/
private theorem hidden_red (hH : 0 < N.H) {o : Fin N.B} (l : Fin N.d) {θ : Wts N}
    (hθ : Good hH o θ) (y : Input N) (b : ℕ) : ∀ (hb : b ≤ N.B) (r : Fin y.Λ.n),
      ∃ c : ℝ, hidden (red hH o l θ) y b hb r = hidden θ y b hb r + fun _ => c := by
  have : Nonempty (Fin N.d) := ⟨l⟩
  induction b with
  | zero =>
    intro hb r
    refine ⟨-((y.x r ᵥ* Matrix.of fun a j => θ (.E a j)) l + θ (.bE l)), ?_⟩
    have h1 := vecMul_sub_col (y.x r) (fun a j => θ (.E a j)) l
    show (y.x r ᵥ* Matrix.of fun a j => θ (.E a j) - θ (.E a l))
      + (fun j => θ (.bE j) - θ (.bE l))
        = ((y.x r ᵥ* Matrix.of fun a j => θ (.E a j)) + fun j => θ (.bE j)) + _
    rw [h1]
    funext j
    simp only [Pi.add_apply]
    ring
  | succ b ih =>
    intro hb r
    choose c hc using ih (Nat.le_of_succ_le hb)
    -- the self-attention layer reads rows without their means, and its gate cancels
    have h1 : ∀ r, stepSelf (red hH o l θ) y ⟨b, hb⟩
          (hidden (red hH o l θ) y b (Nat.le_of_succ_le hb)) r
        = stepSelf θ y ⟨b, hb⟩ (hidden θ y b (Nat.le_of_succ_le hb)) r + fun _ => c r := by
      intro r
      have h2 : ∀ q, reads (red hH o l θ) ⟨b, hb⟩ .attention (y.t q)
          (hidden (red hH o l θ) y b (Nat.le_of_succ_le hb) q) = _ := fun q =>
        reads_red hH l hθ ⟨b, hb⟩ .attention (y.t q)
          (h := hidden θ y b (Nat.le_of_succ_le hb) q) (by rw [hc, lnRow_add_const])
      simp only [stepSelf, h2]
      rw [attention_self_red hH l hθ ⟨b, hb⟩ _ (y.Λ.exists_sees r), gated hH l hθ, hc]
      exact add_right_comm _ _ _
    -- the cross-attention layer adds another multiple of `𝟏`
    have h3 : ∃ c' : ℝ, stepCross (red hH o l θ) y ⟨b, hb⟩ (stepSelf (red hH o l θ) y ⟨b, hb⟩
          (hidden (red hH o l θ) y b (Nat.le_of_succ_le hb))) r
        = stepCross θ y ⟨b, hb⟩ (stepSelf θ y ⟨b, hb⟩ (hidden θ y b (Nat.le_of_succ_le hb))) r
          + fun _ => c' := by
      obtain ⟨c', hc'⟩ := attention_cross_red hH l hθ y ⟨b, hb⟩ r
        (h := stepSelf θ y ⟨b, hb⟩ (hidden θ y b (Nat.le_of_succ_le hb)) r)
        (h' := stepSelf (red hH o l θ) y ⟨b, hb⟩
          (hidden (red hH o l θ) y b (Nat.le_of_succ_le hb)) r) (by rw [h1, lnRow_add_const])
      refine ⟨c r + c', ?_⟩
      simp only [stepCross, hc']
      rw [h1]
      exact add_add_add_comm _ _ _ _
    obtain ⟨c', hc'⟩ := h3
    refine ⟨c', ?_⟩
    simp only [hidden]
    -- the GELU layer reads rows without their means, and its gate cancels
    generalize stepCross (red hH o l θ) y ⟨b, hb⟩ _ = g' at hc' ⊢
    generalize stepCross θ y ⟨b, hb⟩ _ = g at hc' ⊢
    have h4 := reads_red hH l hθ ⟨b, hb⟩ .mlp (y.t r) (h := g r) (h' := g' r)
      (by rw [hc', lnRow_add_const])
    simp only [stepMlp]
    rw [h4, mlp_red hH l hθ, gated hH l hθ, hc']
    exact add_right_comm _ _ _

/-! ### The theorems -/

/-- **The number of the entries that the reduction fixes,** the sum of Table 3 for Wan 2.2: the
values of the heads, the value biases, the gains, the norm of the cross-attention, the means in the
cross-attention, the constants of the shifts, the rescalings, the bias of the projection, the text
state, and the embedding. -/
def redundant (N : Sizes) : ℕ :=
  N.B * (2 * (N.H * (2 * N.p) ^ 2)) + 2 * (N.B * N.d) + N.B * (N.H * N.p + N.d) + 2 * (N.B * N.d)
    + N.B * (2 * N.d + 1) + (2 * N.B + 1) * N.d + 4 * N.d + 6 * N.d + (N.d ^ 2 + N.d) + (N.dIn + 1)

/-- **The reduction of Wan 2.2.** Below Theorem 6: "The maps of Appendix C fix exactly so many
parameters without changing the function", `80,650,345` in each of the two networks of
Wan2.2-T2V-A14B and `33,942,751` in Wan2.2-TI2V-5B. This holds at any sizes, for all numbers of tokens, with any positions and
any masks, and for all timesteps, which may differ between the tokens. -/
theorem ae_exists_reduced (hB : 0 < N.B) (hH : 0 < N.H) (hp : 0 < N.p)
    (μ : Measure (Wts N)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : Wts N, (∀ e v, fixed e = some v → θ' e = v) ∧ ∀ y, eval θ' y = eval θ y := by
  have hd : 0 < N.d := Nat.mul_pos hH (Nat.mul_pos two_pos hp)
  -- the first block and the last column
  let o : Fin N.B := ⟨0, hB⟩
  let l : Fin N.d := ⟨N.d - 1, by omega⟩
  have : Nonempty (Fin N.d) := ⟨l⟩
  filter_upwards [(generically_good hH o).ae μ] with θ hθ
  refine ⟨red hH o l θ, red_fixed hH rfl (Nat.sub_add_cancel hd) hθ, fun y => ?_⟩
  -- the readout reads the last hidden state without its mean
  obtain ⟨c, hc⟩ := hidden_red hH l hθ y N.B le_rfl y.r
  have h1 : pathMid N.ω (pathWts (red hH o l θ)) (y.t y.r) = pathMid N.ω (pathWts θ) (y.t y.r) :=
    rfl
  unfold eval
  rw [hc, lnRow_add_const, h1]
  -- the constant of its shift has moved into the bias
  funext k
  simp only [red, Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.mul_apply, zero_add]
  rw [add_comm (θ (.bD k)), ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

/-- One index is the last one. -/
private theorem sum_last {n : ℕ} (hn : 0 < n) :
    ∑ j : Fin n, (if (j : ℕ) + 1 = n then 1 else 0) = 1 := by
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · exact ite_eq_left (by simp only; omega)
  · intro j _ hj
    exact ite_eq_right fun h => hj (Fin.ext (by simp only; omega))
  · simp

/-- One index is the first one. -/
private theorem sum_first {n : ℕ} (hn : 0 < n) :
    ∑ j : Fin n, (if (j : ℕ) = 0 then 1 else 0) = 1 := by
  rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
  · simp
  · intro j _ hj
    exact ite_eq_right fun h => hj (Fin.ext h)
  · simp

/-- There are `m` indices below `m`. -/
private theorem sum_lt {n m : ℕ} (h : m ≤ n) :
    ∑ j : Fin n, (if (j : ℕ) < m then 1 else 0) = m := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < m then 1 else 0) n, ← Finset.card_filter]
  have h1 : (Finset.range n).filter (fun j => j < m) = Finset.range m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h1, Finset.card_range]

/-- A sum over the two attention layers. -/
private theorem sum_attn (f : Attn → ℕ) : ∑ z, f z = f .self + f .cross := rfl

/-- A sum over the two modulated layers. -/
private theorem sum_layer (f : Layer → ℕ) : ∑ k, f k = f .attention + f .mlp := rfl

/-- A sum over the three rows of the modulation. -/
private theorem sum_role (f : Role → ℕ) : ∑ k, f k = f .shift + (f .scale + f .gate) := rfl

/-- There are two attention layers in a block. -/
private theorem card_attn : Fintype.card Attn = 2 := rfl

/-- There are two modulated layers in a block. -/
private theorem card_layer : Fintype.card Layer = 2 := rfl

/-- A layer is modulated by three rows. -/
private theorem card_role : Fintype.card Role = 3 := rfl

set_option synthInstance.maxSize 1000 in
/-- **The number of parameters.** -/
theorem card_entry (N : Sizes) : Fintype.card (Entry N) = params N := by
  rw [← Fintype.card_congr (proxy_equiv% Entry N)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, card_attn, card_layer, card_role, params]
  -- the heads together have the width `d`
  have h1 : N.H * (N.p * 2) = N.d := by rw [Nat.mul_comm N.p 2]; rfl
  have h2 : ∀ x, N.H * (x * (N.p * 2)) = x * N.d := fun x => by rw [Nat.mul_left_comm, h1]
  have h3 : N.H * (N.p * 2 * N.d) = N.d * N.d := by rw [← Nat.mul_assoc, h1]
  simp only [h1, h2, h3]
  ring

set_option synthInstance.maxSize 1000 in
/-- **A sum over all entries** is a sum for every kind of entries. -/
private theorem sum_entry (f : Entry N → ℕ) : ∑ e, f e
    = (∑ a, ∑ j, f (.E a j)) + ((∑ j, f (.bE j)) + ((∑ a, ∑ j, f (.T₁ a j)) + ((∑ j, f (.b₁ j))
      + ((∑ i, ∑ j, f (.T₂ i j)) + ((∑ j, f (.b₂ j)) + ((∑ r, ∑ j, f (.A r j))
      + ((∑ j, f (.bA j)) + ((∑ i, ∑ j, f (.B i j)) + ((∑ j, f (.bB j))
      + ((∑ l, ∑ k, ∑ i, ∑ j, f (.M l k i j)) + ((∑ l, ∑ k, ∑ j, f (.m l k j))
      + ((∑ b, ∑ l, ∑ k, ∑ j, f (.const b l k j)) + ((∑ b, ∑ z, ∑ i, ∑ a, ∑ x, f (.WQ b z i a x))
      + ((∑ b, ∑ z, ∑ i, ∑ x, f (.bQ b z i x)) + ((∑ b, ∑ z, ∑ i, ∑ a, ∑ x, f (.WK b z i a x))
      + ((∑ b, ∑ z, ∑ i, ∑ x, f (.bK b z i x)) + ((∑ b, ∑ z, ∑ i, ∑ a, ∑ x, f (.WV b z i a x))
      + ((∑ b, ∑ z, ∑ i, ∑ x, f (.bV b z i x)) + ((∑ b, ∑ z, ∑ i, ∑ x, ∑ a, f (.WO b z i x a))
      + ((∑ b, ∑ z, ∑ a, f (.bO b z a)) + ((∑ b, ∑ z, ∑ i, ∑ x, f (.gQ b z i x))
      + ((∑ b, ∑ z, ∑ i, ∑ x, f (.gK b z i x)) + ((∑ b, ∑ j, f (.gain b j))
      + ((∑ b, ∑ j, f (.bias b j)) + ((∑ b, ∑ a, ∑ j, f (.read b a j))
      + ((∑ b, ∑ j, f (.bRead b j)) + ((∑ b, ∑ j, ∑ a, f (.write b j a))
      + ((∑ b, ∑ a, f (.bWrite b a)) + ((∑ j, f (.outScale j)) + ((∑ j, f (.outShift j))
      + ((∑ a, ∑ o, f (.D a o)) + ∑ o, f (.bD o)))))))))))))))))))))))))))))))) := by
  rw [← Equiv.sum_comp (proxy_equiv% Entry N)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma]
  rfl

/-- **The number of the fixed entries.** -/
theorem card_fixed (hB : 0 < N.B) (hH : 0 < N.H) (hp : 0 < N.p) :
    (Finset.univ.filter fun e : Entry N => (fixed e).isSome).card = redundant N := by
  have hd : 0 < N.d := Nat.mul_pos hH (Nat.mul_pos two_pos hp)
  have hle : 2 * N.p ≤ N.d := Nat.le_mul_of_pos_left _ hH
  -- the number is a sum of ones over the fixed entries, and this is a sum for every kind of entries
  rw [Finset.card_filter, sum_entry]
  simp only [Fintype.sum_prod_type, sum_attn, sum_layer, sum_role]
  -- insert the definition of `fixed`
  simp only [fixed]
  simp only [apply_ite Option.isSome, Option.isSome_some, Option.isSome_none, Bool.ite_false_right,
    Bool.and_true, decide_eq_true_eq, Bool.false_eq_true, ite_false, ite_true]
  -- the sums over the last column, the first rows, the first block and the first coordinate
  simp only [Fin.sum_univ_two, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, sum_last hd, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_lt hle, sum_first hB, ite_true, Fin.isValue, one_ne_zero, ite_false, redundant, mul_one,
    add_zero, zero_add]
  -- the heads together have the width `d`
  simp only [show N.d = N.H * (2 * N.p) from rfl]
  ring

/-- The released sizes of each of the two networks of Wan2.2-T2V-A14B: `40` blocks, `40` heads of
width `128`, `13824` hidden units, `d_text = 4096`, `d_in = d_out = 64`, and `128` frequencies. (The
other fields do not enter the counts.) -/
noncomputable def releasedA14B : Sizes where
  B := 40
  H := 40
  p := 64
  hid := 13824
  text := 4096
  dIn := 64
  dOut := 64
  R := 128
  ω := fun i => (10000 : ℝ) ^ (-(i : ℝ) / 128)
  axis := fun j => if (j : ℕ) < 22 then 0 else if (j : ℕ) < 43 then 1 else 2
  freq := fun j => if (j : ℕ) < 22 then (10000 : ℝ) ^ (-((j : ℕ) : ℝ) / 22)
    else if (j : ℕ) < 43 then (10000 : ℝ) ^ (-(((j : ℕ) : ℝ) - 22) / 21)
    else (10000 : ℝ) ^ (-(((j : ℕ) : ℝ) - 43) / 21)
  act := tanhGelu
  ε := 1e-6
  εq := 1e-6
  εt := 1e-6

/-- The released sizes of Wan2.2-TI2V-5B: `30` blocks, `24` heads of width `128`, `14336` hidden
units, `d_text = 4096`, `d_in = d_out = 192`, and `128` frequencies. -/
noncomputable def released5B : Sizes :=
  { releasedA14B with B := 30, H := 24, hid := 14336, dIn := 192, dOut := 192 }

theorem params_releasedA14B : params releasedA14B = 14288491584 := by
  norm_num [params, Sizes.d, releasedA14B]

theorem redundant_releasedA14B : redundant releasedA14B = 80650345 := by
  norm_num [redundant, Sizes.d, releasedA14B]

theorem params_released5B : params released5B = 4999787712 := by
  norm_num [params, Sizes.d, released5B, releasedA14B]

theorem redundant_released5B : redundant released5B = 33942751 := by
  norm_num [redundant, Sizes.d, released5B, releasedA14B]

end Diffusion.Wan
