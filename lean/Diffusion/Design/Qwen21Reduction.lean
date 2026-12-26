import Diffusion.Design.QwenImage21
import Mathlib.Tactic.ProxyType

/-!
# The reduction of Qwen-Image-2.1

Paper, Appendix C ("The reductions"): "The following maps change the weights and keep the function.
[…] Where a map divides by an entry or inverts a matrix, almost all weights allow it. […] A row or
column that is 'last' can be any fixed one."

"**Heads and gains.** […] Let `β_i` be `d_h` rows of `W_{V,i}` that form an invertible matrix. The
map `W_{V,i} ↦ W_{V,i} β_i^{-1}`, `W_{O,i} ↦ β_i W_{O,i}` turns them into the identity. And
multiplying `γ_K` by a number on one rotation plane and dividing `γ_Q` by it turns one of the two
entries of `γ_Q` into `1`."

"**Qwen-Image-2.1.** (1) Embeddings. The gain `γ` of the text merges into `T_1` and becomes `1`. As
LayerNorm removes means, `T_2` and `E` may be changed by `v 𝟏^⊤`, and their last columns become `0`.
(2) Heads. (3) Gains. (4) Hidden units. For hidden unit `j`, dividing `e_j` by one of its entries
and multiplying `a_j` by it turns the entry into `1`."

* `Design.fixed`: the entries that the reduction fixes, with their values. The rows of `β_i` are the
  first `d_h` rows, and the entry of `e_j` is the first one.
* `ae_exists_reduced`: for almost all weights there are weights with these entries and with the same
  function.
* `card_entry`, `card_fixed`: the number of parameters, and the number of the fixed entries.
* `params_released`, `redundant_released`: the numbers at the released sizes.
-/

namespace Diffusion.Qwen21

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace Design

variable {N : Design}

/-- **The entries that the reduction fixes,** with their values; `none` stands for an entry that
stays free. -/
noncomputable def fixed : N.Entry → Option ℝ
  | .gain _ => some 1
  | .T₂ _ j => if (j : ℕ) + 1 = N.d then some 0 else none
  | .E _ j => if (j : ℕ) + 1 = N.d then some 0 else none
  | .WV _ _ a x =>
      if (a : ℕ) < 2 * N.p then some (if (a : ℕ) = 2 * (x.1 : ℕ) + (x.2 : ℕ) then 1 else 0)
      else none
  | .gQ _ x => if x.2 = 0 then some 1 else none
  | .value _ a _ => if (a : ℕ) = 0 then some 1 else none
  | _ => none

/-! ### The reduced weights -/

/-- The row `2 j + c` of `W_V` that belongs to the coordinate `(j, c)` of a head. -/
private def rowOf (hH : 0 < N.H) (x : Fin N.p × Fin 2) : Fin N.d :=
  ⟨2 * (x.1 : ℕ) + (x.2 : ℕ), by
    have h1 := x.1.isLt
    have h2 := x.2.isLt
    have h3 : 1 * (2 * N.p) ≤ N.H * (2 * N.p) := Nat.mul_le_mul_right _ hH
    unfold Design.d
    omega⟩

/-- The matrix `β_i`: the first `d_h` rows of `W_{V,i}`. -/
private def beta (hH : 0 < N.H) (θ : N.Wts) (b : Fin N.B) (i : Fin N.H) :
    Matrix (Fin N.p × Fin 2) (Fin N.p × Fin 2) ℝ :=
  Matrix.of fun x y => θ (.WV b i (rowOf hH x) y)

/-- The reduced weights: all steps of the reduction at once. The column `l` of `T₂` and `E` becomes
`0`, and the row `o` of the value columns becomes `1`. -/
private noncomputable def red (hH : 0 < N.H) (l o : Fin N.d) (θ : N.Wts) : N.Wts
  | .gain _ => 1
  | .T₁ a j => θ (.gain a) * θ (.T₁ a j)
  | .T₂ i j => θ (.T₂ i j) - θ (.T₂ i l)
  | .E a j => θ (.E a j) - θ (.E a l)
  | .WV b i a x => ((Matrix.of fun a x => θ (.WV b i a x)) * (beta hH θ b i)⁻¹) a x
  | .WO b i x a => (beta hH θ b i * Matrix.of fun x a => θ (.WO b i x a)) x a
  | .gQ b x => θ (.gQ b x) / θ (.gQ b (x.1, 0))
  | .gK b x => θ (.gK b x) * θ (.gQ b (x.1, 0))
  | .value b a j => θ (.value b a j) / θ (.value b o j)
  | .output b j a => θ (.output b j a) * θ (.value b o j)
  | .WQ b i a x => θ (.WQ b i a x)
  | .WK b i a x => θ (.WK b i a x)
  | .gate b a j => θ (.gate b a j)
  | .A r j => θ (.A r j)
  | .B i j => θ (.B i j)
  | .M k i j => θ (.M k i j)
  | .D a k => θ (.D a k)

/-- The conditions on the weights: the matrices `β_i` are invertible, and the entries by which the
reduction divides are not zero. -/
private def Good (hH : 0 < N.H) (o : Fin N.d) (θ : N.Wts) : Prop :=
  (∀ b i, (beta hH θ b i).det ≠ 0) ∧ (∀ b j, θ (.gQ b (j, 0)) ≠ 0) ∧ ∀ b j, θ (.value b o j) ≠ 0

/-- The conditions hold at generic weights. -/
private theorem generically_good (hH : 0 < N.H) (o : Fin N.d) :
    HyperLatent.Generically (Good (N := N) hH o) := by
  -- one entry of the weights is not zero at generic weights
  have hent : ∀ e : N.Entry, HyperLatent.Generically fun θ : N.Wts => θ e ≠ 0 := fun e =>
    generically_ne_zero (G := fun θ : N.Wts => θ e) (by fun_prop) (x₀ := fun _ => 1) one_ne_zero
  refine (HyperLatent.Generically.all fun b => HyperLatent.Generically.all fun i => ?_).and
    ((HyperLatent.Generically.all fun b => HyperLatent.Generically.all fun j => hent _).and
      (HyperLatent.Generically.all fun b => HyperLatent.Generically.all fun j => hent _))
  -- the determinant is a polynomial, and it is `1` at weights with `β_i = 1`
  refine generically_ne_zero (G := fun θ : N.Wts => (beta hH θ b i).det) ?_
    (x₀ := fun e => match e with
      | .WV _ _ a y => if a = rowOf hH y then 1 else 0
      | _ => 0) ?_
  · simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul
      (contDiff_prod fun x _ => contDiff_apply ℝ (fun _ => ℝ) (Entry.WV b i (rowOf hH (σ x)) x))
  · have h1 : beta hH (N := N) (fun e => match e with
        | .WV _ _ a y => if a = rowOf hH y then 1 else 0
        | _ => 0) b i = 1 := by
      ext x y
      have h2 : rowOf hH x = rowOf hH y ↔ x = y := by
        constructor
        · intro h
          have h3 := congrArg Fin.val h
          simp only [rowOf] at h3
          ext <;> omega
        · rintro rfl
          rfl
      simp [beta, h2, Matrix.one_apply]
    show (beta hH (N := N) _ b i).det ≠ 0
    rw [h1, Matrix.det_one]
    exact one_ne_zero

/-- The reduced weights have the fixed entries. -/
private theorem red_fixed (hH : 0 < N.H) {l o : Fin N.d} (hl : (l : ℕ) + 1 = N.d)
    (ho : (o : ℕ) = 0) {θ : N.Wts} (hθ : Good hH o θ) (e : N.Entry) (v : ℝ)
    (h : fixed e = some v) : red hH l o θ e = v := by
  obtain ⟨h1, h2, h3⟩ := hθ
  cases e with
  | gain a => simpa [fixed, red] using h
  | T₂ i j =>
    simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain rfl : j = l := Fin.ext (by omega)
    simp [red, ← h.2]
  | E i j =>
    simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain rfl : j = l := Fin.ext (by omega)
    simp [red, ← h.2]
  | gQ b x =>
    simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨j, c⟩ := x
    obtain ⟨rfl, rfl⟩ := h
    exact div_self (h2 b j)
  | value b a j =>
    simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain rfl : a = o := Fin.ext (by omega)
    rw [← h.2]
    exact div_self (h3 b j)
  | WV b i a x =>
    simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨ha, rfl⟩ := h
    -- the row `a` is a row of `β_i`, and `β_i β_i⁻¹ = 1`
    obtain ⟨y, rfl⟩ : ∃ y, rowOf hH y = a :=
      ⟨(⟨(a : ℕ) / 2, by omega⟩, ⟨(a : ℕ) % 2, by omega⟩), Fin.ext (by simp only [rowOf]; omega)⟩
    have h4 : red hH l o θ (.WV b i (rowOf hH y) x) = (beta hH θ b i * (beta hH θ b i)⁻¹) y x := rfl
    rw [h4, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h1 b i)), Matrix.one_apply]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro rfl
      rfl
    · intro h
      simp only [rowOf] at h
      ext <;> omega
  | _ => simp [fixed] at h

/-! ### The function stays the same -/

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

/-- Subtracting the column `l` from all columns of a matrix adds a number to the row `v M`. -/
private theorem vecMul_sub_col {m n : Type*} [Fintype m] (v : m → ℝ) (M : m → n → ℝ) (l : n) :
    (v ᵥ* Matrix.of fun i j => M i j - M i l)
      = (v ᵥ* Matrix.of M) + fun _ => -(v ᵥ* Matrix.of M) l := by
  funext j
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.add_apply, mul_sub,
    Finset.sum_sub_distrib]
  ring

/-- The rows of the text tokens change by a multiple of `𝟏`. -/
private theorem textRow_red (hH : 0 < N.H) (l o : Fin N.d) (θ : N.Wts) (c : Fin N.text → ℝ) :
    textRow (red hH l o θ) c = textRow θ c + fun _ => -textRow θ c l := by
  -- the gain merges into `T₁`
  have h1 : ((Skips.rmsRow N.εt c * fun a => red hH l o θ (.gain a))
        ᵥ* Matrix.of fun a j => red hH l o θ (.T₁ a j))
      = (Skips.rmsRow N.εt c * fun a => θ (.gain a)) ᵥ* Matrix.of fun a j => θ (.T₁ a j) := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.mul_apply, red]
    exact Finset.sum_congr rfl fun a _ => by ring
  unfold textRow
  rw [h1]
  exact vecMul_sub_col _ (fun i j => θ (.T₂ i j)) l

/-- The rows of the image tokens change by a multiple of `𝟏`. -/
private theorem imageRow_red (hH : 0 < N.H) (l o : Fin N.d) (θ : N.Wts) (x : Fin N.dIn → ℝ) :
    imageRow (red hH l o θ) x = imageRow θ x + fun _ => -imageRow θ x l :=
  vecMul_sub_col x (fun a j => θ (.E a j)) l

/-- The products `W_{V,i} W_{O,i}` stay the same. -/
private theorem headOut_red (hH : 0 < N.H) (l o : Fin N.d) {θ : N.Wts} (hθ : Good hH o θ)
    (b : Fin N.B) (i : Fin N.H) (v : Fin N.d → ℝ) :
    headOut (red hH l o θ) b i v = headOut θ b i v := by
  show (v ᵥ* ((Matrix.of fun a x => θ (.WV b i a x)) * (beta hH θ b i)⁻¹))
      ᵥ* (beta hH θ b i * Matrix.of fun x a => θ (.WO b i x a)) = _
  unfold headOut
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, Matrix.vecMul_vecMul _ _ (beta hH θ b i),
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hθ.1 b i)), Matrix.vecMul_one]

/-- A number on every rotation plane moves from `γ_Q` to `γ_K` without a change of the score. -/
private theorem qkScore_planes {d p : Type*} [Fintype d] [Fintype p] [DecidableEq p] (ε : ℝ)
    (ψ : p → ℝ) (WQ WK : Matrix d (p × Fin 2) ℝ) (γ γ' : p × Fin 2 → ℝ) {δ : p → ℝ}
    (hδ : ∀ j, δ j ≠ 0) (a b : d → ℝ) :
    qkScore ε (rotPlanes ψ) ((WQ, WK), (fun x => γ x / δ x.1, fun x => γ' x * δ x.1)) a b
      = qkScore ε (rotPlanes ψ) ((WQ, WK), (γ, γ')) a b := by
  simp only [qkScore, Matrix.vecMul, dotProduct, Pi.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  -- the rotation has no entries between different planes
  by_cases h : x.1 = y.1
  · have h1 := hδ y.1
    rw [h]
    field_simp
  · simp [rotPlanes, h]

/-- The scores stay the same. -/
private theorem score_red (hH : 0 < N.H) (l o : Fin N.d) {θ : N.Wts} (hθ : Good hH o θ)
    (Λ : Layout) (b : Fin N.B) (i : Fin N.H) (v : Fin Λ.n → Fin N.d → ℝ) (r : Fin Λ.n) :
    score (red hH l o θ) Λ b i v r = score θ Λ b i v r := by
  funext q
  unfold score
  congr 1
  exact qkScore_planes N.εq _ _ _ (fun x => θ (.gQ b x)) (fun x => θ (.gK b x))
    (δ := fun j => θ (.gQ b (j, 0))) (hθ.2.1 b) _ _

/-- The attention layers stay the same. -/
private theorem attention_red (hH : 0 < N.H) (l o : Fin N.d) {θ : N.Wts} (hθ : Good hH o θ)
    (Λ : Layout) (b : Fin N.B) (v : Fin Λ.n → Fin N.d → ℝ) (r : Fin Λ.n) :
    attention (red hH l o θ) Λ b v r = attention θ Λ b v r := by
  simp only [attention, score_red hH l o hθ, headOut_red hH l o hθ]

/-- The SwiGLU layers stay the same. -/
private theorem swiglu_red (hH : 0 < N.H) (l o : Fin N.d) {θ : N.Wts} (hθ : Good hH o θ)
    (b : Fin N.B) (v : Fin N.d → ℝ) : swiglu (red hH l o θ) b v = swiglu θ b v := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0 := hθ.2.2 b j
  -- the value of the unit is divided by the entry, and its output row is multiplied by it
  have h1 : (v ⬝ᵥ fun a => red hH l o θ (.value b a j))
      = (v ⬝ᵥ fun a => θ (.value b a j)) / θ (.value b o j) := by
    simp only [dotProduct, red, Finset.sum_div, mul_div_assoc]
  funext a
  simp only [Pi.smul_apply, smul_eq_mul, h1]
  simp only [red]
  field_simp

/-- **The hidden states** change by a multiple of `𝟏` that does not depend on the block. -/
private theorem hidden_red (hH : 0 < N.H) (l o : Fin N.d) {θ : N.Wts} (hθ : Good hH o θ)
    (z : Input N) : ∃ c : Fin z.Λ.n → ℝ, ∀ (b : ℕ) (hb : b ≤ N.B) (r : Fin z.Λ.n),
      hidden (red hH l o θ) z b hb r = hidden θ z b hb r + fun _ => c r := by
  have : Nonempty (Fin N.d) := ⟨l⟩
  refine ⟨fun r => -embed θ z r l, fun b => ?_⟩
  induction b with
  | zero =>
    intro hb r
    show embed (red hH l o θ) z r = embed θ z r + fun _ => -embed θ z r l
    unfold embed
    split_ifs
    · exact textRow_red hH l o θ (z.c r)
    · exact imageRow_red hH l o θ (z.x r)
  | succ b ih =>
    intro hb r
    -- the attention layer reads rows without their means, so its step keeps the multiple of `𝟏`
    have h1 : ∀ r, stepAttention (red hH l o θ) z.Λ z.t ⟨b, hb⟩
          (hidden (red hH l o θ) z b (Nat.le_of_succ_le hb)) r
        = stepAttention θ z.Λ z.t ⟨b, hb⟩ (hidden θ z b (Nat.le_of_succ_le hb)) r
          + fun _ => -embed θ z r l := by
      intro r
      simp only [stepAttention, ih, lnRow_add_const, attention_red hH l o hθ]
      exact add_right_comm _ _ _
    -- and so does the step of the SwiGLU layer
    simp only [hidden, stepSwiglu, h1, lnRow_add_const, swiglu_red hH l o hθ]
    exact add_right_comm _ _ _

/-! ### The two theorems -/

/-- **The reduction of Qwen-Image-2.1:** for almost all weights there are weights with the same
function whose entries have the values of `fixed`. This holds for all sequences of tokens, with any
positions and any mask, at all timesteps, and also for the other tokens than those of the target
image. -/
theorem ae_exists_reduced (hH : 0 < N.H) (hp : 0 < N.p) (μ : Measure N.Wts) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : N.Wts, (∀ e v, fixed e = some v → θ' e = v) ∧ ∀ z, eval θ' z = eval θ z := by
  have hd : 0 < N.d := Nat.mul_pos hH (Nat.mul_pos two_pos hp)
  -- the last column and the first row
  let l : Fin N.d := ⟨N.d - 1, by omega⟩
  let o : Fin N.d := ⟨0, hd⟩
  have : Nonempty (Fin N.d) := ⟨o⟩
  filter_upwards [(generically_good hH o).ae μ] with θ hθ
  refine ⟨red hH l o θ, red_fixed hH (Nat.sub_add_cancel hd) rfl hθ, fun z => ?_⟩
  -- the readout reads the last hidden state without its mean
  obtain ⟨c, hc⟩ := hidden_red hH l o hθ z
  unfold eval
  rw [hc, lnRow_add_const]
  rfl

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

set_option synthInstance.maxSize 1000 in
/-- **The number of parameters.** -/
theorem card_entry (N : Design) : Fintype.card N.Entry = N.params := by
  rw [← Fintype.card_congr (proxy_equiv% N.Entry)]
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, params]
  ring

set_option synthInstance.maxSize 1000 in
/-- **The number of the fixed entries** is that of the redundant parameters in Theorem 5. -/
theorem card_fixed (hH : 0 < N.H) (hp : 0 < N.p) :
    (Finset.univ.filter fun e : N.Entry => (fixed e).isSome).card = N.redundant := by
  have hd : 0 < N.d := Nat.mul_pos hH (Nat.mul_pos two_pos hp)
  have hle : 2 * N.p ≤ N.d := Nat.le_mul_of_pos_left _ hH
  -- the number is a sum of ones over the fixed entries, and this is a sum for every kind of entries
  rw [Finset.card_filter, ← Equiv.sum_comp (proxy_equiv% N.Entry)]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  -- insert the definition of `fixed`
  simp only [Entry.proxyTypeEquiv, Equiv.coe_fn_mk, fixed]
  simp only [apply_ite Option.isSome, Option.isSome_some, Option.isSome_none, Bool.ite_false_right,
    Bool.and_true, decide_eq_true_eq, Bool.false_eq_true, ite_false, ite_true]
  -- the sums over the last column, the first rows, the first row and the first coordinate
  simp only [Fin.sum_univ_two, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, sum_last hd, ← Finset.mul_sum, sum_lt hle, sum_first hd,
    ite_true, Fin.isValue, one_ne_zero, ite_false, redundant, mul_one, add_zero, zero_add]
  ring

end Design

/-- The released sizes of Qwen-Image-2.1: `32` blocks, `32` heads of width `128`, `12288` hidden
units, `d_text = 4096`, `d_in = d_out = 64`, and `128` frequencies. (The other fields do not enter
the counts.) -/
noncomputable def released : Design where
  B := 32
  H := 32
  p := 64
  hid := 12288
  text := 4096
  dIn := 64
  dOut := 64
  R := 128
  ω := fun i => 1000 * (10000 : ℝ) ^ (-(i : ℝ) / 128)
  axis := fun j => if (j : ℕ) < 8 then 0 else if (j : ℕ) < 36 then 1 else 2
  freq := fun j => if (j : ℕ) < 8 then (10000 : ℝ) ^ (-((j : ℕ) : ℝ) / 8)
    else if (j : ℕ) < 36 then (10000 : ℝ) ^ (-(((j : ℕ) : ℝ) - 8) / 28)
    else (10000 : ℝ) ^ (-(((j : ℕ) : ℝ) - 36) / 28)
  act := tanhGelu
  ε := 1e-6
  εq := 1e-6
  εt := 1e-6

/-- Theorem 5: "At the released sizes `17,180,736` of `7,115,124,736` are redundant." -/
theorem params_released : released.params = 7115124736 := by
  norm_num [Design.params, Design.d, released]

theorem redundant_released : released.redundant = 17180736 := by
  norm_num [Design.redundant, Design.d, released]

end Diffusion.Qwen21
