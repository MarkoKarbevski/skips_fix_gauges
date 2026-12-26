import Diffusion.Design.QwenImage
import Diffusion.General.Generic
import Mathlib.Tactic.ProxyType

/-!
# The reduction of Qwen-Image

Paper, Appendix C ("The reductions"): "The following maps change the weights and keep the function.
For each model they are listed in the order in which they are applied, and Table 3 counts the
entries that they fix. Where a map divides by an entry or inverts a matrix, almost all weights allow
it. […] A row or column that is 'last' can be any fixed one."

"**Qwen-Image.** *(1) Constants of the shifts.* The bias of every shift moves into the biases of the
matrices that read behind it, and becomes `0`. *(2) Rescalings.* The constant part of every scale,
`1` plus the bias of the matrix that computes it, and the bias of every gate become `1`. *(3) Last
shift.* The shift of the readout enters the output only as `φ(t) M_shift D`. Let `D_1` be `d_out`
rows of `D` that form an invertible matrix. The matrix `M_shift D D_1^{-1}`, placed in the `d_out`
columns of these rows, gives the same output, and the other `d - d_out` columns become `0`. *(4)
Value biases.* The attention weights of a token over both streams add up to `1`. So the value bias
`b` of the image stream can be subtracted from the value biases of both streams, if `b W_O` is added
to the output bias of each stream with its own `W_O`. It becomes `0` in the image stream. *(5)
Heads,* with `β_i` from the image stream. The map acts on the value matrices, the value biases and
the output matrices of both streams. *(6) Gains,* with the entry `1` in the image stream. *(7)
Embeddings.* The gain of the text merges into `T` and becomes `1`, and the last columns of `T` and
`E` and the last entries of their biases become `0`. *(8) Unused weights.* In the last block, the
query matrix, bias and gain of the text stream, its output matrix and bias, its MLP layer, and the
rows that compute the gate of its attention layer and the scale, shift and gate of its MLP layer can
take any values."

* `fixed`: the entries that the reduction fixes, with their values. The rows of `β_i` are the first
  `d_h` rows, those of `D_1` the first `d_out` rows, and the unused weights become `0`.
* `ae_exists_reduced`: the reduction of Theorem 6 for Qwen-Image: for almost all weights there are
  weights with these entries and with the same function.
* `card_entry`, `card_fixed`: the number of parameters, and the number of the fixed entries.
* `params_released`, `redundant_released`: the numbers at the released sizes.
-/

namespace Diffusion.QwenImage

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {N : Sizes}

/-- **The entries that the reduction fixes,** with their values; `none` stands for an entry that
stays free. -/
noncomputable def fixed : Entry N → Option ℝ
  -- (8) the unused weights of the last block, and (6) gains
  | .WQ b .text _ _ _ => if (b : ℕ) + 1 = N.B then some 0 else none
  | .bQ b .text _ _ => if (b : ℕ) + 1 = N.B then some 0 else none
  | .gQ b .text _ => if (b : ℕ) + 1 = N.B then some 0 else none
  | .gQ _ .image x => if x.2 = 0 then some 1 else none
  | .WO b .text _ _ _ => if (b : ℕ) + 1 = N.B then some 0 else none
  | .bO b .text _ => if (b : ℕ) + 1 = N.B then some 0 else none
  | .read b .text _ _ => if (b : ℕ) + 1 = N.B then some 0 else none
  | .bRead b .text _ => if (b : ℕ) + 1 = N.B then some 0 else none
  | .write b .text _ _ => if (b : ℕ) + 1 = N.B then some 0 else none
  | .bWrite b .text _ => if (b : ℕ) + 1 = N.B then some 0 else none
  | .M b .text .attention .gate _ _ => if (b : ℕ) + 1 = N.B then some 0 else none
  | .M b .text .mlp _ _ _ => if (b : ℕ) + 1 = N.B then some 0 else none
  -- (1) the constants of the shifts, and (2) those of the scales and gates
  | .m _ _ _ .shift _ => some 0
  | .m _ _ _ .scale _ => some 0
  | .m _ _ _ .gate _ => some 1
  | .mShift _ => some 0
  | .mScale _ => some 0
  -- (3) the last shift
  | .MShift _ j => if N.dOut ≤ (j : ℕ) then some 0 else none
  -- (4) the value biases
  | .bV _ .image _ _ => some 0
  -- (5) the heads
  | .WV _ .image _ a x =>
      if (a : ℕ) < 2 * N.p then some (if (a : ℕ) = 2 * (x.1 : ℕ) + (x.2 : ℕ) then 1 else 0)
      else none
  -- (7) the embeddings
  | .gain _ => some 1
  | .T _ j => if (j : ℕ) + 1 = N.d then some 0 else none
  | .bT j => if (j : ℕ) + 1 = N.d then some 0 else none
  | .E _ j => if (j : ℕ) + 1 = N.d then some 0 else none
  | .bE j => if (j : ℕ) + 1 = N.d then some 0 else none
  | _ => none

/-- **The number of the entries that the reduction fixes,** the sum of Table 3 for Qwen-Image: the
values of the heads, the value biases, the gains, the constants of the shifts, the rescalings, the
last shift, the embeddings, and the unused weights. -/
def redundant (N : Sizes) : ℕ :=
  N.B * (N.H * (2 * N.p) ^ 2) + N.B * N.d + N.B * N.p + (4 * N.B + 1) * N.d + (8 * N.B + 1) * N.d
    + N.d * (N.d - N.dOut) + (2 * N.text + N.dIn + 2)
    + (2 * N.d ^ 2 + 3 * N.d + 2 * N.p + (2 * (N.d * N.hid) + N.hid) + 4 * N.d ^ 2)

/-! ### The reduced weights -/

/-- The constant part `1 + m` of the scale of a layer. -/
private noncomputable def sc (θ : Wts N) (b : Fin N.B) (z : Stream) (l : Layer) : Fin N.d → ℝ :=
  fun j => 1 + θ (.m b z l .scale j)

/-- The constant part of the shift of a layer. -/
private noncomputable def sh (θ : Wts N) (b : Fin N.B) (z : Stream) (l : Layer) : Fin N.d → ℝ :=
  fun j => θ (.m b z l .shift j)

/-- The constant part of the gate of a layer. -/
private noncomputable def gt (θ : Wts N) (b : Fin N.B) (z : Stream) (l : Layer) : Fin N.d → ℝ :=
  fun j => θ (.m b z l .gate j)

/-- The row `2 j + c` of `W_V` that belongs to the coordinate `(j, c)` of a head. -/
private def rowOf (hH : 0 < N.H) (x : Fin N.p × Fin 2) : Fin N.d :=
  ⟨2 * (x.1 : ℕ) + (x.2 : ℕ), by
    have h1 := x.1.isLt
    have h2 := x.2.isLt
    have h3 : 1 * (2 * N.p) ≤ N.H * (2 * N.p) := Nat.mul_le_mul_right _ hH
    unfold Sizes.d
    omega⟩

/-- The matrix `β_i`: the first `d_h` rows of `W_{V,i}` of the image stream after the rescalings. -/
private noncomputable def beta (hH : 0 < N.H) (θ : Wts N) (b : Fin N.B) (i : Fin N.H) :
    Matrix (Fin N.p × Fin 2) (Fin N.p × Fin 2) ℝ :=
  Matrix.of fun x y => sc θ b .image .attention (rowOf hH x) * θ (.WV b .image i (rowOf hH x) y)

/-- The value biases after the constants of the shifts have moved into them. -/
private noncomputable def biasV (θ : Wts N) (b : Fin N.B) (z : Stream) (i : Fin N.H) :
    Fin N.p × Fin 2 → ℝ :=
  fun x => θ (.bV b z i x) + ∑ a, sh θ b z .attention a * θ (.WV b z i a x)

/-- The matrix `D_1`: the first `d_out` rows of `D` after the rescalings. -/
private noncomputable def topD (hO : N.dOut ≤ N.d) (θ : Wts N) :
    Matrix (Fin N.dOut) (Fin N.dOut) ℝ :=
  Matrix.of fun k o => (1 + θ (.mScale (Fin.castLE hO k))) * θ (.D (Fin.castLE hO k) o)

/-- The reduced weights: the steps (1) to (7) of the reduction at once. The column `l` of `T` and
`E` and the entry `l` of their biases become `0`. -/
private noncomputable def red (hH : 0 < N.H) (hO : N.dOut ≤ N.d) (l : Fin N.d) (θ : Wts N) : Wts N
  | .E a j => θ (.E a j) - θ (.E a l)
  | .bE j => θ (.bE j) - θ (.bE l)
  | .gain _ => 1
  | .T a j => θ (.gain a) * θ (.T a j) - θ (.gain a) * θ (.T a l)
  | .bT j => θ (.bT j) - θ (.bT l)
  | .WQ b z i a x => sc θ b z .attention a * θ (.WQ b z i a x)
  | .bQ b z i x => θ (.bQ b z i x) + ∑ a, sh θ b z .attention a * θ (.WQ b z i a x)
  | .WK b z i a x => sc θ b z .attention a * θ (.WK b z i a x)
  | .bK b z i x => θ (.bK b z i x) + ∑ a, sh θ b z .attention a * θ (.WK b z i a x)
  | .WV b z i a x =>
      ((Matrix.of fun a x => sc θ b z .attention a * θ (.WV b z i a x)) * (beta hH θ b i)⁻¹) a x
  | .bV b z i x => ((biasV θ b z i - biasV θ b .image i) ᵥ* (beta hH θ b i)⁻¹) x
  | .WO b z i x a =>
      (beta hH θ b i * Matrix.of fun x a => θ (.WO b z i x a) * gt θ b z .attention a) x a
  | .bO b z a =>
      (θ (.bO b z a) + ∑ i, (biasV θ b .image i ᵥ* Matrix.of fun x a => θ (.WO b z i x a)) a)
        * gt θ b z .attention a
  | .gQ b z x => θ (.gQ b z x) / θ (.gQ b .image (x.1, 0))
  | .gK b z x => θ (.gK b z x) * θ (.gQ b .image (x.1, 0))
  | .read b z a j => sc θ b z .mlp a * θ (.read b z a j)
  | .bRead b z j => θ (.bRead b z j) + ∑ a, sh θ b z .mlp a * θ (.read b z a j)
  | .write b z j a => θ (.write b z j a) * gt θ b z .mlp a
  | .bWrite b z a => θ (.bWrite b z a) * gt θ b z .mlp a
  | .A r j => θ (.A r j)
  | .bA j => θ (.bA j)
  | .B i j => θ (.B i j)
  | .bB j => θ (.bB j)
  | .M b z l .shift i j => θ (.M b z l .shift i j) / sc θ b z l j
  | .M b z l .scale i j => θ (.M b z l .scale i j) / sc θ b z l j
  | .M b z l .gate i j => θ (.M b z l .gate i j) / gt θ b z l j
  | .m _ _ _ .shift _ => 0
  | .m _ _ _ .scale _ => 0
  | .m _ _ _ .gate _ => 1
  | .MShift i j =>
      if h : (j : ℕ) < N.dOut then
        ((Matrix.of fun i a => θ (.MShift i a)) * (Matrix.of fun a o => θ (.D a o))
          * (topD hO θ)⁻¹) i ⟨j, h⟩
      else 0
  | .mShift _ => 0
  | .MScale i j => θ (.MScale i j) / (1 + θ (.mScale j))
  | .mScale _ => 0
  | .D a o => (1 + θ (.mScale a)) * θ (.D a o)
  | .bD o => θ (.bD o) + ∑ a, θ (.mShift a) * θ (.D a o)

/-- The conditions on the weights: the entries by which the reduction divides are not zero, and the
matrices `β_i` and `D_1` are invertible. -/
private structure Good (hH : 0 < N.H) (hO : N.dOut ≤ N.d) (θ : Wts N) : Prop where
  sc_ne : ∀ b z l j, sc θ b z l j ≠ 0
  gt_ne : ∀ b z l j, gt θ b z l j ≠ 0
  mScale_ne : ∀ j, 1 + θ (.mScale j) ≠ 0
  gQ_ne : ∀ b j, θ (.gQ b .image (j, 0)) ≠ 0
  beta_det : ∀ b i, (beta hH θ b i).det ≠ 0
  topD_det : (topD hO θ).det ≠ 0

/-- Different coordinates of a head have different rows. -/
private theorem rowOf_eq_iff (hH : 0 < N.H) (x y : Fin N.p × Fin 2) :
    rowOf hH x = rowOf hH y ↔ x = y := by
  constructor
  · intro h
    have h3 := congrArg Fin.val h
    simp only [rowOf] at h3
    ext <;> omega
  · rintro rfl
    rfl

/-- The conditions hold at generic weights. -/
private theorem generically_good (hH : 0 < N.H) (hO : N.dOut ≤ N.d) :
    HyperLatent.Generically (Good (N := N) hH hO) := by
  -- a scale and an entry of the weights are not zero at generic weights
  have hent : ∀ e : Entry N, HyperLatent.Generically fun θ : Wts N => θ e ≠ 0 := fun e =>
    generically_ne_zero (G := fun θ : Wts N => θ e) (by fun_prop) (x₀ := fun _ => 1) one_ne_zero
  have hone : ∀ e : Entry N, HyperLatent.Generically fun θ : Wts N => 1 + θ e ≠ 0 := fun e =>
    generically_ne_zero (G := fun θ : Wts N => 1 + θ e) (by fun_prop) (x₀ := fun _ => 0) (by simp)
  -- the determinants are polynomials, and they are `1` at weights with `β_i = 1` and `D_1 = 1`
  have hbeta : ∀ b i, HyperLatent.Generically fun θ : Wts N => (beta hH θ b i).det ≠ 0 := by
    intro b i
    refine generically_ne_zero (G := fun θ : Wts N => (beta hH θ b i).det) ?_
      (x₀ := fun e => match e with
        | .WV _ _ _ a y => if a = rowOf hH y then 1 else 0
        | _ => 0) ?_
    · simp only [Matrix.det_apply', beta, sc, Matrix.of_apply]
      fun_prop
    · have h1 : beta hH (N := N) (fun e => match e with
          | .WV _ _ _ a y => if a = rowOf hH y then 1 else 0
          | _ => 0) b i = 1 := by
        ext x y
        simp [beta, sc, rowOf_eq_iff, Matrix.one_apply]
      show (beta hH (N := N) _ b i).det ≠ 0
      rw [h1, Matrix.det_one]
      exact one_ne_zero
  have htop : HyperLatent.Generically fun θ : Wts N => (topD hO θ).det ≠ 0 := by
    refine generically_ne_zero (G := fun θ : Wts N => (topD hO θ).det) ?_
      (x₀ := fun e => match e with
        | .D a o => if a = Fin.castLE hO o then 1 else 0
        | _ => 0) ?_
    · simp only [Matrix.det_apply', topD, Matrix.of_apply]
      fun_prop
    · have h1 : topD hO (N := N) (fun e => match e with
          | .D a o => if a = Fin.castLE hO o then 1 else 0
          | _ => 0) = 1 := by
        ext x y
        simp [topD, Matrix.one_apply]
      show (topD hO (N := N) _).det ≠ 0
      rw [h1, Matrix.det_one]
      exact one_ne_zero
  have hall := ((HyperLatent.Generically.all fun b => HyperLatent.Generically.all fun z =>
    HyperLatent.Generically.all fun l => HyperLatent.Generically.all fun j =>
      hone (.m b z l .scale j)).and
    (HyperLatent.Generically.all fun b => HyperLatent.Generically.all fun z =>
      HyperLatent.Generically.all fun l => HyperLatent.Generically.all fun j =>
        hent (.m b z l .gate j))).and
    (((HyperLatent.Generically.all fun j => hone (.mScale j)).and
      (HyperLatent.Generically.all fun b => HyperLatent.Generically.all fun j =>
        hent (.gQ b .image (j, 0)))).and
      ((HyperLatent.Generically.all fun b => HyperLatent.Generically.all fun i => hbeta b i).and
        htop))
  exact hall.mono fun θ h => ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩

/-! ### One operation at a time -/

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

/-- Dividing the columns of a matrix by numbers divides the entries of the row `v M`. -/
private theorem vecMul_div_col {m n : Type*} [Fintype m] (v : m → ℝ) (M : m → n → ℝ) (s : n → ℝ) :
    (v ᵥ* Matrix.of fun i j => M i j / s j) = (v ᵥ* Matrix.of M) / s := by
  funext j
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.div_apply, Finset.sum_div,
    mul_div_assoc]

/-- Multiplying the columns of a matrix by numbers multiplies the entries of the row `v M`. -/
private theorem vecMul_mul_col {m n : Type*} [Fintype m] (v : m → ℝ) (M : m → n → ℝ) (s : n → ℝ) :
    (v ᵥ* Matrix.of fun i j => M i j * s j) = (v ᵥ* Matrix.of M) * s := by
  funext j
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.mul_apply, Finset.sum_mul, mul_assoc]

/-- A scale `s` and a shift `c` of a row move into the matrix and the bias that read it. -/
private theorem vecMul_scale_shift {m n : Type*} [Fintype m] (v s c : m → ℝ) (W : m → n → ℝ)
    (β : n → ℝ) :
    ((v ᵥ* Matrix.of fun a x => s a * W a x) + fun x => β x + ∑ a, c a * W a x)
      = ((v * s + c) ᵥ* Matrix.of W) + β := by
  funext x
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.mul_apply, add_mul,
    Finset.sum_add_distrib, mul_assoc]
  ring

/-- The attention weights of a token add up to `1`. -/
private theorem sum_softmaxRow {Q : Type*} [Fintype Q] (sees : Q → Prop) [DecidablePred sees]
    (z : Q → ℝ) (h : ∃ q, sees q) : ∑ q, softmaxRow sees z q = 1 := by
  -- the denominator is positive, as one of its terms is
  have h1 : 0 < ∑ q, if sees q then Real.exp (z q) else 0 := by
    obtain ⟨q, hq⟩ := h
    refine Finset.sum_pos' (fun q _ => ?_) ⟨q, Finset.mem_univ q, ?_⟩
    · split_ifs
      · exact (Real.exp_pos _).le
      · exact le_rfl
    · rw [ite_eq_left hq]
      exact Real.exp_pos _
  have h2 : ∀ q, softmaxRow sees z q = (if sees q then Real.exp (z q) else 0)
      / ∑ q', if sees q' then Real.exp (z q') else 0 := fun q => by
    unfold softmaxRow
    split_ifs
    · rfl
    · exact (zero_div _).symm
  simp only [h2, ← Finset.sum_div]
  exact div_self h1.ne'

/-- A number on every rotation plane moves from the query to the key without a change of the
score. -/
private theorem score_planes {p : Type*} [Fintype p] [DecidableEq p] (ψ : p → ℝ)
    (u w : p × Fin 2 → ℝ) {δ : p → ℝ} (hδ : ∀ j, δ j ≠ 0) :
    ((fun x => u x / δ x.1) ᵥ* rotPlanes ψ) ⬝ᵥ (fun x => w x * δ x.1)
      = (u ᵥ* rotPlanes ψ) ⬝ᵥ w := by
  simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  -- the rotation has no entries between different planes
  by_cases h : x.1 = y.1
  · have h1 := hδ y.1
    rw [h]
    field_simp
  · simp [rotPlanes, h]

/-! ### The steps (1) to (7) keep the function -/

section Red

variable (hH : 0 < N.H) (hO : N.dOut ≤ N.d) (l : Fin N.d) {θ : Wts N}

/-- The row that a layer reads with the original weights, if it reads `v` with the reduced ones. -/
private noncomputable def back (θ : Wts N) (b : Fin N.B) (z : Stream) (k : Layer)
    (v : Fin N.d → ℝ) : Fin N.d → ℝ := v * sc θ b z k + sh θ b z k

/-- The rows that the layers read: a scale and a shift are missing with the reduced weights. -/
private theorem reads_red (hθ : Good hH hO θ) (b : Fin N.B) (z : Stream) (k : Layer) (t : ℝ)
    (h : Fin N.d → ℝ) :
    back θ b z k (reads (red hH hO l θ) b z k t h) = reads θ b z k t h := by
  have h1 : mod (red hH hO l θ) b z k .scale t
      = (φ θ t ᵥ* Matrix.of fun i j => θ (.M b z k .scale i j)) / sc θ b z k + fun _ => 0 := by
    rw [← vecMul_div_col]
    rfl
  have h2 : mod (red hH hO l θ) b z k .shift t
      = (φ θ t ᵥ* Matrix.of fun i j => θ (.M b z k .shift i j)) / sc θ b z k + fun _ => 0 := by
    rw [← vecMul_div_col]
    rfl
  unfold back reads
  rw [h1, h2]
  funext j
  have h3 := hθ.sc_ne b z k j
  simp only [mod, sh, Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.one_apply]
  field_simp
  simp only [sc]
  ring

/-- The gates are divided by their constants. -/
private theorem gate_red (hθ : Good hH hO θ) (b : Fin N.B) (z : Stream) (k : Layer) (t : ℝ) :
    mod (red hH hO l θ) b z k .gate t = mod θ b z k .gate t / gt θ b z k := by
  have h1 : mod (red hH hO l θ) b z k .gate t
      = (φ θ t ᵥ* Matrix.of fun i j => θ (.M b z k .gate i j)) / gt θ b z k + fun _ => 1 := by
    rw [← vecMul_div_col]
    rfl
  rw [h1]
  funext j
  have h3 := hθ.gt_ne b z k j
  simp only [mod, Pi.add_apply, Pi.div_apply, add_div]
  congr 1
  exact (div_self h3).symm

/-- The queries are divided by a number on every plane. -/
private theorem query_red (b : Fin N.B) (z : Stream) (i : Fin N.H) (v : Fin N.d → ℝ) :
    query (red hH hO l θ) b z i v
      = fun x => query θ b z i (back θ b z .attention v) x / θ (.gQ b .image (x.1, 0)) := by
  have h1 : ((v ᵥ* Matrix.of fun a x => red hH hO l θ (.WQ b z i a x))
        + fun x => red hH hO l θ (.bQ b z i x))
      = (back θ b z .attention v ᵥ* Matrix.of fun a x => θ (.WQ b z i a x))
        + fun x => θ (.bQ b z i x) :=
    vecMul_scale_shift v _ _ (fun a x => θ (.WQ b z i a x)) (fun x => θ (.bQ b z i x))
  unfold query
  rw [h1]
  funext x
  exact (mul_div_assoc _ _ _).symm

/-- The keys are multiplied by the same number. -/
private theorem key_red (b : Fin N.B) (z : Stream) (i : Fin N.H) (v : Fin N.d → ℝ) :
    key (red hH hO l θ) b z i v
      = fun x => key θ b z i (back θ b z .attention v) x * θ (.gQ b .image (x.1, 0)) := by
  have h1 : ((v ᵥ* Matrix.of fun a x => red hH hO l θ (.WK b z i a x))
        + fun x => red hH hO l θ (.bK b z i x))
      = (back θ b z .attention v ᵥ* Matrix.of fun a x => θ (.WK b z i a x))
        + fun x => θ (.bK b z i x) :=
    vecMul_scale_shift v _ _ (fun a x => θ (.WK b z i a x)) (fun x => θ (.bK b z i x))
  unfold key
  rw [h1]
  funext x
  exact (mul_assoc _ _ _).symm

/-- The values lose the bias of the image stream and are multiplied by `β_i⁻¹`. -/
private theorem value_red (b : Fin N.B) (z : Stream) (i : Fin N.H) (v : Fin N.d → ℝ) :
    value (red hH hO l θ) b z i v
      = (value θ b z i (back θ b z .attention v) - biasV θ b .image i) ᵥ* (beta hH θ b i)⁻¹ := by
  have h1 : ((v ᵥ* Matrix.of fun a x => sc θ b z .attention a * θ (.WV b z i a x)) + biasV θ b z i)
      = value θ b z i (back θ b z .attention v) :=
    vecMul_scale_shift v _ _ (fun a x => θ (.WV b z i a x)) (fun x => θ (.bV b z i x))
  rw [← h1, add_sub_assoc, Matrix.add_vecMul, Matrix.vecMul_vecMul]
  rfl

/-- **The attention layers** are divided by the constants of the gates. -/
private theorem attention_red (hθ : Good hH hO θ) (Λ : Layout) (b : Fin N.B)
    (v : Λ.Token → Fin N.d → ℝ) (r : Λ.Token) :
    attention (red hH hO l θ) Λ b v r
      = attention θ Λ b (fun q => back θ b (Λ.stream q) .attention (v q)) r
        * gt θ b (Λ.stream r) .attention := by
  unfold attention
  simp only [query_red, key_red, value_red]
  -- the scores stay the same
  simp only [score_planes _ _ _ (δ := fun j => θ (.gQ b .image (j, 0))) (hθ.gQ_ne b)]
  -- one head: `β_i⁻¹ β_i = 1`, and the attention weights add up to `1`
  have h1 : ∀ (i : Fin N.H) (π : Λ.Token → ℝ) (u : Λ.Token → Fin N.p × Fin 2 → ℝ), ∑ q, π q = 1 →
      (∑ q, π q • ((u q - biasV θ b .image i) ᵥ* (beta hH θ b i)⁻¹))
          ᵥ* (Matrix.of fun x a => red hH hO l θ (.WO b (Λ.stream r) i x a))
        = (((∑ q, π q • u q) - biasV θ b .image i)
            ᵥ* Matrix.of fun x a => θ (.WO b (Λ.stream r) i x a))
          * gt θ b (Λ.stream r) .attention := by
    intro i π u hπ
    have h2 : (∑ q, π q • ((u q - biasV θ b .image i) ᵥ* (beta hH θ b i)⁻¹))
        = ((∑ q, π q • u q) - biasV θ b .image i) ᵥ* (beta hH θ b i)⁻¹ := by
      simp only [← Matrix.smul_vecMul, ← Matrix.sum_vecMul, smul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_smul, hπ, one_smul]
    rw [h2, ← vecMul_mul_col]
    show (_ ᵥ* (beta hH θ b i)⁻¹) ᵥ* (beta hH θ b i * Matrix.of fun x a =>
      θ (.WO b (Λ.stream r) i x a) * gt θ b (Λ.stream r) .attention a) = _
    rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hθ.beta_det b i)), Matrix.one_mul]
  rw [Finset.sum_congr rfl fun i _ => h1 i _ _ (sum_softmaxRow _ _ (Λ.exists_sees r))]
  simp only [Matrix.sub_vecMul]
  -- the bias of the values comes back in the bias of the output
  funext a
  simp only [red, Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib, add_mul, Finset.sum_mul]
  ring

/-- **The GELU layers** are divided by the constants of the gates. -/
private theorem mlp_red (b : Fin N.B) (z : Stream) (v : Fin N.d → ℝ) :
    mlp (red hH hO l θ) b z v = mlp θ b z (back θ b z .mlp v) * gt θ b z .mlp := by
  have h1 : (fun j => (v ⬝ᵥ fun a => red hH hO l θ (.read b z a j)) + red hH hO l θ (.bRead b z j))
      = fun j => (back θ b z .mlp v ⬝ᵥ fun a => θ (.read b z a j)) + θ (.bRead b z j) :=
    vecMul_scale_shift v _ _ (fun a x => θ (.read b z a x)) (fun x => θ (.bRead b z x))
  unfold mlp
  simp only [congrFun h1]
  rw [add_mul, ← vecMul_mul_col]
  rfl

/-- The rows of the tokens before the first block change by a multiple of `𝟏`. -/
private theorem embed_red (y : Input N) (r : y.Λ.Token) :
    embed (red hH hO l θ) y r = embed θ y r + fun _ => -embed θ y r l := by
  cases r with
  | inl q =>
    -- the gain merges into `T`
    have h1 : ((Skips.rmsRow N.εt (y.c q) * fun a => red hH hO l θ (.gain a))
          ᵥ* Matrix.of fun a j => red hH hO l θ (.T a j))
        = (Skips.rmsRow N.εt (y.c q) * fun a => θ (.gain a)) ᵥ*
            Matrix.of fun a j => θ (.T a j) - θ (.T a l) := by
      funext j
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.mul_apply, red]
      exact Finset.sum_congr rfl fun a _ => by ring
    simp only [embed]
    rw [h1, vecMul_sub_col _ (fun a j => θ (.T a j)) l]
    funext j
    simp only [red, Pi.add_apply]
    ring
  | inr q =>
    simp only [embed]
    funext j
    simp only [red, Pi.add_apply, vecMul_sub_col _ (fun a j => θ (.E a j)) l]
    ring

/-- One layer with its skip connection: the constant of the gate cancels. -/
private theorem gate_cancel (hθ : Good hH hO θ) (b : Fin N.B) (z : Stream) (k : Layer) (t : ℝ)
    (u : Fin N.d → ℝ) :
    u * gt θ b z k * mod (red hH hO l θ) b z k .gate t = u * mod θ b z k .gate t := by
  rw [gate_red hH hO l hθ]
  funext j
  have h3 := hθ.gt_ne b z k j
  simp only [Pi.mul_apply, Pi.div_apply]
  field_simp

/-- **The hidden states** change by a multiple of `𝟏` that does not depend on the block. -/
private theorem hidden_red (hθ : Good hH hO θ) (y : Input N) : ∃ c : y.Λ.Token → ℝ,
    ∀ (b : ℕ) (hb : b ≤ N.B) (r : y.Λ.Token),
      hidden (red hH hO l θ) y b hb r = hidden θ y b hb r + fun _ => c r := by
  have : Nonempty (Fin N.d) := ⟨l⟩
  refine ⟨fun r => -embed θ y r l, fun b => ?_⟩
  induction b with
  | zero => exact fun hb r => embed_red hH hO l y r
  | succ b ih =>
    intro hb r
    -- the attention layer reads rows without their means, so its step keeps the multiple of `𝟏`
    have h1 : ∀ r, stepAttention (red hH hO l θ) y.Λ y.t ⟨b, hb⟩
          (hidden (red hH hO l θ) y b (Nat.le_of_succ_le hb)) r
        = stepAttention θ y.Λ y.t ⟨b, hb⟩ (hidden θ y b (Nat.le_of_succ_le hb)) r
          + fun _ => -embed θ y r l := by
      intro r
      simp only [stepAttention, attention_red hH hO l hθ, reads_red hH hO l hθ,
        gate_cancel hH hO l hθ, ih]
      simp only [reads, lnRow_add_const]
      exact add_right_comm _ _ _
    -- and so does the step of the GELU layer
    simp only [hidden, stepMlp, mlp_red, reads_red hH hO l hθ, gate_cancel hH hO l hθ, h1]
    simp only [reads, lnRow_add_const]
    exact add_right_comm _ _ _

/-- The shift of the readout enters only through its product with `D`, which stays the same. -/
private theorem lastShift_red (hθ : Good hH hO θ) (u : Fin N.d → ℝ) :
    (u ᵥ* Matrix.of fun i j => red hH hO l θ (.MShift i j))
        ᵥ* (Matrix.of fun a o => red hH hO l θ (.D a o))
      = (u ᵥ* Matrix.of fun i j => θ (.MShift i j)) ᵥ* Matrix.of fun a o => θ (.D a o) := by
  rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
  congr 1
  -- the matrix `X = M_shift D D_1⁻¹` in the first `d_out` columns, times the reduced `D`
  have h1 : (Matrix.of fun i j => red hH hO l θ (.MShift i j))
        * (Matrix.of fun a o => red hH hO l θ (.D a o))
      = ((Matrix.of fun i a => θ (.MShift i a)) * (Matrix.of fun a o => θ (.D a o))
          * (topD hO θ)⁻¹) * topD hO θ := by
    ext i o
    rw [Matrix.mul_apply, Matrix.mul_apply]
    -- only the first `d_out` columns enter the sum
    refine (Finset.sum_of_injOn (Fin.castLE hO) (Fin.castLE_injective hO).injOn (by simp)
      (fun j _ hj => ?_) fun k _ => ?_).symm
    · have h2 : ¬ (j : ℕ) < N.dOut := fun h => hj ⟨⟨j, h⟩, by simp, rfl⟩
      simp [red, h2]
    · simp [red, topD]
  rw [h1, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hθ.topD_det),
    Matrix.mul_one]

/-- **The steps (1) to (7) keep the function.** -/
private theorem eval_red (hθ : Good hH hO θ) (y : Input N) :
    eval (red hH hO l θ) y = eval θ y := by
  have : Nonempty (Fin N.d) := ⟨l⟩
  obtain ⟨c, hc⟩ := hidden_red hH hO l hθ y
  -- the scale and the shift without their constants
  have h1 : ((φ θ y.t ᵥ* Matrix.of fun i j => red hH hO l θ (.MScale i j))
        + fun j => red hH hO l θ (.mScale j))
      = (φ θ y.t ᵥ* Matrix.of fun i j => θ (.MScale i j)) / (fun j => 1 + θ (.mScale j)) := by
    rw [← vecMul_div_col]
    exact add_zero _
  have h2 : ((φ θ y.t ᵥ* Matrix.of fun i j => red hH hO l θ (.MShift i j))
        + fun j => red hH hO l θ (.mShift j))
      = φ θ y.t ᵥ* Matrix.of fun i j => red hH hO l θ (.MShift i j) := add_zero _
  have h3 : ∀ v : Fin N.d → ℝ, ((v ᵥ* Matrix.of fun a o => red hH hO l θ (.D a o))
        + fun o => red hH hO l θ (.bD o))
      = ((v * (fun j => 1 + θ (.mScale j)) + fun j => θ (.mShift j))
        ᵥ* Matrix.of fun a o => θ (.D a o)) + fun o => θ (.bD o) := fun v =>
    vecMul_scale_shift v _ _ (fun a o => θ (.D a o)) (fun o => θ (.bD o))
  unfold eval
  rw [hc, lnRow_add_const, show φ (red hH hO l θ) y.t = φ θ y.t from rfl, h1, h2, Matrix.add_vecMul,
    lastShift_red hH hO l hθ, add_right_comm, h3, add_right_comm, ← Matrix.add_vecMul]
  -- the two rows that the readout reads are equal
  congr 2
  funext j
  have h4 := hθ.mScale_ne j
  simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, Pi.one_apply]
  field_simp
  ring

end Red

/-! ### Step (8) keeps the function -/

/-- The unused weights: those of the last block that only enter the hidden states of the text tokens
after the last attention layer. -/
private def Unused : Entry N → Prop
  | .WQ b z _ _ _ | .bQ b z _ _ | .gQ b z _ | .WO b z _ _ _ | .bO b z _ | .read b z _ _
  | .bRead b z _ | .write b z _ _ | .bWrite b z _ => z = .text ∧ (b : ℕ) + 1 = N.B
  | .M b z l k _ _ => z = .text ∧ (b : ℕ) + 1 = N.B ∧ (l = .mlp ∨ k = .gate)
  | _ => False

open Classical in
/-- The weights with zeros in the place of the unused ones. -/
private noncomputable def drop (θ : Wts N) : Wts N := fun e => if Unused e then 0 else θ e

/-- The timestep pathway stays the same. -/
private theorem φ_drop (θ : Wts N) (t : ℝ) : φ (drop θ) t = φ θ t := by
  simp only [φ, drop, Unused, ↓reduceIte]

/-- What the attention layers read stays the same. -/
private theorem reads_drop (θ : Wts N) (b : Fin N.B) (z : Stream) (t : ℝ) (h : Fin N.d → ℝ) :
    reads (drop θ) b z .attention t h = reads θ b z .attention t h := by
  simp [reads, mod, φ_drop, drop, Unused]

/-- The attention layer stays the same at a token that is an image token or not in the last
block. -/
private theorem stepAttention_drop (θ : Wts N) (Λ : Layout) (t : ℝ) (b : Fin N.B)
    (h : Λ.Token → Fin N.d → ℝ) (r : Λ.Token) (hr : Λ.stream r ≠ .text ∨ (b : ℕ) + 1 ≠ N.B) :
    stepAttention (drop θ) Λ t b h r = stepAttention θ Λ t b h r := by
  have h1 : ¬ (Λ.stream r = .text ∧ (b : ℕ) + 1 = N.B) := fun h => hr.elim (· h.1) (· h.2)
  simp only [stepAttention, reads_drop]
  simp only [attention, query, key, value, mod, φ_drop, drop, Unused, or_true, and_true, h1,
    ↓reduceIte]

/-- The GELU layer stays the same at a token that is an image token or not in the last block. -/
private theorem stepMlp_drop (θ : Wts N) (Λ : Layout) (t : ℝ) (b : Fin N.B)
    {h h' : Λ.Token → Fin N.d → ℝ} (r : Λ.Token) (hr : Λ.stream r ≠ .text ∨ (b : ℕ) + 1 ≠ N.B)
    (hh : h' r = h r) :
    stepMlp (drop θ) Λ t b h' r = stepMlp θ Λ t b h r := by
  have h1 : ¬ (Λ.stream r = .text ∧ (b : ℕ) + 1 = N.B) := fun h => hr.elim (· h.1) (· h.2)
  simp only [stepMlp, mlp, reads, mod, φ_drop, drop, Unused, true_or, and_true, h1,
    ↓reduceIte, hh]

/-- The hidden states before the last block stay the same. -/
private theorem hidden_drop (θ : Wts N) (y : Input N) (b : ℕ) (hb : b ≤ N.B) (hb' : b ≠ N.B) :
    hidden (drop θ) y b hb = hidden θ y b hb := by
  induction b with
  | zero =>
    funext r
    cases r <;> simp only [hidden, embed, drop, Unused, ↓reduceIte]
  | succ b ih =>
    funext r
    refine stepMlp_drop θ y.Λ y.t ⟨b, hb⟩ r (.inr hb') ?_
    rw [ih (Nat.le_of_succ_le hb) (Nat.ne_of_lt hb)]
    exact stepAttention_drop θ y.Λ y.t ⟨b, hb⟩ _ r (.inr hb')

/-- The hidden states of the image tokens after the last block stay the same. -/
private theorem hidden_drop_image (θ : Wts N) (y : Input N) (b : ℕ) (hb : b ≤ N.B)
    (q : Fin y.Λ.nI) : hidden (drop θ) y b hb (.inr q) = hidden θ y b hb (.inr q) := by
  cases b with
  | zero => simp only [hidden, embed, drop, Unused, ↓reduceIte]
  | succ b =>
    have hq : y.Λ.stream (.inr q) ≠ .text := by simp [Layout.stream]
    refine stepMlp_drop θ y.Λ y.t ⟨b, hb⟩ _ (.inl hq) ?_
    rw [hidden_drop θ y b (Nat.le_of_succ_le hb) (Nat.ne_of_lt hb)]
    exact stepAttention_drop θ y.Λ y.t ⟨b, hb⟩ _ _ (.inl hq)

/-- **Step (8) keeps the function.** -/
private theorem eval_drop (θ : Wts N) (y : Input N) : eval (drop θ) y = eval θ y := by
  simp only [eval, hidden_drop_image, φ_drop, drop, Unused, ↓reduceIte]

/-! ### The entries of the reduced weights -/

/-- The unused weights become `0`. -/
private theorem fixed_of_unused {e : Entry N} (he : Unused e) : fixed e = some 0 := by
  cases e with
  | WQ b z i a x => obtain ⟨rfl, h⟩ := he; simp [fixed, h]
  | bQ b z i x => obtain ⟨rfl, h⟩ := he; simp [fixed, h]
  | gQ b z x => obtain ⟨rfl, h⟩ := he; simp [fixed, h]
  | WO b z i x a => obtain ⟨rfl, h⟩ := he; simp [fixed, h]
  | bO b z a => obtain ⟨rfl, h⟩ := he; simp [fixed, h]
  | read b z a j => obtain ⟨rfl, h⟩ := he; simp [fixed, h]
  | bRead b z j => obtain ⟨rfl, h⟩ := he; simp [fixed, h]
  | write b z j a => obtain ⟨rfl, h⟩ := he; simp [fixed, h]
  | bWrite b z a => obtain ⟨rfl, h⟩ := he; simp [fixed, h]
  | M b z l k i j =>
    obtain ⟨rfl, h, h'⟩ := he
    cases l <;> cases k <;> simp_all [fixed]
  | _ => exact he.elim

/-- The other entries have their values after the steps (1) to (7). -/
private theorem red_fixed (hH : 0 < N.H) (hO : N.dOut ≤ N.d) {l : Fin N.d}
    (hl : (l : ℕ) + 1 = N.d) {θ : Wts N} (hθ : Good hH hO θ) (e : Entry N) (v : ℝ)
    (he : ¬ Unused e) (h : fixed e = some v) : red hH hO l θ e = v := by
  cases e with
  | E a j =>
    simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain rfl : j = l := Fin.ext (by omega)
    simp [red, ← h.2]
  | bE j =>
    simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain rfl : j = l := Fin.ext (by omega)
    simp [red, ← h.2]
  | gain a => simpa [fixed, red] using h
  | T a j =>
    simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain rfl : j = l := Fin.ext (by omega)
    simp [red, ← h.2]
  | bT j =>
    simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain rfl : j = l := Fin.ext (by omega)
    simp [red, ← h.2]
  | WQ b z i a x => cases z <;> simp_all [fixed, Unused]
  | bQ b z i x => cases z <;> simp_all [fixed, Unused]
  | WO b z i x a => cases z <;> simp_all [fixed, Unused]
  | bO b z a => cases z <;> simp_all [fixed, Unused]
  | read b z a j => cases z <;> simp_all [fixed, Unused]
  | bRead b z j => cases z <;> simp_all [fixed, Unused]
  | write b z j a => cases z <;> simp_all [fixed, Unused]
  | bWrite b z a => cases z <;> simp_all [fixed, Unused]
  | M b z l k i j => cases z <;> cases l <;> cases k <;> simp_all [fixed, Unused]
  | gQ b z x =>
    cases z with
    | text => simp_all [fixed, Unused]
    | image =>
      simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨j, c⟩ := x
      obtain ⟨rfl, rfl⟩ := h
      exact div_self (hθ.gQ_ne b j)
  | bV b z i x =>
    cases z with
    | text => simp [fixed] at h
    | image =>
      -- the bias minus itself
      simp only [fixed, Option.some.injEq] at h
      simp [red, ← h]
  | WV b z i a x =>
    cases z with
    | text => simp [fixed] at h
    | image =>
      simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨ha, rfl⟩ := h
      -- the row `a` is a row of `β_i`, and `β_i β_i⁻¹ = 1`
      obtain ⟨y, rfl⟩ : ∃ y, rowOf hH y = a :=
        ⟨(⟨(a : ℕ) / 2, by omega⟩, ⟨(a : ℕ) % 2, by omega⟩),
          Fin.ext (by simp only [rowOf]; omega)⟩
      have h4 : red hH hO l θ (.WV b .image i (rowOf hH y) x)
          = (beta hH θ b i * (beta hH θ b i)⁻¹) y x := rfl
      rw [h4, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hθ.beta_det b i)), Matrix.one_apply]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro rfl
        rfl
      · intro h
        simp only [rowOf] at h
        ext <;> omega
  | m b z l k j => cases k <;> simpa [fixed, red] using h
  | mShift j => simpa [fixed, red] using h
  | mScale j => simpa [fixed, red] using h
  | MShift i j =>
    simp only [fixed, Option.ite_none_right_eq_some, Option.some.injEq] at h
    simp [red, ← h.2, Nat.not_lt.2 h.1]
  | _ => simp [fixed] at h

set_option linter.unusedVariables false in
/-- **The reduction of Qwen-Image.** Below Theorem 6: "The maps of Appendix C fix exactly so many
parameters without changing the function", `167,389,122` at the released sizes. This holds at any
sizes, for all numbers of tokens, with any positions and any mask, at all timesteps. -/
theorem ae_exists_reduced (hB : 0 < N.B) (hH : 0 < N.H) (hp : 0 < N.p) (hO : N.dOut ≤ N.d)
    (μ : Measure (Wts N)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : Wts N, (∀ e v, fixed e = some v → θ' e = v) ∧ ∀ y, eval θ' y = eval θ y := by
  have hd : 0 < N.d := Nat.mul_pos hH (Nat.mul_pos two_pos hp)
  -- the last column
  let l : Fin N.d := ⟨N.d - 1, by omega⟩
  filter_upwards [(generically_good hH hO).ae μ] with θ hθ
  refine ⟨drop (red hH hO l θ), fun e v h => ?_, fun y =>
    (eval_drop _ y).trans (eval_red hH hO l hθ y)⟩
  by_cases he : Unused e
  · rw [fixed_of_unused he, Option.some.injEq] at h
    exact (ite_eq_left he).trans h
  · exact (ite_eq_right he).trans (red_fixed hH hO (Nat.sub_add_cancel hd) hθ e v he h)

/-! ### The numbers of the entries -/

/-- A sum over the two streams. -/
private theorem sum_stream (f : Stream → ℕ) : ∑ z, f z = f .image + f .text := by
  show ∑ z ∈ {Stream.image, Stream.text}, f z = _
  rw [Finset.sum_pair (by decide)]

/-- A sum over the two layers. -/
private theorem sum_layer (f : Layer → ℕ) : ∑ k, f k = f .attention + f .mlp := by
  show ∑ k ∈ {Layer.attention, Layer.mlp}, f k = _
  rw [Finset.sum_pair (by decide)]

/-- A sum over the three roles. -/
private theorem sum_role (f : Role → ℕ) : ∑ k, f k = f .shift + f .scale + f .gate := by
  show ∑ k ∈ {Role.shift, Role.scale, Role.gate}, f k = _
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

set_option synthInstance.maxSize 1000 in
/-- A sum over all entries is a sum for every kind of entries. -/
private theorem sum_entry (f : Entry N → ℕ) :
    ∑ e, f e = (∑ a, ∑ j, f (.E a j)) + ((∑ j, f (.bE j)) + ((∑ a, f (.gain a))
      + ((∑ a, ∑ j, f (.T a j)) + ((∑ j, f (.bT j))
      + ((∑ b, ∑ z, ∑ i, ∑ a, ∑ j, ∑ c, f (.WQ b z i a (j, c)))
      + ((∑ b, ∑ z, ∑ i, ∑ j, ∑ c, f (.bQ b z i (j, c)))
      + ((∑ b, ∑ z, ∑ i, ∑ a, ∑ j, ∑ c, f (.WK b z i a (j, c)))
      + ((∑ b, ∑ z, ∑ i, ∑ j, ∑ c, f (.bK b z i (j, c)))
      + ((∑ b, ∑ z, ∑ i, ∑ a, ∑ j, ∑ c, f (.WV b z i a (j, c)))
      + ((∑ b, ∑ z, ∑ i, ∑ j, ∑ c, f (.bV b z i (j, c)))
      + ((∑ b, ∑ z, ∑ i, ∑ j, ∑ c, ∑ a, f (.WO b z i (j, c) a))
      + ((∑ b, ∑ z, ∑ a, f (.bO b z a))
      + ((∑ b, ∑ z, ∑ j, ∑ c, f (.gQ b z (j, c))) + ((∑ b, ∑ z, ∑ j, ∑ c, f (.gK b z (j, c)))
      + ((∑ b, ∑ z, ∑ a, ∑ j, f (.read b z a j)) + ((∑ b, ∑ z, ∑ j, f (.bRead b z j))
      + ((∑ b, ∑ z, ∑ j, ∑ a, f (.write b z j a)) + ((∑ b, ∑ z, ∑ a, f (.bWrite b z a))
      + (((∑ r, ∑ j, f (.A (.inl r) j)) + ∑ r, ∑ j, f (.A (.inr r) j)) + ((∑ j, f (.bA j))
      + ((∑ i, ∑ j, f (.B i j)) + ((∑ j, f (.bB j))
      + ((∑ b, ∑ z, ∑ l, ∑ k, ∑ i, ∑ j, f (.M b z l k i j))
      + ((∑ b, ∑ z, ∑ l, ∑ k, ∑ j, f (.m b z l k j))
      + ((∑ i, ∑ j, f (.MShift i j)) + ((∑ j, f (.mShift j))
      + ((∑ i, ∑ j, f (.MScale i j)) + ((∑ j, f (.mScale j))
      + ((∑ a, ∑ o, f (.D a o)) + ∑ o, f (.bD o)))))))))))))))))))))))))))))) := by
  rw [← Equiv.sum_comp (proxy_equiv% (Entry N))]
  simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  rfl

/-- One index is the last one. -/
private theorem sum_last {n : ℕ} (hn : 0 < n) :
    ∑ j : Fin n, (if (j : ℕ) + 1 = n then 1 else 0) = 1 := by
  rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
  · exact ite_eq_left (by simp only; omega)
  · intro j _ hj
    exact ite_eq_right fun h => hj (Fin.ext (by simp only; omega))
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

/-- There are `n - m` indices from `m` on. -/
private theorem sum_ge {n m : ℕ} :
    ∑ j : Fin n, (if m ≤ (j : ℕ) then 1 else 0) = n - m := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if m ≤ j then 1 else 0) n, ← Finset.card_filter]
  have h1 : (Finset.range n).filter (fun j => m ≤ j) = Finset.Ico m n := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h1, Nat.card_Ico]

/-- `1` for an entry that is fixed, and `0` for a free entry. -/
private def one (v : Option ℝ) : ℕ := if v.isSome then 1 else 0

/-- `one` for a value that depends on a condition. -/
private theorem one_ite (P : Prop) [Decidable P] (v w : Option ℝ) :
    one (if P then v else w) = if P then one v else one w := apply_ite one P v w

/-- **The number of parameters.** -/
theorem card_entry (N : Sizes) : Fintype.card (Entry N) = params N := by
  rw [Fintype.card_eq_sum_ones, sum_entry]
  simp only [sum_stream, sum_layer, sum_role]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, params]
  unfold Sizes.d
  ring

set_option linter.unusedVariables false in
/-- **The number of the fixed entries.** -/
theorem card_fixed (hB : 0 < N.B) (hH : 0 < N.H) (hp : 0 < N.p) (hO : N.dOut ≤ N.d) :
    (Finset.univ.filter fun e : Entry N => (fixed e).isSome).card = redundant N := by
  have hd : 0 < N.d := Nat.mul_pos hH (Nat.mul_pos two_pos hp)
  have hle : 2 * N.p ≤ N.d := Nat.le_mul_of_pos_left _ hH
  have h1 : ∀ v : ℝ, one (some v) = 1 := fun _ => rfl
  have h2 : one none = 0 := rfl
  -- the number is a sum of ones over the fixed entries, and this is a sum for every kind of entries
  rw [Finset.card_filter]
  show ∑ e : Entry N, one (fixed e) = _
  rw [sum_entry]
  -- insert the definition of `fixed`
  simp only [sum_stream, sum_layer, sum_role]
  simp only [fixed]
  simp only [one_ite, h1, h2]
  -- the sums over the last block, the last column, the first rows and the first coordinate
  simp only [Fin.sum_univ_two, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, sum_last hd, sum_last hB, ← Finset.mul_sum, sum_lt hle, sum_ge,
    Finset.sum_add_distrib, ite_true, Fin.isValue, one_ne_zero, ite_false, redundant, mul_one,
    add_zero, zero_add]
  -- both sides are polynomials in the sizes, and in `d - d_out`
  generalize N.d - N.dOut = m
  unfold Sizes.d
  ring

/-- The released sizes of Qwen-Image: `60` blocks, `24` heads of width `128`, `12288` hidden units,
`d_text = 3584`, `d_in = d_out = 64`, and `128` frequencies. (The other fields do not enter the
counts.) -/
noncomputable def released : Sizes where
  B := 60
  H := 24
  p := 64
  hid := 12288
  text := 3584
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

theorem params_released : params released = 20430401088 := by
  norm_num [params, Sizes.d, released]

theorem redundant_released : redundant released = 167389122 := by
  norm_num [redundant, Sizes.d, released]

end Diffusion.QwenImage
