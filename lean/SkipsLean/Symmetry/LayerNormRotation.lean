import SkipsLean.Network.LayerNorm

/-!
# LayerNorm with gains and biases: one rotation of the stream; two remarks

Paper (extended abstract): Appendix B, the paragraph on Wang and Wang: "That paper allows LayerNorm
before each layer, with gains and biases. There the same holds for every orthogonal `Q` with `1ᵀ Q
= 1ᵀ`, where `1` is the column of ones. The embedding, the writes and their biases are multiplied
by `Q` on the right, […] and a read `W` with the bias `b` that follows a LayerNorm with the gain
`γ` and the bias `β` becomes `W' = diag(γ)⁻¹ Qᵀ diag(γ) W`, `b' = b + β (W - W')`."
`layerNorm_rotation_read` is the identity at one read, `evalLN_rotation` the statement for the
whole network, with identity skips or without skips.

Appendix C.2, the paragraph on lightning attention: "the rescaling `(A, V) ↦ (λ A, V/λ)` […] leaves
the layer unchanged, with or without a skip, and it moves the virtual weights", for a layer `h ↦ h
A hᵀ h V` that is linear in its attention matrix `A` and in its value matrix `V`:
`lightning_rescaling`.

Appendix B, "LayerNorm and trained models" and "Networks whose normalization is removed": the
numbers for the ViT-B: `vit_counts`.
-/

namespace Skips

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T d m dIn dOut : Type*} {L : ℕ} [Fintype d] [DecidableEq d] [Fintype dIn]

omit [Fintype dIn] in
/-- An orthogonal matrix that fixes the row of ones commutes with the centering matrix. -/
private theorem mul_centering_comm_lnr {Q : Matrix d d ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup d ℝ) (h1 : (fun _ => (1 : ℝ)) ᵥ* Q = fun _ => 1) :
    Q * centering d = centering d * Q := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff d ℝ).1 hQ
  -- `Q` fixes the column of ones as well: `Q 1 = Q Qᵀ 1 = 1`
  have h2 : Q *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by
    have e : Qᵀ *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := by rw [Matrix.mulVec_transpose, h1]
    calc Q *ᵥ (fun _ => (1 : ℝ)) = Q *ᵥ (Qᵀ *ᵥ fun _ => (1 : ℝ)) := by rw [e]
      _ = fun _ => 1 := by rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
  -- so `Q J = J = J Q` for the matrix `J` of ones
  have hl : Q * (Matrix.of fun _ _ => (1 : ℝ) : Matrix d d ℝ) = Matrix.of fun _ _ => 1 := by
    ext i j
    exact congrFun h2 i
  have hr : (Matrix.of fun _ _ => (1 : ℝ) : Matrix d d ℝ) * Q = Matrix.of fun _ _ => 1 := by
    ext i j
    exact congrFun h1 j
  rw [centering, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hl, hr,
    Matrix.mul_one, Matrix.one_mul]

omit [DecidableEq d] [Fintype dIn] in
/-- A matrix whose rows are all `v`, times `M`, has all rows `v M`. -/
private theorem of_const_mul_lnr (v : d → ℝ) (M : Matrix d m ℝ) :
    (Matrix.of fun (_ : T) => v) * M = Matrix.of fun _ => v ᵥ* M := by
  ext t j
  rfl

/-- **One read after a LayerNorm:** with an orthogonal `Q` that fixes the row of ones, a gain `γ`
without zero entries and `W' = diag(γ)⁻¹ Qᵀ diag(γ) W`, `b' = b + β (W - W')`, the read of `h Q` is
the read of `h`. -/
theorem layerNorm_rotation_read (ε : ℝ) {γ : d → ℝ} (hγ : ∀ i, γ i ≠ 0) (β : d → ℝ)
    {Q : Matrix d d ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup d ℝ) (h1 : (fun _ => (1 : ℝ)) ᵥ* Q = fun _ => 1)
    (W : Matrix d m ℝ) (b : m → ℝ) (h : Matrix T d ℝ) :
    let W' := Matrix.diagonal (fun i => (γ i)⁻¹) * Qᵀ * Matrix.diagonal γ * W
    layerNorm ε γ β (h * Q) * W' + Matrix.of (fun _ => b + β ᵥ* (W - W'))
      = layerNorm ε γ β h * W + Matrix.of fun _ => b := by
  intro W'
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff d ℝ).1 hQ
  have hγγ : Matrix.diagonal γ * Matrix.diagonal (fun i => (γ i)⁻¹) = (1 : Matrix d d ℝ) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg _ (funext fun i => mul_inv_cancel₀ (hγ i))
  -- `N(h Q Z) = N(h Z) Q`
  have hN : rmsNorm ε (h * Q * centering d) = rmsNorm ε (h * centering d) * Q := by
    rw [Matrix.mul_assoc, mul_centering_comm_lnr hQ h1, ← Matrix.mul_assoc,
      rmsNorm_mul_orthogonal ε hQ]
  -- `Q diag(γ) W' = diag(γ) W`: `diag(γ)` and `Q` cancel
  have hW : Q * (Matrix.diagonal γ * W') = Matrix.diagonal γ * W := by
    show Q * (Matrix.diagonal γ
      * (Matrix.diagonal (fun i => (γ i)⁻¹) * Qᵀ * Matrix.diagonal γ * W)) = _
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc Q, hγγ, Matrix.mul_one, hQQ, Matrix.one_mul]
  unfold layerNorm
  rw [hN, Matrix.add_mul, Matrix.add_mul, of_const_mul_lnr, of_const_mul_lnr, Matrix.mul_assoc,
    Matrix.mul_assoc, hW, Matrix.mul_assoc, add_assoc, add_assoc]
  congr 1
  -- the biases: `β W' + b + β (W - W') = β W + b`
  ext t j
  rw [Matrix.vecMul_sub]
  show (β ᵥ* W') j + (b j + ((β ᵥ* W) j - (β ᵥ* W') j)) = (β ᵥ* W) j + b j
  ring

/-- The weights of a pre-LayerNorm network after the rotation `Q` of the stream. -/
noncomputable def Params.rotateLN {A : Arch T d L} (θ : Params A dIn dOut) (γ : Fin (L + 1) → d → ℝ)
    (Q : Matrix d d ℝ) : Params A dIn dOut where
  E := θ.E * Q
  read ℓ := Matrix.diagonal (fun i => (γ ℓ.castSucc i)⁻¹) * Qᵀ * Matrix.diagonal (γ ℓ.castSucc)
    * θ.read ℓ
  write ℓ := θ.write ℓ * Q
  D := Matrix.diagonal (fun i => (γ (Fin.last L) i)⁻¹) * Qᵀ * Matrix.diagonal (γ (Fin.last L)) * θ.D

/-- The biases after the rotation. -/
noncomputable def Biases.rotateLN {A : Arch T d L} (b : Biases A dOut) (θ : Params A dIn dOut)
    (γ β : Fin (L + 1) → d → ℝ) (Q : Matrix d d ℝ) : Biases A dOut where
  E := b.E ᵥ* Q
  read ℓ := b.read ℓ + β ℓ.castSucc ᵥ* (θ.read ℓ - (θ.rotateLN γ Q).read ℓ)
  write ℓ := b.write ℓ ᵥ* Q
  D := b.D + β (Fin.last L) ᵥ* (θ.D - (θ.rotateLN γ Q).D)

omit [DecidableEq d] in
/-- One step of the stream: a rotation of the write, of its bias and of the skipped state. -/
private theorem step_rotation_lnr {w : Type*} [Fintype w] {Q S : Matrix d d ℝ}
    (hS : S * Q = Q * S) (h : Matrix T d ℝ) (F : Matrix T w ℝ) (W : Matrix w d ℝ) (c : d → ℝ) :
    h * Q * S + (F * (W * Q) + Matrix.of fun _ => c ᵥ* Q)
      = (h * S + (F * W + Matrix.of fun _ => c)) * Q := by
  rw [Matrix.add_mul, Matrix.add_mul, of_const_mul_lnr, Matrix.mul_assoc h, ← hS,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- The hidden states of the rotated network are `h_ℓ Q`. -/
private theorem hiddenLN_rotation_lnr (A : Arch T d L) (ε : ℝ) (S : Fin L → Matrix d d ℝ)
    {Q : Matrix d d ℝ} (hS : ∀ ℓ, S ℓ * Q = Q * S ℓ) (hQ : Q ∈ Matrix.orthogonalGroup d ℝ)
    (h1 : (fun _ => (1 : ℝ)) ᵥ* Q = fun _ => 1) (θ : Params A dIn dOut) (b : Biases A dOut)
    {γ : Fin (L + 1) → d → ℝ} (hγ : ∀ ℓ i, γ ℓ i ≠ 0) (β : Fin (L + 1) → d → ℝ)
    (x : Matrix T dIn ℝ) (k : Fin (L + 1)) :
    hiddenLN A ε S (θ.rotateLN γ Q) (b.rotateLN θ γ β Q) γ β x k
      = hiddenLN A ε S θ b γ β x k * Q := by
  induction k using Fin.induction with
  | zero =>
    -- `x (E Q) + 1 (b_E Q) = (x E + 1 b_E) Q`
    show x * (θ.E * Q) + Matrix.of (fun _ => b.E ᵥ* Q)
      = (x * θ.E + Matrix.of fun _ => b.E) * Q
    rw [Matrix.add_mul, of_const_mul_lnr, Matrix.mul_assoc]
  | succ ℓ ih =>
    -- the block sees the same read, by the identity at one read
    have e : ∀ (θ' : Params A dIn dOut) (b' : Biases A dOut),
        hiddenLN A ε S θ' b' γ β x ℓ.succ = hiddenLN A ε S θ' b' γ β x ℓ.castSucc * S ℓ
          + (A.f ℓ (layerNorm ε (γ ℓ.castSucc) (β ℓ.castSucc)
              (hiddenLN A ε S θ' b' γ β x ℓ.castSucc) * θ'.read ℓ
              + Matrix.of fun _ => b'.read ℓ) * θ'.write ℓ + Matrix.of fun _ => b'.write ℓ) :=
      fun θ' b' => by simp [hiddenLN]
    have hr := layerNorm_rotation_read ε (hγ ℓ.castSucc) (β ℓ.castSucc) hQ h1 (θ.read ℓ)
      (b.read ℓ) (hiddenLN A ε S θ b γ β x ℓ.castSucc)
    have hr' : layerNorm ε (γ ℓ.castSucc) (β ℓ.castSucc)
          (hiddenLN A ε S θ b γ β x ℓ.castSucc * Q) * (θ.rotateLN γ Q).read ℓ
          + Matrix.of (fun _ => (b.rotateLN θ γ β Q).read ℓ)
        = layerNorm ε (γ ℓ.castSucc) (β ℓ.castSucc) (hiddenLN A ε S θ b γ β x ℓ.castSucc)
          * θ.read ℓ + Matrix.of fun _ => b.read ℓ := hr
    rw [e, e, ih, hr']
    exact step_rotation_lnr (hS ℓ) _ _ (θ.write ℓ) (b.write ℓ)

/-- **The whole network:** the rotation is a symmetry of every pre-LayerNorm network whose skips
commute with `Q`, with the gains and the biases of the LayerNorms unchanged. Identity skips and no
skips commute with every `Q`. -/
theorem evalLN_rotation (A : Arch T d L) (ε : ℝ) (S : Fin L → Matrix d d ℝ) {Q : Matrix d d ℝ}
    (hS : ∀ ℓ, S ℓ * Q = Q * S ℓ) (hQ : Q ∈ Matrix.orthogonalGroup d ℝ)
    (h1 : (fun _ => (1 : ℝ)) ᵥ* Q = fun _ => 1) (θ : Params A dIn dOut) (b : Biases A dOut)
    {γ : Fin (L + 1) → d → ℝ} (hγ : ∀ ℓ i, γ ℓ i ≠ 0) (β : Fin (L + 1) → d → ℝ)
    (x : Matrix T dIn ℝ) :
    evalLN A ε S (θ.rotateLN γ Q) (b.rotateLN θ γ β Q) γ β x = evalLN A ε S θ b γ β x := by
  unfold evalLN
  rw [hiddenLN_rotation_lnr A ε S hS hQ h1 θ b hγ β x]
  -- the readout is a read as well
  exact layerNorm_rotation_read ε (hγ (Fin.last L)) (β (Fin.last L)) hQ h1 θ.D b.D _

omit [DecidableEq d] in
/-- **Lightning attention:** the rescaling leaves the layer `h ↦ h A hᵀ h V`, and the layer with a
skip, unchanged, and it moves `(A, V)` if `A` is not zero. -/
theorem lightning_rescaling [Fintype T] (A V : Matrix d d ℝ) {c : ℝ} (hc : c ≠ 0) :
    (∀ h : Matrix T d ℝ, h * (c • A) * hᵀ * h * (c⁻¹ • V) = h * A * hᵀ * h * V ∧
      h + h * (c • A) * hᵀ * h * (c⁻¹ • V) = h + h * A * hᵀ * h * V) ∧
      (c ≠ 1 → A ≠ 0 → (c • A, c⁻¹ • V) ≠ (A, V)) := by
  -- the factors `c` and `c⁻¹` cancel
  have e : ∀ h : Matrix T d ℝ, h * (c • A) * hᵀ * h * (c⁻¹ • V) = h * A * hᵀ * h * V := by
    intro h
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨fun h => ⟨e h, by rw [e h]⟩, fun hc1 hA h => ?_⟩
  -- `c A = A` with `A ≠ 0` gives `c = 1`
  have h2 : c • A = A := congrArg Prod.fst h
  have h3 : (c - 1) • A = 0 := by rw [sub_smul, one_smul, h2, sub_self]
  exact (smul_eq_zero.1 h3).elim (fun h4 => hc1 (sub_eq_zero.1 h4)) hA

/-- **The counts for the ViT-B:** `d_model = 768` with LayerNorm, so `767` in the place of
`d_model`; `25` hidden states; `144` heads of width `64`. The skipless network has `25 · 767 · 766
/ 2 = 7,344,025` redundant parameters at the hidden states, `8.5` percent of `86.6` million,
`1,179,648` in the heads and `8,523,673` in all, `9.8` percent; without normalization `25 · 767² =
14,707,225`, `17.0` percent. The residual network has `293,761`, with the heads `1,473,409`, `1.7`
percent, and `588,289` without normalization. A percentage is rounded to one decimal. -/
theorem vit_counts :
    25 * (767 * 766 / 2) = 7344025 ∧ 144 * (2 * 64 ^ 2) = 1179648 ∧ 7344025 + 1179648 = 8523673 ∧
      25 * 767 ^ 2 = 14707225 ∧ 767 * 766 / 2 = 293761 ∧ 293761 + 1179648 = 1473409 ∧
      767 ^ 2 = 588289 ∧ |(7344025 : ℝ) / 86600000 * 100 - 8.5| ≤ 0.05 ∧
      |(8523673 : ℝ) / 86600000 * 100 - 9.8| ≤ 0.05 ∧
      |(14707225 : ℝ) / 86600000 * 100 - 17.0| ≤ 0.05 ∧
      |(1473409 : ℝ) / 86600000 * 100 - 1.7| ≤ 0.05 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

end Skips
