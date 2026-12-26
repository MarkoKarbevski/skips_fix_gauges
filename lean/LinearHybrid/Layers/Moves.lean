import LinearHybrid.Layers.Delta
import LinearHybrid.Layers.Mamba2
import LinearHybrid.Layers.Mamba3Symmetries
import LinearHybrid.Layers.Softmax

/-!
# The maps of Proposition 2

Paper, **Proposition 2** (Symmetries and exact reduction of the layers): "The following maps leave a
layer unchanged, for all numbers `λ ≠ 0` and all invertible matrices `Y` and `M`.

* (i) For every channel of a short convolution, with its column `w` of `W_Q`, `W_K` or `W_V` and its
  taps `κ`: `w ↦ λ w`, `κ ↦ κ/λ`.
* (ii) For every output gain `γ_j`, with the rows `ω` of `W_O` that it multiplies: `γ_j ↦ λ γ_j`, `ω
  ↦ ω/λ`. In Mamba-3 without output normalization, the same with a column of `W_V` in the place of
  `γ_j`.
* (iii) For every product `W↓ W↑` of rank `r`: `W↓ ↦ W↓ Y`, `W↑ ↦ Y⁻¹ W↑`.
* (iv) In Mamba-3 […]: `(γ^K, b^K) ↦ (γ^K M, b^K M)`, `(γ^Q, b^Q) ↦ λ (γ^Q M⁻¹, b^Q M⁻¹)`, `δ ↦ λ
  δ`, `W_V ↦ W_V/λ`, where `M` is diagonal, with equal entries at the two channels of a rotated
  pair.
* (v) In Kimi K3, where a head has `α_t = exp(-5 σ(a (v_t W↓ W↑ + b)))` with the sigmoid `σ`, a
  number `a > 0` and biases `b`, for `λ > 0`: `a ↦ λ a`, `b ↦ b/λ`, `W↑ ↦ W↑/λ` in the columns of
  the head."

Appendix A adds the maps of softmax attention with an output gate: the rescalings of the columns of
`W_V` against the rows of `W_O`, and `(γ^K, γ^Q) ↦ (γ^K M, γ^Q M⁻¹)` with a diagonal `M` as in (iv).

Here all numbers `λ` of one kind are applied at once, one for every channel, gain or head.

* (i) `deltaCore_scaleChannels`, `mamba2Core_scaleChannels`.
* (ii) `gated_scaleGains`, `gatedNorm_scaleGains`, and `mamba3_scaleValues` for Mamba-3 without
  output normalization.
* (iii) `Forget.perChannel_changeFactors`, `Forget.bounded_changeFactors`,
  `Gate.lowRank_changeFactors`; `deltaCore_congr_forget` says that a memory only sees the values of
  its forget gates.
* (iv) `mamba3Core_scaleGains`.
* (v) `Forget.bounded_scale`, for all numbers `λ ≠ 0`.
* Softmax attention with an output gate: `softmaxCore_scaleGains`, `gatedSoftmax_scaleValues`.

These theorems are about any gate and any function of the output gates, so they also hold for
variants of the layers.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

/-! ### Mamba-3 and the change of basis of its memory -/

section Mamba3Memory

variable {n : ℕ} {K V : Type*} [Fintype K] [DecidableEq K]

/-- **Mamba-3 also writes a part of the previous value,** `A_t (a_t k_{t-1}ᵀ u_{t-1})` with a number
`a_t` (Appendix B.1): "If `K` commutes with `𝓡_t`, the new key `k_{t-1} K^{-⊤}` multiplies this term
by `K⁻¹` from the left. So the memory becomes `K⁻¹ S_t` there as well, and the outputs stay the
same." The transition is any `A_t` that commutes with `K`. -/
theorem readout_changeOfBasis_mamba3 {G : Matrix K K ℝ} (hG : IsUnit G.det)
    {A : Fin n → Matrix K K ℝ} (hA : ∀ t, G * A t = A t * G) (a b : Fin n → ℝ)
    (q k : Fin n → K → ℝ) (u : Fin n → V → ℝ) (t : Fin n) :
    (q t ᵥ* G) ᵥ* memory A (fun s =>
        a s • (A s * previousWrite (fun r => k r ᵥ* (G⁻¹)ᵀ) u s)
          + b s • vecMulVec (k s ᵥ* (G⁻¹)ᵀ) (u s)) (t + 1)
      = q t ᵥ* memory A (fun s =>
        a s • (A s * previousWrite k u s) + b s • vecMulVec (k s) (u s)) (t + 1) := by
  -- the inverse commutes with the transitions as well
  have hA' : ∀ s, A s * G⁻¹ = G⁻¹ * A s := fun s => by
    have h1 : G⁻¹ * (G * A s) * G⁻¹ = G⁻¹ * (A s * G) * G⁻¹ := by rw [hA]
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hG, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG, Matrix.mul_one] at h1
  have h2 : (fun s => a s • (A s * previousWrite (fun r => k r ᵥ* (G⁻¹)ᵀ) u s)
      + b s • vecMulVec (k s ᵥ* (G⁻¹)ᵀ) (u s))
        = fun s => G⁻¹ * (a s • (A s * previousWrite k u s) + b s • vecMulVec (k s) (u s)) := by
    funext s
    have h3 : previousWrite (fun r => k r ᵥ* (G⁻¹)ᵀ) u s = G⁻¹ * previousWrite k u s := by
      unfold previousWrite
      split_ifs with h
      · rw [Matrix.mul_zero]
      · exact (congrArg (vecMulVec · _) (newKey_eq G _)).trans (mul_vecMulVec _ _ _).symm
    rw [h3, newKey_eq, ← mul_vecMulVec, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA']
  rw [h2, memory_changeOfBasis_writes hG (A := A) fun s _ => by
    rw [hA, Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG, Matrix.mul_one], vecMul_vecMul,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG, Matrix.one_mul]

end Mamba3Memory

/-! ### (i) The channels of the convolutions -/

/-- The columns of the channels multiplied by the numbers `a`; the other columns stay. -/
def scaleCols {ι C X : Type*} (a : C → ℝ) (W : Matrix ι (C ⊕ X) ℝ) : Matrix ι (C ⊕ X) ℝ :=
  Matrix.of fun i => Sum.elim (fun ch => a ch * W i (.inl ch)) fun x => W i (.inr x)

/-- The taps of the channels divided by the numbers `a`. -/
noncomputable def divTaps {c : ℕ} {C : Type*} (a : C → ℝ) (κ : Matrix (Fin c) C ℝ) :
    Matrix (Fin c) C ℝ := Matrix.of fun i ch => κ i ch / a ch

/-- The products with a row. -/
theorem mul_scaleCols {ι d C X : Type*} [Fintype d] (a : C → ℝ) (v : Matrix ι d ℝ)
    (W : Matrix d (C ⊕ X) ℝ) : v * scaleCols a W = scaleCols a (v * W) := by
  ext i x
  rcases x with ch | x
  · show ∑ k, v i k * (a ch * W k (.inl ch)) = a ch * ∑ k, v i k * W k (.inl ch)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  · rfl

/-- **The convolution does not change:** it "depends on `w` and `κ` only through the products of `w`
with a tap". -/
theorem conv_scaleCols {n c : ℕ} {C X : Type*} {a : C → ℝ} (ha : ∀ ch, a ch ≠ 0)
    (κ : Matrix (Fin c) C ℝ) (Z : Matrix (Fin n) (C ⊕ X) ℝ) :
    conv (divTaps a κ) (Matrix.of fun s ch => scaleCols a Z s (.inl ch))
      = conv κ (Matrix.of fun s ch => Z s (.inl ch)) := by
  ext t ch
  simp only [conv, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · show κ i ch / a ch * (a ch * Z ⟨t - i, (Nat.sub_le _ _).trans_lt t.2⟩ (.inl ch))
      = κ i ch * Z ⟨t - i, (Nat.sub_le _ _).trans_lt t.2⟩ (.inl ch)
    rw [← mul_assoc, div_mul_cancel₀ _ (ha ch)]
  · rfl

section Channels

variable {n c : ℕ} {G H K V d : Type} [Fintype G] [Fintype H] [Fintype K] [Fintype V] [Fintype d]
  [DecidableEq K] [DecidableEq V] {grp : H → G}

/-- **What the memory of Gated DeltaNet and Kimi Delta Attention sees** of the products `Z = v W`
and of the other parameters: the arguments of the channels after the convolutions, those of the
write gates, and the forget gates. -/
theorem deltaCore_p_congr {εq εk : G → ℝ} {F : Forget H K}
    {Z Z' : Matrix (Fin n) (Chan G H K V ⊕ H ⊕ F.C) ℝ} {κ κ' : Matrix (Fin c) (Chan G H K V) ℝ}
    {e e' : F.E}
    (h1 : conv κ' (Matrix.of fun s ch => Z' s (.inl ch))
      = conv κ (Matrix.of fun s ch => Z s (.inl ch)))
    (h2 : ∀ s h, Z' s (.inr (.inl h)) = Z s (.inr (.inl h)))
    (h3 : ∀ s, F.α (fun a => Z' s (.inr (.inr a))) e' = F.α (fun a => Z s (.inr (.inr a))) e) :
    (deltaCore n c V grp εq εk F).p Z' (κ', e') = (deltaCore n c V grp εq εk F).p Z (κ, e) := by
  ext t hj
  simp only [deltaCore, Matrix.of_apply, h1, h2, h3]

/-- **What the memory of Mamba-2 sees** of the products `Z = v W` and of the other parameters. -/
theorem mamba2Core_p_congr {Z Z' : Matrix (Fin n) (Chan G H K V ⊕ H) ℝ}
    {κ κ' : Matrix (Fin c) (Chan G H K V) ℝ}
    {e : (Chan G H K V → ℝ) × (H → ℝ) × (H → ℝ) × (H → ℝ)}
    (h1 : conv κ' (Matrix.of fun s ch => Z' s (.inl ch))
      = conv κ (Matrix.of fun s ch => Z s (.inl ch)))
    (h2 : ∀ s h, Z' s (.inr h) = Z s (.inr h)) :
    (mamba2Core n c K V grp).p Z' (κ', e) = (mamba2Core n c K V grp).p Z (κ, e) := by
  ext t hj
  simp only [mamba2Core, Matrix.of_apply, h1, h2]

/-- **Proposition 2 (i) for Gated DeltaNet and Kimi Delta Attention.** -/
theorem deltaCore_scaleChannels {εq εk : G → ℝ} {F : Forget H K} {a : Chan G H K V → ℝ}
    (ha : ∀ ch, a ch ≠ 0) (θ : (deltaCore n c V grp εq εk F).Wt d) (v : Matrix (Fin n) d ℝ) :
    (deltaCore n c V grp εq εk F).val (scaleCols a θ.1, (divTaps a θ.2.1, θ.2.2)) v
      = (deltaCore n c V grp εq εk F).val θ v := by
  have h1 := congrArg (fun Z => (deltaCore n c V grp εq εk F).p Z (divTaps a θ.2.1, θ.2.2))
    (mul_scaleCols a v θ.1)
  exact h1.trans (deltaCore_p_congr (conv_scaleCols ha _ _) (fun _ _ => rfl) fun _ => rfl)

/-- **Proposition 2 (i) for Mamba-2.** -/
theorem mamba2Core_scaleChannels {a : Chan G H K V → ℝ} (ha : ∀ ch, a ch ≠ 0)
    (θ : (mamba2Core n c K V grp).Wt d) (v : Matrix (Fin n) d ℝ) :
    (mamba2Core n c K V grp).val (scaleCols a θ.1, (divTaps a θ.2.1, θ.2.2)) v
      = (mamba2Core n c K V grp).val θ v := by
  have h1 := congrArg (fun Z => (mamba2Core n c K V grp).p Z (divTaps a θ.2.1, θ.2.2))
    (mul_scaleCols a v θ.1)
  exact h1.trans (mamba2Core_p_congr (conv_scaleCols ha _ _) fun _ _ => rfl)

end Channels

/-! ### (ii) The output gains -/

section Gains

variable {T J B Γ d : Type} [Fintype J]

/-- If the numbers that a layer writes are multiplied by `a` and the rows of its write are divided
by `a`, its output does not change. -/
theorem mul_scaled {a : J → ℝ} (ha : ∀ j, a j ≠ 0) {f f' : Matrix T J ℝ}
    (hf : ∀ t j, f' t j = a j * f t j) (W : Matrix J d ℝ) :
    f' * (Matrix.of fun j k => W j k / a j) = f * W := by
  ext t k
  refine Finset.sum_congr rfl fun j _ => ?_
  show f' t j * (W j k / a j) = f t j * W j k
  rw [hf]
  have := ha j
  field_simp

variable [Fintype Γ] [Fintype d] [DecidableEq B]

/-- **Proposition 2 (ii)** for a layer with a normalization before the output gates (Gated DeltaNet,
Kimi Delta Attention, and Mamba-3 with output normalization). The gain `i` is multiplied by `a i`,
and the rows of the write that belong to it are divided by `a i`. -/
theorem gated_scaleGains (K : Core T J) (G : Gate J) (act : Act) (grp : J → B) (ε : B → ℝ)
    (gi : J → Γ) {a : Γ → ℝ} (ha : ∀ i, a i ≠ 0)
    (q : (gated (d := d) (K.normed grp ε gi) G act).Wt) (v : Matrix T d ℝ) :
    (gated (K.normed grp ε gi) G act).out
        (((q.1.1.1, (q.1.1.2.1, fun i => a i * q.1.1.2.2 i)), q.1.2),
          Matrix.of fun j k => q.2 j k / a (gi j)) v
      = (gated (K.normed grp ε gi) G act).out q v := by
  refine mul_scaled (fun j => ha (gi j)) (fun t j => ?_) q.2
  show act.fn _ * (a (gi j) * q.1.1.2.2 (gi j) * _) = a (gi j) * (act.fn _ * (q.1.1.2.2 (gi j) * _))
  ring

/-- **Proposition 2 (ii)** for a layer with a normalization after the output gates (Mamba-2). -/
theorem gatedNorm_scaleGains (K : Core T J) (G : Gate J) (act : Act) (grp : J → B) (ε : B → ℝ)
    {a : J → ℝ} (ha : ∀ j, a j ≠ 0) (q : (gatedNorm (d := d) K G act grp ε).Wt) (v : Matrix T d ℝ) :
    (gatedNorm K G act grp ε).out ((q.1.1, fun j => a j * q.1.2 j),
        Matrix.of fun j k => q.2 j k / a j) v
      = (gatedNorm K G act grp ε).out q v := by
  refine mul_scaled ha (fun t j => ?_) q.2
  show a j * q.1.2 j * _ = a j * (q.1.2 j * _)
  ring

end Gains

/-! ### (iii) The products of rank `r` -/

section Factors

variable {r : ℕ} {H K J d : Type} [Fintype H] [Fintype K] [Fintype J] [Fintype d]

/-- The product `W↓ W↑` does not change. -/
private theorem vecMul_changeFactors {ι : Type} {Y Y' : Matrix (Fin r) (Fin r) ℝ} (hY : Y * Y' = 1)
    (x : d → ℝ) (Wd : Matrix d (Fin r) ℝ) (Wu : Matrix (Fin r) ι ℝ) :
    (x ᵥ* (Wd * Y)) ᵥ* (Y' * Wu) = (x ᵥ* Wd) ᵥ* Wu := by
  rw [vecMul_vecMul, vecMul_vecMul, Matrix.mul_assoc, ← Matrix.mul_assoc Y, hY, Matrix.one_mul]

/-- **Proposition 2 (iii) for the forget gates of Kimi Linear.** The matrix `Y'` is the inverse of
`Y`. -/
theorem Forget.perChannel_changeFactors {Y Y' : Matrix (Fin r) (Fin r) ℝ} (hY : Y * Y' = 1)
    (Wd : Matrix d (Fin r) ℝ) (a : H → ℝ) (b : H × K → ℝ) (Wu : Matrix (Fin r) (H × K) ℝ)
    (x : d → ℝ) :
    (Forget.perChannel r H K).val (Wd * Y, (a, b, Y' * Wu)) x
      = (Forget.perChannel r H K).val (Wd, (a, b, Wu)) x := by
  funext h l
  show Real.exp (-(a h * softplus (((x ᵥ* (Wd * Y)) ᵥ* (Y' * Wu)) (h, l) + b (h, l)))) = _
  rw [vecMul_changeFactors hY]
  rfl

/-- **Proposition 2 (iii) for the forget gates of Kimi K3.** -/
theorem Forget.bounded_changeFactors {Y Y' : Matrix (Fin r) (Fin r) ℝ} (hY : Y * Y' = 1)
    (Wd : Matrix d (Fin r) ℝ) (a : H → ℝ) (b : H × K → ℝ) (Wu : Matrix (Fin r) (H × K) ℝ)
    (x : d → ℝ) :
    (Forget.bounded r H K).val (Wd * Y, (a, b, Y' * Wu)) x
      = (Forget.bounded r H K).val (Wd, (a, b, Wu)) x := by
  funext h l
  show Real.exp (-(5 * Real.sigmoid (a h * (((x ᵥ* (Wd * Y)) ᵥ* (Y' * Wu)) (h, l) + b (h, l))))) = _
  rw [vecMul_changeFactors hY]
  rfl

/-- **Proposition 2 (v),** the other map of Kimi K3: for every head the number `a` is multiplied by
`μ`, and the biases and the columns of `W↑` of this head are divided by `μ`. -/
theorem Forget.bounded_scale {μ : H → ℝ} (hμ : ∀ h, μ h ≠ 0) (Wd : Matrix d (Fin r) ℝ) (a : H → ℝ)
    (b : H × K → ℝ) (Wu : Matrix (Fin r) (H × K) ℝ) (x : d → ℝ) :
    (Forget.bounded r H K).val (Wd, (fun h => μ h * a h, fun hl => b hl / μ hl.1,
        Matrix.of fun i hl => Wu i hl / μ hl.1)) x
      = (Forget.bounded r H K).val (Wd, (a, b, Wu)) x := by
  funext h l
  have h1 : ((x ᵥ* Wd) ᵥ* (Matrix.of fun i hl => Wu i hl / μ hl.1 : Matrix (Fin r) (H × K) ℝ))
      (h, l) = ((x ᵥ* Wd) ᵥ* Wu) (h, l) / μ h := by
    rw [vecMul, vecMul, dotProduct, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  have h2 : ∀ y : ℝ, μ h * a h * (y / μ h + b (h, l) / μ h) = a h * (y + b (h, l)) := fun y => by
    have := hμ h
    field_simp
  show Real.exp (-(5 * Real.sigmoid (μ h * a h * (((x ᵥ* Wd) ᵥ* (Matrix.of fun i hl =>
    Wu i hl / μ hl.1 : Matrix (Fin r) (H × K) ℝ)) (h, l) + b (h, l) / μ h)))) = _
  rw [h1, h2]
  rfl

omit [Fintype d] in
/-- **Proposition 2 (iii) for the output gates of Kimi Linear.** -/
theorem Gate.lowRank_changeFactors {Y Y' : Matrix (Fin r) (Fin r) ℝ} (hY : Y * Y' = 1)
    (Wd : Matrix d (Fin r) ℝ) (Wu : Matrix (Fin r) J ℝ) :
    (Gate.lowRank r J).col ((Wd * Y : Matrix d (Fin r) ℝ), (Y' * Wu : Matrix (Fin r) J ℝ))
      = (Gate.lowRank r J).col (Wd, Wu) := by
  show Wd * Y * (Y' * Wu) = Wd * Wu
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Y, hY, Matrix.one_mul]

/-- **A memory only sees the values of its forget gates.** So every map that keeps them, such as
(iii), leaves Gated DeltaNet and Kimi Delta Attention unchanged. -/
theorem deltaCore_congr_forget {n c : ℕ} {G V : Type} [Fintype G] [Fintype V] [DecidableEq K]
    [DecidableEq V] {grp : H → G} {εq εk : G → ℝ} {F : Forget H K}
    {W W' : Matrix d (Chan G H K V ⊕ H ⊕ F.C) ℝ} (κ : Matrix (Fin c) (Chan G H K V) ℝ) {e e' : F.E}
    (hW : ∀ i ch, W' i (.inl ch) = W i (.inl ch))
    (hβ : ∀ i h, W' i (.inr (.inl h)) = W i (.inr (.inl h)))
    (hF : ∀ x, F.val (Matrix.of fun i a => W' i (.inr (.inr a)), e') x
      = F.val (Matrix.of fun i a => W i (.inr (.inr a)), e) x) (v : Matrix (Fin n) d ℝ) :
    (deltaCore n c V grp εq εk F).val (W', (κ, e')) v
      = (deltaCore n c V grp εq εk F).val (W, (κ, e)) v := by
  refine deltaCore_p_congr (Z := v * W) (Z' := v * W') (congrArg _ (Matrix.ext fun s ch => ?_))
    (fun s h => ?_) fun s => hF (v s)
  · exact Finset.sum_congr rfl fun i _ => congrArg (v s i * ·) (hW i ch)
  · exact Finset.sum_congr rfl fun i _ => congrArg (v s i * ·) (hβ i h)

end Factors

/-! ### (iv) The gains and biases of Mamba-3 -/

section Mamba3

variable {n : ℕ} {H R U V d : Type} [Fintype H] [Fintype R] [Fintype U] [Fintype V] [Fintype d]
  [DecidableEq H] [DecidableEq R] [DecidableEq U] [DecidableEq V] {εq εk : ℝ}

/-- **Proposition 2 (iv).** The gains and biases of the keys are multiplied by the numbers `a`, the
entries of `M`, which are equal at the two channels of a rotated pair. Those of the queries are
multiplied by `c / a`, the numbers `δ` by `c`, and the values are divided by `c`, the number `λ` of
the paper. -/
theorem mamba3Core_scaleGains {a : RotChan R U → ℝ} (ha0 : ∀ l, a l ≠ 0)
    (ha : ∀ m, a (.inl (m, 0)) = a (.inl (m, 1))) {c : ℝ} (hc : c ≠ 0)
    (θ : (mamba3Core n H R U V εq εk).Wt d) (v : Matrix (Fin n) d ℝ) :
    (mamba3Core n H R U V εq εk).val (scaleV (fun _ _ => c⁻¹) θ.1, scaleE a c θ.2) v
      = (mamba3Core n H R U V εq εk).val θ v := by
  have h1 := congrArg (fun Z => (mamba3Core n H R U V εq εk).p Z (scaleE a c θ.2))
    (mul_scaleV v (fun _ _ => c⁻¹) θ.1)
  refine h1.trans (Matrix.ext fun t hj => ?_)
  refine (mamba3Core_p_scaled ha0 ha t hj.1 hj.2).trans ?_
  rw [mul_inv_cancel₀ hc, one_mul]
  rfl

/-- **Proposition 2 (ii) for Mamba-3 without output normalization:** the columns of `W_V` are
multiplied by the numbers `b`, and the rows of the write that belong to them are divided by `b`. -/
theorem mamba3_scaleValues (G : Gate (H × V)) (act : Act) {b : H → V → ℝ} (hb : ∀ h j, b h j ≠ 0)
    (q : (gated (d := d) (mamba3Core n H R U V εq εk) G act).Wt) (v : Matrix (Fin n) d ℝ) :
    (gated (mamba3Core n H R U V εq εk) G act).out (((scaleV b q.1.1.1, q.1.1.2), q.1.2),
        Matrix.of fun hj k => q.2 hj k / b hj.1 hj.2) v
      = (gated (mamba3Core n H R U V εq εk) G act).out q v := by
  have h1 : ∀ e : Mamba3Params H R U, scaleE (fun _ => 1) 1 e = e := fun e => by
    refine Prod.ext (funext fun l => ?_) (Prod.ext (funext fun l => ?_) (Prod.ext (funext fun h =>
      funext fun l => ?_) (Prod.ext (funext fun h => funext fun l => ?_) (Prod.ext rfl
        (funext fun h => ?_)))))
    · show 1 * 1⁻¹ * e.1 l = e.1 l
      rw [inv_one, one_mul, one_mul]
    · exact one_mul _
    · show 1 * 1⁻¹ * e.2.2.1 h l = e.2.2.1 h l
      rw [inv_one, one_mul, one_mul]
    · exact one_mul _
    · exact one_mul _
  have h2 : ∀ (Z : Matrix (Fin n) (Mamba3Col H R U V) ℝ) (e : Mamba3Params H R U) (t : Fin n)
      (hj : H × V), (mamba3Core n H R U V εq εk).p (scaleV b Z) e t hj
        = b hj.1 hj.2 * (mamba3Core n H R U V εq εk).p Z e t hj := by
    intro Z e t hj
    have h3 := mamba3Core_p_scaled (n := n) (εq := εq) (εk := εk) (Z := Z) (e := e)
      (a := fun _ => 1) (b := b) (c := 1) (fun _ => one_ne_zero) (fun _ => rfl) t hj.1 hj.2
    rwa [h1, one_mul] at h3
  refine mul_scaled (a := fun hj : H × V => b hj.1 hj.2) (fun hj => hb hj.1 hj.2)
    (fun t hj => ?_) q.2
  have h3 := (congrArg (fun Z => (mamba3Core n H R U V εq εk).p Z q.1.1.2 t hj)
    (mul_scaleV v b q.1.1.1)).trans (h2 (v * q.1.1.1) q.1.1.2 t hj)
  exact (congrArg (act.fn _ * ·) h3).trans (mul_left_comm _ _ _)

end Mamba3

/-! ### Softmax attention with an output gate -/

section GatedSoftmax

variable {n : ℕ} {G H R U V d : Type} [Fintype G] [Fintype H] [Fintype R] [Fintype U] [Fintype V]
  [Fintype d] [DecidableEq G] [DecidableEq H] [DecidableEq R] [DecidableEq U] [DecidableEq V]
  {grp : H → G} {ϑ : R → ℝ} {εq : H → ℝ} {εk : G → ℝ}

omit [DecidableEq G] [DecidableEq H] in
/-- **Softmax attention with an output gate, the gains** (Appendix A): the gains of the keys are
multiplied by the numbers `a`, which are equal at the two channels of a rotated pair, and those of
the queries are divided by them. -/
theorem softmaxCore_scaleGains {a : RotChan R U → ℝ} (ha0 : ∀ l, a l ≠ 0)
    (ha : ∀ m, a (.inl (m, 0)) = a (.inl (m, 1))) (θ : (softmaxCore n R U V grp ϑ εq εk).Wt d)
    (v : Matrix (Fin n) d ℝ) :
    (softmaxCore n R U V grp ϑ εq εk).val
        (θ.1, (fun l => θ.2.1 l / a l, fun l => a l * θ.2.2 l)) v
      = (softmaxCore n R U V grp ϑ εq εk).val θ v := by
  -- the scores do not change, because the rotation keeps the pairs
  have h1 : ∀ (φ : R → ℝ) (x y : RotChan R U → ℝ),
      ((fun l => θ.2.1 l / a l * x l) ᵥ* rot φ) ⬝ᵥ (fun l => a l * θ.2.2 l * y l)
        = ((fun l => θ.2.1 l * x l) ᵥ* rot φ) ⬝ᵥ fun l => θ.2.2 l * y l := by
    intro φ x y
    simp only [dotProduct, vecMul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases h : a l = a l'
    · rw [← h]
      have := ha0 l
      field_simp
    · rw [SoftmaxHead.rot_apply_eq_zero ha φ h]
      ring
  ext t hj
  show ∑ s, causalSoftmax _ t s * _ = ∑ s, causalSoftmax _ t s * _
  simp only [h1]

/-- The columns of `W_V` multiplied by the numbers `b`; the other columns stay. -/
def scaleValues {ι K : Type} (b : G → V → ℝ) (W : Matrix ι (SoftmaxCol G H K V) ℝ) :
    Matrix ι (SoftmaxCol G H K V) ℝ := Matrix.of fun i => fun
  | .q h l => W i (.q h l)
  | .k g l => W i (.k g l)
  | .v g j => b g j * W i (.v g j)

omit [Fintype G] [Fintype H] [Fintype V] [DecidableEq G] [DecidableEq H] [DecidableEq V] in
/-- The products with a row. -/
theorem mul_scaleValues {ι K : Type} (b : G → V → ℝ) (v : Matrix ι d ℝ)
    (W : Matrix d (SoftmaxCol G H K V) ℝ) : v * scaleValues b W = scaleValues b (v * W) := by
  ext i c
  cases c
  case v g j =>
    show ∑ k, v i k * (b g j * W k (.v g j)) = b g j * ∑ k, v i k * W k (.v g j)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  all_goals rfl

omit [DecidableEq G] [DecidableEq H] in
/-- The outputs are multiplied by the same numbers. -/
theorem softmaxCore_scaleValues (b : G → V → ℝ) (θ : (softmaxCore n R U V grp ϑ εq εk).Wt d)
    (v : Matrix (Fin n) d ℝ) (t : Fin n) (hj : H × V) :
    (softmaxCore n R U V grp ϑ εq εk).val (scaleValues b θ.1, θ.2) v t hj
      = b (grp hj.1) hj.2 * (softmaxCore n R U V grp ϑ εq εk).val θ v t hj := by
  have h1 : ∀ Z : Matrix (Fin n) (SoftmaxCol G H (RotChan R U) V) ℝ,
      (softmaxCore n R U V grp ϑ εq εk).p (scaleValues b Z) θ.2 t hj
        = b (grp hj.1) hj.2 * (softmaxCore n R U V grp ϑ εq εk).p Z θ.2 t hj := fun Z => by
    simp only [softmaxCore, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _
  exact (congrArg (fun Z => (softmaxCore n R U V grp ϑ εq εk).p Z θ.2 t hj)
    (mul_scaleValues b v θ.1)).trans (h1 _)

omit [DecidableEq G] [DecidableEq H] in
/-- **Softmax attention with an output gate, the values** (Appendix A): the columns of `W_V` are
multiplied by the numbers `b`, and the rows of `W_O` that belong to them are divided by `b`. -/
theorem gatedSoftmax_scaleValues (Γ : Gate (H × V)) (act : Act) {b : G → V → ℝ}
    (hb : ∀ g j, b g j ≠ 0) (q : (gated (d := d) (softmaxCore n R U V grp ϑ εq εk) Γ act).Wt)
    (v : Matrix (Fin n) d ℝ) :
    (gated (softmaxCore n R U V grp ϑ εq εk) Γ act).out
        (((scaleValues b q.1.1.1, q.1.1.2), q.1.2),
          Matrix.of fun hj k => q.2 hj k / b (grp hj.1) hj.2) v
      = (gated (softmaxCore n R U V grp ϑ εq εk) Γ act).out q v :=
  mul_scaled (a := fun hj : H × V => b (grp hj.1) hj.2) (fun hj => hb _ hj.2) (fun t hj =>
    (congrArg (act.fn _ * ·) (softmaxCore_scaleValues b q.1.1 v t hj)).trans
      (mul_left_comm _ _ _)) q.2

end GatedSoftmax

end LinearHybrid
