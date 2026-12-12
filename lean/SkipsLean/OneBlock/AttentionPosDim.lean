import SkipsLean.OneBlock.AttentionPosGeneric
import SkipsLean.Symmetry.AttentionPosHeads
import SkipsLean.OneBlock.AttentionDim

/-!
# One attention block with a position kernel: the functional dimension

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Theorem 1 (i): "Under the hypotheses of Theorem B.1 for an attention block,
let the block have rotary embeddings with a fixed orthogonal `R`, on sequences of at least three
tokens, causal or not, without biases. Let `s_R = H (d_h² + c_R)`. (i) Without normalization and
with `H d_h ≥ d_model`: for generic parameters the skipless network has functional dimension
`P − 2 d_model² − s_R` and the residual network `P − d_model² − s_R`. Both satisfy the equality
condition, and the skip raises the functional dimension by exactly `d_model²`." Here `c_R` is the
dimension of the commutant `C(R) = {Γ : Γ R = R Γ}`. Its proof, Step 3: "By Step 2 a flat
direction satisfies the hypotheses of Step 1, so it is one of the directions found there, and
these are flat. So the space of flat directions has dimension `2 d_model² + s_R` without the skip
and `d_model² + s_R` with it".

Here, for one block of `Arch.attentionPos sees id H dh K b` (`Network/AttentionPos.lean`), with
any position bias `b`, and a position kernel `K` with the following three properties, for an
invertible `d_h × d_h` matrix `R` and tokens `t`, `s₁`, `s₂`:

* token `t` sees itself, `s₁ ≠ t` and `s₂ ≠ t`;
* `K 0 t s₁ = R` and `K 0 t s₂ = R * R` (rotary embeddings: `s₁` one position and `s₂` two
  positions before `t`);
* every matrix that commutes with `R` commutes with `K 0 t' s'` whenever `t'` sees `s'` (rotary
  embeddings: every kernel is a power of `R` or of its transpose).

Without a kernel (`K = 1`, `R = 1`) the commutant is everything, `c_R = d_h²`, and the values are
those of `OneBlock/AttentionDim.lean`; this is the case of an additive position bias (ALiBi), here
on at least three tokens.

* `flat_attentionPos_oneBlock_skipless`, `flat_attentionPos_oneBlock_residual`: the flat
  directions.
* `funDim_attentionPos_oneBlock`, `funDim_attentionPos_oneBlock_residual`: the functional
  dimensions under the conditions of the proof; `ae_…`: at almost every parameter.
* `ae_funDim_attentionPos_oneBlock_residual_eq_add`: the skip raises the functional dimension by
  exactly `d²` at almost every parameter.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh : Fin 1 → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)]
variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)

/-- Helper (copy of `cancel_left_of_rank_obd` of `OneBlock/AttentionDim.lean`): a matrix whose
rank is its number of columns cancels on the left, via a left inverse. -/
private theorem cancel_left_of_rank_opd {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (hM : M.rank = Fintype.card n) {X Y : Matrix n k ℝ}
    (h : M * X = M * Y) : X = Y := by
  obtain ⟨B, hB⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.vecMul_surjective_iff_rank_eq_card.mpr hM)
  have := congrArg (B * ·) h
  simpa only [← Matrix.mul_assoc, hB, Matrix.one_mul] using this

/-- Helper (copy of `cancel_right_of_rank_obd` of `OneBlock/AttentionDim.lean`): a matrix whose
rank is its number of rows cancels on the right, via a right inverse. -/
private theorem cancel_right_of_rank_opd {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix m n ℝ) (hM : M.rank = Fintype.card m) {X Y : Matrix k m ℝ}
    (h : X * M = Y * M) : X = Y := by
  obtain ⟨R, hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr hM)
  have := congrArg (· * R) h
  simpa only [Matrix.mul_assoc, hR, Matrix.mul_one] using this

omit [∀ ℓ, DecidableEq (dh ℓ)] [DecidableEq d] in
/-- Helper: Step 2 (b) at the pairs `(t, s₁)` and `(t, s₂)`: a flat direction keeps
`E W_{Q,i} R W_{K,i}^⊤ E^⊤`, `E W_{Q,i} R² W_{K,i}^⊤ E^⊤` and `C_i` for every head. -/
private theorem keeps_both_opd [DecidableEq T] (S : Fin 1 → Matrix d d ℝ) (t s₁ s₂ : T)
    (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    (R : Matrix (dh 0) (dh 0) ℝ) (hK1 : K 0 t s₁ = R) (hK2 : K 0 t s₂ = R * R)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hθ : OneBlockGenericAttentionPos θ R)
    (η : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hη : η.toPos K b ∈ flat (Arch.attentionPos sees id H dh K b) S (θ.toPos K b)) :
    (∀ i, dAttnScoreK θ η i R = 0) ∧ (∀ i, dAttnScoreK θ η i (R * R) = 0)
      ∧ ∀ i, dAttnValue θ η i = 0 := by
  -- the pair `(t, s₁)`, where the kernel is `R`
  have hA := flat_attentionPos_oneBlock_keeps_score K b S t s₁ h1 htt ht1 θ
    (by rw [hK1]; exact hθ.exists_v₁) η hη
  -- the pair `(t, s₂)`, where the kernel is `R * R`
  have hB := flat_attentionPos_oneBlock_keeps_score K b S t s₂ h2 htt ht2 θ
    (by rw [hK2]; exact hθ.exists_v₂) η hη
  rw [hK1] at hA
  rw [hK2] at hB
  exact ⟨fun i => (hA i).1, fun i => (hB i).1, fun i => (hA i).2⟩

/-- **The flat directions of the skipless network of one attention block with a position kernel:**
under the conditions of the proof, a flat direction is a direction of the changes of basis at
`h_0` and `h_1`, of a change of basis between the queries and the keys of every head that
commutes with `R`, and of a change of basis between its values and outputs. -/
theorem flat_attentionPos_oneBlock_skipless [DecidableEq T] (t s₁ s₂ : T) (h1 : s₁ ≠ t)
    (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    (R : Matrix (dh 0) (dh 0) ℝ) (hR : IsUnit R.det) (hK1 : K 0 t s₁ = R)
    (hK2 : K 0 t s₂ = R * R)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hθ : OneBlockGenericAttentionPos θ R)
    (η : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hη : η.toPos K b ∈ flat (Arch.attentionPos sees id H dh K b) 0 (θ.toPos K b)) :
    ∃ (X : Fin 2 → Matrix d d ℝ) (Γ Γ' : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      (∀ i, Γ 0 i * R = R * Γ 0 i)
        ∧ η = cobDir θ X + headDirQK θ Γ + headDirVO θ Γ' := by
  -- Step 2 (b) at `(t, s₁)` and `(t, s₂)`
  obtain ⟨hB1, hB2, hC⟩ := keeps_both_opd K b 0 t s₁ s₂ h1 h2 htt ht1 ht2 R hK1 hK2 θ hθ η hη
  -- Step 1
  exact exists_cobDir_add_headDir_of_keeps_pos θ hθ.ranks R hR η hB1 hB2 hC

/-- **The flat directions of the residual network of one attention block with a position
kernel:** as without the skip, with one change of basis for `h_0` and `h_1`. -/
theorem flat_attentionPos_oneBlock_residual [DecidableEq T] (t s₁ s₂ : T) (h1 : s₁ ≠ t)
    (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    (R : Matrix (dh 0) (dh 0) ℝ) (hR : IsUnit R.det) (hK1 : K 0 t s₁ = R)
    (hK2 : K 0 t s₂ = R * R)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hθ : OneBlockGenericAttentionPos θ R)
    (η : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hη : η.toPos K b ∈ flat (Arch.attentionPos sees id H dh K b) 1 (θ.toPos K b)) :
    ∃ (X : Matrix d d ℝ) (Γ Γ' : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      (∀ i, Γ 0 i * R = R * Γ 0 i)
        ∧ η = cobDir θ (fun _ => X) + headDirQK θ Γ + headDirVO θ Γ' := by
  -- Step 2 (b) at `(t, s₁)` and `(t, s₂)`
  obtain ⟨hB1, hB2, hC⟩ := keeps_both_opd K b 1 t s₁ s₂ h1 h2 htt ht1 ht2 R hK1 hK2 θ hθ η hη
  -- Step 2 (a) with the stream matrix `1`: `η` keeps `M = E D` (the `C_i` are kept)
  have hM := flat_attentionPos_oneBlock_keeps_sum K b 1 t ⟨t, htt⟩ θ η hη
  simp only [hC, Finset.sum_const_zero, add_zero] at hM
  -- Step 1: `η` is the direction of two changes of basis `X_0`, `X_1` and of the heads
  obtain ⟨X, Γ, Γ', hΓ, rfl⟩ :=
    exists_cobDir_add_headDir_of_keeps_pos θ hθ.ranks R hR η hB1 hB2 hC
  -- the head directions have `E = 0` and `D = 0`: `η_E = E X_0`, `η_D = -X_1 D`
  have hE : (cobDir θ X + headDirQK θ Γ + headDirVO θ Γ').E = θ.E * X 0 := by
    simp only [Params.add_E, cobDir, headDirQK, headDirVO, add_zero]
  have hD : (cobDir θ X + headDirQK θ Γ + headDirVO θ Γ').D = -(X 1 * θ.D) := by
    simp only [Params.add_D, cobDir, headDirQK, headDirVO, add_zero]
    rfl
  -- `∂M = E X_0 D - E X_1 D = 0`, so `X_0 = X_1` since `E` and `D` have rank `d`
  rw [hE, hD, Pi.one_apply, Matrix.mul_one, Matrix.mul_one, Matrix.mul_neg, Matrix.mul_assoc,
    add_neg_eq_zero] at hM
  have h01 : X 0 = X 1 := cancel_right_of_rank_opd θ.D hθ.ranks.rank_D
    (cancel_left_of_rank_opd θ.E hθ.ranks.rank_E hM)
  have hX : X = fun _ => X 0 := funext (Fin.forall_fin_two.2 ⟨rfl, h01.symm⟩)
  exact ⟨X 0, Γ, Γ', hΓ, by rw [← hX]⟩

/-! ### Helpers for the count -/

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (copy of the private `headDirQKLin_obd` of `OneBlock/AttentionDim.lean`):
`Γ ↦ headDirQK θ Γ` is linear. -/
private noncomputable def headDirQKLin_opd
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) :
    (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut where
  toFun := headDirQK θ
  map_add' Γ Δ := by
    apply Params.ext'
    · simp [headDirQK]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp only [headDirQK, Params.add_read, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
      · simp only [headDirQK, Params.add_read, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib, neg_add]
      · simp [headDirQK]
    · intro ℓ
      simp [headDirQK]
    · simp [headDirQK]
  map_smul' c Γ := by
    apply Params.ext'
    · simp [headDirQK]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp only [headDirQK, Params.smul_read, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp only [headDirQK, Params.smul_read, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
      · simp [headDirQK]
    · intro ℓ
      simp [headDirQK]
    · simp [headDirQK]

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (copy of the private `headDirVOLin_obd` of `OneBlock/AttentionDim.lean`):
`Γ' ↦ headDirVO θ Γ'` is linear. -/
private noncomputable def headDirVOLin_opd
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) :
    (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut where
  toFun := headDirVO θ
  map_add' Γ Δ := by
    apply Params.ext'
    · simp [headDirVO]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp [headDirVO]
      · simp [headDirVO]
      · simp only [headDirVO, Params.add_read, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          mul_add, Finset.sum_add_distrib]
    · intro ℓ
      ext p b
      simp only [headDirVO, Params.add_write, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
        add_mul, Finset.sum_add_distrib, neg_add]
    · simp [headDirVO]
  map_smul' c Γ := by
    apply Params.ext'
    · simp [headDirVO]
    · intro ℓ
      ext a ⟨i, k | k | k⟩
      · simp [headDirVO]
      · simp [headDirVO]
      · simp only [headDirVO, Params.smul_read, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    · intro ℓ
      ext p b
      simp only [headDirVO, Params.smul_write, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_neg]
      exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ => by ring)
    · simp [headDirVO]

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: a family of `d_h × d_h` matrices on the heads of the one block, as a family on the
blocks (there is one block, `0`). -/
private def famLin_opd :
    (H 0 → Matrix (dh 0) (dh 0) ℝ) ≃ₗ[ℝ] (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :=
  (LinearEquiv.piUnique ℝ fun ℓ : Fin 1 => H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ).symm

omit [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: a family on the blocks is the family of its block `0`. -/
private theorem famLin_opd_self (Γ : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) :
    famLin_opd (fun i => Γ 0 i) = Γ := by
  funext ℓ
  obtain rfl : ℓ = 0 := Subsingleton.elim _ _
  rfl

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the directions of the changes of basis, as a linear map of
`(v, Γ, Γ')`: `cobDir θ (c v) + headDirQK θ Γ + headDirVO θ Γ'`, where `c v` gives the changes
of basis of the hidden states, `Γ` the changes of basis between queries and keys (in the
commutant of `R`) and `Γ'` those between values and outputs. -/
private noncomputable def dirLin_opd {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : V →ₗ[ℝ] (Fin 2 → Matrix d d ℝ))
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (R : Matrix (dh 0) (dh 0) ℝ) :
    V × (H 0 → commutant R) × (H 0 → Matrix (dh 0) (dh 0) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut :=
  ((cobDirLin θ).comp c).coprod
    (((headDirQKLin_opd θ).comp
        (famLin_opd.toLinearMap.comp (LinearMap.compLeft (commutant R).subtype (H 0)))).coprod
      ((headDirVOLin_opd θ).comp famLin_opd.toLinearMap))

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
private theorem dirLin_opd_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : V →ₗ[ℝ] (Fin 2 → Matrix d d ℝ))
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (R : Matrix (dh 0) (dh 0) ℝ) (p : V × (H 0 → commutant R) × (H 0 → Matrix (dh 0) (dh 0) ℝ)) :
    dirLin_opd c θ R p = cobDir θ (c p.1)
      + (headDirQK θ (famLin_opd fun i => (p.2.1 i : Matrix (dh 0) (dh 0) ℝ))
        + headDirVO θ (famLin_opd p.2.2)) :=
  rfl

omit [DecidableEq d] [Fintype dIn] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: for an injective `c` and under the rank conditions, `dirLin_opd c θ R` is
injective. -/
private theorem dirLin_opd_injective {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : V →ₗ[ℝ] (Fin 2 → Matrix d d ℝ)) (hc : Function.Injective c)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hθ : OneBlockRanksAttention θ) (R : Matrix (dh 0) (dh 0) ℝ) :
    Function.Injective (dirLin_opd c θ R) := by
  intro p q h
  rw [dirLin_opd_apply, dirLin_opd_apply, ← add_assoc, ← add_assoc] at h
  -- the directions determine `c v`, `Γ` and `Γ'` (Symmetry/AttentionHeads.lean)
  have hinj := cobDir_add_headDirQK_add_headDirVO_injective θ hθ.rank_E
    (fun ℓ => by obtain rfl : ℓ = 0 := Subsingleton.elim _ _; exact hθ.rank_write)
    (fun ℓ => by obtain rfl : ℓ = 0 := Subsingleton.elim _ _; exact hθ.rank_Q)
    (fun ℓ => by obtain rfl : ℓ = 0 := Subsingleton.elim _ _; exact hθ.rank_V)
    (a₁ := (c p.1, famLin_opd fun i => (p.2.1 i : Matrix (dh 0) (dh 0) ℝ), famLin_opd p.2.2))
    (a₂ := (c q.1, famLin_opd fun i => (q.2.1 i : Matrix (dh 0) (dh 0) ℝ), famLin_opd q.2.2)) h
  simp only [Prod.mk.injEq] at hinj
  obtain ⟨h1, h2, h3⟩ := hinj
  have h2' := famLin_opd.injective h2
  refine Prod.ext (hc h1) (Prod.ext (funext fun i => Subtype.ext (congrFun h2' i))
    (famLin_opd.injective h3))

omit [DecidableEq d] in
/-- Helper: the directions inside the heads with `Γ` in the commutant of `R` are flat, when
every matrix of the commutant commutes with the kernel at the seen pairs. -/
private theorem heads_mem_flat_opd (S : Fin 1 → Matrix d d ℝ) (R : Matrix (dh 0) (dh 0) ℝ)
    (hcomm : ∀ Γ : Matrix (dh 0) (dh 0) ℝ, Γ * R = R * Γ →
      ∀ t' s', sees t' s' → Γ * K 0 t' s' = K 0 t' s' * Γ)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (Γ : H 0 → commutant R) (Γ' : H 0 → Matrix (dh 0) (dh 0) ℝ) :
    (headDirQK θ (famLin_opd fun i => (Γ i : Matrix (dh 0) (dh 0) ℝ))
        + headDirVO θ (famLin_opd Γ')).toPos K b
      ∈ flat (Arch.attentionPos sees id H dh K b) S (θ.toPos K b) := by
  rw [show ∀ x y : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut,
    (x + y).toPos K b = x.toPos K b + y.toPos K b from map_add (Params.posEquiv K b)]
  refine Submodule.add_mem _ (headDirQK_toPos_mem_flat K b θ S _ fun ℓ i t' s' hts => ?_)
    (headDirVO_toPos_mem_flat K b θ S _)
  obtain rfl : ℓ = 0 := Subsingleton.elim _ _
  exact hcomm _ (Γ i).2 t' s' hts

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: `cobDir` commutes with `toPos`. -/
private theorem cobDir_toPos_opd
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (X : Fin 2 → Matrix d d ℝ) : (cobDir θ X).toPos K b = cobDir (θ.toPos K b) X := by
  apply Params.ext' <;> intros <;> simp [cobDir]

omit [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper, **the count:** if the flat directions at `θ.toPos K b` are exactly the directions
`dirLin_opd c θ R p`, for an injective `c`, then
`fd + (dim V + H (c_R + d_h²)) = P`. -/
private theorem funDim_eq_of_flat_opd {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (c : V →ₗ[ℝ] (Fin 2 → Matrix d d ℝ)) (hc : Function.Injective c)
    (S : Fin 1 → Matrix d d ℝ) (R : Matrix (dh 0) (dh 0) ℝ)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hθ : OneBlockRanksAttention θ)
    (hflat : ∀ η : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut,
      η.toPos K b ∈ flat (Arch.attentionPos sees id H dh K b) S (θ.toPos K b)
        ↔ ∃ p, η = dirLin_opd c θ R p) :
    funDim (Arch.attentionPos sees id H dh K b) S (θ.toPos K b)
        + (Module.finrank ℝ V
          + Fintype.card (H 0) * (Module.finrank ℝ (commutant R) + Fintype.card (dh 0) ^ 2))
      = Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut) := by
  -- `fd(θ) = P - dim K(θ)` (Appendix C)
  have hP := funDim_add_finrank_flat' (A := Arch.attentionPos sees id H dh K b) (S := S)
    (θ.toPos K b)
  -- the flat space is the image of the injective map `toPos ∘ dirLin_opd c θ R`
  have hrange : flat (Arch.attentionPos sees id H dh K b) S (θ.toPos K b)
      = LinearMap.range ((Params.posEquiv K b).toLinearMap.comp (dirLin_opd c θ R)) := by
    ext η'
    obtain ⟨η, rfl⟩ : ∃ η, η.toPos K b = η' := ⟨η'.ofPos, Params.toPos_ofPos η'⟩
    rw [hflat, LinearMap.mem_range]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, rfl⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, ((Params.posEquiv K b).injective (a₁ := dirLin_opd c θ R p) (a₂ := η) hp).symm⟩
  have hinj : Function.Injective ((Params.posEquiv K b).toLinearMap.comp (dirLin_opd c θ R)) :=
    (Params.posEquiv K b).injective.comp (dirLin_opd_injective c hc θ hθ R)
  rw [hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_pi_fintype, Module.finrank_pi_fintype] at hP
  simp only [Module.finrank_matrix, Module.finrank_self, mul_one, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hP
  rw [← hP, Nat.mul_add, sq]

/-- **Theorem 1 (i) of the note, without the skip, under the conditions of the proof:**
`fd + (2 d² + H (c_R + d_h²)) = P`, with `c_R` the dimension of the commutant of `R`. -/
theorem funDim_attentionPos_oneBlock [DecidableEq T] (t s₁ s₂ : T) (h1 : s₁ ≠ t)
    (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    (R : Matrix (dh 0) (dh 0) ℝ) (hR : IsUnit R.det) (hK1 : K 0 t s₁ = R)
    (hK2 : K 0 t s₂ = R * R)
    (hcomm : ∀ Γ : Matrix (dh 0) (dh 0) ℝ, Γ * R = R * Γ →
      ∀ t' s', sees t' s' → Γ * K 0 t' s' = K 0 t' s' * Γ)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hθ : OneBlockGenericAttentionPos θ R) :
    funDim (Arch.attentionPos sees id H dh K b) 0 (θ.toPos K b)
        + (2 * Fintype.card d ^ 2
          + Fintype.card (H 0) * (Module.finrank ℝ (commutant R) + Fintype.card (dh 0) ^ 2))
      = Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut) := by
  -- the flat directions are exactly the directions `dirLin_opd id θ R (X, Γ, Γ')`
  refine Eq.trans ?_ (funDim_eq_of_flat_opd K b LinearMap.id Function.injective_id 0 R θ hθ.ranks
    fun η => ⟨fun hη => ?_, ?_⟩)
  · -- the dimension of `Fin 2 → Matrix d d ℝ` is `2 d²`
    rw [finrank_cobDomain]
  · -- "⊆": Steps 1 and 2
    obtain ⟨X, Γ, Γ', hΓ, rfl⟩ :=
      flat_attentionPos_oneBlock_skipless K b t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 θ hθ η hη
    refine ⟨(X, fun i => ⟨Γ 0 i, hΓ i⟩, fun i => Γ' 0 i), ?_⟩
    rw [dirLin_opd_apply, ← add_assoc]
    exact congrArg₂ _ (congrArg₂ _ rfl (congrArg _ (famLin_opd_self Γ).symm))
      (congrArg _ (famLin_opd_self Γ').symm)
  · -- "⊇": these directions are flat
    rintro ⟨p, rfl⟩
    rw [dirLin_opd_apply, show ∀ x y : Params (Arch.attention (T := T) (d := d) sees id H dh)
      dIn dOut, (x + y).toPos K b = x.toPos K b + y.toPos K b from map_add (Params.posEquiv K b),
      cobDir_toPos_opd]
    exact Submodule.add_mem _ (cobDir_mem_flat_skipless' (θ.toPos K b) rfl _)
      (heads_mem_flat_opd K b 0 R hcomm θ p.2.1 p.2.2)

/-- **Theorem 1 (i) of the note, with the skip, under the conditions of the proof:**
`fd + (d² + H (c_R + d_h²)) = P`. -/
theorem funDim_attentionPos_oneBlock_residual [DecidableEq T] (t s₁ s₂ : T) (h1 : s₁ ≠ t)
    (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁) (ht2 : sees t s₂)
    (R : Matrix (dh 0) (dh 0) ℝ) (hR : IsUnit R.det) (hK1 : K 0 t s₁ = R)
    (hK2 : K 0 t s₂ = R * R)
    (hcomm : ∀ Γ : Matrix (dh 0) (dh 0) ℝ, Γ * R = R * Γ →
      ∀ t' s', sees t' s' → Γ * K 0 t' s' = K 0 t' s' * Γ)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hθ : OneBlockGenericAttentionPos θ R) :
    funDim (Arch.attentionPos sees id H dh K b) 1 (θ.toPos K b)
        + (Fintype.card d ^ 2
          + Fintype.card (H 0) * (Module.finrank ℝ (commutant R) + Fintype.card (dh 0) ^ 2))
      = Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut) := by
  -- the flat directions are exactly the directions `dirLin_opd c θ R (X, Γ, Γ')`, for the map
  -- `c X = (X, X)`
  have hc : Function.Injective (LinearMap.pi fun _ : Fin 2 => (LinearMap.id :
      Matrix d d ℝ →ₗ[ℝ] Matrix d d ℝ)) := fun X Y h => congrFun h 0
  refine Eq.trans ?_ (funDim_eq_of_flat_opd K b _ hc 1 R θ hθ.ranks
    fun η => ⟨fun hη => ?_, ?_⟩)
  · -- the dimension of `Matrix d d ℝ` is `d²`
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, sq]
  · -- "⊆": Steps 1 and 2
    obtain ⟨X, Γ, Γ', hΓ, rfl⟩ :=
      flat_attentionPos_oneBlock_residual K b t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 θ hθ η hη
    refine ⟨(X, fun i => ⟨Γ 0 i, hΓ i⟩, fun i => Γ' 0 i), ?_⟩
    rw [dirLin_opd_apply, ← add_assoc]
    exact congrArg₂ _ (congrArg₂ _ rfl (congrArg _ (famLin_opd_self Γ).symm))
      (congrArg _ (famLin_opd_self Γ').symm)
  · -- "⊇": these directions are flat
    rintro ⟨p, rfl⟩
    rw [dirLin_opd_apply, show ∀ x y : Params (Arch.attention (T := T) (d := d) sees id H dh)
      dIn dOut, (x + y).toPos K b = x.toPos K b + y.toPos K b from map_add (Params.posEquiv K b),
      cobDir_toPos_opd]
    exact Submodule.add_mem _ (cobDir_const_mem_flat_residual (θ.toPos K b) rfl
      (differentiable_f_attentionPos sees id H dh K b) p.1)
      (heads_mem_flat_opd K b 1 R hcomm θ p.2.1 p.2.2)

/-- Helper: the conditions of the proof hold at `θ.ofPos` for almost every `θ`, for an additive
Haar measure on the parameters of the network with the kernel: transport the measure by the
linear equivalence `ofPos` (`OneBlock/AttentionPosGeneric.lean`). -/
private theorem ae_generic_ofPos_opd
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (R : Matrix (dh 0) (dh 0) ℝ) (hR : IsUnit R.det) :
    ∀ᵐ θ ∂μ, OneBlockGenericAttentionPos (Params.ofPos θ) R := by
  -- the continuous linear equivalence `ofPos` maps `μ` to an additive Haar measure
  let e : Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut
      ≃L[ℝ] Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut :=
    (Params.posEquiv K b).symm.toContinuousLinearEquiv
  -- the conditions hold almost everywhere for the image measure, so at `e θ` for a.e. `θ`
  exact ae_of_ae_map e.continuous.measurable.aemeasurable
    (ae_oneBlockGenericAttentionPos (μ.map e) hd hdIn hdOut hdh hH R hR)

/-- **Theorem 1 (i) of the note, without the skip, at almost every parameter.** -/
theorem ae_funDim_attentionPos_oneBlock [DecidableEq T]
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : Matrix (dh 0) (dh 0) ℝ) (hR : IsUnit R.det) (hK1 : K 0 t s₁ = R)
    (hK2 : K 0 t s₂ = R * R)
    (hcomm : ∀ Γ : Matrix (dh 0) (dh 0) ℝ, Γ * R = R * Γ →
      ∀ t' s', sees t' s' → Γ * K 0 t' s' = K 0 t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H dh K b) 0 θ
        + (2 * Fintype.card d ^ 2
          + Fintype.card (H 0) * (Module.finrank ℝ (commutant R) + Fintype.card (dh 0) ^ 2))
      = Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut) := by
  -- at almost every `θ` the conditions of the proof hold at `θ.ofPos`, and `θ = θ.ofPos.toPos`
  filter_upwards [ae_generic_ofPos_opd K b μ hd hdIn hdOut hdh hH R hR] with θ hθ
  have h := funDim_attentionPos_oneBlock K b t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2 hcomm
    (Params.ofPos θ) hθ
  rwa [Params.toPos_ofPos] at h

/-- **Theorem 1 (i) of the note, with the skip, at almost every parameter.** -/
theorem ae_funDim_attentionPos_oneBlock_residual [DecidableEq T]
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : Matrix (dh 0) (dh 0) ℝ) (hR : IsUnit R.det) (hK1 : K 0 t s₁ = R)
    (hK2 : K 0 t s₂ = R * R)
    (hcomm : ∀ Γ : Matrix (dh 0) (dh 0) ℝ, Γ * R = R * Γ →
      ∀ t' s', sees t' s' → Γ * K 0 t' s' = K 0 t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H dh K b) 1 θ
        + (Fintype.card d ^ 2
          + Fintype.card (H 0) * (Module.finrank ℝ (commutant R) + Fintype.card (dh 0) ^ 2))
      = Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut) := by
  -- at almost every `θ` the conditions of the proof hold at `θ.ofPos`, and `θ = θ.ofPos.toPos`
  filter_upwards [ae_generic_ofPos_opd K b μ hd hdIn hdOut hdh hH R hR] with θ hθ
  have h := funDim_attentionPos_oneBlock_residual K b t s₁ s₂ h1 h2 htt ht1 ht2 R hR hK1 hK2
    hcomm (Params.ofPos θ) hθ
  rwa [Params.toPos_ofPos] at h

/-- **The skip raises the functional dimension by exactly `d²`** (Theorem 1 (i) of the note), at
almost every parameter. -/
theorem ae_funDim_attentionPos_oneBlock_residual_eq_add [DecidableEq T]
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (t s₁ s₂ : T) (h1 : s₁ ≠ t) (h2 : s₂ ≠ t) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (R : Matrix (dh 0) (dh 0) ℝ) (hR : IsUnit R.det) (hK1 : K 0 t s₁ = R)
    (hK2 : K 0 t s₂ = R * R)
    (hcomm : ∀ Γ : Matrix (dh 0) (dh 0) ℝ, Γ * R = R * Γ →
      ∀ t' s', sees t' s' → Γ * K 0 t' s' = K 0 t' s' * Γ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H dh K b) 1 θ
      = funDim (Arch.attentionPos sees id H dh K b) 0 θ + Fintype.card d ^ 2 := by
  -- `fd₀ + 2 d² + s_R = P = fd₁ + d² + s_R` at almost every `θ`
  filter_upwards [ae_funDim_attentionPos_oneBlock K b μ hd hdIn hdOut hdh hH t s₁ s₂ h1 h2 htt
      ht1 ht2 R hR hK1 hK2 hcomm,
    ae_funDim_attentionPos_oneBlock_residual K b μ hd hdIn hdOut hdh hH t s₁ s₂ h1 h2 htt ht1
      ht2 R hR hK1 hK2 hcomm] with θ h0 h1
  omega

end Skips
