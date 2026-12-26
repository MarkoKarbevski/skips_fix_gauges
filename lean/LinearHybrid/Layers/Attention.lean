import LinearHybrid.General.Sum
import LinearHybrid.Layers.SoftmaxHead
import LinearHybrid.Memory.Rotation
import HyperLatent.Main

/-!
# Softmax attention without an output gate

Paper, Appendix A: "Softmax attention without an output gate has those [symmetries] of (F3), and
`(d_h - d_R)² + d_R + d_h²` per head if `d_R` of the `d_h` channels are rotated." This is the
attention layer of `HyperLatent`, with the causal mask and with the powers of a rotation `𝓡` of
`|R|` pairs of channels as its position kernel. The channels `U` are not rotated; without rotary
embeddings `R` is empty.

* `softmaxLayer_hasSymmetries`: it has these symmetries.
* `softmaxLayer_isolated`: it has no others. "The proof there for residual networks needs only `d_h
  ≤ d`": the theorem of `HyperLatent` asks for `d ≤ H d_h` as well, so we apply it to a layer with
  `d` more heads.
-/

namespace LinearHybrid

open Matrix HyperLatent SoftmaxHead
open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {d H M R U : Type} [Fintype d] [Fintype H] [Fintype M] [Fintype R] [Fintype U]
  [DecidableEq R] [DecidableEq U]

/-- **Causal softmax attention** with the heads `H` and without an output gate. Token `t` gives
token `s ≤ t` the score `q_t 𝓡^{t-s} k_sᵀ / √d_h`, where `𝓡` turns the pairs `R` of channels by the
angles `ϑ`. -/
noncomputable def softmaxLayer (n : ℕ) (d H R U : Type) [Fintype d] [Fintype H] [Fintype R]
    [Fintype U] [DecidableEq R] [DecidableEq U] (ϑ : R → ℝ) : LayerSpec (Fin n) d :=
  attentionLayer d (fun t s : Fin n => s ≤ t) H (RotChan R U)
    (fun t s => rot fun m => ((t : ℝ) - (s : ℝ)) * ϑ m) 0

/-! ### Two sets of heads -/

/-- The weights of an attention layer whose heads come in two sets. -/
def headsEquiv (d H M K : Type) :
    ((((H → Matrix d K ℝ) × (H → Matrix d K ℝ) × (H → Matrix d K ℝ)) × Matrix (H × K) d ℝ)
      × (((M → Matrix d K ℝ) × (M → Matrix d K ℝ) × (M → Matrix d K ℝ)) × Matrix (M × K) d ℝ))
    ≃ₗ[ℝ] (((H ⊕ M → Matrix d K ℝ) × (H ⊕ M → Matrix d K ℝ) × (H ⊕ M → Matrix d K ℝ))
      × Matrix ((H ⊕ M) × K) d ℝ) where
  toFun p := ((Sum.elim p.1.1.1 p.2.1.1, Sum.elim p.1.1.2.1 p.2.1.2.1,
      Sum.elim p.1.1.2.2 p.2.1.2.2),
    Matrix.of fun x => Sum.elim (fun i => p.1.2 (i, x.2)) (fun i => p.2.2 (i, x.2)) x.1)
  invFun q := (((fun i => q.1.1 (.inl i), fun i => q.1.2.1 (.inl i), fun i => q.1.2.2 (.inl i)),
      Matrix.of fun x => q.2 (.inl x.1, x.2)),
    ((fun i => q.1.1 (.inr i), fun i => q.1.2.1 (.inr i), fun i => q.1.2.2 (.inr i)),
      Matrix.of fun x => q.2 (.inr x.1, x.2)))
  left_inv p := rfl
  right_inv q := by
    refine Prod.ext (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
      (funext fun i => ?_))) (Matrix.ext fun x j => ?_)
    · cases i <;> rfl
    · cases i <;> rfl
    · cases i <;> rfl
    · rcases x with ⟨i | i, k⟩ <;> rfl
  map_add' p q := by
    refine Prod.ext (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
      (funext fun i => ?_))) (Matrix.ext fun x j => ?_)
    · cases i <;> rfl
    · cases i <;> rfl
    · cases i <;> rfl
    · rcases x with ⟨i | i, k⟩ <;> rfl
  map_smul' c p := by
    refine Prod.ext (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
      (funext fun i => ?_))) (Matrix.ext fun x j => ?_)
    · cases i <;> rfl
    · cases i <;> rfl
    · cases i <;> rfl
    · rcases x with ⟨i | i, k⟩ <;> rfl

omit [Fintype d] in
/-- The entries of a product with a sum over heads and channels. -/
private theorem mul_apply_heads {K : Type} [Fintype K] (A : Matrix (Fin n) (H × K) ℝ)
    (W : Matrix (H × K) d ℝ) (t : Fin n) (j : d) :
    (A * W) t j = ∑ i, ∑ k, A t (i, k) * W (i, k) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]

omit [Fintype d] in
/-- The same for two sets of heads. -/
private theorem mul_apply_twoHeads {K : Type} [Fintype K] (A : Matrix (Fin n) ((H ⊕ M) × K) ℝ)
    (W : Matrix ((H ⊕ M) × K) d ℝ) (t : Fin n) (j : d) :
    (A * W) t j = ∑ i, ∑ k, A t (.inl i, k) * W (.inl i, k) j
      + ∑ i, ∑ k, A t (.inr i, k) * W (.inr i, k) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type]

/-- The output of an attention layer is the sum of the outputs of two sets of heads. -/
theorem out_headsEquiv (ϑ : R → ℝ) (q : (softmaxLayer n d H R U ϑ).Wt)
    (q₀ : (softmaxLayer n d M R U ϑ).Wt) (v : Matrix (Fin n) d ℝ) :
    (softmaxLayer n d (H ⊕ M) R U ϑ).out (headsEquiv d H M (RotChan R U) (q, q₀)) v
      = (softmaxLayer n d H R U ϑ).out q v + (softmaxLayer n d M R U ϑ).out q₀ v := by
  ext t j
  have h1 := mul_apply_twoHeads (K := RotChan R U) ((softmaxLayer n d (H ⊕ M) R U ϑ).f
    (headsEquiv d H M (RotChan R U) (q, q₀)).1 v) (headsEquiv d H M (RotChan R U) (q, q₀)).2 t j
  have h2 := mul_apply_heads (K := RotChan R U) ((softmaxLayer n d H R U ϑ).f q.1 v) q.2 t j
  have h3 := mul_apply_heads (K := RotChan R U) ((softmaxLayer n d M R U ϑ).f q₀.1 v) q₀.2 t j
  refine h1.trans (congrArg₂ (· + ·) (Eq.trans ?_ h2.symm) (Eq.trans ?_ h3.symm))
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => rfl
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => rfl

/-! ### The powers of the rotation -/

/-- The position kernel is a power of the rotation. -/
theorem rot_eq_pow (ϑ : R → ℝ) (k : ℕ) :
    (rot (fun m => (k : ℝ) * ϑ m) : Matrix (RotChan R U) (RotChan R U) ℝ) = rot ϑ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, ← rot_zero]
    exact congrArg rot (funext fun m => by simp)
  | succ k ih =>
    rw [pow_succ, ← ih, rot_mul_rot]
    exact congrArg rot (funext fun m => by
      rw [Pi.add_apply, Nat.cast_add, Nat.cast_one, add_mul, one_mul])

/-- A rotation is invertible. -/
theorem isUnit_rot (φ : R → ℝ) : IsUnit (rot φ : Matrix (RotChan R U) (RotChan R U) ℝ).det := by
  refine (Matrix.isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one (rot (-φ)) ?_)
  rw [rot_mul_rot, add_neg_cancel, rot_zero]

/-- The kernel at a token and an earlier one. -/
theorem kernel_eq_pow (ϑ : R → ℝ) {t s : Fin n} (h : s ≤ t) :
    (rot (fun m => ((t : ℝ) - (s : ℝ)) * ϑ m) : Matrix (RotChan R U) (RotChan R U) ℝ)
      = rot ϑ ^ ((t : ℕ) - s) := by
  rw [← rot_eq_pow, Nat.cast_sub (Fin.le_def.1 h)]

/-- The matrices that commute with the rotation commute with the kernel. -/
theorem commutesWith_kernel (ϑ : R → ℝ) : CommutesWith (fun t s : Fin n => s ≤ t)
    (fun t s => (rot fun m => ((t : ℝ) - (s : ℝ)) * ϑ m : Matrix (RotChan R U) (RotChan R U) ℝ))
      (rot ϑ) := by
  intro Γ hΓ t s hts
  dsimp only
  rw [kernel_eq_pow ϑ hts]
  exact (show Commute Γ (rot ϑ) from hΓ).pow_right _

/-! ### The theorems -/

variable {ϑ : R → ℝ}

/-- The number of the channels of a head, `d_h = d_R + |U|`. -/
theorem card_rotChan (R U : Type) [Fintype R] [Fintype U] :
    Fintype.card (RotChan R U) = 2 * Fintype.card R + Fintype.card U := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

/-- **The symmetries of softmax attention without an output gate:** `(d_h - d_R)² + d_R + d_h²` for
every head. -/
theorem softmaxLayer_hasSymmetries (hϑ : HyperLatent.Angles ϑ)
    (hdh : 2 * Fintype.card R + Fintype.card U ≤ Fintype.card d) :
    (softmaxLayer n d H R U ϑ).HasSymmetries (Fintype.card H * (Fintype.card U ^ 2
      + 2 * Fintype.card R + (2 * Fintype.card R + Fintype.card U) ^ 2)) := by
  classical
  have h1 := hasSymmetries_attention (d := d) (fun t s : Fin n => s ≤ t) H (RotChan R U)
    (fun t s => rot fun m => ((t : ℝ) - (s : ℝ)) * ϑ m) 0 (rot ϑ)
    ((card_rotChan R U).trans_le hdh) (commutesWith_kernel ϑ)
  rwa [finrank_commute_rot_fixed hϑ, card_rotChan] at h1

/-- **Softmax attention without an output gate has no other symmetries,** if the sequences have at
least two tokens, and three with rotary embeddings, and `1 ≤ d_h ≤ d`. -/
theorem softmaxLayer_isolated (hd : 2 ≤ Fintype.card d) (hn : 2 ≤ n) (hnR : Nonempty R → 3 ≤ n)
    (hϑ : HyperLatent.Angles ϑ) (hdh1 : 1 ≤ 2 * Fintype.card R + Fintype.card U)
    (hdh : 2 * Fintype.card R + Fintype.card U ≤ Fintype.card d) :
    Isolated (softmaxLayer n d H R U ϑ) (Fintype.card H * (Fintype.card U ^ 2
      + 2 * Fintype.card R + (2 * Fintype.card R + Fintype.card U) ^ 2)) := by
  classical
  have hc : Fintype.card (RotChan R U) = 2 * Fintype.card R + Fintype.card U := card_rotChan R U
  have hne : Nonempty (RotChan R U) := Fintype.card_pos_iff.1 (by omega)
  -- the last token sees itself and the two tokens before it, or the one before it
  have ht : TokenAt (fun t s : Fin n => s ≤ t) (fun t s => (rot fun m =>
      ((t : ℝ) - (s : ℝ)) * ϑ m : Matrix (RotChan R U) (RotChan R U) ℝ)) (rot ϑ)
      ⟨n - 1, by omega⟩ := by
    refine ⟨le_rfl, ?_⟩
    have h1 : (⟨n - 2, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ :=
      Fin.le_def.2 (by dsimp only; omega)
    have e1 : n - 1 - (n - 2) = 1 := by omega
    by_cases hR : Nonempty R
    · have hn3 := hnR hR
      have h2 : (⟨n - 3, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ :=
        Fin.le_def.2 (by dsimp only; omega)
      have e2 : n - 1 - (n - 3) = 2 := by omega
      refine ⟨⟨n - 2, by omega⟩, ⟨n - 3, by omega⟩, ?_, ?_, h1, h2, ?_, ?_⟩
      · exact fun h => by have := Fin.ext_iff.1 h; dsimp only at this; omega
      · exact fun h => by have := Fin.ext_iff.1 h; dsimp only at this; omega
      · dsimp only
        rw [kernel_eq_pow ϑ h1, e1, pow_one]
      · dsimp only
        rw [kernel_eq_pow ϑ h2, e2, pow_two]
    · -- without rotations the kernel is `1`
      have hR' : IsEmpty R := not_nonempty_iff.1 hR
      refine ⟨⟨n - 2, by omega⟩, ⟨n - 2, by omega⟩, ?_, ?_, h1, h1, ?_, ?_⟩
      · exact fun h => by have := Fin.ext_iff.1 h; dsimp only at this; omega
      · exact fun h => by have := Fin.ext_iff.1 h; dsimp only at this; omega
      · dsimp only
        rw [rot_eq_one, rot_eq_one]
      · dsimp only
        rw [rot_eq_one, rot_eq_one, Matrix.one_mul]
  -- a layer with `d` more heads has a free form
  have h1 : Fintype.card d ≤ Fintype.card (H ⊕ d) * Fintype.card (RotChan R U) := by
    rw [Fintype.card_sum, hc]
    nlinarith
  obtain ⟨q, ⟨F⟩⟩ := exists_freeForm_attention (d := d) (fun t s : Fin n => s ≤ t) (H ⊕ d)
    (RotChan R U) (fun t s => rot fun m => ((t : ℝ) - (s : ℝ)) * ϑ m) 0 (rot ϑ) hd
    (hc.trans_le hdh) h1 _ ht (isUnit_rot ϑ) (fun r s _ h => by
      have h2 := isUnit_rot (R := R) (U := U) fun m => ((r : ℝ) - (s : ℝ)) * ϑ m
      rw [h, Matrix.det_zero] at h2
      exact not_isUnit_zero h2) 0
  have h2 := isolated_of_freeForm F
  rw [finrank_commute_rot_fixed hϑ, hc, Fintype.card_sum, Nat.add_mul] at h2
  exact isolated_of_sum (s := softmaxLayer n d H R U ϑ) (s₀ := softmaxLayer n d d R U ϑ)
    (s' := softmaxLayer n d (H ⊕ d) R U ϑ) (headsEquiv d H d (RotChan R U))
    (fun q q₀ v => out_headsEquiv ϑ q q₀ v) (softmaxLayer_hasSymmetries hϑ hdh).analytic
    (softmaxLayer_hasSymmetries hϑ hdh) h2

end LinearHybrid
