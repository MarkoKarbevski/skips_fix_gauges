import HyperLatent.Layers.Kinds
import SkipsLean.Symmetry.RotaryCommutant

/-!
# The layers of the paper with rotary embeddings

Paper, Appendix A, Scope: "The mask is the same in all these layers. It is arbitrary as long as
some token `t` attends to itself and to another token, and with rotary embeddings and in MLA to
itself and to the two tokens before it. Every rotation `𝓡` turns disjoint pairs of coordinates by
distinct angles in `(0, π)`, as the usual ones do. So `I - 𝓡` is invertible, and the matrices that
commute with `𝓡` form a space whose dimension is the width of `𝓡`: `d_R` in MLA, and `d_h` in an
attention head with rotary embeddings."

`LayerKind` (`HyperLatent/Layers/Kinds.lean`) has a general position kernel. Here are the three
kinds of the paper as cases of it, with the scope and the number of layer symmetries in the form of
the paper. The rotation turns the coordinate plane `c` by the angle `ϑ c`; a head of width `d_h`, or
the rotary part of width `d_R`, has the coordinates `pl × Fin 2`, so the width is `2 |pl|`. The
tokens have positions `pos t`, and the token `s` stands `δ = pos t - pos s` places before `t`.

* `rotaryAttention`, `plainAttention`, `latentAttention`, `directLatentAttention`: the kinds; the
  last one computes the queries from the input itself.
* `sym_rotaryAttention`, `sym_plainAttention`, `sym_latentAttention`, `sym_directLatentAttention`:
  `H (d_h + d_h²)`, `2 H d_h²`, and `d_c² + d_c'² + 2 H d_h² + d_R` or
  `d_c (d_c - 1)/2 + d_c' (d_c' - 1)/2 + 2 H d_h² + d_R`, without the terms with `d_c'` in the last
  kind.
* `scope_rotaryAttention`, `scope_plainAttention`, `scope_latentAttention`,
  `scope_directLatentAttention`: the scope of Appendix A.
-/

namespace HyperLatent

open Matrix

variable {T : Type}

/-- **The angles of the paper's rotations:** distinct angles in `(0, π)`. -/
def Angles {pl : Type} (ϑ : pl → ℝ) : Prop :=
  Function.Injective ϑ ∧ ∀ c, ϑ c ∈ Set.Ioo 0 Real.pi

/-- The position kernel `K(t, s) = 𝓡^{pos t - pos s}` of the rotation `𝓡` by the angles `ϑ`. -/
noncomputable def rotaryKernel {pl : Type} [DecidableEq pl] (ϑ : pl → ℝ) (pos : T → ℤ) :
    T → T → Matrix (pl × Fin 2) (pl × Fin 2) ℝ :=
  fun t s => Skips.rotaryPow ϑ (pos t - pos s)

/-- The token `t` attends to itself and to the two tokens before it. -/
def SeesTwoBefore (sees : T → T → Prop) (pos : T → ℤ) (t : T) : Prop :=
  sees t t ∧ (∃ s, pos s = pos t - 1 ∧ sees t s) ∧ ∃ s, pos s = pos t - 2 ∧ sees t s

namespace LayerKind

/-- **Attention with rotary embeddings:** `H` heads of width `d_h = 2 |pl|`. -/
noncomputable def rotaryAttention (sees : T → T → Prop) [DecidableRel sees] (H pl : Type)
    [Fintype H] [Fintype pl] [DecidableEq pl] (ϑ : pl → ℝ) (pos : T → ℤ) : LayerKind T :=
  .attention sees H (pl × Fin 2) (rotaryKernel ϑ pos) 0 (Skips.rotaryPow ϑ 1)

/-- **Attention without rotary embeddings:** `H` heads of width `d_h`. -/
def plainAttention (sees : T → T → Prop) [DecidableRel sees] (H dh : Type) [Fintype H]
    [Fintype dh] [DecidableEq dh] : LayerKind T :=
  .attention sees H dh (fun _ _ => 1) 0 1

/-- **Multi-head latent attention:** `H` heads of width `d_h`, latents of the widths `d_c` and
`d_c'` with the normalizations `ν` and `ν'`, rotary parts of width `d_R = 2 |pl|`. -/
noncomputable def latentAttention (sees : T → T → Prop) [DecidableRel sees] (H dh dc dq pl : Type)
    [Fintype H] [Fintype dh] [DecidableEq dh] [Fintype dc] [DecidableEq dc] [Fintype dq]
    [DecidableEq dq] [Fintype pl] [DecidableEq pl] (ϑ : pl → ℝ) (pos : T → ℤ)
    (ν ν' : Normalization) : LayerKind T :=
  .mla sees H dh dc dq (pl × Fin 2) (rotaryKernel ϑ pos) (Skips.rotaryPow ϑ 1) ν ν'

/-- **Latent attention without query compression:** the queries are computed from the input. -/
noncomputable def directLatentAttention (sees : T → T → Prop) [DecidableRel sees]
    (H dh dc pl : Type) [Fintype H] [Fintype dh] [DecidableEq dh] [Fintype dc] [DecidableEq dc]
    [Fintype pl] [DecidableEq pl] (ϑ : pl → ℝ) (pos : T → ℤ) (ν : Normalization) : LayerKind T :=
  .mlaDirect sees H dh dc (pl × Fin 2) (rotaryKernel ϑ pos) (Skips.rotaryPow ϑ 1) ν

end LayerKind

section Rotation

variable {pl : Type} [Fintype pl] [DecidableEq pl] {ϑ : pl → ℝ}

/-- The matrices that commute with a rotation by distinct angles in `(0, π)` form a space whose
dimension is the width of the rotation. -/
theorem finrank_commutant_rotary (hϑ : Angles ϑ) :
    Module.finrank ℝ (Skips.commutant (Skips.rotaryPow ϑ 1)) = 2 * Fintype.card pl := by
  refine Skips.finrank_commutant_rotaryPow ϑ
    (fun c => (Real.sin_pos_of_mem_Ioo (hϑ.2 c)).ne') fun c c' h he => h (hϑ.1 ?_)
  exact Real.injOn_cos (Set.Ioo_subset_Icc_self (hϑ.2 c)) (Set.Ioo_subset_Icc_self (hϑ.2 c')) he

omit [Fintype pl] in
/-- `rotaryPow` vanishes off the diagonal blocks. -/
private theorem rotaryPow_ne_rot (ϑ : pl → ℝ) (k : ℤ) {x y : pl × Fin 2} (h : x.1 ≠ y.1) :
    Skips.rotaryPow ϑ k x y = 0 := by
  simp [Skips.rotaryPow, h]

/-- **The product rule** `𝓡^a 𝓡^b = 𝓡^{a+b}` (addition of angles). -/
theorem rotaryPow_mul (ϑ : pl → ℝ) (a b : ℤ) :
    Skips.rotaryPow ϑ a * Skips.rotaryPow ϑ b = Skips.rotaryPow ϑ (a + b) := by
  ext ⟨c, i⟩ ⟨c', j⟩
  -- only the plane `c` contributes to the sum
  have h1 : (Skips.rotaryPow ϑ a * Skips.rotaryPow ϑ b) (c, i) (c', j)
      = ∑ k : Fin 2, Skips.rotaryPow ϑ a (c, i) (c, k) * Skips.rotaryPow ϑ b (c, k) (c', j) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_single c (fun c'' _ hc => ?_) fun h => absurd (Finset.mem_univ c) h
    exact Finset.sum_eq_zero fun k _ => by rw [rotaryPow_ne_rot ϑ a (Ne.symm hc), zero_mul]
  rw [h1]
  by_cases hc : c = c'
  · subst hc
    fin_cases i <;> fin_cases j <;>
      simp [Skips.rotaryPow, Fin.sum_univ_two, add_mul, Real.cos_add, Real.sin_add] <;> ring
  · rw [rotaryPow_ne_rot ϑ _ hc, Fin.sum_univ_two, rotaryPow_ne_rot ϑ b hc,
      rotaryPow_ne_rot ϑ b hc, mul_zero, mul_zero, add_zero]

/-- `𝓡^0 = 1`. -/
theorem rotaryPow_zero (ϑ : pl → ℝ) : Skips.rotaryPow ϑ 0 = 1 := by
  have h := Skips.rotaryPow_one_pow ϑ 0
  rwa [pow_zero, Nat.cast_zero, eq_comm] at h

/-- `rotaryPow ϑ k` is the integer power `𝓡^k`. -/
theorem rotaryPow_eq_zpow (ϑ : pl → ℝ) (k : ℤ) :
    Skips.rotaryPow ϑ k = Skips.rotaryPow ϑ 1 ^ k := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, Skips.rotaryPow_one_pow]
  · -- `𝓡^{-n} 𝓡^n = 𝓡^0 = 1`
    rw [Matrix.zpow_neg_natCast, Skips.rotaryPow_one_pow]
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [rotaryPow_mul, neg_add_cancel, rotaryPow_zero]

/-- The rotation is orthogonal. -/
theorem rotary_mem_orthogonalGroup (ϑ : pl → ℝ) :
    Skips.rotaryPow ϑ 1 ∈ Matrix.orthogonalGroup (pl × Fin 2) ℝ :=
  (mem_orthogonalGroup_iff _ ℝ).2 (Skips.rotaryPow_one_mul_transpose ϑ)

/-- A power of the rotation does not vanish. -/
theorem rotaryPow_ne_zero [Nonempty pl] (ϑ : pl → ℝ) (k : ℤ) : Skips.rotaryPow ϑ k ≠ 0 := by
  intro h
  -- `𝓡^k 𝓡^{-k} = 1`
  have h1 := rotaryPow_mul ϑ k (-k)
  rw [h, Matrix.zero_mul, add_neg_cancel, rotaryPow_zero] at h1
  exact zero_ne_one h1

/-- **`I - 𝓡` is invertible** for angles in `(0, π)`: `(𝓡 - I)(𝓡^⊤ - I)` is the diagonal matrix with
the entries `2 - 2 cos ϑ_c > 0`. -/
theorem isUnit_rotary_sub_one (hϑ : Angles ϑ) : IsUnit (Skips.rotaryPow ϑ 1 - 1).det := by
  have h1 : (Skips.rotaryPow ϑ 1 - 1) * ((Skips.rotaryPow ϑ 1)ᵀ - 1)
      = Matrix.diagonal fun x : pl × Fin 2 => 2 - 2 * Real.cos (ϑ x.1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Skips.rotaryPow_one_mul_transpose, Matrix.mul_one,
      Matrix.one_mul]
    ext ⟨c, i⟩ ⟨c', j⟩
    simp only [Matrix.sub_apply, Matrix.transpose_apply]
    by_cases hc : c = c'
    · subst hc
      fin_cases i <;> fin_cases j <;>
        simp [Skips.rotaryPow] <;> ring
    · have h2 : ((c, i) : pl × Fin 2) ≠ (c', j) := fun h => hc (congrArg Prod.fst h)
      rw [Matrix.diagonal_apply_ne _ h2]
      simp [Skips.rotaryPow, hc, Ne.symm hc]
  have h2 : IsUnit ((Skips.rotaryPow ϑ 1 - 1).det * ((Skips.rotaryPow ϑ 1)ᵀ - 1).det) := by
    rw [← Matrix.det_mul, h1, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro x _
    have h3 : Real.cos (ϑ x.1) < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (hϑ.2 x.1).2.le (hϑ.2 x.1).1
      rwa [Real.cos_zero] at this
    exact (by linarith : (0 : ℝ) < 2 - 2 * Real.cos (ϑ x.1)).ne'
  exact isUnit_of_mul_isUnit_left h2

/-- The matrices that commute with `𝓡` commute with its powers. -/
theorem commutesWith_rotary (sees : T → T → Prop) (ϑ : pl → ℝ) (pos : T → ℤ) :
    CommutesWith sees (rotaryKernel ϑ pos) (Skips.rotaryPow ϑ 1) := by
  have h : rotaryKernel ϑ pos = fun t s => Skips.rotaryPow ϑ 1 ^ (pos t - pos s) :=
    funext fun t => funext fun s => rotaryPow_eq_zpow ϑ _
  rw [h]
  exact commutesWith_zpow sees _ pos

/-- With rotary embeddings, a token that attends to itself and to the two tokens before it satisfies
the conditions on the tokens. -/
theorem tokenAt_rotary {sees : T → T → Prop} {pos : T → ℤ} {t : T} (h : SeesTwoBefore sees pos t)
    (ϑ : pl → ℝ) : TokenAt sees (rotaryKernel ϑ pos) (Skips.rotaryPow ϑ 1) t := by
  obtain ⟨h0, ⟨s₁, hs1, h1⟩, s₂, hs2, h2⟩ := h
  refine ⟨h0, s₁, s₂, ?_, ?_, h1, h2, ?_, ?_⟩
  · rintro rfl; omega
  · rintro rfl; omega
  · show Skips.rotaryPow ϑ (pos t - pos s₁) = _
    rw [hs1, sub_sub_cancel]
  · show Skips.rotaryPow ϑ (pos t - pos s₂) = _
    rw [hs2, sub_sub_cancel, rotaryPow_mul]
    rfl

end Rotation

namespace LayerKind

variable {d H pl : Type} [Fintype d] [Fintype H] [Fintype pl] [DecidableEq pl] {ϑ : pl → ℝ}
  {sees : T → T → Prop} [DecidableRel sees] {pos : T → ℤ} {t : T}

/-! ### Attention with rotary embeddings -/

/-- The layer symmetries of attention with rotary embeddings are `d_h + d_h²` for every head. -/
theorem sym_rotaryAttention (hϑ : Angles ϑ) :
    (rotaryAttention sees H pl ϑ pos).sym
      = Fintype.card H * (2 * Fintype.card pl + (2 * Fintype.card pl) ^ 2) := by
  show Fintype.card H * (Module.finrank ℝ (Skips.commutant (Skips.rotaryPow ϑ 1))
    + Fintype.card (pl × Fin 2) ^ 2) = _
  rw [finrank_commutant_rotary hϑ, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm _ 2]

/-- **The scope of Appendix A for attention with rotary embeddings:** `d_h ≤ d ≤ H d_h`, and the
token `t` attends to itself and to the two tokens before it. -/
theorem scope_rotaryAttention (hd : 2 ≤ Fintype.card d) (h1 : 2 * Fintype.card pl ≤ Fintype.card d)
    (h2 : Fintype.card d ≤ Fintype.card H * (2 * Fintype.card pl))
    (ht : SeesTwoBefore sees pos t) : (rotaryAttention sees H pl ϑ pos).Scope d t := by
  have hc : Fintype.card (pl × Fin 2) = 2 * Fintype.card pl := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  have hpl : Nonempty pl := by
    rw [← Fintype.card_pos_iff]
    by_contra h0
    simp only [Nat.eq_zero_of_not_pos h0, Nat.mul_zero] at h2
    omega
  refine ⟨hc.trans_le h1, h2.trans_eq (by rw [hc]), tokenAt_rotary ht ϑ, ?_,
    commutesWith_rotary sees ϑ pos, fun r s _ => rotaryPow_ne_zero ϑ _⟩
  exact Normalization.Passes.isUnit_det (ν := .rms 1) (rotary_mem_orthogonalGroup ϑ)

/-! ### Attention without rotary embeddings -/

/-- The layer symmetries of attention without rotary embeddings are `2 d_h²` for every head. -/
theorem sym_plainAttention {dh : Type} [Fintype dh] [DecidableEq dh] :
    (plainAttention sees H dh).sym = Fintype.card H * (2 * Fintype.card dh ^ 2) := by
  show Fintype.card H * (Module.finrank ℝ (Skips.commutant (1 : Matrix dh dh ℝ))
    + Fintype.card dh ^ 2) = _
  rw [Skips.finrank_commutant_one, two_mul]

/-- **The scope of Appendix A for attention without rotary embeddings:** `d_h ≤ d ≤ H d_h`, and the
token `t` attends to itself and to another token. -/
theorem scope_plainAttention {dh : Type} [Fintype dh] [DecidableEq dh] (hd : 2 ≤ Fintype.card d)
    (h1 : Fintype.card dh ≤ Fintype.card d)
    (h2 : Fintype.card d ≤ Fintype.card H * Fintype.card dh) (ht : sees t t)
    (hs : ∃ s, s ≠ t ∧ sees t s) : (plainAttention sees H dh).Scope d t := by
  have hdh : Nonempty dh := by
    rw [← Fintype.card_pos_iff]
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.mul_zero] at h2
    omega
  obtain ⟨s, hs, hts⟩ := hs
  refine ⟨h1, h2, ⟨ht, s, s, hs, hs, hts, hts, rfl, (Matrix.one_mul 1).symm⟩, ?_, ?_,
    fun _ _ _ => one_ne_zero⟩
  · rw [Matrix.det_one]
    exact isUnit_one
  · intro Γ _ _ _ _
    rw [Matrix.mul_one, Matrix.one_mul]

/-! ### Latent attention -/

variable {dh dc dq : Type} [Fintype dh] [DecidableEq dh] [Fintype dc] [DecidableEq dc] [Fintype dq]
  [DecidableEq dq] {ν ν' : Normalization}

/-- **The layer symmetries of latent attention are the numbers of Proposition 1:**
`d_c² + d_c'² + 2 H d_h² + d_R`, or `d_c (d_c - 1)/2 + d_c' (d_c' - 1)/2 + 2 H d_h² + d_R` for
latents with RMSNorm. Here every latent has its own normalization. -/
theorem sym_latentAttention (hϑ : Angles ϑ) :
    (latentAttention sees H dh dc dq pl ϑ pos ν ν').sym
      = ν.dim (Fintype.card dc) + ν'.dim (Fintype.card dq)
        + 2 * Fintype.card H * Fintype.card dh ^ 2 + 2 * Fintype.card pl := by
  show ν.dim (Fintype.card dc) + ν'.dim (Fintype.card dq) + 2 * Fintype.card H * Fintype.card dh ^ 2
    + Module.finrank ℝ (Skips.commutant (Skips.rotaryPow ϑ 1)) = _
  rw [finrank_commutant_rotary hϑ]

/-- **The scope of Appendix A for latent attention:** `d_h ≤ d ≤ H d_h`, `d_h ≤ min(d_c, d_c')`,
`2 ≤ d_R ≤ d_c' ≤ d`, `d_c + d_R ≤ d`, `ε > 0`, and the token `t` attends to itself and to the two
tokens before it. -/
theorem scope_latentAttention (hϑ : Angles ϑ)
    (h2 : Fintype.card dh ≤ Fintype.card dc) (h3 : Fintype.card dh ≤ Fintype.card dq)
    (h4 : 2 ≤ 2 * Fintype.card pl) (h5 : 2 * Fintype.card pl ≤ Fintype.card dq)
    (h6 : Fintype.card dq ≤ Fintype.card d)
    (h7 : Fintype.card dc + 2 * Fintype.card pl ≤ Fintype.card d)
    (h8 : Fintype.card d ≤ Fintype.card H * Fintype.card dh) (hν : ν.Pos) (hν' : ν'.Pos)
    (ht : SeesTwoBefore sees pos t) :
    (latentAttention sees H dh dc dq pl ϑ pos ν ν').Scope d t := by
  have hc : Fintype.card (pl × Fin 2) = 2 * Fintype.card pl := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  exact ⟨h2, h3, h4.trans_eq hc.symm, hc.trans_le h5, h6, by rw [hc]; exact h7, h8, hν, hν',
    tokenAt_rotary ht ϑ, rotary_mem_orthogonalGroup ϑ, isUnit_rotary_sub_one hϑ,
    commutesWith_rotary sees ϑ pos⟩

/-- **The layer symmetries of latent attention without query compression:** `d_c² + 2 H d_h² + d_R`,
or `d_c (d_c - 1)/2 + 2 H d_h² + d_R` for a latent with RMSNorm. -/
theorem sym_directLatentAttention (hϑ : Angles ϑ) :
    (directLatentAttention sees H dh dc pl ϑ pos ν).sym
      = ν.dim (Fintype.card dc) + 2 * Fintype.card H * Fintype.card dh ^ 2
        + 2 * Fintype.card pl := by
  show ν.dim (Fintype.card dc) + 2 * Fintype.card H * Fintype.card dh ^ 2
    + Module.finrank ℝ (Skips.commutant (Skips.rotaryPow ϑ 1)) = _
  rw [finrank_commutant_rotary hϑ]

/-- **The scope of Appendix A for latent attention without query compression,** the case
`d_c' = d`: `d_h ≤ d ≤ H d_h`, `d_h ≤ d_c`, `2 ≤ d_R`, `d_c + d_R ≤ d`, `ε > 0`, and the token `t`
attends to itself and to the two tokens before it. -/
theorem scope_directLatentAttention (hϑ : Angles ϑ)
    (h2 : Fintype.card dh ≤ Fintype.card dc) (h4 : 2 ≤ 2 * Fintype.card pl)
    (h7 : Fintype.card dc + 2 * Fintype.card pl ≤ Fintype.card d)
    (h8 : Fintype.card d ≤ Fintype.card H * Fintype.card dh) (hν : ν.Pos)
    (ht : SeesTwoBefore sees pos t) :
    (directLatentAttention sees H dh dc pl ϑ pos ν).Scope d t := by
  have hc : Fintype.card (pl × Fin 2) = 2 * Fintype.card pl := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  exact ⟨h2, h4.trans_eq hc.symm, by rw [hc]; exact h7, h8, hν, tokenAt_rotary ht ϑ,
    rotary_mem_orthogonalGroup ϑ, isUnit_rotary_sub_one hϑ, commutesWith_rotary sees ϑ pos⟩

end LayerKind

end HyperLatent
