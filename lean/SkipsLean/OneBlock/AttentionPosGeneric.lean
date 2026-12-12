import SkipsLean.OneBlock.AttentionPosStepOne
import SkipsLean.OneBlock.AttentionGeneric

/-!
# One attention block with a position kernel: the conditions hold at generic parameters

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Section 4, proof of Theorem 1 (i), Step 2 (b): "For generic parameters and
generic `z` the vectors `B_i^{(m)} z^⊤` are nonzero and pairwise non-collinear and every `z C_i`
is nonzero, as in the paper: `B_i^{(m)}` is the `B_i` of the paper with the keys
`W_{K,i} (R^m)^⊤`, and `W_{K,i} ↦ W_{K,i} (R^m)^⊤` is a linear bijection of the weights." Step 1
takes "the generic conditions of Step 1 of the paper".

Here, for the parameters of one attention block and an invertible `d_h × d_h` matrix `R` (the
note's rotation; `m = 1` is `R` and `m = 2` is `R * R`): the conditions
`OneBlockGenericAttentionPos θ R` hold at almost every `θ`, for every additive Haar measure on
the parameters, when `d_in, d_out ≥ d ≥ 2`, `d_h ≤ d` and `H d_h ≥ d`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh : Fin 1 → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)]

/-- **The conditions on `θ` in the proof for one attention block with a position kernel:** the
rank conditions of Step 1, and for each of the matrices `M = R` and `M = R * R` some `v` with the
columns `B_i v^⊤` nonzero and pairwise non-collinear and every row `v C_i` nonzero, where
`B_i = E W_{Q,i} M W_{K,i}^⊤ E^⊤ / √d_h`. -/
structure OneBlockGenericAttentionPos
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (R : Matrix (dh 0) (dh 0) ℝ) : Prop where
  ranks : OneBlockRanksAttention θ
  exists_v₁ : ∃ v : dIn → ℝ, (∀ i, attnScoreK θ i R *ᵥ v ≠ 0)
    ∧ (∀ i j, i ≠ j → ∀ r : ℝ, attnScoreK θ i R *ᵥ v ≠ r • (attnScoreK θ j R *ᵥ v))
    ∧ (∀ i, v ᵥ* attnValue θ i ≠ 0)
  exists_v₂ : ∃ v : dIn → ℝ, (∀ i, attnScoreK θ i (R * R) *ᵥ v ≠ 0)
    ∧ (∀ i j, i ≠ j → ∀ r : ℝ,
        attnScoreK θ i (R * R) *ᵥ v ≠ r • (attnScoreK θ j (R * R) *ᵥ v))
    ∧ (∀ i, v ᵥ* attnValue θ i ≠ 0)

/-- Helper: the parameters with the key matrix `W_{K,i}` of every head replaced by
`W_{K,i} M^⊤`: the key column `k` becomes `∑ k', W_K[·, k'] M k k'`; all else is unchanged. -/
private def keyMap_t5 (M : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) :
    Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut where
  E := θ.E
  read ℓ := Matrix.of fun a p => Sum.elim (fun k => θ.read ℓ a (p.1, Sum.inl k))
    (Sum.elim (fun k => ∑ k', θ.read ℓ a (p.1, Sum.inr (Sum.inl k')) * M ℓ k k')
      (fun k => θ.read ℓ a (p.1, Sum.inr (Sum.inr k)))) p.2
  write := θ.write
  D := θ.D

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: replacing the keys by `M'` and then by `M` replaces them by `M M'`. -/
private theorem keyMap_comp_t5 (M M' : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) :
    keyMap_t5 M (keyMap_t5 M' θ) = keyMap_t5 (fun ℓ => M ℓ * M' ℓ) θ := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun _ => rfl) rfl
  ext a ⟨i, k | k | k⟩
  · rfl
  · simp only [keyMap_t5, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.mul_apply,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring)
  · rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: replacing the keys by `1` changes nothing. -/
private theorem keyMap_one_t5
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) :
    keyMap_t5 (fun _ => 1) θ = θ := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun _ => rfl) rfl
  ext a ⟨i, k | k | k⟩
  · rfl
  · simp [keyMap_t5, Matrix.one_apply]
  · rfl

/-- Helper: the key replacement is linear. -/
private def keyLin_t5 (M : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ) :
    Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut where
  toFun := keyMap_t5 M
  map_add' θ η := by
    refine Params.ext' rfl (fun ℓ => ?_) (fun _ => rfl) rfl
    ext a ⟨i, k | k | k⟩
    · rfl
    · simp [keyMap_t5, add_mul, Finset.sum_add_distrib]
    · rfl
  map_smul' c θ := by
    refine Params.ext' rfl (fun ℓ => ?_) (fun _ => rfl) rfl
    ext a ⟨i, k | k | k⟩
    · rfl
    · simp [keyMap_t5, Finset.mul_sum, mul_assoc]
    · rfl

/-- Helper: for an invertible family `M`, the key replacement is a continuous linear
equivalence (its inverse replaces the keys by `M⁻¹`). -/
private noncomputable def keyCLE_t5 (M M' : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)
    (h1 : ∀ ℓ, M ℓ * M' ℓ = 1) (h2 : ∀ ℓ, M' ℓ * M ℓ = 1) :
    Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut ≃L[ℝ]
      Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut :=
  (LinearEquiv.ofLinearMap (keyLin_t5 M) (keyLin_t5 M')
    (LinearMap.ext fun θ => by
      show keyMap_t5 M (keyMap_t5 M' θ) = θ
      rw [keyMap_comp_t5]; simp only [h1]; exact keyMap_one_t5 θ)
    (LinearMap.ext fun θ => by
      show keyMap_t5 M' (keyMap_t5 M θ) = θ
      rw [keyMap_comp_t5]; simp only [h2]; exact keyMap_one_t5 θ)).toContinuousLinearEquiv

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: after the key replacement by the family `Pi.single 0 M`, the score matrix `B_i` is
`attnScoreK θ i M` and the value matrix `C_i` is unchanged. -/
private theorem keyMap_score_t5 (M : Matrix (dh 0) (dh 0) ℝ)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut) (i : H 0) :
    attnScore (keyMap_t5 (Pi.single (M := fun ℓ => Matrix (dh ℓ) (dh ℓ) ℝ) 0 M) θ) i
      = attnScoreK θ i M ∧
    attnValue (keyMap_t5 (Pi.single (M := fun ℓ => Matrix (dh ℓ) (dh ℓ) ℝ) 0 M) θ) i
      = attnValue θ i := by
  -- the key matrix becomes `W_K M^⊤`, the query matrix is unchanged
  have hK : attnK (keyMap_t5 (Pi.single (M := fun ℓ => Matrix (dh ℓ) (dh ℓ) ℝ) 0 M) θ) i
      = attnK θ i * Mᵀ := by
    ext a k
    simp [keyMap_t5, Matrix.mul_apply]
  have hQ : attnQ (keyMap_t5 (Pi.single (M := fun ℓ => Matrix (dh ℓ) (dh ℓ) ℝ) 0 M) θ) i
      = attnQ θ i := rfl
  refine ⟨?_, rfl⟩
  rw [attnScore, attnScoreK, hK, hQ, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]
  rfl

/-- Helper: for an invertible `M`, at almost every `θ` some `v` has the `attnScoreK θ i M v^⊤`
nonzero and pairwise non-collinear and every `v C_i` nonzero: `OneBlockGenericAttention` at the
parameters with the keys `W_{K,i} M^⊤`, which are generic as the key replacement is a linear
bijection. -/
private theorem ae_exists_v_t5
    (μ : Measure (Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (M : Matrix (dh 0) (dh 0) ℝ) (hM : IsUnit M.det) :
    ∀ᵐ θ ∂μ, ∃ v : dIn → ℝ, (∀ i, attnScoreK θ i M *ᵥ v ≠ 0)
      ∧ (∀ i j, i ≠ j → ∀ r : ℝ, attnScoreK θ i M *ᵥ v ≠ r • (attnScoreK θ j M *ᵥ v))
      ∧ (∀ i, v ᵥ* attnValue θ i ≠ 0) := by
  -- the families `M` and `M⁻¹` on the one block, inverse to each other
  let F := Pi.single (M := fun ℓ => Matrix (dh ℓ) (dh ℓ) ℝ) 0 M
  let F' := Pi.single (M := fun ℓ => Matrix (dh ℓ) (dh ℓ) ℝ) 0 M⁻¹
  have h1 : ∀ ℓ, F ℓ * F' ℓ = 1 := fun ℓ => by
    obtain rfl := Subsingleton.elim ℓ 0
    simp only [F, F', Pi.single_eq_same]
    exact Matrix.mul_nonsing_inv _ hM
  have h2 : ∀ ℓ, F' ℓ * F ℓ = 1 := fun ℓ => by
    obtain rfl := Subsingleton.elim ℓ 0
    simp only [F, F', Pi.single_eq_same]
    exact Matrix.nonsing_inv_mul _ hM
  -- the key replacement `Ψ_M` is a continuous linear equivalence, so `μ.map Ψ_M` is Haar and
  -- the conditions of `OneBlockGenericAttention` hold at `Ψ_M θ` for almost every `θ`
  let L := keyCLE_t5 (T := T) (d := d) (sees := sees) (H := H) (dIn := dIn) (dOut := dOut)
    F F' h1 h2
  have hg := ae_oneBlockGenericAttention (μ.map L) hd hdIn hdOut hdh hH
  filter_upwards [ae_of_ae_map L.continuous.measurable.aemeasurable hg] with θ hθ
  -- at `Ψ_M θ` the score matrix is `attnScoreK θ i M` and the value matrix is unchanged
  obtain ⟨v, ha, hb, hc⟩ := hθ.exists_v
  have hS := keyMap_score_t5 M θ
  refine ⟨v, fun i => ?_, fun i j hij r => ?_, fun i => ?_⟩
  · rw [← (hS i).1]; exact ha i
  · rw [← (hS i).1, ← (hS j).1]; exact hb i j hij r
  · rw [← (hS i).2]; exact hc i

/-- **The conditions hold at generic parameters:** for `d_in, d_out ≥ d ≥ 2`, `d_h ≤ d`,
`H d_h ≥ d` and an invertible `R`, at almost every `θ`. -/
theorem ae_oneBlockGenericAttentionPos
    (μ : Measure (Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : Fintype.card (dh 0) ≤ Fintype.card d)
    (hH : Fintype.card d ≤ Fintype.card (H 0) * Fintype.card (dh 0))
    (R : Matrix (dh 0) (dh 0) ℝ) (hR : IsUnit R.det) :
    ∀ᵐ θ ∂μ, OneBlockGenericAttentionPos θ R := by
  -- the rank conditions from `OneBlockGenericAttention θ`; the clauses for `R` and `R * R`
  -- (invertible: `det (R R) = det R det R`) from the key replacements
  have hRR : IsUnit (R * R).det := by rw [Matrix.det_mul]; exact hR.mul hR
  filter_upwards [ae_oneBlockGenericAttention μ hd hdIn hdOut hdh hH,
    ae_exists_v_t5 μ hd hdIn hdOut hdh hH R hR,
    ae_exists_v_t5 μ hd hdIn hdOut hdh hH (R * R) hRR] with θ h0 h1 h2
  exact ⟨h0.ranks, h1, h2⟩

end Skips
