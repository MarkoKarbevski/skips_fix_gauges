import SkipsLean.Dimension.UpperBoundAttention
import SkipsLean.Symmetry.AttentionPosHeads

/-!
# The upper bounds for networks of attention blocks with a position kernel

Note "Rotary and additive position encodings: the functional dimension of residual networks"
(12 December 2026), Section 2, "The layer symmetries" ("a head has layer symmetries of dimension
`c_R + d_h²`, and we write `s_R` for their total over the heads of the network"), and Section 6:
"The upper bound in Lemma A.27 and the bound of Theorem A.17 for the skipless network count
symmetries that move generic parameters in independent directions; with rotary embeddings these
are the directions of Step 1."

Stated here for `Arch.attentionPos sees χ H dh K b` (`Network/AttentionPos.lean`), any mask, any
position bias, and a position kernel `K` such that, in every block `ℓ`, every matrix that commutes
with a given `d_h × d_h` matrix `R ℓ` commutes with `K ℓ t s` whenever `t` sees `s` (rotary
embeddings with the rotation `R ℓ`; no kernel, with `R ℓ = 1`). With `c_ℓ` the dimension of the
commutant of `R ℓ` and `s = ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`: the bounds of
`Dimension/UpperBoundAttention.lean` with this `s`, at one parameter under the same rank
conditions and at almost every parameter, without normalization and under pre-RMSNorm (any `ε`).
The parameters are those of `Arch.attention`, carried by `Params.toPos`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {sees : T → T → Prop} [DecidableRel sees]
variable {H dh : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)]
variable (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)
variable (R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ)


/-- Helper (the twin's `headDirQKLin_uba`): `Γ ↦ headDirQK θ Γ` is linear. -/
private noncomputable def headDirQKLin_ubp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut where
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

/-- Helper (the twin's `headDirVOLin_uba`): `Γ' ↦ headDirVO θ Γ'` is linear. -/
private noncomputable def headDirVOLin_ubp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) →ₗ[ℝ]
      Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut where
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

/-- Helper: the inclusion of the families of matrices `Γ ℓ i` of the commutants `C(R ℓ)` into
all families of `d_h × d_h` matrices. -/
private def commIncl_ubp :
    (∀ ℓ, H ℓ → commutant (R ℓ)) →ₗ[ℝ] (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) where
  toFun Γ ℓ i := (Γ ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the inclusion of the commuting families is injective. -/
private theorem commIncl_injective_ubp : Function.Injective (commIncl_ubp (H := H) R) :=
  fun _ _ h => funext fun ℓ => funext fun i => Subtype.ext (congrFun (congrFun h ℓ) i)

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the head directions `(Γ, Γ')`, with `Γ ℓ i ∈ C(R ℓ)`, form a space of dimension
`∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`. -/
private theorem finrank_heads_ubp :
    Module.finrank ℝ ((∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ))
      = ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2) := by
  -- `∑_ℓ H_ℓ c_ℓ` for the first factor and `∑_ℓ H_ℓ d_{h,ℓ}²` for the second
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self, mul_one,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, sq, mul_add, Finset.sum_add_distrib]

/-- Helper: the head directions with a position kernel, `(Γ, Γ') ↦ headDirQK θ Γ + headDirVO θ Γ'`
read as parameters of `Arch.attentionPos`, for `Γ ℓ i ∈ C(R ℓ)`. -/
private noncomputable def headLin_ubp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    ((∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)) →ₗ[ℝ]
      Params (Arch.attentionPos sees χ H dh K b) dIn dOut :=
  (Params.posEquiv K b).toLinearMap ∘ₗ
    ((headDirQKLin_ubp θ).coprod (headDirVOLin_ubp θ)) ∘ₗ
      (commIncl_ubp R).prodMap LinearMap.id

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the value of `headLin_ubp`. -/
private theorem headLin_apply_ubp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (p : (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)) :
    headLin_ubp K b R θ p = (headDirQK θ (commIncl_ubp R p.1) + headDirVO θ p.2).toPos K b :=
  rfl

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: `toPos` is additive. -/
private theorem toPos_add_ubp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (x y : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut) :
    (x + y).toPos K b = x.toPos K b + y.toPos K b :=
  (Params.posEquiv K b).map_add x y

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the change-of-basis direction at `θ.toPos K b` is that at `θ`, read with the
kernel. -/
private theorem cobDir_toPos_ubp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (X : Fin (L + 1) → Matrix d d ℝ) :
    cobDir (θ.toPos K b) X = (cobDir θ X).toPos K b := by
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
    simp only [cobDir, Params.toPos_E, Params.toPos_read, Params.toPos_write, Params.toPos_D]

omit [DecidableEq d] in
/-- Helper: the head directions are flat when `hcomm` holds: `Γ ℓ i ∈ C(R ℓ)` commutes with the
kernel at the seen pairs. -/
private theorem headLin_mem_flat_ubp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (S : Fin L → Matrix d d ℝ)
    (p : (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)) :
    headLin_ubp K b R θ p ∈ flat (Arch.attentionPos sees χ H dh K b) S (θ.toPos K b) := by
  rw [headLin_apply_ubp, toPos_add_ubp]
  exact Submodule.add_mem _
    (headDirQK_toPos_mem_flat K b θ S _ fun ℓ i t s hts => hcomm ℓ _ (p.1 ℓ i).2 t s hts)
    (headDirVO_toPos_mem_flat K b θ S p.2)

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: the head directions leave `E` alone. -/
private theorem headLin_E_ubp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (p : (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)) :
    (headLin_ubp K b R θ p).E = 0 := by
  rw [headLin_apply_ubp, Params.toPos_E]
  exact add_zero (0 : Matrix dIn d ℝ)

/-- Helper (the private `cancel_left_of_rank_ubs` of `Residual/UpperBoundSymmetries.lean`): a
matrix `M` of rank equal to its number of columns cancels on the left. -/
private theorem cancel_left_of_rank_ubp {m n k : Type*} [Fintype n] (M : Matrix m n ℝ)
    (hM : M.rank = Fintype.card n) {X Y : Matrix n k ℝ} (h : M * X = M * Y) : X = Y := by
  -- `v ↦ M v` is injective: `rank M + dim ker M = card n`
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at this
    rw [Matrix.rank] at hM
    omega
  -- compare `X` and `Y` column by column
  ext i j
  have hcol : M.mulVecLin (fun l => X l j) = M.mulVecLin (fun l => Y l j) := by
    funext p
    have := congrFun (congrFun h p) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  exact congrFun (hinj hcol) i

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (the twin's `headDirLin_injective_uba`): if the query and the value matrix of every
head have rank `d_h`, the direction `headDirQK θ Γ + headDirVO θ Γ'` determines `Γ` and `Γ'`. -/
private theorem headDirLin_injective_ubp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ)) :
    Function.Injective ((headDirQKLin_ubp θ).coprod (headDirVOLin_ubp θ)) := by
  rintro ⟨Γ, Γ'⟩ ⟨Δ, Δ'⟩ h
  have h' : headDirQK θ Γ + headDirVO θ Γ' = headDirQK θ Δ + headDirVO θ Δ' := h
  -- the entry `(a, p)` of the read of block `ℓ`
  have hr : ∀ ℓ a p, (headDirQK θ Γ + headDirVO θ Γ').read ℓ a p
      = (headDirQK θ Δ + headDirVO θ Δ').read ℓ a p := fun ℓ a p => by rw [h']
  refine Prod.ext ?_ ?_ <;> funext ℓ i
  · -- the query columns of head `i`: `W_{Q,i} Γ_i = W_{Q,i} Δ_i`, and `W_{Q,i}` has rank `d_h`
    refine cancel_left_of_rank_ubp _ (hQ ℓ i) (Matrix.ext fun a k => ?_)
    have := hr ℓ a (i, Sum.inl k)
    simp only [Params.add_read, Matrix.add_apply, headDirQK, headDirVO, Matrix.of_apply,
      add_zero] at this
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id] using this
  · -- the value columns of head `i`: `W_{V,i} Γ'_i = W_{V,i} Δ'_i`
    refine cancel_left_of_rank_ubp _ (hV ℓ i) (Matrix.ext fun a k => ?_)
    have := hr ℓ a (i, Sum.inr (Sum.inr k))
    simp only [Params.add_read, Matrix.add_apply, headDirQK, headDirVO, Matrix.of_apply,
      zero_add] at this
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id] using this

omit [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: under the rank conditions on the heads, the head directions determine `(Γ, Γ')`. -/
private theorem headLin_injective_ubp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ)) :
    Function.Injective (headLin_ubp K b R θ) :=
  -- a composition of injective maps
  (Params.posEquiv K b).injective.comp ((headDirLin_injective_ubp θ hQ hV).comp
    ((commIncl_injective_ubp R).prodMap Function.injective_id))

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper (Lemma B.1 with a position kernel): if `E` and every write have rank `d` and the query
and the value matrix of every head have rank `d_h`, the direction
`cobDir (θ.toPos K b) X + headLin_ubp K b R θ p` determines `X` and `p`. -/
private theorem cobDir_add_headLin_injective_ubp {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (hE : θ.E.rank = Fintype.card d) (hw : ∀ ℓ, (θ.write ℓ).rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ))
    {X Y : Fin (L + 1) → Matrix d d ℝ}
    {p q : (∀ ℓ, H ℓ → commutant (R ℓ)) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ)}
    (h : cobDir (θ.toPos K b) X + headLin_ubp K b R θ p
      = cobDir (θ.toPos K b) Y + headLin_ubp K b R θ q) :
    X = Y ∧ p = q := by
  -- both sides are directions at `θ` read with the kernel; `toPos` is injective
  rw [headLin_apply_ubp, headLin_apply_ubp, cobDir_toPos_ubp, cobDir_toPos_ubp,
    ← toPos_add_ubp, ← toPos_add_ubp, ← add_assoc, ← add_assoc] at h
  have h2 := congrArg (Params.ofPos (K := K) (b := b)) h
  rw [Params.ofPos_toPos, Params.ofPos_toPos] at h2
  -- Lemma B.1 for `Arch.attention`, then the inclusion of the commutants is injective
  have h3 : ((X, commIncl_ubp R p.1, p.2) : (Fin (L + 1) → Matrix d d ℝ)
        × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ) × (∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ))
      = (Y, commIncl_ubp R q.1, q.2) :=
    cobDir_add_headDirQK_add_headDirVO_injective θ hE hw hQ hV h2
  simp only [Prod.mk.injEq] at h3
  exact ⟨h3.1, Prod.ext (commIncl_injective_ubp R h3.2.1) h3.2.2⟩

/-- Helper (the twin's `funDim_add_le_of_cobConst_add_uba`): the bound from one change of basis
and the symmetries inside the blocks. Let `ι : W → Matrix d d ℝ` be linear and injective, and
`ρ : V → Params` linear and injective with `E` component `0`. If the directions
`cobDir θ (fun _ => ι w)` and `ρ v` are flat and `E` has rank `d`, then
`fd ≤ P - dim W - dim V`. -/
private theorem funDim_add_le_of_cobConst_add_ubp {A : Arch T d L} (θ : Params A dIn dOut)
    {W V : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (ι : W →ₗ[ℝ] Matrix d d ℝ) (hι : Function.Injective ι)
    (ρ : V →ₗ[ℝ] Params A dIn dOut) (hρ : Function.Injective ρ) (hρE : ∀ v, (ρ v).E = 0)
    (hE : θ.E.rank = Fintype.card d)
    (hcob : ∀ w, cobDir θ (fun _ => ι w) ∈ flat A 1 θ) (hflat : ∀ v, ρ v ∈ flat A 1 θ) :
    funDim A 1 θ + (Module.finrank ℝ W + Module.finrank ℝ V)
      ≤ Module.finrank ℝ (Params A dIn dOut) := by
  -- the linear map `(w, v) ↦ cobDir θ (fun _ => ι w) + ρ v`
  let Φ : W × V →ₗ[ℝ] Params A dIn dOut :=
    ((cobDirLin θ).comp (LinearMap.pi fun _ : Fin (L + 1) => ι)).coprod ρ
  have hΦ : ∀ w v, Φ (w, v) = cobDir θ (fun _ => ι w) + ρ v := fun _ _ => rfl
  -- its directions are flat, since both summands are
  have hV : LinearMap.range Φ ≤ flat A 1 θ := by
    rintro _ ⟨⟨w, v⟩, rfl⟩
    rw [hΦ]
    exact Submodule.add_mem _ (hcob w) (hflat v)
  -- it is injective: the `E` component `E ι(w)` gives `w`, since `E` has rank `d`; then `ρ v`
  -- gives `v`
  have hinj : Function.Injective Φ := by
    rintro ⟨w, v⟩ ⟨w', v'⟩ h
    rw [hΦ, hΦ] at h
    have h0 : θ.E * ι w = θ.E * ι w' := by
      have hE0 := congrArg Params.E h
      rw [Params.add_E, Params.add_E, hρE, hρE, add_zero, add_zero] at hE0
      exact hE0
    obtain rfl : w = w' := hι (cancel_left_of_rank_ubp θ.E hE h0)
    exact Prod.ext rfl (hρ (add_left_cancel h))
  have h := funDim_add_finrank_le_of_le_flat' θ _ hV
  rwa [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod] at h

/-- Helper (the twin's `ae_rank_E_uba`): at generic parameters `E` has rank `d`, when
`d_in ≥ d`. -/
private theorem ae_rank_E_ubp {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, θ.E.rank = Fintype.card d := by
  -- `d` rows `ρ` of `E`, invertible at generic parameters
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hdIn
  filter_upwards [ae_isUnit_det_submatrix μ] with θ hθ
  have h1 : (θ.E.submatrix ρ id).rank = Fintype.card d :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (hθ.2.2.1 ρ))
  have h2 := Matrix.rank_submatrix_le θ.E ρ id
  have h3 := Matrix.rank_le_card_width θ.E
  omega

/-- **The upper bound without skips, without normalization, under the rank conditions:**
`fd + ((L + 1) d² + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)) ≤ P`. -/
theorem funDim_add_le_skipless_attentionPos
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hE : θ.E.rank = Fintype.card d) (hw : ∀ ℓ, (θ.write ℓ).rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ)) :
    funDim (Arch.attentionPos sees id H dh K b) 0 (θ.toPos K b)
        + ((L + 1) * Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      ≤ Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut) := by
  -- the linear map `(X, Γ, Γ') ↦ cobDir X + headDirQK Γ + headDirVO Γ'` at `θ.toPos K b`, with
  -- `Γ ℓ i` in the commutant of `R ℓ`
  let Φ := (cobDirLin (θ.toPos K b)).coprod (headLin_ubp K b R θ)
  -- its directions are flat, since both summands are
  have hflat : LinearMap.range Φ
      ≤ flat (Arch.attentionPos sees id H dh K b) 0 (θ.toPos K b) := by
    rintro _ ⟨p, rfl⟩
    rw [LinearMap.coprod_apply]
    exact Submodule.add_mem _ (cobDir_mem_flat_skipless' (θ.toPos K b) rfl p.1)
      (headLin_mem_flat_ubp K b R hcomm θ 0 p.2)
  -- it is injective (Lemma B.1)
  have hinj : Function.Injective Φ := by
    rintro ⟨X, p⟩ ⟨Y, q⟩ h
    rw [LinearMap.coprod_apply, LinearMap.coprod_apply, cobDirLin_apply, cobDirLin_apply] at h
    obtain ⟨rfl, rfl⟩ := cobDir_add_headLin_injective_ubp K b R θ hE hw hQ hV h
    rfl
  -- the domain has dimension `(L + 1) d² + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`
  have h := funDim_add_finrank_le_of_le_flat' (θ.toPos K b) _ hflat
  rwa [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, finrank_cobDomain,
    finrank_heads_ubp] at h

/-- **The upper bound with identity skips, without normalization, under the rank conditions:**
`fd + (d² + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)) ≤ P`. -/
theorem funDim_add_le_residual_attentionPos
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (θ : Params (Arch.attention (T := T) (d := d) sees id H dh) dIn dOut)
    (hE : θ.E.rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ)) :
    funDim (Arch.attentionPos sees id H dh K b) 1 (θ.toPos K b)
        + (Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      ≤ Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut) := by
  -- the flat directions `cobDir (fun _ => X) + headLin_ubp p` at `θ.toPos K b`, of dimension
  -- `d² + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`
  have hE' : (θ.toPos K b).E.rank = Fintype.card d := by rw [Params.toPos_E]; exact hE
  have h := funDim_add_le_of_cobConst_add_ubp (θ.toPos K b) LinearMap.id Function.injective_id
    (headLin_ubp K b R θ) (headLin_injective_ubp K b R θ hQ hV) (headLin_E_ubp K b R θ) hE'
    (fun X => cobDir_const_mem_flat_residual' (θ.toPos K b) rfl X)
    (headLin_mem_flat_ubp K b R hcomm θ 1)
  rwa [Module.finrank_matrix, Module.finrank_self, mul_one, ← sq, finrank_heads_ubp] at h

/-- **The upper bound without skips under pre-RMSNorm, under the rank conditions:**
`fd + ((L + 1) d (d − 1)/2 + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)) ≤ P`, for every `ε`. -/
theorem funDim_add_le_skipless_attentionPos_rmsNorm (ε : ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (θ : Params (Arch.attention (T := T) (d := d) sees (rmsNorm ε) H dh) dIn dOut)
    (hE : θ.E.rank = Fintype.card d) (hw : ∀ ℓ, (θ.write ℓ).rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ)) :
    funDim (Arch.attentionPos sees (rmsNorm ε) H dh K b) 0 (θ.toPos K b)
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      ≤ Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) dIn dOut) := by
  -- the linear map `(X, Γ, Γ') ↦ cobDir X + headDirQK Γ + headDirVO Γ'` at `θ.toPos K b`, with
  -- antisymmetric `X_ℓ` and `Γ ℓ i` in the commutant of `R ℓ`
  let Φ := ((cobDirLin (θ.toPos K b)).comp
      (LinearMap.compLeft (antisymmetric d).subtype (Fin (L + 1)))).coprod
    (headLin_ubp K b R θ)
  -- its directions are flat, since both summands are
  have hflat : LinearMap.range Φ
      ≤ flat (Arch.attentionPos sees (rmsNorm ε) H dh K b) 0 (θ.toPos K b) := by
    rintro _ ⟨p, rfl⟩
    rw [LinearMap.coprod_apply]
    exact Submodule.add_mem _
      (cobDir_mem_flat_skipless_rmsNorm' (θ.toPos K b) ε rfl (fun ℓ => (p.1 ℓ : Matrix d d ℝ))
        fun ℓ => (p.1 ℓ).2)
      (headLin_mem_flat_ubp K b R hcomm θ 0 p.2)
  -- it is injective (Lemma B.1)
  have hinj : Function.Injective Φ := by
    rintro ⟨X, p⟩ ⟨Y, q⟩ h
    have h' : cobDir (θ.toPos K b) (fun ℓ => (X ℓ : Matrix d d ℝ)) + headLin_ubp K b R θ p
        = cobDir (θ.toPos K b) (fun ℓ => (Y ℓ : Matrix d d ℝ)) + headLin_ubp K b R θ q := h
    obtain ⟨h1, rfl⟩ := cobDir_add_headLin_injective_ubp K b R θ hE hw hQ hV h'
    exact Prod.ext (funext fun ℓ => Subtype.ext (congrFun h1 ℓ)) rfl
  -- the domain has dimension `(L + 1) d (d - 1) / 2 + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)`
  have hdim : Module.finrank ℝ (Fin (L + 1) → antisymmetric d)
      = (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) := by
    rw [Module.finrank_pi_fintype (R := ℝ) (ι := Fin (L + 1)) (M := fun _ => antisymmetric d),
      finrank_antisymmetric, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h := funDim_add_finrank_le_of_le_flat' (θ.toPos K b) _ hflat
  rwa [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, hdim, finrank_heads_ubp] at h

/-- **The upper bound with identity skips under pre-RMSNorm, under the rank conditions:**
`fd + (d (d − 1)/2 + ∑_ℓ H_ℓ (c_ℓ + d_{h,ℓ}²)) ≤ P`, for every `ε`. -/
theorem funDim_add_le_residual_attentionPos_rmsNorm (ε : ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (θ : Params (Arch.attention (T := T) (d := d) sees (rmsNorm ε) H dh) dIn dOut)
    (hE : θ.E.rank = Fintype.card d)
    (hQ : ∀ ℓ (i : H ℓ), ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inl k)).rank
      = Fintype.card (dh ℓ))
    (hV : ∀ ℓ (i : H ℓ),
      ((θ.read ℓ).submatrix id fun k : dh ℓ => (i, Sum.inr (Sum.inr k))).rank
        = Fintype.card (dh ℓ)) :
    funDim (Arch.attentionPos sees (rmsNorm ε) H dh K b) 1 (θ.toPos K b)
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      ≤ Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) dIn dOut) := by
  -- the same directions, with `X` antisymmetric
  have hE' : (θ.toPos K b).E.rank = Fintype.card d := by rw [Params.toPos_E]; exact hE
  have h := funDim_add_le_of_cobConst_add_ubp (θ.toPos K b) (antisymmetric d).subtype
    (antisymmetric d).injective_subtype
    (headLin_ubp K b R θ) (headLin_injective_ubp K b R θ hQ hV) (headLin_E_ubp K b R θ) hE'
    (fun X => cobDir_const_mem_flat_residual_rmsNorm' (θ.toPos K b) ε rfl (X : Matrix d d ℝ) X.2)
    (headLin_mem_flat_ubp K b R hcomm θ 1)
  rwa [finrank_antisymmetric, finrank_heads_ubp] at h

/-- **The upper bound without skips, without normalization, at almost every parameter:** for
`d_in ≥ d`, heads of width `d_h ≤ d` and total width `H d_h ≥ d` in every block. -/
theorem ae_funDim_add_le_skipless_attentionPos
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hH : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H dh K b) 0 θ
        + ((L + 1) * Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      ≤ Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut) := by
  -- `Params.ofPos` is a continuous linear equivalence onto the parameters of `Arch.attention`,
  -- so the image of `μ` is Haar and the rank conditions on the heads hold at `θ.ofPos` for
  -- almost every `θ`
  let e := (Params.posEquiv (T := T) (d := d) (sees := sees) (χ := id) (H := H) (dh := dh)
    (dIn := dIn) (dOut := dOut) K b).symm.toContinuousLinearEquiv
  -- the writes have `H_ℓ d_{h,ℓ} ≥ d` rows
  have hw : ∀ ℓ, Fintype.card d
      ≤ Fintype.card ((Arch.attentionPos (T := T) (d := d) sees id H dh K b).w ℓ) := fun ℓ => by
    show Fintype.card d ≤ Fintype.card (H ℓ × dh ℓ)
    rw [Fintype.card_prod]
    exact hH ℓ
  filter_upwards [ae_rank_E_write μ hdIn hw,
    ae_of_ae_map e.continuous.measurable.aemeasurable (ae_rank_QV_uba (μ.map e) hdh)]
    with θ h1 h2
  -- the pointwise bound at `θ.ofPos`, whose `toPos` is `θ`
  have h := funDim_add_le_skipless_attentionPos K b R hcomm (Params.ofPos (K := K) (b := b) θ)
    (by rw [Params.ofPos_E]; exact h1.1) (fun ℓ => by rw [Params.ofPos_write]; exact h1.2 ℓ)
    h2.1 h2.2
  rwa [Params.toPos_ofPos] at h

/-- **The upper bound with identity skips, without normalization, at almost every parameter:**
for `d_in ≥ d` and heads of width `d_h ≤ d`. -/
theorem ae_funDim_add_le_residual_attentionPos
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees id H dh K b) 1 θ
        + (Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      ≤ Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees id H dh K b) dIn dOut) := by
  -- the rank conditions on the heads at `θ.ofPos`, through the continuous linear equivalence
  let e := (Params.posEquiv (T := T) (d := d) (sees := sees) (χ := id) (H := H) (dh := dh)
    (dIn := dIn) (dOut := dOut) K b).symm.toContinuousLinearEquiv
  -- `E` has rank `d` at generic parameters
  filter_upwards [ae_rank_E_ubp μ hdIn,
    ae_of_ae_map e.continuous.measurable.aemeasurable (ae_rank_QV_uba (μ.map e) hdh)]
    with θ h1 h2
  -- the pointwise bound at `θ.ofPos`, whose `toPos` is `θ`
  have h := funDim_add_le_residual_attentionPos K b R hcomm (Params.ofPos (K := K) (b := b) θ)
    (by rw [Params.ofPos_E]; exact h1) h2.1 h2.2
  rwa [Params.toPos_ofPos] at h

/-- **The upper bound without skips under pre-RMSNorm, at almost every parameter.** -/
theorem ae_funDim_add_le_skipless_attentionPos_rmsNorm (ε : ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure
      (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hH : ∀ ℓ, Fintype.card d ≤ Fintype.card (H ℓ) * Fintype.card (dh ℓ)) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees (rmsNorm ε) H dh K b) 0 θ
        + ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      ≤ Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) dIn dOut) := by
  -- the rank conditions on the heads at `θ.ofPos`, through the continuous linear equivalence
  let e := (Params.posEquiv (T := T) (d := d) (sees := sees) (χ := rmsNorm ε) (H := H)
    (dh := dh) (dIn := dIn) (dOut := dOut) K b).symm.toContinuousLinearEquiv
  -- the writes have `H_ℓ d_{h,ℓ} ≥ d` rows
  have hw : ∀ ℓ, Fintype.card d
      ≤ Fintype.card ((Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b).w ℓ) :=
    fun ℓ => by
      show Fintype.card d ≤ Fintype.card (H ℓ × dh ℓ)
      rw [Fintype.card_prod]
      exact hH ℓ
  filter_upwards [ae_rank_E_write μ hdIn hw,
    ae_of_ae_map e.continuous.measurable.aemeasurable (ae_rank_QV_uba (μ.map e) hdh)]
    with θ h1 h2
  -- the pointwise bound at `θ.ofPos`, whose `toPos` is `θ`
  have h := funDim_add_le_skipless_attentionPos_rmsNorm K b R ε hcomm
    (Params.ofPos (K := K) (b := b) θ)
    (by rw [Params.ofPos_E]; exact h1.1) (fun ℓ => by rw [Params.ofPos_write]; exact h1.2 ℓ)
    h2.1 h2.2
  rwa [Params.toPos_ofPos] at h

/-- **The upper bound with identity skips under pre-RMSNorm, at almost every parameter.** -/
theorem ae_funDim_add_le_residual_attentionPos_rmsNorm (ε : ℝ)
    (hcomm : ∀ ℓ (Γ : Matrix (dh ℓ) (dh ℓ) ℝ), Γ * R ℓ = R ℓ * Γ →
      ∀ t s, sees t s → Γ * K ℓ t s = K ℓ t s * Γ)
    (μ : Measure
      (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionPos sees (rmsNorm ε) H dh K b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + ∑ ℓ, Fintype.card (H ℓ)
              * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
      ≤ Module.finrank ℝ
          (Params (Arch.attentionPos (T := T) (d := d) sees (rmsNorm ε) H dh K b) dIn dOut) := by
  -- the rank conditions on the heads at `θ.ofPos`, through the continuous linear equivalence
  let e := (Params.posEquiv (T := T) (d := d) (sees := sees) (χ := rmsNorm ε) (H := H)
    (dh := dh) (dIn := dIn) (dOut := dOut) K b).symm.toContinuousLinearEquiv
  filter_upwards [ae_rank_E_ubp μ hdIn,
    ae_of_ae_map e.continuous.measurable.aemeasurable (ae_rank_QV_uba (μ.map e) hdh)]
    with θ h1 h2
  -- the pointwise bound at `θ.ofPos`, whose `toPos` is `θ`
  have h := funDim_add_le_residual_attentionPos_rmsNorm K b R ε hcomm
    (Params.ofPos (K := K) (b := b) θ) (by rw [Params.ofPos_E]; exact h1) h2.1 h2.2
  rwa [Params.toPos_ofPos] at h
end Skips
