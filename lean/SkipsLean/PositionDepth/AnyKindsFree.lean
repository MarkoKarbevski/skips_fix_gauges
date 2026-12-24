import SkipsLean.PositionDepth.AnyKinds
import SkipsLean.PositionDepth.MixedUpper

/-!
# Lemma B.1 for networks that mix every kind of block

Paper (dimension paper), Lemma B.1 (Locally free action): "Without normalization or under
pre-RMSNorm, consider a network whose blocks are `tanh`, GELU, ReLU, ReLU² or gated blocks with at
least `d_model` hidden units, or attention blocks whose heads have width `d_h ≤ d_model` and total
width `H d_h ≥ d_model`. If `d_in ≥ d_model`, then at generic parameters the changes of basis and
the symmetries inside the blocks act locally freely", that is, "no continuous family of them, other
than the identity, fixes `θ`". In Lean more: at almost every `θ` only the identity fixes `θ`, among
all `G_ℓ ∈ GL(d)` and all elements of `AnyBlockSpec.Inside` (`ae_act_eq_self`), for blocks of any
kinds in any order. `ae_act_eq_self_rmsNorm_zero` is the case `ε = 0` of Appendix D.1 ("By the
argument of Lemma B.1"), with `G_ℓ = c_ℓ Q_ℓ`. The permutations of hidden units or heads and the
sign flips of `tanh` hidden units, which the paper sets aside as finite, are not in this group.

That these maps preserve the function is `eval_act` (`PositionDepth/AnyKindsAction.lean`).
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d]

variable [DecidableEq d] {χ : Matrix T d ℝ → Matrix T d ℝ} {κ : Fin L → AnyBlockSpec T}

variable [Fintype dIn] [Fintype dOut]

/-! ### Helpers: one block -/

/-- Helper: a wide analytic block has a write with at least `d` rows. -/
private theorem card_le_w_pos_akf {T : Type u} {d : Type*} [Fintype d] (s : PosBlockSpec T)
    (h : s.Wide d) : Fintype.card d ≤ Fintype.card s.w := by
  cases s with
  | attention sees H dh K b R =>
    have h1 : Fintype.card (PosBlockSpec.attention sees H dh K b R).w
        = Fintype.card H * Fintype.card dh :=
      Fintype.card_prod H dh
    rw [h1]
    exact h.2
  | tanh hid => exact h
  | gelu hid => exact h
  | swiglu hid => exact h
  | geglu hid => exact h

/-- Helper: a wide block of any kind has a write with at least `d` rows. -/
private theorem card_le_w_akf {T : Type u} {d : Type*} [Fintype d] (s : AnyBlockSpec T)
    (h : s.Wide d) : Fintype.card d ≤ Fintype.card s.w := by
  cases s with
  | analytic s => exact card_le_w_pos_akf s h
  | relu hid => exact h
  | reluSq hid => exact h
  | reglu hid => exact h

/-- Helper: the read of an analytic block has the ranks of Lemma B.1: the query and the value
matrix of every head have rank `d_h`, no value column of a gated block vanishes. -/
private def GoodReadPos_akf {T : Type u} {d : Type*} :
    (s : PosBlockSpec T) → Matrix d s.r ℝ → Prop
  | @PosBlockSpec.attention _ _ _ H dh _ _ _ _ _ _, R =>
      (∀ i : H, (R.submatrix id fun k : dh => ((i, Sum.inl k) : H × (dh ⊕ (dh ⊕ dh)))).rank
        = Fintype.card dh) ∧
      ∀ i : H, (R.submatrix id
        fun k : dh => ((i, Sum.inr (Sum.inr k)) : H × (dh ⊕ (dh ⊕ dh)))).rank = Fintype.card dh
  | @PosBlockSpec.tanh _ _ _, _ => True
  | @PosBlockSpec.gelu _ _ _, _ => True
  | @PosBlockSpec.swiglu _ hid _, R => ∀ i : hid, (fun k => R k (Sum.inr i : hid ⊕ hid)) ≠ 0
  | @PosBlockSpec.geglu _ hid _, R => ∀ i : hid, (fun k => R k (Sum.inr i : hid ⊕ hid)) ≠ 0

/-- Helper: the same for a block of any kind: in a ReLU, ReLU² or ReGLU block no column of the
read vanishes. -/
private def GoodRead_akf {T : Type u} {d : Type*} : (s : AnyBlockSpec T) → Matrix d s.r ℝ → Prop
  | AnyBlockSpec.analytic s, R => GoodReadPos_akf s R
  | @AnyBlockSpec.relu _ hid _, R => ∀ i : hid, (fun k => R k i) ≠ 0
  | @AnyBlockSpec.reluSq _ hid _, R => ∀ i : hid, (fun k => R k i) ≠ 0
  | @AnyBlockSpec.reglu _ hid _, R => ∀ j : hid ⊕ hid, (fun k => R k j) ≠ 0

/-- Helper (the private `mul_left_cancel_of_rank` of `Dimension/UpperBound.lean`): a matrix `M`
of rank equal to its number of columns cancels on the left, `M X = M Y → X = Y`. -/
private theorem mul_left_cancel_of_rank_akf {m n k : Type*} [Fintype n] (M : Matrix m n ℝ)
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

/-- Helper: an invertible matrix `K` with `M K = M` is the identity, if the rank of `M` is its
number of columns. -/
private theorem gl_eq_one_akf {m n : Type*} [Fintype n] [DecidableEq n] (M : Matrix m n ℝ)
    (hM : M.rank = Fintype.card n) (K : GL n ℝ) (h : M * (K : Matrix n n ℝ) = M) : K = 1 := by
  apply Units.ext
  refine mul_left_cancel_of_rank_akf M hM ?_
  rw [Units.val_one, Matrix.mul_one]
  exact h

/-- Helper: a number `c` with `c v = v` for a vector `v ≠ 0` is `1`. -/
private theorem eq_one_of_mul_akf {d : Type*} {v : d → ℝ} (hv : v ≠ 0) {c : ℝ}
    (h : ∀ a, c * v a = v a) : c = 1 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
  exact mul_right_cancel₀ ha ((h a).trans (one_mul _).symm)

/-- Helper: a number `c` with `v / c = v` for a vector `v ≠ 0` is `1`. -/
private theorem eq_one_of_div_akf {d : Type*} {v : d → ℝ} (hv : v ≠ 0) {c : ℝ}
    (h : ∀ a, v a / c = v a) : c = 1 :=
  inv_eq_one.mp (eq_one_of_mul_akf hv fun a => by rw [inv_mul_eq_div]; exact h a)

/-- Helper: a symmetry inside an analytic block that fixes a read with the ranks of Lemma B.1 is
the identity. -/
private theorem eq_one_of_read_pos_akf {T : Type u} {d : Type*} (s : PosBlockSpec T)
    (g : s.Inside) (R : Matrix d s.r ℝ) (hR : GoodReadPos_akf s R)
    (h : PosBlockSpec.Inside.read g R = R) : g = 1 := by
  cases s with
  | attention sees H dh K b R0 =>
    -- `W_{Q,i} K_i = W_{Q,i}` and `W_{V,i} K'_i = W_{V,i}`
    have h1 : ∀ i : H, g.1 i = 1 := fun i => gl_eq_one_akf _ (hR.1 i) _ (by
      ext a k
      exact congrFun (congrFun h a) ((i, Sum.inl k) : H × (dh ⊕ (dh ⊕ dh))))
    have h2 : ∀ i : H, g.2 i = 1 := fun i => gl_eq_one_akf _ (hR.2 i) _ (by
      ext a k
      exact congrFun (congrFun h a) ((i, Sum.inr (Sum.inr k)) : H × (dh ⊕ (dh ⊕ dh))))
    exact Prod.ext (funext h1) (funext h2)
  | tanh hid => rfl
  | gelu hid => rfl
  | swiglu hid =>
    exact funext fun i : hid => Units.ext (eq_one_of_div_akf (hR i) fun a =>
      congrFun (congrFun h a) (Sum.inr i : hid ⊕ hid))
  | geglu hid =>
    exact funext fun i : hid => Units.ext (eq_one_of_div_akf (hR i) fun a =>
      congrFun (congrFun h a) (Sum.inr i : hid ⊕ hid))

/-- Helper: **a symmetry inside a block that fixes a read with the ranks of Lemma B.1 is the
identity,** for a block of any kind. -/
private theorem eq_one_of_read_akf {T : Type u} {d : Type*} (s : AnyBlockSpec T)
    (g : s.Inside) (R : Matrix d s.r ℝ) (hR : GoodRead_akf s R) (h : g.read R = R) : g = 1 := by
  cases s with
  | analytic s => exact eq_one_of_read_pos_akf s g R hR h
  | relu hid =>
    exact funext fun i : hid => Subtype.ext (eq_one_of_mul_akf (hR i) fun a =>
      congrFun (congrFun h a) i)
  | reluSq hid =>
    exact funext fun i : hid => Subtype.ext (eq_one_of_mul_akf (hR i) fun a =>
      congrFun (congrFun h a) i)
  | reglu hid =>
    have h1 : ∀ i : hid, g.1 i = 1 := fun i => Units.ext
      (eq_one_of_div_akf (hR (Sum.inr i)) fun a =>
        congrFun (congrFun h a) (Sum.inr i : hid ⊕ hid))
    have h2 : ∀ i : hid, g.2 i = 1 := fun i => Subtype.ext
      (eq_one_of_mul_akf (hR (Sum.inl i)) fun a =>
        congrFun (congrFun h a) (Sum.inl i : hid ⊕ hid))
    exact Prod.ext (funext h1) (funext h2)

/-- Helper: the identity inside an analytic block does not change the write. -/
private theorem one_write_pos_akf {T : Type u} {d : Type*} (s : PosBlockSpec T)
    (W : Matrix s.w d ℝ) : PosBlockSpec.Inside.write (1 : s.Inside) W = W := by
  cases s with
  | attention sees H dh K b R =>
    ext ⟨i, k⟩ a
    show ((((1 : GL dh ℝ)⁻¹ : GL dh ℝ) : Matrix dh dh ℝ)
      * Matrix.of fun (k' : dh) a => W ((i, k') : H × dh) a) k a = W ((i, k) : H × dh) a
    rw [inv_one, Units.val_one, Matrix.one_mul]
    rfl
  | tanh hid => rfl
  | gelu hid => rfl
  | swiglu hid =>
    ext i a
    exact one_mul _
  | geglu hid =>
    ext i a
    exact one_mul _

/-- Helper: the identity inside a block of any kind does not change the write. -/
private theorem one_write_akf {T : Type u} {d : Type*} (s : AnyBlockSpec T)
    (W : Matrix s.w d ℝ) : (1 : s.Inside).write W = W := by
  cases s with
  | analytic s => exact one_write_pos_akf s W
  | relu hid =>
    ext i a
    exact div_one _
  | reluSq hid =>
    ext i a
    show W i a / (1 : ℝ) ^ 2 = W i a
    rw [one_pow, div_one]
  | reglu hid =>
    ext i a
    show (1 : ℝ) * W i a / (1 : ℝ) = W i a
    rw [one_mul, div_one]

/-! ### Helpers: generic weights -/

omit [Fintype T] [DecidableEq d] in
/-- Helper (the private `ae_rank_read_cols_ubt` of `Dimension/UpperBoundTransformer.lean`): at
generic parameters, `n ≤ d` distinct columns `c` of the read of block `ℓ` have rank `n`. -/
private theorem ae_rank_read_cols_akf {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) {n : Type*} [Fintype n] {c : n → A.r ℓ}
    (hc : Function.Injective c) (hn : Fintype.card n ≤ Fintype.card d) :
    ∀ᵐ θ ∂μ, ((θ.read ℓ).submatrix id c).rank = Fintype.card n := by
  classical
  -- `n` rows `ρ`, and the square submatrix of the read on the rows `ρ` and the columns `c`
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hn
  obtain ⟨M, hM⟩ : ∃ M : Matrix d (A.r ℓ) ℝ, M.submatrix ρ c = 1 := by
    refine ⟨Matrix.of fun a b => if ∃ x, ρ x = a ∧ c x = b then 1 else 0, ?_⟩
    ext x y
    simp [Matrix.one_apply, hc.eq_iff]
  let Φ : Params A dIn dOut →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun θ => ((θ.read ℓ).submatrix id c).submatrix ρ id
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- its determinant is analytic, and `1` at the parameter whose read `ℓ` is `M`
  have han : AnalyticOnNhd ℝ (fun θ => (Φ θ).det) Set.univ := by
    simp only [Matrix.det_apply']
    exact Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ =>
        analyticOnNhd_linear ((Matrix.entryLinearMap ℝ ℝ (σ i) i).comp Φ))
  have hne : ∃ θ, (Φ θ).det ≠ 0 := by
    refine ⟨⟨0, Pi.single ℓ M, 0, 0⟩, ?_⟩
    show ((Pi.single (M := fun ℓ => Matrix d (A.r ℓ) ℝ) ℓ M ℓ).submatrix ρ c).det ≠ 0
    rw [Pi.single_eq_same, hM, Matrix.det_one]
    exact one_ne_zero
  filter_upwards [ae_ne_zero_of_analytic μ han hne] with θ hθ
  -- an invertible `n × n` submatrix gives rank `≥ n`, and the rank is at most the width `n`
  have h1 : (((θ.read ℓ).submatrix id c).submatrix ρ id).rank = Fintype.card n :=
    Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hθ))
  have h2 : (((θ.read ℓ).submatrix id c).submatrix ρ id).rank
      ≤ ((θ.read ℓ).submatrix id c).rank :=
    Matrix.rank_submatrix_le _ ρ id
  have h3 := Matrix.rank_le_card_width ((θ.read ℓ).submatrix id c)
  omega

omit [Fintype T] [DecidableEq d] in
/-- Helper: at generic parameters no column of the read of block `ℓ` vanishes. -/
private theorem ae_col_ne_zero_akf [Nonempty d] {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) (c : A.r ℓ) : ∀ᵐ θ ∂μ, (fun k => θ.read ℓ k c) ≠ 0 := by
  filter_upwards [ae_rank_read_cols_akf μ ℓ (n := Unit) (c := fun _ => c)
    (Function.injective_of_subsingleton _) (Fintype.card_pos (α := d))] with θ hθ h0
  have h : (θ.read ℓ).submatrix id (fun _ : Unit => c) = 0 := by
    ext k _
    exact congrFun h0 k
  rw [h, Matrix.rank_zero, Fintype.card_unit] at hθ
  exact zero_ne_one hθ

omit [Fintype T] [DecidableEq d] in
/-- Helper: at generic parameters the read of a wide analytic block has the ranks of Lemma B.1. -/
private theorem ae_goodRead_pos_akf [Nonempty d] {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) (s : PosBlockSpec T) (er : s.r ≃ A.r ℓ) (hs : s.Wide d) :
    ∀ᵐ θ ∂μ, GoodReadPos_akf s ((θ.read ℓ).submatrix id er) := by
  cases s with
  | attention sees H dh K b R =>
    have h1 : ∀ᵐ θ ∂μ, ∀ i : H, ((θ.read ℓ).submatrix id
        fun k : dh => er ((i, Sum.inl k) : H × (dh ⊕ (dh ⊕ dh)))).rank = Fintype.card dh :=
      ae_all_iff.2 fun i => ae_rank_read_cols_akf μ ℓ
        (er.injective.comp fun _ _ h => Sum.inl_injective (Prod.mk.inj h).2) hs.1
    have h2 : ∀ᵐ θ ∂μ, ∀ i : H, ((θ.read ℓ).submatrix id
        fun k : dh => er ((i, Sum.inr (Sum.inr k)) : H × (dh ⊕ (dh ⊕ dh)))).rank
          = Fintype.card dh :=
      ae_all_iff.2 fun i => ae_rank_read_cols_akf μ ℓ
        (er.injective.comp fun _ _ h =>
          Sum.inr_injective (Sum.inr_injective (Prod.mk.inj h).2)) hs.1
    filter_upwards [h1, h2] with θ h1 h2
    exact ⟨h1, h2⟩
  | tanh hid => exact Filter.Eventually.of_forall fun _ => trivial
  | gelu hid => exact Filter.Eventually.of_forall fun _ => trivial
  | swiglu hid =>
    have h : ∀ᵐ θ ∂μ, ∀ i : hid, (fun k => θ.read ℓ k (er (Sum.inr i : hid ⊕ hid))) ≠ 0 :=
      ae_all_iff.2 fun i => ae_col_ne_zero_akf μ ℓ _
    exact h
  | geglu hid =>
    have h : ∀ᵐ θ ∂μ, ∀ i : hid, (fun k => θ.read ℓ k (er (Sum.inr i : hid ⊕ hid))) ≠ 0 :=
      ae_all_iff.2 fun i => ae_col_ne_zero_akf μ ℓ _
    exact h

omit [Fintype T] [DecidableEq d] in
/-- Helper: the same for a wide block of any kind. -/
private theorem ae_goodRead_akf [Nonempty d] {A : Arch T d L} (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] (ℓ : Fin L) (s : AnyBlockSpec T) (er : s.r ≃ A.r ℓ) (hs : s.Wide d) :
    ∀ᵐ θ ∂μ, GoodRead_akf s ((θ.read ℓ).submatrix id er) := by
  cases s with
  | analytic s => exact ae_goodRead_pos_akf μ ℓ s er hs
  | relu hid =>
    have h : ∀ᵐ θ ∂μ, ∀ i : hid, (fun k => θ.read ℓ k (er i)) ≠ 0 :=
      ae_all_iff.2 fun i => ae_col_ne_zero_akf μ ℓ _
    exact h
  | reluSq hid =>
    have h : ∀ᵐ θ ∂μ, ∀ i : hid, (fun k => θ.read ℓ k (er i)) ≠ 0 :=
      ae_all_iff.2 fun i => ae_col_ne_zero_akf μ ℓ _
    exact h
  | reglu hid =>
    have h : ∀ᵐ θ ∂μ, ∀ j : hid ⊕ hid, (fun k => θ.read ℓ k (er j)) ≠ 0 :=
      ae_all_iff.2 fun j => ae_col_ne_zero_akf μ ℓ _
    exact h

/-- Helper: at almost all weights `E` and the writes have rank `d`, and the reads have the ranks
of Lemma B.1. -/
private theorem ae_good_akf [Nonempty d] {χ : Matrix T d ℝ → Matrix T d ℝ}
    {κ : Fin L → AnyBlockSpec T} (hκ : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (Params (Arch.ofAnyBlocks χ κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, θ.E.rank = Fintype.card d ∧ (∀ ℓ, (θ.write ℓ).rank = Fintype.card d) ∧
      ∀ ℓ, GoodRead_akf (κ ℓ) (θ.read ℓ) := by
  have h2 : ∀ᵐ θ ∂μ, ∀ ℓ, GoodRead_akf (κ ℓ) (θ.read ℓ) :=
    ae_all_iff.2 fun ℓ => ae_goodRead_akf μ ℓ (κ ℓ) (Equiv.refl _) (hκ ℓ)
  filter_upwards [ae_rank_E_write μ hdIn fun ℓ => card_le_w_akf (κ ℓ) (hκ ℓ), h2] with θ h1 h2
  exact ⟨h1.1, h1.2, h2⟩

/-! ### Helpers: the induction over the blocks -/

omit [Fintype dIn] [Fintype dOut] in
/-- Helper: block `ℓ` of the induction: once the matrix `K_{ℓ-1}` that multiplies the read is the
identity, `g_ℓ = 1` and the write satisfies `W_ℓ G_ℓ = W_ℓ`. -/
private theorem step_akf (θ : Params (Arch.ofAnyBlocks χ κ) dIn dOut) (G K : Fin (L + 1) → GL d ℝ)
    (g : ∀ ℓ, (κ ℓ).Inside) (h : θ.act G K g = θ) (ℓ : Fin L)
    (hr : GoodRead_akf (κ ℓ) (θ.read ℓ)) (hK : K ℓ.castSucc = 1) :
    g ℓ = 1 ∧ θ.write ℓ * (G ℓ.succ : Matrix d d ℝ) = θ.write ℓ := by
  have h1 : (↑(K ℓ.castSucc)⁻¹ : Matrix d d ℝ) * (g ℓ).read (θ.read ℓ) = θ.read ℓ :=
    congrArg (fun η : Params (Arch.ofAnyBlocks χ κ) dIn dOut => η.read ℓ) h
  have h2 : (g ℓ).write (θ.write ℓ) * (G ℓ.succ : Matrix d d ℝ) = θ.write ℓ :=
    congrArg (fun η : Params (Arch.ofAnyBlocks χ κ) dIn dOut => η.write ℓ) h
  rw [hK, inv_one, Units.val_one, Matrix.one_mul] at h1
  have hg : g ℓ = 1 := eq_one_of_read_akf (κ ℓ) (g ℓ) (θ.read ℓ) hr h1
  rw [hg, one_write_akf] at h2
  exact ⟨hg, h2⟩

omit [Fintype dIn] [Fintype dOut] in
/-- Helper: **Lemma B.1 at weights with the ranks:** if the `G_ℓ` that multiply the writes, the
`K_ℓ⁻¹` that multiply the reads and the symmetries inside the blocks fix `θ`, and `G_ℓ = 1` gives
`K_ℓ = 1`, then all `G_ℓ` and all symmetries inside the blocks are the identity. -/
private theorem eq_one_of_act_akf (θ : Params (Arch.ofAnyBlocks χ κ) dIn dOut)
    (hE : θ.E.rank = Fintype.card d) (hw : ∀ ℓ, (θ.write ℓ).rank = Fintype.card d)
    (hr : ∀ ℓ, GoodRead_akf (κ ℓ) (θ.read ℓ)) (G K : Fin (L + 1) → GL d ℝ)
    (g : ∀ ℓ, (κ ℓ).Inside) (hGK : ∀ ℓ, G ℓ = 1 → K ℓ = 1) (h : θ.act G K g = θ) :
    (∀ ℓ, G ℓ = 1) ∧ g = 1 := by
  have hG : ∀ ℓ, G ℓ = 1 := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero => exact gl_eq_one_akf θ.E hE _ (congrArg Params.E h)
    | succ ℓ ih =>
      exact gl_eq_one_akf (θ.write ℓ) (hw ℓ) _ (step_akf θ G K g h ℓ (hr ℓ) (hGK _ ih)).2
  exact ⟨hG, funext fun ℓ => (step_akf θ G K g h ℓ (hr ℓ) (hGK _ (hG _))).1⟩

/-- Helper (the private `eq_one_of_smul_eq_one_lfz` of `Symmetry/LocallyFreeRMSZero.lean`): if
`s Q = 1` with `Q` orthogonal and `s > 0`, then `s = 1` and `Q = 1`. -/
private theorem eq_one_of_smul_eq_one_akf [Nonempty d] (Q : GL d ℝ)
    (hQ : (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) {s : ℝ} (hs : 0 < s)
    (h : s • (Q : Matrix d d ℝ) = 1) : s = 1 ∧ Q = 1 := by
  -- `(s Q)(s Q)ᵀ = s² 1`, and `s Q = 1`: `s² = 1`
  have hQQ := (Matrix.mem_orthogonalGroup_iff d ℝ).mp hQ
  have h2 : (s • (Q : Matrix d d ℝ)) * (s • (Q : Matrix d d ℝ))ᵀ
      = (s * s) • (1 : Matrix d d ℝ) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQQ]
  rw [h, Matrix.transpose_one, Matrix.one_mul] at h2
  obtain ⟨x⟩ := (inferInstance : Nonempty d)
  have h3 := congrFun (congrFun h2 x) x
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h3
  -- so `s = 1`, and then `Q = 1`
  have hs1 : s = 1 := by nlinarith
  refine ⟨hs1, Units.ext ?_⟩
  rw [hs1, one_smul] at h
  exact h

/-! ### The statements -/

/-- **Lemma B.1, for the whole group:** at almost all weights only the identity fixes the weights.
Without normalization the `G_ℓ` are the invertible matrices, under pre-RMSNorm the orthogonal ones
among them. -/
theorem ae_act_eq_self (hd : 1 ≤ Fintype.card d) (hκ : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (Params (Arch.ofAnyBlocks χ κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, ∀ (G : Fin (L + 1) → GL d ℝ) (g : ∀ ℓ, (κ ℓ).Inside),
      θ.act G G g = θ → G = 1 ∧ g = 1 := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_good_akf hκ μ hdIn] with θ ⟨hE, hw, hr⟩ G g h
  obtain ⟨h1, h2⟩ := eq_one_of_act_akf θ hE hw hr G G g (fun _ h => h) h
  exact ⟨funext h1, h2⟩

/-- **The same under pre-RMSNorm with `ε = 0`,** where `G_ℓ = c_ℓ Q_ℓ` with `c_ℓ > 0` and `Q_ℓ`
orthogonal multiplies the writes and `Q_ℓ⁻¹` the reads. -/
theorem ae_act_eq_self_rmsNorm_zero (hd : 1 ≤ Fintype.card d) (hκ : ∀ ℓ, (κ ℓ).Wide d)
    (μ : Measure (Params (Arch.ofAnyBlocks χ κ) dIn dOut)) [μ.IsAddHaarMeasure]
    (hdIn : Fintype.card d ≤ Fintype.card dIn) :
    ∀ᵐ θ ∂μ, ∀ (G Q : Fin (L + 1) → GL d ℝ) (c : Fin (L + 1) → ℝ) (g : ∀ ℓ, (κ ℓ).Inside),
      (∀ ℓ, 0 < c ℓ) → (∀ ℓ, (Q ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) →
      (∀ ℓ, (G ℓ : Matrix d d ℝ) = c ℓ • (Q ℓ : Matrix d d ℝ)) →
      θ.act G Q g = θ → c = 1 ∧ Q = 1 ∧ g = 1 := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  filter_upwards [ae_good_akf hκ μ hdIn] with θ ⟨hE, hw, hr⟩ G Q c g hc hQ hG h
  -- `G_ℓ = 1` gives `c_ℓ = 1` and `Q_ℓ = 1`
  have hGQ : ∀ ℓ, G ℓ = 1 → c ℓ = 1 ∧ Q ℓ = 1 := fun ℓ hℓ =>
    eq_one_of_smul_eq_one_akf (Q ℓ) (hQ ℓ) (hc ℓ) (by rw [← hG ℓ, hℓ, Units.val_one])
  obtain ⟨h1, h2⟩ := eq_one_of_act_akf θ hE hw hr G Q g (fun ℓ hℓ => (hGQ ℓ hℓ).2) h
  exact ⟨funext fun ℓ => (hGQ ℓ (h1 ℓ)).1, funext fun ℓ => (hGQ ℓ (h1 ℓ)).2, h2⟩

end Skips
