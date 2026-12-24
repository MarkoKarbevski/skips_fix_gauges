import SkipsLean.Lossless.ExplicitVariants
import SkipsLean.Lossless.ExplicitReach
import SkipsLean.PositionDepth.Rotary

/-!
# The explicit reductions with rotary embeddings

Paper (extended abstract): Appendix B, "Exact reduction inside the layers", part (i): "With rotary
position embeddings, `K` must commute with the rotations: it turns the first row of `W_{Q,i}` into
`(1, 0, …, 1, 0)`, and `d_h² + d_h` entries are fixed per head", with parts (iii) and (iv) for these
networks.

The networks are those of `PositionDepth/Rotary.lean`: heads of width `d_h = 2 m`, whose
coordinates are pairs `(c, 0), (c, 1)`, the planes that the rotations turn. In the row `rowQuery ℓ`
of every `W_{Q,i}` the entries `(c, 0)` become `1` and the entries `(c, 1)` become `0`. The other
fixed entries are those of `Lossless/Explicit.lean`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

/-! ### The maps inside a block as a parameter

What the changes of basis need to know about the maps inside a block, whatever the block is:
how they change the write, when they exist, and which entries of the read they fix. -/

section Rule

/-- **A choice of maps inside a block with the fixed map `f`.** For the read `X` it changes the
write `W` to `write X W`, a polynomial in both, that commutes with changes of basis on the right;
numbers `δ` in front of the rows of `X` give the numbers `factor δ` in front of the rows of the
write. If no polynomial `cond q` vanishes at `X`, there is a read with the values `value` at the
entries in `fixed` that has, with the new write, the same block map. -/
private structure BlockRule_exo (d : Type) [Fintype d] [DecidableEq d] {T r w : Type} [Fintype w]
    (f : Matrix T r ℝ → Matrix T w ℝ) where
  /-- the new write -/
  write : Matrix d r ℝ → Matrix w d ℝ → Matrix w d ℝ
  /-- the numbers in front of its rows -/
  factor : (d → ℝ) → w → ℝ
  /-- the index set of the conditions on the read -/
  Cond : Type
  /-- it is finite -/
  finite_cond : Finite Cond
  /-- the conditions on the read -/
  cond : Cond → Matrix d r ℝ → ℝ
  /-- the entries of the read that the maps fix -/
  fixed : d → r → Prop
  /-- their values -/
  value : d → r → ℝ
  write_mul : ∀ X W (G : Matrix d d ℝ), write X (W * G) = write X W * G
  write_diagonal : ∀ (δ : d → ℝ) X W p b,
    write (Matrix.diagonal δ * X) W p b = factor δ p * write X W p b
  factor_one : ∀ p, factor (fun _ => 1) p = 1
  cond_diagonal : ∀ q (δ : d → ℝ), (∀ j, δ j ≠ 0) → ∀ X,
    cond q X ≠ 0 → cond q (Matrix.diagonal δ * X) ≠ 0
  analytic_write : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {X : P → Matrix d r ℝ}
    {W : P → Matrix w d ℝ}, EntriesAnalytic X → EntriesAnalytic W →
      EntriesAnalytic fun θ => write (X θ) (W θ)
  analytic_cond : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {X : P → Matrix d r ℝ},
    EntriesAnalytic X → ∀ q, AnalyticOnNhd ℝ (fun θ => cond q (X θ)) Set.univ
  point : ∃ X, (∀ q, cond q X ≠ 0) ∧ ∀ W, write X W = W
  exists_read : ∀ X, (∀ q, cond q X ≠ 0) → ∃ X',
    (∀ (h : Matrix T d ℝ) W, f (h * X') * write X W = f (h * X) * W) ∧
      ∀ j k, fixed j k → X' j k = value j k

variable {T d dIn dOut : Type} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut] {A : Arch T d L} (B : ∀ ℓ, BlockRule_exo d (A.f ℓ))

/-- The conditions of invertibility for matrices `N ℓ` that stand, up to numbers in front of the
rows, for the inverses of the changes of basis at the hidden states. -/
private def Generic_exo (N : Fin (L + 1) → Matrix d d ℝ) (θ : Params A dIn dOut) : Prop :=
  (∀ ℓ, (N ℓ).det ≠ 0) ∧ ∀ ℓ q, (B ℓ).cond q (N ℓ.castSucc * θ.read ℓ) ≠ 0

omit [Fintype T] [Fintype dOut] in
/-- **Changes of basis at the hidden states, then the maps inside the blocks:** with
`K_ℓ⁻¹ = diag(δ_ℓ) N_ℓ`, the write of block `ℓ` becomes that of the maps inside the block for the
read `N_{ℓ-1} W_read`, times `G_ℓ`, with numbers in front of the rows. -/
private theorem exists_cob_inside_exo (N : Fin (L + 1) → Matrix d d ℝ) (θ : Params A dIn dOut)
    (hN : Generic_exo B N θ) (G K : Fin (L + 1) → GL d ℝ) (δ : Fin (L + 1) → d → ℝ)
    (hδ : ∀ ℓ i, δ ℓ i ≠ 0)
    (hK : ∀ ℓ, (↑(K ℓ)⁻¹ : Matrix d d ℝ) = Matrix.diagonal (δ ℓ) * N ℓ) :
    ∃ θ' : Params A dIn dOut, θ'.E = θ.E * (G 0 : Matrix d d ℝ) ∧
      θ'.D = (↑(K (Fin.last L))⁻¹ : Matrix d d ℝ) * θ.D ∧
      (∀ ℓ p b, θ'.write ℓ p b = (B ℓ).factor (δ ℓ.castSucc) p
        * ((B ℓ).write (N ℓ.castSucc * θ.read ℓ) (θ.write ℓ)
          * (G ℓ.succ : Matrix d d ℝ)) p b) ∧
      (∀ ℓ j k, (B ℓ).fixed j k → θ'.read ℓ j k = (B ℓ).value j k) ∧
      ∀ S x, eval A S θ' x = eval A S (θ.cob G K) x := by
  -- the read after the changes of basis is `diag(δ) (N W_read)`
  have hr : ∀ ℓ, (θ.cob G K).read ℓ
      = Matrix.diagonal (δ ℓ.castSucc) * (N ℓ.castSucc * θ.read ℓ) := by
    intro ℓ
    show (↑(K ℓ.castSucc)⁻¹ : Matrix d d ℝ) * θ.read ℓ = _
    rw [hK, Matrix.mul_assoc]
  choose X hX hfix using fun ℓ => (B ℓ).exists_read ((θ.cob G K).read ℓ) fun q => by
    rw [hr]
    exact (B ℓ).cond_diagonal q _ (hδ _) _ (hN.2 ℓ q)
  let θ' : Params A dIn dOut := ⟨(θ.cob G K).E, X,
    fun ℓ => (B ℓ).write ((θ.cob G K).read ℓ) ((θ.cob G K).write ℓ), (θ.cob G K).D⟩
  refine ⟨θ', rfl, rfl, fun ℓ p b => ?_, hfix, fun S x =>
    (hidden_eval_eq_of_blocks (θ.cob G K) θ' rfl rfl (fun ℓ h => hX ℓ h _) S x).2⟩
  show (B ℓ).write ((θ.cob G K).read ℓ) (θ.write ℓ * (G ℓ.succ : Matrix d d ℝ)) p b = _
  rw [hr, (B ℓ).write_diagonal, (B ℓ).write_mul]

omit [Fintype T] in
/-- **The conditions hold at almost all weights** if the matrices `N ℓ` have analytic entries and
are the identity at weights whose reads satisfy the conditions. -/
private theorem ae_generic_exo (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure]
    (N : Params A dIn dOut → Fin (L + 1) → Matrix d d ℝ)
    (hN : ∀ ℓ, EntriesAnalytic fun θ => N θ ℓ) (θ₀ : Params A dIn dOut) (h1 : ∀ ℓ, N θ₀ ℓ = 1)
    (h2 : ∀ ℓ q, (B ℓ).cond q (θ₀.read ℓ) ≠ 0) : ∀ᵐ θ ∂μ, Generic_exo B (N θ) θ := by
  have hae : ∀ g : Params A dIn dOut → ℝ, AnalyticOnNhd ℝ g Set.univ → g θ₀ ≠ 0 →
      ∀ᵐ θ ∂μ, g θ ≠ 0 := by
    intro g hg h0
    rw [ae_iff]
    simpa only [ne_eq, not_not] using measure_zeroSet_of_analytic μ hg ⟨_, h0⟩
  refine (ae_all_iff.2 fun ℓ => ?_).and (ae_all_iff.2 fun ℓ => ?_)
  · refine hae _ (hN ℓ).det ?_
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · have := (B ℓ).finite_cond
    refine ae_all_iff.2 fun q => hae _ ((B ℓ).analytic_cond ((hN ℓ.castSucc).mul fun i j =>
      analyticOnNhd_params_entry (.inr (.inl ⟨ℓ, i, j⟩))) q) ?_
    rw [h1, Matrix.one_mul]
    exact h2 ℓ q

variable (rowE : d ↪ dIn) (colD : d ↪ dOut) (rowWrite : ∀ ℓ, d ↪ A.w ℓ)

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Weights at which all the square matrices are the identity. -/
private theorem exists_point_exo : ∃ θ₀ : Params A dIn dOut,
    θ₀.E.submatrix rowE id = 1 ∧ θ₀.D.submatrix id colD = 1 ∧
      (∀ ℓ, (θ₀.write ℓ).submatrix (rowWrite ℓ) id = 1) ∧
      ∀ ℓ, (∀ q, (B ℓ).cond q (θ₀.read ℓ) ≠ 0) ∧ ∀ W, (B ℓ).write (θ₀.read ℓ) W = W := by
  classical
  choose X hX using fun ℓ => (B ℓ).point
  refine ⟨⟨Matrix.of fun x j => if x = rowE j then 1 else 0, X,
    fun ℓ => Matrix.of fun p j => if p = rowWrite ℓ j then 1 else 0,
    Matrix.of fun i y => if colD i = y then 1 else 0⟩, ?_, ?_, fun ℓ => ?_, hX⟩
  · ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id, rowE.injective.eq_iff,
      Matrix.one_apply]
  · ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id, colD.injective.eq_iff,
      Matrix.one_apply]
  · ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, id, (rowWrite ℓ).injective.eq_iff,
      Matrix.one_apply]

/-- **The square matrices along a network without skips:** `N_0 = Ψ(E)` at the rows `rowE`, and
`N_ℓ = Ψ(W)` at the rows `rowWrite` of the write `W` of block `ℓ` after the maps inside the block,
for the read `N_{ℓ-1} W_read`. -/
private noncomputable def chain_exo (Ψ : Matrix d d ℝ → Matrix d d ℝ) (θ : Params A dIn dOut) :
    Fin (L + 1) → Matrix d d ℝ :=
  Fin.induction (motive := fun _ => Matrix d d ℝ) (Ψ (θ.E.submatrix rowE id)) fun ℓ M =>
    Ψ (((B ℓ).write (M * θ.read ℓ) (θ.write ℓ)).submatrix (rowWrite ℓ) id)

/-- The matrix `M_ℓ` with `N_ℓ = Ψ(M_ℓ)`. -/
private noncomputable def chainArg_exo (Ψ : Matrix d d ℝ → Matrix d d ℝ) (θ : Params A dIn dOut) :
    Fin (L + 1) → Matrix d d ℝ :=
  Fin.cases (θ.E.submatrix rowE id) fun ℓ => ((B ℓ).write
    (chain_exo B rowE rowWrite Ψ θ ℓ.castSucc * θ.read ℓ) (θ.write ℓ)).submatrix (rowWrite ℓ) id

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- `N_ℓ = Ψ(M_ℓ)` at every hidden state. -/
private theorem chain_eq_exo (Ψ : Matrix d d ℝ → Matrix d d ℝ) (θ : Params A dIn dOut)
    (ℓ : Fin (L + 1)) :
    chain_exo B rowE rowWrite Ψ θ ℓ = Ψ (chainArg_exo B rowE rowWrite Ψ θ ℓ) := by
  induction ℓ using Fin.cases with
  | zero => rfl
  | succ ℓ =>
    simp only [chain_exo, Fin.induction_succ, chainArg_exo, Fin.cases_succ]

omit [Fintype T] in
include colD in
/-- The conditions along a network without skips hold at almost all weights. -/
private theorem ae_generic_chain_exo (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure]
    (Ψ : Matrix d d ℝ → Matrix d d ℝ) (hΨ1 : Ψ 1 = 1)
    (hΨ : ∀ F : Params A dIn dOut → Matrix d d ℝ, EntriesAnalytic F →
      EntriesAnalytic fun θ => Ψ (F θ)) :
    ∀ᵐ θ ∂μ, Generic_exo B (chain_exo B rowE rowWrite Ψ θ) θ := by
  obtain ⟨θ₀, hE, -, hW, hX⟩ := exists_point_exo B rowE colD rowWrite
  refine ae_generic_exo B μ (chain_exo B rowE rowWrite Ψ) (fun ℓ => ?_) θ₀ (fun ℓ => ?_)
    fun ℓ => (hX ℓ).1
  · -- the entries are analytic, by induction along the network
    induction ℓ using Fin.induction with
    | zero => exact hΨ _ fun i j => analyticOnNhd_params_entry (.inl (rowE i, j))
    | succ ℓ ih =>
      simp only [chain_eq_exo B rowE rowWrite Ψ _ ℓ.succ]
      have hR : EntriesAnalytic fun θ : Params A dIn dOut => θ.read ℓ := fun i j =>
        analyticOnNhd_params_entry (.inr (.inl ⟨ℓ, i, j⟩))
      have hY := (B ℓ).analytic_write (ih.mul hR) (W := fun θ => θ.write ℓ) fun p b =>
        analyticOnNhd_params_entry (.inr (.inr (.inl ⟨ℓ, p, b⟩)))
      exact hΨ _ fun i j => hY (rowWrite ℓ i) j
  · -- at the chosen weights all matrices are the identity
    induction ℓ using Fin.induction with
    | zero =>
      rw [chain_eq_exo]
      exact (congrArg Ψ hE).trans hΨ1
    | succ ℓ ih =>
      rw [chain_eq_exo]
      refine (congrArg Ψ ?_).trans hΨ1
      show ((B ℓ).write (chain_exo B rowE rowWrite Ψ θ₀ ℓ.castSucc * θ₀.read ℓ)
        (θ₀.write ℓ)).submatrix (rowWrite ℓ) id = 1
      rw [ih, Matrix.one_mul, (hX ℓ).2, hW]

/-! ### The four reductions for any kind of block -/

omit [Fintype T] in
include colD in
/-- **Without skips and without normalization.** -/
private theorem ae_exists_skipless_exo (hA : A.χ = id)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : Params A dIn dOut,
      (∀ ℓ j k, (B ℓ).fixed j k → θ'.read ℓ j k = (B ℓ).value j k) ∧
      (∀ i j, θ'.E (rowE i) j = (1 : Matrix d d ℝ) i j) ∧
      (∀ ℓ i j, θ'.write ℓ (rowWrite ℓ i) j = (1 : Matrix d d ℝ) i j) ∧
      eval A 0 θ' = eval A 0 θ := by
  filter_upwards [ae_generic_chain_exo B rowE colD rowWrite μ (fun M => M) rfl fun F hF => hF]
    with θ hθ
  -- `G_ℓ = N_ℓ⁻¹`
  choose U hU using fun ℓ => (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (hθ.1 ℓ))
  obtain ⟨θ', hE, -, hw, hin, hev⟩ := exists_cob_inside_exo B _ θ hθ (fun ℓ => (U ℓ)⁻¹)
    (fun ℓ => (U ℓ)⁻¹) (fun _ _ => 1) (fun _ _ => one_ne_zero) fun ℓ => by
      rw [inv_inv, hU, Matrix.diagonal_one, Matrix.one_mul]
  have key : ∀ ℓ, chainArg_exo B rowE rowWrite (fun M => M) θ ℓ
      * ((U ℓ)⁻¹ : GL d ℝ).1 = 1 := by
    intro ℓ
    rw [← chain_eq_exo B rowE rowWrite (fun M => M) θ ℓ, ← hU, Units.mul_inv]
  refine ⟨θ', hin, fun i j => ?_, fun ℓ i j => ?_,
    funext fun x => (hev 0 x).trans (eval_cob_skipless θ _ x hA)⟩
  · rw [hE]
    exact congrFun (congrFun (key 0) i) j
  · rw [hw, (B ℓ).factor_one, one_mul]
    exact congrFun (congrFun (key ℓ.succ) i) j

omit [Fintype T] in
/-- **Without skips, under pre-RMSNorm.** -/
private theorem ae_exists_skipless_rmsNorm_exo {d : Type} [Fintype d] [LinearOrder d]
    {A : Arch T d L} (B : ∀ ℓ, BlockRule_exo d (A.f ℓ)) (rowE : d ↪ dIn)
    (colD : d ↪ dOut) (rowWrite : ∀ ℓ, d ↪ A.w ℓ) {ε : ℝ} (hA : A.χ = rmsNorm ε)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : Params A dIn dOut,
      (∀ ℓ j k, (B ℓ).fixed j k → θ'.read ℓ j k = (B ℓ).value j k) ∧
      (∀ i j, i < j → θ'.E (rowE i) j = 0) ∧
      (∀ ℓ i j, i < j → θ'.write ℓ (rowWrite ℓ i) j = 0) ∧ eval A 0 θ' = eval A 0 θ := by
  filter_upwards [ae_generic_chain_exo B rowE colD rowWrite μ orthoRows orthoRows_one
    fun F hF => hF.orthoRows] with θ hθ
  -- an orthogonal matrix at every hidden state
  choose Q δ hδ hQ hinv htri using fun ℓ => exists_orthogonal_of_orthoRows
    (chainArg_exo B rowE rowWrite orthoRows θ ℓ) (by
      rw [← chain_eq_exo B rowE rowWrite orthoRows θ ℓ]
      exact hθ.1 ℓ)
  obtain ⟨θ', hE, -, hw, hin, hev⟩ := exists_cob_inside_exo B _ θ hθ Q Q δ hδ
    fun ℓ => by rw [chain_eq_exo]; exact hinv ℓ
  refine ⟨θ', hin, fun i j hij => ?_, fun ℓ i j hij => ?_,
    funext fun x => (hev 0 x).trans (eval_cob_rmsNorm θ x ε hA Q hQ)⟩
  · rw [hE]
    exact htri 0 i j hij
  · rw [hw]
    exact mul_eq_zero_of_right _ (htri ℓ.succ i j hij)

omit [Fintype T] in
/-- With one change of basis that depends on the readout alone, the conditions hold at almost all
weights. -/
private theorem ae_generic_readout_exo (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure]
    (Ψ : Matrix d d ℝ → Matrix d d ℝ) (hΨ1 : Ψ 1 = 1)
    (hΨ : ∀ F : Params A dIn dOut → Matrix d d ℝ, EntriesAnalytic F →
      EntriesAnalytic fun θ => Ψ (F θ)) :
    ∀ᵐ θ ∂μ, Generic_exo B (fun _ => Ψ (θ.D.submatrix id colD)) θ := by
  classical
  choose X hX using fun ℓ => (B ℓ).point
  refine ae_generic_exo B μ (fun θ _ => Ψ (θ.D.submatrix id colD))
    (fun _ => hΨ _ fun i j => analyticOnNhd_params_entry (.inr (.inr (.inr (i, colD j)))))
    ⟨0, X, fun _ => 0, Matrix.of fun i y => if colD i = y then 1 else 0⟩ (fun _ => ?_)
    fun ℓ => (hX ℓ).1
  refine (congrArg Ψ ?_).trans hΨ1
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, id, colD.injective.eq_iff, Matrix.one_apply]

/-- **With identity skips and without normalization.** -/
private theorem ae_exists_residual_exo (hA : A.χ = id) (μ : Measure (Params A dIn dOut))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : Params A dIn dOut,
      (∀ ℓ j k, (B ℓ).fixed j k → θ'.read ℓ j k = (B ℓ).value j k) ∧
      (∀ i j, θ'.D i (colD j) = (1 : Matrix d d ℝ) i j) ∧ eval A 1 θ' = eval A 1 θ := by
  filter_upwards [ae_generic_readout_exo B colD μ Matrix.adjugate Matrix.adjugate_one
    fun F hF => hF.adjugate, ae_isUnit_det_submatrix μ] with θ hθ hθD
  -- `G` is the square matrix `M` of the columns `colD`, and `M⁻¹ = adj(M) / det M`
  have hdet := hθD.2.1 colD
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hdet
  have hinv : (↑U⁻¹ : Matrix d d ℝ) = Matrix.diagonal (fun _ => (θ.D.submatrix id colD).det⁻¹)
      * (θ.D.submatrix id colD).adjugate := by
    rw [Matrix.coe_units_inv, hU, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_eq_diagonal_mul]
  obtain ⟨θ', -, hD, -, hin, hev⟩ := exists_cob_inside_exo B _ θ hθ (fun _ => U) (fun _ => U)
    (fun _ _ => (θ.D.submatrix id colD).det⁻¹)
    (fun _ _ => inv_ne_zero (isUnit_iff_ne_zero.1 hdet)) fun _ => hinv
  refine ⟨θ', hin, fun i j => ?_,
    funext fun x => (hev 1 x).trans (eval_cob_residual θ x hA U)⟩
  have h1 : (↑U⁻¹ : Matrix d d ℝ) * θ.D.submatrix id colD = 1 := by rw [← hU, Units.inv_mul]
  rw [hD]
  exact congrFun (congrFun h1 i) j

omit [Fintype T] in
/-- **With identity skips, under pre-RMSNorm.** -/
private theorem ae_exists_residual_rmsNorm_exo {d : Type} [Fintype d] [LinearOrder d]
    {A : Arch T d L} (B : ∀ ℓ, BlockRule_exo d (A.f ℓ)) (colD : d ↪ dOut) {ε : ℝ}
    (hA : A.χ = rmsNorm ε) (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : Params A dIn dOut,
      (∀ ℓ j k, (B ℓ).fixed j k → θ'.read ℓ j k = (B ℓ).value j k) ∧
      (∀ i j, j < i → θ'.D i (colD j) = 0) ∧ eval A 1 θ' = eval A 1 θ := by
  filter_upwards [ae_generic_readout_exo B colD μ (fun M => orthoRows Mᵀ)
    (by rw [Matrix.transpose_one]; exact orthoRows_one)
    fun F hF => hF.transpose.orthoRows] with θ hθ
  -- one orthogonal matrix, from the columns `colD` of the readout
  obtain ⟨Q, δ, hδ, hQ, hinv, htri⟩ :=
    exists_orthogonal_of_orthoRows (θ.D.submatrix id colD)ᵀ (hθ.1 0)
  obtain ⟨θ', -, hD, -, hin, hev⟩ := exists_cob_inside_exo B _ θ hθ (fun _ => Q) (fun _ => Q)
    (fun _ => δ) (fun _ => hδ) fun _ => hinv
  refine ⟨θ', hin, fun i j hij => ?_, funext fun x =>
    (hev 1 x).trans (eval_cob_residual_rmsNorm θ x ε hA Q hQ)⟩
  -- `(Q⁻¹ D)_{ij} = (Dᵀ Q)_{ji} = 0` for `j < i`
  have h2 := htri j i hij
  rw [← Matrix.transpose_apply (_ * _), Matrix.transpose_mul, Matrix.transpose_transpose] at h2
  rw [hD, coe_inv_of_mem_orthogonalGroup Q hQ]
  exact h2

end Rule

/-! ### The maps inside a block, kind by kind -/

section Kinds

variable {T d : Type} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]

/-- MLP units: no map. -/
private def mlpRule_exo {r w : Type} [Fintype w] (f : Matrix T r ℝ → Matrix T w ℝ) :
    BlockRule_exo d f where
  write _ W := W
  factor _ _ := 1
  Cond := Empty
  finite_cond := inferInstance
  cond _ _ := 1
  fixed _ _ := False
  value _ _ := 0
  write_mul _ _ _ := rfl
  write_diagonal _ _ W p b := (one_mul (W p b)).symm
  factor_one _ := rfl
  cond_diagonal q := q.elim
  analytic_write _ hW := hW
  analytic_cond _ q := q.elim
  point := ⟨0, fun q => q.elim, fun _ => rfl⟩
  exists_read X _ := ⟨X, fun _ _ => rfl, fun _ _ h => h.elim⟩

/-- **Gated units:** `(e_u, a_u) ↦ (e_u / λ, λ a_u)` with `λ` the entry of the value `e_u` in the
row `j₀`. -/
private noncomputable def gatedRule_exo (σ : ℝ → ℝ) (χ : Matrix T d ℝ → Matrix T d ℝ)
    (hid : Fin L → Type) [∀ ℓ, Fintype (hid ℓ)] (ℓ : Fin L) (j₀ : d) :
    BlockRule_exo d ((Arch.gated σ χ hid).f ℓ) where
  write X W := Matrix.of fun u b => X j₀ (.inr u) * W u b
  factor δ _ := δ j₀
  Cond := hid ℓ
  finite_cond := inferInstance
  cond u X := X j₀ (.inr u)
  fixed j k := match k with
    | .inl _ => False
    | .inr _ => j = j₀
  value _ _ := 1
  write_mul X W G := by
    ext u b
    simp only [Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  write_diagonal δ X W u b := by
    simp only [Matrix.of_apply, Matrix.diagonal_mul, mul_assoc]
  factor_one _ := rfl
  cond_diagonal u δ hδ X h := by
    rw [Matrix.diagonal_mul]
    exact mul_ne_zero (hδ _) h
  analytic_write hX hW := fun u b => (hX _ _).mul (hW _ _)
  analytic_cond hX u := hX _ _
  point := ⟨Matrix.of fun _ _ => 1, fun _ => one_ne_zero, fun W => by
    ext u b
    simp only [Matrix.of_apply, one_mul]⟩
  exists_read X hX := by
    obtain ⟨Y, hY1, hY2⟩ : ∃ Y : Matrix d (hid ℓ ⊕ hid ℓ) ℝ,
        (∀ a u, Y a (.inl u) = X a (.inl u)) ∧
          ∀ a u, Y a (.inr u) = X a (.inr u) * (X j₀ (.inr u))⁻¹ :=
      ⟨Matrix.of fun a p => match p with
        | .inl u => X a (.inl u)
        | .inr u => X a (.inr u) * (X j₀ (.inr u))⁻¹, fun _ _ => rfl, fun _ _ => rfl⟩
    refine ⟨Y, fun h W => ?_, ?_⟩
    · -- the factor `λ⁻¹` of the value cancels the factor `λ` of the write
      ext t b
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      have h0 : (h * Y) t (.inl u) = (h * X) t (.inl u) := by
        simp only [Matrix.mul_apply, hY1]
      have h1 : (h * Y) t (.inr u) = (h * X) t (.inr u) * (X j₀ (.inr u))⁻¹ := by
        simp only [Matrix.mul_apply, hY2, Finset.sum_mul, mul_assoc]
      show σ ((h * Y) t (.inl u)) * (h * Y) t (.inr u) * (X j₀ (.inr u) * W u b)
        = σ ((h * X) t (.inl u)) * (h * X) t (.inr u) * W u b
      rw [h0, h1]
      have := hX u
      field_simp
    · rintro j (u | u) hj
      · exact hj.elim
      · obtain rfl : j = j₀ := hj
        exact (hY2 j u).trans (mul_inv_cancel₀ (hX u))

omit [Fintype T] [DecidableEq d] in
/-- The scores with a position kernel depend on the queries and the keys only through the products
`W_Q K_{t s} W_Kᵀ`. -/
private theorem posScores_congr_exo {n : Type} [Fintype n] (c : ℝ) (Kr : T → T → Matrix n n ℝ)
    (b : T → T → ℝ) (h : Matrix T d ℝ) {WQ WK WQ' WK' : Matrix d n ℝ}
    (hs : ∀ t s, WQ' * Kr t s * WK'ᵀ = WQ * Kr t s * WKᵀ) :
    posScores c Kr b (h * WQ') (h * WK') = posScores c Kr b (h * WQ) (h * WK) := by
  have key : ∀ (P Q : Matrix d n ℝ) t s, (h * P) t ⬝ᵥ (Kr t s *ᵥ (h * Q) s)
      = (h * (P * Kr t s * Qᵀ) * hᵀ) t s := by
    intro P Q t s
    have e : h * (P * Kr t s * Qᵀ) * hᵀ = h * P * Kr t s * (h * Q)ᵀ := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e, Matrix.mul_apply_eq_vecMul, Matrix.mul_apply_eq_vecMul, Matrix.dotProduct_mulVec]
    rfl
  ext t s
  simp only [posScores, Matrix.of_apply, key, hs]

/-- **Heads with a position kernel that commutes with the matrices that multiply every plane by a
complex number:** `(W_Q, W_K) ↦ (W_Q K, W_K K^{-⊤})` with such a matrix `K`, that turns the row `j₁`
of `W_Q` into `(1, 0, …, 1, 0)`, and `(W_V, W_O) ↦ (W_V B⁻¹, B W_O)` with `B` the rows `r` of
`W_V`. -/
private noncomputable def rotaryRule_exo (sees : T → T → Prop) [DecidableRel sees]
    (χ : Matrix T d ℝ → Matrix T d ℝ) (H : Fin L → Type) [∀ ℓ, Fintype (H ℓ)] (m : Fin L → ℕ)
    (Kr : ∀ ℓ, T → T → Matrix (Fin (m ℓ) × Fin 2) (Fin (m ℓ) × Fin 2) ℝ)
    (b : ∀ ℓ, H ℓ → T → T → ℝ) (ℓ : Fin L)
    (hKr : ∀ t s a c, planeMatrix a c * Kr ℓ t s = Kr ℓ t s * planeMatrix a c) (j₁ : d)
    (r : Fin (m ℓ) × Fin 2 ↪ d) :
    BlockRule_exo d
      ((Arch.attentionPos sees χ H (fun ℓ => Fin (m ℓ) × Fin 2) Kr b).f ℓ) where
  write X W := Matrix.of fun p a => ∑ k', X (r p.2) (p.1, .inr (.inr k')) * W (p.1, k') a
  factor δ p := δ (r p.2)
  Cond := H ℓ ⊕ (H ℓ × Fin (m ℓ))
  finite_cond := inferInstance
  cond q X := match q with
    | .inl i => (Matrix.of fun k k' => X (r k) (i, .inr (.inr k'))).det
    | .inr (i, c) => X j₁ (i, .inl (c, 0))
  fixed j p := match p with
    | (_, .inl _) => j = j₁
    | (_, .inr (.inl _)) => False
    | (_, .inr (.inr _)) => ∃ k, j = r k
  value j p := match p with
    | (_, .inl k) => if k.2 = 0 then 1 else 0
    | (_, .inr (.inl _)) => 0
    | (_, .inr (.inr k)) => if j = r k then 1 else 0
  write_mul X W G := by
    ext p a
    simp only [Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  write_diagonal δ X W p a := by
    simp only [Matrix.of_apply, Matrix.diagonal_mul, Finset.mul_sum, mul_assoc]
  factor_one _ := rfl
  cond_diagonal q δ hδ X h := by
    rcases q with i | ⟨i, c⟩
    · have e : (Matrix.of fun k k' => (Matrix.diagonal δ * X) (r k) (i, .inr (.inr k')))
          = Matrix.diagonal (fun k => δ (r k))
            * Matrix.of fun k k' => X (r k) (i, .inr (.inr k')) := by
        ext k k'
        simp only [Matrix.of_apply, Matrix.diagonal_mul]
      show (Matrix.of fun k k' => (Matrix.diagonal δ * X) (r k) (i, .inr (.inr k'))).det ≠ 0
      rw [e, Matrix.det_mul, Matrix.det_diagonal]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => hδ _) h
    · show (Matrix.diagonal δ * X) j₁ (i, .inl (c, 0)) ≠ 0
      rw [Matrix.diagonal_mul]
      exact mul_ne_zero (hδ _) h
  analytic_write hX hW := fun p a =>
    Finset.analyticOnNhd_fun_sum _ fun k' _ => (hX _ _).mul (hW _ _)
  analytic_cond hX q := by
    rcases q with i | ⟨i, c⟩
    · exact EntriesAnalytic.det fun k k' => hX _ _
    · exact hX _ _
  point := by
    refine ⟨Matrix.of fun j p => match p with
      | (_, .inl _) => 1
      | (_, .inr (.inl _)) => 0
      | (_, .inr (.inr k)) => if j = r k then 1 else 0, fun q => ?_, fun W => ?_⟩
    · rcases q with i | ⟨i, c⟩
      · have e : (Matrix.of fun k k' => if r k = r k' then (1 : ℝ) else 0) = 1 := by
          ext k k'
          simp only [Matrix.of_apply, r.injective.eq_iff, Matrix.one_apply]
        show (Matrix.of fun k k' => if r k = r k' then (1 : ℝ) else 0).det ≠ 0
        rw [e, Matrix.det_one]
        exact one_ne_zero
      · exact one_ne_zero
    · ext ⟨i, k⟩ a
      show ∑ k', (if r k = r k' then (1 : ℝ) else 0) * W (i, k') a = W (i, k) a
      simp only [r.injective.eq_iff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
  exists_read X hX := by
    -- the maps for the queries and the keys of every head
    choose WQ WK hs hrow using fun i : H ℓ => exists_queries_first_row (d := d)
      (fun ts : T × T => Kr ℓ ts.1 ts.2) (fun ts => hKr ts.1 ts.2)
      (Matrix.of fun j k => X j (i, .inl k)) (Matrix.of fun j k => X j (i, .inr (.inl k))) j₁
      fun c => .inl (hX (.inr (i, c)))
    -- the rows `r` of the values
    obtain ⟨V, hV⟩ : ∃ V : H ℓ → Matrix (Fin (m ℓ) × Fin 2) (Fin (m ℓ) × Fin 2) ℝ,
        V = fun i => Matrix.of fun k k' => X (r k) (i, .inr (.inr k')) := ⟨_, rfl⟩
    have hdet : ∀ i, IsUnit (V i).det := fun i => by
      rw [hV]
      exact isUnit_iff_ne_zero.2 (hX (.inl i))
    refine ⟨Matrix.of fun j p => match p with
      | (i, .inl k) => WQ i j k
      | (i, .inr (.inl k)) => WK i j k
      | (i, .inr (.inr k)) => ∑ k', X j (i, .inr (.inr k')) * (V i)⁻¹ k' k, fun h W => ?_, ?_⟩
    · rw [f_attentionPos_mul, f_attentionPos_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      -- the scores depend on `W_Q K_{t s} W_Kᵀ`, and the output on `W_V W_O`
      refine congrArg₂ (fun Z C => attnWeights sees Z * h * C)
        (posScores_congr_exo _ _ _ h fun t s => hs i (t, s)) ?_
      have e : (Matrix.of fun k (a : d) => ∑ k', X (r k) (i, .inr (.inr k')) * W (i, k') a)
          = V i * Matrix.of fun k a => W (i, k) a := by
        rw [hV]
        ext k a
        simp only [Matrix.mul_apply, Matrix.of_apply]
      show ((Matrix.of fun j k => X j (i, .inr (.inr k))) * (V i)⁻¹)
          * (Matrix.of fun k (a : d) => ∑ k', X (r k) (i, .inr (.inr k')) * W (i, k') a) = _
      rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc (V i)⁻¹, Matrix.nonsing_inv_mul _ (hdet i),
        Matrix.one_mul]
      rfl
    · rintro j ⟨i, k | k | k⟩ hj
      · obtain rfl : j = j₁ := hj
        obtain ⟨c, k⟩ := k
        show WQ i j (c, k) = if k = 0 then 1 else 0
        fin_cases k
        · exact (hrow i c).1
        · exact (hrow i c).2
      · exact hj.elim
      · obtain ⟨k₀, rfl⟩ := hj
        show ∑ k', X (r k₀) (i, .inr (.inr k')) * (V i)⁻¹ k' k = if r k₀ = r k then 1 else 0
        have e : (V i * (V i)⁻¹) k₀ k = if k₀ = k then 1 else 0 := by
          rw [Matrix.mul_nonsing_inv _ (hdet i), Matrix.one_apply]
        rw [Matrix.mul_apply, hV] at e
        rw [hV]
        simp only [r.injective.eq_iff]
        exact e

/-- **Two parts side by side:** the maps inside the two parts. -/
private def sumRule_exo {A B : Arch T d L} (ℓ : Fin L) (a : BlockRule_exo d (A.f ℓ))
    (b : BlockRule_exo d (B.f ℓ)) : BlockRule_exo d ((A.sum B).f ℓ) where
  write X W := Matrix.of fun p c => Sum.elim
    (fun p => a.write (X.submatrix id Sum.inl) (W.submatrix Sum.inl id) p c)
    (fun p => b.write (X.submatrix id Sum.inr) (W.submatrix Sum.inr id) p c) p
  factor δ := Sum.elim (a.factor δ) (b.factor δ)
  Cond := a.Cond ⊕ b.Cond
  finite_cond := by
    have := a.finite_cond
    have := b.finite_cond
    infer_instance
  cond q X := Sum.elim (fun q => a.cond q (X.submatrix id Sum.inl))
    (fun q => b.cond q (X.submatrix id Sum.inr)) q
  fixed j := Sum.elim (a.fixed j) (b.fixed j)
  value j := Sum.elim (a.value j) (b.value j)
  write_mul X W G := by
    ext (p | p) c
    · exact congrFun (congrFun (a.write_mul _ (W.submatrix Sum.inl id) G) p) c
    · exact congrFun (congrFun (b.write_mul _ (W.submatrix Sum.inr id) G) p) c
  write_diagonal δ X W p c := by
    rcases p with p | p
    · exact a.write_diagonal δ (X.submatrix id Sum.inl) _ p c
    · exact b.write_diagonal δ (X.submatrix id Sum.inr) _ p c
  factor_one := by
    rintro (p | p)
    · exact a.factor_one p
    · exact b.factor_one p
  cond_diagonal := by
    rintro (q | q) δ hδ X h
    · exact a.cond_diagonal q δ hδ (X.submatrix id Sum.inl) h
    · exact b.cond_diagonal q δ hδ (X.submatrix id Sum.inr) h
  analytic_write hX hW := by
    rintro (p | p) c
    · exact a.analytic_write (fun i j => hX i (.inl j)) (fun i j => hW (.inl i) j) p c
    · exact b.analytic_write (fun i j => hX i (.inr j)) (fun i j => hW (.inr i) j) p c
  analytic_cond hX := by
    rintro (q | q)
    · exact a.analytic_cond (fun i j => hX i (.inl j)) q
    · exact b.analytic_cond (fun i j => hX i (.inr j)) q
  point := by
    obtain ⟨X, h1, h2⟩ := a.point
    obtain ⟨Y, h3, h4⟩ := b.point
    refine ⟨Matrix.of fun j => Sum.elim (X j) (Y j), ?_, fun W => ?_⟩
    · rintro (q | q)
      · exact h1 q
      · exact h3 q
    · ext (p | p) c
      · exact congrFun (congrFun (h2 (W.submatrix Sum.inl id)) p) c
      · exact congrFun (congrFun (h4 (W.submatrix Sum.inr id)) p) c
  exists_read X hX := by
    obtain ⟨Y, h1, h2⟩ := a.exists_read (X.submatrix id Sum.inl) fun q => hX (.inl q)
    obtain ⟨Z, h3, h4⟩ := b.exists_read (X.submatrix id Sum.inr) fun q => hX (.inr q)
    refine ⟨Matrix.of fun j => Sum.elim (Y j) (Z j), fun h W => ?_, ?_⟩
    · refine (f_sum_mul A B ℓ h _ _).trans (Eq.trans ?_ (f_sum_mul A B ℓ h X W).symm)
      exact congrArg₂ (· + ·) (h1 h (W.submatrix Sum.inl id)) (h3 h (W.submatrix Sum.inr id))
    · rintro j (k | k) hj
      · exact h2 j k hj
      · exact h4 j k hj

end Kinds

variable {T d dIn dOut : Type} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut]
  {H hid : Fin L → Type} {m : Fin L → ℕ} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (hid ℓ)]
  (sees : T → T → Prop) [DecidableRel sees] (σ : ℝ → ℝ) (χ : Matrix T d ℝ → Matrix T d ℝ)
  (pos : T → ℕ) (b : ∀ ℓ, H ℓ → T → T → ℝ)
  (R : ReductionRows dIn d dOut H (fun ℓ => Fin (m ℓ) × Fin 2) hid) (rowQuery : Fin L → d)

/-! ### The fixed entries and their values -/

omit [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- The entries fixed inside the layers with rotary embeddings, attention blocks and gated blocks:
the row `rowQuery` of the queries and the rows `rowHead` of the values of every head, and the row
`rowValue` of the value matrix of the gated units. -/
def insideRotaryGated :
    Params.Entry (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn dOut → Prop
  | .inr (.inl ⟨ℓ, j, .inl (_, .inl _)⟩) => j = rowQuery ℓ
  | .inr (.inl ⟨ℓ, j, .inl (_, .inr (.inr _))⟩) => ∃ k, j = R.rowHead ℓ k
  | .inr (.inl ⟨_, j, .inr (.inr _)⟩) => j = R.rowValue
  | _ => False

/-- The same with attention blocks and MLP blocks. -/
def insideRotaryMlp :
    Params.Entry (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut → Prop
  | .inr (.inl ⟨ℓ, j, .inl (_, .inl _)⟩) => j = rowQuery ℓ
  | .inr (.inl ⟨ℓ, j, .inl (_, .inr (.inr _))⟩) => ∃ k, j = R.rowHead ℓ k
  | _ => False

open Classical in
/-- The fixed values: in the queries `(1, 0, …, 1, 0)`, elsewhere those of `fixedValueGated`. -/
noncomputable def fixedValueRotaryGated :
    Params.Entry (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn dOut → ℝ
  | .inl (x, j) => if x = R.rowE j then 1 else 0
  | .inr (.inl ⟨_, _, .inl (_, .inl k)⟩) => if k.2 = 0 then 1 else 0
  | .inr (.inl ⟨ℓ, j, .inl (_, .inr (.inr k))⟩) => if j = R.rowHead ℓ k then 1 else 0
  | .inr (.inl ⟨_, _, .inr (.inr _)⟩) => 1
  | .inr (.inl _) => 0
  | .inr (.inr (.inl ⟨ℓ, p, j⟩)) => if p = R.rowWrite ℓ j then 1 else 0
  | .inr (.inr (.inr (i, y))) => if y = R.colD i then 1 else 0

open Classical in
/-- The fixed values: in the queries `(1, 0, …, 1, 0)`, elsewhere those of `fixedValueMlp`. -/
noncomputable def fixedValueRotaryMlp :
    Params.Entry (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut → ℝ
  | .inl (x, j) => if x = R.rowE j then 1 else 0
  | .inr (.inl ⟨_, _, .inl (_, .inl k)⟩) => if k.2 = 0 then 1 else 0
  | .inr (.inl ⟨ℓ, j, .inl (_, .inr (.inr k))⟩) => if j = R.rowHead ℓ k then 1 else 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl ⟨ℓ, p, j⟩)) => if p = R.rowWrite ℓ j then 1 else 0
  | .inr (.inr (.inr (i, y))) => if y = R.colD i then 1 else 0

/-- The entries fixed by the changes of basis without skips, as `basisSkiplessGated`. -/
def basisSkiplessRotaryGated :
    Params.Entry (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn dOut → Prop
  | .inl (x, _) => ∃ i, x = R.rowE i
  | .inr (.inr (.inl ⟨ℓ, p, _⟩)) => ∃ i, p = R.rowWrite ℓ i
  | _ => False

/-- The entries fixed by the one change of basis of a residual network, as `basisResidualGated`. -/
def basisResidualRotaryGated :
    Params.Entry (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn dOut → Prop
  | .inr (.inr (.inr (_, y))) => ∃ j, y = R.colD j
  | _ => False

/-- The same under pre-RMSNorm, without skips, as `basisSkiplessGatedRMS`. -/
def basisSkiplessRotaryGatedRMS [LinearOrder d] :
    Params.Entry (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn dOut → Prop
  | .inl (x, j) => ∃ i, x = R.rowE i ∧ i < j
  | .inr (.inr (.inl ⟨ℓ, p, j⟩)) => ∃ i, p = R.rowWrite ℓ i ∧ i < j
  | _ => False

/-- The same under pre-RMSNorm, with identity skips, as `basisResidualGatedRMS`. -/
def basisResidualRotaryGatedRMS [LinearOrder d] :
    Params.Entry (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn dOut → Prop
  | .inr (.inr (.inr (i, y))) => ∃ j, y = R.colD j ∧ j < i
  | _ => False

/-- The entries fixed by the changes of basis without skips, as `basisSkiplessMlp`. -/
def basisSkiplessRotaryMlp :
    Params.Entry (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut → Prop
  | .inl (x, _) => ∃ i, x = R.rowE i
  | .inr (.inr (.inl ⟨ℓ, p, _⟩)) => ∃ i, p = R.rowWrite ℓ i
  | _ => False

/-- The entries fixed by the one change of basis of a residual network, as `basisResidualMlp`. -/
def basisResidualRotaryMlp :
    Params.Entry (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut → Prop
  | .inr (.inr (.inr (_, y))) => ∃ j, y = R.colD j
  | _ => False

/-- The same under pre-RMSNorm, without skips, as `basisSkiplessMlpRMS`. -/
def basisSkiplessRotaryMlpRMS [LinearOrder d] :
    Params.Entry (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut → Prop
  | .inl (x, j) => ∃ i, x = R.rowE i ∧ i < j
  | .inr (.inr (.inl ⟨ℓ, p, j⟩)) => ∃ i, p = R.rowWrite ℓ i ∧ i < j
  | _ => False

/-- The same under pre-RMSNorm, with identity skips, as `basisResidualMlpRMS`. -/
def basisResidualRotaryMlpRMS [LinearOrder d] :
    Params.Entry (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut → Prop
  | .inr (.inr (.inr (i, y))) => ∃ j, y = R.colD j ∧ j < i
  | _ => False

/-! ### The rules for these networks -/

omit [Fintype T] in
/-- The kernel of rotary embeddings with the standard angles commutes with the matrices that
multiply every plane by a complex number. -/
private theorem planeMatrix_mul_standard_exo (k : ℕ) (t s : T) (a c : Fin k → ℝ) :
    planeMatrix a c * rotKernel (rotaryPow (standardAngle k) 1) pos t s
      = rotKernel (rotaryPow (standardAngle k) 1) pos t s * planeMatrix a c := by
  have h : rotaryPow (standardAngle k) 1 = planeMatrix
      (fun c => Real.cos (((1 : ℤ) : ℝ) * standardAngle k c))
      fun c => -Real.sin (((1 : ℤ) : ℝ) * standardAngle k c) := by
    ext p q
    simp only [rotaryPow, planeMatrix, Matrix.of_apply, neg_neg]
  rw [h]
  exact planeMatrix_mul_rotKernel _ _ pos t s a c

/-- Attention blocks with rotary embeddings and gated blocks. -/
private noncomputable def rotaryGatedRule_exo [DecidableEq d] (ℓ : Fin L) :
    BlockRule_exo d ((Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b).f ℓ) :=
  sumRule_exo ℓ (rotaryRule_exo sees χ H m
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) pos) b ℓ
      (planeMatrix_mul_standard_exo pos (m ℓ)) (rowQuery ℓ) (R.rowHead ℓ))
    (gatedRule_exo σ χ hid ℓ R.rowValue)

/-- Attention blocks with rotary embeddings and MLP blocks. -/
private noncomputable def rotaryMlpRule_exo [DecidableEq d] (ℓ : Fin L) :
    BlockRule_exo d ((Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b).f ℓ) :=
  sumRule_exo ℓ (rotaryRule_exo sees χ H m
      (fun ℓ => rotKernel (rotaryPow (standardAngle (m ℓ)) 1) pos) b ℓ
      (planeMatrix_mul_standard_exo pos (m ℓ)) (rowQuery ℓ) (R.rowHead ℓ))
    (mlpRule_exo ((Arch.mlp (T := T) (d := d) σ χ hid).f ℓ))

omit [Fintype dIn] [Fintype dOut] in
/-- The entries of `insideRotaryGated` get their values if the reads have the entries that the rules
fix. -/
private theorem entry_insideRotaryGated_exo [DecidableEq d]
    (θ' : Params (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn dOut)
    (h : ∀ ℓ j k, (rotaryGatedRule_exo sees σ χ pos b R rowQuery ℓ).fixed j k →
      θ'.read ℓ j k = (rotaryGatedRule_exo sees σ χ pos b R rowQuery ℓ).value j k)
    (e : Params.Entry (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn dOut)
    (he : insideRotaryGated sees σ χ pos b R rowQuery e) :
    θ'.entry e = fixedValueRotaryGated sees σ χ pos b R e := by
  rcases e with ⟨x, j⟩ | ⟨ℓ, j, (⟨i, k | k | k⟩ | (u | u))⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
  · exact he.elim
  · exact (h ℓ j (.inl (i, .inl k)) he).trans (by
      show (if k.2 = 0 then (1 : ℝ) else 0) = _
      simp only [fixedValueRotaryGated])
  · exact he.elim
  · exact (h ℓ j (.inl (i, .inr (.inr k))) he).trans (by
      show (if j = R.rowHead ℓ k then (1 : ℝ) else 0) = _
      simp only [fixedValueRotaryGated]
      congr)
  · exact he.elim
  · exact h ℓ j (.inr (.inr u)) he
  · exact he.elim
  · exact he.elim

omit [Fintype dIn] [Fintype dOut] in
/-- The same for attention blocks and MLP blocks. -/
private theorem entry_insideRotaryMlp_exo [DecidableEq d]
    (θ' : Params (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut)
    (h : ∀ ℓ j k, (rotaryMlpRule_exo sees σ χ pos b R rowQuery ℓ).fixed j k →
      θ'.read ℓ j k = (rotaryMlpRule_exo sees σ χ pos b R rowQuery ℓ).value j k)
    (e : Params.Entry (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut)
    (he : insideRotaryMlp sees σ χ pos b R rowQuery e) :
    θ'.entry e = fixedValueRotaryMlp sees σ χ pos b R e := by
  rcases e with ⟨x, j⟩ | ⟨ℓ, j, (⟨i, k | k | k⟩ | u)⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
  · exact he.elim
  · exact (h ℓ j (.inl (i, .inl k)) he).trans (by
      show (if k.2 = 0 then (1 : ℝ) else 0) = _
      simp only [fixedValueRotaryMlp])
  · exact he.elim
  · exact (h ℓ j (.inl (i, .inr (.inr k))) he).trans (by
      show (if j = R.rowHead ℓ k then (1 : ℝ) else 0) = _
      simp only [fixedValueRotaryMlp]
      congr)
  · exact he.elim
  · exact he.elim
  · exact he.elim

/-! ### The reductions are lossless -/

open Classical in
/-- **Rotary embeddings, attention blocks and gated blocks, without skips, without normalization:**
the reduction is lossless. -/
theorem isLosslessReduction_skiplessRotaryGated
    (μ : Measure (Params
      (Arch.attentionRotaryGated (d := d) sees σ id H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReduction (Arch.attentionRotaryGated sees σ id H m hid pos b) 0 μ
      (Finset.univ.filter fun e =>
        insideRotaryGated sees σ id pos b R rowQuery e
          ∨ basisSkiplessRotaryGated sees σ id pos b R e)
      (fixedValueRotaryGated sees σ id pos b R) := by
  filter_upwards [ae_exists_skipless_exo
    (rotaryGatedRule_exo sees σ id pos b R rowQuery)
    R.rowE R.colD R.rowWrite rfl μ] with θ ⟨θ', hin, hE, hW, hev⟩
  refine ⟨θ', fun e he => ?_, hev⟩
  rcases (Finset.mem_filter.1 he).2 with h | h
  · exact entry_insideRotaryGated_exo sees σ id pos b R rowQuery θ' hin e h
  · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
    · obtain ⟨i, rfl⟩ := h
      refine (hE i j).trans ?_
      simp only [fixedValueRotaryGated, R.rowE.injective.eq_iff, Matrix.one_apply]
    · exact h.elim
    · obtain ⟨i, rfl⟩ := h
      refine (hW ℓ i j).trans ?_
      simp only [fixedValueRotaryGated, (R.rowWrite ℓ).injective.eq_iff, Matrix.one_apply]
    · exact h.elim

open Classical in
/-- **Rotary embeddings, attention blocks and gated blocks, with identity skips, without
normalization:** the reduction is lossless. -/
theorem isLosslessReduction_residualRotaryGated
    (μ : Measure (Params
      (Arch.attentionRotaryGated (d := d) sees σ id H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReduction (Arch.attentionRotaryGated sees σ id H m hid pos b) 1 μ
      (Finset.univ.filter fun e =>
        insideRotaryGated sees σ id pos b R rowQuery e
          ∨ basisResidualRotaryGated sees σ id pos b R e)
      (fixedValueRotaryGated sees σ id pos b R) := by
  filter_upwards [ae_exists_residual_exo
    (rotaryGatedRule_exo sees σ id pos b R rowQuery)
    R.colD rfl μ] with θ ⟨θ', hin, hD, hev⟩
  refine ⟨θ', fun e he => ?_, hev⟩
  rcases (Finset.mem_filter.1 he).2 with h | h
  · exact entry_insideRotaryGated_exo sees σ id pos b R rowQuery θ' hin e h
  · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · obtain ⟨j, rfl⟩ := h
      refine (hD i j).trans ?_
      simp only [fixedValueRotaryGated, R.colD.injective.eq_iff, Matrix.one_apply, eq_comm]

open Classical in
/-- **Rotary embeddings, attention blocks and gated blocks, without skips, under pre-RMSNorm:** the
reduction is lossless. -/
theorem isLosslessReduction_skiplessRotaryGated_rmsNorm [LinearOrder d] (ε : ℝ)
    (μ : Measure (Params
      (Arch.attentionRotaryGated (d := d) sees σ (rmsNorm ε) H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReduction (Arch.attentionRotaryGated sees σ (rmsNorm ε) H m hid pos b) 0 μ
      (Finset.univ.filter fun e =>
        insideRotaryGated sees σ (rmsNorm ε) pos b R rowQuery e
          ∨ basisSkiplessRotaryGatedRMS sees σ (rmsNorm ε) pos b R e)
      (fixedValueRotaryGated sees σ (rmsNorm ε) pos b R) := by
  filter_upwards [ae_exists_skipless_rmsNorm_exo
    (rotaryGatedRule_exo sees σ (rmsNorm ε) pos b R rowQuery)
    R.rowE R.colD R.rowWrite rfl μ] with θ ⟨θ', hin, hE, hW, hev⟩
  refine ⟨θ', fun e he => ?_, hev⟩
  rcases (Finset.mem_filter.1 he).2 with h | h
  · exact entry_insideRotaryGated_exo sees σ (rmsNorm ε) pos b R rowQuery θ' hin e h
  · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
    · obtain ⟨i, rfl, hij⟩ := h
      refine (hE i j hij).trans ?_
      simp only [fixedValueRotaryGated, R.rowE.injective.eq_iff, hij.ne, ite_false]
    · exact h.elim
    · obtain ⟨i, rfl, hij⟩ := h
      refine (hW ℓ i j hij).trans ?_
      simp only [fixedValueRotaryGated, (R.rowWrite ℓ).injective.eq_iff, hij.ne, ite_false]
    · exact h.elim

open Classical in
/-- **Rotary embeddings, attention blocks and gated blocks, with identity skips, under
pre-RMSNorm:** the reduction is lossless. -/
theorem isLosslessReduction_residualRotaryGated_rmsNorm [LinearOrder d] (ε : ℝ)
    (μ : Measure (Params
      (Arch.attentionRotaryGated (d := d) sees σ (rmsNorm ε) H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReduction (Arch.attentionRotaryGated sees σ (rmsNorm ε) H m hid pos b) 1 μ
      (Finset.univ.filter fun e =>
        insideRotaryGated sees σ (rmsNorm ε) pos b R rowQuery e
          ∨ basisResidualRotaryGatedRMS sees σ (rmsNorm ε) pos b R e)
      (fixedValueRotaryGated sees σ (rmsNorm ε) pos b R) := by
  filter_upwards [ae_exists_residual_rmsNorm_exo
    (rotaryGatedRule_exo sees σ (rmsNorm ε) pos b R rowQuery)
    R.colD rfl μ] with θ ⟨θ', hin, hD, hev⟩
  refine ⟨θ', fun e he => ?_, hev⟩
  rcases (Finset.mem_filter.1 he).2 with h | h
  · exact entry_insideRotaryGated_exo sees σ (rmsNorm ε) pos b R rowQuery θ' hin e h
  · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · obtain ⟨j, rfl, hij⟩ := h
      refine (hD i j hij).trans ?_
      simp only [fixedValueRotaryGated, R.colD.injective.eq_iff, hij.ne, ite_false]

open Classical in
/-- **Rotary embeddings, attention blocks and MLP blocks, without skips, without normalization:**
the reduction is lossless. -/
theorem isLosslessReduction_skiplessRotaryMlp
    (μ : Measure (Params
      (Arch.attentionRotaryMlp (d := d) sees σ id H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReduction (Arch.attentionRotaryMlp sees σ id H m hid pos b) 0 μ
      (Finset.univ.filter fun e =>
        insideRotaryMlp sees σ id pos b R rowQuery e
          ∨ basisSkiplessRotaryMlp sees σ id pos b R e)
      (fixedValueRotaryMlp sees σ id pos b R) := by
  filter_upwards [ae_exists_skipless_exo
    (rotaryMlpRule_exo sees σ id pos b R rowQuery)
    R.rowE R.colD R.rowWrite rfl μ] with θ ⟨θ', hin, hE, hW, hev⟩
  refine ⟨θ', fun e he => ?_, hev⟩
  rcases (Finset.mem_filter.1 he).2 with h | h
  · exact entry_insideRotaryMlp_exo sees σ id pos b R rowQuery θ' hin e h
  · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
    · obtain ⟨i, rfl⟩ := h
      refine (hE i j).trans ?_
      simp only [fixedValueRotaryMlp, R.rowE.injective.eq_iff, Matrix.one_apply]
    · exact h.elim
    · obtain ⟨i, rfl⟩ := h
      refine (hW ℓ i j).trans ?_
      simp only [fixedValueRotaryMlp, (R.rowWrite ℓ).injective.eq_iff, Matrix.one_apply]
    · exact h.elim

open Classical in
/-- **Rotary embeddings, attention blocks and MLP blocks, with identity skips, without
normalization:** the reduction is lossless. -/
theorem isLosslessReduction_residualRotaryMlp
    (μ : Measure (Params
      (Arch.attentionRotaryMlp (d := d) sees σ id H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReduction (Arch.attentionRotaryMlp sees σ id H m hid pos b) 1 μ
      (Finset.univ.filter fun e =>
        insideRotaryMlp sees σ id pos b R rowQuery e
          ∨ basisResidualRotaryMlp sees σ id pos b R e)
      (fixedValueRotaryMlp sees σ id pos b R) := by
  filter_upwards [ae_exists_residual_exo
    (rotaryMlpRule_exo sees σ id pos b R rowQuery)
    R.colD rfl μ] with θ ⟨θ', hin, hD, hev⟩
  refine ⟨θ', fun e he => ?_, hev⟩
  rcases (Finset.mem_filter.1 he).2 with h | h
  · exact entry_insideRotaryMlp_exo sees σ id pos b R rowQuery θ' hin e h
  · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · obtain ⟨j, rfl⟩ := h
      refine (hD i j).trans ?_
      simp only [fixedValueRotaryMlp, R.colD.injective.eq_iff, Matrix.one_apply, eq_comm]

open Classical in
/-- **Rotary embeddings, attention blocks and MLP blocks, without skips, under pre-RMSNorm:** the
reduction is lossless. -/
theorem isLosslessReduction_skiplessRotaryMlp_rmsNorm [LinearOrder d] (ε : ℝ)
    (μ : Measure (Params
      (Arch.attentionRotaryMlp (d := d) sees σ (rmsNorm ε) H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReduction (Arch.attentionRotaryMlp sees σ (rmsNorm ε) H m hid pos b) 0 μ
      (Finset.univ.filter fun e =>
        insideRotaryMlp sees σ (rmsNorm ε) pos b R rowQuery e
          ∨ basisSkiplessRotaryMlpRMS sees σ (rmsNorm ε) pos b R e)
      (fixedValueRotaryMlp sees σ (rmsNorm ε) pos b R) := by
  filter_upwards [ae_exists_skipless_rmsNorm_exo
    (rotaryMlpRule_exo sees σ (rmsNorm ε) pos b R rowQuery)
    R.rowE R.colD R.rowWrite rfl μ] with θ ⟨θ', hin, hE, hW, hev⟩
  refine ⟨θ', fun e he => ?_, hev⟩
  rcases (Finset.mem_filter.1 he).2 with h | h
  · exact entry_insideRotaryMlp_exo sees σ (rmsNorm ε) pos b R rowQuery θ' hin e h
  · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
    · obtain ⟨i, rfl, hij⟩ := h
      refine (hE i j hij).trans ?_
      simp only [fixedValueRotaryMlp, R.rowE.injective.eq_iff, hij.ne, ite_false]
    · exact h.elim
    · obtain ⟨i, rfl, hij⟩ := h
      refine (hW ℓ i j hij).trans ?_
      simp only [fixedValueRotaryMlp, (R.rowWrite ℓ).injective.eq_iff, hij.ne, ite_false]
    · exact h.elim

open Classical in
/-- **Rotary embeddings, attention blocks and MLP blocks, with identity skips, under pre-RMSNorm:**
the reduction is lossless. -/
theorem isLosslessReduction_residualRotaryMlp_rmsNorm [LinearOrder d] (ε : ℝ)
    (μ : Measure (Params
      (Arch.attentionRotaryMlp (d := d) sees σ (rmsNorm ε) H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] :
    IsLosslessReduction (Arch.attentionRotaryMlp sees σ (rmsNorm ε) H m hid pos b) 1 μ
      (Finset.univ.filter fun e =>
        insideRotaryMlp sees σ (rmsNorm ε) pos b R rowQuery e
          ∨ basisResidualRotaryMlpRMS sees σ (rmsNorm ε) pos b R e)
      (fixedValueRotaryMlp sees σ (rmsNorm ε) pos b R) := by
  filter_upwards [ae_exists_residual_rmsNorm_exo
    (rotaryMlpRule_exo sees σ (rmsNorm ε) pos b R rowQuery)
    R.colD rfl μ] with θ ⟨θ', hin, hD, hev⟩
  refine ⟨θ', fun e he => ?_, hev⟩
  rcases (Finset.mem_filter.1 he).2 with h | h
  · exact entry_insideRotaryMlp_exo sees σ (rmsNorm ε) pos b R rowQuery θ' hin e h
  · rcases e with ⟨x, j⟩ | ⟨ℓ, j, p⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · obtain ⟨j, rfl, hij⟩ := h
      refine (hD i j hij).trans ?_
      simp only [fixedValueRotaryMlp, R.colD.injective.eq_iff, hij.ne, ite_false]

/-! ### The number of fixed entries -/

/-- The fixed entries of the changes of basis are as many as without rotary embeddings, and only the
entries inside the layers are counted anew: if `p ∨ q` has `n + k` elements and `p` has `k`, then
`p' ∨ q` has `n + k'` elements, where `k'` is the number for `p'` and `q` excludes `p` and `p'`. -/
private theorem card_or_exo {X : Type} [Finite X] {p p' q q' : X → Prop} {n k k' : ℕ}
    (h : Nat.card {e // p e ∨ q e} = n + k) (hp : Nat.card {e // p e} = k)
    (hp' : Nat.card {e // p' e} = k') (hq : ∀ e, q' e ↔ q e) (hd : ∀ e, q e → ¬ p e)
    (hd' : ∀ e, q e → ¬ p' e) : Nat.card {e // p' e ∨ q' e} = n + k' := by
  classical
  have key : ∀ s : X → Prop, (∀ e, q e → ¬ s e) →
      Nat.card {e // s e ∨ q e} = Nat.card {e // s e} + Nat.card {e // q e} := by
    intro s hs
    rw [← Nat.card_sum, ← Nat.card_congr (subtypeOrEquiv s q
      (Pi.disjoint_iff.2 fun e => Prop.disjoint_iff.2 fun he => hs e he.2 he.1))]
  rw [key p hd, hp] at h
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun e => or_congr_right (hq e)), key p' hd', hp']
  omega

omit [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- The entries fixed inside the layers are `2 m + (2 m)²` per head and `1` per gated hidden unit.
-/
private theorem card_insideRotaryGated_exo :
    Nat.card {e : Params.Entry (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn
        dOut //
        insideRotaryGated sees σ χ pos b R rowQuery e}
      = ∑ ℓ, (Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) + Fintype.card (hid ℓ)) := by
  let F : (Σ ℓ, ((H ℓ × (Fin (m ℓ) × Fin 2))
        ⊕ (H ℓ × ((Fin (m ℓ) × Fin 2) × (Fin (m ℓ) × Fin 2)))) ⊕ hid ℓ) →
      {e : Params.Entry (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn dOut //
        insideRotaryGated sees σ χ pos b R rowQuery e} := fun x => match x with
      | ⟨ℓ, .inl (.inl (i, c))⟩ => ⟨.inr (.inl ⟨ℓ, rowQuery ℓ, .inl (i, .inl c)⟩), rfl⟩
      | ⟨ℓ, .inl (.inr (i, k, c))⟩ =>
        ⟨.inr (.inl ⟨ℓ, R.rowHead ℓ k, .inl (i, .inr (.inr c))⟩), k, rfl⟩
      | ⟨ℓ, .inr u⟩ => ⟨.inr (.inl ⟨ℓ, R.rowValue, .inr (.inr u)⟩), rfl⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨ℓ, x⟩ ⟨ℓ', x'⟩ he
      -- the entry tells the block
      have hℓ : ℓ = ℓ' := by
        have h := congrArg (fun e => match e.1 with
          | .inr (.inl ⟨ℓ, _⟩) => some ℓ
          | _ => none) he
        rcases x with ((⟨i, c⟩ | ⟨i, k, c⟩) | u) <;>
          rcases x' with ((⟨i', c'⟩ | ⟨i', k', c'⟩) | u') <;>
          exact Option.some.inj h
      subst hℓ
      have h := congrArg Subtype.val he
      rcases x with ((⟨i, c⟩ | ⟨i, k, c⟩) | u) <;>
        rcases x' with ((⟨i', c'⟩ | ⟨i', k', c'⟩) | u') <;> simp_all [F]
    · rintro ⟨⟨x, j⟩ | ⟨ℓ, j, (⟨i, k | k | k⟩ | (u | u))⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩, he⟩
      · exact he.elim
      · obtain rfl : j = rowQuery ℓ := he
        exact ⟨⟨ℓ, .inl (.inl (i, k))⟩, rfl⟩
      · exact he.elim
      · obtain ⟨k', rfl⟩ := he
        exact ⟨⟨ℓ, .inl (.inr (i, k', k))⟩, rfl⟩
      · exact he.elim
      · obtain rfl : j = R.rowValue := he
        exact ⟨⟨ℓ, .inr u⟩, rfl⟩
      · exact he.elim
      · exact he.elim
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sigma]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

omit [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- The entries fixed inside the layers are `2 m + (2 m)²` per head. -/
private theorem card_insideRotaryMlp_exo :
    Nat.card {e : Params.Entry (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut //
        insideRotaryMlp sees σ χ pos b R rowQuery e}
      = ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) := by
  let F : (Σ ℓ, (H ℓ × (Fin (m ℓ) × Fin 2)) ⊕ (H ℓ × ((Fin (m ℓ) × Fin 2) × (Fin (m ℓ) × Fin 2)))) →
      {e : Params.Entry (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut //
        insideRotaryMlp sees σ χ pos b R rowQuery e} := fun x => match x with
      | ⟨ℓ, .inl (i, c)⟩ => ⟨.inr (.inl ⟨ℓ, rowQuery ℓ, .inl (i, .inl c)⟩), rfl⟩
      | ⟨ℓ, .inr (i, k, c)⟩ => ⟨.inr (.inl ⟨ℓ, R.rowHead ℓ k, .inl (i, .inr (.inr c))⟩), k, rfl⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨ℓ, x⟩ ⟨ℓ', x'⟩ he
      -- the entry tells the block
      have hℓ : ℓ = ℓ' := by
        have h := congrArg (fun e => match e.1 with
          | .inr (.inl ⟨ℓ, _⟩) => some ℓ
          | _ => none) he
        rcases x with (⟨i, c⟩ | ⟨i, k, c⟩) <;> rcases x' with (⟨i', c'⟩ | ⟨i', k', c'⟩) <;>
          exact Option.some.inj h
      subst hℓ
      have h := congrArg Subtype.val he
      rcases x with (⟨i, c⟩ | ⟨i, k, c⟩) <;>
        rcases x' with (⟨i', c'⟩ | ⟨i', k', c'⟩) <;> simp_all [F]
    · rintro ⟨⟨x, j⟩ | ⟨ℓ, j, (⟨i, k | k | k⟩ | u)⟩ | ⟨ℓ, p, j⟩ | ⟨i, y⟩, he⟩
      · exact he.elim
      · obtain rfl : j = rowQuery ℓ := he
        exact ⟨⟨ℓ, .inl (i, k)⟩, rfl⟩
      · exact he.elim
      · obtain ⟨k', rfl⟩ := he
        exact ⟨⟨ℓ, .inr (i, k', k)⟩, rfl⟩
      · exact he.elim
      · exact he.elim
      · exact he.elim
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sigma]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The count without skips, without normalization, gated blocks. -/
private theorem card_fixedSkiplessRotaryGated_exo :
    Nat.card {e : Params.Entry (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn
        dOut //
        insideRotaryGated sees σ χ pos b R rowQuery e
          ∨ basisSkiplessRotaryGated sees σ χ pos b R e}
      = (L + 1) * Fintype.card d ^ 2
        + ∑ ℓ, (Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) + Fintype.card (hid ℓ)) :=
  card_or_exo (card_fixedSkiplessGated sees σ R χ) (card_insideGated sees σ R χ)
    (card_insideRotaryGated_exo sees σ χ pos b R rowQuery)
    (by rintro (_ | _ | _ | _) <;> exact Iff.rfl)
    (by rintro (_ | _ | _ | _) h h' <;> first | exact h.elim | exact h'.elim)
    (by rintro (_ | _ | _ | _) h h' <;> first | exact h.elim | exact h'.elim)

/-- The count without skips, under pre-RMSNorm, gated blocks. -/
private theorem card_fixedSkiplessRotaryGatedRMS_exo [LinearOrder d] :
    Nat.card {e : Params.Entry (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn
        dOut //
        insideRotaryGated sees σ χ pos b R rowQuery e
          ∨ basisSkiplessRotaryGatedRMS sees σ χ pos b R e}
      = (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
        + ∑ ℓ, (Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) + Fintype.card (hid ℓ)) :=
  card_or_exo (card_fixedSkiplessGatedRMS sees σ R χ) (card_insideGated sees σ R χ)
    (card_insideRotaryGated_exo sees σ χ pos b R rowQuery)
    (by rintro (_ | _ | _ | _) <;> exact Iff.rfl)
    (by rintro (_ | _ | _ | _) h h' <;> first | exact h.elim | exact h'.elim)
    (by rintro (_ | _ | _ | _) h h' <;> first | exact h.elim | exact h'.elim)

/-- The count with identity skips, without normalization, gated blocks. -/
private theorem card_fixedResidualRotaryGated_exo :
    Nat.card {e : Params.Entry (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn
        dOut //
        insideRotaryGated sees σ χ pos b R rowQuery e
          ∨ basisResidualRotaryGated sees σ χ pos b R e}
      = Fintype.card d ^ 2
        + ∑ ℓ, (Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) + Fintype.card (hid ℓ)) :=
  card_or_exo (card_fixedResidualGated sees σ R χ) (card_insideGated sees σ R χ)
    (card_insideRotaryGated_exo sees σ χ pos b R rowQuery)
    (by rintro (_ | _ | _ | _) <;> exact Iff.rfl)
    (by rintro (_ | _ | _ | _) h h' <;> first | exact h.elim | exact h'.elim)
    (by rintro (_ | _ | _ | _) h h' <;> first | exact h.elim | exact h'.elim)

/-- The count with identity skips, under pre-RMSNorm, gated blocks. -/
private theorem card_fixedResidualRotaryGatedRMS_exo [LinearOrder d] :
    Nat.card {e : Params.Entry (Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b) dIn
        dOut //
        insideRotaryGated sees σ χ pos b R rowQuery e
          ∨ basisResidualRotaryGatedRMS sees σ χ pos b R e}
      = Fintype.card d * (Fintype.card d - 1) / 2
        + ∑ ℓ, (Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) + Fintype.card (hid ℓ)) :=
  card_or_exo (card_fixedResidualGatedRMS sees σ R χ) (card_insideGated sees σ R χ)
    (card_insideRotaryGated_exo sees σ χ pos b R rowQuery)
    (by rintro (_ | _ | _ | _) <;> exact Iff.rfl)
    (by rintro (_ | _ | _ | _) h h' <;> first | exact h.elim | exact h'.elim)
    (by rintro (_ | _ | _ | _) h h' <;> first | exact h.elim | exact h'.elim)

/-- The count without skips, without normalization, MLP blocks. -/
private theorem card_fixedSkiplessRotaryMlp_exo :
    Nat.card {e : Params.Entry (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut //
        insideRotaryMlp sees σ χ pos b R rowQuery e
          ∨ basisSkiplessRotaryMlp sees σ χ pos b R e}
      = (L + 1) * Fintype.card d ^ 2
        + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) :=
  card_or_exo (card_fixedSkiplessMlp sees σ R χ) (card_insideMlp sees σ R χ)
    (card_insideRotaryMlp_exo sees σ χ pos b R rowQuery)
    (by rintro (_ | _ | _ | _) <;> exact Iff.rfl)
    (by rintro (_ | _ | _ | _) h h' <;> first | exact h.elim | exact h'.elim)
    (by rintro (_ | _ | _ | _) h h' <;> first | exact h.elim | exact h'.elim)

/-- The count without skips, under pre-RMSNorm, MLP blocks. -/
private theorem card_fixedSkiplessRotaryMlpRMS_exo [LinearOrder d] :
    Nat.card {e : Params.Entry (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut //
        insideRotaryMlp sees σ χ pos b R rowQuery e
          ∨ basisSkiplessRotaryMlpRMS sees σ χ pos b R e}
      = (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2)
        + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) :=
  card_or_exo (card_fixedSkiplessMlpRMS sees σ R χ) (card_insideMlp sees σ R χ)
    (card_insideRotaryMlp_exo sees σ χ pos b R rowQuery)
    (by rintro (_ | _ | _ | _) <;> exact Iff.rfl)
    (by rintro (_ | _ | _ | _) h h' <;> first | exact h.elim | exact h'.elim)
    (by rintro (_ | _ | _ | _) h h' <;> first | exact h.elim | exact h'.elim)

/-- The count with identity skips, without normalization, MLP blocks. -/
private theorem card_fixedResidualRotaryMlp_exo :
    Nat.card {e : Params.Entry (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut //
        insideRotaryMlp sees σ χ pos b R rowQuery e
          ∨ basisResidualRotaryMlp sees σ χ pos b R e}
      = Fintype.card d ^ 2
        + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) :=
  card_or_exo (card_fixedResidualMlp sees σ R χ) (card_insideMlp sees σ R χ)
    (card_insideRotaryMlp_exo sees σ χ pos b R rowQuery)
    (by rintro (_ | _ | _ | _) <;> exact Iff.rfl)
    (by rintro (_ | _ | _ | _) h h' <;> first | exact h.elim | exact h'.elim)
    (by rintro (_ | _ | _ | _) h h' <;> first | exact h.elim | exact h'.elim)

/-- The count with identity skips, under pre-RMSNorm, MLP blocks. -/
private theorem card_fixedResidualRotaryMlpRMS_exo [LinearOrder d] :
    Nat.card {e : Params.Entry (Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b) dIn dOut //
        insideRotaryMlp sees σ χ pos b R rowQuery e
          ∨ basisResidualRotaryMlpRMS sees σ χ pos b R e}
      = Fintype.card d * (Fintype.card d - 1) / 2
        + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2) :=
  card_or_exo (card_fixedResidualMlpRMS sees σ R χ) (card_insideMlp sees σ R χ)
    (card_insideRotaryMlp_exo sees σ χ pos b R rowQuery)
    (by rintro (_ | _ | _ | _) <;> exact Iff.rfl)
    (by rintro (_ | _ | _ | _) h h' <;> first | exact h.elim | exact h'.elim)
    (by rintro (_ | _ | _ | _) h h' <;> first | exact h.elim | exact h'.elim)

/-! ### The reductions reach the bound -/

variable {sees σ pos b}

omit [Fintype d] in
/-- The blocks are real-analytic. -/
private theorem analyticOnNhd_f_rotaryGated_exo (hσ : σ = silu ∨ σ = gelu) (ℓ : Fin L) :
    AnalyticOnNhd ℝ
      ((Arch.attentionRotaryGated (d := d) sees σ χ H m hid pos b).f ℓ) Set.univ := by
  refine analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H _ _ b ℓ) ?_
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_f_gated analyticOnNhd_silu ℓ
  · exact analyticOnNhd_f_gated analyticOnNhd_gelu ℓ

omit [Fintype d] in
/-- The blocks are real-analytic. -/
private theorem analyticOnNhd_f_rotaryMlp_exo (hσ : σ = Real.tanh ∨ σ = gelu) (ℓ : Fin L) :
    AnalyticOnNhd ℝ
      ((Arch.attentionRotaryMlp (d := d) sees σ χ H m hid pos b).f ℓ) Set.univ := by
  refine analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H _ _ b ℓ) ?_
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ
  · exact analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ

/-- **The value with identity skips, without normalization, rotary embeddings and
SwiGLU or GeGLU blocks:** one token `t` sees itself and the tokens one and two positions before it.
-/
private theorem ae_funDim_rotaryGated_residual_exo [DecidableEq d]
    (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryGated (d := d) sees σ id H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) ≤ Fintype.card d) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (hm : ∀ ℓ, 0 < m ℓ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryGated sees σ id H m hid pos b) 1 θ
        + (Fintype.card d ^ 2
          + (∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionRotaryGated (d := d) sees σ id H m hid pos b) dIn dOut) := by
  classical
  have hK := kernelAt_rotary m h1 h2 ht1 ht2
  -- the heads have the width `2 m`, and the commutant of the rotation has the dimension `2 m`
  have hw : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) = 2 * m ℓ := fun ℓ => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hdh0 : ∀ ℓ, 0 < Fintype.card (Fin (m ℓ) × Fin 2) := fun ℓ => by
    rw [hw]
    exact Nat.mul_pos two_pos (hm ℓ)
  rcases hσ with rfl | rfl
  · filter_upwards [ae_funDim_attentionPos_swiglu_residual _ b μ hd hdIn hdOut hdh hdh0
      t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ _ hK.isUnit hK.eq₁ hK.eq₂ hK.comm] with θ h
    simp only [finrank_commutant_rotaryPow_standard, hw] at h
    exact h
  · filter_upwards [ae_funDim_attentionPos_geglu_residual _ b μ hd hdIn hdOut hdh hdh0
      t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ _ hK.isUnit hK.eq₁ hK.eq₂ hK.comm] with θ h
    simp only [finrank_commutant_rotaryPow_standard, hw] at h
    exact h

/-- **The value with identity skips, under pre-RMSNorm with `ε > 0`, rotary embeddings and
SwiGLU or GeGLU blocks:** one token `t` sees itself and the tokens one and two positions before it.
-/
private theorem ae_funDim_rotaryGated_residual_rmsNorm_exo [DecidableEq d] {ε : ℝ} (hε : 0 < ε)
    (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryGated (d := d) sees σ (rmsNorm ε) H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) ≤ Fintype.card d) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (hm : ∀ ℓ, 0 < m ℓ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryGated sees σ (rmsNorm ε) H m hid pos b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + (∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2)
            + ∑ ℓ, Fintype.card (hid ℓ)))
      = Module.finrank ℝ (Params
          (Arch.attentionRotaryGated (d := d) sees σ (rmsNorm ε) H m hid pos b) dIn dOut) := by
  classical
  have hK := kernelAt_rotary m h1 h2 ht1 ht2
  -- the heads have the width `2 m`, and the commutant of the rotation has the dimension `2 m`
  have hw : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) = 2 * m ℓ := fun ℓ => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hdh0 : ∀ ℓ, 0 < Fintype.card (Fin (m ℓ) × Fin 2) := fun ℓ => by
    rw [hw]
    exact Nat.mul_pos two_pos (hm ℓ)
  rcases hσ with rfl | rfl
  · filter_upwards [ae_funDim_attentionPos_swiglu_residual_rmsNorm _ b hε μ hd hdIn hdOut hdh hdh0
      t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ _ hK.isUnit hK.eq₁ hK.eq₂ hK.comm] with θ h
    simp only [finrank_commutant_rotaryPow_standard, hw] at h
    exact h
  · filter_upwards [ae_funDim_attentionPos_geglu_residual_rmsNorm _ b hε μ hd hdIn hdOut hdh hdh0
      t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ _ hK.isUnit hK.eq₁ hK.eq₂ hK.comm] with θ h
    simp only [finrank_commutant_rotaryPow_standard, hw] at h
    exact h

/-- **The value with identity skips, without normalization, rotary embeddings and
`tanh` or GELU blocks:** one token `t` sees itself and the tokens one and two positions before it.
-/
private theorem ae_funDim_rotaryMlp_residual_exo [DecidableEq d]
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryMlp (d := d) sees σ id H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) ≤ Fintype.card d) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (hm : ∀ ℓ, 0 < m ℓ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryMlp sees σ id H m hid pos b) 1 θ
        + (Fintype.card d ^ 2
          + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2))
      = Module.finrank ℝ (Params
          (Arch.attentionRotaryMlp (d := d) sees σ id H m hid pos b) dIn dOut) := by
  classical
  have hK := kernelAt_rotary m h1 h2 ht1 ht2
  -- the heads have the width `2 m`, and the commutant of the rotation has the dimension `2 m`
  have hw : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) = 2 * m ℓ := fun ℓ => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hdh0 : ∀ ℓ, 0 < Fintype.card (Fin (m ℓ) × Fin 2) := fun ℓ => by
    rw [hw]
    exact Nat.mul_pos two_pos (hm ℓ)
  rcases hσ with rfl | rfl
  · filter_upwards [ae_funDim_attentionPos_tanh_residual _ b μ hd hdIn hdOut hdh hdh0
      t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ _ hK.isUnit hK.eq₁ hK.eq₂ hK.comm] with θ h
    simp only [finrank_commutant_rotaryPow_standard, hw] at h
    exact h
  · filter_upwards [ae_funDim_attentionPos_gelu_residual _ b μ hd hdIn hdOut hdh hdh0
      t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ _ hK.isUnit hK.eq₁ hK.eq₂ hK.comm] with θ h
    simp only [finrank_commutant_rotaryPow_standard, hw] at h
    exact h

/-- **The value with identity skips, under pre-RMSNorm with `ε > 0`, rotary embeddings and
`tanh` or GELU blocks:** one token `t` sees itself and the tokens one and two positions before it.
-/
private theorem ae_funDim_rotaryMlp_residual_rmsNorm_exo [DecidableEq d] {ε : ℝ} (hε : 0 < ε)
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryMlp (d := d) sees σ (rmsNorm ε) H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hdh : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) ≤ Fintype.card d) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (htt : sees t t) (ht1 : sees t s₁)
    (ht2 : sees t s₂) (hm : ∀ ℓ, 0 < m ℓ) :
    ∀ᵐ θ ∂μ, funDim (Arch.attentionRotaryMlp sees σ (rmsNorm ε) H m hid pos b) 1 θ
        + (Fintype.card d * (Fintype.card d - 1) / 2
          + ∑ ℓ, Fintype.card (H ℓ) * (2 * m ℓ + (2 * m ℓ) ^ 2))
      = Module.finrank ℝ (Params
          (Arch.attentionRotaryMlp (d := d) sees σ (rmsNorm ε) H m hid pos b) dIn dOut) := by
  classical
  have hK := kernelAt_rotary m h1 h2 ht1 ht2
  -- the heads have the width `2 m`, and the commutant of the rotation has the dimension `2 m`
  have hw : ∀ ℓ, Fintype.card (Fin (m ℓ) × Fin 2) = 2 * m ℓ := fun ℓ => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hdh0 : ∀ ℓ, 0 < Fintype.card (Fin (m ℓ) × Fin 2) := fun ℓ => by
    rw [hw]
    exact Nat.mul_pos two_pos (hm ℓ)
  rcases hσ with rfl | rfl
  · filter_upwards [ae_funDim_attentionPos_tanh_residual_rmsNorm _ b hε μ hd hdIn hdOut hdh hdh0
      t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ _ hK.isUnit hK.eq₁ hK.eq₂ hK.comm] with θ h
    simp only [finrank_commutant_rotaryPow_standard, hw] at h
    exact h
  · filter_upwards [ae_funDim_attentionPos_gelu_residual_rmsNorm _ b hε μ hd hdIn hdOut hdh hdh0
      t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ _ hK.isUnit hK.eq₁ hK.eq₂ hK.comm] with θ h
    simp only [finrank_commutant_rotaryPow_standard, hw] at h
    exact h

open Classical in
/-- **Rotary embeddings, attention blocks and SwiGLU or GeGLU blocks, without skips, without
normalization:** the reduction reaches the bound, and no entry that remains is redundant. -/
theorem reachesBound_skiplessRotaryGated
    (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryGated (d := d) sees σ id H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H (fun ℓ => Fin (m ℓ) × Fin 2) hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ReachesBound (Arch.attentionRotaryGated sees σ id H m hid pos b) 0 μ
      (Finset.univ.filter fun e =>
        insideRotaryGated sees σ id pos b R rowQuery e
          ∨ basisSkiplessRotaryGated sees σ id pos b R e)
      (fixedValueRotaryGated sees σ id pos b R) := by
  have k1 := isLosslessReduction_skiplessRotaryGated sees σ pos b R rowQuery μ
  have k2 := card_fixedSkiplessRotaryGated_exo sees σ id pos b R rowQuery
  have k3 := ae_funDim_attentionRotaryGated_skipless hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD) hk hrefl
    h1 h2 ht1 ht2
  refine reachesBound_of_card_of_decidable k1
    (analyticOnNhd_f_rotaryGated_exo id hσ) analyticOnNhd_id
    k2 ?_ k3
  simp only [Finset.sum_add_distrib]

open Classical in
/-- **Rotary embeddings, attention blocks and SwiGLU or GeGLU blocks, with identity skips, without
normalization:** the reduction reaches the bound, and no entry that remains is redundant. -/
theorem reachesBound_residualRotaryGated
    (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryGated (d := d) sees σ id H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (htt : sees t t)
    (ht1 : sees t s₁) (ht2 : sees t s₂) (hm : ∀ ℓ, 0 < m ℓ) :
    ReachesBound (Arch.attentionRotaryGated sees σ id H m hid pos b) 1 μ
      (Finset.univ.filter fun e =>
        insideRotaryGated sees σ id pos b R rowQuery e
          ∨ basisResidualRotaryGated sees σ id pos b R e)
      (fixedValueRotaryGated sees σ id pos b R) := by
  have k1 := isLosslessReduction_residualRotaryGated sees σ pos b R rowQuery μ
  have k2 := card_fixedResidualRotaryGated_exo sees σ id pos b R rowQuery
  have k3 := ae_funDim_rotaryGated_residual_exo hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) h1 h2 htt ht1 ht2 hm
  refine reachesBound_of_card_of_decidable k1
    (analyticOnNhd_f_rotaryGated_exo id hσ) analyticOnNhd_id
    k2 ?_ k3
  simp only [Finset.sum_add_distrib]

open Classical in
/-- **Rotary embeddings, attention blocks and SwiGLU or GeGLU blocks, without skips, under
pre-RMSNorm with `ε > 0`:** the reduction reaches the bound, and no entry that remains is
redundant. -/
theorem reachesBound_skiplessRotaryGated_rmsNorm [LinearOrder d] {ε : ℝ} (hε : 0 < ε)
    (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryGated (d := d) sees σ (rmsNorm ε) H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H (fun ℓ => Fin (m ℓ) × Fin 2) hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ReachesBound (Arch.attentionRotaryGated sees σ (rmsNorm ε) H m hid pos b) 0 μ
      (Finset.univ.filter fun e =>
        insideRotaryGated sees σ (rmsNorm ε) pos b R rowQuery e
          ∨ basisSkiplessRotaryGatedRMS sees σ (rmsNorm ε) pos b R e)
      (fixedValueRotaryGated sees σ (rmsNorm ε) pos b R) := by
  have k1 := isLosslessReduction_skiplessRotaryGated_rmsNorm sees σ pos b R rowQuery ε μ
  have k2 := card_fixedSkiplessRotaryGatedRMS_exo sees σ (rmsNorm ε) pos b R rowQuery
  have k3 := ae_funDim_attentionRotaryGated_skipless_rmsNorm hε hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD) hk hrefl
    h1 h2 ht1 ht2
  refine reachesBound_of_card_of_decidable k1
    (analyticOnNhd_f_rotaryGated_exo (rmsNorm ε) hσ) (analyticOnNhd_rmsNorm hε)
    k2 ?_ k3
  simp only [Finset.sum_add_distrib]

open Classical in
/-- **Rotary embeddings, attention blocks and SwiGLU or GeGLU blocks, with identity skips, under
pre-RMSNorm with `ε > 0`:** the reduction reaches the bound, and no entry that remains is
redundant. -/
theorem reachesBound_residualRotaryGated_rmsNorm [LinearOrder d] {ε : ℝ} (hε : 0 < ε)
    (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryGated (d := d) sees σ (rmsNorm ε) H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (htt : sees t t)
    (ht1 : sees t s₁) (ht2 : sees t s₂) (hm : ∀ ℓ, 0 < m ℓ) :
    ReachesBound (Arch.attentionRotaryGated sees σ (rmsNorm ε) H m hid pos b) 1 μ
      (Finset.univ.filter fun e =>
        insideRotaryGated sees σ (rmsNorm ε) pos b R rowQuery e
          ∨ basisResidualRotaryGatedRMS sees σ (rmsNorm ε) pos b R e)
      (fixedValueRotaryGated sees σ (rmsNorm ε) pos b R) := by
  have k1 := isLosslessReduction_residualRotaryGated_rmsNorm sees σ pos b R rowQuery ε μ
  have k2 := card_fixedResidualRotaryGatedRMS_exo sees σ (rmsNorm ε) pos b R rowQuery
  have k3 := ae_funDim_rotaryGated_residual_rmsNorm_exo hε hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) h1 h2 htt ht1 ht2 hm
  refine reachesBound_of_card_of_decidable k1
    (analyticOnNhd_f_rotaryGated_exo (rmsNorm ε) hσ) (analyticOnNhd_rmsNorm hε)
    k2 ?_ k3
  simp only [Finset.sum_add_distrib]

open Classical in
/-- **Rotary embeddings, attention blocks and `tanh` or GELU blocks, without skips, without
normalization:** the reduction reaches the bound, and no entry that remains is redundant. -/
theorem reachesBound_skiplessRotaryMlp
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryMlp (d := d) sees σ id H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H (fun ℓ => Fin (m ℓ) × Fin 2) hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ReachesBound (Arch.attentionRotaryMlp sees σ id H m hid pos b) 0 μ
      (Finset.univ.filter fun e =>
        insideRotaryMlp sees σ id pos b R rowQuery e
          ∨ basisSkiplessRotaryMlp sees σ id pos b R e)
      (fixedValueRotaryMlp sees σ id pos b R) := by
  have k1 := isLosslessReduction_skiplessRotaryMlp sees σ pos b R rowQuery μ
  have k2 := card_fixedSkiplessRotaryMlp_exo sees σ id pos b R rowQuery
  have k3 := ae_funDim_attentionRotaryMlp_skipless hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD) hk hrefl
    h1 h2 ht1 ht2
  refine reachesBound_of_card_of_decidable k1
    (analyticOnNhd_f_rotaryMlp_exo id hσ) analyticOnNhd_id
    k2 rfl k3

open Classical in
/-- **Rotary embeddings, attention blocks and `tanh` or GELU blocks, with identity skips, without
normalization:** the reduction reaches the bound, and no entry that remains is redundant. -/
theorem reachesBound_residualRotaryMlp
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryMlp (d := d) sees σ id H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (htt : sees t t)
    (ht1 : sees t s₁) (ht2 : sees t s₂) (hm : ∀ ℓ, 0 < m ℓ) :
    ReachesBound (Arch.attentionRotaryMlp sees σ id H m hid pos b) 1 μ
      (Finset.univ.filter fun e =>
        insideRotaryMlp sees σ id pos b R rowQuery e
          ∨ basisResidualRotaryMlp sees σ id pos b R e)
      (fixedValueRotaryMlp sees σ id pos b R) := by
  have k1 := isLosslessReduction_residualRotaryMlp sees σ pos b R rowQuery μ
  have k2 := card_fixedResidualRotaryMlp_exo sees σ id pos b R rowQuery
  have k3 := ae_funDim_rotaryMlp_residual_exo hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) h1 h2 htt ht1 ht2 hm
  refine reachesBound_of_card_of_decidable k1
    (analyticOnNhd_f_rotaryMlp_exo id hσ) analyticOnNhd_id
    k2 rfl k3

open Classical in
/-- **Rotary embeddings, attention blocks and `tanh` or GELU blocks, without skips, under
pre-RMSNorm with `ε > 0`:** the reduction reaches the bound, and no entry that remains is
redundant. -/
theorem reachesBound_skiplessRotaryMlp_rmsNorm [LinearOrder d] {ε : ℝ} (hε : 0 < ε)
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryMlp (d := d) sees σ (rmsNorm ε) H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H (fun ℓ => Fin (m ℓ) × Fin 2) hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (ht1 : sees t s₁) (ht2 : sees t s₂) :
    ReachesBound (Arch.attentionRotaryMlp sees σ (rmsNorm ε) H m hid pos b) 0 μ
      (Finset.univ.filter fun e =>
        insideRotaryMlp sees σ (rmsNorm ε) pos b R rowQuery e
          ∨ basisSkiplessRotaryMlpRMS sees σ (rmsNorm ε) pos b R e)
      (fixedValueRotaryMlp sees σ (rmsNorm ε) pos b R) := by
  have k1 := isLosslessReduction_skiplessRotaryMlp_rmsNorm sees σ pos b R rowQuery ε μ
  have k2 := card_fixedSkiplessRotaryMlpRMS_exo sees σ (rmsNorm ε) pos b R rowQuery
  have k3 := ae_funDim_attentionRotaryMlp_skipless_rmsNorm hε hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD) hk hrefl
    h1 h2 ht1 ht2
  refine reachesBound_of_card_of_decidable k1
    (analyticOnNhd_f_rotaryMlp_exo (rmsNorm ε) hσ) (analyticOnNhd_rmsNorm hε)
    k2 rfl k3

open Classical in
/-- **Rotary embeddings, attention blocks and `tanh` or GELU blocks, with identity skips, under
pre-RMSNorm with `ε > 0`:** the reduction reaches the bound, and no entry that remains is
redundant. -/
theorem reachesBound_residualRotaryMlp_rmsNorm [LinearOrder d] {ε : ℝ} (hε : 0 < ε)
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure (Params
      (Arch.attentionRotaryMlp (d := d) sees σ (rmsNorm ε) H m hid pos b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d)
    {t s₁ s₂ : T} (h1 : pos t = pos s₁ + 1) (h2 : pos t = pos s₂ + 2) (htt : sees t t)
    (ht1 : sees t s₁) (ht2 : sees t s₂) (hm : ∀ ℓ, 0 < m ℓ) :
    ReachesBound (Arch.attentionRotaryMlp sees σ (rmsNorm ε) H m hid pos b) 1 μ
      (Finset.univ.filter fun e =>
        insideRotaryMlp sees σ (rmsNorm ε) pos b R rowQuery e
          ∨ basisResidualRotaryMlpRMS sees σ (rmsNorm ε) pos b R e)
      (fixedValueRotaryMlp sees σ (rmsNorm ε) pos b R) := by
  have k1 := isLosslessReduction_residualRotaryMlp_rmsNorm sees σ pos b R rowQuery ε μ
  have k2 := card_fixedResidualRotaryMlpRMS_exo sees σ (rmsNorm ε) pos b R rowQuery
  have k3 := ae_funDim_rotaryMlp_residual_rmsNorm_exo hε hσ μ hd
    (Fintype.card_le_of_embedding R.rowE) (Fintype.card_le_of_embedding R.colD)
    (fun ℓ => Fintype.card_le_of_embedding (R.rowHead ℓ)) h1 h2 htt ht1 ht2 hm
  refine reachesBound_of_card_of_decidable k1
    (analyticOnNhd_f_rotaryMlp_exo (rmsNorm ε) hσ) (analyticOnNhd_rmsNorm hε)
    k2 rfl k3

end Skips
