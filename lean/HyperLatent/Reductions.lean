import HyperLatent.Layers.Reduced
import HyperLatent.Networks.Identifiable
import HyperLatent.Manifold.Identifiable
import HyperLatent.Static.NormalForm

/-!
# The reductions of the whole networks

Paper, Section 5: "The maps above can be applied together. They fix exactly as many entries as the
theorems call redundant, all but the triangular blocks to zeros and ones (Appendix E)." Appendix E:

* "First turn `d` columns of `D` into the identity by (2), or into a triangular matrix under
  pre-RMSNorm. Then apply Proposition 1 in every MLA layer and the reductions of Karbevski and
  Mijoski (2026, Appendix B) inside the other layers. These do not move `D`."
* "Static hyper-connections. Before the steps above, apply Theorem 3, which fixes `A_ℓ = I`", and
  the normal form of the read and write weights (`HyperLatent/Static/NormalForm.lean`).
* "mHC. First make `D` triangular with an orthogonal `G`, which also acts on the matrices `φ`", then
  reduce the connection parameters (`HyperLatent/Manifold/Reduction.lean`). "This fixes
  `R + d (d - 1)/2` entries and, with the reductions inside the layers, as many as Theorem 5
  subtracts."

* `ae_exists_reduced_residual`, `ae_exists_reduced_static`, `ae_exists_reduced_mhc`: for almost all
  weights the named changes lead to weights with all these fixed entries. The named changes preserve
  the function (`ResidualNamed.residualFam_eq`, `StaticNamed.staticFam_eq`, `MhcNamed.mhcFam_eq`).
* `card_reduced_residual`, `card_reduced_static`, `card_reduced_mhc`: the number of the fixed
  entries is the number of parameters minus the functional dimension of Theorems 2, 4 and 5.
-/

namespace HyperLatent

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut n L : ℕ} {sees : Fin T → Fin T → Prop} [DecidableRel sees]
  {κ : Fin L → PaperLayer} {t : Fin T}

/-- The kinds of the layers of a network. -/
noncomputable abbrev paperKind (sees : Fin T → Fin T → Prop) [DecidableRel sees]
    (κ : Fin L → PaperLayer) : Fin L → LayerKind (Fin T) :=
  fun ℓ => (κ ℓ).kind sees

/-- The number of the entries that the reductions fix in the readout and inside the layers. -/
def fixedOutside (d dOut : ℕ) (χ : HiddenNorm L) (κ : Fin L → PaperLayer) : ℕ :=
  (Finset.univ.filter fun e : Fin d × Fin dOut => (fixedReadout χ e.1 e.2).isSome).card
    + ∑ ℓ, (Finset.univ.filter fun e => ((κ ℓ).fixed d e).isSome).card

/-! ### Changes of basis and the symmetries inside a layer -/

section Move

variable {T d : Type} [Fintype T] [Fintype d] [DecidableEq d]

/-- **The reads of a layer multiplied by `M` from the left, the write by `N` from the right.** The
change of basis (2) is the case `M = G⁻¹`, `N = G`, and the rescalings of Appendix C.4 are the case
`M = a I`, `N = b I`. -/
private noncomputable def LayerKind.move_rnt (M N : Matrix d d ℝ) :
    (κ : LayerKind T) → (κ.spec d).Wt → (κ.spec d).Wt
  | attention _sees _H _dh _K _b _Rot => fun q =>
      ((fun i => M * q.1.1 i, fun i => M * q.1.2.1 i, fun i => M * q.1.2.2 i), q.2 * N)
  | tanh hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => (M * q.1, q.2 * N)
  | gelu hid => fun q : Matrix d hid ℝ × Matrix hid d ℝ => (M * q.1, q.2 * N)
  | swiglu _hid => fun q => ((M * q.1.1, M * q.1.2), q.2 * N)
  | geglu _hid => fun q => ((M * q.1.1, M * q.1.2), q.2 * N)
  | mla _sees _H _dh _dc _dq _dR _K _Rot _ν _ν' => fun q =>
      ((M * MlaIn.DKV q.1, M * MlaIn.DQ q.1, M * MlaIn.KR q.1, MlaIn.UQ q.1, MlaIn.UK q.1,
        MlaIn.UV q.1, MlaIn.QR q.1), q.2 * N)
  | mlaDirect _sees _H _dh _dc _dR _K _Rot _ν => fun q =>
      ((M * DirectIn.DKV q.1, M * DirectIn.KR q.1, fun i => M * DirectIn.Q q.1 i,
        DirectIn.UK q.1, DirectIn.UV q.1, fun i => M * DirectIn.QR q.1 i), q.2 * N)

/-- The change of basis (2) in this form. -/
private theorem changeBasis_eq_move_rnt (κ : LayerKind T) (G : Matrix d d ℝ)
    (q : (κ.spec d).Wt) : κ.changeBasis G q = LayerKind.move_rnt G⁻¹ G κ q := by
  cases κ <;> rfl

omit [DecidableEq d] in
/-- The write of a layer after a move. -/
private theorem move_snd_rnt (κ : LayerKind T) (M N : Matrix d d ℝ) (q : (κ.spec d).Wt) :
    (LayerKind.move_rnt M N κ q).2 = q.2 * N := by
  cases κ <;> rfl

omit [DecidableEq d] in
/-- The reads of a layer after a move do not depend on the matrix `N`. -/
private theorem move_fst_rnt (κ : LayerKind T) (M N N' : Matrix d d ℝ) (q : (κ.spec d).Wt) :
    (LayerKind.move_rnt M N κ q).1 = (LayerKind.move_rnt M N' κ q).1 := by
  cases κ <;> rfl

/-- The rescaling of the reads by `a` and of the write by `b` in this form. -/
private theorem rescale_eq_move_rnt (κ : LayerKind T) (a b : ℝ) (q : (κ.spec d).Wt) :
    κ.rescale a b q
      = LayerKind.move_rnt (a⁻¹ • (1 : Matrix d d ℝ))⁻¹ (b • (1 : Matrix d d ℝ)) κ q := by
  refine Prod.ext ?_ ?_
  · show (κ.changeBasis (a⁻¹ • (1 : Matrix d d ℝ)) q).1 = _
    rw [changeBasis_eq_move_rnt]
    exact move_fst_rnt κ _ _ _ q
  · refine Eq.trans ?_ (move_snd_rnt κ _ _ q).symm
    show b • q.2 = q.2 * (b • (1 : Matrix d d ℝ))
    rw [Matrix.mul_smul, Matrix.mul_one]

omit [DecidableEq d] in
/-- Two moves one after the other. -/
private theorem move_move_rnt (κ : LayerKind T) (M N M' N' : Matrix d d ℝ) (q : (κ.spec d).Wt) :
    LayerKind.move_rnt M N κ (LayerKind.move_rnt M' N' κ q)
      = LayerKind.move_rnt (M * M') (N' * N) κ q := by
  cases κ <;> simp only [LayerKind.move_rnt, Matrix.mul_assoc]

/-- The move with two identity matrices. -/
private theorem move_one_rnt (κ : LayerKind T) (q : (κ.spec d).Wt) :
    LayerKind.move_rnt 1 1 κ q = q := by
  cases κ <;> simp only [LayerKind.move_rnt, Matrix.one_mul, Matrix.mul_one] <;> rfl

omit [DecidableEq d] in
/-- The writes of the heads after a move. -/
private theorem headWrite_mul_rnt {H dh : Type} (W : Matrix (H × dh) d ℝ) (N : Matrix d d ℝ)
    (i : H) : headWrite (W * N) i = headWrite W i * N := rfl

omit [DecidableEq d] in
/-- The matrices `P_i` that act on the writes of the heads from the left, and a move. -/
private theorem of_headWrite_rnt {H dh : Type} [Fintype dh] (P : H → Matrix dh dh ℝ)
    (W : Matrix (H × dh) d ℝ) (N : Matrix d d ℝ) :
    (Matrix.of fun p a => (P p.1 * headWrite (W * N) p.1) p.2 a : Matrix (H × dh) d ℝ)
      = (Matrix.of fun p a => (P p.1 * headWrite W p.1) p.2 a : Matrix (H × dh) d ℝ) * N := by
  ext p a
  rw [Matrix.of_apply, headWrite_mul_rnt, ← Matrix.mul_assoc]
  rfl

omit [DecidableEq d] in
/-- Factors of the hidden units on the reads, and a move. -/
private theorem of_read_rnt {hid : Type} (c : hid → ℝ) (R : Matrix d hid ℝ) (M : Matrix d d ℝ) :
    (Matrix.of fun a j => (M * R) a j * c j : Matrix d hid ℝ)
      = M * (Matrix.of fun a j => R a j * c j : Matrix d hid ℝ) := by
  ext a j
  simp only [Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul, mul_assoc]

omit [DecidableEq d] in
/-- Factors of the hidden units on the write, and a move. -/
private theorem of_write_rnt {hid : Type} (c : hid → ℝ) (W : Matrix hid d ℝ) (N : Matrix d d ℝ) :
    (Matrix.of fun j a => (c j)⁻¹ * (W * N) j a : Matrix hid d ℝ)
      = (Matrix.of fun j a => (c j)⁻¹ * W j a : Matrix hid d ℝ) * N := by
  ext j a
  simp only [Matrix.of_apply, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

omit [DecidableEq d] in
/-- **The symmetries inside a layer commute with the moves:** they multiply the reads from the right
and the write from the left. -/
private theorem inside_move_rnt {κ : LayerKind T} (M N : Matrix d d ℝ) {q q' : (κ.spec d).Wt}
    (h : κ.Inside q q') : κ.Inside (LayerKind.move_rnt M N κ q) (LayerKind.move_rnt M N κ q') := by
  cases κ with
  | attention sees H dh K b Rot =>
    obtain ⟨P, P', hP, rfl⟩ := h
    refine ⟨P, P', hP, Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_⟩
    · exact funext fun i => (Matrix.mul_assoc _ _ _).symm
    · exact funext fun i => (Matrix.mul_assoc _ _ _).symm
    · exact funext fun i => (Matrix.mul_assoc _ _ _).symm
    · exact (of_headWrite_rnt (fun i => (P' i)⁻¹) q.2 N).symm
  | tanh hid => exact congrArg (LayerKind.move_rnt M N (.tanh hid)) h
  | gelu hid => exact congrArg (LayerKind.move_rnt M N (.gelu hid)) h
  | swiglu hid =>
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨c, hc, Prod.ext (Prod.ext rfl (of_read_rnt c q.1.2 M).symm) (of_write_rnt c q.2 N).symm⟩
  | geglu hid =>
    obtain ⟨c, hc, rfl⟩ := h
    exact ⟨c, hc, Prod.ext (Prod.ext rfl (of_read_rnt c q.1.2 M).symm) (of_write_rnt c q.2 N).symm⟩
  | mla sees H dh dc dq dR K Rot ν ν' =>
    obtain ⟨σ, hσ, rfl⟩ := h
    refine ⟨σ, hσ, Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))) ?_⟩
    · exact (Matrix.mul_assoc _ _ _).symm
    · exact (Matrix.mul_assoc _ _ _).symm
    · exact (Matrix.mul_assoc _ _ _).symm
    · exact (of_headWrite_rnt (fun i => (σ.P' i)⁻¹) q.2 N).symm
  | mlaDirect sees H dh dc dR K Rot ν =>
    obtain ⟨σ, hσ, rfl⟩ := h
    refine ⟨σ, hσ, Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl
      (Prod.ext rfl ?_))))) ?_⟩
    · exact (Matrix.mul_assoc _ _ _).symm
    · exact (Matrix.mul_assoc _ _ _).symm
    · exact funext fun i => (Matrix.mul_assoc _ _ _).symm
    · exact funext fun i => (Matrix.mul_assoc _ _ _).symm
    · exact (of_headWrite_rnt (fun i => (σ.P' i)⁻¹) q.2 N).symm

/-- **A symmetry in the new basis comes from one in the old basis:** if a symmetry inside the layer
leads from the moved weights to `q'`, and the move is invertible, then a symmetry leads from the
weights `q` to weights `w` whose move is `q'`. -/
private theorem exists_inside_of_move_rnt {κ : LayerKind T} {M N M' N' : Matrix d d ℝ}
    (hM : M' * M = 1) (hN : N * N' = 1) {q q' : (κ.spec d).Wt}
    (h : κ.Inside (LayerKind.move_rnt M N κ q) q') :
    ∃ w, κ.Inside q w ∧ LayerKind.move_rnt M N κ w = q' := by
  refine ⟨LayerKind.move_rnt M' N' κ q', ?_, ?_⟩
  · have h1 := inside_move_rnt M' N' h
    rwa [move_move_rnt, hM, hN, move_one_rnt] at h1
  · rw [move_move_rnt, mul_eq_one_comm.1 hM, mul_eq_one_comm.1 hN, move_one_rnt]

/-- The same for the change of basis (2). -/
private theorem exists_inside_changeBasis_rnt {κ : LayerKind T} {G : Matrix d d ℝ}
    (hG : IsUnit G.det) {q q' : (κ.spec d).Wt} (h : κ.Inside (κ.changeBasis G q) q') :
    ∃ w, κ.Inside q w ∧ κ.changeBasis G w = q' := by
  simp only [changeBasis_eq_move_rnt] at h ⊢
  exact exists_inside_of_move_rnt (Matrix.mul_nonsing_inv G hG) (Matrix.mul_nonsing_inv G hG) h

/-- The rescalings of a layer commute with the change of basis (2). -/
private theorem changeBasis_rescale_rnt (κ : LayerKind T) (G : Matrix d d ℝ) (a b : ℝ)
    (q : (κ.spec d).Wt) :
    κ.changeBasis G (κ.rescale a b q) = κ.rescale a b (κ.changeBasis G q) := by
  have hinv : (a⁻¹ • (1 : Matrix d d ℝ))⁻¹ = a • (1 : Matrix d d ℝ) := by
    by_cases ha : a = 0
    · rw [ha, _root_.inv_zero, zero_smul, Matrix.inv_zero]
    · refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ ha, one_smul]
  simp only [changeBasis_eq_move_rnt, rescale_eq_move_rnt, move_move_rnt, hinv, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

/-- **The same for the change of basis (2) after a rescaling** by numbers that are not zero. -/
private theorem exists_inside_rescale_rnt {κ : LayerKind T} {G : Matrix d d ℝ}
    (hG : IsUnit G.det) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {q q' : (κ.spec d).Wt}
    (h : κ.Inside (κ.rescale a b (κ.changeBasis G q)) q') :
    ∃ w, κ.Inside q w ∧ κ.changeBasis G (κ.rescale a b w) = q' := by
  -- the rescaling with `a⁻¹` and `b⁻¹` goes back
  have hs : ∀ {c c' : ℝ}, c * c' = 1 →
      (c • (1 : Matrix d d ℝ)) * (c' • (1 : Matrix d d ℝ)) = 1 := fun h => by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, h, one_smul]
  have h1 : IsUnit (a⁻¹ • (1 : Matrix d d ℝ)).det :=
    Matrix.isUnit_det_of_right_inverse (hs (inv_mul_cancel₀ ha))
  rw [rescale_eq_move_rnt] at h
  obtain ⟨w, hw, rfl⟩ := exists_inside_of_move_rnt (Matrix.mul_nonsing_inv _ h1)
    (hs (mul_inv_cancel₀ hb)) h
  obtain ⟨w', hw', rfl⟩ := exists_inside_changeBasis_rnt hG hw
  exact ⟨w', hw', by rw [changeBasis_rescale_rnt, rescale_eq_move_rnt]⟩

end Move

/-! ### Almost all weights of a network -/

/-- Almost everywhere in a coordinate of the parameters is almost everywhere in the parameters. -/
private theorem ae_comp_rnt {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] (hB : BorelSpace V) (l : P →ₗ[ℝ] V) (hl : Function.Surjective l)
    {Q : V → Prop} (hQ : ∀ ν : Measure V, ν.IsAddHaarMeasure → ∀ᵐ v ∂ν, Q v) :
    ∀ᵐ p ∂μ, Q (l p) := by
  -- a measurable null set that contains the exceptions
  obtain ⟨t, ht, htm, ht0⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 (hQ Measure.addHaar inferInstance))
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have h1 : ∀ᵐ v ∂(Measure.addHaar : Measure V), v ∈ tᶜ := compl_mem_ae_iff.2 ht0
  refine ((ae_comp_linearMap_mem_iff l μ Measure.addHaar hl htm.compl).2 h1).mono fun p hp => ?_
  by_contra h
  exact hp (ht h)

/-- **The first two steps of the reductions, for almost all weights:** a change of basis `G` reduces
the readout, and symmetries inside the layers lead from the weights in the new basis to weights with
all fixed entries. Here `lw` takes the weights of the layers and `lD` the readout from the
parameters. -/
private theorem ae_exists_basis_rnt (χ : HiddenNorm L) (hd : 2 ≤ d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [μ.IsAddHaarMeasure] (lw : P →ₗ[ℝ] LayerWts (paperSpec sees κ d))
    (lD : P →ₗ[ℝ] Matrix (Fin d) (Fin dOut) ℝ)
    (hl : ∀ w D, ∃ p, lw p = w ∧ lD p = D) :
    ∀ᵐ p ∂μ, ∃ G : Matrix (Fin d) (Fin d) ℝ, χ.Passes G ∧ ReducedReadout χ (G⁻¹ * lD p)
      ∧ ∀ ℓ, ∃ q', ((κ ℓ).kind sees).Inside (((κ ℓ).kind sees).changeBasis G (lw p ℓ)) q'
        ∧ (κ ℓ).Reduced d sees q' := by
  -- the readout
  have h1 : ∀ᵐ p ∂μ, ∃ G : Matrix (Fin d) (Fin d) ℝ,
      χ.Passes G ∧ ReducedReadout χ (G⁻¹ * lD p) := by
    refine ae_comp_rnt μ (inferInstanceAs (BorelSpace (Fin d → Fin dOut → ℝ))) lD (fun D => ?_)
      (Q := fun D => ∃ G : Matrix (Fin d) (Fin d) ℝ, χ.Passes G ∧ ReducedReadout χ (G⁻¹ * D))
      fun ν hν => ?_
    · obtain ⟨p, -, hp⟩ := hl 0 D
      exact ⟨p, hp⟩
    · exact @ae_exists_reducedReadout _ _ _ χ hOut ν hν
  -- every layer, together with the readout
  have h2 : ∀ᵐ p ∂μ, ∀ ℓ, ∀ G : Matrix (Fin d) (Fin d) ℝ, χ.Passes G →
      ReducedReadout χ (G⁻¹ * lD p) →
      ∃ q', ((κ ℓ).kind sees).Inside (((κ ℓ).kind sees).changeBasis G (lw p ℓ)) q'
        ∧ (κ ℓ).Reduced d sees q' := by
    refine ae_all_iff.2 fun ℓ => ?_
    let _ : MeasurableSpace
      ((((κ ℓ).kind sees).spec (Fin d)).Wt × Matrix (Fin d) (Fin dOut) ℝ) := borel _
    refine ae_comp_rnt μ ⟨rfl⟩ (((LinearMap.proj ℓ).comp lw).prod lD) (fun v => ?_)
      (Q := fun v : (((κ ℓ).kind sees).spec (Fin d)).Wt × Matrix (Fin d) (Fin dOut) ℝ =>
        ∀ G : Matrix (Fin d) (Fin d) ℝ, χ.Passes G → ReducedReadout χ (G⁻¹ * v.2) →
          ∃ q', ((κ ℓ).kind sees).Inside (((κ ℓ).kind sees).changeBasis G v.1) q'
            ∧ (κ ℓ).Reduced d sees q')
      fun ν hν => ?_
    · obtain ⟨p, hp, hp'⟩ := hl (Pi.single (M := fun ℓ => (paperSpec sees κ d ℓ).Wt) ℓ v.1) v.2
      refine ⟨p, Prod.ext ?_ hp'⟩
      show lw p ℓ = v.1
      rw [hp, Pi.single_eq_same]
    · exact @PaperLayer.ae_exists_reduced _ _ _ _ _ _ _ _ (hκ ℓ) hd hOut χ _ ⟨rfl⟩ ν hν
  filter_upwards [h1, h2] with p ⟨G, hG, hD⟩ h
  exact ⟨G, hG, hD, fun ℓ => h ℓ G hG hD⟩

/-- A change of basis of a network is invertible. -/
private theorem isUnit_det_rnt {χ : HiddenNorm L} {G : Matrix (Fin d) (Fin d) ℝ}
    (hG : χ.Passes G) : IsUnit G.det :=
  (hG.get 0).isUnit_det

omit [DecidableRel sees] in
/-- The number of the entries that are fixed in the readout and inside the layers. -/
private theorem fixedOutside_eq_rnt (χ : HiddenNorm L) (hd : 1 ≤ d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) :
    fixedOutside d dOut χ κ = χ.dim d + ∑ ℓ, (κ ℓ).sym := by
  unfold fixedOutside
  rw [card_fixedReadout χ hOut, Finset.sum_congr rfl fun ℓ _ => PaperLayer.card_fixed (hκ ℓ) hd]

/-! ### Residual networks -/

/-- **The reduction of a residual network:** for almost all weights the change of basis (2) and the
symmetries inside the layers lead to weights with the fixed entries of the readout and of every
layer. -/
theorem ae_exists_reduced_residual (χ : HiddenNorm L) (hd : 2 ≤ d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d))))
    [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d)),
      ResidualNamed (paperKind sees κ) χ θ θ' ∧ ReducedReadout χ θ'.2.2
        ∧ ∀ ℓ, (κ ℓ).Reduced d sees (θ'.2.1 ℓ) := by
  let lw : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d))
      →ₗ[ℝ] LayerWts (paperSpec sees κ d) :=
    { toFun := fun θ => θ.2.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let lD : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d))
      →ₗ[ℝ] Matrix (Fin d) (Fin dOut) ℝ :=
    { toFun := fun θ => θ.2.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  filter_upwards [ae_exists_basis_rnt χ hd hOut hκ μ lw lD fun w D => ⟨(0, w, D), rfl, rfl⟩]
    with θ ⟨G, hG, hD, h⟩
  -- the symmetries in the new basis come from symmetries in the old one
  choose q' hq' hred using h
  choose w hw hwq using fun ℓ => exists_inside_changeBasis_rnt (isUnit_det_rnt hG) (hq' ℓ)
  refine ⟨(θ.1 * G, fun ℓ => ((κ ℓ).kind sees).changeBasis G (w ℓ), G⁻¹ * θ.2.2),
    ⟨G, w, hG, hw, rfl⟩, hD, fun ℓ => ?_⟩
  show (κ ℓ).Reduced d sees (((κ ℓ).kind sees).changeBasis G (w ℓ))
  rw [hwq ℓ]
  exact hred ℓ

omit [DecidableRel sees] in
/-- **The number of the fixed entries** is what Theorem 2 subtracts: `d²` or `d (d - 1)/2`, and the
layer symmetries. -/
theorem card_reduced_residual (χ : HiddenNorm L) (hd : 1 ≤ d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) :
    fixedOutside d dOut χ κ = χ.dim d + ∑ ℓ, (κ ℓ).sym := by
  exact fixedOutside_eq_rnt χ hd hOut hκ

/-! ### Static hyper-connections -/

/-- Whether the reads can be rescaled: without normalization of the hidden states. -/
def HiddenNorm.scaled : HiddenNorm L → Bool
  | .none => true
  | .rms _ => false

/-- The fixed entries of the read weights: the zeros, and with `scaled` the first entries `1`. -/
private theorem eq_of_fixedRead_rnt {scaled : Bool} {a : Fin L → Fin n → ℝ}
    (ha : ∀ (ℓ : Fin L) (i : Fin n), (ℓ : ℕ) < i ∨ activeStreams n L ≤ i → a ℓ i = 0)
    (h0 : scaled = true → ∀ (ℓ : Fin L) (i : Fin n), (i : ℕ) = 0 → a ℓ i = 1) (ℓ : Fin L)
    (i : Fin n) (c : ℝ) (h : fixedRead scaled ℓ i = some c) : a ℓ i = c := by
  unfold fixedRead at h
  split_ifs at h with h1 h2
  · rw [ha ℓ i h1]
    exact Option.some.inj h
  · rw [h0 h2.1 ℓ i h2.2]
    exact Option.some.inj h

/-- **The normal form as an equation between the numbers `C_kj`** of (13): connections with the
conditions `GoodNf` have, after the rescalings `C_kj ↦ λ_j C_kj / λ'_k`, the numbers of connections
in the normal form with `A_ℓ = I`. Under pre-RMSNorm all `λ'_k` are `1`, and the last one always
is. -/
private theorem exists_normalForm_conn_rnt (hn : 0 < n) (scaled : Bool) (c : StaticConn n L)
    (hc : GoodNf n (activeStreams n L) L (connNat (staticConnFamily c))) :
    ∃ (a' b' : Fin L → Fin n → ℝ) (lam lam' : Fin (L + 1) → ℝ), StaticNormalForm scaled a' b'
      ∧ (∀ j, lam j ≠ 0) ∧ (∀ k, lam' k ≠ 0) ∧ (scaled = false → ∀ k, lam' k = 1)
      ∧ lam' (Fin.last L) = 1
      ∧ ∀ q : ConnIdx L, staticConnFamily ((a', fun _ => 1, b') : StaticConn n L) q
          = lam q.1.2 * staticConnFamily c q / lam' q.1.1 := by
  have hm : 0 < activeStreams n L ∧ activeStreams n L ≤ n
      ∧ (activeStreams n L < n → L + 1 ≤ 2 * activeStreams n L) := by
    unfold activeStreams; omega
  obtain ⟨a, b, lam, hlam, ha, ha0, hb1, hb2, hb3, hC⟩ :=
    exists_normalForm_of_good hm.1 hm.2.1 hm.2.2 hc
  -- without normalization every row is divided by its first entry
  obtain ⟨ρ, hρ, hρ1, hρL, hρa⟩ : ∃ ρ : ℕ → ℝ, (∀ k, ρ k ≠ 0) ∧ (scaled = false → ∀ k, ρ k = 1)
      ∧ ρ L = 1 ∧ (scaled = true → ∀ k < L, ρ k = a k 0) := by
    refine ⟨fun k => if scaled = true ∧ k < L then a k 0 else 1, fun k => ?_, fun h k => ?_, ?_,
      fun h k hk => ?_⟩
    · dsimp only
      split_ifs with h
      · exact ha0 k h.2
      · exact one_ne_zero
    · exact ite_eq_right (by simp [h])
    · exact ite_eq_right (by simp)
    · exact ite_eq_left ⟨h, hk⟩
  refine ⟨fun ℓ i => a ℓ i / ρ ℓ, fun ℓ i => b (ℓ + 1) i, fun j => (lam j)⁻¹, fun k => ρ k,
    ⟨eq_of_fixedRead_rnt (fun ℓ i hi => ?_) fun h ℓ i hi => ?_, fun ℓ i x h => ?_⟩,
    fun j => inv_ne_zero (hlam j (Nat.lt_succ_iff.1 j.isLt)), fun k => hρ k, fun h k => hρ1 h k,
    hρL, ?_⟩
  · -- the zeros of the read weights
    rw [ha ℓ i hi, zero_div]
  · -- their first entries
    rw [hi, hρa h ℓ ℓ.isLt, div_self (ha0 ℓ ℓ.isLt)]
  · -- the fixed entries of the write weights
    unfold fixedWrite at h
    show b (ℓ + 1) i = x
    split_ifs at h with h1 h2 h3 h4
    · rw [hb1 _ _ (Nat.succ_pos _) h1, ite_eq_left (by omega)]
      exact Option.some.inj h
    · rw [hb1 _ _ (Nat.succ_pos _) h1, ite_eq_right (by omega)]
      exact Option.some.inj h
    · rw [hb2 _ _ (not_lt.1 h1) (by omega)]
      exact Option.some.inj h
    · rw [h4, hb3 _ ℓ.isLt (not_lt.1 h1)]
      exact Option.some.inj h
  · -- the numbers `C_kj`
    rintro ⟨⟨k, j⟩, hjk⟩
    have hjk' : j ≤ k := hjk
    have h1 := hC k j hjk' (Nat.lt_succ_iff.1 k.isLt)
    have h2 := connNat_one (fun (ℓ : Fin L) (i : Fin n) => a ℓ i / ρ ℓ)
      (fun (ℓ : Fin L) (i : Fin n) => b (ℓ + 1) i) hjk'
    rw [connNat_apply _ hjk'] at h1 h2
    refine h2.trans ?_
    show _ = (lam j)⁻¹ * staticConnFamily c ⟨(k, j), hjk⟩ / ρ k
    rw [h1, inv_mul_cancel_left₀ (hlam j (Nat.lt_succ_iff.1 j.isLt)), Finset.sum_div,
      ← Fin.sum_univ_eq_sum_range (fun i => (if (k : ℕ) = L then 1 else a k i)
        * (if (j : ℕ) = 0 then 1 else b j i) / ρ k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_div_right_comm]
    congr 1
    · refine Fin.lastCases ?_ (fun ℓ => ?_) k
      · rw [readRows, Fin.snoc_last, Fin.val_last, ite_eq_left rfl, Pi.one_apply, hρL, div_one]
      · rw [readRows, Fin.snoc_castSucc, Fin.val_castSucc, ite_eq_right ℓ.isLt.ne]
    · refine Fin.cases ?_ (fun ℓ => ?_) j
      · rw [writeCols, Fin.cons_zero, Fin.val_zero, ite_eq_left rfl, Pi.one_apply]
      · rw [writeCols, Fin.cons_succ, Fin.val_succ, ite_eq_right (Nat.succ_ne_zero _)]

/-- **The reduction of static hyper-connections:** for almost all weights the named changes lead to
weights with `A_ℓ = I`, with read and write weights in the normal form, and with the fixed entries
of the readout and of every layer. -/
theorem ae_exists_reduced_static (χ : HiddenNorm L) (hd : 2 ≤ d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 0 < n) (hL : 0 < L)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut)
      (LayerWts (paperSpec sees κ d) × StaticConn n L))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : NetParams (Fin d) (Fin dIn) (Fin dOut)
        (LayerWts (paperSpec sees κ d) × StaticConn n L),
      StaticNamed (paperKind sees κ) χ θ θ' ∧ (∀ ℓ, θ'.2.1.2.2.1 ℓ = 1)
        ∧ StaticNormalForm χ.scaled θ'.2.1.2.1 θ'.2.1.2.2.2 ∧ ReducedReadout χ θ'.2.2
        ∧ ∀ ℓ, (κ ℓ).Reduced d sees (θ'.2.1.1 ℓ) := by
  let lw : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d) × StaticConn n L)
      →ₗ[ℝ] LayerWts (paperSpec sees κ d) :=
    { toFun := fun θ => θ.2.1.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let lD : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d) × StaticConn n L)
      →ₗ[ℝ] Matrix (Fin d) (Fin dOut) ℝ :=
    { toFun := fun θ => θ.2.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let lc : NetParams (Fin d) (Fin dIn) (Fin dOut) (LayerWts (paperSpec sees κ d) × StaticConn n L)
      →ₗ[ℝ] StaticConn n L :=
    { toFun := fun θ => θ.2.1.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hgood := (generically_goodNf (n := n) (m := activeStreams n L) (L := L)
    (by unfold activeStreams; omega) (by unfold activeStreams; omega)
    (by unfold activeStreams; omega)).comp_linearMap lc.toContinuousLinearMap
      fun c => ⟨(0, (0, c), 0), rfl⟩
  filter_upwards [ae_exists_basis_rnt χ hd hOut hκ μ lw lD fun w D => ⟨(0, (w, 0), D), rfl, rfl⟩,
    hgood.ae μ] with θ ⟨G, hG, hD, h⟩ hc
  -- the connections in the normal form, and the rescalings that lead to them
  obtain ⟨a', b', lam, lam', hnf, hlam, hlam', hrms, hlast, hC⟩ :=
    exists_normalForm_conn_rnt hn χ.scaled θ.2.1.2 hc
  -- the rescaled weights in the new basis can be reduced, and so can the rescaled weights
  have hr : ∀ ℓ, ∃ w, ((κ ℓ).kind sees).Inside (θ.2.1.1 ℓ) w ∧ (κ ℓ).Reduced d sees
      (((κ ℓ).kind sees).changeBasis G
        (((κ ℓ).kind sees).rescale (lam' ℓ.castSucc) (lam ℓ.succ)⁻¹ w)) := by
    intro ℓ
    obtain ⟨q', hq', hred⟩ :=
      PaperLayer.exists_reduced_rescale (h ℓ) (hlam' ℓ.castSucc) (lam ℓ.succ)⁻¹
    obtain ⟨w, hw, rfl⟩ := exists_inside_rescale_rnt (isUnit_det_rnt hG) (hlam' ℓ.castSucc)
      (inv_ne_zero (hlam ℓ.succ)) hq'
    exact ⟨w, hw, hred⟩
  choose w hw hred using hr
  refine ⟨((lam 0)⁻¹ • (θ.1 * G), (fun ℓ => ((κ ℓ).kind sees).changeBasis G
      (((κ ℓ).kind sees).rescale (lam' ℓ.castSucc) (lam ℓ.succ)⁻¹ (w ℓ)), (a', fun _ => 1, b')),
      lam' (Fin.last L) • (G⁻¹ * θ.2.2)),
    ⟨G, w, lam, lam', (a', fun _ => 1, b'), hG, hw, hlam, hlam', fun hχ => hrms ?_, hC, rfl⟩,
    fun _ => rfl, hnf, ?_, hred⟩
  · cases χ with
    | none => exact absurd rfl hχ
    | rms ε => rfl
  · -- the readout is not rescaled
    show ReducedReadout χ (lam' (Fin.last L) • (G⁻¹ * θ.2.2))
    rw [hlast, one_smul]
    exact hD

omit [DecidableRel sees] in
/-- **The number of the fixed entries,** the `n² L` entries of the `A_ℓ` included, is the number of
parameters minus the functional dimension of Theorem 4: it and what the connections add,
`staticRise`, make up the `L (n² + 2n)` connection parameters and what Theorem 2 subtracts. -/
theorem card_reduced_static (χ : HiddenNorm L) (hd : 1 ≤ d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 0 < n) (hL : 0 < L) :
    (L * n ^ 2 + fixedCount χ.scaled n L + fixedOutside d dOut χ κ) + staticRise χ n
      = L * (n ^ 2 + 2 * n) + (χ.dim d + ∑ ℓ, (κ ℓ).sym) := by
  rw [fixedOutside_eq_rnt χ hd hOut hκ]
  obtain ⟨h1, h2⟩ := card_fixed_static hn hL
  have h3 : L * (n ^ 2 + 2 * n) = L * n ^ 2 + 2 * n * L := by ring
  rw [h3]
  cases χ with
  | none =>
    show L * n ^ 2 + fixedCount true n L + _ + staticGain n L = _
    omega
  | rms ε =>
    show L * n ^ 2 + fixedCount false n L + _ + (staticGain n L + L) = _
    omega

/-! ### mHC -/

/-- The matrix with the entries `X_rm - X_rn - X_nm + X_nn`; the index `z` is the last one, `n`. -/
private def corner_rnt (z : Fin n) (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r m => X r m - X r z - X z m + X z z

/-- The reduced parameters of a read or write gate: the scale is absorbed into `φ`, and in the first
layer the first block becomes the sum of the blocks and the others become zero. -/
private def reduceGate_rnt (first : Prop) [Decidable first]
    (γ : Matrix (Fin n × Fin d) (Fin n) ℝ × (Fin n → ℝ) × ℝ) :
    Matrix (Fin n × Fin d) (Fin n) ℝ × (Fin n → ℝ) × ℝ :=
  (Matrix.of fun p e => if first then (if (p.1 : ℕ) = 0 then γ.2.2 * ∑ i, γ.1 (i, p.2) e else 0)
    else γ.2.2 * γ.1 p e, γ.2.1, 1)

/-- The reduced parameters of the mixing matrix: zero in the first and in the last layer, and
otherwise every row of `α φ^res`, as a matrix, and `β^res` with last row and column zero. -/
private def reduceRes_rnt (ends : Prop) [Decidable ends] (z : Fin n)
    (γ : Matrix (Fin n × Fin d) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℝ) :
    Matrix (Fin n × Fin d) (Fin n × Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ × ℝ :=
  (Matrix.of fun p e => if ends then 0
      else γ.2.2 * corner_rnt z (Matrix.of fun r m => γ.1 p (r, m)) e.1 e.2,
    if ends then 0 else corner_rnt z γ.2.1, 1)

/-- The reduced connection parameters of the layer `ℓ`. -/
private def reduceLayer_rnt (z : Fin n) (ℓ : Fin L) (g : GateIn n (Fin d)) : GateIn n (Fin d) :=
  (reduceGate_rnt ((ℓ : ℕ) = 0) g.1, reduceGate_rnt ((ℓ : ℕ) = 0) g.2.1,
    reduceRes_rnt ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L) z g.2.2)

/-- The last row and the last column of `X_rm - X_rn - X_nm + X_nn` are zero. -/
private theorem corner_eq_zero_rnt {z r m : Fin n} (hz : (z : ℕ) + 1 = n)
    (X : Matrix (Fin n) (Fin n) ℝ) (h : (r : ℕ) + 1 = n ∨ (m : ℕ) + 1 = n) :
    corner_rnt z X r m = 0 := by
  rcases h with h | h
  · obtain rfl : r = z := Fin.ext (by omega)
    simp only [corner_rnt, Matrix.of_apply]
    ring
  · obtain rfl : m = z := Fin.ext (by omega)
    simp only [corner_rnt, Matrix.of_apply]
    ring

/-- The reduced parameters have the fixed entries of the reduction. -/
private theorem reducedGates_reduceLayer_rnt {z : Fin n} (hz : (z : ℕ) + 1 = n) (ℓ : Fin L)
    (g : GateIn n (Fin d)) : ReducedGates ℓ (reduceLayer_rnt z ℓ g) := by
  -- the matrices of the read and of the write gate
  have hgate : ∀ (γ : Matrix (Fin n × Fin d) (Fin n) ℝ × (Fin n → ℝ) × ℝ)
      (e : (Fin n × Fin d) × Fin n) (c : ℝ),
      (if (ℓ : ℕ) = 0 ∧ (e.1.1 : ℕ) ≠ 0 then some (0 : ℝ) else none) = some c →
      (reduceGate_rnt ((ℓ : ℕ) = 0) γ).1 e.1 e.2 = c := by
    intro γ e c h
    split_ifs at h with hc
    simp only [reduceGate_rnt, Matrix.of_apply, hc.1, hc.2, ite_true, ite_false]
    exact Option.some.inj h
  rintro ((e | i | u) | (e | i | u) | (e | e | u)) c h
  · exact hgate g.1 e c h
  · exact absurd h (by simp [fixedEntry])
  · exact Option.some.inj h
  · exact hgate g.2.1 e c h
  · exact absurd h (by simp [fixedEntry])
  · exact Option.some.inj h
  · -- the matrix `φ^res`
    simp only [fixedEntry] at h
    split_ifs at h with hc
    rw [← Option.some.inj h]
    simp only [gateEntry, reduceLayer_rnt, reduceRes_rnt, Matrix.of_apply]
    split_ifs with he
    · rfl
    · rw [corner_eq_zero_rnt hz _ (hc.resolve_left he), mul_zero]
  · -- the bias `β^res`
    simp only [fixedEntry] at h
    split_ifs at h with hc
    rw [← Option.some.inj h]
    simp only [gateEntry, reduceLayer_rnt, reduceRes_rnt]
    split_ifs with he
    · rfl
    · exact corner_eq_zero_rnt hz _ (hc.resolve_left he)
  · exact Option.some.inj h

/-- The reduced parameters of a read or write gate give the same gates. -/
private theorem sameGate_reduceGate_rnt (hn : 1 ≤ n) (first : Prop) [Decidable first]
    (γ : Matrix (Fin n × Fin d) (Fin n) ℝ × (Fin n → ℝ) × ℝ) :
    SameGate first γ (reduceGate_rnt first γ) := by
  refine ⟨rfl, fun h a i => ?_, fun h => ?_⟩
  · -- only the first block is not zero, and it is the sum of the blocks
    simp only [reduceGate_rnt, Matrix.of_apply, h, ite_true, one_mul]
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)
      (fun s _ hs => ite_eq_right fun h' => hs (Fin.ext h'))
      (fun h' => absurd (Finset.mem_univ _) h'), ite_eq_left rfl, Finset.mul_sum]
  · ext p e
    simp only [reduceGate_rnt, Matrix.smul_apply, Matrix.of_apply, h, ite_false, smul_eq_mul,
      one_mul]

/-- The matrices `X` and `X_rm - X_rn - X_nm + X_nn` differ by an element of `𝒦`. -/
private theorem corner_sub_mem_rnt (z : Fin n) (α : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.of fun r m => α * corner_rnt z X r m - α * X r m : Matrix (Fin n) (Fin n) ℝ)
      ∈ trivialLogits n := by
  refine ⟨fun r => α * (X z z - X r z), fun m => -(α * X z m), fun r m => ?_⟩
  simp only [corner_rnt, Matrix.of_apply]
  ring

/-- **The reduced connection parameters give the same connections.** -/
private theorem sameGates_reduceLayer_rnt (hn : 1 ≤ n) (z : Fin n) (ℓ : Fin L)
    (g : GateIn n (Fin d)) : SameGates ℓ g (reduceLayer_rnt z ℓ g) := by
  refine ⟨sameGate_reduceGate_rnt hn _ g.1, sameGate_reduceGate_rnt hn _ g.2.1, ?_⟩
  by_cases h : (ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L
  · exact h.imp_right Or.inl
  refine Or.inr (Or.inr ⟨?_, fun x => ?_⟩)
  · -- the bias
    have h1 := corner_sub_mem_rnt z 1 g.2.2.2.1
    simp only [one_mul] at h1
    simp only [reduceLayer_rnt, reduceRes_rnt, h, ite_false]
    exact h1
  · -- the rows of `α φ^res`
    simp only [reduceLayer_rnt, reduceRes_rnt, h, ite_false, one_mul, Matrix.of_apply]
    exact corner_sub_mem_rnt z g.2.2.2.2 (Matrix.of fun r m => g.2.2.1 x (r, m))

open scoped Kronecker in
/-- The matrix `(I_n ⊗ G^⊤) φ` is zero at a block and a column at which `φ` is. -/
private theorem kronecker_mul_eq_zero_rnt {m : Type} (G : Matrix (Fin d) (Fin d) ℝ)
    (φ : Matrix (Fin n × Fin d) m ℝ) (s : Fin n) (i : m) (h : ∀ b, φ (s, b) i = 0) (a : Fin d) :
    (((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Gᵀ) * φ) (s, a) i = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Matrix.kroneckerMap_apply]
  by_cases hp : s = p.1
  · rw [show p = (s, p.2) from Prod.ext hp.symm rfl, h, mul_zero]
  · rw [Matrix.one_apply_ne hp, zero_mul, zero_mul]

/-- **The change of basis keeps the fixed entries of the connection parameters:** it mixes only the
entries of a block in the same column, and there all or none are fixed, at the value `0`. -/
private theorem reducedGates_changeBasis_rnt {ℓ : Fin L} {g : GateIn n (Fin d)}
    (hg : ReducedGates ℓ g) (G : Matrix (Fin d) (Fin d) ℝ) :
    ReducedGates ℓ (g.changeBasis G) := by
  rintro ((⟨⟨s, a⟩, i⟩ | i | u) | (⟨⟨s, a⟩, i⟩ | i | u) | (⟨⟨s, a⟩, i⟩ | e | u)) c h
  · obtain rfl : (0 : ℝ) = c := by
      simp only [fixedEntry] at h
      split_ifs at h
      exact Option.some.inj h
    exact kronecker_mul_eq_zero_rnt G g.1.1 s i (fun b => hg (.inl (.inl ((s, b), i))) 0 h) a
  · exact hg _ c h
  · exact hg _ c h
  · obtain rfl : (0 : ℝ) = c := by
      simp only [fixedEntry] at h
      split_ifs at h
      exact Option.some.inj h
    exact kronecker_mul_eq_zero_rnt G g.2.1.1 s i
      (fun b => hg (.inr (.inl (.inl ((s, b), i)))) 0 h) a
  · exact hg _ c h
  · exact hg _ c h
  · obtain rfl : (0 : ℝ) = c := by
      simp only [fixedEntry] at h
      split_ifs at h
      exact Option.some.inj h
    exact kronecker_mul_eq_zero_rnt G g.2.2.1 s i
      (fun b => hg (.inr (.inr (.inl ((s, b), i)))) 0 h) a
  · exact hg _ c h
  · exact hg _ c h

/-- **The reduction of mHC:** for almost all weights the named changes lead to weights with the
fixed entries of the connection parameters, of the readout and of every layer. -/
theorem ae_exists_reduced_mhc (ε : Fin (L + 1) → ℝ) (hd : 2 ≤ d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n)
    (μ : Measure (NetParams (Fin d) (Fin dIn) (Fin dOut)
      (LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d))))) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, ∃ θ' : NetParams (Fin d) (Fin dIn) (Fin dOut)
        (LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d))),
      MhcNamed (paperKind sees κ) θ θ' ∧ (∀ ℓ, ReducedGates ℓ (θ'.2.1.2 ℓ))
        ∧ ReducedReadout (.rms ε) θ'.2.2 ∧ ∀ ℓ, (κ ℓ).Reduced d sees (θ'.2.1.1 ℓ) := by
  let lw : NetParams (Fin d) (Fin dIn) (Fin dOut)
        (LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d)))
      →ₗ[ℝ] LayerWts (paperSpec sees κ d) :=
    { toFun := fun θ => θ.2.1.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let lD : NetParams (Fin d) (Fin dIn) (Fin dOut)
        (LayerWts (paperSpec sees κ d) × (Fin L → GateIn n (Fin d)))
      →ₗ[ℝ] Matrix (Fin d) (Fin dOut) ℝ :=
    { toFun := fun θ => θ.2.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  filter_upwards [ae_exists_basis_rnt (.rms ε) hd hOut hκ μ lw lD
    fun w D => ⟨(0, (w, 0), D), rfl, rfl⟩] with θ ⟨G, hG, hD, h⟩
  -- the symmetries in the new basis come from symmetries in the old one
  choose q' hq' hred using h
  choose w hw hwq using fun ℓ => exists_inside_changeBasis_rnt (isUnit_det_rnt hG) (hq' ℓ)
  -- `z` is the last index
  let z : Fin n := ⟨n - 1, by omega⟩
  refine ⟨(θ.1 * G, (fun ℓ => ((κ ℓ).kind sees).changeBasis G (w ℓ),
      fun ℓ => (reduceLayer_rnt z ℓ (θ.2.1.2 ℓ)).changeBasis G), G⁻¹ * θ.2.2),
    ⟨G, w, fun ℓ => reduceLayer_rnt z ℓ (θ.2.1.2 ℓ), hG, hw,
      fun ℓ => sameGates_reduceLayer_rnt hn z ℓ _, rfl⟩,
    fun ℓ => reducedGates_changeBasis_rnt
      (reducedGates_reduceLayer_rnt (show n - 1 + 1 = n by omega) ℓ _) G, hD, fun ℓ => ?_⟩
  show (κ ℓ).Reduced d sees (((κ ℓ).kind sees).changeBasis G (w ℓ))
  rw [hwq ℓ]
  exact hred ℓ

omit [DecidableRel sees] in
/-- **The number of the fixed entries** is what Theorem 5 subtracts: `R + d (d - 1)/2` and the layer
symmetries. -/
theorem card_reduced_mhc (ε : Fin (L + 1) → ℝ) (hd : 1 ≤ d) (hOut : d ≤ dOut)
    (hκ : ∀ ℓ, (κ ℓ).InScope d sees t) (hn : 1 ≤ n) (hL : 1 ≤ L) :
    ∑ ℓ : Fin L, (Finset.univ.filter fun e : GateEntry n (Fin d) => (fixedEntry ℓ e).isSome).card
        + fixedOutside d dOut (.rms ε) κ
      = mhcRedundant n d L + (d * (d - 1) / 2 + ∑ ℓ, (κ ℓ).sym) := by
  rw [fixedOutside_eq_rnt (.rms ε) hd hOut hκ, ← sum_layerRedundant n d hL,
    Finset.sum_congr rfl fun ℓ _ => card_fixedGates hn ℓ, Fintype.card_fin]
  rfl

end HyperLatent
