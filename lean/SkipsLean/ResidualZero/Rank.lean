import SkipsLean.ResidualZero.Domain

/-!
# The rank of a residual network for `ε = 0`, from the directions left on the spheres

If at one choice of reads and writes the space `sphereDirs` has dimension at most `r`, then at
almost all weights the residual network has functional dimension at least
`P - (d (d - 1) / 2 + 1) - r`, on one finite batch of inputs at which it is defined. At the reads
and small multiples of the writes, with an embedding and a readout of rank `d`, the flat directions
of the limit are those of the one change of basis `c Q` and those of `sphereDirs`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]

/-! ### Helpers: an embedding and a readout of rank `d`, and the directions of `c Q` -/

omit [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the weights `θ₀` with the embedding `[I; 0]` and the readout `[I | 0]` in the place of
its own ones; the reads and the writes stay those of `θ₀`. -/
private noncomputable def thetaED_rz2 {A : Arch T d L} [DecidableEq dIn] [DecidableEq dOut]
    (θ₀ : Params A dIn dOut) (ιE : d ↪ dIn) (ιD : d ↪ dOut) : Params A dIn dOut where
  E := Matrix.of fun b i => if b = ιE i then 1 else 0
  read := θ₀.read
  write := θ₀.write
  D := Matrix.of fun i b => if b = ιD i then 1 else 0

/-- Helper (as `psiLin_tb` of `Residual/DepthGeluRMSZero.lean`): the directions
`(E (Y + c I), 0, 0, −Y D)`, `Y` antisymmetric, as the range of a linear map on the antisymmetric
matrices times `ℝ`. -/
private noncomputable def psiLin_rz2 {A : Arch T d L} (θ : Params A dIn dOut) :
    antisymmetric d × ℝ →ₗ[ℝ] Params A dIn dOut where
  toFun p := ⟨θ.E * ((p.1 : Matrix d d ℝ) + p.2 • (1 : Matrix d d ℝ)), fun _ => 0, fun _ => 0,
    -((p.1 : Matrix d d ℝ) * θ.D)⟩
  map_add' p q := by
    refine Params.ext' ?_ (fun _ => (add_zero 0).symm) (fun _ => (add_zero 0).symm) ?_
    · show θ.E * (((p + q).1 : Matrix d d ℝ) + (p + q).2 • (1 : Matrix d d ℝ))
        = θ.E * ((p.1 : Matrix d d ℝ) + p.2 • (1 : Matrix d d ℝ))
          + θ.E * ((q.1 : Matrix d d ℝ) + q.2 • (1 : Matrix d d ℝ))
      rw [← Matrix.mul_add, Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
      congr 1
      abel
    · show -(((p + q).1 : Matrix d d ℝ) * θ.D)
        = -((p.1 : Matrix d d ℝ) * θ.D) + -((q.1 : Matrix d d ℝ) * θ.D)
      rw [Prod.fst_add, Submodule.coe_add, Matrix.add_mul, neg_add]
  map_smul' c p := by
    refine Params.ext' ?_ (fun _ => (smul_zero c).symm) (fun _ => (smul_zero c).symm) ?_
    · show θ.E * (((c • p).1 : Matrix d d ℝ) + (c • p).2 • (1 : Matrix d d ℝ))
        = c • (θ.E * ((p.1 : Matrix d d ℝ) + p.2 • (1 : Matrix d d ℝ)))
      rw [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_eq_mul, ← smul_smul,
        ← smul_add, Matrix.mul_smul]
    · show -(((c • p).1 : Matrix d d ℝ) * θ.D) = c • -((p.1 : Matrix d d ℝ) * θ.D)
      rw [Prod.smul_fst, Submodule.coe_smul, Matrix.smul_mul, smul_neg]

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Helper: the directions `(E (Y + c I), 0, 0, −Y D)` form a space of dimension at most
`d (d − 1)/2 + 1`. -/
private theorem finrank_range_psiLin_le_rz2 {A : Arch T d L} (θ : Params A dIn dOut) :
    Module.finrank ℝ (LinearMap.range (psiLin_rz2 θ))
      ≤ Fintype.card d * (Fintype.card d - 1) / 2 + 1 := by
  refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
  rw [Module.finrank_prod, finrank_antisymmetric, Module.finrank_self]

/-- Helper: with an embedding and a readout of rank `d`, every direction that is flat for the limit
`J_0` is the sum of a direction of `sphereDirs` and of a direction `(E (Y + c I), 0, 0, −Y D)`. -/
private theorem mem_sup_of_flat_rz2 [Nonempty T] {A : Arch T d L} (hA : A.χ = rmsNorm 0)
    (hd : 2 ≤ Fintype.card d) [DecidableEq dIn] [DecidableEq dOut] (θ₀ : Params A dIn dOut)
    (ιE : d ↪ dIn) (ιD : d ↪ dOut) (η : Params A dIn dOut)
    (hη : ∀ x : Matrix T dIn ℝ, (∀ t, (x * (thetaED_rz2 θ₀ ιE ιD).E) t ≠ 0) →
      smallWritesLimitNorm A (thetaED_rz2 θ₀ ιE ιD) η x = 0) :
    η ∈ sphereDirs A θ₀ ⊔ LinearMap.range (psiLin_rz2 (thetaED_rz2 θ₀ ιE ιD)) := by
  -- `Eᵀ E = 1` and `D Dᵀ = 1`, so `E` and `D` have rank `d`
  have hEE : (thetaED_rz2 θ₀ ιE ιD).Eᵀ * (thetaED_rz2 θ₀ ιE ιD).E = 1 := by
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, thetaED_rz2, Matrix.of_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ιE.injective.eq_iff,
      Matrix.one_apply]
  have hDD : (thetaED_rz2 θ₀ ιE ιD).D * (thetaED_rz2 θ₀ ιE ιD).Dᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, transpose_apply, thetaED_rz2, Matrix.of_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ιD.injective.eq_iff,
      Matrix.one_apply]
  have hErank : (thetaED_rz2 θ₀ ιE ιD).E.rank = Fintype.card d := by
    refine le_antisymm (Matrix.rank_le_card_width _) ?_
    have h := Matrix.rank_mul_le_right (thetaED_rz2 θ₀ ιE ιD).Eᵀ (thetaED_rz2 θ₀ ιE ιD).E
    rwa [hEE, Matrix.rank_one] at h
  have hDrank : (thetaED_rz2 θ₀ ιE ιD).D.rank = Fintype.card d := by
    refine le_antisymm (Matrix.rank_le_card_height _) ?_
    have h := Matrix.rank_mul_le_left (thetaED_rz2 θ₀ ιE ιD).D (thetaED_rz2 θ₀ ιE ιD).Dᵀ
    rwa [hDD, Matrix.rank_one] at h
  -- Steps 1 and 2 of the small writes
  obtain ⟨Y, c, hY, hηE, hηD, hrow⟩ := exists_co_of_smallWritesLimitNorm_rmsNorm_zero
    hA (thetaED_rz2 θ₀ ιE ιD) hd hErank hDrank η hη
  have hcard : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- the reads and the writes of `η` are a direction of `sphereDirs`
  have hψ : (⟨0, η.read, η.write, 0⟩ : Params A dIn dOut) ∈ sphereDirs A θ₀ := by
    refine ⟨rfl, rfl, fun n hn t => ?_⟩
    -- no row of `n` vanishes, and `x = n Eᵀ` has `x E = n`
    have hn0 : ∀ t, n t ≠ 0 := fun t h0 => by
      have h := hn t
      rw [h0, zero_dotProduct] at h
      exact hcard h.symm
    have hxE : n * (thetaED_rz2 θ₀ ιE ιD).Eᵀ * (thetaED_rz2 θ₀ ιE ιD).E = n := by
      rw [Matrix.mul_assoc, hEE, Matrix.mul_one]
    -- `N_0(n) = n`, as every row has `n_t ⬝ n_t = d`
    have hN : rmsNorm 0 n = n := by
      ext t i
      show rmsRow 0 (n t) i = n t i
      simp only [rmsRow, hn t, div_self hcard, add_zero, Real.sqrt_one, inv_one, one_smul]
    have h := hrow (n * (thetaED_rz2 θ₀ ιE ιD).Eᵀ) (fun t => by rw [hxE]; exact hn0 t) t
    rw [hxE, hN] at h
    exact h
  -- the rest `(E (Y + c I), 0, 0, −Y D)` is a direction of the change of basis
  refine Submodule.mem_sup.2 ⟨_, hψ, _, ⟨(⟨Y, hY⟩, c), rfl⟩, ?_⟩
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_
  · exact (zero_add _).trans hηE.symm
  · exact add_zero _
  · exact add_zero _
  · exact (zero_add _).trans hηD.symm

/-- **From one choice of weights to almost all weights, on one batch in the domain.** -/
theorem exists_batch_ae_of_sphereDirs [Nonempty T] {A : Arch T d L} (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (θ₀ : Params A dIn dOut) (r : ℕ) (h : Module.finrank ℝ (sphereDirs A θ₀) ≤ r)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure] :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i t, X i t ≠ 0) ∧ ∀ᵐ θ ∂μ, NonzeroOn A X θ ∧
      Module.finrank ℝ (Params A dIn dOut)
        ≤ jacobianRank A 1 X θ + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + r) := by
  classical
  obtain ⟨ιE⟩ := Function.Embedding.nonempty_of_card_le hdIn
  obtain ⟨ιD⟩ := Function.Embedding.nonempty_of_card_le hdOut
  -- small writes at `θ₁`, the weights `θ₀` with an embedding and a readout of rank `d`: one batch
  -- `X` with the rank bound `P - dim V`, for `V` the sum of `sphereDirs` and of the directions
  -- of `c Q`
  obtain ⟨n, X, hXE, hev⟩ := exists_batch_eventually_smallWrites_rmsNorm_zero hA hf
    (thetaED_rz2 θ₀ ιE ιD)
    (sphereDirs A θ₀ ⊔ LinearMap.range (psiLin_rz2 (thetaED_rz2 θ₀ ιE ιD)))
    (fun η hη => mem_sup_of_flat_rz2 hA hd θ₀ ιE ιD η hη)
  -- one small `τ ≠ 0`
  obtain ⟨τ, hh, hτ⟩ := hev.exists
  -- a zero row of an input `x` would give a zero row of `x E`
  have hX : ∀ i t, X i t ≠ 0 := fun i t h0 => hXE i t (by
    rw [Matrix.mul_apply_eq_vecMul, h0, Matrix.zero_vecMul])
  -- the dimension of `V` is at most `r + (d (d - 1) / 2 + 1)`
  have hV := (Submodule.finrank_add_le_finrank_add_finrank (sphereDirs A θ₀)
    (LinearMap.range (psiLin_rz2 (thetaED_rz2 θ₀ ιE ιD)))).trans
    (Nat.add_le_add h (finrank_range_psiLin_le_rz2 _))
  -- the domain on `X` is open, connected and of full measure, and the outputs are analytic on it,
  -- so the rank on `X` is almost everywhere at least its rank at `θ_τ`
  have hnull := measure_compl_nonzeroOn (dOut := dOut) hA hf hd X hX μ
  have hge := ae_jacobianRank_ge_of_isPreconnected A 1 μ X (isOpen_nonzeroOn hA hf X)
    (isPreconnected_nonzeroOn hA hf hd X hX) hnull (analyticOnNhd_evalBatch_nonzeroOn hA hf X)
    (θ₀ := (thetaED_rz2 θ₀ ιE ιD).smallWrites τ) hh
  have hin : ∀ᵐ θ ∂μ, NonzeroOn A X θ := hnull
  refine ⟨n, X, hX, ?_⟩
  filter_upwards [hge, hin] with θ h1 h2
  refine ⟨h2, ?_⟩
  have h3 := hτ.trans (Nat.add_le_add h1 hV)
  rwa [Nat.add_comm r] at h3

/-- **The value of the functional dimension on one batch in the domain:** with the matching upper
bound, the rank of the Jacobian on the batch is `P - (d (d - 1) / 2 + 1) - r` at almost every
parameter. -/
theorem exists_batch_ae_eq_of_sphereDirs [Nonempty T] {A : Arch T d L} (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (θ₀ : Params A dIn dOut) (r : ℕ) (h : Module.finrank ℝ (sphereDirs A θ₀) ≤ r)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure]
    (hle : ∀ᵐ θ ∂μ, funDim A 1 θ + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + r)
      ≤ Module.finrank ℝ (Params A dIn dOut)) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i t, X i t ≠ 0) ∧ ∀ᵐ θ ∂μ, NonzeroOn A X θ ∧
      jacobianRank A 1 X θ + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + r)
        = Module.finrank ℝ (Params A dIn dOut) := by
  obtain ⟨n, X, hX, hge⟩ := exists_batch_ae_of_sphereDirs hA hf hd hdIn hdOut θ₀ r h μ
  refine ⟨n, X, hX, ?_⟩
  filter_upwards [hge, hle] with θ h1 h2
  have h3 := jacobianRank_le_funDim (S := 1) θ X
  exact ⟨h1.1, le_antisymm (le_trans (Nat.add_le_add_right h3 _) h2) h1.2⟩

/-- **The value of the functional dimension:** `P - (d (d - 1) / 2 + 1) - r` at almost every
parameter. -/
theorem ae_funDim_eq_of_sphereDirs [Nonempty T] {A : Arch T d L} (hA : A.χ = rmsNorm 0)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hd : 2 ≤ Fintype.card d)
    (hdIn : Fintype.card d ≤ Fintype.card dIn) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (θ₀ : Params A dIn dOut) (r : ℕ) (h : Module.finrank ℝ (sphereDirs A θ₀) ≤ r)
    (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure]
    (hle : ∀ᵐ θ ∂μ, funDim A 1 θ + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + r)
      ≤ Module.finrank ℝ (Params A dIn dOut)) :
    ∀ᵐ θ ∂μ, funDim A 1 θ + ((Fintype.card d * (Fintype.card d - 1) / 2 + 1) + r)
      = Module.finrank ℝ (Params A dIn dOut) := by
  obtain ⟨n, X, -, hge⟩ := exists_batch_ae_of_sphereDirs hA hf hd hdIn hdOut θ₀ r h μ
  filter_upwards [hge, hle] with θ h1 h2
  have h3 := jacobianRank_le_funDim (S := 1) θ X
  exact le_antisymm h2 (h1.2.trans (Nat.add_le_add_right h3 _))

end Skips
