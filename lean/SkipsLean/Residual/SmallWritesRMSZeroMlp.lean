import SkipsLean.Residual.DepthGeluRMSZero

/-!
# Lemma 3.1 of the note of 21 December 2026 in its own form: MLP blocks, `ε = 0`

Note of 21 December 2026 ("GELU networks: the two cases left open"), Section 3: "Let
`W = [W^1 | ⋯ | W^L]` and let `V` stack `V^1, …, V^L`, so that `g(n) = σ(nW)V = ∑_ℓ σ(nW^ℓ)V^ℓ`
is one wide block that holds all `Q = q_1 + ⋯ + q_L` hidden units. For a direction
`ψ = (ψ_W, ψ_V)` of its weights let `𝐃_θ g(n) ψ = σ(nW) ψ_V + (σ'(nW) ⊙ nψ_W) V`, and let
`𝒱(W, V)` be the space of the directions `ψ` with `𝐃_θ g(n) ψ ∈ ℝ n` for every `n ∈ 𝕊`."

Lemma 3.1 (Small writes, `ε = 0`): "Let `d_model ≥ 2`, `d_in, d_out ≥ d_model`, let `E` and `D`
have rank `d_model`, and let the blocks have any weights `W^ℓ, V^ℓ`. For a number `τ` let `θ_τ` be
the parameters with the writes `τ V^ℓ` in the place of `V^ℓ`. If `𝒱(W, V) = {0}`, then for all
small `τ ≠ 0` the residual network has functional dimension `P − d_model(d_model − 1)/2 − 1` at
`θ_τ`."

`𝒱(W, V) = {0}` is written as in `eq_zero_of_blockDirRow_gelu_parallel` (Lemma 3.2,
`OneBlock/GeluSphereParallel.lean`): a direction `(ψ_W, ψ_V)` with `𝐃_θ g(n) ψ ∈ ℝ n` at every row
`n` with `n ⬝ n = d` is zero. The note's remark ("Lemma 3.1 uses only the form `h ↦ h + g(N_0(h))`
of the blocks") is followed: the lemma is stated for MLP blocks with any real-analytic `σ` with the
derivative `σ'`, and then for GELU blocks, the note's case.

For `ε = 0` the network of the note is defined at an input when no row of a hidden state vanishes,
and its functional dimension is the largest rank over the finite batches of such inputs. Stated
here: (i) one finite batch `X` of inputs without a zero row such that, for all small `τ ≠ 0`,
`θ_τ ∈ 𝒪_X` and the rank of the Jacobian on `X` at `θ_τ` is `P − d(d−1)/2 − 1` (with the upper
bound on every batch, this is the lemma in the note's sense); (ii) the same value for Lean's
`funDim` of the total network (`rmsRow 0 0 = 0`). The proof's earlier parts are
`exists_co_of_smallWritesLimitNorm_rmsNorm_zero` (Steps 1 and 2, `Residual/SmallWritesRMSZero.lean`)
and `exists_batch_eventually_smallWrites_rmsNorm_zero` ("The rank", on one batch,
`Residual/DepthGeluRMSZero.lean`); the upper bound is `funDim_add_le_residual_rmsNorm_zero`
(`Dimension/UpperBoundResidualRMSNormZero.lean`). Not stated: the converse of Steps 1 and 2 and the
dimension `d(d−1)/2 + 1 + dim 𝒱(W, V)` of the space of flat directions.
-/

namespace Skips

open Matrix Filter Topology

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]
variable {hid : Fin L → Type} [∀ ℓ, Fintype (hid ℓ)]

/-- The reads of all blocks side by side, `W = [W^1 | ⋯ | W^L]`: the reads of the wide block
`g(n) = σ(nW)V` that holds all hidden units. -/
def Params.stackRead {σ : ℝ → ℝ} {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut) : Matrix d (Σ ℓ, hid ℓ) ℝ :=
  Matrix.of fun k p => θ.read p.1 k p.2

/-- The writes of all blocks stacked, `V` with the blocks `V^1, …, V^L`: the writes of the wide
block `g(n) = σ(nW)V`. -/
def Params.stackWrite {σ : ℝ → ℝ} {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.mlp (T := T) (d := d) σ χ hid) dIn dOut) : Matrix (Σ ℓ, hid ℓ) d ℝ :=
  Matrix.of fun p k => θ.write p.1 p.2 k

section helpers

open scoped Matrix.Norms.Elementwise

/-- Helper (copy of `psiLin_tb` of `Residual/DepthGeluRMSZero.lean`): the directions
`(E (Y + c I), 0, 0, −Y D)`, `Y` antisymmetric, as the range of a linear map on the antisymmetric
matrices times `ℝ`. -/
private noncomputable def psiLin_l31 {A : Arch T d L} (θ : Params A dIn dOut) :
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
/-- Helper (copy of `finrank_range_psiLin_le_tb`): the directions `(E (Y + c I), 0, 0, −Y D)` form
a space of dimension at most `d (d − 1)/2 + 1`. -/
private theorem finrank_range_psiLin_le_l31 {A : Arch T d L} (θ : Params A dIn dOut) :
    Module.finrank ℝ (LinearMap.range (psiLin_l31 θ))
      ≤ Fintype.card d * (Fintype.card d - 1) / 2 + 1 := by
  refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
  rw [Module.finrank_prod, finrank_antisymmetric, Module.finrank_self]

omit [DecidableEq d] in
/-- Helper (`fderiv_map_gelu_apply_tb` for any `σ` with the derivative `σ'`): the derivative of
the block's map `M ↦ σ(M)` (entrywise) at `P` along `Q` has the entries `σ'(P_{t j}) Q_{t j}`. -/
private theorem fderiv_map_apply_l31 {σ σ' : ℝ → ℝ} (hσ : ∀ z, HasDerivAt σ (σ' z) z)
    {m n : Type*} [Fintype m] [Fintype n] (P Q : Matrix m n ℝ) (t : m) (j : n) :
    fderiv ℝ (fun M : Matrix m n ℝ => M.map σ) P Q t j = σ' (P t j) * Q t j := by
  have hσd : Differentiable ℝ σ := fun z => (hσ z).differentiableAt
  have hd : Differentiable ℝ (fun M : Matrix m n ℝ => M.map σ) :=
    differentiable_pi.2 fun t => differentiable_pi.2 fun i =>
      hσd.comp (differentiable_pi.1 (differentiable_pi.1 differentiable_id t) i)
  -- the chain rule along the line `τ ↦ P + τ Q`
  have hline : HasDerivAt (fun τ : ℝ => P + τ • Q) Q 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const Q).const_add P
    rw [one_smul] at h
    exact h
  have h0 : P = P + (0 : ℝ) • Q := by rw [zero_smul, add_zero]
  have h1 := (hd P).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline h0
  have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 t) j
  -- the same derivative, entrywise: `τ ↦ σ(P_{t j} + τ Q_{t j})`
  have h3 : HasDerivAt (fun τ : ℝ => σ (P t j + τ * Q t j)) (σ' (P t j) * Q t j) 0 := by
    have hu : HasDerivAt (fun τ : ℝ => P t j + τ * Q t j) (Q t j) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).mul_const (Q t j)).const_add (P t j)
      rw [one_mul] at h
      exact h
    exact (hσ (P t j)).comp_of_eq (0 : ℝ) hu (by rw [zero_mul, add_zero])
  exact h2.unique h3

omit [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper (`blockSum_row_tb` for any `σ`): row `t` of the derivative of the wide block of all
blocks, at the state `N` and along the reads and writes of `η`, is `blockDirRow` of the stacked
reads and writes at `N_t`. -/
private theorem blockSum_row_l31 {σ σ' : ℝ → ℝ} (hσ' : ∀ z, HasDerivAt σ (σ' z) z)
    (θ η : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut)
    (N : Matrix T d ℝ) (t : T) :
    (∑ ℓ, (fderiv ℝ ((Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid).f ℓ) (N * θ.read ℓ)
            (N * η.read ℓ) * θ.write ℓ
          + (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid).f ℓ (N * θ.read ℓ) * η.write ℓ)) t
      = blockDirRow σ σ' (Matrix.of fun k (p : Σ ℓ, hid ℓ) => θ.read p.1 k p.2)
          (Matrix.of fun (p : Σ ℓ, hid ℓ) k => θ.write p.1 p.2 k)
          (Matrix.of fun k (p : Σ ℓ, hid ℓ) => η.read p.1 k p.2)
          (Matrix.of fun (p : Σ ℓ, hid ℓ) k => η.write p.1 p.2 k) (N t) := by
  ext k
  simp only [blockDirRow, Pi.add_apply, vecMul, dotProduct, Fintype.sum_sigma, Matrix.of_apply,
    transpose_apply, Matrix.sum_apply, Matrix.add_apply, Matrix.mul_apply,
    fderiv_map_apply_l31 hσ', Matrix.map_apply]
  rw [Finset.sum_add_distrib, add_comm]

/-- Helper (Lemma 3.1, Steps 1 and 2, with `𝒱(W, V) = {0}`; the adaptation of
`mem_range_psiLin_tb` to any `θ`): the flat directions of `J_0` at `θ` lie in `V₀`. -/
private theorem mem_range_psiLin_l31 [Nonempty T] {σ σ' : ℝ → ℝ}
    (hσ' : ∀ z, HasDerivAt σ (σ' z) z) (hd : 2 ≤ Fintype.card d)
    (θ : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut)
    (hE : θ.E.rank = Fintype.card d) (hD : θ.D.rank = Fintype.card d)
    (hV : ∀ (ψW : Matrix d (Σ ℓ, hid ℓ) ℝ) (ψV : Matrix (Σ ℓ, hid ℓ) d ℝ),
      (∀ n : d → ℝ, n ⬝ᵥ n = Fintype.card d →
        ∃ m : ℝ, blockDirRow σ σ' θ.stackRead θ.stackWrite ψW ψV n = m • n) →
      ψW = 0 ∧ ψV = 0)
    (η : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut)
    (hη : ∀ x : Matrix T dIn ℝ, (∀ t, (x * θ.E) t ≠ 0) → smallWritesLimitNorm _ θ η x = 0) :
    η ∈ LinearMap.range (psiLin_l31 θ) := by
  classical
  -- Lemma 3.1, Steps 1 and 2
  obtain ⟨Y, c, hY, hηE, hηD, hrow⟩ := exists_co_of_smallWritesLimitNorm_rmsNorm_zero
    (A := Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) rfl θ hd hE hD η hη
  -- a left inverse `Ep` of `E`: `Ep E = 1`, as `E` has rank `d`
  obtain ⟨Ep, hEp⟩ := Matrix.vecMul_surjective_iff_exists_left_inverse.1
    (Matrix.vecMul_surjective_iff_rank_eq_card.2 hE)
  -- `𝒱(W, V) = {0}`, applied to the stacked reads and writes of `η`
  have key := hV (Matrix.of fun k (p : Σ ℓ, hid ℓ) => η.read p.1 k p.2)
    (Matrix.of fun (p : Σ ℓ, hid ℓ) k => η.write p.1 p.2 k) ?_
  · -- so the entries of `η` at the reads and the writes vanish, and `η ∈ V₀`
    obtain ⟨hψW, hψV⟩ := key
    have hread : ∀ ℓ, η.read ℓ = 0 := fun ℓ => by
      ext k j
      have h := congrFun (congrFun hψW k) ⟨ℓ, j⟩
      simpa using h
    have hwrite : ∀ ℓ, η.write ℓ = 0 := fun ℓ => by
      ext j k
      have h := congrFun (congrFun hψV ⟨ℓ, j⟩) k
      simpa using h
    refine ⟨(⟨Y, hY⟩, c), Params.ext' ?_ (fun ℓ => (hread ℓ).symm)
      (fun ℓ => (hwrite ℓ).symm) ?_⟩
    · exact hηE.symm
    · exact hηD.symm
  · -- at a row `n` of the sphere: the input `x = (n Ep, …, n Ep)`, every row of `x E` is `n`
    intro n hn
    have hcard : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hn0 : n ≠ 0 := by
      rintro rfl
      rw [zero_dotProduct] at hn
      exact hcard hn.symm
    have hxE : (Matrix.of fun (_ : T) => n) * Ep * θ.E = Matrix.of fun (_ : T) => n := by
      rw [Matrix.mul_assoc, hEp, Matrix.mul_one]
    have hx : ∀ t, ((Matrix.of fun (_ : T) => n) * Ep * θ.E) t ≠ 0 := fun t => by
      rw [hxE]
      exact hn0
    -- `N_0(x E)` has every row `n`, as `n ⬝ n = d`
    have hN : rmsNorm 0 ((Matrix.of fun (_ : T) => n) * Ep * θ.E)
        = Matrix.of fun (_ : T) => n := by
      rw [hxE]
      ext t i
      show rmsRow 0 n i = n i
      simp only [rmsRow, hn, div_self hcard, add_zero, Real.sqrt_one, inv_one, one_smul]
    obtain ⟨m, hm⟩ := hrow _ hx (Classical.arbitrary T)
    rw [hN, blockSum_row_l31 hσ'] at hm
    exact ⟨m, hm⟩

end helpers

/-- **Lemma 3.1 of the note, in its own sense** (MLP blocks with a real-analytic `σ` with the
derivative `σ'`): let `d ≥ 2` and let `E` and `D` have rank `d`. If `𝒱(W, V) = {0}`, there is a
finite batch `X` of inputs without a zero row such that, for all small `τ ≠ 0`, no row of a hidden
state at `θ_τ` vanishes on `X` and the Jacobian on `X` at `θ_τ` has the rank
`P − d (d − 1)/2 − 1`. -/
theorem exists_batch_eventually_jacobianRank_smallWrites_mlp_rmsNorm_zero [Nonempty T]
    {σ σ' : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hσ' : ∀ z, HasDerivAt σ (σ' z) z)
    (hd : 2 ≤ Fintype.card d)
    (θ : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut)
    (hE : θ.E.rank = Fintype.card d) (hD : θ.D.rank = Fintype.card d)
    (hV : ∀ (ψW : Matrix d (Σ ℓ, hid ℓ) ℝ) (ψV : Matrix (Σ ℓ, hid ℓ) d ℝ),
      (∀ n : d → ℝ, n ⬝ᵥ n = Fintype.card d →
        ∃ m : ℝ, blockDirRow σ σ' θ.stackRead θ.stackWrite ψW ψV n = m • n) →
      ψW = 0 ∧ ψV = 0) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i t, X i t ≠ 0) ∧
      ∀ᶠ τ in 𝓝[≠] (0 : ℝ), θ.smallWrites τ ∈ hiddenNonzeroRes σ hid X (Fin.last L) ∧
        jacobianRank (Arch.mlp σ (rmsNorm 0) hid) 1 X (θ.smallWrites τ)
            + (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          = Module.finrank ℝ
              (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- "The rank": a batch `X` on which, for small `τ ≠ 0`, the rank is at least `P − dim V₀`,
  -- as every flat direction of `J_0` lies in `V₀` (Steps 1 and 2 with `𝒱(W, V) = {0}`)
  obtain ⟨n, X, hXE, hev⟩ := exists_batch_eventually_smallWrites_rmsNorm_zero
    (A := Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) rfl
    (fun ℓ => analyticOnNhd_f_mlp hσ ℓ) θ (LinearMap.range (psiLin_l31 θ))
    (fun η hη => mem_range_psiLin_l31 hσ' hd θ hE hD hV η hη)
  refine ⟨n, X, fun i t h => hXE i t ?_, ?_⟩
  · -- a zero row of `x` gives a zero row of `x E`
    rw [Matrix.mul_apply_eq_vecMul, h, Matrix.zero_vecMul]
  filter_upwards [hev] with τ hτ
  obtain ⟨hh, hlow⟩ := hτ
  refine ⟨fun i j _ t => hh i j t, ?_⟩
  -- the upper bound at `θ_τ` (its `E` is that of `θ`), and `dim V₀ ≤ d (d − 1)/2 + 1`
  have h1 := funDim_add_le_residual_rmsNorm_zero
    (A := Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) (θ.smallWrites τ) rfl hE
  have h2 := jacobianRank_le_funDim (S := 1) (θ.smallWrites τ) X
  have h3 := finrank_range_psiLin_le_l31 θ
  generalize Module.finrank ℝ (LinearMap.range (psiLin_l31 θ)) = v at *
  generalize Fintype.card d * (Fintype.card d - 1) / 2 + 1 = c at *
  generalize Module.finrank ℝ
    (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) = P at *
  omega

/-- **Lemma 3.1 of the note, for Lean's `funDim`** (MLP blocks with a real-analytic `σ` with the
derivative `σ'`): let `d ≥ 2` and let `E` and `D` have rank `d`. If `𝒱(W, V) = {0}`, then for all
small `τ ≠ 0` the residual network has `funDim = P − d (d − 1)/2 − 1` at `θ_τ`. -/
theorem eventually_funDim_smallWrites_mlp_rmsNorm_zero [Nonempty T]
    {σ σ' : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) (hσ' : ∀ z, HasDerivAt σ (σ' z) z)
    (hd : 2 ≤ Fintype.card d)
    (θ : Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut)
    (hE : θ.E.rank = Fintype.card d) (hD : θ.D.rank = Fintype.card d)
    (hV : ∀ (ψW : Matrix d (Σ ℓ, hid ℓ) ℝ) (ψV : Matrix (Σ ℓ, hid ℓ) d ℝ),
      (∀ n : d → ℝ, n ⬝ᵥ n = Fintype.card d →
        ∃ m : ℝ, blockDirRow σ σ' θ.stackRead θ.stackWrite ψW ψV n = m • n) →
      ψW = 0 ∧ ψV = 0) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℝ),
      funDim (Arch.mlp σ (rmsNorm 0) hid) 1 (θ.smallWrites τ)
          + (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
        = Module.finrank ℝ
            (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) := by
  have : Nonempty d := Fintype.card_pos_iff.1 (by omega)
  -- the batch of the first form, with the rank `P − d (d − 1)/2 − 1` for small `τ ≠ 0`
  obtain ⟨n, X, -, hev⟩ :=
    exists_batch_eventually_jacobianRank_smallWrites_mlp_rmsNorm_zero hσ hσ' hd θ hE hD hV
  filter_upwards [hev] with τ hτ
  -- `funDim` is at least the rank on `X` and at most `P − d (d − 1)/2 − 1`
  have h1 := funDim_add_le_residual_rmsNorm_zero
    (A := Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) (θ.smallWrites τ) rfl hE
  have h2 := jacobianRank_le_funDim (S := 1) (θ.smallWrites τ) X
  have h3 := hτ.2
  generalize Fintype.card d * (Fintype.card d - 1) / 2 + 1 = c at *
  generalize Module.finrank ℝ
    (Params (Arch.mlp (T := T) (d := d) σ (rmsNorm 0) hid) dIn dOut) = P at *
  omega

/-- **Lemma 3.1 of the note for GELU blocks, in its own sense:** let `d ≥ 2` and let `E` and `D`
have rank `d`. If `𝒱(W, V) = {0}`, there is a finite batch `X` of inputs without a zero row such
that, for all small `τ ≠ 0`, `θ_τ ∈ 𝒪_X` and the Jacobian on `X` at `θ_τ` has the rank
`P − d (d − 1)/2 − 1`. -/
theorem exists_batch_eventually_jacobianRank_smallWrites_gelu_rmsNorm_zero [Nonempty T]
    (hd : 2 ≤ Fintype.card d)
    (θ : Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut)
    (hE : θ.E.rank = Fintype.card d) (hD : θ.D.rank = Fintype.card d)
    (hV : ∀ (ψW : Matrix d (Σ ℓ, hid ℓ) ℝ) (ψV : Matrix (Σ ℓ, hid ℓ) d ℝ),
      (∀ n : d → ℝ, n ⬝ᵥ n = Fintype.card d →
        ∃ m : ℝ, blockDirRow gelu geluDeriv θ.stackRead θ.stackWrite ψW ψV n = m • n) →
      ψW = 0 ∧ ψV = 0) :
    ∃ (n : ℕ) (X : Fin n → Matrix T dIn ℝ), (∀ i t, X i t ≠ 0) ∧
      ∀ᶠ τ in 𝓝[≠] (0 : ℝ), θ.smallWrites τ ∈ hiddenNonzeroRes gelu hid X (Fin.last L) ∧
        jacobianRank (Arch.mlp gelu (rmsNorm 0) hid) 1 X (θ.smallWrites τ)
            + (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
          = Module.finrank ℝ
              (Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut) :=
  exists_batch_eventually_jacobianRank_smallWrites_mlp_rmsNorm_zero analyticOnNhd_gelu
    hasDerivAt_gelu hd θ hE hD hV

/-- **Lemma 3.1 of the note for GELU blocks, for Lean's `funDim`:** let `d ≥ 2` and let `E` and
`D` have rank `d`. If `𝒱(W, V) = {0}`, then for all small `τ ≠ 0` the residual network has
`funDim = P − d (d − 1)/2 − 1` at `θ_τ`. -/
theorem eventually_funDim_smallWrites_gelu_rmsNorm_zero [Nonempty T]
    (hd : 2 ≤ Fintype.card d)
    (θ : Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut)
    (hE : θ.E.rank = Fintype.card d) (hD : θ.D.rank = Fintype.card d)
    (hV : ∀ (ψW : Matrix d (Σ ℓ, hid ℓ) ℝ) (ψV : Matrix (Σ ℓ, hid ℓ) d ℝ),
      (∀ n : d → ℝ, n ⬝ᵥ n = Fintype.card d →
        ∃ m : ℝ, blockDirRow gelu geluDeriv θ.stackRead θ.stackWrite ψW ψV n = m • n) →
      ψW = 0 ∧ ψV = 0) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℝ),
      funDim (Arch.mlp gelu (rmsNorm 0) hid) 1 (θ.smallWrites τ)
          + (Fintype.card d * (Fintype.card d - 1) / 2 + 1)
        = Module.finrank ℝ
            (Params (Arch.mlp (T := T) (d := d) gelu (rmsNorm 0) hid) dIn dOut) :=
  eventually_funDim_smallWrites_mlp_rmsNorm_zero analyticOnNhd_gelu hasDerivAt_gelu hd θ hE hD hV

end Skips
