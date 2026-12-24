import SkipsLean.OrthogonalSkips.Family
import SkipsLean.ResidualZero.Identifiability
import SkipsLean.Residual.LocalIdentifiabilityTransformerPos

/-!
# Networks with orthogonal learned skips are locally identifiable up to their symmetries

The family of `OrthogonalSkips/Family.lean`: pre-RMSNorm networks, `ε ≥ 0`, whose skips `S_ℓ` are
parameters in the orthogonal group. Orthogonal changes of basis `Q_0, …, Q_L`, one per hidden state,
act on the weights by `θ.cob Q Q` and on the skips by `S_ℓ ↦ Q_{ℓ-1}⁻¹ S_ℓ Q_ℓ` (`cobSkip`), which
keeps them orthogonal, and preserve the function (`eval_cob`). For `ε = 0` the writes may also take
one scale `c > 0`, the same at all hidden states.

* `exists_cob_of_eval_eq_orthSkips`, `exists_cob_of_eval_eq_orthSkips_zero`: if the residual network
  with the same function as `(θ, S)` is locally identifiable up to a set of symmetries inside the
  blocks and one change of basis, then `(θ, S)` is locally identifiable in the family up to these
  symmetries and the changes of basis at the `L + 1` hidden states.
* The theorems after them: this holds for the networks of the papers, for all orthogonal skips and
  at almost all weights.

The proof: `(θ, S) ↦ θ.cob Λ Λ`, `Λ_ℓ = S_{ℓ+1} ⋯ S_L`, keeps the function and has values in the
residual networks. If `(θ', S')` near `(θ, S)` has the same function, then
`θ'.cob Λ' Λ' = (τ (θ.cob Λ Λ)).cob Q Q` with one `Q` and a symmetry `τ` inside the blocks, so
`θ' = (τ θ).cob G G` with `G_ℓ = Λ_ℓ Q Λ'_ℓ⁻¹`, and `S' = cobSkip S G`.
-/

namespace Skips

open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.Elementwise

universe u

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {ε : ℝ}

/-! ### From the residual networks to the family -/

/-! #### Helpers: the change of variables `(θ, S) ↦ θ.cob Λ Λ` -/

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- Two changes of basis in a row are the change of basis by the products. -/
private theorem cob_cob_ori {A : Arch T d L} (θ : Params A dIn dOut)
    (G K G' K' : Fin (L + 1) → GL d ℝ) :
    (θ.cob G K).cob G' K' = θ.cob (G * G') (K * K') := by
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
    simp only [Params.cob, Pi.mul_apply, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- The change of basis `1` does not move the weights. -/
private theorem cob_one_ori {A : Arch T d L} (θ : Params A dIn dOut) :
    θ.cob (1 : Fin (L + 1) → GL d ℝ) 1 = θ := by
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
    simp only [Params.cob, Pi.one_apply, inv_one, Units.val_one, Matrix.mul_one, Matrix.one_mul]

/-- The products `Λ_ℓ = S_{ℓ+1} ⋯ S_L` for matrices `S_ℓ` that need not be invertible. -/
private def matProd_ori (S : Fin L → Matrix d d ℝ) : Fin (L + 1) → Matrix d d ℝ :=
  Fin.reverseInduction (motive := fun _ => Matrix d d ℝ) 1 (fun ℓ Λ => S ℓ * Λ)

private theorem matProd_last_ori (S : Fin L → Matrix d d ℝ) : matProd_ori S (Fin.last L) = 1 := by
  simp [matProd_ori]

private theorem matProd_castSucc_ori (S : Fin L → Matrix d d ℝ) (ℓ : Fin L) :
    matProd_ori S ℓ.castSucc = S ℓ * matProd_ori S ℓ.succ := by
  simp [matProd_ori]

/-- For invertible skips these are the products `skipProd`. -/
private theorem matProd_coe_ori (S : Fin L → GL d ℝ) (ℓ : Fin (L + 1)) :
    matProd_ori (fun ℓ => (S ℓ : Matrix d d ℝ)) ℓ = skipProd S ℓ := by
  induction ℓ using Fin.reverseInduction with
  | last => rw [matProd_last_ori, skipProd_last, Units.val_one]
  | cast i ih => rw [matProd_castSucc_ori, skipProd_castSucc, Units.val_mul, ih]

/-- The products depend continuously on the skips. -/
private theorem continuous_matProd_ori (ℓ : Fin (L + 1)) :
    Continuous fun S : Fin L → Matrix d d ℝ => matProd_ori S ℓ := by
  induction ℓ using Fin.reverseInduction with
  | last =>
    simp only [matProd_last_ori]
    exact continuous_const
  | cast i ih =>
    simp only [matProd_castSucc_ori]
    exact (continuous_apply i).matrix_mul ih

/-- A product of orthogonal matrices is orthogonal: so is every `Λ_ℓ`. -/
private theorem skipProd_mem_ori (S : Fin L → GL d ℝ)
    (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) (ℓ : Fin (L + 1)) :
    (skipProd S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ := by
  induction ℓ using Fin.reverseInduction with
  | last =>
    rw [skipProd_last, Units.val_one]
    exact one_mem _
  | cast i ih =>
    rw [skipProd_castSucc, Units.val_mul]
    exact mul_mem (hS i) ih

/-- `(θ, S) ↦ θ.cob Λ Λ` for all matrices `S_ℓ`, with `Λ_ℓᵀ` in the place of `Λ_ℓ⁻¹`. -/
private def toResidual_ori {A : Arch T d L} (p : Params A dIn dOut × (Fin L → Matrix d d ℝ)) :
    Params A dIn dOut where
  E := p.1.E * matProd_ori p.2 0
  read ℓ := (matProd_ori p.2 ℓ.castSucc)ᵀ * p.1.read ℓ
  write ℓ := p.1.write ℓ * matProd_ori p.2 ℓ.succ
  D := (matProd_ori p.2 (Fin.last L))ᵀ * p.1.D

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- On orthogonal skips it is the change of basis `θ.cob Λ Λ`. -/
private theorem toResidual_coe_ori {A : Arch T d L} (θ : Params A dIn dOut) (S : Fin L → GL d ℝ)
    (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) :
    toResidual_ori (θ, fun ℓ => (S ℓ : Matrix d d ℝ)) = θ.cob (skipProd S) (skipProd S) := by
  refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
    simp only [toResidual_ori, Params.cob, matProd_coe_ori,
      coe_inv_of_mem_orthogonalGroup _ (skipProd_mem_ori S hS _)]

omit [Fintype T] in
/-- The change of variables is continuous. -/
private theorem continuous_toResidual_ori {A : Arch T d L} :
    Continuous (toResidual_ori (A := A) (dIn := dIn) (dOut := dOut)) := by
  let e := (Params.linearEquivProd (A := A) (dIn := dIn) (dOut := dOut)).toContinuousLinearEquiv
  -- the components of the weights and the products are continuous in `(θ, S)`
  have hθ : Continuous fun p : Params A dIn dOut × (Fin L → Matrix d d ℝ) => e p.1 :=
    e.continuous.comp continuous_fst
  have hP : ∀ ℓ, Continuous fun p : Params A dIn dOut × (Fin L → Matrix d d ℝ) =>
      matProd_ori p.2 ℓ := fun ℓ => (continuous_matProd_ori ℓ).comp continuous_snd
  have hE : Continuous fun p : Params A dIn dOut × (Fin L → Matrix d d ℝ) => p.1.E := hθ.fst
  have hr : ∀ ℓ, Continuous fun p : Params A dIn dOut × (Fin L → Matrix d d ℝ) => p.1.read ℓ :=
    fun ℓ => (continuous_apply ℓ).comp hθ.snd.fst
  have hw : ∀ ℓ, Continuous fun p : Params A dIn dOut × (Fin L → Matrix d d ℝ) => p.1.write ℓ :=
    fun ℓ => (continuous_apply ℓ).comp hθ.snd.snd.fst
  have hD : Continuous fun p : Params A dIn dOut × (Fin L → Matrix d d ℝ) => p.1.D :=
    hθ.snd.snd.snd
  have h1 := hE.matrix_mul (hP 0)
  have h2 := continuous_pi fun ℓ => (hP (Fin.castSucc ℓ)).matrix_transpose.matrix_mul (hr ℓ)
  have h3 := continuous_pi fun ℓ => (hw ℓ).matrix_mul (hP (Fin.succ ℓ))
  have h4 := (hP (Fin.last L)).matrix_transpose.matrix_mul hD
  exact e.symm.continuous.comp (h1.prodMk (h2.prodMk (h3.prodMk h4)))

/-- The skips after the change of basis by `G_ℓ = Λ_ℓ Q Λ'_ℓ⁻¹`: `G_{ℓ-1}⁻¹ S_ℓ G_ℓ = S'_ℓ`, since
`S_ℓ = Λ_{ℓ-1} Λ_ℓ⁻¹` and `S'_ℓ = Λ'_{ℓ-1} Λ'_ℓ⁻¹`. -/
private theorem cobSkip_ori (S S' : Fin L → GL d ℝ) (Q : GL d ℝ) :
    cobSkip (fun ℓ => (S ℓ : Matrix d d ℝ))
      (fun ℓ => skipProd S ℓ * Q * (skipProd S' ℓ)⁻¹) = fun ℓ => (S' ℓ : Matrix d d ℝ) := by
  funext ℓ
  have h : (skipProd S ℓ.castSucc * Q * (skipProd S' ℓ.castSucc)⁻¹)⁻¹ * S ℓ
      * (skipProd S ℓ.succ * Q * (skipProd S' ℓ.succ)⁻¹) = S' ℓ := by
    rw [skipProd_castSucc, skipProd_castSucc]
    group
  exact congrArg Units.val h

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- The weights: `θ'.cob Λ' Λ' = (η.cob Λ Λ).cob G Q` gives `θ' = η.cob (Λ G Λ'⁻¹) (Λ Q Λ'⁻¹)`. -/
private theorem eq_cob_ori {A : Arch T d L} {θ' η : Params A dIn dOut}
    (Λ Λ' : Fin (L + 1) → GL d ℝ) (G Q : GL d ℝ)
    (h : θ'.cob Λ' Λ' = (η.cob Λ Λ).cob (fun _ => G) (fun _ => Q)) :
    θ' = η.cob (fun ℓ => Λ ℓ * G * (Λ' ℓ)⁻¹) (fun ℓ => Λ ℓ * Q * (Λ' ℓ)⁻¹) := by
  have h1 : (θ'.cob Λ' Λ').cob Λ'⁻¹ Λ'⁻¹ = θ' := by
    rw [cob_cob_ori, mul_inv_cancel, cob_one_ori]
  rw [← h1, h, cob_cob_ori, cob_cob_ori, ← mul_assoc, ← mul_assoc]
  rfl

omit [Fintype T] in
/-- **Nearby skips.** For orthogonal `S'` near `S` and a matrix `M` near `1` the matrices
`Λ_ℓ M Λ'_ℓ⁻¹` are near `1`, and `θ'.cob Λ' Λ'` is near `θ.cob Λ Λ` for `θ'` near `θ`. -/
private theorem exists_nhds_ori {A : Arch T d L} (S : Fin L → GL d ℝ)
    (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) (θ : Params A dIn dOut)
    {V : Set (Matrix d d ℝ)} (hV : V ∈ 𝓝 (1 : Matrix d d ℝ)) :
    ∃ V' ∈ 𝓝 (1 : Matrix d d ℝ), ∀ U₀ ∈ 𝓝 (θ.cob (skipProd S) (skipProd S)),
      ∃ U ∈ 𝓝 (θ, fun ℓ => (S ℓ : Matrix d d ℝ)), ∀ p ∈ U,
        (∀ ℓ, p.2 ℓ ∈ Matrix.orthogonalGroup d ℝ) →
        ∃ S' : Fin L → GL d ℝ, (fun ℓ => (S' ℓ : Matrix d d ℝ)) = p.2 ∧
          (∀ ℓ, (S' ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) ∧
          p.1.cob (skipProd S') (skipProd S') ∈ U₀ ∧
          ∀ G : GL d ℝ, (G : Matrix d d ℝ) ∈ V' → ∀ ℓ,
            ((skipProd S ℓ * G * (skipProd S' ℓ)⁻¹ : GL d ℝ) : Matrix d d ℝ) ∈ V := by
  -- `(M, S') ↦ Λ_ℓ M Λ'_ℓᵀ` is continuous, with the value `1` at `(1, S)`
  have hF : ∀ ℓ : Fin (L + 1), ∀ᶠ q : Matrix d d ℝ × (Fin L → Matrix d d ℝ) in
      𝓝 (1, fun ℓ => (S ℓ : Matrix d d ℝ)),
      (skipProd S ℓ : Matrix d d ℝ) * q.1 * (matProd_ori q.2 ℓ)ᵀ ∈ V := by
    intro ℓ
    have hc : Continuous fun q : Matrix d d ℝ × (Fin L → Matrix d d ℝ) =>
        (skipProd S ℓ : Matrix d d ℝ) * q.1 * (matProd_ori q.2 ℓ)ᵀ :=
      (continuous_const.matrix_mul continuous_fst).matrix_mul
        ((continuous_matProd_ori ℓ).comp continuous_snd).matrix_transpose
    refine hc.continuousAt.eventually_mem ?_
    rw [matProd_coe_ori, Matrix.mul_one,
      (Matrix.mem_orthogonalGroup_iff d ℝ).mp (skipProd_mem_ori S hS ℓ)]
    exact hV
  obtain ⟨V', hV', U₁, hU₁, hVU⟩ := mem_nhds_prod_iff.1 (eventually_all.2 hF)
  refine ⟨V', hV', fun U₀ hU₀ => ⟨toResidual_ori ⁻¹' U₀ ∩ Prod.snd ⁻¹' U₁, ?_, ?_⟩⟩
  · refine inter_mem (continuous_toResidual_ori.continuousAt.preimage_mem_nhds ?_)
      (continuous_snd.continuousAt.preimage_mem_nhds hU₁)
    rw [toResidual_coe_ori θ S hS]
    exact hU₀
  · rintro ⟨θ', S₁⟩ ⟨h1, h2⟩ hO
    -- the orthogonal matrices `S'_ℓ` as invertible matrices
    let S' : Fin L → GL d ℝ := fun ℓ => ⟨S₁ ℓ, (S₁ ℓ)ᵀ,
      (Matrix.mem_orthogonalGroup_iff d ℝ).mp (hO ℓ),
      (Matrix.mem_orthogonalGroup_iff' d ℝ).mp (hO ℓ)⟩
    have hS' : ∀ ℓ, (S' ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ := hO
    refine ⟨S', rfl, hS', ?_, fun G hG ℓ => ?_⟩
    · rw [← toResidual_coe_ori θ' S' hS']
      exact h1
    · have h := hVU (Set.mk_mem_prod hG h2) ℓ
      have he : matProd_ori S₁ ℓ = skipProd S' ℓ := matProd_coe_ori S' ℓ
      rw [Units.val_mul, Units.val_mul,
        coe_inv_of_mem_orthogonalGroup _ (skipProd_mem_ori S' hS' ℓ), ← he]
      exact h

/-- `Λ_ℓ Q Λ'_ℓ⁻¹` is orthogonal. -/
private theorem mem_orthogonal_ori (S S' : Fin L → GL d ℝ)
    (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ)
    (hS' : ∀ ℓ, (S' ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) {Q : GL d ℝ}
    (hQ : (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) (ℓ : Fin (L + 1)) :
    ((skipProd S ℓ * Q * (skipProd S' ℓ)⁻¹ : GL d ℝ) : Matrix d d ℝ)
      ∈ Matrix.orthogonalGroup d ℝ := by
  rw [Units.val_mul, Units.val_mul]
  refine mul_mem (mul_mem (skipProd_mem_ori S hS ℓ) hQ) ?_
  rw [coe_inv_of_mem_orthogonalGroup _ (skipProd_mem_ori S' hS' ℓ),
    Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  exact (Matrix.mem_orthogonalGroup_iff' d ℝ).mp (skipProd_mem_ori S' hS' ℓ)

/-- **From the residual networks to the family.** `τ i`, `i ∈ ι`, are symmetries inside the blocks,
which commute with the changes of basis, and `𝒲` is a set of them. If near `θ.cob Λ Λ` all
weights `η'` of the residual network with the same function are `τ i (θ.cob Λ Λ)`, `i ∈ 𝒲`,
after one orthogonal change of basis near the identity, then near `(θ, S)` every `(θ', S')` with
`S'` orthogonal and with the same function is `(τ i θ, S)`, `i ∈ 𝒲`, after orthogonal changes of
basis `Q_ℓ` near the identity. -/
theorem exists_cob_of_eval_eq_orthSkips {A : Arch T d L} (hA : A.χ = rmsNorm ε)
    (S : Fin L → GL d ℝ) (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ)
    (θ : Params A dIn dOut) {ι : Type*} (τ : ι → Params A dIn dOut → Params A dIn dOut)
    (hτ : ∀ i η (G K : Fin (L + 1) → GL d ℝ), (τ i η).cob G K = τ i (η.cob G K)) (𝒲 : Set ι)
    (h : ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∃ U ∈ 𝓝 (θ.cob (skipProd S) (skipProd S)), ∀ η' ∈ U,
      (∀ x : Matrix T dIn ℝ, eval A 1 η' x
        = eval A 1 (θ.cob (skipProd S) (skipProd S)) x) →
      ∃ Q : GL d ℝ, ∃ i ∈ 𝒲,
        (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V ∧
        η' = (τ i (θ.cob (skipProd S) (skipProd S))).cob (fun _ => Q) (fun _ => Q)) :
    ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∃ U ∈ 𝓝 (θ, fun ℓ => (S ℓ : Matrix d d ℝ)), ∀ p ∈ U,
      (∀ ℓ, p.2 ℓ ∈ Matrix.orthogonalGroup d ℝ) →
      (∀ x : Matrix T dIn ℝ, eval A p.2 p.1 x
        = eval A (fun ℓ => S ℓ) θ x) →
      ∃ Q : Fin (L + 1) → GL d ℝ, ∃ i ∈ 𝒲,
        (∀ ℓ, (Q ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q ℓ : Matrix d d ℝ) ∈ V) ∧
        p.1 = (τ i θ).cob Q Q ∧ p.2 = cobSkip (fun ℓ => S ℓ) Q := by
  intro V hV
  obtain ⟨V', hV', hU⟩ := exists_nhds_ori S hS θ hV
  obtain ⟨U₀, hU₀, hid₀⟩ := h V' hV'
  obtain ⟨U, hUn, hU⟩ := hU U₀ hU₀
  refine ⟨U, hUn, fun p hp hO hfun => ?_⟩
  obtain ⟨S', hS'p, hS', hmem, hV''⟩ := hU p hp hO
  -- the residual networks `θ'.cob Λ' Λ'` and `θ.cob Λ Λ` have the same function
  obtain ⟨Q, i, hi, hQ, hQV, hη⟩ := hid₀ _ hmem fun x => by
    rw [← eval_learned_eq_residual_rmsNorm p.1 x ε hA S' hS',
      ← eval_learned_eq_residual_rmsNorm θ x ε hA S hS, hS'p]
    exact hfun x
  -- so `θ' = (τ θ).cob G G` with `G_ℓ = Λ_ℓ Q Λ'_ℓ⁻¹`
  rw [← hτ] at hη
  exact ⟨fun ℓ => skipProd S ℓ * Q * (skipProd S' ℓ)⁻¹, i, hi,
    fun ℓ => ⟨mem_orthogonal_ori S S' hS hS' hQ ℓ, hV'' Q hQV ℓ⟩,
    eq_cob_ori _ _ Q Q hη, by rw [cobSkip_ori, hS'p]⟩

omit [Fintype T] [Fintype dOut] in
/-- The network `(θ, S)` with orthogonal skips and the residual network `θ.cob Λ Λ` are defined at
the same inputs: their hidden states are `h_ℓ` and `h_ℓ Λ_ℓ`. -/
private theorem inputsDefined_ori {A : Arch T d L} (hA : A.χ = rmsNorm ε) (S : Fin L → GL d ℝ)
    (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) (θ : Params A dIn dOut) :
    inputsDefined A 1 (θ.cob (skipProd S) (skipProd S))
      = inputsDefined A (fun ℓ => (S ℓ : Matrix d d ℝ)) θ := by
  have hχ : ∀ ℓ (h : Matrix T d ℝ), A.χ (h * (skipProd S ℓ : Matrix d d ℝ))
      = A.χ h * (skipProd S ℓ : Matrix d d ℝ) := by
    intro ℓ h
    rw [hA]
    exact rmsNorm_mul_orthogonal ε (skipProd_mem_ori S hS ℓ) h
  have hskip : cobSkip (fun ℓ => (S ℓ : Matrix d d ℝ)) (skipProd S) = 1 := by
    funext ℓ
    simp only [cobSkip, Pi.one_apply]
    rw [mul_assoc, ← Units.val_mul, ← skipProd_castSucc, Units.inv_mul]
  ext x
  refine forall_congr' fun j => forall_congr' fun t => not_congr ?_
  -- the row `t` of `h_j Λ_j` is `(h_j)_t Λ_j`, and `Λ_j` is invertible
  have hh := hidden_cob (fun ℓ => (S ℓ : Matrix d d ℝ)) θ (skipProd S) (skipProd S) x hχ j
  rw [hskip] at hh
  rw [hh, Matrix.mul_apply_eq_vecMul]
  constructor
  · intro h0
    have h1 := congrArg (fun v => v ᵥ* (↑(skipProd S j)⁻¹ : Matrix d d ℝ)) h0
    simpa only [Matrix.vecMul_vecMul, Units.mul_inv, Matrix.vecMul_one, Matrix.zero_vecMul]
      using h1
  · intro h0
    rw [h0, Matrix.zero_vecMul]

/-- **From the residual networks to the family, `ε = 0`.** `τ i`, `i ∈ ι`, are symmetries inside the
blocks, which commute with the changes of basis, and `𝒲` is a set of them. If near `θ.cob Λ Λ`
all weights `η'` of the residual network with the same function are `τ i (θ.cob Λ Λ)`, `i ∈ 𝒲`,
after one change of basis `G = c Q` near the identity, then near `(θ, S)` every `(θ', S')` with
`S'` orthogonal and with the same function is `(τ i θ, S)`, `i ∈ 𝒲`, after changes of basis
`G_ℓ = c Q_ℓ` near the identity, with one scale `c`. -/
theorem exists_cob_of_eval_eq_orthSkips_zero {A : Arch T d L} (hA : A.χ = rmsNorm 0)
    (S : Fin L → GL d ℝ) (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ)
    (θ : Params A dIn dOut) {ι : Type*} (τ : ι → Params A dIn dOut → Params A dIn dOut)
    (hτ : ∀ i η (G K : Fin (L + 1) → GL d ℝ), (τ i η).cob G K = τ i (η.cob G K)) (𝒲 : Set ι)
    (h : ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∃ U ∈ 𝓝 (θ.cob (skipProd S) (skipProd S)), ∀ η' ∈ U,
      (∀ x ∈ inputsDefined A 1 (θ.cob (skipProd S) (skipProd S)), x ∈ inputsDefined A 1 η' →
        eval A 1 η' x = eval A 1 (θ.cob (skipProd S) (skipProd S)) x) →
      ∃ (c : ℝ) (G Q : GL d ℝ), ∃ i ∈ 𝒲, 0 < c ∧
        (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧
        (G : Matrix d d ℝ) = c • (Q : Matrix d d ℝ) ∧
        (G : Matrix d d ℝ) ∈ V ∧ (Q : Matrix d d ℝ) ∈ V ∧
        η' = (τ i (θ.cob (skipProd S) (skipProd S))).cob (fun _ => G) (fun _ => Q)) :
    ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∃ U ∈ 𝓝 (θ, fun ℓ => (S ℓ : Matrix d d ℝ)), ∀ p ∈ U,
      (∀ ℓ, p.2 ℓ ∈ Matrix.orthogonalGroup d ℝ) →
      (∀ x ∈ inputsDefined A (fun ℓ => S ℓ) θ, x ∈ inputsDefined A p.2 p.1 →
        eval A p.2 p.1 x = eval A (fun ℓ => S ℓ) θ x) →
      ∃ (c : ℝ) (G Q : Fin (L + 1) → GL d ℝ), ∃ i ∈ 𝒲, 0 < c ∧
        (∀ ℓ, (Q ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧
          (G ℓ : Matrix d d ℝ) = c • (Q ℓ : Matrix d d ℝ) ∧
          (G ℓ : Matrix d d ℝ) ∈ V ∧ (Q ℓ : Matrix d d ℝ) ∈ V) ∧
        p.1 = (τ i θ).cob G Q ∧ p.2 = cobSkip (fun ℓ => S ℓ) Q := by
  intro V hV
  obtain ⟨V', hV', hU⟩ := exists_nhds_ori S hS θ hV
  obtain ⟨U₀, hU₀, hid₀⟩ := h V' hV'
  obtain ⟨U, hUn, hU⟩ := hU U₀ hU₀
  refine ⟨U, hUn, fun p hp hO hfun => ?_⟩
  obtain ⟨S', hS'p, hS', hmem, hV''⟩ := hU p hp hO
  -- the residual networks `θ'.cob Λ' Λ'` and `θ.cob Λ Λ` are defined at the inputs at which
  -- `(θ', S')` and `(θ, S)` are defined, and have the same outputs there
  obtain ⟨c, G, Q, i, hi, hc, hQ, hGQ, hGV, hQV, hη⟩ := hid₀ _ hmem fun x hx hx' => by
    rw [inputsDefined_ori hA S hS] at hx
    rw [inputsDefined_ori hA S' hS', hS'p] at hx'
    rw [← eval_learned_eq_residual_rmsNorm p.1 x 0 hA S' hS',
      ← eval_learned_eq_residual_rmsNorm θ x 0 hA S hS, hS'p]
    exact hfun x hx hx'
  -- so `θ' = (τ θ).cob (Λ G Λ'⁻¹) (Λ Q Λ'⁻¹)`
  rw [← hτ] at hη
  refine ⟨c, fun ℓ => skipProd S ℓ * G * (skipProd S' ℓ)⁻¹,
    fun ℓ => skipProd S ℓ * Q * (skipProd S' ℓ)⁻¹, i, hi, hc,
    fun ℓ => ⟨mem_orthogonal_ori S S' hS hS' hQ ℓ, ?_, hV'' G hGV ℓ, hV'' Q hQV ℓ⟩,
    eq_cob_ori _ _ G Q hη, by rw [cobSkip_ori, hS'p]⟩
  -- `Λ (c Q) Λ'⁻¹ = c (Λ Q Λ'⁻¹)`
  simp only [Units.val_mul, hGQ, Matrix.mul_smul, Matrix.smul_mul]

/-! ### The networks of the papers, `ε > 0` -/

variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {σ : ℝ → ℝ}

/-! #### Helpers: the symmetries inside the blocks commute with the changes of basis -/

omit [Fintype T] in
/-- What holds at almost all weights holds after a fixed change of basis at almost all weights:
the change of basis is a linear equivalence, which keeps the null sets. -/
private theorem ae_cob_ori {A : Arch T d L} (μ : Measure (Params A dIn dOut)) [μ.IsAddHaarMeasure]
    (G K : Fin (L + 1) → GL d ℝ) {P : Params A dIn dOut → Prop} (h : ∀ᵐ η ∂μ, P η) :
    ∀ᵐ θ ∂μ, P (θ.cob G K) := by
  let e : Params A dIn dOut ≃L[ℝ] Params A dIn dOut := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun θ => θ.cob G K
      invFun := fun θ => θ.cob G⁻¹ K⁻¹
      map_add' := fun θ η => by
        refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
          simp only [Params.cob, Params.add_E, Params.add_read, Params.add_write, Params.add_D,
            Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c θ => by
        refine Params.ext' ?_ (fun ℓ => ?_) (fun ℓ => ?_) ?_ <;>
          simp only [Params.cob, Params.smul_E, Params.smul_read, Params.smul_write,
            Params.smul_D, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
      left_inv := fun θ => by
        show (θ.cob G K).cob G⁻¹ K⁻¹ = θ
        rw [cob_cob_ori, mul_inv_cancel, mul_inv_cancel, cob_one_ori]
      right_inv := fun θ => by
        show (θ.cob G⁻¹ K⁻¹).cob G K = θ
        rw [cob_cob_ori, inv_mul_cancel, inv_mul_cancel, cob_one_ori] }
  have hac : μ.map e ≪ μ := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  exact ae_of_ae_map e.continuous.measurable.aemeasurable (hac.ae_le h)

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- The change of basis of the hidden states acts part by part. -/
private theorem sumOf_cob_ori {A B : Arch T d L} (a : Params A dIn dOut) (b : Params B dIn dOut)
    (G K : Fin (L + 1) → GL d ℝ) :
    (Params.sumOf a b).cob G K = Params.sumOf (a.cob G K) (b.cob G K) := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl
  · ext k p
    rcases p with j | j <;> rfl
  · ext p k
    rcases p with i | i <;> rfl

omit [Fintype dIn] [Fintype dOut] in
/-- The changes of basis between queries and keys commute with those of the hidden states. -/
private theorem headsQK_cob_ori {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (Kq : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (G K : Fin (L + 1) → GL d ℝ) :
    (θ.headsQK Kq).cob G K = (θ.cob G K).headsQK Kq := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => rfl) rfl
  ext a ⟨i, k | k | k⟩
  · simp only [Params.cob, Params.headsQK, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · simp only [Params.cob, Params.headsQK, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  · rfl

omit [Fintype dIn] [Fintype dOut] in
/-- The changes of basis between values and outputs commute with those of the hidden states. -/
private theorem headsVO_cob_ori {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (G K : Fin (L + 1) → GL d ℝ) :
    (θ.headsVO Kv).cob G K = (θ.cob G K).headsVO Kv := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl
  · ext a ⟨i, k | k | k⟩
    · rfl
    · rfl
    · simp only [Params.cob, Params.headsVO, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum,
        Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
  · ext ⟨i, k⟩ a
    simp only [Params.cob, Params.headsVO, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm

omit [Fintype T] [Fintype dIn] [Fintype dOut] in
/-- The rescalings of the gated units commute with the changes of basis of the hidden states. -/
private theorem rescale_cob_ori {χ : Matrix T d ℝ → Matrix T d ℝ}
    (θ : Params (Arch.gated (T := T) (d := d) σ χ hid) dIn dOut) (a : ∀ ℓ, hid ℓ → ℝ)
    (G K : Fin (L + 1) → GL d ℝ) : (θ.rescale a).cob G K = (θ.cob G K).rescale a := by
  refine Params.ext' rfl (fun ℓ => ?_) (fun ℓ => ?_) rfl
  · ext k (i | i)
    · rfl
    · simp only [Params.cob, Params.rescale, Matrix.mul_apply, Matrix.of_apply, Sum.elim_inr,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  · ext i k
    simp only [Params.cob, Params.rescale, Matrix.mul_apply, Matrix.of_apply, Finset.mul_sum,
      mul_assoc]

omit [Fintype dIn] [Fintype dOut] [∀ ℓ, DecidableEq (dh ℓ)] in
/-- The parameters with a position kernel and a position bias are the same matrices, so the change
of basis of the hidden states is the same. -/
private theorem toPos_cob_ori {χ : Matrix T d ℝ → Matrix T d ℝ}
    (K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ) (b : ∀ ℓ, H ℓ → T → T → ℝ)
    (θ : Params (Arch.attention (T := T) (d := d) sees χ H dh) dIn dOut)
    (G K' : Fin (L + 1) → GL d ℝ) : (θ.toPos K b).cob G K' = (θ.cob G K').toPos K b := rfl

/-- **Orthogonal learned skips, attention blocks and tanh or GELU blocks, pre-RMSNorm with
`ε > 0`:** for all orthogonal skips `S` and almost all weights `θ`, all `(θ', S')` near `(θ, S)`
with `S'` orthogonal and with the same function come from `(θ, S)` by the changes of basis
inside the heads, and by orthogonal changes of basis `Q_ℓ` at the hidden states, all near the
identity. -/
theorem ae_exists_cob_of_eval_eq_orthSkips_attentionMlp (hε : 0 < ε) (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁)
    (S : Fin L → GL d ℝ) (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∃ U ∈ 𝓝 (θ, fun ℓ => (S ℓ : Matrix d d ℝ)), ∀ p ∈ U,
      (∀ ℓ, p.2 ℓ ∈ Matrix.orthogonalGroup d ℝ) →
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) p.2 p.1 x
          = eval (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) (fun ℓ => S ℓ) θ x) →
        ∃ (Q : Fin (L + 1) → GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ),
          (∀ ℓ, (Q ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q ℓ : Matrix d d ℝ) ∈ V)
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ p.1 = (Params.sumOf
                ((θ.sumFst.headsQK Kq).headsVO Kv)
                θ.sumSnd).cob Q Q
            ∧ p.2 = cobSkip (fun ℓ => S ℓ) Q := by
  -- the residual networks
  have hres : ∀ᵐ η ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ),
      ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∃ U ∈ 𝓝 η, ∀ η' ∈ U,
      (∀ x : Matrix T dIn ℝ, eval (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 1 η' x
        = eval (Arch.attentionMlp sees σ (rmsNorm ε) H dh hid) 1 η x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ η' = (Params.sumOf
                ((η.sumFst.headsQK Kq).headsVO Kv)
                η.sumSnd).cob (fun _ => Q) (fun _ => Q) := by
    rcases hσ with rfl | rfl
    · exact ae_exists_cob_heads_of_eval_eq_attention_tanh_residual_rmsNorm hε μ hd hdIn
        hdOut hdh hdh0 t₁ t₂ h12 htt hs
    · exact ae_exists_cob_heads_of_eval_eq_attention_gelu_residual_rmsNorm hε μ hd hdIn
        hdOut hdh hdh0 t₁ t₂ h12 htt hs
  -- they give the family at `θ` from the residual network at `θ.cob Λ Λ`
  filter_upwards [ae_cob_ori μ (skipProd S) (skipProd S) hres] with θ hθ V hV W hW
  obtain ⟨U, hU, h⟩ := exists_cob_of_eval_eq_orthSkips rfl S hS θ
    (ι := (∀ ℓ, H ℓ → GL (dh ℓ) ℝ) × (∀ ℓ, H ℓ → GL (dh ℓ) ℝ))
    (fun i η => Params.sumOf
      ((η.sumFst.headsQK i.1).headsVO i.2)
      η.sumSnd)
    (fun i η G K' => by
      rw [sumOf_cob_ori, headsVO_cob_ori, headsQK_cob_ori]
      rfl)
    {i | (fun ℓ j => (i.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W ∧
      (fun ℓ j => (i.2 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W}
    (fun V hV => by
      obtain ⟨U, hU, h⟩ := hθ V hV W hW
      refine ⟨U, hU, fun η' hη' hf => ?_⟩
      obtain ⟨Q, Kq, Kv, hQ, hQV, h1, h2, he⟩ := h η' hη' hf
      exact ⟨Q, ⟨Kq, Kv⟩, ⟨h1, h2⟩, hQ, hQV, he⟩) V hV
  refine ⟨U, hU, fun p hp hO hf => ?_⟩
  obtain ⟨Q, ⟨Kq, Kv⟩, ⟨h1, h2⟩, hQ, he, he'⟩ := h p hp hO hf
  exact ⟨Q, Kq, Kv, hQ, h1, h2, he, he'⟩

/-- **Orthogonal learned skips, attention blocks and SwiGLU or GeGLU blocks, pre-RMSNorm with
`ε > 0`:** for all orthogonal skips `S` and almost all weights `θ`, all `(θ', S')` near `(θ, S)`
with `S'` orthogonal and with the same function come from `(θ, S)` by the changes of basis
inside the heads and the rescalings of the gated units, and by orthogonal changes of basis `Q_ℓ`
at the hidden states, all near the identity. -/
theorem ae_exists_cob_of_eval_eq_orthSkips_attentionGated (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁)
    (S : Fin L → GL d ℝ) (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 (θ, fun ℓ => (S ℓ : Matrix d d ℝ)), ∀ p ∈ U,
      (∀ ℓ, p.2 ℓ ∈ Matrix.orthogonalGroup d ℝ) →
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) p.2 p.1 x
          = eval (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) (fun ℓ => S ℓ) θ x) →
        ∃ (Q : Fin (L + 1) → GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (a : ∀ ℓ, hid ℓ → ℝ),
          (∀ ℓ, (Q ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q ℓ : Matrix d d ℝ) ∈ V)
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ a ∈ Wc ∧ (∀ ℓ i, 0 < a ℓ i)
            ∧ p.1 = (Params.sumOf
                ((θ.sumFst.headsQK Kq).headsVO Kv)
                (θ.sumSnd.rescale a)).cob Q Q
            ∧ p.2 = cobSkip (fun ℓ => S ℓ) Q := by
  -- the residual networks
  have hres : ∀ᵐ η ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ),
      ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ), ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 η, ∀ η' ∈ U,
      (∀ x : Matrix T dIn ℝ, eval (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 1 η' x
        = eval (Arch.attentionGated sees σ (rmsNorm ε) H dh hid) 1 η x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (a : ∀ ℓ, hid ℓ → ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ a ∈ Wc ∧ (∀ ℓ i, 0 < a ℓ i)
            ∧ η' = (Params.sumOf
                ((η.sumFst.headsQK Kq).headsVO Kv)
                (η.sumSnd.rescale a)).cob (fun _ => Q) (fun _ => Q) := by
    rcases hσ with rfl | rfl
    · exact ae_exists_cob_heads_of_eval_eq_attention_swiglu_residual_rmsNorm hε μ hd hdIn
        hdOut hdh hdh0 t₁ t₂ h12 htt hs
    · exact ae_exists_cob_heads_of_eval_eq_attention_geglu_residual_rmsNorm hε μ hd hdIn
        hdOut hdh hdh0 t₁ t₂ h12 htt hs
  -- they give the family at `θ` from the residual network at `θ.cob Λ Λ`
  filter_upwards [ae_cob_ori μ (skipProd S) (skipProd S) hres] with θ hθ V hV W hW Wc hWc
  obtain ⟨U, hU, h⟩ := exists_cob_of_eval_eq_orthSkips rfl S hS θ
    (ι := (∀ ℓ, H ℓ → GL (dh ℓ) ℝ) × (∀ ℓ, H ℓ → GL (dh ℓ) ℝ) × (∀ ℓ, hid ℓ → ℝ))
    (fun i η => Params.sumOf
      ((η.sumFst.headsQK i.1).headsVO i.2.1)
      (η.sumSnd.rescale i.2.2))
    (fun i η G K' => by
      rw [sumOf_cob_ori, headsVO_cob_ori, headsQK_cob_ori, rescale_cob_ori]
      rfl)
    {i | (fun ℓ j => (i.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W ∧
      (fun ℓ j => (i.2.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W ∧
      i.2.2 ∈ Wc ∧
      (∀ ℓ j, 0 < i.2.2 ℓ j)}
    (fun V hV => by
      obtain ⟨U, hU, h⟩ := hθ V hV W hW Wc hWc
      refine ⟨U, hU, fun η' hη' hf => ?_⟩
      obtain ⟨Q, Kq, Kv, a, hQ, hQV, h1, h2, h3, h4, he⟩ := h η' hη' hf
      exact ⟨Q, ⟨Kq, Kv, a⟩, ⟨h1, h2, h3, h4⟩, hQ, hQV, he⟩) V hV
  refine ⟨U, hU, fun p hp hO hf => ?_⟩
  obtain ⟨Q, ⟨Kq, Kv, a⟩, ⟨h1, h2, h3, h4⟩, hQ, he, he'⟩ := h p hp hO hf
  exact ⟨Q, Kq, Kv, a, hQ, h1, h2, h3, h4, he, he'⟩

section Position

variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
  {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ}

/-- **Orthogonal learned skips, attention blocks with a position kernel and a position bias, as
rotary embeddings, and tanh or GELU blocks, pre-RMSNorm with `ε > 0`:** for all orthogonal skips
`S` and almost all weights `θ`, all `(θ', S')` near `(θ, S)` with `S'` orthogonal and with the
same function come from `(θ, S)` by the changes of basis inside the heads, and by orthogonal
changes of basis `Q_ℓ` at the hidden states, all near the identity. -/
theorem ae_exists_cob_of_eval_eq_orthSkips_attentionPosMlp (hε : 0 < ε)
  (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    {t s₁ s₂ : T} (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂)
    (S : Fin L → GL d ℝ) (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∃ U ∈ 𝓝 (θ, fun ℓ => (S ℓ : Matrix d d ℝ)), ∀ p ∈ U,
      (∀ ℓ, p.2 ℓ ∈ Matrix.orthogonalGroup d ℝ) →
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) p.2 p.1 x
          = eval (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) (fun ℓ => S ℓ) θ x) →
        ∃ (Q : Fin (L + 1) → GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ),
          (∀ ℓ, (Q ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q ℓ : Matrix d d ℝ) ∈ V)
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ p.1 = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                θ.sumSnd).cob Q Q
            ∧ p.2 = cobSkip (fun ℓ => S ℓ) Q := by
  classical
  -- the residual networks
  have hres : ∀ᵐ η ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ),
      ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∃ U ∈ 𝓝 η, ∀ η' ∈ U,
      (∀ x : Matrix T dIn ℝ, eval (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 1 η' x
        = eval (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 1 η x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ η' = (Params.sumOf
                (((η.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                η.sumSnd).cob (fun _ => Q) (fun _ => Q) := by
    rcases hσ with rfl | rfl
    · exact ae_exists_cob_heads_of_eval_eq_attentionPos_tanh_residual_rmsNorm K b hε μ hd hdIn
        hdOut hdh hdh0 t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂
        hK.comm
    · exact ae_exists_cob_heads_of_eval_eq_attentionPos_gelu_residual_rmsNorm K b hε μ hd hdIn
        hdOut hdh hdh0 t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂
        hK.comm
  -- they give the family at `θ` from the residual network at `θ.cob Λ Λ`
  filter_upwards [ae_cob_ori μ (skipProd S) (skipProd S) hres] with θ hθ V hV W hW
  obtain ⟨U, hU, h⟩ := exists_cob_of_eval_eq_orthSkips rfl S hS θ
    (ι := (∀ ℓ, H ℓ → GL (dh ℓ) ℝ) × (∀ ℓ, H ℓ → GL (dh ℓ) ℝ))
    (fun i η => Params.sumOf
      (((η.sumFst.ofPos.headsQK i.1).headsVO i.2).toPos K b)
      η.sumSnd)
    (fun i η G K' => by
      rw [sumOf_cob_ori, toPos_cob_ori, headsVO_cob_ori, headsQK_cob_ori]
      rfl)
    {i | (fun ℓ j => (i.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W ∧
      (fun ℓ j => (i.2 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W ∧
      (∀ ℓ j, (i.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
        = R ℓ * (i.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ))}
    (fun V hV => by
      obtain ⟨U, hU, h⟩ := hθ V hV W hW
      refine ⟨U, hU, fun η' hη' hf => ?_⟩
      obtain ⟨Q, Kq, Kv, hQ, hQV, h1, h2, h5, he⟩ := h η' hη' hf
      exact ⟨Q, ⟨Kq, Kv⟩, ⟨h1, h2, h5⟩, hQ, hQV, he⟩) V hV
  refine ⟨U, hU, fun p hp hO hf => ?_⟩
  obtain ⟨Q, ⟨Kq, Kv⟩, ⟨h1, h2, h5⟩, hQ, he, he'⟩ := h p hp hO hf
  exact ⟨Q, Kq, Kv, hQ, h1, h2, h5, he, he'⟩

/-- **Orthogonal learned skips, attention blocks with a position kernel and a position bias, as
rotary embeddings, and SwiGLU or GeGLU blocks, pre-RMSNorm with `ε > 0`:** for all orthogonal
skips `S` and almost all weights `θ`, all `(θ', S')` near `(θ, S)` with `S'` orthogonal and with
the same function come from `(θ, S)` by the changes of basis inside the heads and the rescalings
of the gated units, and by orthogonal changes of basis `Q_ℓ` at the hidden states, all near the
identity. -/
theorem ae_exists_cob_of_eval_eq_orthSkips_attentionPosGated (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    (hdh0 : ∀ ℓ, 0 < Fintype.card (dh ℓ))
    {t s₁ s₂ : T} (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂)
    (S : Fin L → GL d ℝ) (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 (θ, fun ℓ => (S ℓ : Matrix d d ℝ)), ∀ p ∈ U,
      (∀ ℓ, p.2 ℓ ∈ Matrix.orthogonalGroup d ℝ) →
      (∀ x : Matrix T dIn ℝ,
        eval (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) p.2 p.1 x
          = eval (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) (fun ℓ => S ℓ) θ x) →
        ∃ (Q : Fin (L + 1) → GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (a : ∀ ℓ, hid ℓ → ℝ),
          (∀ ℓ, (Q ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q ℓ : Matrix d d ℝ) ∈ V)
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ a ∈ Wc ∧ (∀ ℓ i, 0 < a ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ p.1 = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale a)).cob Q Q
            ∧ p.2 = cobSkip (fun ℓ => S ℓ) Q := by
  classical
  -- the residual networks
  have hres : ∀ᵐ η ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ),
      ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ), ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 η, ∀ η' ∈ U,
      (∀ x : Matrix T dIn ℝ, eval (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 η' x
        = eval (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 η x) →
        ∃ (Q : GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (a : ∀ ℓ, hid ℓ → ℝ),
          (Q : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧ (Q : Matrix d d ℝ) ∈ V
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ a ∈ Wc ∧ (∀ ℓ i, 0 < a ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ η' = (Params.sumOf
                (((η.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (η.sumSnd.rescale a)).cob (fun _ => Q) (fun _ => Q) := by
    rcases hσ with rfl | rfl
    · exact ae_exists_cob_heads_of_eval_eq_attentionPos_swiglu_residual_rmsNorm K b hε μ hd hdIn
        hdOut hdh hdh0 t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂
        hK.comm
    · exact ae_exists_cob_heads_of_eval_eq_attentionPos_geglu_residual_rmsNorm K b hε μ hd hdIn
        hdOut hdh hdh0 t s₁ s₂ hK.ne₁ hK.ne₂ htt hK.sees₁ hK.sees₂ R hK.isUnit hK.eq₁ hK.eq₂
        hK.comm
  -- they give the family at `θ` from the residual network at `θ.cob Λ Λ`
  filter_upwards [ae_cob_ori μ (skipProd S) (skipProd S) hres] with θ hθ V hV W hW Wc hWc
  obtain ⟨U, hU, h⟩ := exists_cob_of_eval_eq_orthSkips rfl S hS θ
    (ι := (∀ ℓ, H ℓ → GL (dh ℓ) ℝ) × (∀ ℓ, H ℓ → GL (dh ℓ) ℝ) × (∀ ℓ, hid ℓ → ℝ))
    (fun i η => Params.sumOf
      (((η.sumFst.ofPos.headsQK i.1).headsVO i.2.1).toPos K b)
      (η.sumSnd.rescale i.2.2))
    (fun i η G K' => by
      rw [sumOf_cob_ori, toPos_cob_ori, headsVO_cob_ori, headsQK_cob_ori, rescale_cob_ori]
      rfl)
    {i | (fun ℓ j => (i.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W ∧
      (fun ℓ j => (i.2.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W ∧
      i.2.2 ∈ Wc ∧
      (∀ ℓ j, 0 < i.2.2 ℓ j) ∧
      (∀ ℓ j, (i.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
        = R ℓ * (i.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ))}
    (fun V hV => by
      obtain ⟨U, hU, h⟩ := hθ V hV W hW Wc hWc
      refine ⟨U, hU, fun η' hη' hf => ?_⟩
      obtain ⟨Q, Kq, Kv, a, hQ, hQV, h1, h2, h3, h4, h5, he⟩ := h η' hη' hf
      exact ⟨Q, ⟨Kq, Kv, a⟩, ⟨h1, h2, h3, h4, h5⟩, hQ, hQV, he⟩) V hV
  refine ⟨U, hU, fun p hp hO hf => ?_⟩
  obtain ⟨Q, ⟨Kq, Kv, a⟩, ⟨h1, h2, h3, h4, h5⟩, hQ, he, he'⟩ := h p hp hO hf
  exact ⟨Q, Kq, Kv, a, hQ, h1, h2, h3, h4, h5, he, he'⟩

end Position

/-! ### The networks of the papers, `ε = 0` -/

/-- **Orthogonal learned skips, attention blocks and tanh or GELU blocks, pre-RMSNorm with
`ε = 0`:** for all orthogonal skips `S` and almost all weights `θ`, all `(θ', S')` near `(θ, S)`
with `S'` orthogonal and with the same function come from `(θ, S)` by the changes of basis
inside the heads, and by changes of basis `G_ℓ = c Q_ℓ` at the hidden states, with one scale
`c`, all near the identity. -/
theorem ae_exists_cob_of_eval_eq_orthSkips_attentionMlp_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁)
    (S : Fin L → GL d ℝ) (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∃ U ∈ 𝓝 (θ, fun ℓ => (S ℓ : Matrix d d ℝ)), ∀ p ∈ U,
      (∀ ℓ, p.2 ℓ ∈ Matrix.orthogonalGroup d ℝ) →
      (∀ x ∈ inputsDefined (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) (fun ℓ => S ℓ) θ,
        x ∈ inputsDefined (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) p.2 p.1 →
        eval (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) p.2 p.1 x
          = eval (Arch.attentionMlp sees σ (rmsNorm 0) H dh hid) (fun ℓ => S ℓ) θ x) →
        ∃ (c : ℝ) (G Q : Fin (L + 1) → GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ),
          0 < c ∧ (∀ ℓ, (Q ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧
              (G ℓ : Matrix d d ℝ) = c • (Q ℓ : Matrix d d ℝ) ∧
              (G ℓ : Matrix d d ℝ) ∈ V ∧ (Q ℓ : Matrix d d ℝ) ∈ V)
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ p.1 = (Params.sumOf
                ((θ.sumFst.headsQK Kq).headsVO Kv)
                θ.sumSnd).cob G Q
            ∧ p.2 = cobSkip (fun ℓ => S ℓ) Q := by
  -- the residual networks
  have hres := ae_exists_cob_heads_of_eval_eq_attentionMlp_residual_rmsNorm_zero hσ μ hd hdIn
    hdOut hdh h12 htt hs
  -- they give the family at `θ` from the residual network at `θ.cob Λ Λ`
  filter_upwards [ae_cob_ori μ (skipProd S) (skipProd S) hres] with θ hθ V hV W hW
  obtain ⟨U, hU, h⟩ := exists_cob_of_eval_eq_orthSkips_zero rfl S hS θ
    (ι := (∀ ℓ, H ℓ → GL (dh ℓ) ℝ) × (∀ ℓ, H ℓ → GL (dh ℓ) ℝ))
    (fun i η => Params.sumOf
      ((η.sumFst.headsQK i.1).headsVO i.2)
      η.sumSnd)
    (fun i η G K' => by
      rw [sumOf_cob_ori, headsVO_cob_ori, headsQK_cob_ori]
      rfl)
    {i | (fun ℓ j => (i.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W ∧
      (fun ℓ j => (i.2 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W}
    (fun V hV => by
      obtain ⟨U, hU, h⟩ := hθ V hV W hW
      refine ⟨U, hU, fun η' hη' hf => ?_⟩
      obtain ⟨c, G, Q, Kq, Kv, hc, hQ, hG, hGV, hQV, h1, h2, he⟩ := h η' hη' hf
      exact ⟨c, G, Q, ⟨Kq, Kv⟩, ⟨h1, h2⟩, hc, hQ, hG, hGV, hQV, he⟩) V hV
  refine ⟨U, hU, fun p hp hO hf => ?_⟩
  obtain ⟨c, G, Q, ⟨Kq, Kv⟩, ⟨h1, h2⟩, hc, hQ, he, he'⟩ := h p hp hO hf
  exact ⟨c, G, Q, Kq, Kv, hc, hQ, h1, h2, he, he'⟩

/-- **Orthogonal learned skips, attention blocks and SwiGLU or GeGLU blocks, pre-RMSNorm with
`ε = 0`:** for all orthogonal skips `S` and almost all weights `θ`, all `(θ', S')` near `(θ, S)`
with `S'` orthogonal and with the same function come from `(θ, S)` by the changes of basis
inside the heads and the rescalings of the gated units, and by changes of basis `G_ℓ = c Q_ℓ` at
the hidden states, with one scale `c`, all near the identity. -/
theorem ae_exists_cob_of_eval_eq_orthSkips_attentionGated_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t₁ t₂ : T} (h12 : t₁ ≠ t₂) (htt : sees t₂ t₂) (hs : sees t₂ t₁)
    (S : Fin L → GL d ℝ) (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 (θ, fun ℓ => (S ℓ : Matrix d d ℝ)), ∀ p ∈ U,
      (∀ ℓ, p.2 ℓ ∈ Matrix.orthogonalGroup d ℝ) →
      (∀ x ∈ inputsDefined (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) (fun ℓ => S ℓ) θ,
        x ∈ inputsDefined (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) p.2 p.1 →
        eval (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) p.2 p.1 x
          = eval (Arch.attentionGated sees σ (rmsNorm 0) H dh hid) (fun ℓ => S ℓ) θ x) →
        ∃ (c : ℝ) (G Q : Fin (L + 1) → GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (a : ∀ ℓ,
          hid ℓ → ℝ),
          0 < c ∧ (∀ ℓ, (Q ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧
              (G ℓ : Matrix d d ℝ) = c • (Q ℓ : Matrix d d ℝ) ∧
              (G ℓ : Matrix d d ℝ) ∈ V ∧ (Q ℓ : Matrix d d ℝ) ∈ V)
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ a ∈ Wc ∧ (∀ ℓ i, 0 < a ℓ i)
            ∧ p.1 = (Params.sumOf
                ((θ.sumFst.headsQK Kq).headsVO Kv)
                (θ.sumSnd.rescale a)).cob G Q
            ∧ p.2 = cobSkip (fun ℓ => S ℓ) Q := by
  -- the residual networks
  have hres := ae_exists_cob_heads_of_eval_eq_attentionGated_residual_rmsNorm_zero hσ μ hd hdIn
    hdOut hdh h12 htt hs
  -- they give the family at `θ` from the residual network at `θ.cob Λ Λ`
  filter_upwards [ae_cob_ori μ (skipProd S) (skipProd S) hres] with θ hθ V hV W hW Wc hWc
  obtain ⟨U, hU, h⟩ := exists_cob_of_eval_eq_orthSkips_zero rfl S hS θ
    (ι := (∀ ℓ, H ℓ → GL (dh ℓ) ℝ) × (∀ ℓ, H ℓ → GL (dh ℓ) ℝ) × (∀ ℓ, hid ℓ → ℝ))
    (fun i η => Params.sumOf
      ((η.sumFst.headsQK i.1).headsVO i.2.1)
      (η.sumSnd.rescale i.2.2))
    (fun i η G K' => by
      rw [sumOf_cob_ori, headsVO_cob_ori, headsQK_cob_ori, rescale_cob_ori]
      rfl)
    {i | (fun ℓ j => (i.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W ∧
      (fun ℓ j => (i.2.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W ∧
      i.2.2 ∈ Wc ∧
      (∀ ℓ j, 0 < i.2.2 ℓ j)}
    (fun V hV => by
      obtain ⟨U, hU, h⟩ := hθ V hV W hW Wc hWc
      refine ⟨U, hU, fun η' hη' hf => ?_⟩
      obtain ⟨c, G, Q, Kq, Kv, a, hc, hQ, hG, hGV, hQV, h1, h2, h3, h4, he⟩ := h η' hη' hf
      exact ⟨c, G, Q, ⟨Kq, Kv, a⟩, ⟨h1, h2, h3, h4⟩, hc, hQ, hG, hGV, hQV, he⟩) V hV
  refine ⟨U, hU, fun p hp hO hf => ?_⟩
  obtain ⟨c, G, Q, ⟨Kq, Kv, a⟩, ⟨h1, h2, h3, h4⟩, hc, hQ, he, he'⟩ := h p hp hO hf
  exact ⟨c, G, Q, Kq, Kv, a, hc, hQ, h1, h2, h3, h4, he, he'⟩

section Position

variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
  {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ}

/-- **Orthogonal learned skips, attention blocks with a position kernel and a position bias, as
rotary embeddings, and tanh or GELU blocks, pre-RMSNorm with `ε = 0`:** for all orthogonal skips
`S` and almost all weights `θ`, all `(θ', S')` near `(θ, S)` with `S'` orthogonal and with the
same function come from `(θ, S)` by the changes of basis inside the heads, and by changes of
basis `G_ℓ = c Q_ℓ` at the hidden states, with one scale `c`, all near the identity. -/
theorem ae_exists_cob_of_eval_eq_orthSkips_attentionPosMlp_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t s₁ s₂ : T} (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂)
    (S : Fin L → GL d ℝ) (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∃ U ∈ 𝓝 (θ, fun ℓ => (S ℓ : Matrix d d ℝ)), ∀ p ∈ U,
      (∀ ℓ, p.2 ℓ ∈ Matrix.orthogonalGroup d ℝ) →
      (∀ x ∈ inputsDefined (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) (fun ℓ => S ℓ) θ,
        x ∈ inputsDefined (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) p.2 p.1 →
        eval (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) p.2 p.1 x
          = eval (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) (fun ℓ => S ℓ) θ x) →
        ∃ (c : ℝ) (G Q : Fin (L + 1) → GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ),
          0 < c ∧ (∀ ℓ, (Q ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧
              (G ℓ : Matrix d d ℝ) = c • (Q ℓ : Matrix d d ℝ) ∧
              (G ℓ : Matrix d d ℝ) ∈ V ∧ (Q ℓ : Matrix d d ℝ) ∈ V)
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ p.1 = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                θ.sumSnd).cob G Q
            ∧ p.2 = cobSkip (fun ℓ => S ℓ) Q := by
  classical
  -- the residual networks
  have hres := ae_exists_cob_heads_of_eval_eq_attentionPosMlp_residual_rmsNorm_zero hσ μ hd hdIn
    hdOut hdh htt hK
  -- they give the family at `θ` from the residual network at `θ.cob Λ Λ`
  filter_upwards [ae_cob_ori μ (skipProd S) (skipProd S) hres] with θ hθ V hV W hW
  obtain ⟨U, hU, h⟩ := exists_cob_of_eval_eq_orthSkips_zero rfl S hS θ
    (ι := (∀ ℓ, H ℓ → GL (dh ℓ) ℝ) × (∀ ℓ, H ℓ → GL (dh ℓ) ℝ))
    (fun i η => Params.sumOf
      (((η.sumFst.ofPos.headsQK i.1).headsVO i.2).toPos K b)
      η.sumSnd)
    (fun i η G K' => by
      rw [sumOf_cob_ori, toPos_cob_ori, headsVO_cob_ori, headsQK_cob_ori]
      rfl)
    {i | (fun ℓ j => (i.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W ∧
      (fun ℓ j => (i.2 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W ∧
      (∀ ℓ j, (i.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
        = R ℓ * (i.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ))}
    (fun V hV => by
      obtain ⟨U, hU, h⟩ := hθ V hV W hW
      refine ⟨U, hU, fun η' hη' hf => ?_⟩
      obtain ⟨c, G, Q, Kq, Kv, hc, hQ, hG, hGV, hQV, h1, h2, h5, he⟩ := h η' hη' hf
      exact ⟨c, G, Q, ⟨Kq, Kv⟩, ⟨h1, h2, h5⟩, hc, hQ, hG, hGV, hQV, he⟩) V hV
  refine ⟨U, hU, fun p hp hO hf => ?_⟩
  obtain ⟨c, G, Q, ⟨Kq, Kv⟩, ⟨h1, h2, h5⟩, hc, hQ, he, he'⟩ := h p hp hO hf
  exact ⟨c, G, Q, Kq, Kv, hc, hQ, h1, h2, h5, he, he'⟩

/-- **Orthogonal learned skips, attention blocks with a position kernel and a position bias, as
rotary embeddings, and SwiGLU or GeGLU blocks, pre-RMSNorm with `ε = 0`:** for all orthogonal
skips `S` and almost all weights `θ`, all `(θ', S')` near `(θ, S)` with `S'` orthogonal and with
the same function come from `(θ, S)` by the changes of basis inside the heads and the rescalings
of the gated units, and by changes of basis `G_ℓ = c Q_ℓ` at the hidden states, with one scale
`c`, all near the identity. -/
theorem ae_exists_cob_of_eval_eq_orthSkips_attentionPosGated_zero (hσ : σ = silu ∨ σ = gelu)
    (μ : Measure
      (Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut))
    [μ.IsAddHaarMeasure] (hd : 2 ≤ Fintype.card d) (hdIn : Fintype.card d ≤ Fintype.card dIn)
    (hdOut : Fintype.card d ≤ Fintype.card dOut) (hdh : ∀ ℓ, Fintype.card (dh ℓ) ≤ Fintype.card d)
    {t s₁ s₂ : T} (htt : sees t t) (hK : KernelAt sees K R t s₁ s₂)
    (S : Fin L → GL d ℝ) (hS : ∀ ℓ, (S ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ) :
    ∀ᵐ θ ∂μ, ∀ V ∈ 𝓝 (1 : Matrix d d ℝ), ∀ W ∈ 𝓝 (1 : ∀ ℓ, H ℓ → Matrix (dh ℓ) (dh ℓ) ℝ),
      ∀ Wc ∈ 𝓝 (1 : ∀ ℓ, hid ℓ → ℝ),
      ∃ U ∈ 𝓝 (θ, fun ℓ => (S ℓ : Matrix d d ℝ)), ∀ p ∈ U,
      (∀ ℓ, p.2 ℓ ∈ Matrix.orthogonalGroup d ℝ) →
      (∀ x ∈ inputsDefined (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b)
        (fun ℓ => S ℓ) θ,
        x ∈ inputsDefined (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) p.2 p.1 →
        eval (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) p.2 p.1 x
          = eval (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) (fun ℓ => S ℓ) θ x) →
        ∃ (c : ℝ) (G Q : Fin (L + 1) → GL d ℝ) (Kq Kv : ∀ ℓ, H ℓ → GL (dh ℓ) ℝ) (a : ∀ ℓ,
          hid ℓ → ℝ),
          0 < c ∧ (∀ ℓ, (Q ℓ : Matrix d d ℝ) ∈ Matrix.orthogonalGroup d ℝ ∧
              (G ℓ : Matrix d d ℝ) = c • (Q ℓ : Matrix d d ℝ) ∧
              (G ℓ : Matrix d d ℝ) ∈ V ∧ (Q ℓ : Matrix d d ℝ) ∈ V)
            ∧ (fun ℓ i => (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ (fun ℓ i => (Kv ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W
            ∧ a ∈ Wc ∧ (∀ ℓ i, 0 < a ℓ i)
            ∧ (∀ ℓ i, (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
                = R ℓ * (Kq ℓ i : Matrix (dh ℓ) (dh ℓ) ℝ))
            ∧ p.1 = (Params.sumOf
                (((θ.sumFst.ofPos.headsQK Kq).headsVO Kv).toPos (K) b)
                (θ.sumSnd.rescale a)).cob G Q
            ∧ p.2 = cobSkip (fun ℓ => S ℓ) Q := by
  classical
  -- the residual networks
  have hres := ae_exists_cob_heads_of_eval_eq_attentionPosGated_residual_rmsNorm_zero hσ μ hd hdIn
    hdOut hdh htt hK
  -- they give the family at `θ` from the residual network at `θ.cob Λ Λ`
  filter_upwards [ae_cob_ori μ (skipProd S) (skipProd S) hres] with θ hθ V hV W hW Wc hWc
  obtain ⟨U, hU, h⟩ := exists_cob_of_eval_eq_orthSkips_zero rfl S hS θ
    (ι := (∀ ℓ, H ℓ → GL (dh ℓ) ℝ) × (∀ ℓ, H ℓ → GL (dh ℓ) ℝ) × (∀ ℓ, hid ℓ → ℝ))
    (fun i η => Params.sumOf
      (((η.sumFst.ofPos.headsQK i.1).headsVO i.2.1).toPos K b)
      (η.sumSnd.rescale i.2.2))
    (fun i η G K' => by
      rw [sumOf_cob_ori, toPos_cob_ori, headsVO_cob_ori, headsQK_cob_ori, rescale_cob_ori]
      rfl)
    {i | (fun ℓ j => (i.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W ∧
      (fun ℓ j => (i.2.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ)) ∈ W ∧
      i.2.2 ∈ Wc ∧
      (∀ ℓ j, 0 < i.2.2 ℓ j) ∧
      (∀ ℓ j, (i.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ) * R ℓ
        = R ℓ * (i.1 ℓ j : Matrix (dh ℓ) (dh ℓ) ℝ))}
    (fun V hV => by
      obtain ⟨U, hU, h⟩ := hθ V hV W hW Wc hWc
      refine ⟨U, hU, fun η' hη' hf => ?_⟩
      obtain ⟨c, G, Q, Kq, Kv, a, hc, hQ, hG, hGV, hQV, h1, h2, h3, h4, h5, he⟩ := h η' hη' hf
      exact ⟨c, G, Q, ⟨Kq, Kv, a⟩, ⟨h1, h2, h3, h4, h5⟩, hc, hQ, hG, hGV, hQV, he⟩) V hV
  refine ⟨U, hU, fun p hp hO hf => ?_⟩
  obtain ⟨c, G, Q, ⟨Kq, Kv, a⟩, ⟨h1, h2, h3, h4, h5⟩, hc, hQ, he, he'⟩ := h p hp hO hf
  exact ⟨c, G, Q, Kq, Kv, a, hc, hQ, h1, h2, h3, h4, h5, he, he'⟩

end Position

end Skips
