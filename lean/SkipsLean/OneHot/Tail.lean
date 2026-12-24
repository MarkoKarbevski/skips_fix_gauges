import SkipsLean.OneHot.Defs

/-!
# The network after the first block, for real inputs

Paper (extended abstract): the appendix on language models. The proof for one-hot inputs uses the
theorems on real inputs for the network after the first block. Its count is in the form `TailGood`:
the hidden state `h` moves by `h Z` and the weights by `η`. The embedding of `θ` plays no role, so
its index type `dIn` is any finite type.

* `exists_tailGood_of_ae`: `TailGood` from the value of the functional dimension at almost all
  weights and from one point at which the derivative in the hidden state is injective.
* `exists_tailGood_attentionPos…`: attention blocks with a position kernel and a position bias, in
  any order with MLP blocks (all `tanh` or all GELU, or all SwiGLU or all GeGLU), without
  normalization and for `ε > 0`, with identity skips and without skips. The number `L` of blocks may
  be `0`.
* `exists_goodAt_attentionPos…_zero`: the same networks without skips for `ε = 0`, in the form
  `GoodAt` at a row `v` with `|v|² = d`.
-/

namespace Skips

open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise

universe u

/-! ### Helpers: the function after `h_0` and its derivatives, for any stream matrices -/

section Helpers

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [Fintype dIn]
  [Fintype dOut]

/-- Helper (as `analyticOnNhd_suffix_prod_of_analytic`, with stream matrices): the network after a
hidden state is real-analytic in the weights and the hidden state together. -/
private theorem analyticOnNhd_suffix_prod_tl [DecidableEq d] (A : Arch T d L)
    (S : Fin L → Matrix d d ℝ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (k : Fin (L + 1)) :
    AnalyticOnNhd ℝ
      (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A S p.1 k p.2) Set.univ := by
  -- the weights are linear, hence analytic, functions of the parameters
  have hD : AnalyticOnNhd ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => p.1.D) Set.univ :=
    ((LinearMap.toContinuousLinearMap
      (Params.linD (A := A) (dIn := dIn) (dOut := dOut))).analyticOnNhd _).comp
      analyticOnNhd_fst (Set.mapsTo_univ _ _)
  have hr : ∀ ℓ, AnalyticOnNhd ℝ
      (fun p : Params A dIn dOut × Matrix T d ℝ => p.1.read ℓ) Set.univ := fun ℓ =>
    ((LinearMap.toContinuousLinearMap
      (Params.linRead (A := A) (dIn := dIn) (dOut := dOut) ℓ)).analyticOnNhd _).comp
      analyticOnNhd_fst (Set.mapsTo_univ _ _)
  have hw : ∀ ℓ, AnalyticOnNhd ℝ
      (fun p : Params A dIn dOut × Matrix T d ℝ => p.1.write ℓ) Set.univ := fun ℓ =>
    ((LinearMap.toContinuousLinearMap
      (Params.linWrite (A := A) (dIn := dIn) (dOut := dOut) ℓ)).analyticOnNhd _).comp
      analyticOnNhd_fst (Set.mapsTo_univ _ _)
  have hχ' : AnalyticOnNhd ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => A.χ p.2) Set.univ :=
    hχ.comp analyticOnNhd_snd (Set.mapsTo_univ _ _)
  induction k using Fin.reverseInduction with
  | last =>
    simp only [suffix_last]
    exact analyticOnNhd_matrix_mul hχ' hD
  | cast ℓ ih =>
    simp only [suffix_castSucc]
    -- the stream term `h S_ℓ`
    have hS : AnalyticOnNhd ℝ (fun p : Params A dIn dOut × Matrix T d ℝ => p.2 * S ℓ) Set.univ :=
      analyticOnNhd_matrix_mul analyticOnNhd_snd analyticOnNhd_const
    have hB : AnalyticOnNhd ℝ (fun p : Params A dIn dOut × Matrix T d ℝ =>
        A.f ℓ (A.χ p.2 * p.1.read ℓ) * p.1.write ℓ) Set.univ :=
      analyticOnNhd_matrix_mul
        ((hf ℓ).comp (analyticOnNhd_matrix_mul hχ' (hr ℓ)) (Set.mapsTo_univ _ _)) (hw ℓ)
    have hg : AnalyticOnNhd ℝ (fun p : Params A dIn dOut × Matrix T d ℝ =>
        (p.1, p.2 * S ℓ + A.f ℓ (A.χ p.2 * p.1.read ℓ) * p.1.write ℓ)) Set.univ :=
      analyticOnNhd_fst.prod (hS.add hB)
    have hc := ih.comp hg (Set.mapsTo_univ _ _)
    exact hc

/-- Helper: the derivatives of `(θ', h') ↦ 𝓑_{>0}(h')` in `h'` and in `θ'`, from the derivative in
both. -/
private theorem hasFDerivAt_suffix_tl [DecidableEq d] (A : Arch T d L)
    (S : Fin L → Matrix d d ℝ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (θ : Params A dIn dOut) (h : Matrix T d ℝ) :
    ∃ Φ' : (Params A dIn dOut × Matrix T d ℝ) →L[ℝ] Matrix T dOut ℝ,
      HasFDerivAt (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A S p.1 0 p.2) Φ' (θ, h) ∧
      (∀ v, fderiv ℝ (fun h' : Matrix T d ℝ => suffix A S θ 0 h') h v = Φ' (0, v)) ∧
      ∀ η, fderiv ℝ (fun θ' : Params A dIn dOut => suffix A S θ' 0 h) θ η = Φ' (η, 0) := by
  have hΦ := ((analyticOnNhd_suffix_prod_tl (dIn := dIn) (dOut := dOut) A S hχ hf 0) (θ, h)
      (Set.mem_univ _)).differentiableAt.hasFDerivAt
  refine ⟨_, hΦ, fun v => ?_, fun η => ?_⟩
  · have hl : HasFDerivAt (fun h' : Matrix T d ℝ => (θ, h'))
        (ContinuousLinearMap.inr ℝ (Params A dIn dOut) (Matrix T d ℝ)) h :=
      hasFDerivAt_prodMk_right θ h
    have hc := hΦ.comp h hl
    exact DFunLike.congr_fun hc.fderiv v
  · have hl : HasFDerivAt (fun θ' : Params A dIn dOut => (θ', h))
        (ContinuousLinearMap.inl ℝ (Params A dIn dOut) (Matrix T d ℝ)) θ :=
      hasFDerivAt_prodMk_left θ h
    have hc := hΦ.comp θ hl
    exact DFunLike.congr_fun hc.fderiv η

/-- Helper: `θ ↦ x E`, as a linear map. -/
private def mulE_tl (A : Arch T d L) (x : Matrix T dIn ℝ) :
    Params A dIn dOut →ₗ[ℝ] Matrix T d ℝ where
  toFun θ := x * θ.E
  map_add' a b := Matrix.mul_add x a.E b.E
  map_smul' c a := Matrix.mul_smul x c a.E

/-- Helper (as `fderiv_eval_eq_fderiv_suffix_of_analytic`, with stream matrices): the chain rule for
`F_θ(x) = 𝓑_{>0}(x E)`. -/
private theorem fderiv_eval_tl [DecidableEq d] (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ)
    (θ : Params A dIn dOut) (x : Matrix T dIn ℝ) (η : Params A dIn dOut) :
    fderiv ℝ (fun θ' : Params A dIn dOut => eval A S θ' x) θ η
      = fderiv ℝ (fun h' : Matrix T d ℝ => suffix A S θ 0 h') (x * θ.E) (x * η.E)
        + fderiv ℝ (fun θ' : Params A dIn dOut => suffix A S θ' 0 (x * θ.E)) θ η := by
  obtain ⟨Φ', hΦ, h2, h1⟩ := hasFDerivAt_suffix_tl A S hχ hf θ (x * θ.E)
  let lE : Params A dIn dOut →L[ℝ] Matrix T d ℝ := LinearMap.toContinuousLinearMap (mulE_tl A x)
  have h3 : HasFDerivAt (fun θ' : Params A dIn dOut => eval A S θ' x)
      (Φ'.comp ((ContinuousLinearMap.id ℝ _).prod lE)) θ := by
    have hc := HasFDerivAt.comp (f := fun θ' : Params A dIn dOut => (id θ', lE θ')) θ hΦ
      ((hasFDerivAt_id θ).prodMk lE.hasFDerivAt)
    have hfun : (fun θ' : Params A dIn dOut => eval A S θ' x)
        = (fun p : Params A dIn dOut × Matrix T d ℝ => suffix A S p.1 0 p.2)
          ∘ fun θ' => (id θ', lE θ') :=
      funext fun θ' => eval_eq_suffix_zero A S θ' x
    rw [hfun]
    exact hc
  rw [h3.fderiv, h2, h1, ← map_add, Prod.mk_add_mk, zero_add, add_zero]
  rfl

/-! ### Helpers: change of the names of the columns and rows, and of the embedding -/

/-- Helper: two architectures whose blocks agree up to the names `er`, `ew` of the columns of the
reads and the rows of the writes have the same function after a hidden state. The embeddings play
no role. -/
private theorem suffix_congr_tl [DecidableEq d] {dIn' : Type*} [Fintype dIn']
    (A A' : Arch T d L) (hχ : A.χ = A'.χ)
    (er : ∀ ℓ, A.r ℓ ≃ A'.r ℓ) (ew : ∀ ℓ, A.w ℓ ≃ A'.w ℓ)
    (hf : ∀ ℓ (M : Matrix T (A'.r ℓ) ℝ),
      A.f ℓ (M.submatrix id (er ℓ)) = (A'.f ℓ M).submatrix id (ew ℓ))
    (S : Fin L → Matrix d d ℝ) (θ : Params A dIn dOut) (θ' : Params A' dIn' dOut)
    (hr : ∀ ℓ, θ.read ℓ = (θ'.read ℓ).submatrix id (er ℓ))
    (hw : ∀ ℓ, θ.write ℓ = (θ'.write ℓ).submatrix (ew ℓ) id) (hD : θ.D = θ'.D)
    (k : Fin (L + 1)) (h : Matrix T d ℝ) : suffix A S θ k h = suffix A' S θ' k h := by
  induction k using Fin.reverseInduction generalizing h with
  | last => rw [suffix_last, suffix_last, hχ, hD]
  | cast ℓ ih =>
    rw [suffix_castSucc, suffix_castSucc, ih, hr, hw, hχ]
    have h1 : A'.χ h * (θ'.read ℓ).submatrix id (er ℓ)
        = (A'.χ h * θ'.read ℓ).submatrix id (er ℓ) := rfl
    rw [h1, hf, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- Helper: the change of names, as a linear map on the weights; the embedding is set to `0`. -/
private def renameLin_tl (dIn dIn' : Type*) (A A' : Arch T d L) (er : ∀ ℓ, A.r ℓ ≃ A'.r ℓ)
    (ew : ∀ ℓ, A.w ℓ ≃ A'.w ℓ) : Params A dIn dOut →ₗ[ℝ] Params A' dIn' dOut where
  toFun η := ⟨0, fun ℓ => (η.read ℓ).submatrix id (er ℓ).symm,
    fun ℓ => (η.write ℓ).submatrix (ew ℓ).symm id, η.D⟩
  map_add' _ _ := Params.ext' (add_zero _).symm (fun _ => rfl) (fun _ => rfl) rfl
  map_smul' _ _ := Params.ext' (smul_zero _).symm (fun _ => rfl) (fun _ => rfl) rfl

/-- Helper: **`TailGood` does not depend on the names** of the columns of the reads and of the rows
of the writes, nor on the index type of the embedding. -/
private theorem exists_tailGood_rename_tl [DecidableEq d] {dIn' : Type*} [Fintype dIn']
    (A A' : Arch T d L) (hχ : A.χ = A'.χ)
    (er : ∀ ℓ, A.r ℓ ≃ A'.r ℓ) (ew : ∀ ℓ, A.w ℓ ≃ A'.w ℓ)
    (hf : ∀ ℓ (M : Matrix T (A'.r ℓ) ℝ),
      A.f ℓ (M.submatrix id (er ℓ)) = (A'.f ℓ M).submatrix id (ew ℓ))
    (S : Fin L → Matrix d d ℝ) (hχ' : AnalyticOnNhd ℝ A'.χ Set.univ)
    (hf' : ∀ ℓ, AnalyticOnNhd ℝ (A'.f ℓ) Set.univ) {r : ℕ} (θ' : Params A' dIn' dOut)
    (hθ' : TailGood A' S θ' r) : ∃ θ : Params A dIn dOut, TailGood A S θ r := by
  let Φ := renameLin_tl (dOut := dOut) dIn dIn' A A' er ew
  let θ : Params A dIn dOut := ⟨0, fun ℓ => (θ'.read ℓ).submatrix id (er ℓ),
    fun ℓ => (θ'.write ℓ).submatrix (ew ℓ) id, θ'.D⟩
  let c : Params A' dIn' dOut := ⟨θ'.E, fun _ => 0, fun _ => 0, 0⟩
  -- the function at the weights `θ₁` is that of `A'` at the weights `c + Φ θ₁`
  have hs : ∀ (θ₁ : Params A dIn dOut) (h : Matrix T d ℝ),
      suffix A S θ₁ 0 h = suffix A' S (c + Φ θ₁) 0 h := fun θ₁ h =>
    suffix_congr_tl A A' hχ er ew hf S θ₁ (c + Φ θ₁)
      (fun ℓ => by
        ext i j
        show _ = 0 + θ₁.read ℓ i ((er ℓ).symm (er ℓ j))
        rw [Equiv.symm_apply_apply, zero_add])
      (fun ℓ => by
        ext i j
        show _ = 0 + θ₁.write ℓ ((ew ℓ).symm (ew ℓ i)) j
        rw [Equiv.symm_apply_apply, zero_add])
      (zero_add θ₁.D).symm 0 h
  have hθ : c + Φ θ = θ' := Params.ext' (add_zero _)
    (fun ℓ => by
      ext i j
      show 0 + θ'.read ℓ i (er ℓ ((er ℓ).symm j)) = _
      rw [Equiv.apply_symm_apply, zero_add])
    (fun ℓ => by
      ext i j
      show 0 + θ'.write ℓ (ew ℓ ((ew ℓ).symm i)) j = _
      rw [Equiv.apply_symm_apply, zero_add])
    (zero_add _)
  -- so the derivatives in `h` agree, and those in the weights agree through `Φ`
  have h1 : (fun h' : Matrix T d ℝ => suffix A S θ 0 h') = fun h' => suffix A' S θ' 0 h' :=
    funext fun h' => by rw [hs θ h', hθ]
  have h2 : ∀ (h : Matrix T d ℝ) (η : Params A dIn dOut),
      fderiv ℝ (fun θ₁ : Params A dIn dOut => suffix A S θ₁ 0 h) θ η
        = fderiv ℝ (fun θ₁ : Params A' dIn' dOut => suffix A' S θ₁ 0 h) θ' (Φ η) := by
    intro h η
    have hd : DifferentiableAt ℝ (fun θ₁ : Params A' dIn' dOut => suffix A' S θ₁ 0 h) θ' := by
      have hj := ((analyticOnNhd_suffix_prod_tl (dIn := dIn') (dOut := dOut) A' S hχ' hf' 0)
        (θ', h) (Set.mem_univ _)).differentiableAt.hasFDerivAt
      have hc := hj.comp θ' (hasFDerivAt_prodMk_left (𝕜 := ℝ) θ' h)
      exact hc.differentiableAt
    have hl : HasFDerivAt (fun θ₁ : Params A dIn dOut => c + Φ θ₁)
        (LinearMap.toContinuousLinearMap Φ) θ :=
      (LinearMap.toContinuousLinearMap Φ).hasFDerivAt.const_add c
    have hd' : HasFDerivAt (fun θ₁ : Params A' dIn' dOut => suffix A' S θ₁ 0 h)
        (fderiv ℝ (fun θ₁ : Params A' dIn' dOut => suffix A' S θ₁ 0 h) θ') (c + Φ θ) := by
      rw [hθ]; exact hd.hasFDerivAt
    have hc := HasFDerivAt.comp (f := fun θ₁ : Params A dIn dOut => c + Φ θ₁) θ hd' hl
    have he : (fun θ₁ : Params A dIn dOut => suffix A S θ₁ 0 h)
        = (fun θ₁ : Params A' dIn' dOut => suffix A' S θ₁ 0 h) ∘ fun θ₁ => c + Φ θ₁ :=
      funext fun θ₁ => hs θ₁ h
    rw [he]
    exact DFunLike.congr_fun hc.fderiv η
  refine ⟨θ, ?_, ?_⟩
  · -- `(Z, η) ↦ (Z, Φ η)` maps the flat directions injectively
    refine le_trans ?_ hθ'.finrank_le
    let Ψ : tailFlat A S θ →ₗ[ℝ] tailFlat A' S θ' :=
      ((LinearMap.id.prodMap Φ).comp (tailFlat A S θ).subtype).codRestrict (tailFlat A' S θ')
        fun p => ⟨rfl, fun h => by
          have h3 := p.2.2 h
          rw [h1, h2] at h3
          exact h3⟩
    refine LinearMap.finrank_le_finrank_of_injective (f := Ψ)
      ((injective_iff_map_eq_zero Ψ).2 fun p hp => ?_)
    have hp1 : p.1.1 = 0 := congrArg (fun q : tailFlat A' S θ' => q.1.1) hp
    have hp2 : Φ p.1.2 = 0 := congrArg (fun q : tailFlat A' S θ' => q.1.2) hp
    refine Subtype.ext (Prod.ext hp1 (Params.ext' p.2.1 (fun ℓ => ?_) (fun ℓ => ?_) ?_))
    · ext i j
      have h3 : (Φ p.1.2).read ℓ i (er ℓ j) = 0 := by rw [hp2]; rfl
      have h4 : (Φ p.1.2).read ℓ i (er ℓ j) = p.1.2.read ℓ i ((er ℓ).symm (er ℓ j)) := rfl
      rw [h4, Equiv.symm_apply_apply] at h3
      exact h3
    · ext i j
      have h3 : (Φ p.1.2).write ℓ (ew ℓ i) j = 0 := by rw [hp2]; rfl
      have h4 : (Φ p.1.2).write ℓ (ew ℓ i) j = p.1.2.write ℓ ((ew ℓ).symm (ew ℓ i)) j := rfl
      rw [h4, Equiv.symm_apply_apply] at h3
      exact h3
    · have h3 : (Φ p.1.2).D = 0 := by rw [hp2]; rfl
      exact h3
  · rw [h1]
    exact hθ'.injective

end Helpers

section General

variable {T d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut]

/-- Helper: at weights with an invertible embedding, `(Z, η) ↦ (E Z, η)` maps the flat directions of
the network after `h_0` injectively into the flat directions of the network. -/
private theorem finrank_tailFlat_le_tl (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ)
    (θ : Params A d dOut) (hE : θ.E.det ≠ 0) :
    Module.finrank ℝ (tailFlat A S θ) ≤ Module.finrank ℝ (flat A S θ) := by
  -- the linear map `(Z, η) ↦ (E Z, η)`
  let Λ : (Matrix d d ℝ × Params A d dOut) →ₗ[ℝ] Params A d dOut :=
    { toFun := fun p => ⟨θ.E * p.1, p.2.read, p.2.write, p.2.D⟩
      map_add' := fun a b => Params.ext' (Matrix.mul_add _ _ _) (fun _ => rfl) (fun _ => rfl) rfl
      map_smul' := fun c a =>
        Params.ext' (Matrix.mul_smul _ _ _) (fun _ => rfl) (fun _ => rfl) rfl }
  have hmem : ∀ p : tailFlat A S θ, Λ p.1 ∈ flat A S θ := by
    intro p
    rw [flat, Submodule.mem_iInf]
    intro x
    rw [LinearMap.mem_ker]
    show fderiv ℝ (fun θ' : Params A d dOut => eval A S θ' x) θ (Λ p.1) = 0
    rw [fderiv_eval_tl A S hχ hf]
    -- the derivative in the weights does not see the direction of the embedding
    obtain ⟨Φ', hΦ, -, h1⟩ := hasFDerivAt_suffix_tl A S hχ hf θ (x * θ.E)
    have h2 : fderiv ℝ (fun θ' : Params A d dOut => suffix A S θ' 0 (x * θ.E)) θ
        (⟨θ.E * p.1.1, fun _ => 0, fun _ => 0, 0⟩ : Params A d dOut) = 0 := by
      obtain ⟨η, hη⟩ : ∃ η : Params A d dOut,
        η = ⟨θ.E * p.1.1, fun _ => 0, fun _ => 0, 0⟩ := ⟨_, rfl⟩
      rw [← hη]
      have hd : HasFDerivAt (fun θ' : Params A d dOut => suffix A S θ' 0 (x * θ.E))
          (fderiv ℝ (fun θ' : Params A d dOut => suffix A S θ' 0 (x * θ.E)) θ) θ := by
        have hc := hΦ.comp θ (hasFDerivAt_prodMk_left (𝕜 := ℝ) θ (x * θ.E))
        exact hc.differentiableAt.hasFDerivAt
      have hl : HasDerivAt (fun τ : ℝ => θ + τ • η) η 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add θ
        rw [one_smul] at h
        exact h
      have hc := hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by rw [zero_smul, add_zero])
      have hconst : ((fun θ' : Params A d dOut => suffix A S θ' 0 (x * θ.E))
          ∘ fun τ : ℝ => θ + τ • η) = fun _ => suffix A S θ 0 (x * θ.E) := by
        funext τ
        refine suffix_congr_tl A A rfl (fun _ => Equiv.refl _) (fun _ => Equiv.refl _)
          (fun _ _ => rfl) S (θ + τ • η) θ (fun ℓ => ?_) (fun ℓ => ?_) ?_ 0 _
        · show θ.read ℓ + τ • η.read ℓ = θ.read ℓ
          rw [hη]
          exact (congrArg (θ.read ℓ + ·) (smul_zero τ)).trans (add_zero _)
        · show θ.write ℓ + τ • η.write ℓ = θ.write ℓ
          rw [hη]
          exact (congrArg (θ.write ℓ + ·) (smul_zero τ)).trans (add_zero _)
        · show θ.D + τ • η.D = θ.D
          rw [hη]
          exact (congrArg (θ.D + ·) (smul_zero τ)).trans (add_zero _)
      rw [hconst] at hc
      exact hc.unique (hasDerivAt_const (0 : ℝ) _)
    have h3 : Λ p.1 = p.1.2 + (⟨θ.E * p.1.1, fun _ => 0, fun _ => 0, 0⟩ : Params A d dOut) :=
      Params.ext' (show θ.E * p.1.1 = p.1.2.E + θ.E * p.1.1 by rw [p.2.1, zero_add])
        (fun ℓ => (add_zero _).symm) (fun ℓ => (add_zero _).symm) (add_zero _).symm
    have h4 : x * (Λ p.1).E = x * θ.E * p.1.1 := (Matrix.mul_assoc _ _ _).symm
    rw [h4]
    have h5 : fderiv ℝ (fun θ' : Params A d dOut => suffix A S θ' 0 (x * θ.E)) θ (Λ p.1)
        = fderiv ℝ (fun θ' : Params A d dOut => suffix A S θ' 0 (x * θ.E)) θ p.1.2 := by
      rw [h3, map_add, h2, add_zero]
    rw [h5]
    exact p.2.2 (x * θ.E)
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (Λ.comp (tailFlat A S θ).subtype).codRestrict (flat A S θ) hmem)
    ((injective_iff_map_eq_zero _).2 fun p hp => ?_)
  have hp' : Λ p.1 = 0 := congrArg Subtype.val hp
  -- `E Z = 0` gives `Z = 0`
  have h1 : θ.E * p.1.1 = 0 := congrArg Params.E hp'
  have h2 : p.1.1 = 0 := by
    have h3 := congrArg (θ.E⁻¹ * ·) h1
    simp only [Matrix.mul_zero] at h3
    rwa [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hE)] at h3
  refine Subtype.ext (Prod.ext h2 (Params.ext' p.2.1 (fun ℓ => ?_) (fun ℓ => ?_) ?_))
  · have h3 := congrArg (fun q : Params A d dOut => q.read ℓ) hp'
    exact h3
  · have h3 := congrArg (fun q : Params A d dOut => q.write ℓ) hp'
    exact h3
  · have h3 := congrArg (fun q : Params A d dOut => q.D) hp'
    exact h3

/-- **`TailGood` from the functional dimension for real inputs** of dimension `d`. -/
theorem exists_tailGood_of_ae (A : Arch T d L) (S : Fin L → Matrix d d ℝ)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hχ : AnalyticOnNhd ℝ A.χ Set.univ) {r : ℕ}
    (hfd : ∀ μ : Measure (Params A d dOut), μ.IsAddHaarMeasure →
      ∀ᵐ θ ∂μ, funDim A S θ + r = Module.finrank ℝ (Params A d dOut))
    (hinj : ∃ (θ : Params A d dOut) (h : Matrix T d ℝ),
      Function.Injective (fderiv ℝ (fun h' : Matrix T d ℝ => suffix A S θ 0 h') h)) :
    ∃ θ : Params A dIn dOut, TailGood A S θ r := by
  obtain ⟨θ₀, h₀, hinj⟩ := hinj
  -- the weights at which the derivative at `h₀` is injective form an open set
  have hcont : Continuous fun θ : Params A d dOut =>
      fderiv ℝ (fun h' : Matrix T d ℝ => suffix A S θ 0 h') h₀ := by
    have hj : ContDiff ℝ 1 (fun p : Params A d dOut × Matrix T d ℝ => suffix A S p.1 0 p.2) :=
      (analyticOnNhd_suffix_prod_tl A S hχ hf 0).contDiff
    exact (ContDiff.fderiv (m := 1) (n := 0)
      (f := fun (θ : Params A d dOut) (h' : Matrix T d ℝ) => suffix A S θ 0 h')
      (g := fun _ => h₀) hj contDiff_const (by norm_num)).continuous
  have hopen : IsOpen {θ : Params A d dOut | Function.Injective
      (fderiv ℝ (fun h' : Matrix T d ℝ => suffix A S θ 0 h') h₀)} :=
    ContinuousLinearMap.isOpen_injective.preimage hcont
  -- almost every embedding is invertible
  have hdet : ∀ᵐ θ ∂(Measure.addHaar : Measure (Params A d dOut)), θ.E.det ≠ 0 := by
    refine ae_ne_zero_of_analytic (g := fun θ : Params A d dOut => θ.E.det) _ ?_
      ⟨⟨1, fun _ => 0, fun _ => 0, 0⟩, by
        show (1 : Matrix d d ℝ).det ≠ 0
        rw [Matrix.det_one]; exact one_ne_zero⟩
    simp only [Matrix.det_apply']
    refine Finset.analyticOnNhd_fun_sum _ fun σ _ => analyticOnNhd_const.mul
      (Finset.analyticOnNhd_fun_prod _ fun i _ => ?_)
    exact (LinearMap.toContinuousLinearMap ((Matrix.entryLinearMap ℝ ℝ (σ i) i).comp
      (Params.linE (A := A) (dIn := d) (dOut := dOut)))).analyticOnNhd _
  -- a point of the open set in the sets of full measure
  obtain ⟨θ, hθ, hθ1, hθ2⟩ := (Measure.dense_of_ae
    ((hfd Measure.addHaar inferInstance).and hdet)).inter_open_nonempty _ hopen ⟨θ₀, hinj⟩
  have hflat := funDim_add_finrank_flat (S := S) θ fun x =>
    (differentiable_eval (fun ℓ M => (hf ℓ M (Set.mem_univ _)).differentiableAt)
      (fun M => (hχ M (Set.mem_univ _)).differentiableAt) x) θ
  have hle := finrank_tailFlat_le_tl A S hf hχ θ hθ2
  -- the index type of the embedding plays no role
  exact exists_tailGood_rename_tl A A rfl (fun _ => Equiv.refl _) (fun _ => Equiv.refl _)
    (fun _ _ => rfl) S hχ hf θ ⟨by omega, h₀, hθ⟩

end General

variable {T : Type u} {d dIn dOut : Type*} {L : ℕ} [Fintype T] [Fintype d] [DecidableEq d]
  [Fintype dIn] [Fintype dOut]
variable {H dh hid : Fin L → Type} [∀ ℓ, Fintype (H ℓ)] [∀ ℓ, Fintype (dh ℓ)]
  [∀ ℓ, DecidableEq (dh ℓ)] [∀ ℓ, Fintype (hid ℓ)]
variable {sees : T → T → Prop} [DecidableRel sees] {ε : ℝ} {σ : ℝ → ℝ}
variable {K : ∀ ℓ, T → T → Matrix (dh ℓ) (dh ℓ) ℝ} {b : ∀ ℓ, H ℓ → T → T → ℝ}
  {R : ∀ ℓ, Matrix (dh ℓ) (dh ℓ) ℝ}

/-! ### Helpers: copies of private lemmas of `PositionDepth/Theorem.lean` -/

omit [DecidableEq d] in
/-- Helper: the heads of an attention block of total width at least `d ≥ 2` have positive width. -/
private theorem nonempty_width_tl {H₀ p : Type} [Fintype H₀] [Fintype p]
    (hd : 2 ≤ Fintype.card d) (hW : Fintype.card d ≤ Fintype.card H₀ * Fintype.card p) :
    Nonempty p := by
  by_contra h
  rw [not_nonempty_iff] at h
  rw [Fintype.card_eq_zero (α := p), mul_zero] at hW
  omega

omit [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
private theorem analyticOnNhd_mlp_tl {σ : ℝ → ℝ} (hσ : σ = Real.tanh ∨ σ = gelu)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin L) :
    AnalyticOnNhd ℝ ((Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b).f ℓ)
      Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_tanh ℓ)
  · exact analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
      (analyticOnNhd_f_mlp analyticOnNhd_gelu ℓ)

omit [Fintype d] [DecidableEq d] [∀ ℓ, DecidableEq (dh ℓ)] in
private theorem analyticOnNhd_gated_tl {σ : ℝ → ℝ} (hσ : σ = silu ∨ σ = gelu)
    (χ : Matrix T d ℝ → Matrix T d ℝ) (ℓ : Fin L) :
    AnalyticOnNhd ℝ ((Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b).f ℓ)
      Set.univ := by
  rcases hσ with rfl | rfl
  · exact analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_silu ℓ)
  · exact analyticOnNhd_f_sum (analyticOnNhd_f_attentionPos sees χ H dh K b ℓ)
      (analyticOnNhd_f_gated analyticOnNhd_gelu ℓ)

private theorem exists_good_mlp_tl {σ : ℝ → ℝ} (hσ : σ = Real.tanh ∨ σ = gelu) (z : Bool)
    (hd : 2 ≤ Fintype.card d) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ (θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (chi0 z) H dh hid K b) dIn dOut)
      (v : d → ℝ),
      GoodAt (Arch.attentionPosMlp sees σ (chi0 z) H dh hid K b) z θ 0 v
        ((L + 1) * symDim z d + ∑ ℓ, (Fintype.card (H ℓ) *
          (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))) := by
  have : Nonempty T := ⟨t⟩
  refine exists_goodAt_zero
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (chi0 z) H dh hid K b) z rfl
    (fun ℓ => analyticOnNhd_mlp_tl hσ (chi0 z) ℓ) hd hdOut
    (fun ℓ => Fintype.card (H ℓ) * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2))
    fun k v' hv' O hO => ?_
  show Nonempty (BlockData _ k z (symDim z d
    + (Fintype.card (H k) * (Module.finrank ℝ (commutant (R k)) + Fintype.card (dh k) ^ 2))) O)
  rcases hk.kind k with ⟨h0, hW⟩ | ⟨h0, hW⟩
  · have := nonempty_width_tl hd hW
    exact nonempty_blockData_attentionPos z sees hrefl (H k) (dh k) (K k) (b k)
      (isAttentionPosBlock_sum K b _ k h0 h0) t s₁ s₂ hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂ (R k)
      (hK.isUnit k) (hK.eq₁ k) (hK.eq₂ k) (hK.ne_zero k this) hd (hk.width_head k) hW v' hv' O hO
  · have hz : Fintype.card (H k) * (Module.finrank ℝ (commutant (R k)) + Fintype.card (dh k) ^ 2)
        = 0 := by
      rw [Fintype.card_eq_zero (α := H k), zero_mul]
    rw [hz, add_zero]
    rcases hσ with rfl | rfl
    · exact nonempty_blockData_tanh z (hid k) (isMlpBlock_sumPos k h0) hd hW v' hv' O hO
    · exact nonempty_blockData_gelu z (hid k) (isMlpBlock_sumPos k h0) hd hW v' hv' O hO

private theorem exists_good_gated_tl {σ : ℝ → ℝ} (hσ : σ = silu ∨ σ = gelu) (z : Bool)
    (hd : 2 ≤ Fintype.card d) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ (θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ (chi0 z) H dh hid K b) dIn dOut)
      (v : d → ℝ),
      GoodAt (Arch.attentionPosGated sees σ (chi0 z) H dh hid K b) z θ 0 v
        ((L + 1) * symDim z d + ∑ ℓ, (Fintype.card (H ℓ) *
          (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
        + Fintype.card (hid ℓ))) := by
  have : Nonempty T := ⟨t⟩
  refine exists_goodAt_zero
    (Arch.attentionPosGated (T := T) (d := d) sees σ (chi0 z) H dh hid K b) z rfl
    (fun ℓ => analyticOnNhd_gated_tl hσ (chi0 z) ℓ) hd hdOut
    (fun ℓ => Fintype.card (H ℓ) * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
        + Fintype.card (hid ℓ))
    fun k v' hv' O hO => ?_
  show Nonempty (BlockData _ k z (symDim z d
    + (Fintype.card (H k) * (Module.finrank ℝ (commutant (R k)) + Fintype.card (dh k) ^ 2)
        + Fintype.card (hid k))) O)
  rcases hk.kind k with ⟨h0, hW⟩ | ⟨h0, hW⟩
  · have hz : Fintype.card (H k) * (Module.finrank ℝ (commutant (R k)) + Fintype.card (dh k) ^ 2)
        + Fintype.card (hid k)
        = Fintype.card (H k) * (Module.finrank ℝ (commutant (R k)) + Fintype.card (dh k) ^ 2) := by
      rw [Fintype.card_eq_zero (α := hid k), add_zero]
    rw [hz]
    have := nonempty_width_tl hd hW
    exact nonempty_blockData_attentionPos z sees hrefl (H k) (dh k) (K k) (b k)
      (isAttentionPosBlock_sum K b _ k (isEmpty_sum.2 ⟨h0, h0⟩) h0) t s₁ s₂ hK.ne₁ hK.ne₂ hK.sees₁
        hK.sees₂ (R k)
      (hK.isUnit k) (hK.eq₁ k) (hK.eq₂ k) (hK.ne_zero k this) hd (hk.width_head k) hW v' hv' O hO
  · have hz : Fintype.card (H k) * (Module.finrank ℝ (commutant (R k)) + Fintype.card (dh k) ^ 2)
        + Fintype.card (hid k)
        = Fintype.card (hid k) := by
      rw [Fintype.card_eq_zero (α := H k), zero_mul, zero_add]
    rw [hz]
    rcases hσ with rfl | rfl
    · exact nonempty_blockData_swiglu z (hid k) (isGatedBlock_sumPos k h0) hd hW v' hv' O hO
    · exact nonempty_blockData_geglu z (hid k) (isGatedBlock_sumPos k h0) hd hW v' hv' O hO

/-! ### Helpers: points with an injective derivative -/

omit [Fintype T] [Fintype dIn] in
/-- Helper: a readout of rank `d`. -/
private theorem exists_readout_tl (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ D : Matrix d dOut ℝ, D.rank = Fintype.card d := by
  classical
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hdOut
  refine ⟨Matrix.of fun i j => if j = ρ i then 1 else 0, ?_⟩
  refine Matrix.mulVec_surjective_iff_rank_eq_card.1
    (Matrix.mulVec_surjective_iff_exists_right_inverse.2
      ⟨Matrix.of fun j i => if j = ρ i then 1 else 0, ?_⟩)
  ext i k
  simp [Matrix.mul_apply, Matrix.one_apply, ρ.injective.eq_iff, eq_comm (a := k)]

/-- Helper: with identity skips and all writes `0` the function is `h ↦ χ(h) D`, and its derivative
is injective if that of `χ` is. -/
private theorem exists_injective_residual_tl (A : Arch T d L)
    (hχ : AnalyticOnNhd ℝ A.χ Set.univ) (hχi : ∀ h, Function.Injective (fderiv ℝ A.χ h))
    (hdOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ (θ : Params A d dOut) (h : Matrix T d ℝ),
      Function.Injective (fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 1 θ 0 h') h) := by
  obtain ⟨D, hD⟩ := exists_readout_tl (d := d) hdOut
  obtain ⟨R, hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1
    (Matrix.mulVec_surjective_iff_rank_eq_card.2 hD)
  let θ : Params A d dOut := ⟨1, fun _ => 0, fun _ => 0, D⟩
  -- the blocks write `0`, so no hidden state changes
  have hs : ∀ (k : Fin (L + 1)) (h : Matrix T d ℝ),
      suffix A 1 θ k h = suffix A 0 θ (Fin.last L) h := by
    intro k
    induction k using Fin.reverseInduction with
    | last => intro h; rw [suffix_last, suffix_last]
    | cast ℓ ih =>
      intro h
      rw [suffix_castSucc]
      have h1 : h * (1 : Fin L → Matrix d d ℝ) ℓ + A.f ℓ (A.χ h * θ.read ℓ) * θ.write ℓ = h := by
        show h * (1 : Matrix d d ℝ) + A.f ℓ (A.χ h * θ.read ℓ) * (0 : Matrix (A.w ℓ) d ℝ) = h
        rw [Matrix.mul_one, Matrix.mul_zero, add_zero]
      rw [h1, ih]
  have hχd : Differentiable ℝ A.χ := fun h => (hχ h (Set.mem_univ _)).differentiableAt
  refine ⟨θ, 0, (injective_iff_map_eq_zero _).2 fun v hv => ?_⟩
  rw [show (fun h' : Matrix T d ℝ => suffix A 1 θ 0 h')
    = fun h' => suffix A 0 θ (Fin.last L) h' from funext (hs 0)] at hv
  have h1 := (fderiv_suffix_last_of_differentiable A θ hχd 0 v).symm.trans hv
  -- `(𝐃χ v) D = 0` and `D R = 1`
  have h2 : fderiv ℝ A.χ 0 v = 0 := by
    have h3 := congrArg (· * R) h1
    simp only [Matrix.zero_mul] at h3
    rw [Matrix.mul_assoc] at h3
    have h4 : θ.D * R = 1 := hR
    rwa [h4, Matrix.mul_one] at h3
  exact (injective_iff_map_eq_zero _).1 (hχi 0) v h2

/-- Helper: without skips and for `ε > 0`, the weights of the blocks with a step give a regular
parameter, and the derivative of `𝓑_{>0}` is injective on a dense set. -/
private theorem exists_injective_skipless_tl (hε : 0 < ε) (A : Arch T d L) (hχ : A.χ = rmsNorm ε)
    (hf : ∀ ℓ, AnalyticOnNhd ℝ (A.f ℓ) Set.univ) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (s : Fin L → ℕ) (hstep : ∀ ℓ, HasBlockStep A d dOut ℓ (s ℓ)) :
    ∃ (θ : Params A d dOut) (h : Matrix T d ℝ),
      Function.Injective (fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ 0 h') h) := by
  obtain ⟨D, hD⟩ := exists_readout_tl (d := d) hdOut
  choose Rd W hW hinj _ using hstep
  obtain ⟨U, -, hU, hUi⟩ := exists_open_dense_injective_fderiv_suffix_rmsNorm A
    (⟨1, Rd, W, D⟩ : Params A d dOut) hε hχ hf ⟨Matrix.rank_one, hD, hW, hinj⟩ 0
  have : Nonempty (Matrix T d ℝ) := ⟨0⟩
  obtain ⟨h, hh⟩ : U.Nonempty := hU.nonempty
  exact ⟨_, h, hUi h hh⟩

omit [Fintype T] [DecidableEq d] in
/-- Helper: without skips and without normalization, good weights near equal rows are good. -/
private theorem tailGood_of_goodAt_tl (A : Arch T d L) (θ : Params A dIn dOut)
    (v : d → ℝ) {r : ℕ} (hg : GoodAt A false θ 0 v r) : TailGood A 0 θ r := by
  refine ⟨le_trans (Submodule.finrank_mono ?_) hg.finrank_le, ?_⟩
  · rintro p ⟨h1, h2⟩
    exact ⟨h1, fun ℓ hℓ => absurd hℓ (Fin.not_lt_zero _),
      Filter.Eventually.of_forall fun h => h2 h⟩
  · obtain ⟨h, hh⟩ := hg.deriv.exists
    refine ⟨h, (injective_iff_map_eq_zero _).2 fun u hu => ?_⟩
    funext t
    obtain ⟨a, ha, ha0⟩ := hh u hu t
    rw [ha, ha0 rfl, zero_smul]
    rfl

/-! ### Helpers: heads of positive width

The theorems on networks with identity skips ask every width `d_h` to be positive, also in the
blocks without heads. A block without heads does not see its width, so we give it the width `1`. -/

/-- Helper: the map of an attention block with a kernel and a bias. -/
private noncomputable def posMap_tl (sees : T → T → Prop) [DecidableRel sees] {H₀ p : Type}
    [Fintype p] (K₀ : T → T → Matrix p p ℝ) (b₀ : H₀ → T → T → ℝ)
    (M : Matrix T (H₀ × (p ⊕ (p ⊕ p))) ℝ) : Matrix T (H₀ × p) ℝ :=
  Matrix.of fun t q =>
    ∑ s, attnWeights sees (Matrix.of fun t' s' => (Real.sqrt (Fintype.card p))⁻¹
        * (∑ k, ∑ k', M t' (q.1, Sum.inl k) * K₀ t' s' k k' * M s' (q.1, Sum.inr (Sum.inl k')))
        + b₀ q.1 t' s') t s
      * M s (q.1, Sum.inr (Sum.inr q.2))

omit [DecidableEq d] in
/-- Helper: one block; the width `p` is `d_h` if that is positive, and `1` otherwise. -/
private theorem exists_pos_width_block_tl (sees : T → T → Prop) [DecidableRel sees] {H₀ q : Type}
    [Fintype H₀] [Fintype q] [DecidableEq q] (K₀ : T → T → Matrix q q ℝ) (b₀ : H₀ → T → T → ℝ)
    (R₀ : Matrix q q ℝ) (t s₁ s₂ : T) (hd : 2 ≤ Fintype.card d)
    (hq : Fintype.card q ≤ Fintype.card d) (h0 : IsEmpty q → IsEmpty H₀) (hR : IsUnit R₀.det)
    (h1 : K₀ t s₁ = R₀) (h2 : K₀ t s₂ = R₀ * R₀)
    (hc : ∀ Γ : Matrix q q ℝ, Γ * R₀ = R₀ * Γ →
      ∀ t' s', sees t' s' → Γ * K₀ t' s' = K₀ t' s' * Γ) :
    ∃ (p : Type) (_ : Fintype p) (_ : DecidableEq p) (K' : T → T → Matrix p p ℝ)
      (R' : Matrix p p ℝ), Fintype.card p ≤ Fintype.card d ∧ 0 < Fintype.card p ∧
      IsUnit R'.det ∧ K' t s₁ = R' ∧ K' t s₂ = R' * R' ∧
      (∀ Γ : Matrix p p ℝ, Γ * R' = R' * Γ →
        ∀ t' s', sees t' s' → Γ * K' t' s' = K' t' s' * Γ) ∧
      Fintype.card H₀ * (Module.finrank ℝ (commutant R') + Fintype.card p ^ 2)
        = Fintype.card H₀ * (Module.finrank ℝ (commutant R₀) + Fintype.card q ^ 2) ∧
      ∃ (er : H₀ × (q ⊕ (q ⊕ q)) ≃ H₀ × (p ⊕ (p ⊕ p))) (ew : H₀ × q ≃ H₀ × p),
        ∀ M : Matrix T (H₀ × (p ⊕ (p ⊕ p))) ℝ,
          posMap_tl sees K₀ b₀ (M.submatrix id er)
            = (posMap_tl sees K' b₀ M).submatrix id ew := by
  rcases isEmpty_or_nonempty q with he | hne
  · have hH := h0 he
    refine ⟨Unit, inferInstance, inferInstance, fun _ _ => 1, 1, ?_, ?_, ?_, rfl, ?_, ?_, ?_,
      Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, fun M => ?_⟩
    · rw [Fintype.card_unit]; omega
    · rw [Fintype.card_unit]; exact one_pos
    · rw [Matrix.det_one]; exact isUnit_one
    · rw [Matrix.mul_one]
    · intro Γ _ _ _ _
      rw [Matrix.mul_one, Matrix.one_mul]
    · rw [Fintype.card_eq_zero (α := H₀), zero_mul, zero_mul]
    · ext t' x
      exact isEmptyElim x.1
  · exact ⟨q, inferInstance, inferInstance, K₀, R₀, hq, Fintype.card_pos, hR, h1, h2, hc, rfl,
      Equiv.refl _, Equiv.refl _, fun _ => rfl⟩

omit [DecidableEq d] in
/-- Helper: every network has the same maps as one in which all widths are positive. -/
private theorem exists_pos_width_tl (b : ∀ ℓ, H ℓ → T → T → ℝ) (hd : 2 ≤ Fintype.card d)
    (hk : AttentionOrMlp d H dh hid) {t s₁ s₂ : T} (hK : KernelAt sees K R t s₁ s₂) :
    ∃ (p : Fin L → Type) (_ : ∀ ℓ, Fintype (p ℓ)) (_ : ∀ ℓ, DecidableEq (p ℓ))
      (K' : ∀ ℓ, T → T → Matrix (p ℓ) (p ℓ) ℝ) (R' : ∀ ℓ, Matrix (p ℓ) (p ℓ) ℝ),
      (∀ ℓ, Fintype.card (p ℓ) ≤ Fintype.card d) ∧ (∀ ℓ, 0 < Fintype.card (p ℓ)) ∧
      (∀ ℓ, IsUnit (R' ℓ).det) ∧ (∀ ℓ, K' ℓ t s₁ = R' ℓ) ∧ (∀ ℓ, K' ℓ t s₂ = R' ℓ * R' ℓ) ∧
      (∀ ℓ (Γ : Matrix (p ℓ) (p ℓ) ℝ), Γ * R' ℓ = R' ℓ * Γ →
        ∀ t' s', sees t' s' → Γ * K' ℓ t' s' = K' ℓ t' s' * Γ) ∧
      (∀ ℓ, Fintype.card (H ℓ) * (Module.finrank ℝ (commutant (R' ℓ)) + Fintype.card (p ℓ) ^ 2)
        = Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)) ∧
      ∃ (er : ∀ ℓ, H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ)) ≃ H ℓ × (p ℓ ⊕ (p ℓ ⊕ p ℓ)))
        (ew : ∀ ℓ, H ℓ × dh ℓ ≃ H ℓ × p ℓ),
        ∀ ℓ (M : Matrix T (H ℓ × (p ℓ ⊕ (p ℓ ⊕ p ℓ))) ℝ),
          posMap_tl sees (K ℓ) (b ℓ) (M.submatrix id (er ℓ))
            = (posMap_tl sees (K' ℓ) (b ℓ) M).submatrix id (ew ℓ) := by
  have h := fun ℓ => exists_pos_width_block_tl sees (K ℓ) (b ℓ) (R ℓ) t s₁ s₂ hd
    (hk.width_head ℓ) (fun he => by
      rcases hk.kind ℓ with ⟨-, hW⟩ | ⟨h0, -⟩
      · rw [Fintype.card_eq_zero (α := dh ℓ), mul_zero] at hW
        omega
      · exact h0) (hK.isUnit ℓ) (hK.eq₁ ℓ) (hK.eq₂ ℓ) (hK.comm ℓ)
  choose p i1 i2 K' R' h1 h2 h3 h4 h5 h6 h7 er ew h8 using h
  exact ⟨p, i1, i2, K', R', h1, h2, h3, h4, h5, h6, h7, er, ew, h8⟩

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: from a network with MLP blocks to the same network with other names of the widths. -/
private theorem tailGood_mlp_of_width_tl (hσ : σ = Real.tanh ∨ σ = gelu)
    {χ : Matrix T d ℝ → Matrix T d ℝ} (hχ : AnalyticOnNhd ℝ χ Set.univ) {p : Fin L → Type}
    [∀ ℓ, Fintype (p ℓ)] (K' : ∀ ℓ, T → T → Matrix (p ℓ) (p ℓ) ℝ)
    (er : ∀ ℓ, H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ)) ≃ H ℓ × (p ℓ ⊕ (p ℓ ⊕ p ℓ)))
    (ew : ∀ ℓ, H ℓ × dh ℓ ≃ H ℓ × p ℓ)
    (h : ∀ ℓ (M : Matrix T (H ℓ × (p ℓ ⊕ (p ℓ ⊕ p ℓ))) ℝ),
      posMap_tl sees (K ℓ) (b ℓ) (M.submatrix id (er ℓ))
        = (posMap_tl sees (K' ℓ) (b ℓ) M).submatrix id (ew ℓ))
    (S : Fin L → Matrix d d ℝ) {r : ℕ}
    (hg : ∃ θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H p hid K' b) d dOut,
      TailGood (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H p hid K' b) S θ r) :
    ∃ θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) dIn dOut,
      TailGood (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b) S θ r := by
  obtain ⟨θ', hθ'⟩ := hg
  refine exists_tailGood_rename_tl
    (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H dh hid K b)
    (Arch.attentionPosMlp (T := T) (d := d) sees σ χ H p hid K' b) rfl
    (fun ℓ => Equiv.sumCongr (er ℓ) (Equiv.refl _)) (fun ℓ => Equiv.sumCongr (ew ℓ) (Equiv.refl _))
    (fun ℓ M => ?_) S hχ (fun ℓ => analyticOnNhd_mlp_tl hσ χ ℓ) θ' hθ'
  ext t (x | x)
  · exact congrFun (congrFun (h ℓ (M.submatrix id Sum.inl)) t) x
  · rfl

omit [∀ ℓ, DecidableEq (dh ℓ)] in
/-- Helper: from a network with gated blocks to the same network with other names of the widths. -/
private theorem tailGood_gated_of_width_tl (hσ : σ = silu ∨ σ = gelu)
    {χ : Matrix T d ℝ → Matrix T d ℝ} (hχ : AnalyticOnNhd ℝ χ Set.univ) {p : Fin L → Type}
    [∀ ℓ, Fintype (p ℓ)] (K' : ∀ ℓ, T → T → Matrix (p ℓ) (p ℓ) ℝ)
    (er : ∀ ℓ, H ℓ × (dh ℓ ⊕ (dh ℓ ⊕ dh ℓ)) ≃ H ℓ × (p ℓ ⊕ (p ℓ ⊕ p ℓ)))
    (ew : ∀ ℓ, H ℓ × dh ℓ ≃ H ℓ × p ℓ)
    (h : ∀ ℓ (M : Matrix T (H ℓ × (p ℓ ⊕ (p ℓ ⊕ p ℓ))) ℝ),
      posMap_tl sees (K ℓ) (b ℓ) (M.submatrix id (er ℓ))
        = (posMap_tl sees (K' ℓ) (b ℓ) M).submatrix id (ew ℓ))
    (S : Fin L → Matrix d d ℝ) {r : ℕ}
    (hg : ∃ θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ χ H p hid K' b) d dOut,
      TailGood (Arch.attentionPosGated (T := T) (d := d) sees σ χ H p hid K' b) S θ r) :
    ∃ θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) dIn dOut,
      TailGood (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b) S θ r := by
  obtain ⟨θ', hθ'⟩ := hg
  refine exists_tailGood_rename_tl
    (Arch.attentionPosGated (T := T) (d := d) sees σ χ H dh hid K b)
    (Arch.attentionPosGated (T := T) (d := d) sees σ χ H p hid K' b) rfl
    (fun ℓ => Equiv.sumCongr (er ℓ) (Equiv.refl _)) (fun ℓ => Equiv.sumCongr (ew ℓ) (Equiv.refl _))
    (fun ℓ M => ?_) S hχ (fun ℓ => analyticOnNhd_gated_tl hσ χ ℓ) θ' hθ'
  ext t (x | x)
  · exact congrFun (congrFun (h ℓ (M.submatrix id Sum.inl)) t) x
  · rfl

/-! ### Helpers: `ε = 0`, multiples of the rows -/

omit [Fintype T] [DecidableEq d] in
/-- Helper: RMSNorm with `ε = 0` forgets positive factors. -/
private theorem rmsNorm_zero_smul_tl {c : ℝ} (hc : 0 < c) (h : Matrix T d ℝ) :
    rmsNorm 0 (c • h) = rmsNorm 0 h := by
  ext t i
  show rmsRow 0 (c • h t) i = rmsRow 0 (h t) i
  have hs : Real.sqrt ((c • h t ⬝ᵥ c • h t) / (Fintype.card d : ℝ) + 0)
      = c * Real.sqrt ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ) + 0) := by
    have e : (c • h t ⬝ᵥ c • h t) / (Fintype.card d : ℝ) + 0
        = c ^ 2 * ((h t ⬝ᵥ h t) / (Fintype.card d : ℝ) + 0) := by
      rw [smul_dotProduct, dotProduct_smul]
      simp only [smul_eq_mul, add_zero]
      ring
    rw [e, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  unfold rmsRow
  rw [hs, mul_inv, smul_smul, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

/-- Helper: a map that does not change under `h ↦ c h` has at `c h` along `c u` the derivative at
`h` along `u`. -/
private theorem fderiv_smul_of_invariant_tl {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E → F) {c : ℝ} (hc : c ≠ 0)
    (hB : ∀ h, B (c • h) = B h) (h u : E) : fderiv ℝ B (c • h) (c • u) = fderiv ℝ B h u := by
  let e : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)
  have h1 := e.comp_right_fderiv (f := B) (x := h)
  have h2 : B ∘ e = B := funext fun h' => hB h'
  rw [h2] at h1
  exact (DFunLike.congr_fun h1 u).symm

/-- Helper: **for `ε = 0`, weights that are good at the row `v` are good at the row `c v`,**
`c > 0`. -/
private theorem goodAt_smul_tl (A : Arch T d L) (hχ : A.χ = rmsNorm 0) (θ : Params A dIn dOut)
    (v : d → ℝ) {r : ℕ} (hg : GoodAt A true θ 0 v r) {c : ℝ} (hc : 0 < c) :
    GoodAt A true θ 0 (c • v) r := by
  have hv : rowsEq T (c • v) = c • rowsEq T v := rfl
  -- the function does not change when `h` is multiplied by `c`, at all weights
  have hs : ∀ (θ' : Params A dIn dOut) (h : Matrix T d ℝ),
      suffix A 0 θ' 0 (c • h) = suffix A 0 θ' 0 h := fun θ' h =>
    suffix_zero_smul_rows A θ' hχ 0 h (fun _ => c) fun _ => hc
  -- so the derivative at `c h` along `c u` is the derivative at `h` along `u`
  have hD : ∀ h u : Matrix T d ℝ,
      fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ 0 h') (c • h) (c • u)
        = fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ 0 h') h u := by
    intro h u
    exact fderiv_smul_of_invariant_tl (fun h' : Matrix T d ℝ => suffix A 0 θ 0 h') hc.ne' (hs θ) h u
  have hcont : Filter.Tendsto (fun h : Matrix T d ℝ => c • h) (nhds (rowsEq T v))
      (nhds (rowsEq T (c • v))) := (continuous_const_smul c).tendsto (rowsEq T v)
  refine ⟨?_, ?_, le_trans (Submodule.finrank_mono ?_) hg.finrank_le⟩
  · -- no hidden state has a zero row: those after `h_0` do not change
    have hn : ∀ (k : Fin (L + 1)) (h : Matrix T d ℝ), NonzeroFrom A θ k h →
        NonzeroFrom A θ k (c • h) := by
      intro k h
      induction k using Fin.reverseInduction with
      | last =>
        rw [nonzeroFrom_last, nonzeroFrom_last]
        exact fun h1 t => smul_ne_zero hc.ne' (h1 t)
      | cast ℓ _ =>
        rw [nonzeroFrom_castSucc, nonzeroFrom_castSucc, hχ, rmsNorm_zero_smul_tl hc]
        exact fun h1 => ⟨fun t => smul_ne_zero hc.ne' (h1.1 t), h1.2⟩
    rw [hv]
    exact hn 0 _ hg.nonzero
  · refine hcont.frequently (hg.deriv.mono fun h hh u hu => ?_)
    -- `u = c (c⁻¹ u)`
    have hu' : c • (c⁻¹ • u) = u := smul_inv_smul₀ hc.ne' u
    rw [← hu', hD] at hu
    intro t
    obtain ⟨a, ha, -⟩ := hh _ hu t
    refine ⟨a, ?_, fun hf => absurd hf (by simp)⟩
    have h1 : u t = c • (c⁻¹ • u) t := (congrFun hu' t).symm
    rw [h1, ha]
    exact smul_comm c a (h t)
  · rintro p ⟨h1, h2, h3⟩
    refine ⟨h1, h2, (hcont.eventually h3).mono fun h hh => ?_⟩
    rw [← hh]
    have h4 : (c • h) * p.1 = c • (h * p.1) := Matrix.smul_mul c h p.1
    show _ = fderiv ℝ (fun h' : Matrix T d ℝ => suffix A 0 θ 0 h') (c • h) ((c • h) * p.1)
      + fderiv ℝ (fun θ' : Params A dIn dOut => suffix A 0 θ' 0 (c • h)) θ p.2
    rw [h4, hD, funext fun θ' : Params A dIn dOut => hs θ' h]
    rfl

/-- Helper: for `ε = 0` the row can be taken on the sphere `|v|² = d`. -/
private theorem exists_goodAt_sphere_tl [Nonempty T] (A : Arch T d L) (hχ : A.χ = rmsNorm 0)
    (θ : Params A dIn dOut) (v : d → ℝ) {r : ℕ} (hg : GoodAt A true θ 0 v r) :
    ∃ v' : d → ℝ, v' ⬝ᵥ v' = (Fintype.card d : ℝ) ∧ GoodAt A true θ 0 v' r := by
  -- `v ≠ 0`
  have hv : v ≠ 0 := by
    have h1 : ∀ (k : Fin (L + 1)) (h : Matrix T d ℝ), NonzeroFrom A θ k h → ∀ t, h t ≠ 0 := by
      intro k h
      induction k using Fin.reverseInduction with
      | last => exact (nonzeroFrom_last A θ h).1
      | cast ℓ _ => exact fun h2 => ((nonzeroFrom_castSucc A θ ℓ h).1 h2).1
    exact h1 0 _ hg.nonzero (Classical.arbitrary T)
  have hpos : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_self_nonneg (v j))
      (fun h => hv (dotProduct_self_eq_zero.1 h.symm))
  obtain ⟨j, -⟩ := Function.ne_iff.1 hv
  have hd : (0 : ℝ) < Fintype.card d := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨j⟩)
  refine ⟨Real.sqrt (Fintype.card d / (v ⬝ᵥ v)) • v, ?_,
    goodAt_smul_tl A hχ θ v hg (Real.sqrt_pos.2 (div_pos hd hpos))⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Real.mul_self_sqrt (div_pos hd hpos).le, div_mul_cancel₀ _ hpos.ne']

/-! ### The networks -/

/-- Identity skips, no normalization, `tanh` or GELU. -/
theorem exists_tailGood_attentionPosMlp_residual (hσ : σ = Real.tanh ∨ σ = gelu)
    (hd : 2 ≤ Fintype.card d) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) dIn dOut,
      TailGood (Arch.attentionPosMlp sees σ id H dh hid K b) 1 θ
        (Fintype.card d ^ 2 + ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)) := by
  classical
  -- positive widths, also in the blocks without heads
  obtain ⟨p, i1, i2, K', R', h1, h2, h3, h4, h5, h6, h7, er, ew, h8⟩ :=
    exists_pos_width_tl b hd hk hK
  simp only [← h7]
  refine tailGood_mlp_of_width_tl hσ analyticOnNhd_id K' er ew h8 1 ?_
  -- the value for real inputs, and the point with all writes `0`
  refine exists_tailGood_of_ae
    (Arch.attentionPosMlp (T := T) (d := d) sees σ id H p hid K' b) 1
    (fun ℓ => analyticOnNhd_mlp_tl hσ id ℓ) analyticOnNhd_id (fun μ hμ => ?_)
    (exists_injective_residual_tl _ analyticOnNhd_id (fun h => by
        show Function.Injective (fderiv ℝ (id : Matrix T d ℝ → Matrix T d ℝ) h)
        rw [fderiv_id]
        exact fun _ _ e => e) hdOut)
  rcases hσ with rfl | rfl
  · exact ae_funDim_attentionPosMlp_residual K' b hasDerivAt_tanh analyticOnNhd_tanh
      (tanh_unitsRigid _ _ _) μ hd le_rfl hdOut h1 h2 t s₁ s₂ hK.ne₁ hK.ne₂ (hrefl t) hK.sees₁
      hK.sees₂ R' h3 h4 h5 h6
  · exact ae_funDim_attentionPosMlp_residual K' b hasDerivAt_gelu analyticOnNhd_gelu
      (gelu_unitsRigid _ _ _) μ hd le_rfl hdOut h1 h2 t s₁ s₂ hK.ne₁ hK.ne₂ (hrefl t) hK.sees₁
      hK.sees₂ R' h3 h4 h5 h6

/-- Identity skips, no normalization, SwiGLU or GeGLU. -/
theorem exists_tailGood_attentionPosGated_residual (hσ : σ = silu ∨ σ = gelu)
    (hd : 2 ≤ Fintype.card d) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) dIn dOut,
      TailGood (Arch.attentionPosGated sees σ id H dh hid K b) 1 θ
        (Fintype.card d ^ 2 + (∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ))) := by
  classical
  -- positive widths, also in the blocks without heads
  obtain ⟨p, i1, i2, K', R', h1, h2, h3, h4, h5, h6, h7, er, ew, h8⟩ :=
    exists_pos_width_tl b hd hk hK
  simp only [← h7]
  refine tailGood_gated_of_width_tl hσ analyticOnNhd_id K' er ew h8 1 ?_
  -- the value for real inputs, and the point with all writes `0`
  refine exists_tailGood_of_ae
    (Arch.attentionPosGated (T := T) (d := d) sees σ id H p hid K' b) 1
    (fun ℓ => analyticOnNhd_gated_tl hσ id ℓ) analyticOnNhd_id (fun μ hμ => ?_)
    (exists_injective_residual_tl _ analyticOnNhd_id (fun h => by
        show Function.Injective (fderiv ℝ (id : Matrix T d ℝ → Matrix T d ℝ) h)
        rw [fderiv_id]
        exact fun _ _ e => e) hdOut)
  rcases hσ with rfl | rfl
  · exact ae_funDim_attentionPosGated_residual K' b hasDerivAt_silu analyticOnNhd_silu
      (silu_gatedUnitsRescale _ _ _) μ hd le_rfl hdOut h1 h2 t s₁ s₂ hK.ne₁ hK.ne₂ (hrefl t)
      hK.sees₁ hK.sees₂ R' h3 h4 h5 h6
  · exact ae_funDim_attentionPosGated_residual K' b hasDerivAt_gelu analyticOnNhd_gelu
      (gelu_gatedUnitsRescale _ _ _) μ hd le_rfl hdOut h1 h2 t s₁ s₂ hK.ne₁ hK.ne₂ (hrefl t)
      hK.sees₁ hK.sees₂ R' h3 h4 h5 h6

/-- Identity skips, `ε > 0`, `tanh` or GELU. -/
theorem exists_tailGood_attentionPosMlp_residual_rmsNorm (hε : 0 < ε)
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (hd : 2 ≤ Fintype.card d) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut,
      TailGood (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 1 θ
        (Fintype.card d * (Fintype.card d - 1) / 2 + ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)) := by
  classical
  -- positive widths, also in the blocks without heads
  obtain ⟨p, i1, i2, K', R', h1, h2, h3, h4, h5, h6, h7, er, ew, h8⟩ :=
    exists_pos_width_tl b hd hk hK
  simp only [← h7]
  refine tailGood_mlp_of_width_tl hσ (analyticOnNhd_rmsNorm hε) K' er ew h8 1 ?_
  -- the value for real inputs, and the point with all writes `0`
  refine exists_tailGood_of_ae
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H p hid K' b) 1
    (fun ℓ => analyticOnNhd_mlp_tl hσ (rmsNorm ε) ℓ) (analyticOnNhd_rmsNorm hε) (fun μ hμ => ?_)
    (exists_injective_residual_tl _ (analyticOnNhd_rmsNorm hε) (injective_fderiv_rmsNorm hε) hdOut)
  rcases hσ with rfl | rfl
  · exact ae_funDim_attentionPosMlp_residual_rmsNorm K' b hε hasDerivAt_tanh analyticOnNhd_tanh
      (tanh_unitsRigid _ _ _) μ hd le_rfl hdOut h1 h2 t s₁ s₂ hK.ne₁ hK.ne₂ (hrefl t) hK.sees₁
      hK.sees₂ R' h3 h4 h5 h6
  · exact ae_funDim_attentionPosMlp_residual_rmsNorm K' b hε hasDerivAt_gelu analyticOnNhd_gelu
      (gelu_unitsRigid _ _ _) μ hd le_rfl hdOut h1 h2 t s₁ s₂ hK.ne₁ hK.ne₂ (hrefl t) hK.sees₁
      hK.sees₂ R' h3 h4 h5 h6

/-- Identity skips, `ε > 0`, SwiGLU or GeGLU. -/
theorem exists_tailGood_attentionPosGated_residual_rmsNorm (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu)
    (hd : 2 ≤ Fintype.card d) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn
        dOut,
      TailGood (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 1 θ
        (Fintype.card d * (Fintype.card d - 1) / 2 + (∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ))) := by
  classical
  -- positive widths, also in the blocks without heads
  obtain ⟨p, i1, i2, K', R', h1, h2, h3, h4, h5, h6, h7, er, ew, h8⟩ :=
    exists_pos_width_tl b hd hk hK
  simp only [← h7]
  refine tailGood_gated_of_width_tl hσ (analyticOnNhd_rmsNorm hε) K' er ew h8 1 ?_
  -- the value for real inputs, and the point with all writes `0`
  refine exists_tailGood_of_ae
    (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H p hid K' b) 1
    (fun ℓ => analyticOnNhd_gated_tl hσ (rmsNorm ε) ℓ) (analyticOnNhd_rmsNorm hε) (fun μ hμ => ?_)
    (exists_injective_residual_tl _ (analyticOnNhd_rmsNorm hε) (injective_fderiv_rmsNorm hε) hdOut)
  rcases hσ with rfl | rfl
  · exact ae_funDim_attentionPosGated_residual_rmsNorm K' b hε hasDerivAt_silu analyticOnNhd_silu
      (silu_gatedUnitsRescale _ _ _) μ hd le_rfl hdOut h1 h2 t s₁ s₂ hK.ne₁ hK.ne₂ (hrefl t)
      hK.sees₁ hK.sees₂ R' h3 h4 h5 h6
  · exact ae_funDim_attentionPosGated_residual_rmsNorm K' b hε hasDerivAt_gelu analyticOnNhd_gelu
      (gelu_gatedUnitsRescale _ _ _) μ hd le_rfl hdOut h1 h2 t s₁ s₂ hK.ne₁ hK.ne₂ (hrefl t)
      hK.sees₁ hK.sees₂ R' h3 h4 h5 h6

/-- No skips, no normalization, `tanh` or GELU. -/
theorem exists_tailGood_attentionPosMlp_skipless (hσ : σ = Real.tanh ∨ σ = gelu)
    (hd : 2 ≤ Fintype.card d) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ id H dh hid K b) dIn dOut,
      TailGood (Arch.attentionPosMlp sees σ id H dh hid K b) 0 θ
        ((L + 1) * Fintype.card d ^ 2 + ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)) := by
  obtain ⟨θ, v, hg⟩ := exists_good_mlp_tl (dIn := dIn) (b := b) hσ false hd hdOut hk hrefl hK
  exact ⟨θ, tailGood_of_goodAt_tl _ θ v hg⟩

/-- No skips, no normalization, SwiGLU or GeGLU. -/
theorem exists_tailGood_attentionPosGated_skipless (hσ : σ = silu ∨ σ = gelu)
    (hd : 2 ≤ Fintype.card d) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ id H dh hid K b) dIn dOut,
      TailGood (Arch.attentionPosGated sees σ id H dh hid K b) 0 θ
        ((L + 1) * Fintype.card d ^ 2 + (∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ))) := by
  obtain ⟨θ, v, hg⟩ := exists_good_gated_tl (dIn := dIn) (b := b) hσ false hd hdOut hk hrefl hK
  rw [Finset.sum_add_distrib] at hg
  exact ⟨θ, tailGood_of_goodAt_tl _ θ v hg⟩

/-- No skips, `ε > 0`, `tanh` or GELU. -/
theorem exists_tailGood_attentionPosMlp_skipless_rmsNorm (hε : 0 < ε)
    (hσ : σ = Real.tanh ∨ σ = gelu)
    (hd : 2 ≤ Fintype.card d) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn dOut,
      TailGood (Arch.attentionPosMlp sees σ (rmsNorm ε) H dh hid K b) 0 θ
        ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)) := by
  have : Nonempty T := ⟨t⟩
  have hf := fun ℓ => analyticOnNhd_mlp_tl (K := K) (b := b) (H := H) (hid := hid) (sees := sees)
    hσ (rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) ℓ
  -- every block has weights with a step, so there is a regular parameter
  have hstep : ∀ ℓ, ∃ s, HasBlockStep
      (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) d dOut ℓ s := by
    intro ℓ
    rcases hk.kind ℓ with ⟨h0, hW⟩ | ⟨h0, hW⟩
    · have := nonempty_width_tl hd hW
      exact ⟨_, hasBlockStep_attentionPos hε rfl hf ℓ sees hrefl
        (H ℓ) (dh ℓ) (K ℓ) (b ℓ) (isAttentionPosBlock_sum K b _ ℓ h0 h0) t s₁ s₂ hK.ne₁
        hK.ne₂ hK.sees₁ hK.sees₂ (R ℓ) (hK.isUnit ℓ) (hK.eq₁ ℓ) (hK.eq₂ ℓ) (hK.ne_zero ℓ this) hd
        (hk.width_head ℓ) hW⟩
    · rcases hσ with rfl | rfl
      · exact ⟨_, hasBlockStep_tanh hε rfl hf ℓ (hid ℓ) (isMlpBlock_sumPos ℓ h0) hd hW⟩
      · exact ⟨_, hasBlockStep_gelu hε rfl hf ℓ (hid ℓ) (isMlpBlock_sumPos ℓ h0) hd hW⟩
  choose s hs using hstep
  exact exists_tailGood_of_ae
    (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) 0 hf
    (analyticOnNhd_rmsNorm hε)
    (fun μ _ => ae_funDim_attentionPosMlp_skipless_rmsNorm hε hσ μ hd le_rfl hdOut hk hrefl hK)
    (exists_injective_skipless_tl hε _ rfl hf hdOut s hs)

/-- No skips, `ε > 0`, SwiGLU or GeGLU. -/
theorem exists_tailGood_attentionPosGated_skipless_rmsNorm (hε : 0 < ε) (hσ : σ = silu ∨ σ = gelu)
    (hd : 2 ≤ Fintype.card d) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) dIn
        dOut,
      TailGood (Arch.attentionPosGated sees σ (rmsNorm ε) H dh hid K b) 0 θ
        ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + (∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ))) := by
  have : Nonempty T := ⟨t⟩
  have hf := fun ℓ => analyticOnNhd_gated_tl (K := K) (b := b) (H := H) (hid := hid) (sees := sees)
    hσ (rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) ℓ
  -- every block has weights with a step, so there is a regular parameter
  have hstep : ∀ ℓ, ∃ s, HasBlockStep
      (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) d dOut ℓ s := by
    intro ℓ
    rcases hk.kind ℓ with ⟨h0, hW⟩ | ⟨h0, hW⟩
    · have := nonempty_width_tl hd hW
      exact ⟨_, hasBlockStep_attentionPos hε rfl hf ℓ sees hrefl
        (H ℓ) (dh ℓ) (K ℓ) (b ℓ) (isAttentionPosBlock_sum K b _ ℓ (isEmpty_sum.2 ⟨h0, h0⟩) h0)
        t s₁ s₂ hK.ne₁ hK.ne₂ hK.sees₁ hK.sees₂
        (R ℓ) (hK.isUnit ℓ) (hK.eq₁ ℓ) (hK.eq₂ ℓ) (hK.ne_zero ℓ this) hd
        (hk.width_head ℓ) hW⟩
    · rcases hσ with rfl | rfl
      · exact ⟨_, hasBlockStep_swiglu hε rfl hf ℓ (hid ℓ) (isGatedBlock_sumPos ℓ h0) hd hW⟩
      · exact ⟨_, hasBlockStep_geglu hε rfl hf ℓ (hid ℓ) (isGatedBlock_sumPos ℓ h0) hd hW⟩
  choose s hs using hstep
  exact exists_tailGood_of_ae
    (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm ε) H dh hid K b) 0 hf
    (analyticOnNhd_rmsNorm hε)
    (fun μ _ => ae_funDim_attentionPosGated_skipless_rmsNorm hε hσ μ hd le_rfl hdOut hk hrefl hK)
    (exists_injective_skipless_tl hε _ rfl hf hdOut s hs)

/-- No skips, `ε = 0`, `tanh` or GELU. -/
theorem exists_goodAt_attentionPosMlp_zero (hσ : σ = Real.tanh ∨ σ = gelu)
    (hd : 2 ≤ Fintype.card d) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ (θ : Params (Arch.attentionPosMlp (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn dOut)
      (v : d → ℝ), v ⬝ᵥ v = (Fintype.card d : ℝ) ∧
      GoodAt (Arch.attentionPosMlp sees σ (rmsNorm 0) H dh hid K b) true θ 0 v
        ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + ∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)) := by
  have : Nonempty T := ⟨t⟩
  obtain ⟨θ, v, hg⟩ := exists_good_mlp_tl (dIn := dIn) (b := b) hσ true hd hdOut hk hrefl hK
  obtain ⟨v', hv', hg'⟩ := exists_goodAt_sphere_tl _ rfl θ v hg
  exact ⟨θ, v', hv', hg'⟩

/-- No skips, `ε = 0`, SwiGLU or GeGLU. -/
theorem exists_goodAt_attentionPosGated_zero (hσ : σ = silu ∨ σ = gelu)
    (hd : 2 ≤ Fintype.card d) (hdOut : Fintype.card d ≤ Fintype.card dOut)
    (hk : AttentionOrMlp d H dh hid) (hrefl : ∀ t, sees t t) {t s₁ s₂ : T}
    (hK : KernelAt sees K R t s₁ s₂) :
    ∃ (θ : Params (Arch.attentionPosGated (T := T) (d := d) sees σ (rmsNorm 0) H dh hid K b) dIn
        dOut) (v : d → ℝ), v ⬝ᵥ v = (Fintype.card d : ℝ) ∧
      GoodAt (Arch.attentionPosGated sees σ (rmsNorm 0) H dh hid K b) true θ 0 v
        ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2 + 1) + (∑ ℓ, Fintype.card (H ℓ)
          * (Module.finrank ℝ (commutant (R ℓ)) + Fintype.card (dh ℓ) ^ 2)
          + ∑ ℓ, Fintype.card (hid ℓ))) := by
  have : Nonempty T := ⟨t⟩
  obtain ⟨θ, v, hg⟩ := exists_good_gated_tl (dIn := dIn) (b := b) hσ true hd hdOut hk hrefl hK
  rw [Finset.sum_add_distrib] at hg
  obtain ⟨v', hv', hg'⟩ := exists_goodAt_sphere_tl _ rfl θ v hg
  exact ⟨θ, v', hv', hg'⟩

end Skips
