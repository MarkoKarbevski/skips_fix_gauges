import Diffusion.Skipless.Step

/-!
# The lower bound for networks without skips, for abstract layers

Paper, Appendix B.2, the case without skips, which follows the companion paper (Appendix D): the
readout is good at the last hidden state (Lemma D.2 (i)), good weights stay good with one more layer
in front (Proposition D.3, `Good.exists_prepend`), and good weights after the first hidden state
bound the flat directions of the network (Lemma D.2 (ii)).

* `good_readout`: a readout of rank `d` is good, with the number `d (d - 1)/2`.
* `exists_good_rest`: all layers, one after the other.
* `exists_finrank_flatOn_skiplessFam_le`: weights at which the flat directions of the network form a
  space of dimension at most `(L + 1) d (d - 1)/2 + ∑ s_ℓ`.
-/

namespace Diffusion

open Matrix Skips
open HyperLatent (LayerSpec LayerWts NetParams)
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn]
  [Fintype dOut] {L : ℕ}

/-! ### Helpers -/

omit [Fintype T] [Fintype d] [DecidableEq d] [Fintype dIn] [Fintype dOut] in
/-- Helper: the product rule for matrix-valued functions. -/
private theorem fderiv_matrix_mul_thm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {f : E → Matrix m n ℝ} {g : E → Matrix n p ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun y => f y * g y) x v = f x * fderiv ℝ g x v + fderiv ℝ f x v * g x := by
  -- matrix multiplication as a continuous bilinear map
  let B : Matrix m n ℝ →ₗ[ℝ] Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ :=
    LinearMap.mk₂ ℝ (fun a b => a * b) Matrix.add_mul (fun c a b => Matrix.smul_mul c a b)
      Matrix.mul_add (fun c a b => Matrix.mul_smul a c b)
  let B' : Matrix m n ℝ →L[ℝ] Matrix n p ℝ →L[ℝ] Matrix m p ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap :
        (Matrix n p ℝ →ₗ[ℝ] Matrix m p ℝ) ≃ₗ[ℝ] (Matrix n p ℝ →L[ℝ] Matrix m p ℝ)).toLinearMap ∘ₗ B)
  have h := (B'.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv
  exact DFunLike.congr_fun h v

omit [DecidableEq d] in
/-- Helper: the derivative of `(D, h) ↦ N(h) D`. -/
private theorem fderiv_readout_thm {ε : ℝ} (hε : 0 < ε) (D D' : Matrix d dOut ℝ)
    (h u : Matrix T d ℝ) :
    fderiv ℝ (fun z : Matrix d dOut ℝ × Matrix T d ℝ => rmsNorm ε z.2 * z.1) (D, h) (D', u)
      = fderiv ℝ (rmsNorm ε) h u * D + rmsNorm ε h * D' := by
  classical
  have hN : DifferentiableAt ℝ (rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ) h :=
    differentiable_rmsNorm hε h
  -- the normalization reads only the second component
  have h1 : HasFDerivAt (fun z : Matrix d dOut ℝ × Matrix T d ℝ => rmsNorm ε z.2)
      ((fderiv ℝ (rmsNorm ε) h).comp (ContinuousLinearMap.snd ℝ _ _)) (D, h) :=
    HasFDerivAt.comp (g := (rmsNorm ε : Matrix T d ℝ → Matrix T d ℝ)) (D, h) hN.hasFDerivAt
      hasFDerivAt_snd
  have h2 : HasFDerivAt (fun z : Matrix d dOut ℝ × Matrix T d ℝ => z.1)
      (ContinuousLinearMap.fst ℝ _ _) (D, h) := hasFDerivAt_fst
  refine (fderiv_matrix_mul_thm h1.differentiableAt h2.differentiableAt (D', u)).trans ?_
  have e1 := DFunLike.congr_fun h1.fderiv (D', u)
  have e2 := DFunLike.congr_fun h2.fderiv (D', u)
  exact (congrArg₂ (· + ·) (congrArg (rmsNorm ε h * ·) e2) (congrArg (· * D) e1)).trans
    (add_comm _ _)

omit [DecidableEq d] in
/-- Helper: **good weights are carried along a linear change of the weights.** -/
private theorem Good.of_equiv_thm {Q Q' : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] [FiniteDimensional ℝ Q'] (e : Q ≃L[ℝ] Q')
    {G : Q × Matrix T d ℝ → Matrix T dOut ℝ} {G' : Q' × Matrix T d ℝ → Matrix T dOut ℝ}
    (hG : ∀ p h, G (p, h) = G' (e p, h)) {p : Q} {r : ℕ} (hg : Good G' (e p) r) : Good G p r := by
  -- the derivatives of `G` and of `G'`
  have hd : ∀ (h : Matrix T d ℝ) (η : Q) (u : Matrix T d ℝ),
      fderiv ℝ G (p, h) (η, u) = fderiv ℝ G' (e p, h) (e η, u) := by
    intro h η u
    let e' : (Q × Matrix T d ℝ) ≃L[ℝ] (Q' × Matrix T d ℝ) :=
      e.prodCongr (ContinuousLinearEquiv.refl ℝ _)
    have h1 : G = G' ∘ e' := funext fun z => hG z.1 z.2
    rw [h1]
    exact DFunLike.congr_fun (e'.comp_right_fderiv (f := G') (x := (p, h))) (η, u)
  refine ⟨?_, le_trans ?_ hg.finrank_le⟩
  · obtain ⟨h, hh⟩ := hg.exists_injective
    refine ⟨h, fun u hu => hh u ?_⟩
    rw [hd, map_zero] at hu
    exact hu
  · -- `(Z, η) ↦ (Z, e η)` maps `flatAfter G p` into `flatAfter G' (e p)`, one-to-one
    let l : (Matrix d d ℝ × Q) →ₗ[ℝ] (Matrix d d ℝ × Q') :=
      LinearMap.id.prodMap (e : Q ≃ₗ[ℝ] Q').toLinearMap
    have hl : Function.Injective l := Function.Injective.prodMap Function.injective_id e.injective
    have hmap : ∀ z ∈ flatAfter G p, l z ∈ flatAfter G' (e p) :=
      fun z hz h => (hd h z.2 (h * z.1)).symm.trans (hz h)
    refine LinearMap.finrank_le_finrank_of_injective (f := l.restrict hmap) ?_
    exact fun a b hab => Subtype.ext (hl (congrArg Subtype.val hab))

omit [Fintype T] [DecidableEq d] in
/-- Helper: the hidden states after the first layer are those of the network of the later layers. -/
private theorem skiplessHidden_succ_thm (κ : Fin (L + 1) → LayerSpec T d) (ε : ℝ) (w : LayerWts κ)
    (h : Matrix T d ℝ) (j : Fin (L + 1)) :
    skiplessHidden κ ε w h j.succ = skiplessHidden (fun ℓ => κ ℓ.succ) ε (fun ℓ => w ℓ.succ)
      ((κ 0).out (w 0) (rmsNorm ε h)) j := by
  induction j using Fin.induction with
  | zero =>
    rw [skiplessHidden_zero, skiplessHidden_succ, Fin.castSucc_zero, skiplessHidden_zero]
  | succ j ih => rw [skiplessHidden_succ, skiplessHidden_succ, ← ih, Fin.succ_castSucc]

omit [DecidableEq d] in
/-- Helper: the network after its first hidden state is analytic. -/
private theorem analyticOnNhd_rest_thm (κ : Fin L → LayerSpec T d) {ε : ℝ} (hε : 0 < ε)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ) :
    AnalyticOnNhd ℝ (rest (dOut := dOut) κ ε) Set.univ := by
  classical
  have hw : ∀ ℓ, AnalyticOnNhd ℝ (fun z : (LayerWts κ × Matrix d dOut ℝ) × Matrix T d ℝ =>
      z.1.1 ℓ) Set.univ := fun ℓ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun ℓ => (κ ℓ).Wt) ℓ).analyticOnNhd _).comp
      (analyticOnNhd_fst.comp analyticOnNhd_fst (Set.mapsTo_univ _ _)) (Set.mapsTo_univ _ _)
  -- all hidden states are analytic, one after the other
  have hh : ∀ j, AnalyticOnNhd ℝ (fun z : (LayerWts κ × Matrix d dOut ℝ) × Matrix T d ℝ =>
      skiplessHidden κ ε z.1.1 z.2 j) Set.univ := by
    intro j
    induction j using Fin.induction with
    | zero =>
      simp only [skiplessHidden_zero]
      exact analyticOnNhd_snd
    | succ ℓ ih =>
      simp only [skiplessHidden_succ]
      have hc := (hκ ℓ).comp ((hw ℓ).prod ((analyticOnNhd_rmsNorm hε).comp ih
        (Set.mapsTo_univ _ _))) (Set.mapsTo_univ _ _)
      exact hc
  exact analyticOnNhd_matrix_mul
    ((analyticOnNhd_rmsNorm hε).comp (hh (Fin.last L)) (Set.mapsTo_univ _ _))
    (analyticOnNhd_snd.comp analyticOnNhd_fst (Set.mapsTo_univ _ _))

omit [Fintype T] [Fintype d] [Fintype dIn] in
/-- Helper: a `d × dOut` matrix of rank `d`. -/
private theorem exists_rank_eq_thm [Fintype d] (hOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ D : Matrix d dOut ℝ, D.rank = Fintype.card d := by
  classical
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hOut
  refine ⟨Matrix.of fun i o => if o = ι i then 1 else 0, ?_⟩
  refine Matrix.mulVec_surjective_iff_rank_eq_card.1
    (Matrix.mulVec_surjective_iff_exists_right_inverse.2
      ⟨Matrix.of fun o i => if o = ι i then 1 else 0, ?_⟩)
  ext i i'
  show ∑ o, (if o = ι i then (1 : ℝ) else 0) * (if o = ι i' then 1 else 0) = _
  rw [Finset.sum_eq_single_of_mem (ι i) (Finset.mem_univ _) fun o _ ho => by
    simp only [ho, ite_false, zero_mul]]
  simp only [ite_true, one_mul, ι.apply_eq_iff_eq, Matrix.one_apply]

omit [Fintype T] in
/-- Helper: a `dIn × d` matrix with a left inverse. -/
private theorem exists_embed_thm (hIn : Fintype.card d ≤ Fintype.card dIn) :
    ∃ (E : Matrix dIn d ℝ) (M : Matrix d dIn ℝ), M * E = 1 := by
  classical
  obtain ⟨ρ⟩ := Function.Embedding.nonempty_of_card_le hIn
  let E : Matrix dIn d ℝ := Matrix.of fun i j => if i = ρ j then 1 else 0
  refine ⟨E, Eᵀ, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, E, Matrix.of_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply,
    ρ.injective.eq_iff]

omit [Fintype T] [Fintype dOut] in
/-- Helper: **from the first hidden state to the input.** Let `p` be good for `G` with the number
`r`, and let `E` have the left inverse `M`. The directions `(E', η)` along which `G(p, x E)` does
not move for any input `x` form a space of dimension at most `r`. -/
private theorem finrank_le_of_good_thm [Nonempty T] {Q : Type*} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {G : Q × Matrix T d ℝ → Matrix T dOut ℝ} {p : Q}
    {r : ℕ} (hg : Good G p r) {E : Matrix dIn d ℝ} {M : Matrix d dIn ℝ} (hM : M * E = 1)
    (V : Submodule ℝ (Matrix dIn d ℝ × Q))
    (hV : ∀ ξ ∈ V, ∀ x : Matrix T dIn ℝ, fderiv ℝ G (p, x * E) (ξ.2, x * ξ.1) = 0) :
    Module.finrank ℝ V ≤ r := by
  classical
  obtain ⟨h₁, hinj⟩ := hg.exists_injective
  -- `w E = 0` gives `w E' = 0`: the difference of the identities at `h₁ M + w` and at `h₁ M`
  have hker : ∀ ξ ∈ V, ∀ w : Matrix T dIn ℝ, w * E = 0 → w * ξ.1 = 0 := by
    intro ξ hξ w hw
    have e1 := hV ξ hξ (h₁ * M)
    have e2 := hV ξ hξ (h₁ * M + w)
    have e3 : h₁ * M * E = h₁ := by rw [Matrix.mul_assoc, hM, Matrix.mul_one]
    rw [Matrix.add_mul, hw, add_zero, e3, Matrix.add_mul] at e2
    rw [e3] at e1
    refine hinj _ ?_
    have e4 : ((0, w * ξ.1) : Q × Matrix T d ℝ)
        = (ξ.2, h₁ * M * ξ.1 + w * ξ.1) - (ξ.2, h₁ * M * ξ.1) :=
      Prod.ext (sub_self _).symm (add_sub_cancel_left _ _).symm
    rw [e4, map_sub, e1, e2, sub_zero]
  -- so `E' = E (M E')`
  have hEZ : ∀ ξ ∈ V, ξ.1 = E * (M * ξ.1) := by
    intro ξ hξ
    obtain ⟨t⟩ := ‹Nonempty T›
    obtain ⟨P, hPd⟩ : ∃ P : Matrix dIn dIn ℝ, P = 1 - E * M := ⟨_, rfl⟩
    have hP : P * E = 0 := by
      rw [hPd, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hM, Matrix.mul_one, sub_self]
    -- the input whose rows are all the row `i` of `P`
    have hPη : P * ξ.1 = 0 := by
      funext i
      have h1 := hker ξ hξ (rowsEq T (P i)) (by
        funext t'
        rw [Matrix.mul_apply_eq_vecMul]
        show P i ᵥ* E = 0
        rw [← Matrix.mul_apply_eq_vecMul, hP]
        rfl)
      have h2 := congrFun h1 t
      rw [Matrix.mul_apply_eq_vecMul] at h2 ⊢
      exact h2
    rw [hPd, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, Matrix.mul_assoc] at hPη
    exact hPη
  -- `(E', η) ↦ (M E', η)` maps `V` into `flatAfter G p`, one-to-one
  let l : (Matrix dIn d ℝ × Q) →ₗ[ℝ] (Matrix d d ℝ × Q) :=
    { toFun := fun ξ => (M * ξ.1, ξ.2)
      map_add' := fun a b => Prod.ext (Matrix.mul_add M a.1 b.1) rfl
      map_smul' := fun c a => Prod.ext (Matrix.mul_smul M c a.1) rfl }
  have hmap : ∀ ξ ∈ V, l ξ ∈ flatAfter G p := by
    intro ξ hξ h
    have e1 := hV ξ hξ (h * M)
    rw [Matrix.mul_assoc, hM, Matrix.mul_one, Matrix.mul_assoc] at e1
    exact e1
  refine le_trans ?_ hg.finrank_le
  refine LinearMap.finrank_le_finrank_of_injective (f := l.restrict hmap) ?_
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨ξ, hξ⟩ h0
  have h1 : l ξ = 0 := congrArg Subtype.val h0
  have h2 : M * ξ.1 = 0 := congrArg Prod.fst h1
  have h3 : ξ.2 = 0 := congrArg Prod.snd h1
  refine Subtype.ext (Prod.ext ?_ h3)
  show ξ.1 = 0
  rw [hEZ ξ hξ, h2, Matrix.mul_zero]

/-! ### The theorems -/

/-- **The readout:** if `D` has rank `d`, then `D` is good for the network `h ↦ N(h) D`, with the
number `d (d - 1)/2`. -/
theorem good_readout [Nonempty T] {ε : ℝ} (hε : 0 < ε) {D : Matrix d dOut ℝ}
    (hD : D.rank = Fintype.card d) :
    Good (fun z : Matrix d dOut ℝ × Matrix T d ℝ => rmsNorm ε z.2 * z.1) D
      (Fintype.card d * (Fintype.card d - 1) / 2) := by
  -- the readout as a network of `Skips` without blocks
  let A : Arch T d 0 := ⟨fun _ => Empty, fun _ => Empty, fun _ _ => 0, rmsNorm ε⟩
  let θ : Params A Empty dOut := ⟨0, fun _ => 0, fun _ => 0, D⟩
  refine ⟨⟨0, fun u hu => ?_⟩, ?_⟩
  · -- `(𝐃N(h) u) D = 0` gives `𝐃N(h) u = 0`, so `u = 0`
    obtain ⟨R, hR⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1
      (Matrix.mulVec_surjective_iff_rank_eq_card.2 hD)
    have hu' := (fderiv_readout_thm hε D 0 0 u).symm.trans hu
    rw [Matrix.mul_zero, add_zero] at hu'
    have e := congrArg (· * R) hu'
    simp only [Matrix.mul_assoc, hR, Matrix.mul_one, Matrix.zero_mul] at e
    exact injective_fderiv_rmsNorm hε 0 (e.trans (map_zero _).symm)
  · -- `Z` is antisymmetric, and `D' = -Z D`
    have hclaim : ∀ z ∈ flatAfter (fun z : Matrix d dOut ℝ × Matrix T d ℝ =>
        rmsNorm ε z.2 * z.1) D, z.1 ∈ antisymmetric d ∧ z.2 = -(z.1 * D) := by
      intro z hz
      have hflat : SuffixFlat A θ (Fin.last 0) z.1 ⟨0, fun _ => 0, fun _ => 0, z.2⟩ := by
        intro h
        rw [fderiv_suffix_last_of_differentiable A θ (differentiable_rmsNorm hε),
          fderiv_params_suffix_last_eq_mul A θ]
        exact (fderiv_readout_thm hε D z.2 h (h * z.1)).symm.trans (hz h)
      obtain ⟨X, hXL, hXa, -, hXD⟩ := claimRMS_last A θ hε rfl hD _ _ hflat
      rw [← hXL]
      exact ⟨hXa _ le_rfl, hXD⟩
    -- so `(Z, D') ↦ Z` is one-to-one, into the antisymmetric matrices
    let l : flatAfter (fun z : Matrix d dOut ℝ × Matrix T d ℝ => rmsNorm ε z.2 * z.1) D
        →ₗ[ℝ] antisymmetric d :=
      (LinearMap.fst ℝ _ _ ∘ₗ Submodule.subtype _).codRestrict _ fun z => (hclaim z.1 z.2).1
    rw [← finrank_antisymmetric]
    refine LinearMap.finrank_le_finrank_of_injective (f := l) ?_
    refine (injective_iff_map_eq_zero l).2 fun z hz => ?_
    have h1 : z.1.1 = 0 := congrArg Subtype.val hz
    refine Subtype.ext (Prod.ext h1 ?_)
    rw [(hclaim z.1 z.2).2, h1, Matrix.zero_mul, neg_zero]
    rfl

/-- **All layers, one after the other:** if every layer has `LayerData` with the number
`d (d - 1)/2 + s_ℓ`, then some weights of the layers and some readout are good, with the number
`(L + 1) d (d - 1)/2 + ∑ s_ℓ`. -/
theorem exists_good_rest [Nonempty T] (κ : Fin L → LayerSpec T d) (sym : Fin L → ℕ) {ε : ℝ}
    (hε : 0 < ε) (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hdata : ∀ ℓ, Nonempty (LayerData (κ ℓ) ε
      (Fintype.card d * (Fintype.card d - 1) / 2 + sym ℓ))) :
    ∃ p : LayerWts κ × Matrix d dOut ℝ, Good (rest κ ε) p
      ((L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + ∑ ℓ, sym ℓ) := by
  induction L with
  | zero =>
    -- no layers: the readout, and a space of weights with one point
    obtain ⟨D, hD⟩ := exists_rank_eq_thm hOut
    have hu : Unique (LayerWts κ) := Pi.uniqueOfIsEmpty _
    refine ⟨(0, D), ?_⟩
    have h := Good.of_equiv_thm (ContinuousLinearEquiv.uniqueProd ℝ (Matrix d dOut ℝ) (LayerWts κ))
      (G := rest κ ε) (p := (0, D)) (fun p h => ?_) (good_readout (T := T) hε hD)
    · simpa using h
    · show rmsNorm ε (skiplessHidden κ ε p.1 h 0) * p.2 = rmsNorm ε h * p.2
      rw [skiplessHidden_zero]
  | succ L ih =>
    -- good weights of the later layers and of the readout
    obtain ⟨p, hp⟩ := ih (fun ℓ => κ ℓ.succ) (fun ℓ => sym ℓ.succ) (fun ℓ => hκ ℓ.succ)
      fun ℓ => hdata ℓ.succ
    -- the first layer in front
    obtain ⟨D₀⟩ := hdata 0
    obtain ⟨q, hq⟩ := hp.exists_prepend hε D₀ (hκ 0)
      (analyticOnNhd_rest_thm (fun ℓ => κ ℓ.succ) hε fun ℓ => hκ ℓ.succ)
    -- the weights of all layers are those of the first one and those of the later ones
    let e : (LayerWts κ × Matrix d dOut ℝ) ≃L[ℝ]
        ((κ 0).Wt × (LayerWts (fun ℓ : Fin L => κ ℓ.succ) × Matrix d dOut ℝ)) :=
      ((Fin.consEquivL ℝ fun ℓ => (κ ℓ).Wt).symm.prodCongr
        (ContinuousLinearEquiv.refl ℝ (Matrix d dOut ℝ))).trans
          (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)
    refine ⟨e.symm (q, p), ?_⟩
    have h := Good.of_equiv_thm e (G := rest κ ε) (p := e.symm (q, p)) (fun p h => ?_)
      ((e.apply_symm_apply (q, p)).symm ▸ hq)
    · -- the numbers add up
      refine ⟨h.exists_injective, h.finrank_le.trans (le_of_eq ?_)⟩
      rw [Fin.sum_univ_succ]
      ring
    · show rmsNorm ε (skiplessHidden κ ε p.1 h (Fin.last L).succ) * p.2 = _
      rw [skiplessHidden_succ_thm]
      rfl

/-- **The lower bound,** at some weights: the flat directions of the network without skips form a
space of dimension at most `(L + 1) d (d - 1)/2 + ∑ s_ℓ`. -/
theorem exists_finrank_flatOn_skiplessFam_le [Nonempty T] (κ : Fin L → LayerSpec T d)
    (sym : Fin L → ℕ) {ε : ℝ} (hε : 0 < ε) (hIn : Fintype.card d ≤ Fintype.card dIn)
    (hOut : Fintype.card d ≤ Fintype.card dOut)
    (hκ : ∀ ℓ, AnalyticOnNhd ℝ (fun p : (κ ℓ).Wt × Matrix T d ℝ => (κ ℓ).out p.1 p.2) Set.univ)
    (hdata : ∀ ℓ, Nonempty (LayerData (κ ℓ) ε
      (Fintype.card d * (Fintype.card d - 1) / 2 + sym ℓ))) :
    ∃ θ : NetParams d dIn dOut (LayerWts κ), Module.finrank ℝ (flatOn (skiplessFam κ ε) θ)
      ≤ (L + 1) * (Fintype.card d * (Fintype.card d - 1) / 2) + ∑ ℓ, sym ℓ := by
  obtain ⟨p, hp⟩ := exists_good_rest (dOut := dOut) κ sym hε hOut hκ hdata
  obtain ⟨E, M, hM⟩ := exists_embed_thm (d := d) hIn
  refine ⟨(E, p), finrank_le_of_good_thm hp hM (flatOn (skiplessFam κ ε) (E, p)) ?_⟩
  -- the chain rule: the parameters `(E, p)` enter through `(p, x E)`
  intro ξ hξ x
  have h1 := mem_flatOn.1 hξ x
  let l : (Matrix dIn d ℝ × (LayerWts κ × Matrix d dOut ℝ))
      →L[ℝ] ((LayerWts κ × Matrix d dOut ℝ) × Matrix T d ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun θ => (θ.2, x * θ.1)
        map_add' := fun a b => Prod.ext rfl (Matrix.mul_add x a.1 b.1)
        map_smul' := fun c a => Prod.ext rfl (Matrix.mul_smul x c a.1) }
  have hG : HasFDerivAt (rest (dOut := dOut) κ ε) (fderiv ℝ (rest κ ε) (p, x * E)) (l (E, p)) :=
    (analyticOnNhd_rest_thm κ hε hκ (p, x * E) (Set.mem_univ _)).differentiableAt.hasFDerivAt
  have h2 := (hG.comp (E, p) l.hasFDerivAt).fderiv
  exact (DFunLike.congr_fun h2 ξ).symm.trans h1

end Diffusion
