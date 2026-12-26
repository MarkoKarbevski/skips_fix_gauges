import Diffusion.Exact.Good
import Diffusion.Exact.Limit

/-!
# Theorem 5: the hidden states after the first layer fill open sets

Paper, Appendix B.5: "Step 1 also uses that the states of two tokens after the first layer fill an
open set, for two target tokens and for a target token and a text token. […] if all heads of one
token give almost all their weight to one text token, and all heads of the other to another text
token, the two states move with the states of these two text tokens."

* `exists_open_text`: the embedded rows of a text token fill an open set.
* `exists_open_text_state`, `exists_open_target_states`: the states of a target token and a text
  token, and of two target tokens, fill an open set together, for suitable attention weights.

For other files: `exists_rmsRow_eq`, `exists_lnRow_eq`, `exists_lnDir_eq` (the images of RMSNorm, of
LayerNorm and of its derivative), `exists_isOpen_subset_image` (the image of an open set under a map
with a derivative that is onto), `isWeights_single`, `exists_isWeights_of_sees`, `isWeights_update`
(attention weights), `state₁_of_single` (the state of a token that attends to one token), `Rich.ne`
(the tokens of a rich layout are different).
-/

namespace Diffusion.Qwen21.Design

open Matrix
open scoped Matrix.Norms.Elementwise

variable {N : Design} [NeZero N.B] {θ : N.Wts} {Λ : Layout} {T : Type*} {t : T → ℝ}

/-! ### The image of RMSNorm and LayerNorm -/

section Norms

variable {d : Type*} [Fintype d]

/-- **The image of RMSNorm:** every row `u` with `‖u‖² < d` is the RMSNorm of a row. -/
theorem exists_rmsRow_eq {ε : ℝ} (hε : 0 < ε) {u : d → ℝ}
    (hu : u ⬝ᵥ u / (Fintype.card d : ℝ) < 1) : ∃ v : d → ℝ, Skips.rmsRow ε v = u := by
  set q := u ⬝ᵥ u / (Fintype.card d : ℝ) with hq
  have h1 : 0 < 1 - q := by linarith
  have h2 := Real.sqrt_pos.2 h1
  have h3 := Real.sqrt_pos.2 hε
  refine ⟨(Real.sqrt ε / Real.sqrt (1 - q)) • u, ?_⟩
  -- the number under the root
  have h4 : ((Real.sqrt ε / Real.sqrt (1 - q)) • u) ⬝ᵥ ((Real.sqrt ε / Real.sqrt (1 - q)) • u)
      / (Fintype.card d : ℝ) + ε = ε / (1 - q) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_div_assoc,
      ← hq, div_mul_div_comm, Real.mul_self_sqrt hε.le, Real.mul_self_sqrt h1.le]
    field_simp
    ring
  rw [Skips.rmsRow, h4, Real.sqrt_div hε.le, smul_smul, inv_mul_cancel₀ (div_pos h3 h2).ne',
    one_smul]

variable [DecidableEq d]

/-- A row times a diagonal matrix: `v [s] = v ⊙ s`. -/
theorem vecMul_diagonal_eq_mul (v s : d → ℝ) : v ᵥ* diagonal s = v * s :=
  funext fun a => vecMul_diagonal v s a

/-- The matrix that subtracts the mean is a projection: `P P = P`. -/
theorem centering_mul_centering : centering d * centering d = centering d := by
  rcases isEmpty_or_nonempty d with hd | hd
  · exact Subsingleton.elim _ _
  have hd0 : (Fintype.card d : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 : (Matrix.of fun _ _ => 1 : Matrix d d ℝ) * (Matrix.of fun _ _ => 1)
      = (Fintype.card d : ℝ) • Matrix.of fun _ _ => 1 := by
    ext i j
    simp [Matrix.mul_apply]
  rw [centering, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul, smul_smul, mul_assoc,
    inv_mul_cancel₀ hd0, mul_one, sub_self, sub_zero]

/-- **The image of LayerNorm:** every row `y = y P` with `‖y‖² < d` is the LayerNorm of a row. -/
theorem exists_lnRow_eq {ε : ℝ} (hε : 0 < ε) {y : d → ℝ} (hP : y ᵥ* centering d = y)
    (hy : y ⬝ᵥ y / (Fintype.card d : ℝ) < 1) : ∃ x : d → ℝ, lnRow ε x = y := by
  rcases isEmpty_or_nonempty d with hd | hd
  · exact ⟨y, Subsingleton.elim _ _⟩
  obtain ⟨v, hv⟩ := exists_rmsRow_eq hε hy
  -- `v` is a multiple of `y`, so it is centered
  have hq : 0 < v ⬝ᵥ v / (Fintype.card d : ℝ) + ε :=
    add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
      (Nat.cast_nonneg _)) hε
  have h1 : v = Real.sqrt (v ⬝ᵥ v / (Fintype.card d : ℝ) + ε) • y := by
    rw [← hv, Skips.rmsRow, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hq).ne', one_smul]
  refine ⟨v, ?_⟩
  rw [lnRow_eq_centering, ← hv]
  congr 1
  rw [h1, smul_vecMul, hP]

/-- **The derivative of LayerNorm is onto** the centered rows. -/
theorem exists_lnDir_eq {ε : ℝ} (hε : 0 < ε) (h z : d → ℝ) :
    ∃ h' : d → ℝ, lnDir ε h h' = z ᵥ* centering d := by
  rcases isEmpty_or_nonempty d with hd | hd
  · exact ⟨z, Subsingleton.elim _ _⟩
  have hn : (0 : ℝ) < Fintype.card d := by exact_mod_cast Fintype.card_pos
  have hPP : ∀ x : d → ℝ, (x ᵥ* centering d) ᵥ* centering d = x ᵥ* centering d := fun x => by
    rw [vecMul_vecMul, centering_mul_centering]
  set y := h ᵥ* centering d with hy
  set w := z ᵥ* centering d with hw
  have hq : 0 < y ⬝ᵥ y / (Fintype.card d : ℝ) + ε :=
    add_pos_of_nonneg_of_pos (div_nonneg (Finset.sum_nonneg fun i _ => mul_self_nonneg (y i))
      hn.le) hε
  set q := y ⬝ᵥ y / (Fintype.card d : ℝ) + ε with hqdef
  have hs := Real.sqrt_pos.2 hq
  -- the row `√q (w + λ y)` with `λ = ⟨y, w⟩ / (d ε)`
  refine ⟨Real.sqrt q • (w + (y ⬝ᵥ w / (Fintype.card d * ε)) • y), ?_⟩
  rw [lnDir_eq hε, ← hy, ← hqdef, smul_vecMul, add_vecMul, smul_vecMul, hw, hy, hPP, hPP, ← hy,
    ← hw]
  have h1 : y ⬝ᵥ (Real.sqrt q • (w + (y ⬝ᵥ w / (Fintype.card d * ε)) • y))
      / (Fintype.card d : ℝ) / q = Real.sqrt q * (y ⬝ᵥ w / (Fintype.card d * ε)) := by
    rw [dotProduct_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h2 : y ⬝ᵥ y = Fintype.card d * (q - ε) := by
      rw [hqdef]
      field_simp
      ring
    rw [h2]
    field_simp
    ring
  rw [h1, smul_add, smul_smul, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

end Norms

/-! ### Images of open sets -/

section Images

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The image of an open set:** if the derivative of a map is onto at a point of the open set `O`,
the image of `O` contains a nonempty open set. -/
theorem exists_isOpen_subset_image {f : E → F} {f' : E →L[ℝ] F} {a : E}
    (hf : HasStrictFDerivAt f f' a) (h : Function.Surjective f') {O : Set E} (hO : IsOpen O)
    (ha : a ∈ O) : ∃ O' : Set F, IsOpen O' ∧ O'.Nonempty ∧ ∀ y ∈ O', ∃ x ∈ O, f x = y := by
  have h1 : f '' O ∈ nhds (f a) := by
    rw [← hf.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 h)]
    exact Filter.image_mem_map (hO.mem_nhds ha)
  exact ⟨interior (f '' O), isOpen_interior, ⟨f a, mem_interior_iff_mem_nhds.2 h1⟩,
    fun y hy => interior_subset hy⟩

end Images

/-! ### The text -/

omit [NeZero N.B] in
/-- **The embedded rows of a text token** fill an open set, if `[γ] T_1` has rank `d` and `T_2` is
invertible. -/
theorem exists_open_text (hN : N.InScope)
    (h₁ : Function.Surjective fun u : Fin N.text → ℝ =>
      u ᵥ* (diagonal (fun a => θ (.gain a)) * mT₁ θ)) (h₂ : IsUnit (mT₂ θ)) :
    ∃ O : Set (Fin N.d → ℝ), IsOpen O ∧ O.Nonempty ∧ ∀ c ∈ O, ∃ e : Fin N.text → ℝ,
      textRow θ e = c := by
  set M := diagonal (fun a => θ (.gain a)) * mT₁ θ with hM
  -- the small rows, which are values of RMSNorm
  set U : Set (Fin N.text → ℝ) := {u | u ⬝ᵥ u / (Fintype.card (Fin N.text) : ℝ) < 1} with hU
  have hUo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  -- arbitrarily small numbers with `ρ'(s) ≠ 0`
  have hρ := hN.act.analytic
  have h3 : ∃ᶠ s in nhds (0 : ℝ), deriv N.act s ≠ 0 := by
    intro h0
    have h4 := hρ.deriv.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) (h0.mono fun s hs => not_not.1 hs)
    have h5 : Filter.Tendsto (deriv N.act) Filter.atTop (nhds 0) := by
      rw [show deriv N.act = fun _ => 0 from funext fun s => h4 (Set.mem_univ s)]
      exact tendsto_const_nhds
    exact zero_ne_one (tendsto_nhds_unique h5 hN.act.deriv_top)
  -- a small row `u₀` with `u₀ [γ] T_1 = (s, …, s)`
  obtain ⟨u₁, hu₁⟩ := h₁ 1
  obtain ⟨s, hs, hsU⟩ := (h3.and_eventually (show ∀ᶠ s in nhds (0 : ℝ), s • u₁ ∈ U from
    (continuous_id.smul continuous_const).continuousAt.eventually_mem (hUo.mem_nhds (by
      show ((0 : ℝ) • u₁) ⬝ᵥ ((0 : ℝ) • u₁) / _ < 1
      simp)))).exists
  -- the map `u ↦ ρ(u [γ] T_1) T_2` and its derivative at `u₀`
  have hz : (s • u₁) ᵥ* M = fun _ => s := by
    rw [smul_vecMul, show u₁ ᵥ* M = 1 from hu₁]
    funext j
    simp
  set A : (Fin N.text → ℝ) →L[ℝ] (Fin N.d → ℝ) := LinearMap.toContinuousLinearMap M.vecMulLinear
  set B : (Fin N.d → ℝ) →L[ℝ] (Fin N.d → ℝ) :=
    LinearMap.toContinuousLinearMap (mT₂ θ).vecMulLinear
  have hact : HasStrictFDerivAt (fun z : Fin N.d → ℝ => fun i => N.act (z i))
      (ContinuousLinearMap.pi fun i => deriv N.act s •
        (ContinuousLinearMap.proj i : (Fin N.d → ℝ) →L[ℝ] ℝ)) (A (s • u₁)) := by
    refine hasStrictFDerivAt_pi.2 fun i => ?_
    have h5 : HasStrictDerivAt N.act (deriv N.act s) (A (s • u₁) i) := by
      have h6 : A (s • u₁) i = s := congrFun hz i
      rw [h6]
      exact ((hρ s (Set.mem_univ s)).hasStrictDerivAt)
    exact h5.comp_hasStrictFDerivAt (A (s • u₁))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N.d => ℝ) i).hasStrictFDerivAt
  have hder := (B.hasStrictFDerivAt.comp (s • u₁) (hact.comp (s • u₁) A.hasStrictFDerivAt))
  obtain ⟨O, hO, hne, h⟩ := exists_isOpen_subset_image hder (by
    -- the derivative is onto
    intro c
    obtain ⟨c₁, hc₁⟩ := (vecMul_surjective_iff_isUnit.2 h₂) c
    obtain ⟨u, hu⟩ := h₁ ((deriv N.act s)⁻¹ • c₁)
    refine ⟨u, ?_⟩
    show (fun i => deriv N.act s * (u ᵥ* M) i) ᵥ* mT₂ θ = c
    rw [show (u ᵥ* M) = _ from hu]
    rw [← hc₁]
    congr 1
    funext i
    simp [hs]) hUo hsU
  refine ⟨O, hO, hne, fun c hc => ?_⟩
  obtain ⟨u, hu, huc⟩ := h c hc
  obtain ⟨e, he⟩ := exists_rmsRow_eq hN.εt_pos hu
  refine ⟨e, ?_⟩
  rw [← huc, textRow, he]
  show (fun i => N.act (((u * fun a => θ (.gain a)) ᵥ* mT₁ θ) i)) ᵥ* mT₂ θ
    = (fun i => N.act ((u ᵥ* M) i)) ᵥ* mT₂ θ
  rw [hM, ← vecMul_vecMul, vecMul_diagonal_eq_mul]

/-! ### Attention weights -/

/-- **All the weight on one visible token** gives attention weights. -/
theorem isWeights_single {Q : Type*} [Fintype Q] [DecidableEq Q] {sees : Q → Prop} {q : Q}
    (hq : sees q) : IsWeights sees (Pi.single q (1 : ℝ)) :=
  ⟨fun _ hq' => Pi.single_eq_of_ne (fun e => hq' (by rwa [e])) _,
    fun _ => (Finset.sum_pi_single' q 1 _).trans (by simp)⟩

/-- **There are attention weights** for every set of visible tokens. -/
theorem exists_isWeights_of_sees {Q : Type*} [Fintype Q] (sees : Q → Prop) :
    ∃ w : Q → ℝ, IsWeights sees w := by
  classical
  by_cases h : ∃ q, sees q
  · exact ⟨_, isWeights_single h.choose_spec⟩
  · exact ⟨0, fun _ _ => rfl, fun h' => absurd h' h⟩

omit [NeZero N.B] in
/-- **Attention weights stay attention weights,** if those of one token `r` are replaced by others,
for all heads. -/
theorem isWeights_update {π : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ}
    (hπ : ∀ r i, IsWeights (Λ.sees r) (π r i)) (r : Fin Λ.n) {w : Fin N.H → Fin Λ.n → ℝ}
    (hw : ∀ i, IsWeights (Λ.sees r) (w i)) :
    ∀ r' i, IsWeights (Λ.sees r') (Function.update π r w r' i) := by
  intro r' i
  rcases eq_or_ne r' r with rfl | h
  · rw [Function.update_self]
    exact hw i
  · rw [Function.update_of_ne h]
    exact hπ r' i

/-! ### The states for attention to one token -/

/-- **The state of a token that attends to one token** `q` in all heads of the first layer. -/
theorem state₁_of_single (u : Tokens N Λ.n) (t : ℝ) {π : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ}
    {r q : Fin Λ.n} (hπ : ∀ i, π r i = Pi.single q 1) :
    state₁ θ Λ u t π r = rows θ Λ u r + (lnRow N.ε (rows θ Λ u q) * scale θ 0 (time Λ t q))
      ᵥ* ∑ i, headGate θ 0 i (gates θ 1 (time Λ t r)) := by
  rw [state₁]
  congr 1
  funext a
  rw [vecMul_sum, Finset.sum_apply, Pi.mul_apply, heads, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [headGate, ← vecMul_vecMul, vecMul_diagonal, ← vecMul_vecMul, hπ,
    Fintype.sum_eq_single q fun q' hq' => by rw [Pi.single_eq_of_ne hq', zero_smul],
    Pi.single_eq_same, one_smul]
  rfl

omit [NeZero N.B] in
/-- **The states of an image token** `x E + ((ln c ⊙ s₀) K)` with `c` in an open set fill an open
set, if the derivative is onto. -/
private theorem exists_open_image (hε : 0 < N.ε) {K : Matrix (Fin N.d) (Fin N.d) ℝ}
    {s : Fin N.d → ℝ} (h : ∀ y : Fin N.d → ℝ, ∃ (w : Fin N.dIn → ℝ) (z : Fin N.d → ℝ),
      y = w ᵥ* mE θ + (z ᵥ* centering (Fin N.d) * s) ᵥ* K)
    {O : Set (Fin N.d → ℝ)} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ O' : Set (Fin N.d → ℝ), IsOpen O' ∧ O'.Nonempty ∧ ∀ y ∈ O', ∃ (x : Fin N.dIn → ℝ),
      ∃ c ∈ O, x ᵥ* mE θ + (lnRow N.ε c * s) ᵥ* K = y := by
  obtain ⟨c₀, hc₀⟩ := hne
  have hln : ContDiff ℝ ⊤ (lnRow N.ε : (Fin N.d → ℝ) → Fin N.d → ℝ) :=
    contDiff_lnRow_of hε contDiff_id
  -- the map as a sum of two maps
  set A : (Fin N.dIn → ℝ) →L[ℝ] (Fin N.d → ℝ) :=
    LinearMap.toContinuousLinearMap (mE θ).vecMulLinear
  set B : (Fin N.d → ℝ) →L[ℝ] (Fin N.d → ℝ) :=
    LinearMap.toContinuousLinearMap (diagonal s * K).vecMulLinear
  have hB : ∀ c, B c = (c * s) ᵥ* K := fun c => by
    show c ᵥ* (diagonal s * K) = _
    rw [← vecMul_vecMul, vecMul_diagonal_eq_mul]
  have h1 : HasStrictFDerivAt (lnRow N.ε) (fderiv ℝ (lnRow N.ε) c₀) c₀ :=
    hln.contDiffAt.hasStrictFDerivAt_fderiv (by simp)
  have h2 : HasStrictFDerivAt (fun p : (Fin N.dIn → ℝ) × (Fin N.d → ℝ) => A p.1 + B (lnRow N.ε p.2))
      (A.comp (ContinuousLinearMap.fst ℝ _ _)
        + (B.comp (fderiv ℝ (lnRow N.ε) c₀)).comp (ContinuousLinearMap.snd ℝ _ _)) (0, c₀) :=
    (A.hasStrictFDerivAt.comp (0, c₀) hasStrictFDerivAt_fst).add
      (HasStrictFDerivAt.comp (g := fun c => B (lnRow N.ε c)) (0, c₀)
        (B.hasStrictFDerivAt.comp c₀ h1) hasStrictFDerivAt_snd)
  obtain ⟨O', hO', hne', h3⟩ := exists_isOpen_subset_image h2 (O := Set.univ ×ˢ O) (by
    intro y
    obtain ⟨w, z, hy⟩ := h y
    obtain ⟨c', hc'⟩ := exists_lnDir_eq hε c₀ z
    refine ⟨(w, c'), ?_⟩
    show A w + B (lnDir N.ε c₀ c') = y
    rw [hB, hc', hy]
    rfl) (isOpen_univ.prod hO) ⟨Set.mem_univ _, hc₀⟩
  refine ⟨O', hO', hne', fun y hy => ?_⟩
  obtain ⟨p, hp, hpy⟩ := h3 y hy
  refine ⟨p.1, p.2, hp.2, ?_⟩
  rw [← hpy, hB]
  rfl

omit [NeZero N.B] in
/-- **The states of a text token** `c + ((ln c ⊙ s₀) K)` with `c` in an open set fill an open set,
if the derivative at `c = 0` is invertible. -/
private theorem exists_open_self (hε : 0 < N.ε) {K : Matrix (Fin N.d) (Fin N.d) ℝ}
    {s : Fin N.d → ℝ}
    (h : IsUnit (1 + (Real.sqrt N.ε)⁻¹ • (centering (Fin N.d) * diagonal s * K)))
    {O : Set (Fin N.d → ℝ)} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ O' : Set (Fin N.d → ℝ), IsOpen O' ∧ O'.Nonempty ∧ ∀ y ∈ O',
      ∃ c ∈ O, c + (lnRow N.ε c * s) ᵥ* K = y := by
  set F : (Fin N.d → ℝ) → Fin N.d → ℝ := fun c => c + (lnRow N.ε c * s) ᵥ* K with hF
  have hln : ContDiff ℝ ⊤ (lnRow N.ε : (Fin N.d → ℝ) → Fin N.d → ℝ) :=
    contDiff_lnRow_of hε contDiff_id
  have hFs : ContDiff ℝ ⊤ F := contDiff_id.add
    (contDiff_vecMul_of (hln.mul contDiff_const) fun _ _ => contDiff_const)
  -- the derivative as a matrix, and its determinant
  set J : (Fin N.d → ℝ) → Matrix (Fin N.d) (Fin N.d) ℝ :=
    fun c => Matrix.of fun i j => fderiv ℝ F c (Pi.single i 1) j with hJ
  have hJF : ∀ c c', fderiv ℝ F c c' = c' ᵥ* J c := fun c c' => by
    conv_lhs => rw [pi_eq_sum_univ' c']
    rw [map_sum]
    funext j
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rfl
  have hdet : ContDiff ℝ ⊤ fun c => (J c).det := by
    simp only [det_apply]
    refine ContDiff.sum fun σ _ => ContDiff.const_smul _ (contDiff_prod fun i _ => ?_)
    exact contDiff_pi.1 (((hFs.fderiv_right (m := ⊤) le_top)).clm_apply contDiff_const) i
  -- at `c = 0` the derivative is invertible
  have h0 : J 0 = 1 + (Real.sqrt N.ε)⁻¹ • (centering (Fin N.d) * diagonal s * K) := by
    have h1 : HasFDerivAt F (ContinuousLinearMap.id ℝ _
        + (LinearMap.toContinuousLinearMap (diagonal s * K).vecMulLinear).comp
          (fderiv ℝ (lnRow N.ε) 0)) 0 := by
      refine (hasFDerivAt_id _).add ?_
      have h2 := (LinearMap.toContinuousLinearMap (diagonal s * K).vecMulLinear).hasFDerivAt.comp 0
        ((hln.differentiable (by simp)) 0).hasFDerivAt
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun c => ?_)
      show (lnRow N.ε c * s) ᵥ* K = lnRow N.ε c ᵥ* (diagonal s * K)
      rw [← vecMul_vecMul, vecMul_diagonal_eq_mul]
    have h2 : ∀ c', c' ᵥ* J 0
        = c' ᵥ* (1 + (Real.sqrt N.ε)⁻¹ • (centering (Fin N.d) * diagonal s * K)) := by
      intro c'
      rw [← hJF, h1.fderiv]
      show c' + lnDir N.ε 0 c' ᵥ* (diagonal s * K) = _
      rw [lnDir_eq hε, zero_vecMul]
      simp only [zero_dotProduct, zero_div, sub_zero, zero_add, smul_zero]
      rw [vecMul_add, vecMul_one, vecMul_smul, smul_vecMul, Matrix.mul_assoc, vecMul_vecMul]
    ext i j
    have h3 := congrFun (h2 (Pi.single i 1)) j
    rwa [single_one_vecMul, single_one_vecMul] at h3
  -- so there is a point of `O` at which it is invertible
  obtain ⟨c, hc, hcd⟩ : ∃ c ∈ O, (J c).det ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨c₀, hc₀⟩ := hne
    have h1 := contDiff_omega_iff_analyticOnNhd.1 hdet
    have h2 := h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ c₀) (Filter.eventually_of_mem (hO.mem_nhds hc₀) hall) (Set.mem_univ 0)
    simp only [h0, Pi.zero_apply] at h2
    exact ((isUnit_iff_isUnit_det _).1 h).ne_zero h2
  obtain ⟨O', hO', hne', h3⟩ := exists_isOpen_subset_image
    (hFs.contDiffAt.hasStrictFDerivAt_fderiv (x := c) (by simp)) (fun y => by
      refine ⟨y ᵥ* (J c)⁻¹, ?_⟩
      rw [hJF, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hcd), vecMul_one]) hO hc
  exact ⟨O', hO', hne', h3⟩

/-! ### The two theorems on pairs -/

omit [NeZero N.B] in
/-- The tokens of a rich layout are different. -/
theorem _root_.Diffusion.Qwen21.Rich.ne (R : Rich Λ) : R.s 1 ≠ R.s 0 ∧ (∀ a i, R.r a ≠ R.s i)
    ∧ ∀ a a', a ≠ a' → R.r a ≠ R.r a' := by
  refine ⟨fun h => ?_, fun a i h => ?_, fun a a' ha h => ha ?_⟩
  · have h1 := R.pos_text 0
    rw [h] at h1
    omega
  · have h1 := R.target a
    rw [h, R.text i] at h1
    cases h1
  · -- the positions on the axes `1` and `2`
    have h1 := congrFun R.pos_height 1
    have h2 := congrFun R.pos_height 2
    have h3 := congrFun R.pos_width 1
    have h4 := congrFun R.pos_width 2
    simp at h1 h2 h3 h4
    have h5 := congrArg (fun q => Λ.pos q 1) h
    have h6 := congrArg (fun q => Λ.pos q 2) h
    fin_cases a <;> fin_cases a' <;> simp at h5 h6 ⊢ <;> omega

/-- **The states of a target token and a text token** after the first layer fill an open set. -/
theorem exists_open_text_state (hN : N.InScope) (R : Rich Λ) (good : Good θ t) (j : T) (a : Fin 3)
    (i : Fin 2) : ∃ O : Set ((Fin N.d → ℝ) × (Fin N.d → ℝ)), IsOpen O ∧ O.Nonempty ∧ ∀ p ∈ O,
      ∃ (u : Tokens N Λ.n) (π : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ),
        (∀ r i, IsWeights (Λ.sees r) (π r i)) ∧ state₁ θ Λ u (t j) π (R.r a) = p.1
          ∧ state₁ θ Λ u (t j) π (R.s i) = p.2 := by
  classical
  -- the other text token
  obtain ⟨i', hi'⟩ : ∃ i' : Fin 2, R.s i' ≠ R.s i := by
    fin_cases i
    · exact ⟨1, R.ne.1⟩
    · exact ⟨0, R.ne.1.symm⟩
  obtain ⟨O, hO, hne, hOt⟩ := exists_open_text hN good.T_onto good.T₂_unit
  obtain ⟨O₁, hO₁, hne₁, h₁⟩ := exists_open_image hN.ε_pos (good.fill_image j) hO hne
  obtain ⟨O₂, hO₂, hne₂, h₂⟩ := exists_open_self hN.ε_pos good.fill_text hO hne
  refine ⟨O₁ ×ˢ O₂, hO₁.prod hO₂, hne₁.prod hne₂, fun p hp => ?_⟩
  obtain ⟨x, c, hc, hx⟩ := h₁ p.1 hp.1
  obtain ⟨c', hc', hx'⟩ := h₂ p.2 hp.2
  obtain ⟨e, rfl⟩ := hOt c hc
  obtain ⟨e', rfl⟩ := hOt c' hc'
  -- the weights: the target token attends to the other text token, the text token to itself
  choose π₀ hπ₀ using fun (r : Fin Λ.n) => exists_isWeights_of_sees (Λ.sees r)
  have hπ := isWeights_update (isWeights_update (π := fun r (_ : Fin N.H) => π₀ r)
    (fun r _ => hπ₀ r) (R.r a) (w := fun _ => Pi.single (R.s i') 1)
      fun _ => isWeights_single (R.sees_text a i')) (R.s i) (w := fun _ => Pi.single (R.s i) 1)
      fun _ => isWeights_single (R.sees_self i)
  refine ⟨fun q => (if q = R.s i then e' else e, x), _, hπ, ?_, ?_⟩
  · rw [state₁_of_single (q := R.s i') _ _ fun _ => by
      rw [Function.update_of_ne (R.ne.2.1 a i), Function.update_self], ← hx]
    simp only [rows, time, R.text, R.target, ite_true, hi', ite_false, reduceCtorEq]
    rfl
  · rw [state₁_of_single (q := R.s i) _ _ fun _ => by rw [Function.update_self], ← hx']
    simp only [rows, time, R.text, ite_true, ite_false, reduceCtorEq]
    rfl

/-- **The states of two target tokens** after the first layer fill an open set. -/
theorem exists_open_target_states (hN : N.InScope) (R : Rich Λ) (good : Good θ t) (j : T)
    {a a' : Fin 3} (ha : a ≠ a') :
    ∃ O : Set ((Fin N.d → ℝ) × (Fin N.d → ℝ)), IsOpen O ∧ O.Nonempty ∧ ∀ p ∈ O,
      ∃ (u : Tokens N Λ.n) (π : Fin Λ.n → Fin N.H → Fin Λ.n → ℝ),
        (∀ r i, IsWeights (Λ.sees r) (π r i)) ∧ state₁ θ Λ u (t j) π (R.r a) = p.1
          ∧ state₁ θ Λ u (t j) π (R.r a') = p.2 := by
  classical
  have hr := R.ne.2.2 a a' ha
  obtain ⟨O, hO, hne, hOt⟩ := exists_open_text hN good.T_onto good.T₂_unit
  obtain ⟨O₁, hO₁, hne₁, h₁⟩ := exists_open_image hN.ε_pos (good.fill_image j) hO hne
  refine ⟨O₁ ×ˢ O₁, hO₁.prod hO₁, hne₁.prod hne₁, fun p hp => ?_⟩
  obtain ⟨x, c, hc, hx⟩ := h₁ p.1 hp.1
  obtain ⟨x', c', hc', hx'⟩ := h₁ p.2 hp.2
  obtain ⟨e, rfl⟩ := hOt c hc
  obtain ⟨e', rfl⟩ := hOt c' hc'
  -- the weights: the two target tokens attend to different text tokens
  choose π₀ hπ₀ using fun (r : Fin Λ.n) => exists_isWeights_of_sees (Λ.sees r)
  have hπ := isWeights_update (isWeights_update (π := fun r (_ : Fin N.H) => π₀ r)
    (fun r _ => hπ₀ r) (R.r a) (w := fun _ => Pi.single (R.s 0) 1)
      fun _ => isWeights_single (R.sees_text a 0)) (R.r a') (w := fun _ => Pi.single (R.s 1) 1)
      fun _ => isWeights_single (R.sees_text a' 1)
  refine ⟨fun q => (if q = R.s 0 then e else e', if q = R.r a then x else x'), _, hπ, ?_, ?_⟩
  · rw [state₁_of_single (q := R.s 0) _ _ fun _ => by
      rw [Function.update_of_ne hr, Function.update_self], ← hx]
    simp only [rows, time, R.text, R.target, ite_true, ite_false, reduceCtorEq]
    rfl
  · rw [state₁_of_single (q := R.s 1) _ _ fun _ => by rw [Function.update_self], ← hx']
    simp only [rows, time, R.text, R.target, ite_true, R.ne.1, hr.symm, ite_false, reduceCtorEq]
    rfl

end Diffusion.Qwen21.Design
