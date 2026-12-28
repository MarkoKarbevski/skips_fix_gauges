import LSTM.Words.Network
import LSTM.Words.SkipDefs

/-!
# Networks that read words, with a skip at the first layer

Paper, Proposition 8 (b) and (c), for a first layer with the property `Block.ReadsWordsSkip`, and
any further layers, `Block`s with the properties of Theorem 1: "If the vocabulary is large enough,
with a bound that does not depend on `d_out`, then for almost all weights the number of redundant
parameters is `F dim 𝔤 + n_s` with the following changes. […] (b) If the first layer has a skip,
there are `d` more in the case (id), provided that a later layer has no skip or that the readout has
a bias. (c) If the network ends with a softmax and `d_out ≥ d + 1`, there are `d` more, and one more
if the readout has a bias."

* `exists_ae_funDimWords_wordRead_skip`: **Proposition 8 (b) and (c) for abstract blocks.** One
  bound on the vocabulary serves all numbers of outputs, with and without a softmax.
-/

namespace LSTM

open Matrix MeasureTheory HyperLatent LinearHybrid WordNetwork
open scoped Matrix.Norms.Elementwise

variable {d β : Type} [Fintype d] [DecidableEq d] [Fintype β] {L : ℕ}

namespace WordNetwork

/-! ### Shifts of the hidden states -/

/-- The product `A_0 ⋯ A_{ℓ-1}` of the skips before the hidden state `h_ℓ`, at the weights `w`. -/
def skipProd {n : ℕ} {b : Fin n → Block d} (A : ∀ ℓ, (b ℓ).Wt → Matrix d d ℝ) (w : BlockWts b) :
    Fin (n + 1) → Matrix d d ℝ :=
  Fin.induction 1 fun ℓ M => M * A ℓ (w ℓ)

/-- With one block without a skip the product of all skips is zero. -/
theorem skipProd_last_eq_zero {n : ℕ} {b : Fin n → Block d} (A : ∀ ℓ, (b ℓ).Wt → Matrix d d ℝ)
    (w : BlockWts b) (ℓ₀ : Fin n) (h : A ℓ₀ (w ℓ₀) = 0) : skipProd A w (Fin.last n) = 0 := by
  have key : ∀ m : Fin (n + 1), ℓ₀.succ ≤ m → skipProd A w m = 0 := by
    intro m
    induction m using Fin.induction with
    | zero => exact fun hm => absurd hm (Fin.succ_pos ℓ₀).not_ge
    | succ m ih =>
      intro hm
      show skipProd A w m.castSucc * A m (w m) = 0
      rcases (Fin.succ_le_succ_iff.1 hm).eq_or_lt with e | hlt
      · rw [← e, h, Matrix.mul_zero]
      · rw [ih (Fin.succ_le_castSucc_iff.2 hlt), Matrix.zero_mul]
  exact key _ (Fin.le_last _)

/-- If all skips are invertible, so is their product. -/
theorem isUnit_det_skipProd {n : ℕ} {b : Fin n → Block d} (A : ∀ ℓ, (b ℓ).Wt → Matrix d d ℝ)
    (w : BlockWts b) (h : ∀ ℓ, IsUnit (A ℓ (w ℓ)).det) (m : Fin (n + 1)) :
    IsUnit (skipProd A w m).det := by
  induction m using Fin.induction with
  | zero =>
    show IsUnit (1 : Matrix d d ℝ).det
    rw [Matrix.det_one]
    exact isUnit_one
  | succ m ih =>
    show IsUnit (skipProd A w m.castSucc * A m (w m)).det
    rw [Matrix.det_mul]
    exact ih.mul (h m)

/-- The motion of the bias that takes back the row `v D`, where `D` stands for the rows of the
readout without the bias. -/
noncomputable def biasMove {dOut : Type} (D : Matrix (d ⊕ β) dOut ℝ) :
    (d → ℝ) →ₗ[ℝ] Matrix (d ⊕ β) dOut ℝ where
  toFun v := Matrix.of (Sum.elim 0 fun _ =>
    -((Fintype.card β : ℝ)⁻¹ • (v ᵥ* D.submatrix Sum.inl id)))
  map_add' v v' := funext fun i => by
    cases i with
    | inl i => exact (add_zero (0 : dOut → ℝ)).symm
    | inr i =>
      show -((Fintype.card β : ℝ)⁻¹ • ((v + v') ᵥ* D.submatrix Sum.inl id)) = _ + _
      rw [Matrix.add_vecMul, smul_add, neg_add]
      rfl
  map_smul' c v := funext fun i => by
    cases i with
    | inl i => exact (smul_zero c).symm
    | inr i =>
      show -((Fintype.card β : ℝ)⁻¹ • ((c • v) ᵥ* D.submatrix Sum.inl id)) = c • _
      rw [Matrix.smul_vecMul, smul_comm, ← smul_neg]
      rfl

omit [DecidableEq d] in
/-- With a bias, or if the row is zero, the motions of the bias add up to the row that they are to
take back. -/
theorem sum_biasMove {dOut : Type} (D : Matrix (d ⊕ β) dOut ℝ) (v : d → ℝ)
    (h : Nonempty β ∨ v = 0) (j : dOut) :
    ∑ i : β, biasMove D v (Sum.inr i) j = -(v ᵥ* D.submatrix Sum.inl id) j := by
  have h1 : ∀ i : β, biasMove D v (Sum.inr i) j
      = -((Fintype.card β : ℝ)⁻¹ * (v ᵥ* D.submatrix Sum.inl id) j) := fun _ => rfl
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases h with h | h
  · have h2 : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ h2, one_mul]
  · rw [h, Matrix.zero_vecMul, Pi.zero_apply, mul_zero, neg_zero, mul_zero]

/-! ### The directions of the symmetries, with shifts -/

omit [DecidableEq d] in
/-- **Changes of basis and shifts are flat on words:** the table moves by `E Z_0 + a_0`, every block
turns the motion `h Z_{ℓ-1} + a_{ℓ-1}` of the hidden state before it into the motion `h Z_ℓ + a_ℓ`
behind it, the rows of the readout move by `-Z_L D`, and the bias by `-a_L D`. A normalization of
the readout allows no shift. -/
theorem fderiv_readFam_eq_zero_of_shift {n : ℕ} {V dOut : Type} [Fintype V] [DecidableEq V]
    [Fintype dOut] {b : Fin n → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos) (T : ℕ)
    (θ η : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut) (c : Fin T → V)
    {Z : Fin (n + 1) → Matrix d d ℝ} (hZ : Z (Fin.last n) ∈ χ.lie d) {a : Fin (n + 1) → d → ℝ}
    (ha : χ = .none ∨ a (Fin.last n) = 0) (hE : η.1.1 = θ.1.1 * Z 0 + Matrix.of fun _ => a 0)
    (hstep : ∀ (ℓ : Fin n) (h : Matrix (Fin T) d ℝ),
      fderiv ℝ (fun q => (b ℓ).out T q h) (θ.1.2 ℓ) (η.1.2 ℓ)
        + fderiv ℝ ((b ℓ).out T (θ.1.2 ℓ)) h (h * Z ℓ.castSucc + Matrix.of fun _ => a ℓ.castSucc)
          = (b ℓ).out T (θ.1.2 ℓ) h * Z ℓ.succ + Matrix.of fun _ => a ℓ.succ)
    (hDl : η.2.submatrix Sum.inl id = -(Z (Fin.last n) * θ.2.submatrix Sum.inl id))
    (hDr : ∀ j, ∑ i : β, η.2 (Sum.inr i) j
      = -(a (Fin.last n) ᵥ* θ.2.submatrix Sum.inl id) j) :
    fderiv ℝ (fun θ => readFam β (wordRead b χ T) θ (Skips.oneHot c)) θ η = 0 := by
  -- the line `γ` through `θ` along the direction, and its coordinates
  obtain ⟨γ, hγ0, hγ, hγE, hγw, hγD⟩ :
      ∃ γ : ℝ → ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut, γ 0 = θ
      ∧ HasDerivAt γ η 0 ∧ HasDerivAt (fun s => (γ s).1.1) η.1.1 0
      ∧ (∀ ℓ, HasDerivAt (fun s => (γ s).1.2 ℓ) (η.1.2 ℓ) 0)
      ∧ HasDerivAt (fun s => (γ s).2) η.2 0 :=
    ⟨fun s => θ + s • η, by simp only [zero_smul, add_zero], hasDerivAt_line θ η,
      hasDerivAt_line θ.1.1 η.1.1, fun ℓ => hasDerivAt_line (θ.1.2 ℓ) (η.1.2 ℓ),
      hasDerivAt_line θ.2 η.2⟩
  -- the hidden states move by `h_ℓ Z_ℓ + a_ℓ`
  have hh : ∀ ℓ, HasDerivAt (fun s => hidden b T (γ s).1.2 ((γ s).1.1.submatrix c id) ℓ)
      (hidden b T (γ 0).1.2 ((γ 0).1.1.submatrix c id) ℓ * Z ℓ + Matrix.of fun _ => a ℓ) 0 := by
    intro ℓ
    induction ℓ using Fin.induction with
    | zero =>
      have h : HasDerivAt (fun s => (γ s).1.1.submatrix c id) (η.1.1.submatrix c id) 0 :=
        hasDerivAt_pi.2 fun t => hasDerivAt_pi.1 hγE (c t)
      refine h.congr_deriv ?_
      rw [hE, hγ0]
      rfl
    | succ ℓ ih =>
      have ho := hasDerivAt_comp_prod ((hb ℓ T) _ (Set.mem_univ _)).differentiableAt (hγw ℓ) ih
      refine ho.congr_deriv ?_
      rw [hγ0]
      exact hstep ℓ _
  -- `χ(h_L)` moves by `χ(h_L) Z_L + a_L`
  have hv : HasDerivAt (fun s => χ.map (hidden b T (γ s).1.2 ((γ s).1.1.submatrix c id)
      (Fin.last n))) (χ.map (hidden b T θ.1.2 (θ.1.1.submatrix c id) (Fin.last n))
        * Z (Fin.last n) + Matrix.of fun _ => a (Fin.last n)) 0 := by
    have h1 := hh (Fin.last n)
    rcases ha with ha | ha
    · subst ha
      rw [hγ0] at h1
      exact h1
    · have e : (Matrix.of fun _ => a (Fin.last n) : Matrix (Fin T) d ℝ) = 0 := by
        rw [ha]
        rfl
      rw [e, add_zero] at h1 ⊢
      have h2 := (((Normalization.analyticOnNhd_map (T := Fin T) (d := d) hχ) _
        (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).congr_deriv
        (Normalization.fderiv_map_mul_of_mem_lie hχ _ hZ)
      rw [hγ0] at h2
      exact h2
  -- the output does not move
  have hDl' : HasDerivAt (fun s => (γ s).2.submatrix Sum.inl id) (η.2.submatrix Sum.inl id) 0 :=
    hasDerivAt_pi.2 fun i => hasDerivAt_pi.1 hγD (Sum.inl i)
  have hDr' : HasDerivAt (fun s => (Matrix.of fun _ j => ∑ i : β, (γ s).2 (Sum.inr i) j :
      Matrix (Fin T) dOut ℝ))
        (-((Matrix.of fun _ => a (Fin.last n) : Matrix (Fin T) d ℝ)
          * θ.2.submatrix Sum.inl id)) 0 := by
    refine hasDerivAt_pi.2 fun t => hasDerivAt_pi.2 fun j => ?_
    have h : HasDerivAt (fun s => ∑ i : β, (γ s).2 (Sum.inr i) j)
        (∑ i : β, η.2 (Sum.inr i) j) 0 := HasDerivAt.fun_sum fun i _ =>
      hasDerivAt_pi.1 (hasDerivAt_pi.1 hγD (Sum.inr i)) j
    exact h.congr_deriv (hDr j)
  have ho := ((hasDerivAt_matrix_mul hv hDl').add hDr').congr_deriv (g' := 0) (by
    rw [hDl, hγ0, Matrix.mul_neg, Matrix.add_mul, Matrix.mul_assoc]
    abel)
  have hF := ((analyticOnNhd_readFam hb hχ T (Skips.oneHot c)) (γ 0)
    (Set.mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  rw [hγ0] at hF
  refine hF.unique (ho.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  show withOnes β (χ.map (hidden b T (γ s).1.2 (Skips.oneHot c * (γ s).1.1) (Fin.last n)))
    * (γ s).2 = _
  rw [oneHot_mul, withOnes_mul]
  rfl

/-- **At least so many parameters are redundant** on all sequences of words: one change of basis for
every free segment, the flat directions inside the blocks and, without normalization, one row by
which all word vectors move, if the bias of the readout or a block without a skip absorbs it. -/
theorem ae_funDimWords_shift_le {n : ℕ} {V dOut : Type} [Fintype V] [DecidableEq V]
    [Fintype dOut] {b : Fin n → Block d} {κ : Fin n → Link} {sym : Fin n → ℕ} {χ : Normalization}
    (hχ : χ.Pos) (T : ℕ) (hV : Fintype.card d + 1 ≤ Fintype.card V)
    (hs : ∀ ℓ, (b ℓ).HasSymmetries (χ.lie d) (κ ℓ) (sym ℓ))
    (hp : ∀ ℓ, (b ℓ).Passes (χ.dim (Fintype.card d)) (κ ℓ) (sym ℓ))
    {A : ∀ ℓ, (b ℓ).Wt → Matrix d d ℝ} {shift : Prop} [Decidable shift]
    (hA : shift → χ = .none ∧ (∀ ℓ, (b ℓ).HasShifts (A ℓ))
      ∧ (Nonempty β ∨ ∃ ℓ, ∀ q, A ℓ q = 0))
    (μ : Measure (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)) [μ.IsAddHaarMeasure] :
    ∀ᵐ θ ∂μ, funDimWords (readFam β (wordRead b χ T)) θ
        + (freeSegments κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ
          + if shift then Fintype.card d else 0)
      ≤ Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut) := by
  classical
  have hb := fun ℓ => (hs ℓ).analytic
  -- for almost all weights the table lets no affine map vanish, every block has its space of flat
  -- directions, and no change of basis of the output of a block is without effect
  have hgE : Generically fun θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut =>
      ∀ (Z : Matrix d d ℝ) (a : d → ℝ),
        Normalization.none.map θ.1.1 * Z + Matrix.of (fun _ => a) = 0 → Z = 0 ∧ a = 0 :=
    (generically_affine (χ₀ := .none) trivial hV).comp_linearMap (tableL β dOut b) fun E =>
      ⟨((E, 0), 0), rfl⟩
  have hgw : Generically fun θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut =>
      ∀ ℓ, ∃ V : Submodule ℝ (b ℓ).Wt, sym ℓ ≤ Module.finrank ℝ V
        ∧ ∀ η ∈ V, ∀ (T : ℕ) (h : Matrix (Fin T) d ℝ),
          fderiv ℝ (fun q' => (b ℓ).out T q' h) (θ.1.2 ℓ) η = 0 :=
    Generically.all fun ℓ => (hs ℓ).generic_flat.comp_linearMap (wtL β dOut b ℓ)
      (wtL_surjective β dOut b ℓ)
  have hgo : Generically fun θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut =>
      ∀ ℓ, ∀ Z : Matrix d d ℝ, (∀ h, (b ℓ).out 2 (θ.1.2 ℓ) h * Z = 0) → Z = 0 :=
    Generically.all fun ℓ => (generically_out_mul_eq_zero (hb ℓ 2) (hp ℓ)).comp_linearMap
      (wtL β dOut b ℓ) (wtL_surjective β dOut b ℓ)
  obtain ⟨S, hS, hrel⟩ := exists_segments κ (χ.lie d)
  filter_upwards [((hgE.and hgw).and hgo).ae μ] with θ hθ
  obtain ⟨⟨hE, hW⟩, hO⟩ := hθ
  choose W hWdim hWflat using hW
  choose ρ hρ using fun ℓ => (hs ℓ).changeOfBasis (θ.1.2 ℓ)
  -- the rows `a` by which the word vectors can move, and the motions `a P_ℓ` of the hidden states
  obtain ⟨𝒜, P, τ, h𝒜, hP0, hτ, hPχ, hPβ⟩ : ∃ (𝒜 : Submodule ℝ (d → ℝ))
      (P : Fin (n + 1) → Matrix d d ℝ) (τ : ∀ ℓ, (d → ℝ) →ₗ[ℝ] (b ℓ).Wt),
      Module.finrank ℝ 𝒜 = (if shift then Fintype.card d else 0) ∧ P 0 = 1
      ∧ (∀ a ∈ 𝒜, ∀ ℓ (T : ℕ) (h : Matrix (Fin T) d ℝ),
        fderiv ℝ (fun q => (b ℓ).out T q h) (θ.1.2 ℓ) (τ ℓ (a ᵥ* P ℓ.castSucc))
          + fderiv ℝ ((b ℓ).out T (θ.1.2 ℓ)) h (Matrix.of fun _ => a ᵥ* P ℓ.castSucc)
            = Matrix.of fun _ => a ᵥ* P ℓ.succ)
      ∧ (∀ a ∈ 𝒜, χ = .none ∨ a ᵥ* P (Fin.last n) = 0)
      ∧ (∀ a ∈ 𝒜, Nonempty β ∨ a ᵥ* P (Fin.last n) = 0) := by
    by_cases hsh : shift
    · obtain ⟨h1, h2, h3⟩ := hA hsh
      choose τ hτ using fun ℓ => h2 ℓ (θ.1.2 ℓ)
      refine ⟨⊤, skipProd A θ.1.2, τ, ?_, rfl, fun a _ ℓ T h => ?_, fun _ _ => Or.inl h1,
        fun a _ => h3.imp_right ?_⟩
      · rw [ite_eq_left hsh, finrank_top, Module.finrank_pi]
      · have e : a ᵥ* skipProd A θ.1.2 ℓ.succ
            = (a ᵥ* skipProd A θ.1.2 ℓ.castSucc) ᵥ* A ℓ (θ.1.2 ℓ) :=
          (Matrix.vecMul_vecMul _ _ _).symm
        rw [e]
        exact hτ ℓ _ T h
      · rintro ⟨ℓ, hℓ⟩
        rw [skipProd_last_eq_zero A θ.1.2 ℓ (hℓ _), Matrix.vecMul_zero]
    · refine ⟨⊥, fun _ => 1, fun _ => 0, ?_, rfl, fun a ha ℓ T h => ?_, fun a ha => Or.inr ?_,
        fun a ha => Or.inr ?_⟩
      · rw [ite_eq_right hsh, finrank_bot]
      · rw [(Submodule.mem_bot ℝ).1 ha, Matrix.zero_vecMul]
        have e : (Matrix.of fun _ => (0 : d → ℝ) : Matrix (Fin T) d ℝ) = 0 := rfl
        rw [e, LinearMap.zero_apply, map_zero, map_zero, add_zero]
      · rw [(Submodule.mem_bot ℝ).1 ha, Matrix.zero_vecMul]
      · rw [(Submodule.mem_bot ℝ).1 ha, Matrix.zero_vecMul]
  -- the matrix `Z_k` and the row `a P_k` of the hidden state `k`
  let K : Type := {k : Fin (n + 1) // StartsSegment κ k ∧ FreeFrom κ k} → χ.lie d
  let Z : Fin (n + 1) → K →ₗ[ℝ] Matrix d d ℝ := fun k =>
    (χ.lie d).subtype ∘ₗ LinearMap.proj k ∘ₗ S
  let R : Fin (n + 1) → 𝒜 →ₗ[ℝ] (d → ℝ) := fun k => (P k).vecMulLinear ∘ₗ 𝒜.subtype
  have hR : ∀ k a, R k a = (a : d → ℝ) ᵥ* P k := fun _ _ => rfl
  have hR0 : ∀ a, R 0 a = (a : d → ℝ) := fun a => by rw [hR, hP0, Matrix.vecMul_one]
  -- the directions of the matrices `Z_k`, of the row `a` and of `σ_ℓ ∈ W_ℓ`
  let M : Type := K × 𝒜 × ∀ ℓ, W ℓ
  let πK : M →ₗ[ℝ] K := LinearMap.fst ℝ K (𝒜 × ∀ ℓ, W ℓ)
  let πA : M →ₗ[ℝ] 𝒜 := LinearMap.fst ℝ 𝒜 (∀ ℓ, W ℓ) ∘ₗ LinearMap.snd ℝ K _
  let πW : ∀ ℓ, M →ₗ[ℝ] (b ℓ).Wt := fun ℓ => (W ℓ).subtype ∘ₗ LinearMap.proj ℓ ∘ₗ
    LinearMap.snd ℝ 𝒜 (∀ ℓ, W ℓ) ∘ₗ LinearMap.snd ℝ K _
  let Φw : ∀ ℓ, M →ₗ[ℝ] (b ℓ).Wt := fun ℓ =>
    ρ ℓ ∘ₗ ((Z ℓ.castSucc).prod (Z ℓ.succ)) ∘ₗ πK + (τ ℓ ∘ₗ R ℓ.castSucc ∘ₗ πA + πW ℓ)
  let ΦE : M →ₗ[ℝ] Matrix V d ℝ := affL .none θ.1.1 ∘ₗ (Z 0 ∘ₗ πK).prod (R 0 ∘ₗ πA)
  let ΦD : M →ₗ[ℝ] Matrix (d ⊕ β) dOut ℝ :=
    endMove θ.2 ∘ₗ Z (Fin.last n) ∘ₗ πK + biasMove θ.2 ∘ₗ R (Fin.last n) ∘ₗ πA
  let Φ : M →ₗ[ℝ] ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut :=
    (ΦE.prod (LinearMap.pi Φw)).prod ΦD
  have hΦE : ∀ p : M, (Φ p).1.1 = θ.1.1 * Z 0 p.1 + Matrix.of (fun _ => R 0 p.2.1) :=
    fun _ => rfl
  have hΦw : ∀ (p : M) ℓ, (Φ p).1.2 ℓ = ρ ℓ (Z ℓ.castSucc p.1, Z ℓ.succ p.1)
      + (τ ℓ (R ℓ.castSucc p.2.1) + (p.2.2 ℓ : (b ℓ).Wt)) := fun _ _ => rfl
  have hΦD : ∀ p : M, (Φ p).2 = endMove θ.2 (Z (Fin.last n) p.1)
      + biasMove θ.2 (R (Fin.last n) p.2.1) := fun _ => rfl
  -- the motions `ρ` of the block `ℓ`
  have hmove : ∀ (p : K) ℓ (T : ℕ) (h : Matrix (Fin T) d ℝ),
      fderiv ℝ (fun q => (b ℓ).out T q h) (θ.1.2 ℓ)
          (ρ ℓ (Z ℓ.castSucc p, Z ℓ.succ p))
        + fderiv ℝ ((b ℓ).out T (θ.1.2 ℓ)) h (h * Z ℓ.castSucc p)
          = (b ℓ).out T (θ.1.2 ℓ) h * Z ℓ.succ p := fun p ℓ T h =>
    hρ ℓ _ (S p ℓ.castSucc).2 _ (S p ℓ.succ).2 (hrel p ℓ) T h
  -- they are independent
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    -- the table stands still, so `Z_0 = 0` and `a = 0`
    obtain ⟨hZ0, ha0⟩ := hE (Z 0 p.1) (R 0 p.2.1) ((hΦE p).symm.trans
      (congrArg (fun η : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut => η.1.1) hp))
    have ha : p.2.1 = 0 := Subtype.ext ((hR0 p.2.1).symm.trans ha0)
    have e2 : ∀ ℓ, ρ ℓ (Z ℓ.castSucc p.1, Z ℓ.succ p.1) + (p.2.2 ℓ : (b ℓ).Wt) = 0 := by
      intro ℓ
      have h2 : (Φ p).1.2 ℓ = 0 :=
        congrArg (fun η : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut => η.1.2 ℓ) hp
      rw [hΦw, ha, map_zero, map_zero, zero_add] at h2
      exact h2
    -- `Z_ℓ = 0`, one hidden state after the other
    have hY : ∀ ℓ, Z ℓ p.1 = 0 := by
      intro ℓ
      induction ℓ using Fin.induction with
      | zero => exact hZ0
      | succ ℓ ih =>
        refine hO ℓ _ fun h => ?_
        have h2 := congrArg (fderiv ℝ (fun q => (b ℓ).out 2 q h) (θ.1.2 ℓ)) (e2 ℓ)
        rw [map_add, hWflat ℓ _ (p.2.2 ℓ).2 2 h, add_zero, map_zero] at h2
        rw [← hmove p.1 ℓ 2 h, h2, ih, Matrix.mul_zero, map_zero, add_zero]
    have h3 : p.1 = 0 := hS (by
      rw [map_zero]
      exact funext fun ℓ => Subtype.ext (hY ℓ))
    refine Prod.ext h3 (Prod.ext ha (funext fun ℓ => Subtype.ext ?_))
    have h := e2 ℓ
    rw [hY, hY, Prod.mk_zero_zero, map_zero, zero_add] at h
    exact h
  -- they are flat
  have hflat : LinearMap.range Φ
      ≤ LinearMap.ker (fderiv ℝ (onWords (readFam β (wordRead b χ T))) θ).toLinearMap := by
    rintro _ ⟨p, rfl⟩
    refine (mem_ker_onWords hb hχ T θ (Φ p)).2 fun c => ?_
    refine fderiv_readFam_eq_zero_of_shift hb hχ T θ (Φ p) c (Z := fun k => Z k p.1)
      (a := fun k => R k p.2.1) (S p.1 (Fin.last n)).2 (hPχ _ p.2.1.2) (hΦE p)
      (fun ℓ h => ?_) ?_ fun j => ?_
    · rw [hΦw, map_add, map_add, hWflat ℓ _ (p.2.2 ℓ).2, add_zero, map_add, add_add_add_comm,
        hmove p.1 ℓ T h]
      exact congrArg (_ + ·) (hτ _ p.2.1.2 ℓ T h)
    · rw [hΦD]
      exact add_zero _
    · refine Eq.trans ?_ (sum_biasMove θ.2 (R (Fin.last n) p.2.1) (hPβ _ p.2.1.2) j)
      rw [hΦD]
      exact Finset.sum_congr rfl fun i _ => zero_add _
  -- the count of the directions
  have hdim : freeSegments κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ
        + (if shift then Fintype.card d else 0) ≤ Module.finrank ℝ (LinearMap.range Φ) := by
    have hF : freeSegments κ = Fintype.card {k : Fin (n + 1) // StartsSegment κ k ∧ FreeFrom κ k} :=
      Nat.card_eq_fintype_card
    have h1 : Module.finrank ℝ M = freeSegments κ * χ.dim (Fintype.card d)
        + (Module.finrank ℝ 𝒜 + ∑ ℓ, Module.finrank ℝ (W ℓ)) := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype,
        Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, ← hF,
        Normalization.finrank_lie, smul_eq_mul]
    have h2 : ∑ ℓ, sym ℓ ≤ ∑ ℓ, Module.finrank ℝ (W ℓ) := Finset.sum_le_sum fun ℓ _ => hWdim ℓ
    rw [LinearMap.finrank_range_of_inj hΦ, h1, h𝒜]
    omega
  have h1 := Submodule.finrank_mono hflat
  have h2 := funDimWords_add_finrank_ker (readFam (dOut := dOut) β (wordRead b χ T)) θ
  omega

/-! ### Weights that attain the bound -/

omit [DecidableEq d] in
open Classical in
/-- **Weights that attain the bound, for one number of outputs and two tokens,** with a first layer
that has a skip: for a large vocabulary there are weights at which at most the claimed number of
parameters, and without normalization `d` more, are redundant on all sequences of words. -/
theorem exists_words_ge_skip [Subsingleton β] {dOut : Type} [Fintype dOut]
    {b : Fin (L + 1) → Block d} {κ : Fin (L + 1) → Link} {sym : Fin (L + 1) → ℕ}
    {χ χ₀ : Normalization} (hχ : χ.Pos) (hχχ₀ : χ₀ = .none ↔ χ = .none)
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) (hp : ∀ ℓ, (b ℓ).Passes (χ.dim (Fintype.card d)) (κ ℓ) (sym ℓ))
    (he : ∀ ℓ : Fin L, (b ℓ.succ).EverywhereRegular)
    (h0 : (b 0).ReadsWordsSkip (κ 0) χ₀) (hsym : sym 0 = 0)
    (hOut : Fintype.card d ≤ Fintype.card dOut) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∃ θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut,
        Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)
          ≤ funDimWords (readFam β (wordRead b χ 2)) θ + (freeSegments κ * χ.dim (Fintype.card d)
            + ∑ ℓ, sym ℓ + if χ = .none then Fintype.card d else 0) := by
  -- a readout whose rows without the bias have rank `d`, and good weights of the later blocks
  obtain ⟨D₁, hD₁⟩ := (generically_rank_eq_card hOut).exists_mem
  let D : Matrix (d ⊕ β) dOut ℝ := Matrix.of (Sum.elim D₁ᵀ 0)
  have hD : (D.submatrix Sum.inl id).rank = Fintype.card d :=
    (Matrix.rank_transpose D₁).trans hD₁
  obtain ⟨hr, hreg, hg, hk⟩ := readoutOnes_props (β := β) hχ hD
  obtain ⟨𝒦, h𝒦, hwords⟩ := h0
  obtain ⟨w, hinj, hP1, hP2, hK⟩ := exists_tailRest_injOn hr hreg hg hk (fun ℓ => b ℓ.succ)
    (fun ℓ => κ ℓ.succ) (fun ℓ => sym ℓ.succ) (fun ℓ => hb ℓ.succ) (fun ℓ => hp ℓ.succ) he h𝒦
  obtain ⟨n₀, hn₀⟩ := hwords _ (analytic_tailRest (fun ℓ => hb ℓ.succ) hr w) hinj
  refine ⟨n₀, fun V _ _ hV => ?_⟩
  obtain ⟨E, q, hE⟩ := hn₀ V hV
  refine ⟨((E, Fin.cons q w), D), (finrank_params_le hb hχ ((E, Fin.cons q w), D) hr).trans
    (Nat.add_le_add_left (hE.trans ?_) _)⟩
  -- both normalizations are of the same kind
  have hdim : χ₀.dim (Fintype.card d) = χ.dim (Fintype.card d) := by
    cases χ₀ <;> cases χ <;> simp_all [Normalization.dim]
  rw [hdim, if_congr hχχ₀ rfl rfl]
  refine Nat.add_le_add_right ?_ _
  -- the cases of the link of the first block
  rw [freeSegments_eq, firstFree_succ, laterFree_succ, Fin.sum_univ_succ, hsym, zero_add]
  by_cases ht : (κ 0).tied <;> by_cases hpl : (κ 0).plain <;>
    by_cases hf : firstFree (fun ℓ => κ ℓ.succ) <;>
    simp only [ht, hpl, hf, not_true_eq_false, not_false_eq_true, and_false,
      and_true, imp_false, imp_true_iff, ite_true, ite_false, forall_const, add_zero, zero_add,
      add_mul, one_mul, IsEmpty.forall_iff] at hP1 hP2 ⊢ <;>
    omega

/-- The parameters of the network with a bias, from those of the network without: no motion of the
bias. -/
noncomputable def addBias [IsEmpty β] {V dOut : Type} [Fintype V] [Fintype dOut] {n : ℕ}
    (b : Fin n → Block d) :
    ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut →ₗ[ℝ]
      ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ Unit) dOut where
  toFun η := (η.1, Matrix.of (Sum.elim (η.2.submatrix Sum.inl id) 0))
  map_add' η η' := Prod.ext rfl (funext fun i => by
    cases i with
    | inl i => rfl
    | inr i => exact (add_zero (0 : dOut → ℝ)).symm)
  map_smul' c η := Prod.ext rfl (funext fun i => by
    cases i with
    | inl i => rfl
    | inr i => exact (smul_zero c).symm)

omit [DecidableEq d] in
/-- **The Jacobian of the network with a bias does not depend on the bias:** along directions that
do not move it, it is that of the network without a bias at the same other weights. -/
theorem fderiv_addBias [IsEmpty β] {V dOut : Type} [Fintype V] [DecidableEq V] [Fintype dOut]
    {n : ℕ} {b : Fin n → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) {χ : Normalization} (hχ : χ.Pos) (T : ℕ)
    (θ' : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ Unit) dOut)
    (θ η : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut) (h1 : θ.1 = θ'.1)
    (h2 : θ.2.submatrix Sum.inl id = θ'.2.submatrix Sum.inl id) (x : Matrix (Fin T) V ℝ) :
    fderiv ℝ (fun θ => readFam Unit (wordRead b χ T) θ x) θ' (addBias b η)
      = fderiv ℝ (fun θ => readFam β (wordRead b χ T) θ x) θ η := by
  have h3 := hasDerivAt_comp_line (F := fun θ => readFam Unit (wordRead b χ T) θ x)
    ((analyticOnNhd_readFam hb hχ T x) θ' (Set.mem_univ _)).differentiableAt (addBias b η)
  have h4 := (hasDerivAt_comp_line (F := fun θ => readFam β (wordRead b χ T) θ x)
    ((analyticOnNhd_readFam hb hχ T x) θ (Set.mem_univ _)).differentiableAt η).add_const
    (Matrix.of fun _ j => θ'.2 (Sum.inr ()) j : Matrix (Fin T) dOut ℝ)
  refine h3.unique (h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  -- the outputs differ by the bias
  show withOnes Unit (wordRead b χ T (θ'.1 + s • η.1) x) * (θ'.2 + s • (addBias b η).2)
    = withOnes β (wordRead b χ T (θ.1 + s • η.1) x) * (θ.2 + s • η.2) + _
  rw [withOnes_mul, withOnes_mul, h1]
  have e1 : (θ'.2 + s • (addBias b η).2).submatrix Sum.inl id
      = (θ.2 + s • η.2).submatrix Sum.inl id :=
    congrArg (· + s • η.2.submatrix Sum.inl id) h2.symm
  have e2 : (Matrix.of fun _ j => ∑ i : Unit, (θ'.2 + s • (addBias b η).2) (Sum.inr i) j :
      Matrix (Fin T) dOut ℝ) = Matrix.of fun _ j => θ'.2 (Sum.inr ()) j := by
    ext t j
    show ∑ i : Unit, (θ'.2 (Sum.inr i) j + s • (0 : ℝ)) = θ'.2 (Sum.inr ()) j
    simp only [smul_zero, add_zero, Finset.univ_unique, Finset.sum_singleton]
  have e3 : (Matrix.of fun _ j => ∑ i : β, (θ.2 + s • η.2) (Sum.inr i) j :
      Matrix (Fin T) dOut ℝ) = 0 := by
    ext t j
    exact Finset.sum_of_isEmpty _
  rw [e1, e2, e3, add_zero]

/-- **The case that no layer absorbs a shift:** the readout has no bias, and all skips are
invertible at generic weights. If the network with a bias has at most `N + d` redundant parameters
at some weights, then the network without a bias has at most `N` at some weights. -/
theorem exists_words_ge_of_bias [IsEmpty β] {V dOut : Type} [Fintype V] [DecidableEq V]
    [Fintype dOut] {n : ℕ} {b : Fin n → Block d}
    (hb : ∀ ℓ T, AnalyticOnNhd ℝ (fun p : (b ℓ).Wt × Matrix (Fin T) d ℝ => (b ℓ).out T p.1 p.2)
      Set.univ) (T : ℕ) {A : ∀ ℓ, (b ℓ).Wt → Matrix d d ℝ} (hA : ∀ ℓ, (b ℓ).HasShifts (A ℓ))
    (hinv : ∀ ℓ, Generically fun q => IsUnit (A ℓ q).det)
    (hOut : Fintype.card d ≤ Fintype.card dOut) {N : ℕ}
    (h : ∃ θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ Unit) dOut,
      Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ Unit) dOut)
        ≤ funDimWords (readFam Unit (wordRead b .none T)) θ + (N + Fintype.card d)) :
    ∃ θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut,
      Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)
        ≤ funDimWords (readFam β (wordRead b .none T)) θ + N := by
  have hχ : Normalization.none.Pos := trivial
  obtain ⟨θ₀, h₀⟩ := h
  -- weights with this bound at which all skips are invertible and the readout has rank `d`
  let lD : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ Unit) dOut →L[ℝ] Matrix dOut d ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun θ => (θ.2.submatrix Sum.inl id)ᵀ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hgD := (generically_rank_eq_card (d := d) (m := dOut) hOut).comp_linearMap lD fun D =>
    ⟨(0, Matrix.of (Sum.elim Dᵀ 0)), rfl⟩
  have hgA : Generically fun θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ Unit) dOut =>
      ∀ ℓ, IsUnit (A ℓ (θ.1.2 ℓ)).det :=
    Generically.all fun ℓ => (hinv ℓ).comp_linearMap (wtL Unit dOut b ℓ)
      (wtL_surjective Unit dOut b ℓ)
  have : ProperSpace (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ Unit) dOut) :=
    FiniteDimensional.proper ℝ _
  obtain ⟨θ', h1, hD', hA'⟩ := ((ae_funDimWords_ge Measure.addHaar
    (readFam (dOut := dOut) Unit (wordRead b .none T)) (analyticOnNhd_readFam hb hχ T) θ₀).and
      ((hgD.and hgA).ae Measure.addHaar)).exists
  let D : Matrix d dOut ℝ := θ'.2.submatrix Sum.inl id
  have hD : D.rank = Fintype.card d := (Matrix.rank_transpose D).symm.trans hD'
  obtain ⟨Dp, hDp⟩ : ∃ Dp : Matrix dOut d ℝ, D * Dp = 1 :=
    Matrix.mulVec_surjective_iff_exists_right_inverse.1
      (Matrix.mulVec_surjective_iff_rank_eq_card.2 hD)
  let P : Fin (n + 1) → Matrix d d ℝ := skipProd A θ'.1.2
  have hP : IsUnit (P (Fin.last n)).det := isUnit_det_skipProd A θ'.1.2 hA' _
  let θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut :=
    (θ'.1, Matrix.of (Sum.elim D fun i => isEmptyElim i))
  let F' : Submodule ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ Unit) dOut) :=
    LinearMap.ker (fderiv ℝ (onWords (readFam Unit (wordRead b .none T))) θ').toLinearMap
  let F : Submodule ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut) :=
    LinearMap.ker (fderiv ℝ (onWords (readFam β (wordRead b .none T))) θ).toLinearMap
  -- the motion of the bias along a flat direction
  let g : F' →ₗ[ℝ] (dOut → ℝ) :=
    { toFun := fun η => (η : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ Unit) dOut).2 (Sum.inr ())
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- it takes all values `-(a A_0 ⋯ A_L) D`
  choose τ hτ using fun ℓ => hA ℓ (θ'.1.2 ℓ)
  let m : (d → ℝ) →ₗ[ℝ] (dOut → ℝ) := (P (Fin.last n) * D).vecMulLinear
  have hm : Function.Injective m := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    have h2 : a ᵥ* (P (Fin.last n) * D) = 0 := ha
    have h3 := congrArg (· ᵥ* (Dp * (P (Fin.last n))⁻¹)) h2
    simp only [Matrix.vecMul_vecMul, Matrix.zero_vecMul] at h3
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hDp, Matrix.one_mul, Matrix.mul_nonsing_inv _ hP,
      Matrix.vecMul_one] at h3
    exact h3
  have hmg : LinearMap.range m ≤ LinearMap.range g := by
    rintro _ ⟨a, rfl⟩
    let η : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ Unit) dOut :=
      ((Matrix.of fun _ => -a, fun ℓ => τ ℓ (-a ᵥ* P ℓ.castSucc)),
        biasMove θ'.2 (-a ᵥ* P (Fin.last n)))
    have hη : η ∈ F' := by
      refine (mem_ker_onWords hb hχ T θ' η).2 fun c => ?_
      refine fderiv_readFam_eq_zero_of_shift hb hχ T θ' η c (Z := 0) (a := fun k => -a ᵥ* P k)
        (Submodule.zero_mem _) (Or.inl rfl) ?_ (fun ℓ h => ?_) ?_ fun j =>
          sum_biasMove θ'.2 _ (Or.inl ⟨()⟩) j
      · have e : -a ᵥ* P 0 = -a := Matrix.vecMul_one _
        rw [e, Pi.zero_apply, Matrix.mul_zero, zero_add]
      · have e : -a ᵥ* P ℓ.succ = (-a ᵥ* P ℓ.castSucc) ᵥ* A ℓ (θ'.1.2 ℓ) :=
          (Matrix.vecMul_vecMul _ _ _).symm
        rw [e, Pi.zero_apply, Pi.zero_apply, Matrix.mul_zero, Matrix.mul_zero, zero_add, zero_add]
        exact hτ ℓ _ T h
      · rw [Pi.zero_apply, Matrix.zero_mul, neg_zero]
        rfl
    refine ⟨⟨η, hη⟩, ?_⟩
    show -((Fintype.card Unit : ℝ)⁻¹ • ((-a ᵥ* P (Fin.last n)) ᵥ* D))
      = a ᵥ* (P (Fin.last n) * D)
    rw [Fintype.card_unit, Nat.cast_one, inv_one, one_smul, Matrix.neg_vecMul, Matrix.neg_vecMul,
      neg_neg, Matrix.vecMul_vecMul]
  have hrank : Fintype.card d ≤ Module.finrank ℝ (LinearMap.range g) := by
    have h2 := Submodule.finrank_mono hmg
    rwa [LinearMap.finrank_range_of_inj hm, Module.finrank_pi] at h2
  -- the flat directions without a motion of the bias contain those of the network without a bias
  have hker : Module.finrank ℝ F ≤ Module.finrank ℝ (LinearMap.ker g) := by
    have hmem : ∀ η ∈ F, addBias b η ∈ F' := fun η hη =>
      (mem_ker_onWords hb hχ T θ' (addBias b η)).2 fun c =>
        (fderiv_addBias hb hχ T θ' θ η rfl rfl (Skips.oneHot c)).trans
          ((mem_ker_onWords hb hχ T θ η).1 hη c)
    let l : F →ₗ[ℝ] LinearMap.ker g :=
      ((addBias b).restrict hmem).codRestrict (LinearMap.ker g) fun _ => rfl
    refine LinearMap.finrank_le_finrank_of_injective (f := l) fun η η' hη => ?_
    have h2 : addBias b η.1 = addBias b η'.1 := congrArg (fun z => z.1.1) hη
    have h3 : η.1.1 = η'.1.1 := congrArg
      (fun z : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ Unit) dOut => z.1) h2
    have h4 := congrArg
      (fun z : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ Unit) dOut => z.2) h2
    refine Subtype.ext (Prod.ext h3 (funext fun i => ?_))
    cases i with
    | inl i => exact congrFun h4 (Sum.inl i)
    | inr i => exact isEmptyElim i
  refine ⟨θ, ?_⟩
  have h2 := funDimWords_add_finrank_ker (readFam (dOut := dOut) Unit (wordRead b .none T)) θ'
  have h3 := funDimWords_add_finrank_ker (readFam (dOut := dOut) β (wordRead b .none T)) θ
  have h4 := LinearMap.finrank_range_add_finrank_ker g
  change funDimWords _ θ' + Module.finrank ℝ F' = _ at h2
  change funDimWords _ θ + Module.finrank ℝ F = _ at h3
  omega

end WordNetwork

open Classical in
/-- **Proposition 8 (b) and (c) for abstract blocks** (see the header). `A ℓ q` is the skip of the
block `ℓ` at its weights `q`, and `absorbed` says that the readout has a bias or that some later
block has no skip. Otherwise the skips of all blocks are invertible at generic weights. -/
theorem exists_ae_funDimWords_wordRead_skip [Subsingleton β] {b : Fin (L + 1) → Block d}
    {κ : Fin (L + 1) → Link} {sym : Fin (L + 1) → ℕ} {χ χ₀ : Normalization} (hχ : χ.Pos)
    (hχχ₀ : χ₀ = .none ↔ χ = .none) {T : ℕ} (hT : 2 ≤ T)
    (hs : ∀ ℓ, (b ℓ).HasSymmetries (χ.lie d) (κ ℓ) (sym ℓ))
    (hp : ∀ ℓ, (b ℓ).Passes (χ.dim (Fintype.card d)) (κ ℓ) (sym ℓ))
    (he : ∀ ℓ : Fin L, (b ℓ.succ).EverywhereRegular)
    (h0 : (b 0).ReadsWordsSkip (κ 0) χ₀) (hsym : sym 0 = 0)
    {A : ∀ ℓ, (b ℓ).Wt → Matrix d d ℝ} (hA : χ = .none → ∀ ℓ, (b ℓ).HasShifts (A ℓ))
    {absorbed : Prop} (h1 : absorbed → Nonempty β ∨ ∃ ℓ : Fin L, ∀ q, A ℓ.succ q = 0)
    (h2 : ¬ absorbed → IsEmpty β ∧ ∀ ℓ, Generically fun q => IsUnit (A ℓ q).det) :
    ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (dOut : Type) [Fintype dOut] [DecidableEq dOut]
        (μ : Measure (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)) [μ.IsAddHaarMeasure],
      (Fintype.card d ≤ Fintype.card dOut → ∀ᵐ θ ∂μ,
        funDimWords (readFam β (wordRead b χ T)) θ + (freeSegments κ * χ.dim (Fintype.card d)
            + ∑ ℓ, sym ℓ + if χ = .none ∧ absorbed then Fintype.card d else 0)
          = Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)) ∧
      (Fintype.card d + 1 ≤ Fintype.card dOut → ∀ᵐ θ ∂μ,
        funDimWords (softmaxReadFam β (wordRead b χ T)) θ + (Fintype.card d + Fintype.card β
            + (freeSegments κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ
              + if χ = .none ∧ absorbed then Fintype.card d else 0))
          = Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)) := by
  have hb := fun ℓ => (hs ℓ).analytic
  -- for one number of outputs: weights that attain the count for two tokens
  have hex : ∀ (dOut : Type) [Fintype dOut], Fintype.card d ≤ Fintype.card dOut →
      ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∃ θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut,
          Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)
            ≤ funDimWords (readFam β (wordRead b χ 2)) θ
              + (freeSegments κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ
                + if χ = .none ∧ absorbed then Fintype.card d else 0) := by
    intro dOut _ hOut
    by_cases hc : χ = .none ∧ ¬ absorbed
    · -- no layer absorbs a shift: compare with the network with a bias
      obtain ⟨rfl, hab⟩ := hc
      obtain ⟨hβ, hinv⟩ := h2 hab
      obtain ⟨n₀, hn₀⟩ := exists_words_ge_skip (β := Unit) hχ hχχ₀ hb hp he h0 hsym hOut
      refine ⟨n₀, fun V _ _ hV => ?_⟩
      have h3 := hn₀ V hV
      rw [ite_eq_left rfl] at h3
      rw [ite_eq_right fun h => hab h.2, add_zero]
      exact exists_words_ge_of_bias hb 2 (hA rfl) hinv hOut h3
    · obtain ⟨n₀, hn₀⟩ := exists_words_ge_skip (β := β) hχ hχχ₀ hb hp he h0 hsym hOut
      refine ⟨n₀, fun V _ _ hV => ?_⟩
      have e : (χ = .none ∧ absorbed) ↔ χ = .none :=
        ⟨fun h => h.1, fun h => ⟨h, not_not.1 fun h' => hc ⟨h, h'⟩⟩⟩
      rw [if_congr e rfl rfl]
      exact hn₀ V hV
  -- the bounds on the vocabulary for `d` and for `d + 1` outputs
  have hd : Fintype.card d ≤ Fintype.card (Option d) := by
    rw [Fintype.card_option]
    exact Nat.le_succ _
  obtain ⟨n₁, hn₁⟩ := hex d le_rfl
  obtain ⟨n₂, hn₂⟩ := hex (Option d) hd
  refine ⟨max (Fintype.card d + 1) (max n₁ n₂), fun V _ _ hV => ?_⟩
  have hV0 : Fintype.card d + 1 ≤ Fintype.card V := (le_max_left _ _).trans hV
  have hV1 : n₁ ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_right _ _)).trans hV
  have hV2 : n₂ ≤ Fintype.card V := ((le_max_right _ _).trans (le_max_right _ _)).trans hV
  have hshift : χ = .none ∧ absorbed → χ = .none ∧ (∀ ℓ, (b ℓ).HasShifts (A ℓ))
      ∧ (Nonempty β ∨ ∃ ℓ, ∀ q, A ℓ q = 0) := fun h =>
    ⟨h.1, hA h.1, (h1 h.2).imp_right fun ⟨ℓ, hℓ⟩ => ⟨ℓ.succ, hℓ⟩⟩
  -- the count for one number of outputs, from weights that attain it for two tokens
  have key : ∀ (dOut : Type) [Fintype dOut],
      (∃ θ : ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut,
        Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)
          ≤ funDimWords (readFam β (wordRead b χ 2)) θ
            + (freeSegments κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ
              + if χ = .none ∧ absorbed then Fintype.card d else 0)) →
      ∀ (μ : Measure (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)) [μ.IsAddHaarMeasure],
        ∀ᵐ θ ∂μ, funDimWords (readFam β (wordRead b χ T)) θ
            + (freeSegments κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ
              + if χ = .none ∧ absorbed then Fintype.card d else 0)
          = Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut) := by
    rintro dOut _ ⟨θ₀, h₀⟩ μ _
    have h3 := funDimWords_two_le hb hχ hT (fun ℓ => (hs ℓ).causal T 2 hT) θ₀
    filter_upwards [ae_funDimWords_ge μ (readFam β (wordRead b χ T))
        (analyticOnNhd_readFam hb hχ T) θ₀,
      ae_funDimWords_shift_le hχ T hV0 hs hp hshift μ] with θ h4 h5
    omega
  -- one bound for all readouts
  have hall : ∀ (dOut : Type) [Fintype dOut], Fintype.card d ≤ Fintype.card dOut →
      ∀ (μ : Measure (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut)) [μ.IsAddHaarMeasure],
        ∀ᵐ θ ∂μ, funDimWords (readFam β (wordRead b χ T)) θ
            + (freeSegments κ * χ.dim (Fintype.card d) + ∑ ℓ, sym ℓ
              + if χ = .none ∧ absorbed then Fintype.card d else 0)
          = Module.finrank ℝ (ReadParams (Matrix V d ℝ × BlockWts b) (d ⊕ β) dOut) :=
    fun dOut _ hOut μ _ => ae_funDimWords_readFam (wordRead b χ T)
      (analyticOnNhd_wordRead hb hχ T) (key d (hn₁ V hV1)) (key (Option d) (hn₂ V hV2)) hOut μ
  refine fun dOut _ _ μ _ => ⟨fun hOut => hall dOut hOut μ, fun hOut => ?_⟩
  -- with a softmax, one output less
  obtain ⟨o⟩ : Nonempty dOut := Fintype.card_pos_iff.1 (by omega)
  have ho : Fintype.card d ≤ Fintype.card {j : dOut // j ≠ o} := by
    have h3 : Fintype.card {j : dOut // j ≠ o} = Fintype.card dOut - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  exact ae_funDimWords_softmaxReadFam (wordRead b χ T) o μ fun μ' _ => hall _ ho μ'

end LSTM
