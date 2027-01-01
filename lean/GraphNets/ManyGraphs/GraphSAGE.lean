import GraphNets.General.Basis
import GraphNets.General.Graphs
import GraphNets.General.Moves
import GraphNets.General.Skew
import GraphNets.General.Volume

/-!
# Theorem 1 for GraphSAGE

Paper, Appendix A: "Let `x̄_v` be the mean of the features of the neighbors, and `h̄_v` the mean of
their states. The network computes `h_v = ReLU([x_v A₁, x̄_v B₁])`, `g_v = [h_v A₂, h̄_v B₂]`,
`softmax(g_v U / |g_v| + u)`."

* `sage`: this network.
* `ae_funDim_sage`: for almost all weights at least `d² + 3 d + 2` parameters are redundant.
* `sage_reddit`: the numbers for Reddit, `16,770` of `230,185`.
-/

namespace GraphNets

open Matrix MeasureTheory

variable {φ d κ : Type} [Fintype φ] [Fintype d] [Fintype κ]

/-- The parameters `(A₁, B₁, A₂, B₂, U, u)` of GraphSAGE. -/
abbrev SageParams (φ d κ : Type) : Type :=
  (φ → d → ℝ) × (φ → d → ℝ) × (d ⊕ d → d → ℝ) × (d ⊕ d → d → ℝ) × (d ⊕ d → κ → ℝ) × (κ → ℝ)

/-- **GraphSAGE** with two layers that take means over the neighbors. -/
noncomputable def sage : SageParams φ d κ → NodeInput φ → κ → ℝ
  | (A₁, B₁, A₂, B₂, U, u), G =>
    let h : Fin G.n → d ⊕ d → ℝ := fun v =>
      reluRow (Sum.elim (G.x v ᵥ* of A₁) (average (G.neighbors v) G.x ᵥ* of B₁))
    let g : d ⊕ d → ℝ :=
      Sum.elim (h G.node ᵥ* of A₂) (average (G.neighbors G.node) h ᵥ* of B₂)
    softmaxRow fun k => (g ᵥ* of U) k / Real.sqrt (∑ i, g i ^ 2) + u k

/-! ### The moves -/

/-- The states of all nodes after the first layer. -/
private noncomputable def sageStates (A₁ B₁ : φ → d → ℝ) (G : NodeInput φ) :
    Fin G.n → d ⊕ d → ℝ := fun v =>
  reluRow (Sum.elim (G.x v ᵥ* of A₁) (average (G.neighbors v) G.x ᵥ* of B₁))

/-- The output of the second layer for the states `s` and `s'` of the node and of its neighbors. -/
private noncomputable def sageOut (A₂ B₂ : d ⊕ d → d → ℝ) (U : d ⊕ d → κ → ℝ) (u : κ → ℝ)
    (s s' : d ⊕ d → ℝ) : κ → ℝ :=
  let g : d ⊕ d → ℝ := Sum.elim (s ᵥ* of A₂) (s' ᵥ* of B₂)
  softmaxRow fun k => (g ᵥ* of U) k / Real.sqrt (∑ i, g i ^ 2) + u k

/-- The network is the second layer after the first. -/
private theorem sage_eq (A₁ B₁ : φ → d → ℝ) (A₂ B₂ : d ⊕ d → d → ℝ) (U : d ⊕ d → κ → ℝ)
    (u : κ → ℝ) (G : NodeInput φ) : sage (A₁, B₁, A₂, B₂, U, u) G
      = sageOut A₂ B₂ U u (sageStates A₁ B₁ G G.node)
        (average (G.neighbors G.node) (sageStates A₁ B₁ G)) := rfl

/-- **Units:** positive factors `c` of the `2 d` hidden units keep the outputs. -/
private theorem sage_units (A₁ B₁ : φ → d → ℝ) (A₂ B₂ : d ⊕ d → d → ℝ) (U : d ⊕ d → κ → ℝ)
    (u : κ → ℝ) {c : d ⊕ d → ℝ} (hc : ∀ i, 0 < c i) (G : NodeInput φ) :
    sage (fun i j => c (.inl j) * A₁ i j, fun i j => c (.inr j) * B₁ i j,
      fun i j => (c i)⁻¹ * A₂ i j, fun i j => (c i)⁻¹ * B₂ i j, U, u) G
      = sage (A₁, B₁, A₂, B₂, U, u) G := by
  have h : sageStates (fun i j => c (.inl j) * A₁ i j) (fun i j => c (.inr j) * B₁ i j) G
      = fun v i => c i * sageStates A₁ B₁ G v i := by
    funext v
    rw [sageStates, sageStates, ← reluRow_mul hc]
    congr 1
    funext i
    rcases i with j | j
    · exact congrFun (vecMul_mul_col _ (fun j => c (.inl j)) A₁) j
    · exact congrFun (vecMul_mul_col _ (fun j => c (.inr j)) B₁) j
  rw [sage_eq, sage_eq, h, average_mul, sageOut, sageOut]
  simp only [vecMul_inv_mul_row hc]

/-- **Softmax:** the same numbers can be added to the scores of all classes. -/
private theorem sage_softmax (A₁ B₁ : φ → d → ℝ) (A₂ B₂ : d ⊕ d → d → ℝ) (U : d ⊕ d → κ → ℝ)
    (u : κ → ℝ) (b : d ⊕ d → ℝ) (β : ℝ) (G : NodeInput φ) :
    sage (A₁, B₁, A₂, B₂, fun i k => U i k + b i, fun k => u k + β) G
      = sage (A₁, B₁, A₂, B₂, U, u) G := by
  rw [sage_eq, sage_eq, sageOut, sageOut]
  simp only [vecMul_add_row, add_div, add_add_add_comm]
  exact softmaxRow_add_const _ _

/-- **Rotations and a factor:** the two halves of the state after the second layer can be rotated,
and multiplied by the same positive number, because the network divides by the length. -/
private theorem sage_rotate [DecidableEq d] (A₁ B₁ : φ → d → ℝ) (A₂ B₂ : d ⊕ d → d → ℝ)
    (U : d ⊕ d → κ → ℝ) (u : κ → ℝ) {M M' N N' : Matrix d d ℝ} {r : ℝ} (hr : 0 < r)
    (hM : M * M' = 1) (hN : N * N' = 1) (hM2 : ∀ s : d → ℝ, ∑ i, (s ᵥ* M) i ^ 2 = ∑ i, s i ^ 2)
    (hN2 : ∀ s : d → ℝ, ∑ i, (s ᵥ* N) i ^ 2 = ∑ i, s i ^ 2) (G : NodeInput φ) :
    sage (A₁, B₁, fun i j => r * (of A₂ * M) i j, fun i j => r * (of B₂ * N) i j,
      Sum.elim (fun i k => (M' * of fun i => U (.inl i)) i k)
        (fun i k => (N' * of fun i => U (.inr i)) i k), u) G
      = sage (A₁, B₁, A₂, B₂, U, u) G := by
  rw [sage_eq, sage_eq]
  generalize sageStates A₁ B₁ G G.node = s
  generalize average (G.neighbors G.node) (sageStates A₁ B₁ G) = s'
  -- one half of the state after the second layer, and what it adds to the scores
  have h1 : ∀ (A : d ⊕ d → d → ℝ) (M : Matrix d d ℝ) (s : d ⊕ d → ℝ),
      (s ᵥ* of fun i j => r * (of A * M) i j) = fun j => r * ((s ᵥ* of A) ᵥ* M) j :=
    fun A M s => by
      rw [vecMul_vecMul]
      exact vecMul_mul_col s (fun _ => r) (of A * M)
  have h2 : ∀ {M M' : Matrix d d ℝ} (_ : M * M' = 1) (p : d → ℝ) (U : d → κ → ℝ) (k : κ),
      ((fun j => r * (p ᵥ* M) j) ᵥ* (M' * of U)) k = r * (p ᵥ* of U) k := fun {M M'} h p U k => by
    have h3 : (fun j => r * (p ᵥ* M) j) = r • (p ᵥ* M) := rfl
    rw [h3, smul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc, h, Matrix.one_mul]
    rfl
  have h4 : ∀ (p q : d → ℝ) (W : d ⊕ d → κ → ℝ) (k : κ), (Sum.elim p q ᵥ* of W) k
      = (p ᵥ* of fun i => W (.inl i)) k + (q ᵥ* of fun i => W (.inr i)) k := fun p q W k => by
    simp only [vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, of_apply]
  have h5 : ∀ x y : ℝ, Real.sqrt (r ^ 2 * x + r ^ 2 * y) = r * Real.sqrt (x + y) := fun x y => by
    rw [← mul_add, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  simp only [sageOut, h1, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_pow,
    ← Finset.mul_sum, hM2, hN2, h5, h4]
  congr 1
  funext k
  have h6 := h2 hM (s ᵥ* of A₂) (fun i => U (.inl i)) k
  have h7 := h2 hN (s' ᵥ* of B₂) (fun i => U (.inr i)) k
  congr 1
  refine (congrArg (· / _) (congrArg₂ (· + ·) h6 h7)).trans ?_
  rw [← mul_add, mul_div_mul_left _ _ hr.ne']

/-! ### The velocities of the moves -/

/-- The velocity for the factors `exp (t a)` of the units. -/
private def unitVel (θ : SageParams φ d κ) : (d ⊕ d → ℝ) →ₗ[ℝ] SageParams φ d κ where
  toFun a := (fun i j => a (.inl j) * θ.1 i j, fun i j => a (.inr j) * θ.2.1 i j,
    fun i j => -a i * θ.2.2.1 i j, fun i j => -a i * θ.2.2.2.1 i j, 0, 0)
  map_add' a a' := by ext <;> simp <;> ring
  map_smul' c a := by ext <;> simp <;> ring

/-- The velocity for the numbers `t b` and `t β` that are added to the scores. -/
private def softmaxVel : (d ⊕ d → ℝ) × ℝ →ₗ[ℝ] SageParams φ d κ where
  toFun b := (0, 0, 0, 0, fun i _ => b.1 i, fun _ => b.2)
  map_add' b b' := by ext <;> simp
  map_smul' c b := by ext <;> simp

/-- The velocity for the rotations `exp (t K)` and `exp (t L)` and the factor `exp (t c)`. -/
private def rotateVel (θ : SageParams φ d κ) :
    (Skips.antisymmetric d × Skips.antisymmetric d) × ℝ →ₗ[ℝ] SageParams φ d κ where
  toFun w := (0, 0, fun i j => (of θ.2.2.1 * w.1.1.1) i j + w.2 * θ.2.2.1 i j,
    fun i j => (of θ.2.2.2.1 * w.1.2.1) i j + w.2 * θ.2.2.2.1 i j,
    Sum.elim (fun i k => (-w.1.1.1 * of fun i => θ.2.2.2.2.1 (.inl i)) i k)
      (fun i k => (-w.1.2.1 * of fun i => θ.2.2.2.2.1 (.inr i)) i k), 0)
  map_add' w w' := by
    ext i j
    all_goals try rcases i with i | i
    all_goals simp [Matrix.mul_add, Matrix.add_mul]
    all_goals ring
  map_smul' c w := by
    ext i j
    all_goals try rcases i with i | i
    all_goals simp
    all_goals ring

/-- The velocity of the move *Unit* is invisible. -/
private theorem unitVel_mem (θ : SageParams φ d κ) (a : d ⊕ d → ℝ) :
    unitVel θ a ∈ invisible sage θ := by
  refine mem_invisible_of_curve (fun t => (fun i j => Real.exp (t * a (.inl j)) * θ.1 i j,
    fun i j => Real.exp (t * a (.inr j)) * θ.2.1 i j,
    fun i j => (Real.exp (t * a i))⁻¹ * θ.2.2.1 i j,
    fun i j => (Real.exp (t * a i))⁻¹ * θ.2.2.2.1 i j, θ.2.2.2.2)) (by simp) ?_
    (.of_forall fun t G => sage_units θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1 θ.2.2.2.2.1 θ.2.2.2.2.2
      (fun i => Real.exp_pos (t * a i)) G)
  simp only [← Real.exp_neg, ← mul_neg]
  have h : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => Real.exp (t * x) * y) (x * y) 0 := fun x y =>
    (hasDerivAt_exp_mul x).mul_const y
  exact .prodMk (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h _ _) <|
    .prodMk (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h _ _) <|
    .prodMk (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h _ _) <|
    .prodMk (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h _ _) (hasDerivAt_const _ _)

/-- The velocity of the move *Softmax* is invisible. -/
private theorem softmaxVel_mem (θ : SageParams φ d κ) (b : (d ⊕ d → ℝ) × ℝ) :
    softmaxVel b ∈ invisible sage θ := by
  refine mem_invisible_of_line fun t G => ?_
  have h : θ + t • softmaxVel b = (θ.1, θ.2.1, θ.2.2.1, θ.2.2.2.1,
      fun i k => θ.2.2.2.2.1 i k + (t • b.1) i, fun k => θ.2.2.2.2.2 k + t * b.2) := by
    ext <;> simp [softmaxVel]
  rw [h]
  exact sage_softmax _ _ _ _ _ _ _ _ G

/-- The velocity of the rotations and of the factor is invisible. -/
private theorem rotateVel_mem (θ : SageParams φ d κ)
    (w : (Skips.antisymmetric d × Skips.antisymmetric d) × ℝ) :
    rotateVel θ w ∈ invisible sage θ := by
  classical
  obtain ⟨⟨⟨K, hK⟩, ⟨L, hL⟩⟩, c⟩ := w
  obtain ⟨M, M', hM0, hM0', hM, hMd, hMd', hM2⟩ := exists_rotation_curve hK
  obtain ⟨N, N', hN0, hN0', hN, hNd, hNd', hN2⟩ := exists_rotation_curve hL
  refine mem_invisible_of_curve (fun t => (θ.1, θ.2.1,
    fun i j => Real.exp (t * c) * (of θ.2.2.1 * M t) i j,
    fun i j => Real.exp (t * c) * (of θ.2.2.2.1 * N t) i j,
    Sum.elim (fun i k => (M' t * of fun i => θ.2.2.2.2.1 (.inl i)) i k)
      (fun i k => (N' t * of fun i => θ.2.2.2.2.1 (.inr i)) i k),
    θ.2.2.2.2.2)) ?_ ?_ (.of_forall fun t G => sage_rotate θ.1 θ.2.1 θ.2.2.1 θ.2.2.2.1
      θ.2.2.2.2.1 θ.2.2.2.2.2 (Real.exp_pos (t * c)) (hM t) (hN t) (hM2 t) (hN2 t) G)
  · ext i j
    all_goals try rcases i with i | i
    all_goals simp [hM0, hM0', hN0, hN0']
  have h : ∀ (A : d ⊕ d → d → ℝ) {G : ℝ → Matrix d d ℝ} {K : Matrix d d ℝ} (_ : G 0 = 1)
      (_ : ∀ i j, HasDerivAt (fun t => G t i j) (K i j) 0) (i : d ⊕ d) (j : d),
      HasDerivAt (fun t => Real.exp (t * c) * (of A * G t) i j)
        ((of A * K) i j + c * A i j) 0 := fun A {G K} h0 hG i j => by
    have := (hasDerivAt_exp_mul c).fun_mul (hasDerivAt_mul_right hG (of A) i j)
    simpa [h0, add_comm] using this
  refine .prodMk (hasDerivAt_const _ _) <| .prodMk (hasDerivAt_const _ _) <|
    .prodMk (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h _ hM0 hMd i j) <|
    .prodMk (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => h _ hN0 hNd i j) <|
    .prodMk (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun k => ?_) (hasDerivAt_const _ _)
  rcases i with i | i
  · exact hasDerivAt_mul_left hMd' _ i k
  · exact hasDerivAt_mul_left hNd' _ i k

/-- **Theorem 1 for GraphSAGE:** for almost all weights at least `d² + 3 d + 2` parameters are
redundant. -/
theorem ae_funDim_sage [Nonempty φ] [Nonempty d] [Nonempty κ] :
    ∀ᵐ θ : SageParams φ d κ, funDim sage θ + (Fintype.card d ^ 2 + 3 * Fintype.card d + 2)
      ≤ Module.finrank ℝ (SageParams φ d κ) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty φ›
  obtain ⟨k⟩ := ‹Nonempty κ›
  -- at almost all weights no unit has the weight zero for the feature `i`, and the first `d` rows
  -- of `A₂` and of `B₂` are invertible
  have h1 : ∀ᵐ θ : SageParams φ d κ, ∀ j, θ.1 i j ≠ 0 := ae_all_iff.2 fun j =>
    ae_volume_apply_ne_zero (p₀ := (fun _ _ => 1, 0))
      { toFun := fun θ : SageParams φ d κ => θ.1 i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } one_ne_zero
  have h2 : ∀ᵐ θ : SageParams φ d κ, ∀ j, θ.2.1 i j ≠ 0 := ae_all_iff.2 fun j =>
    ae_volume_apply_ne_zero (p₀ := (0, fun _ _ => 1, 0))
      { toFun := fun θ : SageParams φ d κ => θ.2.1 i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } one_ne_zero
  have h3 : ∀ᵐ θ : SageParams φ d κ, ((of θ.2.2.1).submatrix Sum.inl id).det ≠ 0 :=
    ae_volume_det_ne_zero (p₀ := (0, 0, Sum.elim (1 : Matrix d d ℝ) 0, 0))
      { toFun := fun θ : SageParams φ d κ => (of θ.2.2.1).submatrix Sum.inl id
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } (det_one.trans_ne one_ne_zero)
  have h4 : ∀ᵐ θ : SageParams φ d κ, ((of θ.2.2.2.1).submatrix Sum.inl id).det ≠ 0 :=
    ae_volume_det_ne_zero (p₀ := (0, 0, 0, Sum.elim (1 : Matrix d d ℝ) 0, 0))
      { toFun := fun θ : SageParams φ d κ => (of θ.2.2.2.1).submatrix Sum.inl id
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } (det_one.trans_ne one_ne_zero)
  filter_upwards [h1, h2, h3, h4] with θ h1 h2 h3 h4
  have h := funDim_add_le_of_injective (F := sage)
    ((unitVel θ).coprod (softmaxVel.coprod (rotateVel θ))) ?_ fun v =>
      add_mem (unitVel_mem θ v.1) (add_mem (softmaxVel_mem θ v.2.1) (rotateVel_mem θ v.2.2))
  · have hd := two_mul_finrank_skew_add (d := d)
    simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      Module.finrank_self] at h ⊢
    omega
  -- the velocities are independent
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨a, ⟨b, β⟩, ⟨⟨K, hK⟩, ⟨L, hL⟩⟩, c⟩ hv
  have ha : a = 0 := by
    funext j
    rcases j with j | j
    · have := congrFun (congrFun (congrArg Prod.fst hv) i) j
      simpa [unitVel, softmaxVel, rotateVel, h1 j] using this
    · have := congrFun (congrFun (congrArg (fun p => p.2.1) hv) i) j
      simpa [unitVel, softmaxVel, rotateVel, h2 j] using this
  subst ha
  have hA : of θ.2.2.1 * K + c • of θ.2.2.1 = 0 := by
    ext i j
    have := congrFun (congrFun (congrArg (fun p => p.2.2.1) hv) i) j
    simpa [unitVel, softmaxVel, rotateVel] using this
  have hB : of θ.2.2.2.1 * L + c • of θ.2.2.2.1 = 0 := by
    ext i j
    have := congrFun (congrFun (congrArg (fun p => p.2.2.2.1) hv) i) j
    simpa [unitVel, softmaxVel, rotateVel] using this
  obtain ⟨rfl, rfl⟩ := skew_eq_zero_of_mul_add_smul hK _ h3 hA
  obtain ⟨-, rfl⟩ := skew_eq_zero_of_mul_add_smul hL _ h4 hB
  have hb : b = 0 := by
    funext j
    have := congrFun (congrFun (congrArg (fun p => p.2.2.2.2.1) hv) j) k
    rcases j with j | j <;> simpa [unitVel, softmaxVel, rotateVel] using this
  have hβ : β = 0 := by
    have := congrFun (congrArg (fun p => p.2.2.2.2.2) hv) k
    simpa [unitVel, softmaxVel, rotateVel] using this
  subst hb hβ
  rfl

/-- GraphSAGE for Reddit has `230,185` parameters, and at least `16,770` of them are redundant. -/
theorem sage_reddit : Module.finrank ℝ (SageParams (Fin 602) (Fin 128) (Fin 41)) = 230185 ∧
    ∀ᵐ θ : SageParams (Fin 602) (Fin 128) (Fin 41), 16770 ≤ redundant sage θ := by
  have h : Module.finrank ℝ (SageParams (Fin 602) (Fin 128) (Fin 41)) = 230185 := by
    simp [Module.finrank_pi_fintype]
  refine ⟨h, ae_funDim_sage.mono fun θ hθ => ?_⟩
  rw [h, Fintype.card_fin] at hθ
  rw [redundant, h]
  omega

end GraphNets
