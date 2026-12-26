import NanoRecord.Model.Propagation

/-!
# The maps that keep every sublayer keep the function

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Proposition 1
(Symmetries of the record model), first sentence, for the maps of Appendix B that change the
parameters of one sublayer or of the small nets and keep its function:
(S1); (S2)(a) and (b); (S3); (S4)(a); (S5), lines 1, 2, 3, 5, 8 and 9.

The numbers `κ` of the maps are nonzero real numbers, where the paper has `c > 0`; the numbers
`λ` of (S3) are positive, and so is the number of line 9 of (S5) in `forward_S5_line9'`.
In (S1) the matrix `K` of a head with narrow queries is any orthogonal
matrix that commutes with the rotation, and for wide queries `K = blockdiag(A, B)` with such an
`A` and an orthogonal `B`; for distinct angles in `(0, π)` these are the matrices of the paper
(`orthogonal_commute_rotary_iff`). In (S2)(b), `forward_S2b` has the condition of the paper
that `‖v‖² > 10⁻⁸` for the values of layer 3 before and after the map, and
`forward_S2b_orthogonal` shows that an orthogonal `K` needs no condition.
-/

namespace NanoRecord

open Matrix Skips

variable {n : ℕ} {P pl hid V NB F cs cg : Type*} [Fintype P] [DecidableEq P] [Fintype pl]
  [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype F] [Fintype cs] [Fintype cg]
  (c : Consts n P pl V NB cs cg) (θ : Params P pl hid V NB F cs cg) (z : Fin n → V)

/-! ### (S1) Queries and keys -/

omit [DecidableEq P] [Fintype V] in
/-- A parameter has the layers of itself. The maps below replace one field of this term. -/
private theorem sameLayers_refl : SameLayers c θ θ z where
  E_eq := rfl
  D_eq := rfl
  B_eq := rfl
  Ev1_eq := rfl
  Ev2_eq := rfl
  Ev8_eq := rfl
  Ev10_eq := rfl
  lamS_eq := rfl
  ws_eq := rfl
  Γs_eq := rfl
  Γu_eq := rfl
  ra_eq := rfl
  rm_eq := rfl
  pre_eq _ := rfl
  post_eq _ _ _ := rfl
  kappa_eq _ := rfl
  Amu_eq := rfl
  Bmu_eq := rfl
  bmu_eq := rfl
  Anu_eq := rfl
  bnu_eq := rfl
  mixw_eq _ _ _ := rfl
  attn0 := rfl
  attn1 := rfl
  attn2 := rfl
  attn3 := rfl
  attn5 := rfl
  attn8 := rfl
  attn10 := rfl
  mlp_eq _ _ _ := rfl
  mlp8_eq _ := rfl
  mlp10_eq _ := rfl

omit [DecidableEq P] in
/-- **(S1), layer 0.** -/
theorem forward_S1_layer0 (K : P → Matrix (Rot pl) (Rot pl) ℝ)
    (hK : ∀ j, K j ∈ Matrix.orthogonalGroup (Rot pl) ℝ)
    (hc : ∀ j, K j * rotPlanes c.ϑ 1 = rotPlanes c.ϑ 1 * K j) :
    forward c { θ with a0 := θ.a0.mulQK fun i => K i.2 } z = forward c θ z := by
  classical
  exact forward_congr c θ _ z { sameLayers_refl c θ z with
    attn0 := attnPaired_mulQK c θ.a0 _ _ _ K hK hc }

omit [DecidableEq P] in
/-- **(S1), layer 2.** -/
theorem forward_S1_layer2 (K : P → Matrix (Rot pl) (Rot pl) ℝ)
    (hK : ∀ j, K j ∈ Matrix.orthogonalGroup (Rot pl) ℝ)
    (hc : ∀ j, K j * rotPlanes c.ϑ 1 = rotPlanes c.ϑ 1 * K j) :
    forward c { θ with a2 := θ.a2.mulQK fun i => K i.2 } z = forward c θ z := by
  classical
  exact forward_congr c θ _ z { sameLayers_refl c θ z with
    attn2 := attnPaired_mulQK c θ.a2 _ _ _ K hK hc }

omit [DecidableEq P] in
/-- **(S1), layer 5.** -/
theorem forward_S1_layer5 (K : P → Matrix (Rot pl) (Rot pl) ℝ)
    (hK : ∀ j, K j ∈ Matrix.orthogonalGroup (Rot pl) ℝ)
    (hc : ∀ j, K j * rotPlanes c.ϑ 1 = rotPlanes c.ϑ 1 * K j) :
    forward c { θ with a5 := θ.a5.mulQK fun i => K i.2 } z = forward c θ z := by
  classical
  exact forward_congr c θ _ z { sameLayers_refl c θ z with
    attn5 := attnPaired_mulQK c θ.a5 _ _ _ K hK hc }

omit [DecidableEq P] in
/-- **(S1), layer 1.** -/
theorem forward_S1_layer1 (K : Head P → Matrix (Rot pl) (Rot pl) ℝ)
    (hK : ∀ i, K i ∈ Matrix.orthogonalGroup (Rot pl) ℝ)
    (hc : ∀ i, K i * rotPlanes c.ϑ 1 = rotPlanes c.ϑ 1 * K i) :
    forward c { θ with a1 := θ.a1.mulQK K } z = forward c θ z := by
  classical
  exact forward_congr c θ _ z { sameLayers_refl c θ z with
    attn1 := attnNarrow_mulQK c θ.a1 _ _ _ _ K hK hc }

omit [DecidableEq P] in
/-- **(S1), layer 8.** -/
theorem forward_S1_layer8 (K : Head P → Matrix (Rot pl) (Rot pl) ℝ)
    (hK : ∀ i, K i ∈ Matrix.orthogonalGroup (Rot pl) ℝ)
    (hc : ∀ i, K i * rotPlanes c.ϑ 1 = rotPlanes c.ϑ 1 * K i) :
    forward c { θ with a8 := θ.a8.mulQK K } z = forward c θ z := by
  classical
  exact forward_congr c θ _ z { sameLayers_refl c θ z with
    attn8 := attnNarrow_mulQK c θ.a8 _ _ _ _ K hK hc }

omit [DecidableEq P] in
/-- **(S1), layer 3.** -/
theorem forward_S1_layer3 (A B : Head P → Matrix (Rot pl) (Rot pl) ℝ)
    (hA : ∀ i, A i ∈ Matrix.orthogonalGroup (Rot pl) ℝ)
    (hc : ∀ i, A i * rotPlanes c.ϑ 1 = rotPlanes c.ϑ 1 * A i)
    (hB : ∀ i, B i ∈ Matrix.orthogonalGroup (Rot pl) ℝ) :
    forward c { θ with a3 := θ.a3.mulQK fun i => wideBlock (A i) (B i) } z = forward c θ z := by
  classical
  exact forward_congr c θ _ z { sameLayers_refl c θ z with
    attn3 := attnWide_mulQK c θ.a3 _ _ _ _ _ A B hA hc hB }

omit [DecidableEq P] in
/-- **(S1), layer 10.** -/
theorem forward_S1_layer10 (A B : Head P → Matrix (Rot pl) (Rot pl) ℝ)
    (hA : ∀ i, A i ∈ Matrix.orthogonalGroup (Rot pl) ℝ)
    (hc : ∀ i, A i * rotPlanes c.ϑ 1 = rotPlanes c.ϑ 1 * A i)
    (hB : ∀ i, B i ∈ Matrix.orthogonalGroup (Rot pl) ℝ) :
    forward c { θ with a10 := θ.a10.mulQK fun i => wideBlock (A i) (B i) } z
      = forward c θ z := by
  classical
  exact forward_congr c θ _ z { sameLayers_refl c θ z with
    attn10 := attnWide_mulQK c θ.a10 _ _ _ _ _ A B hA hc hB }

/-! ### (S2) Values and outputs, (a) and (b) -/

/-- A zero `aux` stays zero when its rows are multiplied by matrices. -/
private theorem zero_aux_vecMul {hd v : Type*} [Fintype v] (L : hd → Matrix v v ℝ) :
    (fun (t : Fin n) (i : hd) => (0 : Fin n → hd → v → ℝ) t i ᵥ* L i) = 0 := by
  funext t i
  exact Matrix.zero_vecMul _

omit [DecidableEq P] in
/-- **(S2)(a), layer 0:** one invertible `L` for both heads of every pair. -/
theorem forward_S2a_layer0 (L : P → Matrix (Wide pl) (Wide pl) ℝ)
    (hL : ∀ j, IsUnit (L j).det) :
    forward c { θ with a0 := θ.a0.mulVO (fun i => L i.2) fun i => (L i.2)⁻¹ } z
      = forward c θ z := by
  classical
  refine forward_congr c θ _ z { sameLayers_refl c θ z with attn0 := ?_ }
  have h := attnPaired_mulVO c θ.a0 (θ.a0.s1 * θ.pa 0) (normS c (c0 c θ z)) 0 L hL
  rw [zero_aux_vecMul (fun i : Head P => L i.2)] at h
  exact h

omit [DecidableEq P] in
/-- **(S2)(a), layer 5.** -/
theorem forward_S2a_layer5 (L : P → Matrix (Wide pl) (Wide pl) ℝ)
    (hL : ∀ j, IsUnit (L j).det) :
    forward c { θ with a5 := θ.a5.mulVO (fun i => L i.2) fun i => (L i.2)⁻¹ } z
      = forward c θ z := by
  classical
  refine forward_congr c θ _ z { sameLayers_refl c θ z with attn5 := ?_ }
  have h := attnPaired_mulVO c θ.a5 (θ.a5.s1 * θ.pa 5) (normS c (h4 c θ z)) 0 L hL
  rw [zero_aux_vecMul (fun i : Head P => L i.2)] at h
  exact h

omit [DecidableEq P] [Fintype V] in
/-- The stream after layer 2 does not read the attention parameters of layer 3. -/
private theorem h2_update_a3 (a : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)) :
    h2 c { θ with a3 := a } z = h2 c θ z := by
  have hx0 : x0 c { θ with a3 := a } z = x0 c θ z := by unfold x0; rfl
  have hng : ngram c { θ with a3 := a } z = ngram c θ z := by unfold ngram; rfl
  have hpre : gpre c { θ with a3 := a } z = gpre c θ z := by unfold gpre; rw [hx0]
  have hstep : ∀ j r p (x : Stream n P pl),
      mlpStep c { θ with a3 := a } j r p x = mlpStep c θ j r p x := by
    intro j r p x; unfold mlpStep; rfl
  have hc0 : c0 c { θ with a3 := a } z = c0 c θ z := by unfold c0; rw [hx0, hng, hpre]
  have hb0 : hbar0 c { θ with a3 := a } z = hbar0 c θ z := by
    unfold hbar0; rw [hc0, hx0, hpre]
  have hh0 : h0 c { θ with a3 := a } z = h0 c θ z := by unfold h0; rw [hb0, hstep]
  have hb1 : hbar1 c { θ with a3 := a } z = hbar1 c θ z := by
    unfold hbar1; rw [hh0, hx0, hng, hpre]
  have hh1 : h1 c { θ with a3 := a } z = h1 c θ z := by unfold h1; rw [hb1, hstep]
  have hb2 : hbar2 c { θ with a3 := a } z = hbar2 c θ z := by
    unfold hbar2; rw [hh1, hx0, hpre]
  unfold h2; rw [hb2, hstep]

omit [DecidableEq P] in
/-- **(S2)(b), layer 3:** `K_i = κ_i O_i` with `O_i` orthogonal, where every value of layer 3
has `‖v‖² > 10⁻⁸` before and after the map. -/
theorem forward_S2b (κ : Head P → ℝ) (O : Head P → Matrix (Wide pl) (Wide pl) ℝ)
    (hO : ∀ i, O i ∈ Matrix.orthogonalGroup (Wide pl) ℝ) (hbefore : ValuesAbove3 c θ z)
    (hafter : ValuesAbove3 c
      { θ with a3 := θ.a3.mulVO (fun i => κ i • O i) fun i => (κ i • O i)⁻¹ } z) :
    forward c { θ with a3 := θ.a3.mulVO (fun i => κ i • O i) fun i => (κ i • O i)⁻¹ } z
      = forward c θ z := by
  classical
  have hafter' : ∀ t i, (1e-8 : ℝ) < κ i ^ 2 *
      (θ.a3.val (normS c (h2 c θ z)) 0 t i ⬝ᵥ θ.a3.val (normS c (h2 c θ z)) 0 t i) := by
    intro t i
    have h := hafter t i
    rw [h2_update_a3] at h
    have hv : (θ.a3.mulVO (fun i => κ i • O i) fun i => (κ i • O i)⁻¹).val
        (normS c (h2 c θ z)) 0 t i = κ i • (θ.a3.val (normS c (h2 c θ z)) 0 t i ᵥ* O i) := by
      simp only [AttnParams.val, AttnParams.mulVO, Pi.zero_apply, add_zero, Matrix.smul_vecMul,
        ← Matrix.vecMul_vecMul, Matrix.vecMul_smul, smul_comm (κ i)]
    have hO' : O i * (O i)ᵀ = 1 := Matrix.mem_orthogonalGroup_iff _ _ |>.1 (hO i)
    have hdot : ∀ v : Wide pl → ℝ, (v ᵥ* O i) ⬝ᵥ (v ᵥ* O i) = v ⬝ᵥ v := by
      intro v
      rw [← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hO',
        Matrix.vecMul_one]
    change (1e-8 : ℝ) < (θ.a3.mulVO (fun i => κ i • O i) fun i => (κ i • O i)⁻¹).val
      (normS c (h2 c θ z)) 0 t i ⬝ᵥ (θ.a3.mulVO (fun i => κ i • O i) fun i => (κ i • O i)⁻¹).val
      (normS c (h2 c θ z)) 0 t i at h
    rw [hv, smul_dotProduct, dotProduct_smul, hdot, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← pow_two] at h
    exact h
  refine forward_congr c θ _ z { sameLayers_refl c θ z with attn3 := ?_ }
  have h := attnWide_mulVO_some c θ.a3 (θ.a3.s1 * θ.pa 3) (normS c (h2 c θ z)) 0
    (fun t i => gpre c θ z t (OutPre.α3 i)) (fun t i => gpre c θ z t (OutPre.a3 i)) κ O hO
    hbefore hafter'
  rw [zero_aux_vecMul (fun i => κ i • O i)] at h
  exact h

omit [DecidableEq P] in
/-- **(S2)(b) with `c = 1`:** an orthogonal `K_i` keeps the function for all weights. -/
theorem forward_S2b_orthogonal (O : Head P → Matrix (Wide pl) (Wide pl) ℝ)
    (hO : ∀ i, O i ∈ Matrix.orthogonalGroup (Wide pl) ℝ) :
    forward c { θ with a3 := θ.a3.mulVO O fun i => (O i)⁻¹ } z = forward c θ z := by
  classical
  refine forward_congr c θ _ z { sameLayers_refl c θ z with attn3 := ?_ }
  have h := attnWide_mulVO_orthogonal c θ.a3 (θ.a3.s1 * θ.pa 3) (normS c (h2 c θ z)) 0
    (some fun t i => gpre c θ z t (OutPre.α3 i)) (fun t i => gpre c θ z t (OutPre.a3 i)) O hO
  rw [zero_aux_vecMul O] at h
  exact h

/-! ### (S3) Hidden units -/

omit [DecidableEq P] in
/-- **(S3):** `(c_i, a_i) ↦ (λ c_i, a_i / λ²)` with `λ > 0`, here for all hidden units of all
eleven MLPs at once, with one `λ` for each. -/
theorem forward_S3 (lam : Fin 11 → hid → ℝ) (hlam : ∀ j i, 0 < lam j i) :
    forward c
        { θ with
          Wr := fun j => Matrix.of fun ch i => θ.Wr j ch i * lam j i
          Ww := fun j => Matrix.of fun i ch => θ.Ww j i ch / lam j i ^ 2 } z
      = forward c θ z := by
  classical
  have hm : ∀ j nr, mlp (Matrix.of fun ch i => θ.Wr j ch i * lam j i)
      (Matrix.of fun i ch => θ.Ww j i ch / lam j i ^ 2) nr = mlp (θ.Wr j) (θ.Ww j) nr :=
    fun j nr => mlp_rescale (θ.Wr j) (θ.Ww j) (lam j) (hlam j) nr
  exact forward_congr c θ _ z { sameLayers_refl c θ z with
    mlp_eq := fun j _ nr => congrArg (θ.pm j • ·) (hm j nr)
    mlp8_eq := fun nr => congrArg (θ.pm 8 • ·) (congrArg₂ (· + ·) (hm 7 nr) (hm 8 nr))
    mlp10_eq := fun nr => hm 10 nr }

/-! ### (S4)(a) The final mix -/

omit [DecidableEq P] in
/-- **(S4)(a):** `B_ν[·, k] ↦ B_ν[·, k] + ι_k` and `Δ_{·,k,g} ↦ Δ_{·,k,g} − ι_k` for all `g`,
here for all sources `k` at once. -/
theorem forward_S4a (ι : Fin 10 → F → ℝ) :
    forward c
        { θ with
          Bnu := Matrix.of fun f k => θ.Bnu f k + ι k f
          Δ := fun f k g => θ.Δ f k g - ι k f } z
      = forward c θ z := by
  classical
  refine forward_congr c θ _ z { sameLayers_refl c θ z with mixw_eq := fun f k g => ?_ }
  change θ.Bnu f k + ι k f + (θ.Δ f k g - ι k f) = θ.Bnu f k + θ.Δ f k g
  ring

/-! ### (S5) Gains, lines 1, 2, 3, 5, 8, 9 -/

omit [DecidableEq P] in
/-- **(S5), line 1:** `s₀^ℓ` times `κ`, and `W_Q`, `W_K`, `W_V` of the layer divided by `κ`. -/
theorem forward_S5_line1 (ℓ : AttLayer) {κ : ℝ} (hκ : κ ≠ 0) :
    forward c (θ.mapAttn ℓ (AttnParams.scaleS0 κ)) z = forward c θ z := by
  classical
  cases ℓ
  · exact forward_congr c θ _ z { sameLayers_refl c θ z with
      attn0 := attnPaired_scaleS0 c θ.a0 _ _ _ hκ }
  · exact forward_congr c θ _ z { sameLayers_refl c θ z with
      attn1 := attnNarrow_scaleS0 c θ.a1 _ _ _ _ hκ }
  · exact forward_congr c θ _ z { sameLayers_refl c θ z with
      attn2 := attnPaired_scaleS0 c θ.a2 _ _ _ hκ }
  · exact forward_congr c θ _ z { sameLayers_refl c θ z with
      attn3 := attnWide_scaleS0 c θ.a3 _ _ _ _ _ hκ }
  · exact forward_congr c θ _ z { sameLayers_refl c θ z with
      attn5 := attnPaired_scaleS0 c θ.a5 _ _ _ hκ }
  · exact forward_congr c θ _ z { sameLayers_refl c θ z with
      attn8 := attnNarrow_scaleS0 c θ.a8 _ _ _ _ hκ }
  · exact forward_congr c θ _ z { sameLayers_refl c θ z with
      attn10 := attnWide_scaleS0 c θ.a10 _ _ _ _ _ hκ }

/-! The gain `s₁` of an attention layer is read only in its product with `p_a`, and `scaleS1`
differs from `scaleWO` only in `s₁`. -/

omit [DecidableEq P] [Fintype V] [Fintype cs] [Fintype cg] in
private theorem attnPaired_scaleS1_eq (a : AttnParams (Chan P pl) (Head P) (Rot pl) (Wide pl))
    (x : ℝ) (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ) (κ : ℝ) :
    attnPaired c (AttnParams.scaleS1 κ a) x nr aux
      = attnPaired c (AttnParams.scaleWO (fun _ => κ) a) x nr aux := by
  unfold attnPaired; rfl

omit [DecidableEq P] [Fintype V] [Fintype cs] [Fintype cg] in
private theorem attnNarrow_scaleS1_eq (a : AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl))
    (x : ℝ) (nr : Stream n P pl) (aux : Fin n → Head P → Rot pl → ℝ)
    (α : Option (Fin n → Head P → ℝ)) (κ : ℝ) :
    attnNarrow c (AttnParams.scaleS1 κ a) x nr aux α
      = attnNarrow c (AttnParams.scaleWO (fun _ => κ) a) x nr aux α := by
  unfold attnNarrow; rfl

omit [DecidableEq P] [Fintype V] [Fintype cs] [Fintype cg] in
private theorem attnWide_scaleS1_eq (a : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl))
    (x : ℝ) (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ)
    (α : Option (Fin n → Head P → ℝ)) (g : Fin n → Head P → ℝ) (κ : ℝ) :
    attnWide c (AttnParams.scaleS1 κ a) x nr aux α g
      = attnWide c (AttnParams.scaleWO (fun _ => κ) a) x nr aux α g := by
  unfold attnWide; rfl

omit [DecidableEq P] in
/-- **(S5), line 2:** `s₁^ℓ` times `κ`, and `W_O` of the layer divided by `κ`. -/
theorem forward_S5_line2 (ℓ : AttLayer) {κ : ℝ} (hκ : κ ≠ 0) :
    forward c (θ.mapAttn ℓ (AttnParams.scaleS1 κ)) z = forward c θ z := by
  classical
  cases ℓ
  · refine forward_congr c θ _ z { sameLayers_refl c θ z with attn0 := ?_ }
    change attnPaired c (AttnParams.scaleS1 κ θ.a0) (κ * θ.a0.s1 * θ.pa 0) _ _ = _
    rw [attnPaired_scaleS1_eq, mul_assoc, attnPaired_scaleWO _ _ _ _ _ hκ]
  · refine forward_congr c θ _ z { sameLayers_refl c θ z with attn1 := ?_ }
    change attnNarrow c (AttnParams.scaleS1 κ θ.a1) (κ * θ.a1.s1 * θ.pa 1) _ _ _ = _
    rw [attnNarrow_scaleS1_eq, mul_assoc, attnNarrow_scaleWO _ _ _ _ _ _ hκ]
  · refine forward_congr c θ _ z { sameLayers_refl c θ z with attn2 := ?_ }
    change attnPaired c (AttnParams.scaleS1 κ θ.a2) (κ * θ.a2.s1 * θ.pa 2) _ _ = _
    rw [attnPaired_scaleS1_eq, mul_assoc, attnPaired_scaleWO _ _ _ _ _ hκ]
  · refine forward_congr c θ _ z { sameLayers_refl c θ z with attn3 := ?_ }
    change attnWide c (AttnParams.scaleS1 κ θ.a3) (κ * θ.a3.s1 * θ.pa 3) _ _ _ _ = _
    rw [attnWide_scaleS1_eq, mul_assoc, attnWide_scaleWO _ _ _ _ _ _ _ hκ]
  · refine forward_congr c θ _ z { sameLayers_refl c θ z with attn5 := ?_ }
    change attnPaired c (AttnParams.scaleS1 κ θ.a5) (κ * θ.a5.s1 * θ.pa 5) _ _ = _
    rw [attnPaired_scaleS1_eq, mul_assoc, attnPaired_scaleWO _ _ _ _ _ hκ]
  · refine forward_congr c θ _ z { sameLayers_refl c θ z with attn8 := ?_ }
    change attnNarrow c (AttnParams.scaleS1 κ θ.a8) (κ * θ.a8.s1 * θ.pa 8) _ _ _ = _
    rw [attnNarrow_scaleS1_eq, mul_assoc, attnNarrow_scaleWO _ _ _ _ _ _ hκ]
  · refine forward_congr c θ _ z { sameLayers_refl c θ z with attn10 := ?_ }
    change attnWide c (AttnParams.scaleS1 κ θ.a10) (κ * θ.a10.s1) _ _ _ _ = _
    rw [attnWide_scaleS1_eq, attnWide_scaleWO _ _ _ _ _ _ _ hκ]

/-- A gain other than the changed one is kept. -/
private theorem gain_update_of_ne (pa : Fin 11 → ℝ) {ℓ m : Fin 11} (h : m ≠ ℓ) (κ s : ℝ) :
    s * Function.update pa ℓ (κ * pa ℓ) m = s * pa m := by
  rw [Function.update_of_ne h]

omit [DecidableEq P] in
/-- **(S5), line 3:** `p_a^ℓ` times `κ`, and `W_O` of the layer divided by `κ`, for the six
attention layers before the last. -/
theorem forward_S5_line3 (ℓ : AttLayer) (hℓ : ℓ ≠ AttLayer.l10) {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        { θ.mapAttn ℓ (AttnParams.scaleWO fun _ => κ) with
          pa := Function.update θ.pa ℓ.idx (κ * θ.pa ℓ.idx) } z
      = forward c θ z := by
  classical
  cases ℓ
  · refine forward_congr c θ _ z { sameLayers_refl c θ z with
      attn0 := ?_
      attn1 := congrArg (fun x => attnNarrow c θ.a1 x _ _ _)
        (gain_update_of_ne θ.pa (show (1 : Fin 11) ≠ 0 by decide) κ θ.a1.s1)
      attn2 := congrArg (fun x => attnPaired c θ.a2 x _ _)
        (gain_update_of_ne θ.pa (show (2 : Fin 11) ≠ 0 by decide) κ θ.a2.s1)
      attn3 := congrArg (fun x => attnWide c θ.a3 x _ _ _ _)
        (gain_update_of_ne θ.pa (show (3 : Fin 11) ≠ 0 by decide) κ θ.a3.s1)
      attn5 := congrArg (fun x => attnPaired c θ.a5 x _ _)
        (gain_update_of_ne θ.pa (show (5 : Fin 11) ≠ 0 by decide) κ θ.a5.s1)
      attn8 := congrArg (fun x => attnNarrow c θ.a8 x _ _ _)
        (gain_update_of_ne θ.pa (show (8 : Fin 11) ≠ 0 by decide) κ θ.a8.s1) }
    change attnPaired c (AttnParams.scaleWO (fun _ => κ) θ.a0)
      (θ.a0.s1 * Function.update θ.pa 0 (κ * θ.pa 0) 0) _ _ = _
    rw [Function.update_self, mul_left_comm, attnPaired_scaleWO _ _ _ _ _ hκ]
  · refine forward_congr c θ _ z { sameLayers_refl c θ z with
      attn1 := ?_
      attn0 := congrArg (fun x => attnPaired c θ.a0 x _ _)
        (gain_update_of_ne θ.pa (show (0 : Fin 11) ≠ 1 by decide) κ θ.a0.s1)
      attn2 := congrArg (fun x => attnPaired c θ.a2 x _ _)
        (gain_update_of_ne θ.pa (show (2 : Fin 11) ≠ 1 by decide) κ θ.a2.s1)
      attn3 := congrArg (fun x => attnWide c θ.a3 x _ _ _ _)
        (gain_update_of_ne θ.pa (show (3 : Fin 11) ≠ 1 by decide) κ θ.a3.s1)
      attn5 := congrArg (fun x => attnPaired c θ.a5 x _ _)
        (gain_update_of_ne θ.pa (show (5 : Fin 11) ≠ 1 by decide) κ θ.a5.s1)
      attn8 := congrArg (fun x => attnNarrow c θ.a8 x _ _ _)
        (gain_update_of_ne θ.pa (show (8 : Fin 11) ≠ 1 by decide) κ θ.a8.s1) }
    change attnNarrow c (AttnParams.scaleWO (fun _ => κ) θ.a1)
      (θ.a1.s1 * Function.update θ.pa 1 (κ * θ.pa 1) 1) _ _ _ = _
    rw [Function.update_self, mul_left_comm, attnNarrow_scaleWO _ _ _ _ _ _ hκ]
  · refine forward_congr c θ _ z { sameLayers_refl c θ z with
      attn2 := ?_
      attn0 := congrArg (fun x => attnPaired c θ.a0 x _ _)
        (gain_update_of_ne θ.pa (show (0 : Fin 11) ≠ 2 by decide) κ θ.a0.s1)
      attn1 := congrArg (fun x => attnNarrow c θ.a1 x _ _ _)
        (gain_update_of_ne θ.pa (show (1 : Fin 11) ≠ 2 by decide) κ θ.a1.s1)
      attn3 := congrArg (fun x => attnWide c θ.a3 x _ _ _ _)
        (gain_update_of_ne θ.pa (show (3 : Fin 11) ≠ 2 by decide) κ θ.a3.s1)
      attn5 := congrArg (fun x => attnPaired c θ.a5 x _ _)
        (gain_update_of_ne θ.pa (show (5 : Fin 11) ≠ 2 by decide) κ θ.a5.s1)
      attn8 := congrArg (fun x => attnNarrow c θ.a8 x _ _ _)
        (gain_update_of_ne θ.pa (show (8 : Fin 11) ≠ 2 by decide) κ θ.a8.s1) }
    change attnPaired c (AttnParams.scaleWO (fun _ => κ) θ.a2)
      (θ.a2.s1 * Function.update θ.pa 2 (κ * θ.pa 2) 2) _ _ = _
    rw [Function.update_self, mul_left_comm, attnPaired_scaleWO _ _ _ _ _ hκ]
  · refine forward_congr c θ _ z { sameLayers_refl c θ z with
      attn3 := ?_
      attn0 := congrArg (fun x => attnPaired c θ.a0 x _ _)
        (gain_update_of_ne θ.pa (show (0 : Fin 11) ≠ 3 by decide) κ θ.a0.s1)
      attn1 := congrArg (fun x => attnNarrow c θ.a1 x _ _ _)
        (gain_update_of_ne θ.pa (show (1 : Fin 11) ≠ 3 by decide) κ θ.a1.s1)
      attn2 := congrArg (fun x => attnPaired c θ.a2 x _ _)
        (gain_update_of_ne θ.pa (show (2 : Fin 11) ≠ 3 by decide) κ θ.a2.s1)
      attn5 := congrArg (fun x => attnPaired c θ.a5 x _ _)
        (gain_update_of_ne θ.pa (show (5 : Fin 11) ≠ 3 by decide) κ θ.a5.s1)
      attn8 := congrArg (fun x => attnNarrow c θ.a8 x _ _ _)
        (gain_update_of_ne θ.pa (show (8 : Fin 11) ≠ 3 by decide) κ θ.a8.s1) }
    change attnWide c (AttnParams.scaleWO (fun _ => κ) θ.a3)
      (θ.a3.s1 * Function.update θ.pa 3 (κ * θ.pa 3) 3) _ _ _ _ = _
    rw [Function.update_self, mul_left_comm, attnWide_scaleWO _ _ _ _ _ _ _ hκ]
  · refine forward_congr c θ _ z { sameLayers_refl c θ z with
      attn5 := ?_
      attn0 := congrArg (fun x => attnPaired c θ.a0 x _ _)
        (gain_update_of_ne θ.pa (show (0 : Fin 11) ≠ 5 by decide) κ θ.a0.s1)
      attn1 := congrArg (fun x => attnNarrow c θ.a1 x _ _ _)
        (gain_update_of_ne θ.pa (show (1 : Fin 11) ≠ 5 by decide) κ θ.a1.s1)
      attn2 := congrArg (fun x => attnPaired c θ.a2 x _ _)
        (gain_update_of_ne θ.pa (show (2 : Fin 11) ≠ 5 by decide) κ θ.a2.s1)
      attn3 := congrArg (fun x => attnWide c θ.a3 x _ _ _ _)
        (gain_update_of_ne θ.pa (show (3 : Fin 11) ≠ 5 by decide) κ θ.a3.s1)
      attn8 := congrArg (fun x => attnNarrow c θ.a8 x _ _ _)
        (gain_update_of_ne θ.pa (show (8 : Fin 11) ≠ 5 by decide) κ θ.a8.s1) }
    change attnPaired c (AttnParams.scaleWO (fun _ => κ) θ.a5)
      (θ.a5.s1 * Function.update θ.pa 5 (κ * θ.pa 5) 5) _ _ = _
    rw [Function.update_self, mul_left_comm, attnPaired_scaleWO _ _ _ _ _ hκ]
  · refine forward_congr c θ _ z { sameLayers_refl c θ z with
      attn8 := ?_
      attn0 := congrArg (fun x => attnPaired c θ.a0 x _ _)
        (gain_update_of_ne θ.pa (show (0 : Fin 11) ≠ 8 by decide) κ θ.a0.s1)
      attn1 := congrArg (fun x => attnNarrow c θ.a1 x _ _ _)
        (gain_update_of_ne θ.pa (show (1 : Fin 11) ≠ 8 by decide) κ θ.a1.s1)
      attn2 := congrArg (fun x => attnPaired c θ.a2 x _ _)
        (gain_update_of_ne θ.pa (show (2 : Fin 11) ≠ 8 by decide) κ θ.a2.s1)
      attn3 := congrArg (fun x => attnWide c θ.a3 x _ _ _ _)
        (gain_update_of_ne θ.pa (show (3 : Fin 11) ≠ 8 by decide) κ θ.a3.s1)
      attn5 := congrArg (fun x => attnPaired c θ.a5 x _ _)
        (gain_update_of_ne θ.pa (show (5 : Fin 11) ≠ 8 by decide) κ θ.a5.s1) }
    change attnNarrow c (AttnParams.scaleWO (fun _ => κ) θ.a8)
      (θ.a8.s1 * Function.update θ.pa 8 (κ * θ.pa 8) 8) _ _ _ = _
    rw [Function.update_self, mul_left_comm, attnNarrow_scaleWO _ _ _ _ _ _ hκ]
  · exact absurd rfl hℓ

omit [DecidableEq P] [DecidableEq pl] in
/-- The gain of an MLP times `κ`, and its `W_write` divided by `κ`. -/
private theorem smul_mlp_smul_write (Wr : Matrix (Chan P pl) hid ℝ)
    (Ww : Matrix hid (Chan P pl) ℝ) (p : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (nr : Chan P pl → ℝ) :
    (κ * p) • mlp Wr (κ⁻¹ • Ww) nr = p • mlp Wr Ww nr := by
  classical
  rw [mlp_smul_write, smul_smul]
  congr 1
  field_simp

omit [DecidableEq P] in
/-- (S5), line 5, for a layer `ℓ` with one MLP. -/
private theorem forward_S5_line5_aux (ℓ : Fin 11) (h7 : ℓ ≠ 7) (h8 : ℓ ≠ 8) (h10 : ℓ ≠ 10)
    {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        { θ with
          pm := Function.update θ.pm ℓ (κ * θ.pm ℓ)
          Ww := Function.update θ.Ww ℓ (κ⁻¹ • θ.Ww ℓ) } z
      = forward c θ z := by
  classical
  refine forward_congr c θ _ z { sameLayers_refl c θ z with
    mlp_eq := fun j _ nr => ?_, mlp8_eq := fun nr => ?_, mlp10_eq := fun nr => ?_ }
  · change Function.update θ.pm ℓ (κ * θ.pm ℓ) j
        • mlp (θ.Wr j) (Function.update θ.Ww ℓ (κ⁻¹ • θ.Ww ℓ) j) nr = _
    by_cases hj : j = ℓ
    · subst hj
      rw [Function.update_self, Function.update_self, smul_mlp_smul_write _ _ _ hκ]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  · change Function.update θ.pm ℓ (κ * θ.pm ℓ) 8
        • (mlp (θ.Wr 7) (Function.update θ.Ww ℓ (κ⁻¹ • θ.Ww ℓ) 7) nr
          + mlp (θ.Wr 8) (Function.update θ.Ww ℓ (κ⁻¹ • θ.Ww ℓ) 8) nr) = _
    rw [Function.update_of_ne h8.symm, Function.update_of_ne h7.symm,
      Function.update_of_ne h8.symm]
  · change mlp (θ.Wr 10) (Function.update θ.Ww ℓ (κ⁻¹ • θ.Ww ℓ) 10) nr = _
    rw [Function.update_of_ne h10.symm]

omit [DecidableEq P] in
/-- **(S5), line 5, layers 0 to 6:** `p_m^ℓ` times `κ`, and `W_write^ℓ` divided by `κ`. -/
theorem forward_S5_line5 (ℓ : Fin 11) (hℓ : (ℓ : ℕ) ≤ 6) {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        { θ with
          pm := Function.update θ.pm ℓ (κ * θ.pm ℓ)
          Ww := Function.update θ.Ww ℓ (κ⁻¹ • θ.Ww ℓ) } z
      = forward c θ z := by
  refine forward_S5_line5_aux c θ z ℓ ?_ ?_ ?_ hκ <;> rintro rfl <;> exact absurd hℓ (by decide)

omit [DecidableEq P] in
/-- **(S5), line 5, layer 8:** `p_m⁸` times `κ`, and `W_write` of the MLPs `8` and `8'` (the
numbers `7` and `8`) divided by `κ`. -/
theorem forward_S5_line5_layer8 {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        { θ with
          pm := Function.update θ.pm 8 (κ * θ.pm 8)
          Ww := Function.update (Function.update θ.Ww 7 (κ⁻¹ • θ.Ww 7)) 8 (κ⁻¹ • θ.Ww 8) } z
      = forward c θ z := by
  classical
  refine forward_congr c θ _ z { sameLayers_refl c θ z with
    mlp_eq := fun j hj nr => ?_, mlp8_eq := fun nr => ?_, mlp10_eq := fun nr => ?_ }
  · have h7 : j ≠ 7 := by rintro rfl; exact absurd hj (by decide)
    have h8 : j ≠ 8 := by rintro rfl; exact absurd hj (by decide)
    change Function.update θ.pm 8 (κ * θ.pm 8) j • mlp (θ.Wr j) (Function.update
      (Function.update θ.Ww 7 (κ⁻¹ • θ.Ww 7)) 8 (κ⁻¹ • θ.Ww 8) j) nr = _
    rw [Function.update_of_ne h8, Function.update_of_ne h8, Function.update_of_ne h7]
  · change Function.update θ.pm 8 (κ * θ.pm 8) 8
        • (mlp (θ.Wr 7) (Function.update
            (Function.update θ.Ww 7 (κ⁻¹ • θ.Ww 7)) 8 (κ⁻¹ • θ.Ww 8) 7) nr
          + mlp (θ.Wr 8) (Function.update
            (Function.update θ.Ww 7 (κ⁻¹ • θ.Ww 7)) 8 (κ⁻¹ • θ.Ww 8) 8) nr) = _
    rw [Function.update_self, Function.update_self, Function.update_of_ne (by decide),
      Function.update_self, smul_add, smul_add, smul_mlp_smul_write _ _ _ hκ,
      smul_mlp_smul_write _ _ _ hκ]
  · change mlp (θ.Wr 10) (Function.update
      (Function.update θ.Ww 7 (κ⁻¹ • θ.Ww 7)) 8 (κ⁻¹ • θ.Ww 8) 10) nr = _
    rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]

omit [DecidableEq P] in
/-- **(S5), line 5, layer 9.** -/
theorem forward_S5_line5_layer9 {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        { θ with
          pm := Function.update θ.pm 9 (κ * θ.pm 9)
          Ww := Function.update θ.Ww 9 (κ⁻¹ • θ.Ww 9) } z
      = forward c θ z := by
  exact forward_S5_line5_aux c θ z 9 (by decide) (by decide) (by decide) hκ

omit [DecidableEq P] in
/-- **(S5), line 8:** `γ` times `κ`, and `B_pre`, `b_pre`, `B_post`, `b_post` divided by `κ`. -/
theorem forward_S5_line8 {κ : ℝ} (hκ : κ ≠ 0) :
    forward c
        { θ with
          γ := κ * θ.γ
          Bpre := κ⁻¹ • θ.Bpre
          bpre := κ⁻¹ • θ.bpre
          Bpost := κ⁻¹ • θ.Bpost
          bpost := κ⁻¹ • θ.bpost } z
      = forward c θ z := by
  classical
  have key : ∀ {o : Type _} (f : F → ℝ) (B : Matrix F o ℝ) (b : o → ℝ),
      (κ * θ.γ) • (f ᵥ* (κ⁻¹ • B) + κ⁻¹ • b) = θ.γ • (f ᵥ* B + b) := by
    intro o f B b
    rw [Matrix.vecMul_smul, ← smul_add, smul_smul]
    congr 1
    field_simp
  have hpost : ∀ x, (κ * θ.γ) • (feats c.act θ.Apost x ᵥ* (κ⁻¹ • θ.Bpost) + κ⁻¹ • θ.bpost)
      = θ.post c.act x := fun x => key _ _ _
  exact forward_congr c θ _ z { sameLayers_refl c θ z with
    pre_eq := fun x => key _ _ _
    post_eq := fun x o _ => congrFun (hpost x) o
    kappa_eq := fun x => congrArg (sig θ.lamK * ·) (congrFun (hpost x) OutPost.κ) }

/-- The logistic function takes every value in `(0, 1)`. -/
theorem exists_sig_eq {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : ∃ x, sig x = y := by
  have h2 : 0 < 1 - y := sub_pos.2 h1
  refine ⟨Real.log (y / (1 - y)), ?_⟩
  unfold sig
  rw [Real.exp_neg, Real.exp_log (div_pos h0 h2)]
  field_simp
  ring

private theorem sig_pos (x : ℝ) : 0 < sig x := by
  unfold sig; positivity

omit [DecidableEq P] [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype cs]
  [Fintype cg] in
/-- The outputs of the gate net `g_post` with scaled columns. -/
private theorem scalePost_post (s : OutPost P → ℝ) (act : ℝ → ℝ) (x : Chan P pl → ℝ)
    (o : OutPost P) : (θ.scalePost s).post act x o = s o * θ.post act x o := by
  change θ.γ * ((∑ f, feats act θ.Apost x f * (θ.Bpost f o * s o)) + θ.bpost o * s o)
    = s o * (θ.γ * ((∑ f, feats act θ.Apost x f * θ.Bpost f o) + θ.bpost o))
  simp only [← mul_assoc, ← Finset.sum_mul]
  ring

/-- **(S5), line 9,** in terms of the new value `λ_k'`: the output `κ` of `g_post` is multiplied
by `sig(λ_k) / sig(λ_k')`. -/
theorem forward_S5_line9 (lamK' : ℝ) :
    forward c
        (Params.scalePost { θ with lamK := lamK' }
          fun o => if o = OutPost.κ then sig θ.lamK / sig lamK' else 1) z
      = forward c θ z := by
  have hs : sig lamK' ≠ 0 := (sig_pos lamK').ne'
  refine forward_congr c θ _ z { sameLayers_refl c θ z with
    post_eq := fun x o ho => ?_, kappa_eq := fun x => ?_ }
  · rw [scalePost_post, ite_eq_right ho, one_mul]
    rfl
  · rw [scalePost_post, ite_eq_left rfl]
    change sig lamK' * (sig θ.lamK / sig lamK' * θ.post c.act x OutPost.κ) = _
    field_simp

/-- **(S5), line 9,** as in the paper: for `κ > 0` with `κ sig(λ_k) < 1` there is `λ_k'` with
`sig(λ_k') = κ sig(λ_k)`, and with the output `κ` of `g_post` divided by `κ` the function is
kept. -/
theorem forward_S5_line9' {κ : ℝ} (hκ : 0 < κ) (h1 : κ * sig θ.lamK < 1) :
    ∃ lamK' : ℝ, sig lamK' = κ * sig θ.lamK ∧
      forward c
          (Params.scalePost { θ with lamK := lamK' } fun o => if o = OutPost.κ then κ⁻¹ else 1) z
        = forward c θ z := by
  have hs : 0 < sig θ.lamK := sig_pos θ.lamK
  obtain ⟨lamK', h⟩ := exists_sig_eq (mul_pos hκ hs) h1
  refine ⟨lamK', h, ?_⟩
  have hq : sig θ.lamK / sig lamK' = κ⁻¹ := by
    rw [h]; field_simp
  have h9 := forward_S5_line9 c θ z lamK'
  rw [hq] at h9
  exact h9

end NanoRecord
