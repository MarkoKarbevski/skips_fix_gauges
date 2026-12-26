import NanoRecord.Model.Steps

/-!
# What the maps do to one sublayer

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1, proof of
Proposition 1, "The maps keep `F_θ`": the parts of the items (S1), (S2), (S3) and (S5) that
concern one attention sublayer, one MLP or one gated value embedding, for any input of the
sublayer.

* (S1): `attnPaired_mulQK`, `attnNarrow_mulQK`, `attnWide_mulQK`.
* (S2), Step 4: `attnPaired_mulVO`, `attnNarrow_mulVO_none`, `attnNarrow_mulVO_some`,
  `attnWide_mulVO_none`, `attnWide_mulVO_some`, `attnWide_mulVO_orthogonal`. The values of a head
  are multiplied by a matrix `L` (the matrix `W_V`, and the rows `aux`), and `W_O` by `L⁻¹` on the
  left. With the step with `α`, `L = κ O` and `‖v‖² > 10⁻⁸` before and after; for an orthogonal
  `L` no condition is needed.
* (S5), lines 1 to 4 and 7: `attnPaired_scaleS0`, `attnNarrow_scaleS0`, `attnWide_scaleS0`,
  `attnPaired_scaleWO`, `attnNarrow_scaleWO`, `attnWide_scaleWO`, `attnWide_gain`,
  `attnWide_scaleWO_gate`.
* (S3) and (S5), lines 5 and 6: `mlp_rescale`, `mlp_smul_write`.
* (S2)(c), (d), the gate of a value embedding: `gatedVE_smul`, `gatedVE_mul`.
-/

namespace NanoRecord

open Matrix Skips

variable {n : ℕ} {P pl hid V NB cs cg : Type*} [Fintype P] [DecidableEq P] [Fintype pl]
  [DecidableEq pl] [Fintype hid] [Fintype cg]

section Helpers

variable {ch hd q v : Type*} [Fintype ch] [Fintype hd] [Fintype q] [Fintype v]

omit [Fintype hd] [Fintype v] in
/-- (S1): `q̂_{t,i}` becomes `q̂_{t,i} K_i`. -/
private theorem qhat_mulQK [DecidableEq q] (a : AttnParams ch hd q v) (K : hd → Matrix q q ℝ)
    (hK : ∀ i, K i ∈ Matrix.orthogonalGroup q ℝ) (ε : ℝ) (nr : Fin n → ch → ℝ) (t : Fin n)
    (i : hd) : (a.mulQK K).qhat ε nr t i = a.qhat ε nr t i ᵥ* K i := by
  unfold AttnParams.qhat AttnParams.mulQK
  rw [← rmsRow_vecMul_orthogonal ε (hK i), Matrix.smul_vecMul, Matrix.vecMul_vecMul]

omit [Fintype hd] [Fintype v] in
/-- (S1): `k̂_{t,i}` becomes `k̂_{t,i} K_i`. -/
private theorem khat_mulQK [DecidableEq q] (a : AttnParams ch hd q v) (K : hd → Matrix q q ℝ)
    (hK : ∀ i, K i ∈ Matrix.orthogonalGroup q ℝ) (ε : ℝ) (nr : Fin n → ch → ℝ) (t : Fin n)
    (i : hd) : (a.mulQK K).khat ε nr t i = a.khat ε nr t i ᵥ* K i := by
  unfold AttnParams.khat AttnParams.mulQK
  rw [← rmsRow_vecMul_orthogonal ε (hK i), Matrix.smul_vecMul, Matrix.vecMul_vecMul]

omit [Fintype hd] [Fintype q] in
/-- Step 4: with `aux_{t,i} K_i` in the place of `aux_{t,i}`, the value `v_{t,i}` becomes
`v_{t,i} K_i`. -/
private theorem val_mulVO (a : AttnParams ch hd q v) (K K' : hd → Matrix v v ℝ)
    (nr : Fin n → ch → ℝ) (aux : Fin n → hd → v → ℝ) :
    (a.mulVO K K').val nr (fun t i => aux t i ᵥ* K i)
      = fun t i => a.val nr aux t i ᵥ* K i := by
  funext t i
  unfold AttnParams.val AttnParams.mulVO
  rw [Matrix.add_vecMul, Matrix.smul_vecMul, Matrix.vecMul_vecMul]

omit [Fintype ch] [Fintype q] in
/-- Step 4: if the row `y_{t,i}` of every head becomes `y_{t,i} K_i`, the output is kept. -/
private theorem out_mulVO [DecidableEq v] (a : AttnParams ch hd q v) (K K' : hd → Matrix v v ℝ)
    (hKK : ∀ i, K i * K' i = 1) (cℓ : ℝ) (y y' : Fin n → hd → v → ℝ) (t : Fin n)
    (h : ∀ i, y' t i = y t i ᵥ* K i) : (a.mulVO K K').out cℓ y' t = a.out cℓ y t := by
  unfold AttnParams.out AttnParams.mulVO
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, hKK i, Matrix.one_mul]

omit [Fintype hd] [Fintype q] [Fintype v] in
/-- The two scales of line 1 of (S5) cancel. -/
private theorem scale_cancel {κ : ℝ} (hκ : κ ≠ 0) (s : ℝ) (x : ch → ℝ) (W : Matrix ch q ℝ) :
    (κ * s) • (x ᵥ* (κ⁻¹ • W)) = s • (x ᵥ* W) := by
  rw [Matrix.vecMul_smul, smul_smul, mul_right_comm, mul_inv_cancel₀ hκ, one_mul]

omit [Fintype hd] [Fintype v] in
/-- (S5), line 1: `q̂` is kept. -/
private theorem qhat_scaleS0 (a : AttnParams ch hd q v) {κ : ℝ} (hκ : κ ≠ 0) (ε : ℝ)
    (nr : Fin n → ch → ℝ) : (AttnParams.scaleS0 κ a).qhat ε nr = a.qhat ε nr := by
  funext t i
  unfold AttnParams.qhat AttnParams.scaleS0
  rw [scale_cancel hκ]

omit [Fintype hd] [Fintype v] in
/-- (S5), line 1: `k̂` is kept. -/
private theorem khat_scaleS0 (a : AttnParams ch hd q v) {κ : ℝ} (hκ : κ ≠ 0) (ε : ℝ)
    (nr : Fin n → ch → ℝ) : (AttnParams.scaleS0 κ a).khat ε nr = a.khat ε nr := by
  funext t i
  unfold AttnParams.khat AttnParams.scaleS0
  rw [scale_cancel hκ]

omit [Fintype hd] [Fintype q] [Fintype v] in
/-- (S5), line 1: the values are kept. -/
private theorem val_scaleS0 (a : AttnParams ch hd q v) {κ : ℝ} (hκ : κ ≠ 0)
    (nr : Fin n → ch → ℝ) (aux : Fin n → hd → v → ℝ) :
    (AttnParams.scaleS0 κ a).val nr aux = a.val nr aux := by
  funext t i
  unfold AttnParams.val AttnParams.scaleS0
  rw [scale_cancel hκ]

omit [Fintype ch] [Fintype q] in
/-- (S5), line 7: if the row `y_{t,i}` of every head is multiplied by `κ_i`, and `W_{O,i}`
divided by `κ_i`, the output is kept. -/
private theorem out_scaleWO (a : AttnParams ch hd q v) {κ : hd → ℝ} (hκ : ∀ i, κ i ≠ 0) (cℓ : ℝ)
    (y y' : Fin n → hd → v → ℝ) (h : ∀ t i, y' t i = κ i • y t i) :
    (AttnParams.scaleWO κ a).out cℓ y' = a.out cℓ y := by
  funext t
  unfold AttnParams.out AttnParams.scaleWO
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h t i, Matrix.smul_vecMul, Matrix.vecMul_smul, smul_smul, mul_inv_cancel₀ (hκ i), one_smul]

omit [Fintype ch] [Fintype q] in
/-- (S5), lines 2 and 3: the gain on the output is multiplied by `κ`, and `W_O` divided by
`κ`. -/
private theorem out_scaleWO_const (a : AttnParams ch hd q v) {κ : ℝ} (hκ : κ ≠ 0) (cℓ : ℝ)
    (y : Fin n → hd → v → ℝ) :
    (AttnParams.scaleWO (fun _ => κ) a).out (κ * cℓ) y = a.out cℓ y := by
  funext t
  unfold AttnParams.out AttnParams.scaleWO
  simp only [Matrix.vecMul_smul]
  rw [← Finset.smul_sum, smul_smul, mul_right_comm, mul_inv_cancel₀ hκ, one_mul]

omit [Fintype ch] [Fintype hd] [Fintype q] in
/-- `(κ O) (κ O)⁻¹ = I` for an orthogonal `O` and `κ ≠ 0`. -/
private theorem smul_orthogonal_mul_inv [DecidableEq v] {O : Matrix v v ℝ}
    (hO : O ∈ Matrix.orthogonalGroup v ℝ) {κ : ℝ} (hκ : κ ≠ 0) : (κ • O) * (κ • O)⁻¹ = 1 := by
  have h1 : O * Oᵀ = 1 := (mem_orthogonalGroup_iff _ ℝ).mp hO
  have h2 : (κ • O) * (κ⁻¹ • Oᵀ) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul, h1]
  exact Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_right_inverse h2)

omit [Fintype ch] [Fintype hd] [Fintype q] in
/-- `‖x (κ O)‖² = κ² ‖x‖²` for an orthogonal `O`. -/
private theorem dotProduct_vecMul_smul [DecidableEq v] {O : Matrix v v ℝ}
    (hO : O ∈ Matrix.orthogonalGroup v ℝ) (κ : ℝ) (x : v → ℝ) :
    (x ᵥ* (κ • O)) ⬝ᵥ (x ᵥ* (κ • O)) = κ ^ 2 * (x ⬝ᵥ x) := by
  rw [Matrix.vecMul_smul, smul_dotProduct, dotProduct_smul, dotProduct_vecMul_orthogonal hO,
    smul_eq_mul, smul_eq_mul]
  ring

/-- `κ ≠ 0` if `κ² x > 10⁻⁸`. -/
private theorem ne_zero_of_lt {κ x : ℝ} (h : (1e-8 : ℝ) < κ ^ 2 * x) : κ ≠ 0 := by
  rintro rfl
  norm_num at h

end Helpers

section QueriesKeys

variable (c : Consts n P pl V NB cs cg)

omit [DecidableEq P] [Fintype cg] in
/-- **(S1), layers 0, 2, 5.** One orthogonal `K` that commutes with the rotation, for both heads
of every pair. -/
theorem attnPaired_mulQK (a : AttnParams (Chan P pl) (Head P) (Rot pl) (Wide pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ)
    (K : P → Matrix (Rot pl) (Rot pl) ℝ) (hK : ∀ j, K j ∈ Matrix.orthogonalGroup (Rot pl) ℝ)
    (hc : ∀ j, K j * rotPlanes c.ϑ 1 = rotPlanes c.ϑ 1 * K j) :
    attnPaired c (a.mulQK fun i => K i.2) cℓ nr aux = attnPaired c a cℓ nr aux := by
  have hs : (fun j => scorePaired c.ϑ c.σR (pairPhase c j)
        (fun x => (a.mulQK fun i => K i.2).qhat c.ε nr x.1 (x.2, j))
        (fun x => (a.mulQK fun i => K i.2).khat c.ε nr x.1 (x.2, j)))
      = fun j => scorePaired c.ϑ c.σR (pairPhase c j)
        (fun x => a.qhat c.ε nr x.1 (x.2, j)) (fun x => a.khat c.ε nr x.1 (x.2, j)) := by
    funext j x y
    simp only [qhat_mulQK a (fun i => K i.2) (fun i => hK i.2),
      khat_mulQK a (fun i => K i.2) (fun i => hK i.2)]
    exact scorePaired_vecMul c.ϑ c.σR (pairPhase c j) (hK j) (hc j) _ _ x y
  unfold attnPaired
  rw [hs]
  rfl

omit [DecidableEq P] [Fintype cg] in
/-- **(S1), layers 1, 8.** An orthogonal `K` that commutes with the rotation, for every head. -/
theorem attnNarrow_mulQK (a : AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Rot pl → ℝ) (α : Option (Fin n → Head P → ℝ))
    (K : Head P → Matrix (Rot pl) (Rot pl) ℝ)
    (hK : ∀ i, K i ∈ Matrix.orthogonalGroup (Rot pl) ℝ)
    (hc : ∀ i, K i * rotPlanes c.ϑ 1 = rotPlanes c.ϑ 1 * K i) :
    attnNarrow c (a.mulQK K) cℓ nr aux α = attnNarrow c a cℓ nr aux α := by
  have hs : (fun i => scoreNarrow c.ϑ c.σR (fun t => (a.mulQK K).qhat c.ε nr t i)
        (fun t => (a.mulQK K).khat c.ε nr t i))
      = fun i => scoreNarrow c.ϑ c.σR (fun t => a.qhat c.ε nr t i)
        (fun t => a.khat c.ε nr t i) := by
    funext i t s
    simp only [qhat_mulQK a K hK, khat_mulQK a K hK]
    exact scoreNarrow_vecMul c.ϑ c.σR (hK i) (hc i) _ _ t s
  unfold attnNarrow
  rw [hs]
  rfl

omit [Fintype P] [DecidableEq P] [Fintype hid] [Fintype cg] in
/-- `blockdiag(A, B)` is orthogonal if `A` and `B` are. -/
private theorem wideBlock_mem_orthogonalGroup {A B : Matrix (Rot pl) (Rot pl) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Rot pl) ℝ) (hB : B ∈ Matrix.orthogonalGroup (Rot pl) ℝ) :
    wideBlock A B ∈ Matrix.orthogonalGroup (Wide pl) ℝ := by
  have h1 : A * Aᵀ = 1 := (mem_orthogonalGroup_iff _ ℝ).mp hA
  have h2 : B * Bᵀ = 1 := (mem_orthogonalGroup_iff _ ℝ).mp hB
  rw [mem_orthogonalGroup_iff]
  change wideBlock A B * (wideBlock A B)ᵀ = 1
  ext ⟨b, r⟩ ⟨b', r'⟩
  have h1' := congrFun (congrFun h1 r) r'
  have h2' := congrFun (congrFun h2 r) r'
  rw [Matrix.mul_apply] at h1' h2'
  simp only [Matrix.transpose_apply] at h1' h2'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases b <;> fin_cases b' <;>
    simp [wideBlock, h1', h2', Matrix.one_apply]

omit [DecidableEq P] [Fintype cg] in
/-- **(S1), layers 3, 10.** `K = blockdiag(A, B)` for every head, with `A` orthogonal and
commuting with the rotation and `B` orthogonal on the stationary entries. -/
theorem attnWide_mulQK (a : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ) (α : Option (Fin n → Head P → ℝ))
    (g : Fin n → Head P → ℝ) (A B : Head P → Matrix (Rot pl) (Rot pl) ℝ)
    (hA : ∀ i, A i ∈ Matrix.orthogonalGroup (Rot pl) ℝ)
    (hc : ∀ i, A i * rotPlanes c.ϑ 1 = rotPlanes c.ϑ 1 * A i)
    (hB : ∀ i, B i ∈ Matrix.orthogonalGroup (Rot pl) ℝ) :
    attnWide c (a.mulQK fun i => wideBlock (A i) (B i)) cℓ nr aux α g
      = attnWide c a cℓ nr aux α g := by
  have hK : ∀ i, wideBlock (A i) (B i) ∈ Matrix.orthogonalGroup (Wide pl) ℝ :=
    fun i => wideBlock_mem_orthogonalGroup (hA i) (hB i)
  have hs : (fun i => scoreWide c.ϑ c.σh
        (fun t => (a.mulQK fun i => wideBlock (A i) (B i)).qhat c.ε nr t i)
        (fun t => (a.mulQK fun i => wideBlock (A i) (B i)).khat c.ε nr t i))
      = fun i => scoreWide c.ϑ c.σh (fun t => a.qhat c.ε nr t i)
        (fun t => a.khat c.ε nr t i) := by
    funext i t s
    simp only [qhat_mulQK a _ hK, khat_mulQK a _ hK]
    exact scoreWide_vecMul c.ϑ c.σh (hA i) (hc i) (hB i) _ _ t s
  unfold attnWide
  rw [hs]
  rfl

end QueriesKeys

section Values

variable (c : Consts n P pl V NB cs cg)

omit [DecidableEq P] [Fintype cg] in
/-- **Step 4, paired heads.** The values of both heads of every pair `j` are multiplied by an
invertible `L j`, and `W_O` by its inverse. -/
theorem attnPaired_mulVO (a : AttnParams (Chan P pl) (Head P) (Rot pl) (Wide pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ)
    (L : P → Matrix (Wide pl) (Wide pl) ℝ) (hL : ∀ j, IsUnit (L j).det) :
    attnPaired c (a.mulVO (fun i => L i.2) fun i => (L i.2)⁻¹) cℓ nr
        (fun t i => aux t i ᵥ* L i.2)
      = attnPaired c a cℓ nr aux := by
  funext t
  unfold attnPaired
  rw [val_mulVO a (fun i => L i.2)]
  exact out_mulVO a _ _ (fun i => Matrix.mul_nonsing_inv _ (hL i.2)) cℓ _ _ t
    fun i => ybarPaired_vecMul _ _ _ L t i

omit [DecidableEq P] [Fintype cg] in
/-- **Step 4, layer 8** (no step with `α`): the values of every head `i` are multiplied by an
invertible `L i`. -/
theorem attnNarrow_mulVO_none (a : AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Rot pl → ℝ)
    (L : Head P → Matrix (Rot pl) (Rot pl) ℝ) (hL : ∀ i, IsUnit (L i).det) :
    attnNarrow c (a.mulVO L fun i => (L i)⁻¹) cℓ nr (fun t i => aux t i ᵥ* L i) none
      = attnNarrow c a cℓ nr aux none := by
  funext t
  unfold attnNarrow
  rw [val_mulVO a L]
  exact out_mulVO a _ _ (fun i => Matrix.mul_nonsing_inv _ (hL i)) cℓ _ _ t
    fun i => ybarSingle_vecMul _ _ _ L t i

omit [DecidableEq P] [Fintype cg] in
/-- **Step 4, layer 1** (with the step with `α`): `L i = κ_i O_i` with `O_i` orthogonal, where
`‖v‖² > 10⁻⁸` for all values before and after. -/
theorem attnNarrow_mulVO_some (a : AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Rot pl → ℝ) (al : Fin n → Head P → ℝ)
    (κ : Head P → ℝ) (O : Head P → Matrix (Rot pl) (Rot pl) ℝ)
    (hO : ∀ i, O i ∈ Matrix.orthogonalGroup (Rot pl) ℝ)
    (h1 : ∀ t i, (1e-8 : ℝ) < a.val nr aux t i ⬝ᵥ a.val nr aux t i)
    (h2 : ∀ t i, (1e-8 : ℝ) < κ i ^ 2 * (a.val nr aux t i ⬝ᵥ a.val nr aux t i)) :
    attnNarrow c (a.mulVO (fun i => κ i • O i) fun i => (κ i • O i)⁻¹) cℓ nr
        (fun t i => aux t i ᵥ* (κ i • O i)) (some al)
      = attnNarrow c a cℓ nr aux (some al) := by
  funext t
  unfold attnNarrow
  rw [val_mulVO a fun i => κ i • O i]
  refine out_mulVO a _ _ (fun i => smul_orthogonal_mul_inv (hO i) (ne_zero_of_lt (h2 t i))) cℓ
    _ _ t fun i => ?_
  dsimp only
  rw [ybarSingle_vecMul _ _ _ (fun i => κ i • O i)]
  exact projClamp_vecMul (hO i) (κ i) (al t i) _ _ (h1 t i)
    (by rw [dotProduct_vecMul_smul (hO i)]; exact h2 t i)

omit [DecidableEq P] [Fintype cg] in
/-- **Step 4, layer 10** (no step with `α`): the values of every head `i` are multiplied by an
invertible `L i`. -/
theorem attnWide_mulVO_none (a : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ) (g : Fin n → Head P → ℝ)
    (L : Head P → Matrix (Wide pl) (Wide pl) ℝ) (hL : ∀ i, IsUnit (L i).det) :
    attnWide c (a.mulVO L fun i => (L i)⁻¹) cℓ nr (fun t i => aux t i ᵥ* L i) none g
      = attnWide c a cℓ nr aux none g := by
  funext t
  unfold attnWide
  rw [val_mulVO a L]
  refine out_mulVO a _ _ (fun i => Matrix.mul_nonsing_inv _ (hL i)) cℓ _ _ t fun i => ?_
  dsimp only
  rw [ybarSingle_vecMul _ _ _ L, Matrix.smul_vecMul]
  rfl

omit [DecidableEq P] [Fintype cg] in
/-- **Step 4, layer 3** (with the step with `α`): `L i = κ_i O_i` with `O_i` orthogonal, where
`‖v‖² > 10⁻⁸` for all values before and after. -/
theorem attnWide_mulVO_some (a : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ) (al : Fin n → Head P → ℝ)
    (g : Fin n → Head P → ℝ) (κ : Head P → ℝ) (O : Head P → Matrix (Wide pl) (Wide pl) ℝ)
    (hO : ∀ i, O i ∈ Matrix.orthogonalGroup (Wide pl) ℝ)
    (h1 : ∀ t i, (1e-8 : ℝ) < a.val nr aux t i ⬝ᵥ a.val nr aux t i)
    (h2 : ∀ t i, (1e-8 : ℝ) < κ i ^ 2 * (a.val nr aux t i ⬝ᵥ a.val nr aux t i)) :
    attnWide c (a.mulVO (fun i => κ i • O i) fun i => (κ i • O i)⁻¹) cℓ nr
        (fun t i => aux t i ᵥ* (κ i • O i)) (some al) g
      = attnWide c a cℓ nr aux (some al) g := by
  funext t
  unfold attnWide
  rw [val_mulVO a fun i => κ i • O i]
  refine out_mulVO a _ _ (fun i => smul_orthogonal_mul_inv (hO i) (ne_zero_of_lt (h2 t i))) cℓ
    _ _ t fun i => ?_
  dsimp only
  rw [ybarSingle_vecMul _ _ _ (fun i => κ i • O i), Matrix.smul_vecMul]
  congr 1
  exact projClamp_vecMul (hO i) (κ i) (al t i) _ _ (h1 t i)
    (by rw [dotProduct_vecMul_smul (hO i)]; exact h2 t i)

omit [DecidableEq P] [Fintype cg] in
/-- **Step 4, layers 3 and 10, an orthogonal `L`:** no condition on the values is needed, with
or without the step with `α`. -/
theorem attnWide_mulVO_orthogonal (a : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl))
    (cℓ : ℝ) (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ)
    (α : Option (Fin n → Head P → ℝ)) (g : Fin n → Head P → ℝ)
    (O : Head P → Matrix (Wide pl) (Wide pl) ℝ)
    (hO : ∀ i, O i ∈ Matrix.orthogonalGroup (Wide pl) ℝ) :
    attnWide c (a.mulVO O fun i => (O i)⁻¹) cℓ nr (fun t i => aux t i ᵥ* O i) α g
      = attnWide c a cℓ nr aux α g := by
  have hinv : ∀ i, O i * (O i)⁻¹ = 1 := fun i => by
    have h := smul_orthogonal_mul_inv (hO i) one_ne_zero
    rwa [one_smul] at h
  funext t
  unfold attnWide
  rw [val_mulVO a O]
  refine out_mulVO a _ _ hinv cℓ _ _ t fun i => ?_
  dsimp only
  rw [ybarSingle_vecMul _ _ _ O, Matrix.smul_vecMul]
  congr 1
  cases α with
  | none => rfl
  | some al => exact projClamp_vecMul_orthogonal (hO i) (al t i) _ _

end Values

section Gains

variable (c : Consts n P pl V NB cs cg)

omit [DecidableEq P] [Fintype cg] in
/-- **(S5), line 1, paired heads:** `s₀ ↦ κ s₀`, and `W_Q`, `W_K`, `W_V` divided by `κ`. -/
theorem attnPaired_scaleS0 (a : AttnParams (Chan P pl) (Head P) (Rot pl) (Wide pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    attnPaired c (AttnParams.scaleS0 κ a) cℓ nr aux = attnPaired c a cℓ nr aux := by
  unfold attnPaired
  rw [qhat_scaleS0 a hκ, khat_scaleS0 a hκ, val_scaleS0 a hκ]
  rfl

omit [DecidableEq P] [Fintype cg] in
/-- **(S5), line 1, layers 1 and 8.** -/
theorem attnNarrow_scaleS0 (a : AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Rot pl → ℝ) (α : Option (Fin n → Head P → ℝ))
    {κ : ℝ} (hκ : κ ≠ 0) :
    attnNarrow c (AttnParams.scaleS0 κ a) cℓ nr aux α = attnNarrow c a cℓ nr aux α := by
  unfold attnNarrow
  rw [qhat_scaleS0 a hκ, khat_scaleS0 a hκ, val_scaleS0 a hκ]
  rfl

omit [DecidableEq P] [Fintype cg] in
/-- **(S5), line 1, layers 3 and 10.** -/
theorem attnWide_scaleS0 (a : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ) (α : Option (Fin n → Head P → ℝ))
    (g : Fin n → Head P → ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    attnWide c (AttnParams.scaleS0 κ a) cℓ nr aux α g = attnWide c a cℓ nr aux α g := by
  unfold attnWide
  rw [qhat_scaleS0 a hκ, khat_scaleS0 a hκ, val_scaleS0 a hκ]
  rfl

omit [DecidableEq P] [Fintype cg] in
/-- **(S5), lines 2 and 3, paired heads:** the gain `c_ℓ` on the output is multiplied by `κ`,
and `W_O` of every head is divided by `κ`. -/
theorem attnPaired_scaleWO (a : AttnParams (Chan P pl) (Head P) (Rot pl) (Wide pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    attnPaired c (AttnParams.scaleWO (fun _ => κ) a) (κ * cℓ) nr aux
      = attnPaired c a cℓ nr aux := by
  exact out_scaleWO_const a hκ cℓ _

omit [DecidableEq P] [Fintype cg] in
/-- **(S5), lines 2 and 3, layers 1 and 8.** -/
theorem attnNarrow_scaleWO (a : AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Rot pl → ℝ) (α : Option (Fin n → Head P → ℝ))
    {κ : ℝ} (hκ : κ ≠ 0) :
    attnNarrow c (AttnParams.scaleWO (fun _ => κ) a) (κ * cℓ) nr aux α
      = attnNarrow c a cℓ nr aux α := by
  exact out_scaleWO_const a hκ cℓ _

omit [DecidableEq P] [Fintype cg] in
/-- **(S5), lines 2 and 3, layers 3 and 10.** -/
theorem attnWide_scaleWO (a : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ) (α : Option (Fin n → Head P → ℝ))
    (g : Fin n → Head P → ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    attnWide c (AttnParams.scaleWO (fun _ => κ) a) (κ * cℓ) nr aux α g
      = attnWide c a cℓ nr aux α g := by
  exact out_scaleWO_const a hκ cℓ _

omit [DecidableEq P] [Fintype cg] in
/-- The output of the sublayer of the layers 3 and 10 is linear in its gain `c_ℓ` (used for
line 4 of (S5)). -/
theorem attnWide_gain (a : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)) (κ cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ) (α : Option (Fin n → Head P → ℝ))
    (g : Fin n → Head P → ℝ) (t : Fin n) :
    attnWide c a (κ * cℓ) nr aux α g t = κ • attnWide c a cℓ nr aux α g t := by
  unfold attnWide AttnParams.out
  exact mul_smul κ cℓ _

omit [DecidableEq P] [Fintype cg] in
/-- **(S5), line 7:** the gate `a_{t,i}` of every head `i` is multiplied by `κ_i`, and `W_{O,i}`
is divided by `κ_i`. -/
theorem attnWide_scaleWO_gate (a : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)) (cℓ : ℝ)
    (nr : Stream n P pl) (aux : Fin n → Head P → Wide pl → ℝ) (α : Option (Fin n → Head P → ℝ))
    (g : Fin n → Head P → ℝ) {κ : Head P → ℝ} (hκ : ∀ i, κ i ≠ 0) :
    attnWide c (AttnParams.scaleWO κ a) cℓ nr aux α (fun t i => κ i * g t i)
      = attnWide c a cℓ nr aux α g := by
  exact out_scaleWO a hκ cℓ _ _ fun t i => mul_smul (κ i) (g t i) _

end Gains

section Mlp

omit [DecidableEq P] [DecidableEq pl] in
/-- **(S3).** `(c_i, a_i) ↦ (λ_i c_i, a_i / λ_i²)` with `λ_i > 0` for every hidden unit `i` keeps
the function of the MLP. -/
theorem mlp_rescale (Wr : Matrix (Chan P pl) hid ℝ) (Ww : Matrix hid (Chan P pl) ℝ)
    (lam : hid → ℝ) (hlam : ∀ i, 0 < lam i) (nr : Chan P pl → ℝ) :
    mlp (Matrix.of fun ch i => Wr ch i * lam i) (Matrix.of fun i ch => Ww i ch / lam i ^ 2) nr
      = mlp Wr Ww nr := by
  have h1 : ∀ k, (nr ᵥ* Matrix.of fun ch i => Wr ch i * lam i) k = (nr ᵥ* Wr) k * lam k := by
    intro k
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ch _ => (mul_assoc _ _ _).symm
  have h2 : ∀ k, max ((nr ᵥ* Wr) k * lam k) 0 = max ((nr ᵥ* Wr) k) 0 * lam k := by
    intro k
    rw [max_mul_of_nonneg _ _ (hlam k).le, zero_mul]
  unfold mlp
  simp only [h1, h2]
  funext ch
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := (hlam k).ne'
  field_simp

omit [DecidableEq P] [DecidableEq pl] in
/-- The output of an MLP is linear in `W_write` (used for the lines 5 and 6 of (S5)). -/
theorem mlp_smul_write (Wr : Matrix (Chan P pl) hid ℝ) (Ww : Matrix hid (Chan P pl) ℝ) (κ : ℝ)
    (nr : Chan P pl → ℝ) : mlp Wr (κ • Ww) nr = κ • mlp Wr Ww nr := by
  unfold mlp
  rw [Matrix.vecMul_smul]

end Mlp

section GatedVE

variable (c : Consts n P pl V NB cs cg)

omit [DecidableEq P] [DecidableEq pl] in
/-- **(S2)(d), the gate:** `u ↦ κ u` and the rows of `Γ` for the embedding divided by `κ` give
`ũ ↦ κ ũ`. -/
theorem gatedVE_smul (Γs Γu : Matrix cg (Head P) ℝ) (x u : Stream n P pl) {κ : ℝ} (hκ : κ ≠ 0)
    (t : Fin n) :
    gatedVE c Γs (κ⁻¹ • Γu) x (fun t => κ • u t) t = κ • gatedVE c Γs Γu x u t := by
  have h1 : (fun k => (κ • u t) (c.leadG k)) ᵥ* (κ⁻¹ • Γu)
      = (fun k => u t (c.leadG k)) ᵥ* Γu := by
    rw [show (fun k => (κ • u t) (c.leadG k)) = κ • fun k => u t (c.leadG k) from rfl,
      Matrix.smul_vecMul, Matrix.vecMul_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul]
  funext ch
  unfold gatedVE
  dsimp only
  rw [h1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

omit [DecidableEq P] [DecidableEq pl] in
/-- **(S2)(c), the gate:** if two embeddings agree on the leading channels that the gate reads,
the gated embeddings differ on a channel by the same factor as the embeddings. -/
theorem gatedVE_mul (Γs Γu : Matrix cg (Head P) ℝ) (x u u' : Stream n P pl)
    (hlead : ∀ t k, u' t (c.leadG k) = u t (c.leadG k)) (t : Fin n) (ch : Chan P pl) (s : ℝ)
    (hs : u' t ch = s * u t ch) :
    gatedVE c Γs Γu x u' t ch = s * gatedVE c Γs Γu x u t ch := by
  have h1 : (fun k => u' t (c.leadG k)) = fun k => u t (c.leadG k) := funext (hlead t)
  unfold gatedVE
  rw [h1, hs]
  ring

end GatedVE

end NanoRecord
