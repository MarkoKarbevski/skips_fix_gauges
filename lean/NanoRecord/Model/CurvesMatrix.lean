import NanoRecord.Model.Velocity
import NanoRecord.Model.SymmetriesLocal
import NanoRecord.Model.SymmetriesTables
import NanoRecord.Model.SymmetriesLayer10
import NanoRecord.Model.SymmetriesStream

/-!
# The tangent directions of (S1), (S2)(a), (S2)(b) are velocities of curves of symmetries

Paper: "Which Parameters of a NanoGPT Speedrun Record Are Redundant?", Appendix B.1, the proof of
Step 5. The families whose parameter is a matrix.

Each theorem says, for one formula of Step 5: there is a curve `σ` of parameters with `σ 0 = θ`
whose velocity at `0` is the vector of the formula (`Tan.*`, the summand of `tangentFun`), and
for all `s` near `0` the parameter `σ s` gives the same function as `θ`. Where a statement has a
condition (on the values of a layer, on `b_ν[3]`, on the leading channels that the gates read, or
on the parameter of the family), its docstring names it.
-/

namespace NanoRecord

open Matrix

variable {P pl hid V NB F cs cg : Type*} [Fintype P] [DecidableEq P] [Fintype pl]
  [DecidableEq pl] [Fintype hid] [Fintype V] [Fintype F] [Fintype cs] [Fintype cg]

/-! ### The matrix exponential along a line -/

section Exp

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The entries of `exp (s A)` have the derivatives `A` at `s = 0`. -/
private theorem hasDerivAt_exp_entry (A : Matrix m m ℝ) (x y : m) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) x y) (A x y) 0 := by
  let _ : NormedRing (Matrix m m ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.linftyOpNormedAlgebra
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  exact ((Matrix.entryLinearMap ℝ ℝ x y).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) h)

/-- The entries of `(exp (s A))⁻¹` have the derivatives `-A` at `s = 0`. -/
private theorem hasDerivAt_exp_inv_entry (A : Matrix m m ℝ) (x y : m) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • A))⁻¹ x y) (-A x y) 0 := by
  have h := hasDerivAt_exp_entry (-A) x y
  simpa only [smul_neg, Matrix.exp_neg, Matrix.neg_apply] using h

/-- `exp A` is orthogonal when `A` is antisymmetric. -/
private theorem exp_mem_orthogonal {A : Matrix m m ℝ} (hA : Aᵀ = -A) :
    NormedSpace.exp A ∈ Matrix.orthogonalGroup m ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  change NormedSpace.exp A * (NormedSpace.exp A)ᵀ = 1
  rw [← Matrix.exp_transpose, hA, Matrix.exp_neg]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp A))

omit [Fintype m] [DecidableEq m] in
/-- A multiple of an antisymmetric matrix is antisymmetric. -/
private theorem smul_skew {A : Matrix m m ℝ} (hA : Aᵀ = -A) (s : ℝ) : (s • A)ᵀ = -(s • A) := by
  rw [Matrix.transpose_smul, hA, smul_neg]

/-- The curve starts at `1`. -/
private theorem exp_zero_smul (A : Matrix m m ℝ) : NormedSpace.exp ((0 : ℝ) • A) = 1 := by
  rw [zero_smul, NormedSpace.exp_zero]

/-- The number `κ_s = exp (s ċ)` has the derivative `ċ` at `s = 0`. -/
private theorem hasDerivAt_exp_mul (x : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (s * x)) x 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).mul_const x).exp
  simpa using h

/-- The entries of `K_s = exp (s ċ) exp (s Ȯ)` have the derivatives `ċ I + Ȯ` at `s = 0`. -/
private theorem hasDerivAt_scaled_exp_entry (x : ℝ) (A : Matrix m m ℝ) (a b : m) :
    HasDerivAt (fun s : ℝ => (Real.exp (s * x) • NormedSpace.exp (s • A)) a b)
      ((x • (1 : Matrix m m ℝ) + A) a b) 0 := by
  have h := (hasDerivAt_exp_mul x).mul (hasDerivAt_exp_entry A a b)
  rw [exp_zero_smul, zero_mul, Real.exp_zero, one_mul] at h
  exact h

/-- The inverse of `K_s = exp (s ċ) exp (s Ȯ)` is the same curve for `-ċ` and `-Ȯ`. -/
private theorem scaled_exp_inv (x : ℝ) (A : Matrix m m ℝ) (s : ℝ) :
    (Real.exp (s * x) • NormedSpace.exp (s • A))⁻¹
      = Real.exp (s * -x) • NormedSpace.exp (s • -A) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Real.exp_add, mul_neg, add_neg_cancel,
    Real.exp_zero, one_smul, smul_neg, Matrix.exp_neg]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp _))

/-- The entries of `K_s⁻¹` have the derivatives `-(ċ I + Ȯ)` at `s = 0`. -/
private theorem hasDerivAt_scaled_exp_inv_entry (x : ℝ) (A : Matrix m m ℝ)
    (a b : m) :
    HasDerivAt (fun s : ℝ => (Real.exp (s * x) • NormedSpace.exp (s • A))⁻¹ a b)
      ((-(x • (1 : Matrix m m ℝ) + A)) a b) 0 := by
  simp only [scaled_exp_inv]
  have h := hasDerivAt_scaled_exp_entry (-x) (-A) a b
  rw [neg_smul, ← neg_add] at h
  exact h

end Exp

/-! ### The rotation of the planes -/

section Rot

omit [Fintype pl] in
/-- `K̇ = blockdiag(φ̇_1 Ω, …)` is antisymmetric. -/
private theorem rotDeriv_transpose (f : pl → ℝ) : (rotDeriv f)ᵀ = -rotDeriv f := by
  ext ⟨c, i⟩ ⟨d, j⟩
  by_cases hcd : c = d
  · subst hcd
    fin_cases i <;> fin_cases j <;> simp [rotDeriv]
  · simp [rotDeriv, hcd, Ne.symm hcd]

/-- `K̇ = blockdiag(φ̇_1 Ω, …)` commutes with the matrices that turn the planes. -/
private theorem rotDeriv_comm (f φ : pl → ℝ) (k : ℤ) :
    rotDeriv f * rotPlanes φ k = rotPlanes φ k * rotDeriv f := by
  ext ⟨c, i⟩ ⟨d, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [rotPlanes, rotDeriv, Matrix.of_apply, Fin.sum_univ_two]
  rw [Finset.sum_eq_single c (fun e _ he => by simp [Ne.symm he]) (by simp),
    Finset.sum_eq_single c (fun e _ he => by simp [Ne.symm he]) (by simp)]
  by_cases hcd : c = d
  · subst hcd
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · simp [hcd]

/-- `exp (s K̇)` commutes with the rotation when `K̇` does. -/
private theorem exp_rotDeriv_comm (f φ : pl → ℝ) (s : ℝ) :
    NormedSpace.exp (s • rotDeriv f) * rotPlanes φ 1
      = rotPlanes φ 1 * NormedSpace.exp (s • rotDeriv f) := by
  have h : Commute (rotPlanes φ 1) (s • rotDeriv f) := by
    change rotPlanes φ 1 * (s • rotDeriv f) = (s • rotDeriv f) * rotPlanes φ 1
    rw [Matrix.mul_smul, Matrix.smul_mul, rotDeriv_comm]
  exact (h.exp_right).eq.symm

end Rot

/-! ### Velocities of curves of one attention layer and of the parameters -/

section Velocity

variable {ch hd q v : Type*} [Fintype q] [Fintype v]

omit [Fintype v] in
/-- The entries of `W K_s`. -/
private theorem hasDerivAt_const_mul_entry (W : Matrix ch q ℝ) {K : ℝ → Matrix q q ℝ}
    {K' : Matrix q q ℝ} (h : ∀ x y, HasDerivAt (fun s => K s x y) (K' x y) 0) (a : ch) (b : q) :
    HasDerivAt (fun s => (W * K s) a b) ((W * K') a b) 0 := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun j _ => (h j b).const_mul _

omit [Fintype v] in
/-- The entries of `K_s W`. -/
private theorem hasDerivAt_mul_const_entry (W : Matrix q ch ℝ) {K : ℝ → Matrix q q ℝ}
    {K' : Matrix q q ℝ} (h : ∀ x y, HasDerivAt (fun s => K s x y) (K' x y) 0) (a : q) (b : ch) :
    HasDerivAt (fun s => (K s * W) a b) ((K' * W) a b) 0 := by
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun j _ => (h a j).mul_const _

omit [Fintype v] in
/-- The velocity of `s ↦ (W_Q K_s, W_K K_s)`. -/
private theorem hasVelocity_mulQK (a : AttnParams ch hd q v) {K : ℝ → hd → Matrix q q ℝ}
    {K' : hd → Matrix q q ℝ} (h : ∀ i x y, HasDerivAt (fun s => K s i x y) (K' i x y) 0) :
    AttnParams.HasVelocity (fun s => a.mulQK (K s)) (a.dQK K') where
  WQ i := hasDerivAt_const_mul_entry (a.WQ i) (h i)
  WK i := hasDerivAt_const_mul_entry (a.WK i) (h i)
  WV _ _ _ := hasDerivAt_const _ _
  WO _ _ _ := hasDerivAt_const _ _
  s0 := hasDerivAt_const _ _
  s1 := hasDerivAt_const _ _

omit [Fintype q] in
/-- The velocity of `s ↦ (W_V K_s, K_s⁻¹ W_O)`. -/
private theorem hasVelocity_mulVO (a : AttnParams ch hd q v) {K L : ℝ → hd → Matrix v v ℝ}
    {K' : hd → Matrix v v ℝ} (h : ∀ i x y, HasDerivAt (fun s => K s i x y) (K' i x y) 0)
    (h' : ∀ i x y, HasDerivAt (fun s => L s i x y) ((-K' i) x y) 0) :
    AttnParams.HasVelocity (fun s => a.mulVO (K s) (L s)) (a.dVO K') where
  WQ _ _ _ := hasDerivAt_const _ _
  WK _ _ _ := hasDerivAt_const _ _
  WV i := hasDerivAt_const_mul_entry (a.WV i) (h i)
  WO i x y := by
    have e := hasDerivAt_mul_const_entry (a.WO i) (h' i) x y
    rw [Matrix.neg_mul] at e
    exact e
  s0 := hasDerivAt_const _ _
  s1 := hasDerivAt_const _ _

omit [Fintype v] in
/-- The velocity of `s ↦ (W_Q K_s, W_K K_s)` for `K_s = exp (s A)`. -/
private theorem hasVelocity_exp_mulQK [DecidableEq q] (a : AttnParams ch hd q v)
    (A : hd → Matrix q q ℝ) :
    AttnParams.HasVelocity (fun s => a.mulQK fun i => NormedSpace.exp (s • A i)) (a.dQK A) :=
  hasVelocity_mulQK a (K := fun s i => NormedSpace.exp (s • A i))
    fun i => hasDerivAt_exp_entry (A i)

omit [Fintype q] in
/-- The velocity of `s ↦ (W_V K_s, K_s⁻¹ W_O)` for `K_s = exp (s A)`. -/
private theorem hasVelocity_exp_mulVO [DecidableEq v] (a : AttnParams ch hd q v)
    (A : hd → Matrix v v ℝ) :
    AttnParams.HasVelocity (fun s => a.mulVO (fun i => NormedSpace.exp (s • A i))
      fun i => (NormedSpace.exp (s • A i))⁻¹) (a.dVO A) :=
  hasVelocity_mulVO a (K := fun s i => NormedSpace.exp (s • A i))
    (L := fun s i => (NormedSpace.exp (s • A i))⁻¹)
    (fun i => hasDerivAt_exp_entry (A i)) fun i => hasDerivAt_exp_inv_entry (A i)

omit [Fintype q] in
/-- The velocity of `s ↦ (W_V K_s, K_s⁻¹ W_O)` for `K_s = exp (s x) exp (s A)`. -/
private theorem hasVelocity_scaled_exp_mulVO [DecidableEq v] (a : AttnParams ch hd q v)
    (x : hd → ℝ) (A : hd → Matrix v v ℝ) :
    AttnParams.HasVelocity
      (fun s => a.mulVO (fun i => Real.exp (s * x i) • NormedSpace.exp (s • A i))
        fun i => (Real.exp (s * x i) • NormedSpace.exp (s • A i))⁻¹)
      (a.dVO fun i => x i • (1 : Matrix v v ℝ) + A i) :=
  hasVelocity_mulVO a (K := fun s i => Real.exp (s * x i) • NormedSpace.exp (s • A i))
    (L := fun s i => (Real.exp (s * x i) • NormedSpace.exp (s • A i))⁻¹)
    (fun i => hasDerivAt_scaled_exp_entry (x i) (A i))
    fun i => hasDerivAt_scaled_exp_inv_entry (x i) (A i)

omit [Fintype q] [Fintype v] in
/-- A constant curve has the velocity `0`. -/
private theorem hasVelocity_const (a : AttnParams ch hd q v) :
    AttnParams.HasVelocity (fun _ => a) 0 where
  WQ _ _ _ := hasDerivAt_const _ _
  WK _ _ _ := hasDerivAt_const _ _
  WV _ _ _ := hasDerivAt_const _ _
  WO _ _ _ := hasDerivAt_const _ _
  s0 := hasDerivAt_const _ _
  s1 := hasDerivAt_const _ _

omit [Fintype P] [DecidableEq P] [Fintype pl] [DecidableEq pl] [Fintype hid] [Fintype V]
  [Fintype F] [Fintype cs] [Fintype cg] in
/-- The velocity of a curve that changes only the attention layers. -/
private theorem hasVelocity_layers (θ : Params P pl hid V NB F cs cg)
    {a0 a2 a5 : ℝ → AttnParams (Chan P pl) (Head P) (Rot pl) (Wide pl)}
    {a1 a8 : ℝ → AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl)}
    {a3 a10 : ℝ → AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)}
    {w0 w2 w5 : AttnParams (Chan P pl) (Head P) (Rot pl) (Wide pl)}
    {w1 w8 : AttnParams (Chan P pl) (Head P) (Rot pl) (Rot pl)}
    {w3 w10 : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)}
    (h0 : AttnParams.HasVelocity a0 w0) (h1 : AttnParams.HasVelocity a1 w1)
    (h2 : AttnParams.HasVelocity a2 w2) (h3 : AttnParams.HasVelocity a3 w3)
    (h5 : AttnParams.HasVelocity a5 w5) (h8 : AttnParams.HasVelocity a8 w8)
    (h10 : AttnParams.HasVelocity a10 w10) :
    Params.HasVelocity
      (fun s => { θ with
        a0 := a0 s, a1 := a1 s, a2 := a2 s, a3 := a3 s, a5 := a5 s, a8 := a8 s, a10 := a10 s })
      { (0 : Params P pl hid V NB F cs cg) with
        a0 := w0, a1 := w1, a2 := w2, a3 := w3, a5 := w5, a8 := w8, a10 := w10 } where
  E_vel _ _ := hasDerivAt_const _ _
  D_vel _ _ := hasDerivAt_const _ _
  B_vel _ _ := hasDerivAt_const _ _
  Ev1_vel _ _ := hasDerivAt_const _ _
  Ev2_vel _ _ := hasDerivAt_const _ _
  Ev8_vel _ _ := hasDerivAt_const _ _
  Ev10_vel _ _ := hasDerivAt_const _ _
  a0_vel := h0
  a1_vel := h1
  a2_vel := h2
  a3_vel := h3
  a5_vel := h5
  a8_vel := h8
  a10_vel := h10
  Wr_vel _ _ _ := hasDerivAt_const _ _
  Ww_vel _ _ _ := hasDerivAt_const _ _
  ra_vel _ := hasDerivAt_const _ _
  pa_vel _ := hasDerivAt_const _ _
  rm_vel _ := hasDerivAt_const _ _
  pm_vel _ := hasDerivAt_const _ _
  lamS_vel := hasDerivAt_const _ _
  lamK_vel := hasDerivAt_const _ _
  ws_vel _ := hasDerivAt_const _ _
  Γs_vel _ _ _ := hasDerivAt_const _ _
  Γu_vel _ _ _ := hasDerivAt_const _ _
  γ_vel := hasDerivAt_const _ _
  Apre_vel _ _ := hasDerivAt_const _ _
  Bpre_vel _ _ := hasDerivAt_const _ _
  bpre_vel _ := hasDerivAt_const _ _
  Apost_vel _ _ := hasDerivAt_const _ _
  Bpost_vel _ _ := hasDerivAt_const _ _
  bpost_vel _ := hasDerivAt_const _ _
  Amu_vel _ _ := hasDerivAt_const _ _
  Bmu_vel _ _ := hasDerivAt_const _ _
  bmu_vel _ := hasDerivAt_const _ _
  Anu_vel _ _ := hasDerivAt_const _ _
  Bnu_vel _ _ := hasDerivAt_const _ _
  bnu_vel _ := hasDerivAt_const _ _
  Δ_vel _ _ _ := hasDerivAt_const _ _

omit [Fintype v] in
/-- The matrix `1` for every head changes no query and no key. -/
private theorem mulQK_one [DecidableEq q] (a : AttnParams ch hd q v) :
    a.mulQK (fun _ => 1) = a := by
  simp only [AttnParams.mulQK, Matrix.mul_one]

omit [Fintype q] in
/-- The matrix `1` for every head changes no value and no output matrix. -/
private theorem mulVO_one [DecidableEq v] (a : AttnParams ch hd q v) :
    a.mulVO (fun _ => 1) (fun _ => 1) = a := by
  simp only [AttnParams.mulVO, Matrix.mul_one, Matrix.one_mul]

end Velocity

omit [Fintype pl] in
/-- `blockdiag(1, 1) = 1`. -/
private theorem wideBlock_one : wideBlock (1 : Matrix (Rot pl) (Rot pl) ℝ) 1 = 1 := by
  ext ⟨a, x⟩ ⟨b, y⟩
  by_cases hab : a = b
  · subst hab
    simp [wideBlock, Matrix.one_apply]
  · simp [wideBlock, hab]

omit [Fintype pl] [DecidableEq pl] in
/-- The entries of `blockdiag(A_s, B_s)`. -/
private theorem hasDerivAt_wideBlock_entry {A B : ℝ → Matrix (Rot pl) (Rot pl) ℝ}
    {A' B' : Matrix (Rot pl) (Rot pl) ℝ} (hA : ∀ x y, HasDerivAt (fun s => A s x y) (A' x y) 0)
    (hB : ∀ x y, HasDerivAt (fun s => B s x y) (B' x y) 0) (x y : Wide pl) :
    HasDerivAt (fun s => wideBlock (A s) (B s) x y) (wideBlock A' B' x y) 0 := by
  unfold wideBlock
  split_ifs
  · exact hA _ _
  · exact hB _ _
  · exact hasDerivAt_const _ _

/-- The velocity of `s ↦ (W_Q K_s, W_K K_s)` for `K_s = blockdiag(exp (s A), exp (s B))`. -/
private theorem hasVelocity_exp_mulQK_wide {ch hd v : Type*} (a : AttnParams ch hd (Wide pl) v)
    (A B : hd → Matrix (Rot pl) (Rot pl) ℝ) :
    AttnParams.HasVelocity (fun s => a.mulQK fun i =>
        wideBlock (NormedSpace.exp (s • A i)) (NormedSpace.exp (s • B i)))
      (a.dQK fun i => wideBlock (A i) (B i)) :=
  hasVelocity_mulQK a
    (K := fun s i => wideBlock (NormedSpace.exp (s • A i)) (NormedSpace.exp (s • B i)))
    fun i => hasDerivAt_wideBlock_entry (hasDerivAt_exp_entry (A i)) (hasDerivAt_exp_entry (B i))

omit [DecidableEq P] in
/-- **Step 5, (S1).** The summand is the velocity of a curve of parameters through `θ` that keep
the function. -/
theorem velocity_S1 (θ : Params P pl hid V NB F cs cg)
    (q1 : Head P → pl → ℝ)
    (q8 : Head P → pl → ℝ)
    (q3 : Head P → (pl → ℝ) × skewMat (Rot pl))
    (q10 : Head P → (pl → ℝ) × skewMat (Rot pl))
    (q0 : P → pl → ℝ)
    (q2 : P → pl → ℝ)
    (q5 : P → pl → ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.S1 θ q1 q8 q3 q10 q0 q2 q5) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => { θ with
    a0 := θ.a0.mulQK fun i => NormedSpace.exp (s • rotDeriv (q0 i.2))
    a1 := θ.a1.mulQK fun i => NormedSpace.exp (s • rotDeriv (q1 i))
    a2 := θ.a2.mulQK fun i => NormedSpace.exp (s • rotDeriv (q2 i.2))
    a3 := θ.a3.mulQK fun i => wideBlock (NormedSpace.exp (s • rotDeriv (q3 i).1))
      (NormedSpace.exp (s • ((q3 i).2 : Matrix (Rot pl) (Rot pl) ℝ)))
    a5 := θ.a5.mulQK fun i => NormedSpace.exp (s • rotDeriv (q5 i.2))
    a8 := θ.a8.mulQK fun i => NormedSpace.exp (s • rotDeriv (q8 i))
    a10 := θ.a10.mulQK fun i => wideBlock (NormedSpace.exp (s • rotDeriv (q10 i).1))
      (NormedSpace.exp (s • ((q10 i).2 : Matrix (Rot pl) (Rot pl) ℝ))) }, ?_, ?_, ?_⟩
  · simp only [exp_zero_smul, wideBlock_one, mulQK_one]
  · exact hasVelocity_layers θ
      (hasVelocity_exp_mulQK θ.a0 fun i => rotDeriv (q0 i.2))
      (hasVelocity_exp_mulQK θ.a1 fun i => rotDeriv (q1 i))
      (hasVelocity_exp_mulQK θ.a2 fun i => rotDeriv (q2 i.2))
      (hasVelocity_exp_mulQK_wide θ.a3 (fun i => rotDeriv (q3 i).1) fun i => (q3 i).2)
      (hasVelocity_exp_mulQK θ.a5 fun i => rotDeriv (q5 i.2))
      (hasVelocity_exp_mulQK θ.a8 fun i => rotDeriv (q8 i))
      (hasVelocity_exp_mulQK_wide θ.a10 (fun i => rotDeriv (q10 i).1) fun i => (q10 i).2)
  · refine Filter.Eventually.of_forall fun s n c z => ?_
    have hr : ∀ f : pl → ℝ,
        NormedSpace.exp (s • rotDeriv f) ∈ Matrix.orthogonalGroup (Rot pl) ℝ :=
      fun f => exp_mem_orthogonal (smul_skew (rotDeriv_transpose f) s)
    have hs : ∀ A : skewMat (Rot pl), NormedSpace.exp (s • (A : Matrix (Rot pl) (Rot pl) ℝ))
        ∈ Matrix.orthogonalGroup (Rot pl) ℝ :=
      fun A => exp_mem_orthogonal (smul_skew A.2 s)
    have hc : ∀ f : pl → ℝ, NormedSpace.exp (s • rotDeriv f) * rotPlanes c.ϑ 1
        = rotPlanes c.ϑ 1 * NormedSpace.exp (s • rotDeriv f) :=
      fun f => exp_rotDeriv_comm f c.ϑ s
    let θ0 : Params P pl hid V NB F cs cg :=
      { θ with a0 := θ.a0.mulQK fun i => NormedSpace.exp (s • rotDeriv (q0 i.2)) }
    let θ1 : Params P pl hid V NB F cs cg :=
      { θ0 with a1 := θ0.a1.mulQK fun i => NormedSpace.exp (s • rotDeriv (q1 i)) }
    let θ2 : Params P pl hid V NB F cs cg :=
      { θ1 with a2 := θ1.a2.mulQK fun i => NormedSpace.exp (s • rotDeriv (q2 i.2)) }
    let θ3 : Params P pl hid V NB F cs cg :=
      { θ2 with
        a3 := θ2.a3.mulQK fun i => wideBlock (NormedSpace.exp (s • rotDeriv (q3 i).1))
          (NormedSpace.exp (s • ((q3 i).2 : Matrix (Rot pl) (Rot pl) ℝ))) }
    let θ5 : Params P pl hid V NB F cs cg :=
      { θ3 with a5 := θ3.a5.mulQK fun i => NormedSpace.exp (s • rotDeriv (q5 i.2)) }
    let θ8 : Params P pl hid V NB F cs cg :=
      { θ5 with a8 := θ5.a8.mulQK fun i => NormedSpace.exp (s • rotDeriv (q8 i)) }
    let θ10 : Params P pl hid V NB F cs cg :=
      { θ8 with
        a10 := θ8.a10.mulQK fun i => wideBlock (NormedSpace.exp (s • rotDeriv (q10 i).1))
          (NormedSpace.exp (s • ((q10 i).2 : Matrix (Rot pl) (Rot pl) ℝ))) }
    have e0 : forward c θ0 z = forward c θ z :=
      forward_S1_layer0 c θ z (fun j => NormedSpace.exp (s • rotDeriv (q0 j)))
        (fun j => hr (q0 j)) fun j => hc (q0 j)
    have e1 : forward c θ1 z = forward c θ0 z :=
      forward_S1_layer1 c θ0 z (fun j => NormedSpace.exp (s • rotDeriv (q1 j)))
        (fun j => hr (q1 j)) fun j => hc (q1 j)
    have e2 : forward c θ2 z = forward c θ1 z :=
      forward_S1_layer2 c θ1 z (fun j => NormedSpace.exp (s • rotDeriv (q2 j)))
        (fun j => hr (q2 j)) fun j => hc (q2 j)
    have e3 : forward c θ3 z = forward c θ2 z :=
      forward_S1_layer3 c θ2 z (fun j => NormedSpace.exp (s • rotDeriv (q3 j).1))
        (fun j => NormedSpace.exp (s • ((q3 j).2 : Matrix (Rot pl) (Rot pl) ℝ)))
        (fun j => hr (q3 j).1) (fun j => hc (q3 j).1) fun j => hs (q3 j).2
    have e5 : forward c θ5 z = forward c θ3 z :=
      forward_S1_layer5 c θ3 z (fun j => NormedSpace.exp (s • rotDeriv (q5 j)))
        (fun j => hr (q5 j)) fun j => hc (q5 j)
    have e8 : forward c θ8 z = forward c θ5 z :=
      forward_S1_layer8 c θ5 z (fun j => NormedSpace.exp (s • rotDeriv (q8 j)))
        (fun j => hr (q8 j)) fun j => hc (q8 j)
    have e10 : forward c θ10 z = forward c θ8 z :=
      forward_S1_layer10 c θ8 z (fun j => NormedSpace.exp (s • rotDeriv (q10 j).1))
        (fun j => NormedSpace.exp (s • ((q10 j).2 : Matrix (Rot pl) (Rot pl) ℝ)))
        (fun j => hr (q10 j).1) (fun j => hc (q10 j).1) fun j => hs (q10 j).2
    change forward c θ10 z = forward c θ z
    rw [e10, e8, e5, e3, e2, e1, e0]

omit [DecidableEq P] in
/-- **Step 5, (S2)(a).** The summand is the velocity of a curve of parameters through `θ` that
keep the function. -/
theorem velocity_S2a (θ : Params P pl hid V NB F cs cg)
    (v0 : P → Matrix (Wide pl) (Wide pl) ℝ)
    (v5 : P → Matrix (Wide pl) (Wide pl) ℝ) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.S2a θ v0 v5) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => { θ with
    a0 := θ.a0.mulVO (fun i => NormedSpace.exp (s • v0 i.2))
      fun i => (NormedSpace.exp (s • v0 i.2))⁻¹
    a5 := θ.a5.mulVO (fun i => NormedSpace.exp (s • v5 i.2))
      fun i => (NormedSpace.exp (s • v5 i.2))⁻¹ }, ?_, ?_, ?_⟩
  · simp only [exp_zero_smul, inv_one, mulVO_one]
  · exact hasVelocity_layers θ (hasVelocity_exp_mulVO θ.a0 fun i => v0 i.2)
      (hasVelocity_const θ.a1) (hasVelocity_const θ.a2) (hasVelocity_const θ.a3)
      (hasVelocity_exp_mulVO θ.a5 fun i => v5 i.2)
      (hasVelocity_const θ.a8) (hasVelocity_const θ.a10)
  · refine Filter.Eventually.of_forall fun s n c z => ?_
    have hu : ∀ A : Matrix (Wide pl) (Wide pl) ℝ, IsUnit (NormedSpace.exp (s • A)).det :=
      fun A => (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp _)
    let θ0 : Params P pl hid V NB F cs cg :=
      { θ with
        a0 := θ.a0.mulVO (fun i => NormedSpace.exp (s • v0 i.2))
          fun i => (NormedSpace.exp (s • v0 i.2))⁻¹ }
    let θ5 : Params P pl hid V NB F cs cg :=
      { θ0 with
        a5 := θ0.a5.mulVO (fun i => NormedSpace.exp (s • v5 i.2))
          fun i => (NormedSpace.exp (s • v5 i.2))⁻¹ }
    have e0 : forward c θ0 z = forward c θ z :=
      forward_S2a_layer0 c θ z (fun j => NormedSpace.exp (s • v0 j)) fun j => hu (v0 j)
    have e5 : forward c θ5 z = forward c θ0 z :=
      forward_S2a_layer5 c θ0 z (fun j => NormedSpace.exp (s • v5 j)) fun j => hu (v5 j)
    change forward c θ5 z = forward c θ z
    rw [e5, e0]

/-! ### The values of layer 3 under (S2)(b) -/

omit [DecidableEq P] [Fintype V] in
/-- The stream after layer 2 does not read the attention parameters of layer 3. -/
private theorem h2_update_a3 {n : ℕ} (c : Consts n P pl V NB cs cg)
    (θ : Params P pl hid V NB F cs cg) (z : Fin n → V)
    (a : AttnParams (Chan P pl) (Head P) (Wide pl) (Wide pl)) :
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

omit [DecidableEq P] [Fintype V] in
/-- Under `W_V ↦ W_V (κ O)` with `O` orthogonal, `‖v‖²` of layer 3 is multiplied by `κ²`. -/
private theorem valuesAbove3_mulVO {n : ℕ} (c : Consts n P pl V NB cs cg)
    (θ : Params P pl hid V NB F cs cg) (z : Fin n → V) (κ : Head P → ℝ)
    (O L : Head P → Matrix (Wide pl) (Wide pl) ℝ)
    (hO : ∀ i, O i ∈ Matrix.orthogonalGroup (Wide pl) ℝ)
    (h : ∀ t i, (1e-8 : ℝ) < κ i ^ 2 *
      (θ.a3.val (normS c (h2 c θ z)) 0 t i ⬝ᵥ θ.a3.val (normS c (h2 c θ z)) 0 t i)) :
    ValuesAbove3 c { θ with a3 := θ.a3.mulVO (fun i => κ i • O i) L } z := by
  intro t i
  rw [h2_update_a3]
  have hv : (θ.a3.mulVO (fun i => κ i • O i) L).val (normS c (h2 c θ z)) 0 t i
      = κ i • (θ.a3.val (normS c (h2 c θ z)) 0 t i ᵥ* O i) := by
    simp only [AttnParams.val, AttnParams.mulVO, Pi.zero_apply, add_zero, Matrix.smul_vecMul,
      ← Matrix.vecMul_vecMul, Matrix.vecMul_smul, smul_comm (κ i)]
  have hO' : O i * (O i)ᵀ = 1 := Matrix.mem_orthogonalGroup_iff _ _ |>.1 (hO i)
  have hdot : ∀ v : Wide pl → ℝ, (v ᵥ* O i) ⬝ᵥ (v ᵥ* O i) = v ⬝ᵥ v := by
    intro v
    rw [← Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hO',
      Matrix.vecMul_one]
  change (1e-8 : ℝ) < (θ.a3.mulVO (fun i => κ i • O i) L).val (normS c (h2 c θ z)) 0 t i
    ⬝ᵥ (θ.a3.mulVO (fun i => κ i • O i) L).val (normS c (h2 c θ z)) 0 t i
  rw [hv, smul_dotProduct, dotProduct_smul, hdot, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← pow_two]
  exact h t i

omit [DecidableEq P] in
/-- **Step 5, (S2)(b).** The summand is the velocity of a curve of parameters through `θ`, and
on every sequence on which every value of layer 3 has `‖v‖² > 10⁻⁸` at `θ`, the parameters of the
curve near `θ` keep the function. The curve is the same for all sequences; how near depends on
the sequence. -/
theorem velocity_S2b (θ : Params P pl hid V NB F cs cg)
    (v3 : Head P → ℝ × skewMat (Wide pl)) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.S2b θ v3) ∧
      ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V), ValuesAbove3 c θ z →
        ∀ᶠ s in nhds (0 : ℝ), forward c (σ s) z = forward c θ z := by
  refine ⟨fun s => { θ with
    a3 := θ.a3.mulVO
      (fun i => Real.exp (s * (v3 i).1)
        • NormedSpace.exp (s • ((v3 i).2 : Matrix (Wide pl) (Wide pl) ℝ)))
      fun i => (Real.exp (s * (v3 i).1)
        • NormedSpace.exp (s • ((v3 i).2 : Matrix (Wide pl) (Wide pl) ℝ)))⁻¹ }, ?_, ?_, ?_⟩
  · simp only [exp_zero_smul, zero_mul, Real.exp_zero, one_smul, inv_one, mulVO_one]
  · exact hasVelocity_layers θ
      (hasVelocity_const θ.a0) (hasVelocity_const θ.a1) (hasVelocity_const θ.a2)
      (hasVelocity_scaled_exp_mulVO θ.a3 (fun i => (v3 i).1) fun i => (v3 i).2)
      (hasVelocity_const θ.a5) (hasVelocity_const θ.a8) (hasVelocity_const θ.a10)
  · intro n c z hv
    have hev : ∀ᶠ s in nhds (0 : ℝ), ∀ t i, (1e-8 : ℝ) < Real.exp (s * (v3 i).1) ^ 2 *
        (θ.a3.val (normS c (h2 c θ z)) 0 t i ⬝ᵥ θ.a3.val (normS c (h2 c θ z)) 0 t i) := by
      refine Filter.eventually_all.2 fun t => Filter.eventually_all.2 fun i => ?_
      have hcont : ContinuousAt (fun s : ℝ => Real.exp (s * (v3 i).1) ^ 2 *
          (θ.a3.val (normS c (h2 c θ z)) 0 t i ⬝ᵥ θ.a3.val (normS c (h2 c θ z)) 0 t i)) 0 :=
        ((hasDerivAt_exp_mul (v3 i).1).continuousAt.pow 2).mul continuousAt_const
      refine hcont.eventually (lt_mem_nhds ?_)
      beta_reduce
      rw [zero_mul, Real.exp_zero, one_pow, one_mul]
      exact hv t i
    refine hev.mono fun s hs => ?_
    have hO : ∀ i, NormedSpace.exp (s • ((v3 i).2 : Matrix (Wide pl) (Wide pl) ℝ))
        ∈ Matrix.orthogonalGroup (Wide pl) ℝ :=
      fun i => exp_mem_orthogonal (smul_skew (v3 i).2.2 s)
    exact forward_S2b c θ z (fun i => Real.exp (s * (v3 i).1))
      (fun i => NormedSpace.exp (s • ((v3 i).2 : Matrix (Wide pl) (Wide pl) ℝ))) hO hv
      (valuesAbove3_mulVO c θ z (fun i => Real.exp (s * (v3 i).1)) _ _ hO hs)

omit [DecidableEq P] in
/-- **Step 5, (S2)(b).** The summand is the velocity of a curve of parameters through `θ` that
keep the function, for the directions with `ċ = 0`, with no condition. -/
theorem velocity_S2b_orthogonal (θ : Params P pl hid V NB F cs cg)
    (v3 : Head P → ℝ × skewMat (Wide pl))
    (h0 : ∀ i, (v3 i).1 = 0) :
    ∃ σ : ℝ → Params P pl hid V NB F cs cg, σ 0 = θ ∧
      Params.HasVelocity σ (Tan.S2b θ v3) ∧
      ∀ᶠ s in nhds (0 : ℝ), ∀ (n : ℕ) (c : Consts n P pl V NB cs cg) (z : Fin n → V),
        forward c (σ s) z = forward c θ z := by
  have hK : (fun i => (v3 i).1 • (1 : Matrix (Wide pl) (Wide pl) ℝ) + (v3 i).2)
      = fun i => ((v3 i).2 : Matrix (Wide pl) (Wide pl) ℝ) := by
    funext i
    rw [h0 i, zero_smul, zero_add]
  refine ⟨fun s => { θ with
    a3 := θ.a3.mulVO
      (fun i => NormedSpace.exp (s • ((v3 i).2 : Matrix (Wide pl) (Wide pl) ℝ)))
      fun i => (NormedSpace.exp (s • ((v3 i).2 : Matrix (Wide pl) (Wide pl) ℝ)))⁻¹ }, ?_, ?_, ?_⟩
  · simp only [exp_zero_smul, inv_one, mulVO_one]
  · unfold Tan.S2b
    rw [hK]
    exact hasVelocity_layers θ
      (hasVelocity_const θ.a0) (hasVelocity_const θ.a1) (hasVelocity_const θ.a2)
      (hasVelocity_exp_mulVO θ.a3 fun i => (v3 i).2)
      (hasVelocity_const θ.a5) (hasVelocity_const θ.a8) (hasVelocity_const θ.a10)
  · refine Filter.Eventually.of_forall fun s n c z => ?_
    exact forward_S2b_orthogonal c θ z
      (fun i => NormedSpace.exp (s • ((v3 i).2 : Matrix (Wide pl) (Wide pl) ℝ)))
      fun i => exp_mem_orthogonal (smul_skew (v3 i).2.2 s)

end NanoRecord
