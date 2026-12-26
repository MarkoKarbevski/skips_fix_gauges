import HyperLatent.Manifold.Defs
import HyperLatent.Sinkhorn.Derivative
import HyperLatent.General.Free

/-!
# mHC at first order in the size of the writes

Paper, Appendix D, proof of Theorem 5, the step "Small writes". When every write is `τ` times itself
and `τ → 0`, all streams tend to the row `u = x E` of the token. "[…] the hidden states are
`h_ℓ = 𝟏 u + τ Δ_ℓ + O(τ²)`, `Δ_ℓ = A_ℓ Δ_{ℓ-1} + b_ℓ o_ℓ`, `Δ_0 = 0`, `o_ℓ = 𝓛_ℓ(v_ℓ)`,
`v_ℓ = N(ā_ℓ u)`." Along a rescaled direction, `A_ℓ` moves by `τ⁻² Ȧ_ℓ`, the hidden state `h_ℓ` by
`τ⁻¹ Γ_ℓ` with `Γ_ℓ = A_ℓ Γ_{ℓ-1} + Ȧ_ℓ Δ_{ℓ-1}`, the gates by `τ⁻¹ ȧ_k` and `τ⁻¹ ḃ_k`, and the
output by the sum over the layers of

  `Ψ_k = b̄_k (𝓛̇_k(v_k) + D𝓛_k(v_k)[DN(ā_k u)[ǡ_k u + a_k Γ_{k-1}]]) + ḃ̄_k o_k`.

The matrix `φ` of a gate "consists of `n` blocks `φ_(1), …, φ_(n)` of `d` rows, one per stream. Let
`φ̄ = ∑_i φ_(i)`, and let `ψ_(i) = φ_(i) - φ̄ / n` be the block differences".

* `blockSum`, `blockConst`, `blockDiff`: `φ̄`, the matrix with the `n` equal blocks `φ̄ / n`, and
  `ψ`.
* `FirstOrder κ n`: the quantities of all layers that enter the formulas: the gates `a_k`, `b_k`,
  the logits `Ω_k`, the outputs `o_k`, and the derivatives of the layers in their weights and in
  their input. They are taken at the weights of a network (`trueData`) or at free numbers
  (`HyperLatent/Manifold/Kernel.lean`).
* `FirstOrder.delta`, `FirstOrder.gamma`, `FirstOrder.psi`: `Δ_ℓ`, `Γ_ℓ` and `Ψ = ∑_k Ψ_k`.
* `layerGateDirs`: the directions of the connection parameters of a layer that are left after the
  redundant ones (the space `𝓟` of the paper), and `gateIncl`, their inclusion.
* `gatePoint`: the connection parameters at which the proof works: no biases, all scales `1` and
  `n` equal blocks in every `φ`. There the term with `Γ` in the change of the gates `a_k`, `b_k`
  vanishes, since `𝟏^⊤ Γ_ℓ = 0`; it is left out of the formulas here.
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T d : Type} [Fintype T] [Fintype d] {n L : ℕ}

section Blocks

variable {c : Type}

/-- The sum `φ̄ = ∑_i φ_(i)` of the `n` blocks of a matrix `φ` with a block of `d` rows per
stream. -/
def blockSum (φ : Matrix (Fin n × d) c ℝ) : Matrix d c ℝ := Matrix.of fun j e => ∑ i, φ (i, j) e

/-- The matrix with the `n` equal blocks `φ̄ / n`, so that `∑_i φ_(i) = φ̄`. -/
noncomputable def blockConst (n : ℕ) (φ : Matrix d c ℝ) : Matrix (Fin n × d) c ℝ :=
  Matrix.of fun p e => φ p.2 e / n

/-- The block differences `ψ_(i) = φ_(i) - φ̄ / n`. -/
noncomputable def blockDiff (φ : Matrix (Fin n × d) c ℝ) : Matrix (Fin n × d) c ℝ :=
  φ - blockConst n (blockSum φ)

omit [Fintype d] in
/-- The sum of the blocks is additive. -/
theorem blockSum_add (φ φ' : Matrix (Fin n × d) c ℝ) :
    blockSum (φ + φ') = blockSum φ + blockSum φ' := by
  ext j e
  simp only [blockSum, of_apply, Matrix.add_apply, Finset.sum_add_distrib]

omit [Fintype d] in
/-- The sum of the blocks is homogeneous. -/
theorem blockSum_smul (r : ℝ) (φ : Matrix (Fin n × d) c ℝ) :
    blockSum (r • φ) = r • blockSum φ := by
  ext j e
  simp only [blockSum, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

omit [Fintype d] in
/-- The matrix with `n` equal blocks is additive in their sum. -/
theorem blockConst_add (φ φ' : Matrix d c ℝ) :
    blockConst n (φ + φ') = blockConst n φ + blockConst n φ' := by
  ext p e
  exact add_div _ _ _

omit [Fintype d] in
/-- The matrix with `n` equal blocks is homogeneous in their sum. -/
theorem blockConst_smul (r : ℝ) (φ : Matrix d c ℝ) :
    blockConst n (r • φ) = r • blockConst n φ := by
  ext p e
  exact mul_div_assoc _ _ _

omit [Fintype d] in
/-- The block differences are additive. -/
theorem blockDiff_add (φ φ' : Matrix (Fin n × d) c ℝ) :
    blockDiff (φ + φ') = blockDiff φ + blockDiff φ' := by
  rw [blockDiff, blockSum_add, blockConst_add, blockDiff, blockDiff]
  abel

omit [Fintype d] in
/-- The block differences are homogeneous. -/
theorem blockDiff_smul (r : ℝ) (φ : Matrix (Fin n × d) c ℝ) :
    blockDiff (r • φ) = r • blockDiff φ := by
  rw [blockDiff, blockSum_smul, blockConst_smul, blockDiff, smul_sub]

end Blocks

/-- The factor `ς(u_t)^{-1/2}` of the derivative of RMSNorm, with `ς(u) = ‖u‖² / d + ε`. -/
noncomputable def rmsFactor (ε : ℝ) (u : Matrix T d ℝ) (t : T) : ℝ :=
  (Real.sqrt ((u t ⬝ᵥ u t) / (Fintype.card d : ℝ) + ε))⁻¹

/-- **The first-order quantities of the layers** in the formulas for `Δ_ℓ`, `Γ_ℓ` and `Ψ_k` (see the
header of this file). -/
structure FirstOrder (κ : Fin L → LayerSpec T d) (n : ℕ) where
  /-- The read gates `a_k` of every token. -/
  a : Fin L → T → Fin n → ℝ
  /-- The write gates `b_k` of every token. -/
  b : Fin L → T → Fin n → ℝ
  /-- The logits `Ω_k` of the mixing matrices. -/
  Ω : Fin L → T → Matrix (Fin n) (Fin n) ℝ
  /-- The outputs `o_k = 𝓛_k(v_k)` of the layers. -/
  o : Fin L → Matrix T d ℝ
  /-- The derivative of the layer `k` in its weights, at `v_k`. -/
  P : ∀ k, (κ k).Wt →ₗ[ℝ] Matrix T d ℝ
  /-- The derivative of the layer `k` in its input, at `v_k`. -/
  V : Fin L → Matrix T d ℝ →ₗ[ℝ] Matrix T d ℝ

namespace FirstOrder

variable {κ : Fin L → LayerSpec T d} (F : FirstOrder κ n)

/-- The connections of a layer at first order: the gates and `A_k = 𝒮(Ω_k)`. -/
noncomputable def conn (k : Fin L) : Connections T n := ⟨F.a k, fun t => sinkhorn (F.Ω k t), F.b k⟩

/-- **The first-order change `Δ_ℓ` of the hidden states:** `Δ_ℓ = A_ℓ Δ_{ℓ-1} + b_ℓ o_ℓ`,
`Δ_0 = 0`. -/
noncomputable def delta : Fin (L + 1) → Fin n → Matrix T d ℝ :=
  Fin.induction 0 fun k Δ => (F.conn k).step Δ (F.o k)

omit [Fintype T] [Fintype d] in
@[simp] theorem delta_zero : F.delta 0 = 0 := rfl

omit [Fintype T] [Fintype d] in
/-- The recursion of `Δ_ℓ`. -/
theorem delta_succ (k : Fin L) :
    F.delta k.succ = (F.conn k).step (F.delta k.castSucc) (F.o k) := by
  simp only [delta, Fin.induction_succ]

/-- The change of the numbers `ĥ φ + β` of a gate along a direction `(φ̇, β̇)`, to leading order,
when the streams of the hidden state are `u + τ Δ_i`: `û φ̄̇ + β̇ + ς(u)^{-1/2} vec(Δ) ψ̇`. -/
noncomputable def gateDir {c : Type} (εg : ℝ) (u : Matrix T d ℝ) (Δ : Fin n → Matrix T d ℝ)
    (φd : Matrix (Fin n × d) c ℝ) (βd : c → ℝ) : Matrix T c ℝ :=
  Matrix.of fun t e => (Skips.rmsNorm εg u * blockSum φd) t e + βd e
    + rmsFactor εg u t * (stackRows Δ * blockDiff φd) t e

omit [Fintype T] in
/-- The change of the numbers of a gate is additive in the direction. -/
theorem gateDir_add {c : Type} (εg : ℝ) (u : Matrix T d ℝ) (Δ : Fin n → Matrix T d ℝ)
    (φd φd' : Matrix (Fin n × d) c ℝ) (βd βd' : c → ℝ) :
    gateDir εg u Δ (φd + φd') (βd + βd') = gateDir εg u Δ φd βd + gateDir εg u Δ φd' βd' := by
  ext t e
  simp only [gateDir, blockSum_add, blockDiff_add, Matrix.mul_add, Matrix.add_apply, of_apply,
    Pi.add_apply]
  ring

omit [Fintype T] in
/-- The change of the numbers of a gate is homogeneous in the direction. -/
theorem gateDir_smul {c : Type} (r εg : ℝ) (u : Matrix T d ℝ) (Δ : Fin n → Matrix T d ℝ)
    (φd : Matrix (Fin n × d) c ℝ) (βd : c → ℝ) :
    gateDir εg u Δ (r • φd) (r • βd) = r • gateDir εg u Δ φd βd := by
  ext t e
  simp only [gateDir, blockSum_smul, blockDiff_smul, Matrix.mul_smul, Matrix.smul_apply, of_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- **The change `Ȧ_k` of the mixing matrix,** equation (15). -/
noncomputable def mixDir (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d) (k : Fin L)
    (t : T) :
    Matrix (Fin n) (Fin n) ℝ :=
  fderiv ℝ sinkhorn (F.Ω k t) (Matrix.of fun r m =>
    gateDir (εg k) u (F.delta k.castSucc) (ζ k).2.2.1 (fun e => (ζ k).2.2.2.1 e.1 e.2) t (r, m))

omit [Fintype T] in
/-- `Ȧ_k` is additive in the direction. -/
theorem mixDir_add (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ ζ' : Fin L → GateIn n d) (k : Fin L)
    (t : T) :
    F.mixDir εg u (ζ + ζ') k t = F.mixDir εg u ζ k t + F.mixDir εg u ζ' k t := by
  rw [mixDir, mixDir, mixDir, ← map_add]
  refine congrArg _ (Matrix.ext fun r m => ?_)
  exact congrFun (congrFun (gateDir_add (εg k) u (F.delta k.castSucc) (ζ k).2.2.1 (ζ' k).2.2.1
    (fun e => (ζ k).2.2.2.1 e.1 e.2) (fun e => (ζ' k).2.2.2.1 e.1 e.2)) t) (r, m)

omit [Fintype T] in
/-- `Ȧ_k` is homogeneous in the direction. -/
theorem mixDir_smul (r : ℝ) (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d)
    (k : Fin L) (t : T) :
    F.mixDir εg u (r • ζ) k t = r • F.mixDir εg u ζ k t := by
  rw [mixDir, mixDir, ← map_smul]
  refine congrArg _ (Matrix.ext fun i m => ?_)
  exact congrFun (congrFun (gateDir_smul r (εg k) u (F.delta k.castSucc) (ζ k).2.2.1
    (fun e => (ζ k).2.2.2.1 e.1 e.2)) t) (i, m)

/-- **The change `Γ_ℓ` of the hidden states,** of order `τ⁻¹`: `Γ_ℓ = A_ℓ Γ_{ℓ-1} + Ȧ_ℓ Δ_{ℓ-1}`,
`Γ_0 = 0`. -/
noncomputable def gamma (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d) :
    Fin (L + 1) → Fin n → Matrix T d ℝ :=
  Fin.induction 0 fun k Γ i => Matrix.of fun t j =>
    ∑ m, sinkhorn (F.Ω k t) i m * Γ m t j
      + ∑ m, F.mixDir εg u ζ k t i m * F.delta k.castSucc m t j

omit [Fintype T] in
@[simp] theorem gamma_zero (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d) :
    F.gamma εg u ζ 0 = 0 := rfl

omit [Fintype T] in
/-- The recursion of `Γ_ℓ`. -/
theorem gamma_succ (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d) (k : Fin L) :
    F.gamma εg u ζ k.succ = fun i => Matrix.of fun t j =>
      ∑ m, sinkhorn (F.Ω k t) i m * F.gamma εg u ζ k.castSucc m t j
        + ∑ m, F.mixDir εg u ζ k t i m * F.delta k.castSucc m t j := by
  simp only [gamma, Fin.induction_succ]

omit [Fintype T] in
/-- `Γ_ℓ` is additive in the direction. -/
theorem gamma_add (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ ζ' : Fin L → GateIn n d)
    (ℓ : Fin (L + 1)) :
    F.gamma εg u (ζ + ζ') ℓ = F.gamma εg u ζ ℓ + F.gamma εg u ζ' ℓ := by
  induction ℓ using Fin.induction with
  | zero => simp only [gamma_zero, add_zero]
  | succ k ih =>
    funext i
    ext t j
    simp only [gamma_succ, ih, mixDir_add, Pi.add_apply, Matrix.add_apply, of_apply, mul_add,
      add_mul, Finset.sum_add_distrib]
    ring

omit [Fintype T] in
/-- `Γ_ℓ` is homogeneous in the direction. -/
theorem gamma_smul (r : ℝ) (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d)
    (ℓ : Fin (L + 1)) :
    F.gamma εg u (r • ζ) ℓ = r • F.gamma εg u ζ ℓ := by
  induction ℓ using Fin.induction with
  | zero => simp only [gamma_zero, smul_zero]
  | succ k ih =>
    funext i
    ext t j
    simp only [gamma_succ, ih, mixDir_smul, Pi.smul_apply, Matrix.smul_apply, of_apply,
      smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc, mul_left_comm r]

/-- **The change `ȧ_k` of the read gates,** equation (16) without its last term
`ς(u)^{-1/2} vec(Γ_{k-1}) φ_k`, which is zero at `gatePoint`. -/
noncomputable def readDir (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d) (k : Fin L)
    (t : T)
    (i : Fin n) : ℝ :=
  F.a k t i * (1 - F.a k t i)
    * gateDir (εg k) u (F.delta k.castSucc) (ζ k).1.1 (ζ k).1.2.1 t i

omit [Fintype T] in
/-- `ȧ_k` is additive in the direction. -/
theorem readDir_add (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ ζ' : Fin L → GateIn n d) (k : Fin L)
    (t : T)
    (i : Fin n) :
    F.readDir εg u (ζ + ζ') k t i = F.readDir εg u ζ k t i + F.readDir εg u ζ' k t i := by
  rw [readDir, readDir, readDir, ← mul_add]
  exact congrArg _ (congrFun (congrFun (gateDir_add (εg k) u (F.delta k.castSucc) (ζ k).1.1
    (ζ' k).1.1 (ζ k).1.2.1 (ζ' k).1.2.1) t) i)

omit [Fintype T] in
/-- `ȧ_k` is homogeneous in the direction. -/
theorem readDir_smul (r : ℝ) (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d)
    (k : Fin L) (t : T)
    (i : Fin n) : F.readDir εg u (r • ζ) k t i = r * F.readDir εg u ζ k t i := by
  rw [readDir, readDir, mul_left_comm]
  exact congrArg _ (congrFun (congrFun (gateDir_smul r (εg k) u (F.delta k.castSucc) (ζ k).1.1
    (ζ k).1.2.1) t) i)

/-- **The change `ḃ_k` of the write gates,** equation (16) without its last term, which is zero at
`gatePoint`. -/
noncomputable def writeDir (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d) (k : Fin L)
    (t : T)
    (i : Fin n) : ℝ :=
  F.b k t i * (1 - F.b k t i / 2)
    * gateDir (εg k) u (F.delta k.castSucc) (ζ k).2.1.1 (ζ k).2.1.2.1 t i

omit [Fintype T] in
/-- `ḃ_k` is additive in the direction. -/
theorem writeDir_add (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ ζ' : Fin L → GateIn n d) (k : Fin L)
    (t : T)
    (i : Fin n) :
    F.writeDir εg u (ζ + ζ') k t i = F.writeDir εg u ζ k t i + F.writeDir εg u ζ' k t i := by
  rw [writeDir, writeDir, writeDir, ← mul_add]
  exact congrArg _ (congrFun (congrFun (gateDir_add (εg k) u (F.delta k.castSucc) (ζ k).2.1.1
    (ζ' k).2.1.1 (ζ k).2.1.2.1 (ζ' k).2.1.2.1) t) i)

omit [Fintype T] in
/-- `ḃ_k` is homogeneous in the direction. -/
theorem writeDir_smul (r : ℝ) (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d)
    (k : Fin L) (t : T)
    (i : Fin n) : F.writeDir εg u (r • ζ) k t i = r * F.writeDir εg u ζ k t i := by
  rw [writeDir, writeDir, mul_left_comm]
  exact congrArg _ (congrFun (congrFun (gateDir_smul r (εg k) u (F.delta k.castSucc) (ζ k).2.1.1
    (ζ k).2.1.2.1) t) i)

/-- The change `ǡ_k u + a_k Γ_{k-1}` of the combination `a_k h_{k-1}` that the layer `k` reads. -/
noncomputable def inputDir (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d)
    (k : Fin L) :
    Matrix T d ℝ :=
  Matrix.of fun t j => (∑ i, F.readDir εg u ζ k t i) * u t j
    + ∑ i, F.a k t i * F.gamma εg u ζ k.castSucc i t j

omit [Fintype T] in
/-- The change of what the layer `k` reads is additive in the direction. -/
theorem inputDir_add (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ ζ' : Fin L → GateIn n d) (k : Fin L) :
    F.inputDir εg u (ζ + ζ') k = F.inputDir εg u ζ k + F.inputDir εg u ζ' k := by
  ext t j
  simp only [inputDir, readDir_add, gamma_add, Pi.add_apply, Matrix.add_apply, of_apply, mul_add,
    add_mul, Finset.sum_add_distrib]
  ring

omit [Fintype T] in
/-- The change of what the layer `k` reads is homogeneous in the direction. -/
theorem inputDir_smul (r : ℝ) (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d)
    (k : Fin L) :
    F.inputDir εg u (r • ζ) k = r • F.inputDir εg u ζ k := by
  ext t j
  simp only [inputDir, readDir_smul, gamma_smul, Pi.smul_apply, Matrix.smul_apply, of_apply,
    smul_eq_mul, mul_add, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm r]

/-- **The term `Ψ_k` of the layer `k`,** equation (17), for a direction `(ẇ, ζ)` at the weights of
the layers and at the connection parameters. -/
noncomputable def psiLayer (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ) (k : Fin L)
    (η : LayerWts κ × (Fin L → GateIn n d)) : Matrix T d ℝ :=
  Matrix.of fun t j => (∑ i, F.b k t i)
      * (F.P k (η.1 k) + F.V k (fderiv ℝ (χ k.castSucc).map (scaleRows (fun t => ∑ i, F.a k t i) u)
          (F.inputDir εg u η.2 k))) t j
    + (∑ i, F.writeDir εg u η.2 k t i) * F.o k t j

omit [Fintype T] in
/-- `Ψ_k` is additive in the direction. -/
theorem psiLayer_add (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ) (k : Fin L)
    (η η' : LayerWts κ × (Fin L → GateIn n d)) :
    F.psiLayer χ εg u k (η + η') = F.psiLayer χ εg u k η + F.psiLayer χ εg u k η' := by
  ext t j
  simp only [psiLayer, Prod.fst_add, Prod.snd_add, Pi.add_apply, inputDir_add, writeDir_add,
    map_add, Matrix.add_apply, of_apply, Finset.sum_add_distrib]
  ring

omit [Fintype T] in
/-- `Ψ_k` is homogeneous in the direction. -/
theorem psiLayer_smul (r : ℝ) (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ) (k : Fin L)
    (η : LayerWts κ × (Fin L → GateIn n d)) :
    F.psiLayer χ εg u k (r • η) = r • F.psiLayer χ εg u k η := by
  ext t j
  simp only [psiLayer, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, inputDir_smul, writeDir_smul,
    map_smul, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- **The map `Ψ(u) = ∑_k Ψ_k` of equation (17),** linear in the direction `(ẇ, ζ)`. -/
noncomputable def psi (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ) :
    (LayerWts κ × (Fin L → GateIn n d)) →ₗ[ℝ] Matrix T d ℝ where
  toFun η := ∑ k, F.psiLayer χ εg u k η
  map_add' η η' := by
    simp only [psiLayer_add, Finset.sum_add_distrib]
  map_smul' r η := by
    simp only [psiLayer_smul, Finset.smul_sum, RingHom.id_apply]

omit [Fintype T] in
/-- `Ψ(u)` is the sum of the terms `Ψ_k`. -/
theorem psi_apply (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ)
    (η : LayerWts κ × (Fin L → GateIn n d)) :
    F.psi χ εg u η = ∑ k, F.psiLayer χ εg u k η := rfl

end FirstOrder

/-- The rows `r` and columns `m` of the logits that the row `p` of `φ^res` contributes. -/
def logitRow {p : Type} (φ : Matrix p (Fin n × Fin n) ℝ) (j : p) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r m => φ j (r, m)

omit [Fintype d] in
/-- The direction zero has no block differences. -/
theorem blockDiff_zero {c : Type} : blockDiff (0 : Matrix (Fin n × d) c ℝ) = 0 := by
  have h := blockDiff_smul (0 : ℝ) (0 : Matrix (Fin n × d) c ℝ)
  rwa [zero_smul, zero_smul] at h

/-- **The directions of the connection parameters of the layer `ℓ` that are left** after the
redundant ones: no scale `α` moves; in the first layer the block differences of `φ^pre` and `φ^post`
do not move; in the first and in the last layer `φ^res` and `β^res` do not move; in the other layers
the rows of `φ̇^res` and `β̇^res` lie in the complement `𝒦' = {Π X Π}` of the space `𝒦` of the
trivial logits. -/
def layerGateDirs (n : ℕ) (d : Type) [Fintype d] {L : ℕ} (ℓ : Fin L) :
    Submodule ℝ (GateIn n d) where
  carrier := {ζ | (ζ.1.2.2 = 0 ∧ ζ.2.1.2.2 = 0 ∧ ζ.2.2.2.2 = 0)
    ∧ ((ℓ : ℕ) = 0 → blockDiff ζ.1.1 = 0 ∧ blockDiff ζ.2.1.1 = 0)
    ∧ ((ℓ : ℕ) = 0 ∨ (ℓ : ℕ) + 1 = L → ζ.2.2.1 = 0 ∧ ζ.2.2.2.1 = 0)
    ∧ (∀ p, centerLogits n (logitRow ζ.2.2.1 p) = logitRow ζ.2.2.1 p)
    ∧ centerLogits n ζ.2.2.2.1 = ζ.2.2.2.1}
  zero_mem' := ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨blockDiff_zero, blockDiff_zero⟩,
    fun _ => ⟨rfl, rfl⟩, fun _ => map_zero (centerLogits n), map_zero (centerLogits n)⟩
  add_mem' := by
    rintro ζ ζ' ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩ ⟨⟨h1', h2', h3'⟩, h4', h5', h6', h7'⟩
    refine ⟨⟨?_, ?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun p => ?_, ?_⟩
    · exact (congrArg₂ (· + ·) h1 h1').trans (add_zero 0)
    · exact (congrArg₂ (· + ·) h2 h2').trans (add_zero 0)
    · exact (congrArg₂ (· + ·) h3 h3').trans (add_zero 0)
    · exact (blockDiff_add _ _).trans
        ((congrArg₂ (· + ·) (h4 h).1 (h4' h).1).trans (add_zero 0))
    · exact (blockDiff_add _ _).trans
        ((congrArg₂ (· + ·) (h4 h).2 (h4' h).2).trans (add_zero 0))
    · exact (congrArg₂ (· + ·) (h5 h).1 (h5' h).1).trans (add_zero 0)
    · exact (congrArg₂ (· + ·) (h5 h).2 (h5' h).2).trans (add_zero 0)
    · exact ((centerLogits n).map_add _ _).trans (congrArg₂ (· + ·) (h6 p) (h6' p))
    · exact ((centerLogits n).map_add _ _).trans (congrArg₂ (· + ·) h7 h7')
  smul_mem' := by
    rintro r ζ ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7⟩
    refine ⟨⟨?_, ?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun p => ?_, ?_⟩
    · exact (congrArg (r • ·) h1).trans (smul_zero r)
    · exact (congrArg (r • ·) h2).trans (smul_zero r)
    · exact (congrArg (r • ·) h3).trans (smul_zero r)
    · exact (blockDiff_smul _ _).trans ((congrArg (r • ·) (h4 h).1).trans (smul_zero r))
    · exact (blockDiff_smul _ _).trans ((congrArg (r • ·) (h4 h).2).trans (smul_zero r))
    · exact (congrArg (r • ·) (h5 h).1).trans (smul_zero r)
    · exact (congrArg (r • ·) (h5 h).2).trans (smul_zero r)
    · exact ((centerLogits n).map_smul _ _).trans (congrArg (r • ·) (h6 p))
    · exact ((centerLogits n).map_smul _ _).trans (congrArg (r • ·) h7)

/-- The inclusion of the directions that are left into all directions. -/
def gateIncl (κ : Fin L → LayerSpec T d) (n : ℕ) :
    (LayerWts κ × ∀ ℓ : Fin L, layerGateDirs n d ℓ) →ₗ[ℝ] (LayerWts κ × (Fin L → GateIn n d)) where
  toFun η := (η.1, fun ℓ => (η.2 ℓ : GateIn n d))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The block sums `φ̄^pre`, `φ̄^post`, `φ̄^res` of the connection parameters of a layer in the
proof. -/
abbrev GateBar (n : ℕ) (d : Type) : Type :=
  Matrix d (Fin n) ℝ × Matrix d (Fin n) ℝ × Matrix d (Fin n × Fin n) ℝ

/-- **The connection parameters at which the proof works:** `n` equal blocks in every `φ`, no
biases, and all scales `1`. -/
noncomputable def gatePoint (g : GateBar n d) : GateIn n d :=
  ((blockConst n g.1, 0, 1), (blockConst n g.2.1, 0, 1), (blockConst n g.2.2, 0, 1))

/-- The read gates `a_k = σ(û φ̄^pre)` when all streams are `u`. -/
noncomputable def readGate (εg : ℝ) (g : GateBar n d) (u : Matrix T d ℝ) : T → Fin n → ℝ :=
  fun t i => Real.sigmoid ((Skips.rmsNorm εg u * g.1) t i)

/-- The write gates `b_k^⊤ = 2 σ(û φ̄^post)` when all streams are `u`. -/
noncomputable def writeGate (εg : ℝ) (g : GateBar n d) (u : Matrix T d ℝ) : T → Fin n → ℝ :=
  fun t i => 2 * Real.sigmoid ((Skips.rmsNorm εg u * g.2.1) t i)

/-- The logits `mat(û φ̄^res)` when all streams are `u`. -/
noncomputable def mixLogits (εg : ℝ) (φ : Matrix d (Fin n × Fin n) ℝ) (u : Matrix T d ℝ) :
    T → Matrix (Fin n) (Fin n) ℝ :=
  fun t => Matrix.of fun r m => (Skips.rmsNorm εg u * φ) t (r, m)

/-- The input `v = χ(ā u)` of a layer when all streams are `u` and its read gates are `a`. -/
noncomputable def layerInput (χ : Normalization) (a : T → Fin n → ℝ) (u : Matrix T d ℝ) :
    Matrix T d ℝ :=
  χ.map (scaleRows (fun t => ∑ i, a t i) u)

/-- **The first-order quantities of the network** with the weights `w` of the layers and the
connection parameters `gatePoint (g ℓ)`, when all streams are `u`. -/
noncomputable def trueData (κ : Fin L → LayerSpec T d) (χ : HiddenNorm L) (εg : Fin L → ℝ)
    (w : LayerWts κ) (g : Fin L → GateBar n d) (u : Matrix T d ℝ) : FirstOrder κ n where
  a ℓ := readGate (εg ℓ) (g ℓ) u
  b ℓ := writeGate (εg ℓ) (g ℓ) u
  Ω ℓ := mixLogits (εg ℓ) (g ℓ).2.2 u
  o ℓ := (κ ℓ).out (w ℓ) (layerInput (χ ℓ.castSucc) (readGate (εg ℓ) (g ℓ) u) u)
  P ℓ := (fderiv ℝ (fun q => (κ ℓ).out q (layerInput (χ ℓ.castSucc) (readGate (εg ℓ) (g ℓ) u) u))
    (w ℓ)).toLinearMap
  V ℓ := (fderiv ℝ ((κ ℓ).out (w ℓ))
    (layerInput (χ ℓ.castSucc) (readGate (εg ℓ) (g ℓ) u) u)).toLinearMap

end HyperLatent
