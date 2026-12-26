import HyperLatent.Deployed.Defs

/-!
# mHC as deployed at first order in the size of the writes

Paper, Appendix D.2, proof of Theorem 14, equation (23). When every write is `τ` times itself and
`τ → 0`, all streams tend to the row `u = x E` of the token, and `h_ℓ = 𝟏 u + τ Δ_ℓ + O(τ²)` with
`Δ_ℓ = A_ℓ Δ_{ℓ-1} + b_ℓ o_ℓ`, `Δ_0 = 0`, for any mixing map `S` with `S(Ω) 𝟏 = 𝟏` in the place of
`𝒮`. The components of a direction are rescaled in the same way at all three gates of a layer. Along
such a direction, the hidden state `h_ℓ` moves by `𝟏 x Ė + Γ_ℓ + O(τ)` with `Γ_0 = 0` and

  `Γ_ℓ = A_ℓ Γ_{ℓ-1} + Ȧ_ℓ Δ_{ℓ-1} + b_ℓ ȯ_ℓ + ḃ_ℓ o_ℓ`,
  `ȯ_ℓ = 𝓛̇_ℓ(v_ℓ) + D𝓛_ℓ(v_ℓ)[DN(ā_ℓ u)[ǡ_ℓ u]]`.

The quantities `a_k`, `b_k`, `Ω_k`, `o_k` of the layers and the derivatives of the layers are those
of the structure `FirstOrder κ n` (`HyperLatent/Manifold/FirstOrder.lean`).

* `FirstOrder.state`: `Δ_ℓ`; `FirstOrder.mixMove`, `readMove`, `writeMove`: `Ȧ_k`, `ȧ_k`, `ḃ_k`;
  `FirstOrder.outMove`: `ȯ_k`; `FirstOrder.stateMove`: `Γ_ℓ`; `FirstOrder.lastMove`: `Γ_L` as a
  linear map.
* `endRow`: the gates at the end when all streams are `u`; `FirstOrder.endMove`: the part of the
  change of `a_{L+1} h_L` that comes from the layers and from the block differences of the gates at
  the end; `gateEndExpr`: the limit of the derivative of the output with gates at the end.
-/

namespace HyperLatent

open Matrix
open scoped Matrix.Norms.Elementwise

variable {T d dIn dOut : Type} [Fintype T] [Fintype d] [Fintype dIn] [Fintype dOut] {n L : ℕ}

/-- Helper: the rows multiplied by a sum of numbers. -/
theorem scaleRows_add_left {T d : Type*} (α β : T → ℝ) (u : Matrix T d ℝ) :
    scaleRows (fun t => α t + β t) u = scaleRows α u + scaleRows β u :=
  funext fun t => add_smul (α t) (β t) (u t)

/-- Helper: the rows multiplied by multiples of numbers. -/
theorem scaleRows_smul_left {T d : Type*} (r : ℝ) (α : T → ℝ) (u : Matrix T d ℝ) :
    scaleRows (fun t => r * α t) u = r • scaleRows α u :=
  funext fun t => mul_smul r (α t) (u t)

namespace FirstOrder

variable {κ : Fin L → LayerSpec T d} (F : FirstOrder κ n)
  (S : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)

/-- The connections of a layer at first order: the gates and `A_k = S(Ω_k)`. -/
def connWith (k : Fin L) : Connections T n := ⟨F.a k, fun t => S (F.Ω k t), F.b k⟩

/-- **The first-order change `Δ_ℓ` of the hidden states:** `Δ_ℓ = A_ℓ Δ_{ℓ-1} + b_ℓ o_ℓ`,
`Δ_0 = 0`. -/
def state : Fin (L + 1) → Fin n → Matrix T d ℝ :=
  Fin.induction 0 fun k Δ => (F.connWith S k).step Δ (F.o k)

omit [Fintype T] [Fintype d] in
@[simp] theorem state_zero : F.state S 0 = 0 := rfl

omit [Fintype T] [Fintype d] in
/-- The recursion of `Δ_ℓ`. -/
theorem state_succ (k : Fin L) :
    F.state S k.succ = (F.connWith S k).step (F.state S k.castSucc) (F.o k) := by
  simp only [state, Fin.induction_succ]

/-- **The change `Ȧ_k` of the mixing matrix.** -/
noncomputable def mixMove (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d) (k : Fin L)
    (t : T) : Matrix (Fin n) (Fin n) ℝ :=
  fderiv ℝ S (F.Ω k t) (Matrix.of fun r m =>
    gateDir (εg k) u (F.state S k.castSucc) (ζ k).2.2.1 (fun e => (ζ k).2.2.2.1 e.1 e.2) t (r, m))

/-- **The change `ȧ_k` of the read gates.** -/
noncomputable def readMove (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d) (k : Fin L)
    (t : T) (i : Fin n) : ℝ :=
  F.a k t i * (1 - F.a k t i)
    * gateDir (εg k) u (F.state S k.castSucc) (ζ k).1.1 (ζ k).1.2.1 t i

/-- **The change `ḃ_k` of the write gates.** -/
noncomputable def writeMove (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d) (k : Fin L)
    (t : T) (i : Fin n) : ℝ :=
  F.b k t i * (1 - F.b k t i / 2)
    * gateDir (εg k) u (F.state S k.castSucc) (ζ k).2.1.1 (ζ k).2.1.2.1 t i

/-- **The change `ȯ_k = 𝓛̇_k(v_k) + D𝓛_k(v_k)[DN(ā_k u)[ǡ_k u]]` of the output of the layer `k`,**
for a direction `(ẇ, ζ)` at the weights of the layers and at the connection parameters. -/
noncomputable def outMove (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ)
    (η : LayerWts κ × (Fin L → GateIn n d)) (k : Fin L) : Matrix T d ℝ :=
  F.P k (η.1 k) + F.V k (fderiv ℝ (χ k.castSucc).map (scaleRows (fun t => ∑ i, F.a k t i) u)
    (scaleRows (fun t => ∑ i, F.readMove S εg u η.2 k t i) u))

/-- **The change `Γ_ℓ` of the hidden states,** without the part `𝟏 x Ė` that comes from the
embedding: `Γ_ℓ = A_ℓ Γ_{ℓ-1} + Ȧ_ℓ Δ_{ℓ-1} + b_ℓ ȯ_ℓ + ḃ_ℓ o_ℓ`, `Γ_0 = 0`. -/
noncomputable def stateMove (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ)
    (η : LayerWts κ × (Fin L → GateIn n d)) : Fin (L + 1) → Fin n → Matrix T d ℝ :=
  Fin.induction 0 fun k Γ i => Matrix.of fun t j =>
    ∑ m, S (F.Ω k t) i m * Γ m t j + ∑ m, F.mixMove S εg u η.2 k t i m * F.state S k.castSucc m t j
      + F.b k t i * F.outMove S χ εg u η k t j + F.writeMove S εg u η.2 k t i * F.o k t j

omit [Fintype T] in
@[simp] theorem stateMove_zero (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ)
    (η : LayerWts κ × (Fin L → GateIn n d)) : F.stateMove S χ εg u η 0 = 0 := rfl

omit [Fintype T] in
/-- The recursion of `Γ_ℓ`. -/
theorem stateMove_succ (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ)
    (η : LayerWts κ × (Fin L → GateIn n d)) (k : Fin L) :
    F.stateMove S χ εg u η k.succ = fun i => Matrix.of fun t j =>
      ∑ m, S (F.Ω k t) i m * F.stateMove S χ εg u η k.castSucc m t j
        + ∑ m, F.mixMove S εg u η.2 k t i m * F.state S k.castSucc m t j
        + F.b k t i * F.outMove S χ εg u η k t j + F.writeMove S εg u η.2 k t i * F.o k t j := by
  simp only [stateMove, Fin.induction_succ]

/-! ### The changes are linear in the direction -/

omit [Fintype T] in
/-- `Ȧ_k` is additive in the direction. -/
theorem mixMove_add (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ ζ' : Fin L → GateIn n d) (k : Fin L)
    (t : T) : F.mixMove S εg u (ζ + ζ') k t = F.mixMove S εg u ζ k t + F.mixMove S εg u ζ' k t := by
  rw [mixMove, mixMove, mixMove, ← map_add]
  refine congrArg _ (Matrix.ext fun r m => ?_)
  exact congrFun (congrFun (gateDir_add (εg k) u (F.state S k.castSucc) (ζ k).2.2.1 (ζ' k).2.2.1
    (fun e => (ζ k).2.2.2.1 e.1 e.2) (fun e => (ζ' k).2.2.2.1 e.1 e.2)) t) (r, m)

omit [Fintype T] in
/-- `Ȧ_k` is homogeneous in the direction. -/
theorem mixMove_smul (r : ℝ) (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d)
    (k : Fin L) (t : T) : F.mixMove S εg u (r • ζ) k t = r • F.mixMove S εg u ζ k t := by
  rw [mixMove, mixMove, ← map_smul]
  refine congrArg _ (Matrix.ext fun i m => ?_)
  exact congrFun (congrFun (gateDir_smul r (εg k) u (F.state S k.castSucc) (ζ k).2.2.1
    (fun e => (ζ k).2.2.2.1 e.1 e.2)) t) (i, m)

omit [Fintype T] in
/-- `ȧ_k` is additive in the direction. -/
theorem readMove_add (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ ζ' : Fin L → GateIn n d) (k : Fin L)
    (t : T) (i : Fin n) :
    F.readMove S εg u (ζ + ζ') k t i = F.readMove S εg u ζ k t i + F.readMove S εg u ζ' k t i := by
  rw [readMove, readMove, readMove, ← mul_add]
  exact congrArg _ (congrFun (congrFun (gateDir_add (εg k) u (F.state S k.castSucc) (ζ k).1.1
    (ζ' k).1.1 (ζ k).1.2.1 (ζ' k).1.2.1) t) i)

omit [Fintype T] in
/-- `ȧ_k` is homogeneous in the direction. -/
theorem readMove_smul (r : ℝ) (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d)
    (k : Fin L) (t : T) (i : Fin n) :
    F.readMove S εg u (r • ζ) k t i = r * F.readMove S εg u ζ k t i := by
  rw [readMove, readMove, mul_left_comm]
  exact congrArg _ (congrFun (congrFun (gateDir_smul r (εg k) u (F.state S k.castSucc) (ζ k).1.1
    (ζ k).1.2.1) t) i)

omit [Fintype T] in
/-- `ḃ_k` is additive in the direction. -/
theorem writeMove_add (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ ζ' : Fin L → GateIn n d) (k : Fin L)
    (t : T) (i : Fin n) : F.writeMove S εg u (ζ + ζ') k t i
      = F.writeMove S εg u ζ k t i + F.writeMove S εg u ζ' k t i := by
  rw [writeMove, writeMove, writeMove, ← mul_add]
  exact congrArg _ (congrFun (congrFun (gateDir_add (εg k) u (F.state S k.castSucc) (ζ k).2.1.1
    (ζ' k).2.1.1 (ζ k).2.1.2.1 (ζ' k).2.1.2.1) t) i)

omit [Fintype T] in
/-- `ḃ_k` is homogeneous in the direction. -/
theorem writeMove_smul (r : ℝ) (εg : Fin L → ℝ) (u : Matrix T d ℝ) (ζ : Fin L → GateIn n d)
    (k : Fin L) (t : T) (i : Fin n) :
    F.writeMove S εg u (r • ζ) k t i = r * F.writeMove S εg u ζ k t i := by
  rw [writeMove, writeMove, mul_left_comm]
  exact congrArg _ (congrFun (congrFun (gateDir_smul r (εg k) u (F.state S k.castSucc) (ζ k).2.1.1
    (ζ k).2.1.2.1) t) i)

omit [Fintype T] in
/-- `ȯ_k` is additive in the direction. -/
theorem outMove_add (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ)
    (η η' : LayerWts κ × (Fin L → GateIn n d)) (k : Fin L) :
    F.outMove S χ εg u (η + η') k = F.outMove S χ εg u η k + F.outMove S χ εg u η' k := by
  simp only [outMove, Prod.fst_add, Prod.snd_add, Pi.add_apply, readMove_add,
    Finset.sum_add_distrib, scaleRows_add_left, map_add]
  abel

omit [Fintype T] in
/-- `ȯ_k` is homogeneous in the direction. -/
theorem outMove_smul (r : ℝ) (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ)
    (η : LayerWts κ × (Fin L → GateIn n d)) (k : Fin L) :
    F.outMove S χ εg u (r • η) k = r • F.outMove S χ εg u η k := by
  simp only [outMove, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, readMove_smul,
    ← Finset.mul_sum, scaleRows_smul_left, map_smul, smul_add]

omit [Fintype T] in
/-- `Γ_ℓ` is additive in the direction. -/
theorem stateMove_add (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ)
    (η η' : LayerWts κ × (Fin L → GateIn n d)) (ℓ : Fin (L + 1)) :
    F.stateMove S χ εg u (η + η') ℓ = F.stateMove S χ εg u η ℓ + F.stateMove S χ εg u η' ℓ := by
  induction ℓ using Fin.induction with
  | zero => simp only [stateMove_zero, add_zero]
  | succ k ih =>
    funext i
    ext t j
    simp only [stateMove_succ, ih, outMove_add, Prod.snd_add, mixMove_add, writeMove_add,
      Pi.add_apply, Matrix.add_apply, of_apply, mul_add, add_mul, Finset.sum_add_distrib]
    ring

omit [Fintype T] in
/-- `Γ_ℓ` is homogeneous in the direction. -/
theorem stateMove_smul (r : ℝ) (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ)
    (η : LayerWts κ × (Fin L → GateIn n d)) (ℓ : Fin (L + 1)) :
    F.stateMove S χ εg u (r • η) ℓ = r • F.stateMove S χ εg u η ℓ := by
  induction ℓ using Fin.induction with
  | zero => simp only [stateMove_zero, smul_zero]
  | succ k ih =>
    funext i
    ext t j
    simp only [stateMove_succ, ih, outMove_smul, Prod.smul_snd, mixMove_smul, writeMove_smul,
      Pi.smul_apply, Matrix.smul_apply, of_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_assoc,
      mul_left_comm r]

/-- **The change `Γ_L` of the last hidden state,** linear in the direction `(ẇ, ζ)`. -/
noncomputable def lastMove (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ) :
    (LayerWts κ × (Fin L → GateIn n d)) →ₗ[ℝ] Fin n → Matrix T d ℝ where
  toFun η := F.stateMove S χ εg u η (Fin.last L)
  map_add' η η' := F.stateMove_add S χ εg u η η' _
  map_smul' r η := F.stateMove_smul S r χ εg u η _

omit [Fintype T] in
theorem lastMove_apply (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ)
    (η : LayerWts κ × (Fin L → GateIn n d)) :
    F.lastMove S χ εg u η = F.stateMove S χ εg u η (Fin.last L) := rfl

/-- **The change `𝟏^⊤ Γ_L` of the sum of the streams,** linear in the direction. -/
noncomputable def sumMove (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ) :
    (LayerWts κ × (Fin L → GateIn n d)) →ₗ[ℝ] Matrix T d ℝ :=
  (∑ i, LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Matrix T d ℝ) i) ∘ₗ F.lastMove S χ εg u

omit [Fintype T] in
theorem sumMove_apply (χ : HiddenNorm L) (εg : Fin L → ℝ) (u : Matrix T d ℝ)
    (η : LayerWts κ × (Fin L → GateIn n d)) :
    F.sumMove S χ εg u η = ∑ i, F.stateMove S χ εg u η (Fin.last L) i := by
  simp only [sumMove, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
    lastMove_apply]

/-- **The part `Λ(u)` of the change of `a_{L+1} h_L`** that comes from the layers and from the block
differences `ψ̇` of the gates at the end, where these gates are `c` and have `n` equal blocks
`φ̄ / n`:

  `Λ(u) = ∑_i c_i Γ_{L,(i)}
    + (∑_i c_i (1 - c_i) (ς(u)^{-1/2} vec(Δ_L) ψ̇ + DN(u)[𝟏^⊤ Γ_L / n] φ̄)_i) u`. -/
noncomputable def endMove (χ : HiddenNorm L) (εg : Fin L → ℝ) (εe : ℝ) (φ : Matrix d (Fin n) ℝ)
    (c : T → Fin n → ℝ) (u : Matrix T d ℝ) :
    ((LayerWts κ × (Fin L → GateIn n d)) × Matrix (Fin n × d) (Fin n) ℝ) →ₗ[ℝ] Matrix T d ℝ where
  toFun η := Matrix.of fun t j => ∑ i, c t i * F.lastMove S χ εg u η.1 i t j
    + (∑ i, c t i * (1 - c t i)
        * (rmsFactor εe u t * (stackRows (F.state S (Fin.last L)) * η.2) t i
          + (fderiv ℝ (Skips.rmsNorm εe) u ((n : ℝ)⁻¹ • F.sumMove S χ εg u η.1) * φ) t i)) * u t j
  map_add' η η' := by
    ext t j
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, Matrix.add_apply, of_apply,
      smul_add, Matrix.mul_add, Matrix.add_mul, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r η := by
    ext t j
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, Pi.smul_apply, Matrix.smul_apply, of_apply,
      Matrix.mul_smul, Matrix.smul_mul, smul_eq_mul, RingHom.id_apply]
    rw [mul_add, ← mul_assoc r, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => by ring)
      (congrArg (· * u t j) (Finset.sum_congr rfl fun i _ => by ring))

end FirstOrder

/-! ### The gates at the end -/

/-- The gates `c = σ(û φ̄)` at the end when all streams are `u`. -/
noncomputable def endRow (ε : ℝ) (φ : Matrix d (Fin n) ℝ) (u : Matrix T d ℝ) : T → Fin n → ℝ :=
  fun t i => Real.sigmoid ((Skips.rmsNorm ε u * φ) t i)

/-- **The limit of the derivative of the output with gates at the end,** where all streams are `u`,
the gates at the end are `c = σ(û φ̄)`, the sum of the streams moves by `p = x Ė` in every stream
and by `Λ`, and the gates along `(φ̄̇, β̇)`:

  `Dχ(c̄ u)[c̄ p + (∑_i c_i (1 - c_i) (û φ̄̇ + β̇ + DN(u)[p] φ̄)_i) u + Λ] D + χ(c̄ u) Ḋ`. -/
noncomputable def gateEndExpr (χ : Normalization) (εe : ℝ) (φ : Matrix d (Fin n) ℝ)
    (D : Matrix d dOut ℝ) (u p Λ : Matrix T d ℝ) (φd : Matrix d (Fin n) ℝ) (βd : Fin n → ℝ)
    (Dd : Matrix d dOut ℝ) : Matrix T dOut ℝ :=
  fderiv ℝ (χ.map : Matrix T d ℝ → Matrix T d ℝ) (scaleRows (fun t => ∑ i, endRow εe φ u t i) u)
      (Matrix.of fun t j => (∑ i, endRow εe φ u t i) * p t j
        + (∑ i, endRow εe φ u t i * (1 - endRow εe φ u t i)
            * ((Skips.rmsNorm εe u * φd) t i + βd i
              + (fderiv ℝ (Skips.rmsNorm εe) u p * φ) t i)) * u t j
        + Λ t j) * D
    + χ.map (scaleRows (fun t => ∑ i, endRow εe φ u t i) u) * Dd

end HyperLatent
