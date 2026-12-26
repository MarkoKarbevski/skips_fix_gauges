import LinearHybrid.Layers.Core
import LinearHybrid.Layers.SoftmaxHead

/-!
# The memory of Mamba-3: definitions

Paper, Appendix A: "*Mamba-3* computes `q_t = γ^Q ⊙ N(v_t W_Q) + b^Q`, `k_t = γ^K ⊙ N(v_t W_K) +
b^K` and `u_t = v_t W_V`, where all heads share `W_Q`, `W_K`, `γ^Q` and `γ^K`, and

* `S_t = α_t 𝓡_t (S_{t-1} + (1 - η_t) Δ_t k_{t-1}ᵀ u_{t-1}) + η_t Δ_t k_tᵀ u_t`,
  `o_t = q_t S_t + δ u_t`,
* `Δ_t = softplus(v_t w^Δ + b)`, `α_t = exp(-softplus(v_t w^a) Δ_t)`, `η_t = σ(v_t w^η)`.

The rotation `𝓡_t` turns pair `m` of the first `d_R` channels by the angle `Δ_t v_t w^θ_m`, with
columns `w^θ_m` that all heads share."

* `Mamba3Col`, `Mamba3Params`, `mamba3Core`: the memory, before the output normalization and the
  output gates.
* `val_oneRow`, `val_second`: its outputs at an input with one row that is not zero, and at the
  second token, equation (10) of the paper.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

/-- **The columns of Mamba-3 that act on the input:** those of `W_Q` and `W_K`, which all heads
share, those of `W_V` for every head, the columns `w^Δ`, `w^a` and `w^η` of every head, and the
columns `w^θ_m`, which all heads share. -/
inductive Mamba3Col (H R U V : Type)
  | q (l : RotChan R U)
  | k (l : RotChan R U)
  | v (h : H) (j : V)
  | step (h : H)
  | decay (h : H)
  | mix (h : H)
  | angle (m : R)
  deriving DecidableEq, Fintype

variable {n : ℕ} {H R U V : Type} [Fintype H] [Fintype R] [Fintype U] [Fintype V] [DecidableEq H]
  [DecidableEq R] [DecidableEq U] [DecidableEq V]

/-- The parameters of the memory of Mamba-3 that do not act on the input:
`(γ^Q, γ^K, b^Q, b^K, b, δ)`, with gains that all heads share and biases for every head. -/
abbrev Mamba3Params (H R U : Type) : Type :=
  (RotChan R U → ℝ) × (RotChan R U → ℝ) × (H → RotChan R U → ℝ) × (H → RotChan R U → ℝ) ×
    (H → ℝ) × (H → ℝ)

/-- What the token before `t` contributes in Mamba-3: `k_{t-1}ᵀ u_{t-1}`, and `0` at the first
token. -/
def previousWrite {K V : Type*} (k : Fin n → K → ℝ) (u : Fin n → V → ℝ) (t : Fin n) :
    Matrix K V ℝ :=
  if (t : ℕ) = 0 then 0 else
    vecMulVec (k ⟨t - 1, (Nat.sub_le _ _).trans_lt t.2⟩) (u ⟨t - 1, (Nat.sub_le _ _).trans_lt t.2⟩)

/-- **The memory of Mamba-3** (see the header). `εq` and `εk` are the constants of the
normalizations of the queries and keys. -/
noncomputable def mamba3Core (n : ℕ) (H R U V : Type) [Fintype H] [Fintype R] [Fintype U] [Fintype V]
    [DecidableEq H] [DecidableEq R] [DecidableEq U] [DecidableEq V] (εq εk : ℝ) :
    Core (Fin n) (H × V) where
  C := Mamba3Col H R U V
  E := Mamba3Params H R U
  p Z e := Matrix.of fun t hj =>
    let q : Fin n → RotChan R U → ℝ := fun s l =>
      e.1 l * Skips.rmsRow εq (fun l => Z s (.q l)) l + e.2.2.1 hj.1 l
    let k : Fin n → RotChan R U → ℝ := fun s l =>
      e.2.1 l * Skips.rmsRow εk (fun l => Z s (.k l)) l + e.2.2.2.1 hj.1 l
    let u : Fin n → V → ℝ := fun s j => Z s (.v hj.1 j)
    let Δ : Fin n → ℝ := fun s => softplus (Z s (.step hj.1) + e.2.2.2.2.1 hj.1)
    let α : Fin n → ℝ := fun s => Real.exp (-(softplus (Z s (.decay hj.1)) * Δ s))
    let η : Fin n → ℝ := fun s => Real.sigmoid (Z s (.mix hj.1))
    let A : Fin n → Matrix (RotChan R U) (RotChan R U) ℝ := fun s =>
      α s • rot fun m => Δ s * Z s (.angle m)
    let B : Fin n → Matrix (RotChan R U) V ℝ := fun s =>
      ((1 - η s) * Δ s) • (A s * previousWrite k u s) + (η s * Δ s) • vecMulVec (k s) (u s)
    (q t ᵥ* memory A B (t + 1)) hj.2 + e.2.2.2.2.2 hj.1 * u t hj.2

/-! ### The numbers of one token

They are functions of the row `z` of the products `x W` of the token's row `x` with all columns, and
of the other parameters `e`. -/

namespace Mamba3Head

variable (εq εk : ℝ) (z z₀ : Mamba3Col H R U V → ℝ) (e : Mamba3Params H R U) (h : H)

/-- The queries `γ^Q ⊙ N(x W_Q) + b^Q`. -/
noncomputable def queries : RotChan R U → ℝ := fun l =>
  e.1 l * Skips.rmsRow εq (fun l => z (.q l)) l + e.2.2.1 h l

/-- The keys `γ^K ⊙ N(x W_K) + b^K`. -/
noncomputable def keys : RotChan R U → ℝ := fun l =>
  e.2.1 l * Skips.rmsRow εk (fun l => z (.k l)) l + e.2.2.2.1 h l

/-- The number `Δ = softplus(x w^Δ + b)`. -/
noncomputable def stepSize : ℝ := softplus (z (.step h) + e.2.2.2.2.1 h)

/-- The write gate `η = σ(x w^η)`. -/
noncomputable def mixing : ℝ := Real.sigmoid (z (.mix h))

/-- The forget gate `α = exp(-softplus(x w^a) Δ)`. -/
noncomputable def forget : ℝ := Real.exp (-(softplus (z (.decay h)) * stepSize z e h))

/-- What a token reads of its own value: `η Δ q kᵀ + δ`. -/
noncomputable def ownWeight : ℝ :=
  mixing z h * stepSize z e h * (queries εq z e h ⬝ᵥ keys εk z e h) + e.2.2.2.2.2 h

/-- What the second token, with the row `z`, reads of the value of the first, with the row `z₀`. -/
noncomputable def firstWeight : ℝ :=
  forget z e h * (mixing z₀ h * stepSize z₀ e h + (1 - mixing z h) * stepSize z e h)
    * ((queries εq z e h ᵥ* rot (stepSize z e h • fun m => z (.angle m))) ⬝ᵥ keys εk z₀ e h)

end Mamba3Head

open Mamba3Head

variable {εq εk : ℝ} {d : Type} [Fintype d]

/-- **The outputs of a token before which all rows are zero:** `o_t = (η Δ q kᵀ + δ) x W_V`. -/
theorem val_oneRow (θ : (mamba3Core n H R U V εq εk).Wt d) {v : Matrix (Fin n) d ℝ} {t : Fin n}
    (hv : ∀ s < t, v s = 0) (h : H) (j : V) : (mamba3Core n H R U V εq εk).val θ v t (h, j)
      = ownWeight εq εk (v t ᵥ* θ.1) θ.2 h * (v t ᵥ* θ.1) (.v h j) := by
  have hu : ∀ s < t, (fun j => (v * θ.1) s (.v h j)) = 0 := by
    intro s hs
    funext j
    show (v s ᵥ* θ.1) (.v h j) = 0
    rw [hv s hs, zero_vecMul]
    rfl
  -- the memory after token `t` is what it wrote itself
  have hprev : ∀ s ≤ t, previousWrite (fun s l => keys εk ((v * θ.1) s) θ.2 h l)
      (fun s j => (v * θ.1) s (.v h j)) s = 0 := by
    intro s hs
    unfold previousWrite
    split_ifs with h0
    · rfl
    · have h1 : (⟨s - 1, (Nat.sub_le _ _).trans_lt s.2⟩ : Fin n) < t := by
        refine lt_of_lt_of_le ?_ hs
        exact Fin.lt_def.2 (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos)
      exact (congrArg (vecMulVec _) (hu _ h1)).trans (vecMulVec_zero _)
  show (_ ᵥ* memory _ _ (t + 1)) j + _ = _
  rw [memory_succ_of_first _ _ t fun s hs => by
    have h1 := hprev s hs.le
    have h2 := hu s hs
    show _ • (_ * previousWrite (fun s l => keys εk ((v * θ.1) s) θ.2 h l)
      (fun s j => (v * θ.1) s (.v h j)) s) + _ • vecMulVec _ (fun j => (v * θ.1) s (.v h j)) = 0
    rw [h1, h2, vecMulVec_zero, Matrix.mul_zero, smul_zero, smul_zero, add_zero]]
  have h1 := hprev t le_rfl
  show (_ ᵥ* (_ • (_ * previousWrite (fun s l => keys εk ((v * θ.1) s) θ.2 h l)
      (fun s j => (v * θ.1) s (.v h j)) t) + _ • vecMulVec _ _)) j + _ = _
  rw [h1, Matrix.mul_zero, smul_zero, zero_add, Matrix.vecMul_smul, Matrix.vecMul_vecMulVec]
  show mixing (v t ᵥ* θ.1) h * stepSize (v t ᵥ* θ.1) θ.2 h
      * ((queries εq (v t ᵥ* θ.1) θ.2 h ⬝ᵥ keys εk (v t ᵥ* θ.1) θ.2 h) * (v t ᵥ* θ.1) (.v h j))
    + θ.2.2.2.2.2.2 h * (v t ᵥ* θ.1) (.v h j) = _
  unfold ownWeight
  ring

/-- **The outputs of the second token:** it reads its own value and that of the first token,
equation (10) of the paper. -/
theorem val_second (hn : 2 ≤ n) (θ : (mamba3Core n H R U V εq εk).Wt d) (v : Matrix (Fin n) d ℝ)
    (h : H) (j : V) : (mamba3Core n H R U V εq εk).val θ v ⟨1, hn⟩ (h, j)
      = firstWeight εq εk (v ⟨1, hn⟩ ᵥ* θ.1) (v ⟨0, zero_lt_two.trans_le hn⟩ ᵥ* θ.1) θ.2 h
          * (v ⟨0, zero_lt_two.trans_le hn⟩ ᵥ* θ.1) (.v h j)
        + ownWeight εq εk (v ⟨1, hn⟩ ᵥ* θ.1) θ.2 h * (v ⟨1, hn⟩ ᵥ* θ.1) (.v h j) := by
  set t₀ : Fin n := ⟨0, zero_lt_two.trans_le hn⟩ with ht₀
  set t₁ : Fin n := ⟨1, hn⟩ with ht₁
  -- the numbers of the two tokens
  let q : Fin n → RotChan R U → ℝ := fun s => queries εq ((v * θ.1) s) θ.2 h
  let k : Fin n → RotChan R U → ℝ := fun s => keys εk ((v * θ.1) s) θ.2 h
  let u : Fin n → V → ℝ := fun s j => (v * θ.1) s (.v h j)
  let Δ : Fin n → ℝ := fun s => stepSize ((v * θ.1) s) θ.2 h
  let α : Fin n → ℝ := fun s => forget ((v * θ.1) s) θ.2 h
  let η : Fin n → ℝ := fun s => mixing ((v * θ.1) s) h
  let A : Fin n → Matrix (RotChan R U) (RotChan R U) ℝ := fun s =>
    α s • rot fun m => Δ s * (v * θ.1) s (.angle m)
  let B : Fin n → Matrix (RotChan R U) V ℝ := fun s =>
    ((1 - η s) * Δ s) • (A s * previousWrite k u s) + (η s * Δ s) • vecMulVec (k s) (u s)
  -- the memory after the first token, and after the second
  have h0 : memory A B 1 = (η t₀ * Δ t₀) • vecMulVec (k t₀) (u t₀) := by
    have h1 : memory A B ((t₀ : ℕ) + 1) = B t₀ :=
      memory_succ_of_first A B t₀ fun s hs => absurd hs (Nat.not_lt_zero _)
    have h2 : previousWrite k u t₀ = 0 := ite_eq_left rfl
    refine h1.trans ?_
    show ((1 - η t₀) * Δ t₀) • (A t₀ * previousWrite k u t₀) + _ = _
    rw [h2, Matrix.mul_zero, smul_zero, zero_add]
  have h1 : memory A B 2 = A t₁ * ((η t₀ * Δ t₀) • vecMulVec (k t₀) (u t₀))
      + (((1 - η t₁) * Δ t₁) • (A t₁ * vecMulVec (k t₀) (u t₀))
        + (η t₁ * Δ t₁) • vecMulVec (k t₁) (u t₁)) := by
    have h2 : memory A B ((t₁ : ℕ) + 1) = A t₁ * memory A B t₁ + B t₁ := memory_succ A B t₁
    have h3 : previousWrite k u t₁ = vecMulVec (k t₀) (u t₀) := ite_eq_right one_ne_zero
    refine h2.trans ?_
    show A t₁ * memory A B 1 + (((1 - η t₁) * Δ t₁) • (A t₁ * previousWrite k u t₁) + _) = _
    rw [h0, h3]
  show (q t₁ ᵥ* memory A B 2) j + θ.2.2.2.2.2.2 h * u t₁ j = _
  rw [h1]
  simp only [Matrix.vecMul_add, Matrix.mul_smul, Matrix.vecMul_smul, Matrix.mul_vecMulVec,
    Matrix.vecMul_vecMulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h4 : q t₁ ⬝ᵥ A t₁ *ᵥ k t₀
      = α t₁ * ((q t₁ ᵥ* rot (Δ t₁ • fun m => (v * θ.1) t₁ (.angle m))) ⬝ᵥ k t₀) := by
    show q t₁ ⬝ᵥ ((α t₁ • rot (Δ t₁ • fun m => (v * θ.1) t₁ (.angle m))) *ᵥ k t₀) = _
    rw [Matrix.smul_mulVec, dotProduct_smul, dotProduct_mulVec, smul_eq_mul]
  rw [h4]
  show _ = α t₁ * (η t₀ * Δ t₀ + (1 - η t₁) * Δ t₁)
      * ((q t₁ ᵥ* rot (Δ t₁ • fun m => (v * θ.1) t₁ (.angle m))) ⬝ᵥ k t₀) * u t₀ j
    + (η t₁ * Δ t₁ * (q t₁ ⬝ᵥ k t₁) + θ.2.2.2.2.2.2 h) * u t₁ j
  ring

end LinearHybrid
