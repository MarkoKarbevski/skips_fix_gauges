import LinearHybrid.Layers.Core
import LinearHybrid.Layers.Gains
import LinearHybrid.Memory.Rotation

/-!
# The memory of Mamba-3

Paper, Appendix A: "*Mamba-3* computes `q_t = γ^Q ⊙ N(v_t W_Q) + b^Q`, `k_t = γ^K ⊙ N(v_t W_K) + b^K`
and `u_t = v_t W_V`, where all heads share `W_Q`, `W_K`, `γ^Q` and `γ^K`, and

* `S_t = α_t 𝓡_t (S_{t-1} + (1 - η_t) Δ_t k_{t-1}ᵀ u_{t-1}) + η_t Δ_t k_tᵀ u_t`,
  `o_t = q_t S_t + δ u_t`,
* `Δ_t = softplus(v_t w^Δ + b)`, `α_t = exp(-softplus(v_t w^a) Δ_t)`, `η_t = σ(v_t w^η)`.

The rotation `𝓡_t` turns pair `m` of the first `d_R` channels by the angle `Δ_t v_t w^θ_m`, with
columns `w^θ_m` that all heads share."

* `mamba3Core_analytic`: it is analytic.
* `mamba3Core_symmetric`, `mamba3Core_fixed`: the maps (iv) of Proposition 2, and without output
  normalization the rescalings (ii) of the columns of `W_V`.
* `mamba3Core_rigid`, `mamba3Core_normRigid`: nothing else, the part "Mamba-3" of the proof of
  Lemma 7.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

/-- **The columns of Mamba-3 that act on the input:** those of `W_Q` and `W_K`, which all heads share,
those of `W_V` for every head, the columns `w^Δ`, `w^a` and `w^η` of every head, and the columns
`w^θ_m`, which all heads share. -/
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

/-- **The memory of Mamba-3** (see the header). `εq` and `εk` are the constants of the normalizations of
the queries and keys. -/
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

variable {εq εk : ℝ}

/-- The memory is analytic in the products `v W` and in the other parameters. -/
theorem mamba3Core_analytic (hq : 0 < εq) (hk : 0 < εk) :
    (mamba3Core n H R U V εq εk).Analytic := by
  sorry

variable {d : Type} [Fintype d]

/-- **The symmetries of the memory without output normalization:** the rescalings (ii) of the columns
of `W_V` and the maps (iv) of Proposition 2, with one number for every rotated pair and every other
channel, and one more. -/
theorem mamba3Core_symmetric [Nonempty d] [Nonempty H] (hq : 0 < εq) (hk : 0 < εk) :
    (mamba3Core n H R U V εq εk).Symmetric d (Fintype.card H * Fintype.card V
      + (Fintype.card R + Fintype.card U) + 1) := by
  sorry

/-- The maps (iv) of Proposition 2 do not move the outputs. -/
theorem mamba3Core_fixed [Nonempty d] [Nonempty H] (hq : 0 < εq) (hk : 0 < εk) :
    (mamba3Core n H R U V εq εk).Fixed d (Fintype.card R + Fintype.card U + 1) := by
  sorry

/-- **The memory has no other symmetries,** without output normalization. -/
theorem mamba3Core_rigid [Nonempty H] [Nonempty (RotChan R U)] [Nonempty V] (hn : 2 ≤ n)
    (hd : 2 * Fintype.card R + Fintype.card U + Fintype.card R ≤ Fintype.card d)
    (hq : 0 < εq) (hk : 0 < εk) :
    (mamba3Core n H R U V εq εk).Rigid d (Fintype.card H * Fintype.card V
      + (Fintype.card R + Fintype.card U) + 1) := by
  sorry

/-- **The memory has no other symmetries,** in the form that an output normalization needs. -/
theorem mamba3Core_normRigid [Nonempty H] [Nonempty (RotChan R U)] [Nonempty V] (hn : 2 ≤ n)
    (hd : 2 * Fintype.card R + Fintype.card U + Fintype.card R ≤ Fintype.card d)
    (hdv : Fintype.card V ≤ Fintype.card d) (hq : 0 < εq) (hk : 0 < εk) :
    (mamba3Core n H R U V εq εk).NormRigid d Prod.fst
      (Fintype.card R + Fintype.card U + 1) := by
  sorry

end LinearHybrid
