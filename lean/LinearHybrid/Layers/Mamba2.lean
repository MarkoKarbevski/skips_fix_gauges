import LinearHybrid.Layers.Core
import LinearHybrid.Layers.Convolution
import LinearHybrid.Memory.ChangeOfBasis

/-!
# The memory of Mamba-2

Paper, Appendix A: "*Mamba-2* computes `q_t = SiLU((κ^Q * v W_Q)_t + b^Q)`, in the same way `k_t` and
`u_t`, and

* `S_t = α_t S_{t-1} + Δ_t k_tᵀ u_t`, `o_t = q_t S_t + δ u_t`,
* `Δ_t = softplus(v_t w^Δ + b)`, `α_t = e^{-a Δ_t}`.

[…] The heads form groups. A group shares its queries and keys."

The core ends with the outputs `o_t`. The output gates, the normalization of a group and the gains are
added in `LinearHybrid/Layers/Core.lean` (`gatedNorm`).

* `mamba2Core_analytic`, `mamba2Core_fixed`: it is analytic, and it has the maps (i) of Proposition 2.
* `mamba2Core_rigid`: nothing else, the part "Mamba-2" of the proof of Lemma 7.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

variable {n c : ℕ} {G H K V : Type} [Fintype G] [Fintype H] [Fintype K] [Fintype V] [DecidableEq G]
  [DecidableEq H] [DecidableEq K] [DecidableEq V]

/-- The parameters of the memory of Mamba-2 that do not act on the input: the taps, the biases of the
queries, keys and values, and for every head the bias `b` of `Δ` and the numbers `a` and `δ`. -/
abbrev Mamba2Params (c : ℕ) (G H K V : Type) : Type :=
  Matrix (Fin c) (Chan G H K V) ℝ × (Chan G H K V → ℝ) × (H → ℝ) × (H → ℝ) × (H → ℝ)

/-- **The memory of Mamba-2** (see the header). The columns that act on the input are those of the
queries, keys and values, and one column `w^Δ` for every head. The other parameters `e` are
`(κ, (b^Q, b^K, b^V), b, a, δ)`. -/
noncomputable def mamba2Core (n c : ℕ) (K V : Type) [Fintype K] [Fintype V] [DecidableEq K]
    [DecidableEq V] (grp : H → G) : Core (Fin n) (H × V) where
  C := Chan G H K V ⊕ H
  E := Mamba2Params c G H K V
  p Z e := Matrix.of fun t hj =>
    -- the arguments of the SiLU functions, after the convolutions and with the biases
    let z : Matrix (Fin n) (Chan G H K V) ℝ := Matrix.of fun s ch =>
      conv e.1 (Matrix.of fun s ch => Z s (.inl ch)) s ch + e.2.1 ch
    let q : Fin n → K → ℝ := fun s l => Skips.silu (z s (.q (grp hj.1) l))
    let k : Fin n → K → ℝ := fun s l => Skips.silu (z s (.k (grp hj.1) l))
    let u : Fin n → V → ℝ := fun s j => Skips.silu (z s (.v hj.1 j))
    let Δ : Fin n → ℝ := fun s => softplus (Z s (.inr hj.1) + e.2.2.1 hj.1)
    let α : Fin n → ℝ := fun s => Real.exp (-(e.2.2.2.1 hj.1 * Δ s))
    readout (fun s => α s • (1 : Matrix K K ℝ)) Δ q k u t hj.2 + e.2.2.2.2 hj.1 * u t hj.2

variable {grp : H → G}

/-- The memory is analytic in the products `v W` and in the other parameters. -/
theorem mamba2Core_analytic : (mamba2Core n c K V grp).Analytic := by
  sorry

variable {d : Type} [Fintype d]

/-- **The symmetries of the memory:** for every channel the column against its taps, the maps (i) of
Proposition 2. -/
theorem mamba2Core_fixed [Nonempty d] (hc : 0 < c) :
    (mamba2Core n c K V grp).Fixed d (Fintype.card (Chan G H K V)) := by
  sorry

/-- **The memory has no other symmetries:** at some weights the pairs with `ȯ_tj = ϑ_tj o_tj` form a
space of dimension at most `n_c`. -/
theorem mamba2Core_rigid [Nonempty K] [Nonempty V] (hd : 2 ≤ Fintype.card d) (hc : 0 < c)
    (hcn : c ≤ n) (hn : 2 ≤ n) (hgrp : Function.Surjective grp) :
    (mamba2Core n c K V grp).Rigid d (Fintype.card (Chan G H K V)) := by
  sorry

end LinearHybrid
