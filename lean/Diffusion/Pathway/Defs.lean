import SkipsLean.OneBlock.UnitsSwiGLU

/-!
# The timestep pathway

Paper, Section 4.2: "Let `τ(t)` be the row of the cosines and sines of `t` at different positive
frequencies, and `ψ(z) = z/(1 + e^{-z})` the SiLU activation. With matrices `A`, `B` and `M` and
rows `a`, `b` and `m`, the modulation is

  `φ(t) M + m ∈ ℝ^{1×K}`,   `φ(t) = ψ(ψ(τ(t) A + a) B + b) ∈ ℝ^{1×d_c}`.   (12)"

and Appendix B.4: "Let `0 < ω_1 < ⋯ < ω_R` be the frequencies in `τ(t) = (cos ω_1 t, …, cos ω_R t,
sin ω_1 t, …, sin ω_R t)`. We write `z = τ(t) A + a` and `e = ψ(z) B + b` for the arguments of the
two activations in (12), so `φ = ψ(e)`. Without biases, `a` and `b` are zero and do not move."

* `timeEmb ω t`: the row `τ(t)`; the frequencies are `ω i`, `i ∈ ι`.
* `PathWts`: the weights `(A, a)` and `(B, b)`; `noBias`: weights without biases.
* `pathIn`, `pathMid`: the arguments `z` and `e`; `pathway`: `φ(t)`.
* `pathwayDir`: the derivative of `φ(t)` along a direction of the weights, `hasFDerivAt_pathway`.
-/

namespace Diffusion

open Matrix
open Skips (silu siluDeriv)

variable {ι m c : Type*} [Fintype ι] [Fintype m] [Fintype c]

/-- **The time embedding** `τ(t)`: the cosines and the sines of `t` at the frequencies `ω i`. -/
noncomputable def timeEmb (ω : ι → ℝ) (t : ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i => Real.cos (ω i * t)) fun i => Real.sin (ω i * t)

/-- **The weights of the pathway:** `((A, a), (B, b))`, with `m` hidden numbers and `c` outputs. -/
abbrev PathWts (ι m c : Type*) : Type _ :=
  (Matrix (ι ⊕ ι) m ℝ × (m → ℝ)) × (Matrix m c ℝ × (c → ℝ))

/-- The argument `z = τ(t) A + a` of the first activation. -/
noncomputable def pathIn (ω : ι → ℝ) (q : PathWts ι m c) (t : ℝ) : m → ℝ :=
  timeEmb ω t ᵥ* q.1.1 + q.1.2

/-- The argument `e = ψ(z) B + b` of the second activation. -/
noncomputable def pathMid (ω : ι → ℝ) (q : PathWts ι m c) (t : ℝ) : c → ℝ :=
  (fun j => silu (pathIn ω q t j)) ᵥ* q.2.1 + q.2.2

/-- **The pathway, equation (12):** `φ(t) = ψ(ψ(τ(t) A + a) B + b)`. -/
noncomputable def pathway (ω : ι → ℝ) (q : PathWts ι m c) (t : ℝ) : c → ℝ :=
  fun k => silu (pathMid ω q t k)

/-- **The derivative of the pathway** along the direction `η = ((Ȧ, ȧ), (Ḃ, ḃ))`: with
`ż = τ(t) Ȧ + ȧ`, `φ̇_k = ψ'(e_k) (∑_j (ψ'(z_j) ż_j B_jk + ψ(z_j) Ḃ_jk) + ḃ_k)`. -/
noncomputable def pathwayDir (ω : ι → ℝ) (q η : PathWts ι m c) (t : ℝ) : c → ℝ :=
  fun k => siluDeriv (pathMid ω q t k)
    * (∑ j, (siluDeriv (pathIn ω q t j) * pathIn ω η t j * q.2.1 j k
        + silu (pathIn ω q t j) * η.2.1 j k) + η.2.2 k)

end Diffusion
