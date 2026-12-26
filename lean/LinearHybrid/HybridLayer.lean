import LinearHybrid.Layers.Delta
import LinearHybrid.Layers.Mamba2
import LinearHybrid.Layers.Mamba3
import LinearHybrid.Layers.Modules
import LinearHybrid.Layers.OutputNorm
import LinearHybrid.Layers.Softmax
import LinearHybrid.Layers.Attention

/-!
# The layers of Theorems 3 and 4, with their widths

Paper, Theorem 3: "Let the layers of a residual network be Gated DeltaNet, Kimi Delta Attention,
Mamba-2, Mamba-3, softmax attention with or without an output gate, or MLP layers of one kind,
`tanh`, GELU, SwiGLU or GeGLU, in any number and order (Appendix A)."

* `HybridLayer`: these layers, with all widths as numbers.
* `HybridLayer.spec`: the layer as a map, `𝓛(v) = f(v) W_O`. The formulas of Appendix A are in
  `Layers/Delta.lean` (`deltaCore`), `Layers/Forget.lean`, `Layers/Mamba2.lean` (`mamba2Core`),
  `Layers/Mamba3Defs.lean` (`mamba3Core`) and `Layers/Softmax.lean` (`softmaxCore`); the output
  gates and output normalizations are in `Layers/Core.lean`.
* `HybridLayer.sym`: the *layer symmetries*, the last row of Table 1 and "Layer symmetries" in
  Appendix A.
* `HybridLayer.params`: the number of parameters.
* `HybridLayer.InScope`: the scope of Appendix A.
* `HybridLayer.Wide`: the additional hypothesis of Theorem 4 on the number of channels.
-/

namespace LinearHybrid

open Matrix HyperLatent
open scoped Matrix.Norms.Elementwise

/-- **The layers of Theorem 3,** with their widths. `H` is the number of heads, `c` the number of
taps of the convolutions, `dk` and `dv` are the widths of the queries and keys and of the values,
`r` is the rank of the products `W↓ W↑`. A rotation turns `p` pairs of channels and keeps `u`
channels, so `d_R = 2p` and `d_k = 2p + u`. The numbers `ε` are the constants of the normalizations:
`εq` of the queries, `εk` of the keys, `ε` of the outputs. Groups of heads are given by a map `grp`.
-/
inductive HybridLayer : Type
  /-- Gated DeltaNet. The heads of a group share their queries and keys; `a` is the function of the
  output gate, a SiLU or a sigmoid. -/
  | gatedDeltaNet (H G c dk dv : ℕ) (grp : Fin H → Fin G) (a : Act) (εq εk : Fin G → ℝ)
      (ε : Fin H → ℝ)
  /-- Kimi Delta Attention as in Kimi Linear, with products of rank `r` for the forget gates and for
  the output gates, and `d_k = d_v = d_h`. -/
  | kimiLinear (H c dh r : ℕ) (εq εk ε : Fin H → ℝ)
  /-- Kimi Delta Attention as in Kimi K3: one product of rank `r`, for the forget gates. -/
  | kimiK3 (H c dh r : ℕ) (εq εk ε : Fin H → ℝ)
  /-- Mamba-2. The heads of a group share their queries and keys, and the output normalization is
  over all channels of a group. -/
  | mamba2 (H G c dk dv : ℕ) (grp : Fin H → Fin G) (ε : Fin G → ℝ)
  /-- Mamba-3 without output normalization. -/
  | mamba3 (H p u dv : ℕ) (εq εk : ℝ)
  /-- Mamba-3 with output normalization. -/
  | mamba3Norm (H p u dv : ℕ) (εq εk : ℝ) (ε : Fin H → ℝ)
  /-- Softmax attention with an output gate. The heads of a group share their keys and values. `ϑ`
  are the angles of the rotary embeddings. -/
  | gatedSoftmax (H G p u dv : ℕ) (grp : Fin H → Fin G) (ϑ : Fin p → ℝ) (εq : Fin H → ℝ)
      (εk : Fin G → ℝ)
  /-- Softmax attention without an output gate, with rotary embeddings on `2p` of the `2p + u`
  channels of a head; without rotary embeddings for `p = 0`. -/
  | softmax (H p u : ℕ) (ϑ : Fin p → ℝ)
  /-- A `tanh` layer with `m` hidden units. -/
  | tanh (m : ℕ)
  /-- A GELU layer with `m` hidden units. -/
  | gelu (m : ℕ)
  /-- A SwiGLU layer with `m` hidden units. -/
  | swiglu (m : ℕ)
  /-- A GeGLU layer with `m` hidden units. -/
  | geglu (m : ℕ)

namespace HybridLayer

/-- **The layer as a map** on sequences of `T` tokens with hidden states of width `d`. -/
noncomputable def spec (T d : ℕ) : HybridLayer → LayerSpec (Fin T) (Fin d)
  | gatedDeltaNet H _ c dk dv grp a εq εk ε =>
      gated ((deltaCore T c (Fin dv) grp εq εk (Forget.perHead (Fin H) (Fin dk))).normed
        Prod.fst ε Prod.snd) (Gate.full (Fin H × Fin dv)) a
  | kimiLinear H c dh r εq εk ε =>
      gated ((deltaCore T c (Fin dh) id εq εk (Forget.perChannel r (Fin H) (Fin dh))).normed
        Prod.fst ε Prod.snd) (Gate.lowRank r (Fin H × Fin dh)) .sigmoid
  | kimiK3 H c dh r εq εk ε =>
      gated ((deltaCore T c (Fin dh) id εq εk (Forget.bounded r (Fin H) (Fin dh))).normed
        Prod.fst ε Prod.snd) (Gate.full (Fin H × Fin dh)) .sigmoid
  | mamba2 H _ c dk dv grp ε =>
      gatedNorm (mamba2Core T c (Fin dk) (Fin dv) grp) (Gate.full (Fin H × Fin dv)) .silu
        (fun hj => grp hj.1) ε
  | mamba3 H p u dv εq εk =>
      gated (mamba3Core T (Fin H) (Fin p) (Fin u) (Fin dv) εq εk) (Gate.full (Fin H × Fin dv)) .silu
  | mamba3Norm H p u dv εq εk ε =>
      gated ((mamba3Core T (Fin H) (Fin p) (Fin u) (Fin dv) εq εk).normed Prod.fst ε id)
        (Gate.full (Fin H × Fin dv)) .silu
  | gatedSoftmax H _ p u dv grp ϑ εq εk =>
      gated (softmaxCore T (Fin p) (Fin u) (Fin dv) grp ϑ εq εk) (Gate.full (Fin H × Fin dv))
        .sigmoid
  | softmax H p u ϑ => softmaxLayer T (Fin d) (Fin H) (Fin p) (Fin u) ϑ
  | tanh m => mlpLayer (Fin T) (Fin d) Real.tanh (Fin m)
  | gelu m => mlpLayer (Fin T) (Fin d) Skips.gelu (Fin m)
  | swiglu m => gatedLayer (Fin T) (Fin d) Skips.silu (Fin m)
  | geglu m => gatedLayer (Fin T) (Fin d) Skips.gelu (Fin m)

/-- **The number `n_c` of channels with a convolution,** the columns of `W_Q`, `W_K` and `W_V`. -/
def channels : HybridLayer → ℕ
  | gatedDeltaNet H G _ dk dv _ _ _ _ _ => 2 * (G * dk) + H * dv
  | kimiLinear H _ dh _ _ _ _ => 2 * (H * dh) + H * dh
  | kimiK3 H _ dh _ _ _ _ => 2 * (H * dh) + H * dh
  | mamba2 H G _ dk dv _ _ => 2 * (G * dk) + H * dv
  | _ => 0

/-- **The layer symmetries.** Table 1: `n_c + d_v` for Gated DeltaNet, `n_c + d_h + 2r²` or `n_c +
d_h + r² + H` (Kimi K3) for Kimi Delta Attention, `n_c + H d_v` for Mamba-2, `H d_v + d_k + 1 -
d_R/2` for Mamba-3. Appendix A: `G d_h + d_h - d_R/2` for softmax attention with an output gate,
`(d_h - d_R)² + d_R + d_h²` for every head without one, and one for a hidden unit of a SwiGLU or
GeGLU layer. -/
def sym : HybridLayer → ℕ
  | κ@(gatedDeltaNet _ _ _ _ dv _ _ _ _ _) => κ.channels + dv
  | κ@(kimiLinear _ _ dh r _ _ _) => κ.channels + dh + 2 * r ^ 2
  | κ@(kimiK3 H _ dh r _ _ _) => κ.channels + dh + r ^ 2 + H
  | κ@(mamba2 H _ _ _ dv _ _) => κ.channels + H * dv
  | mamba3 H p u dv _ _ => H * dv + (p + u) + 1
  | mamba3Norm H p u dv _ _ _ => H * dv + (p + u) + 1
  | gatedSoftmax _ G p u dv _ _ _ _ => G * dv + (p + u)
  | softmax H p u _ => H * (u ^ 2 + 2 * p + (2 * p + u) ^ 2)
  | tanh _ => 0
  | gelu _ => 0
  | swiglu m => m
  | geglu m => m

/-- **The number of parameters of a layer** in a network of width `d`: the entries of its matrices,
columns, taps, gains and biases, and its numbers `a`, `b` and `δ`. -/
def params (d : ℕ) : HybridLayer → ℕ
  | κ@(gatedDeltaNet H _ c _ dv _ _ _ _ _) =>
      -- `W_Q`, `W_K`, `W_V`, `w^β`, `w^α`; taps; `a`, `b`; gains; `W_G`; `W_O`
      d * (κ.channels + H + H) + c * κ.channels + 2 * H + dv + d * (H * dv) + H * dv * d
  | κ@(kimiLinear H c dh r _ _ _) =>
      -- `W_Q`, `W_K`, `W_V`, `w^β`, `W↓`; taps; `a`, `b`, `W↑`; gains; `W↓'`, `W↑'`; `W_O`
      d * (κ.channels + H + r) + c * κ.channels + H + H * dh + r * (H * dh) + dh
        + d * r + r * (H * dh) + H * dh * d
  | κ@(kimiK3 H c dh r _ _ _) =>
      d * (κ.channels + H + r) + c * κ.channels + H + H * dh + r * (H * dh) + dh
        + d * (H * dh) + H * dh * d
  | κ@(mamba2 H _ c _ dv _ _) =>
      -- `W_Q`, `W_K`, `W_V`, `w^Δ`; taps; biases; `b`, `a`, `δ`; `W_G`; gains; `W_O`
      d * (κ.channels + H) + c * κ.channels + κ.channels + 3 * H + d * (H * dv) + H * dv
        + H * dv * d
  | mamba3 H p u dv _ _ =>
      -- `W_Q`, `W_K`, `W_V`, `w^Δ`, `w^a`, `w^η`, `w^θ`; gains; biases; `b`, `δ`; `W_G`; `W_O`
      d * (2 * (2 * p + u) + H * dv + 3 * H + p) + 2 * (2 * p + u) + 2 * (H * (2 * p + u)) + 2 * H
        + d * (H * dv) + H * dv * d
  | mamba3Norm H p u dv _ _ _ =>
      d * (2 * (2 * p + u) + H * dv + 3 * H + p) + 2 * (2 * p + u) + 2 * (H * (2 * p + u)) + 2 * H
        + H * dv + d * (H * dv) + H * dv * d
  | gatedSoftmax H G p u dv _ _ _ _ =>
      -- `W_Q`, `W_K`, `W_V`; gains; `W_G`; `W_O`
      d * (H * (2 * p + u) + G * (2 * p + u) + G * dv) + 2 * (2 * p + u) + d * (H * dv) + H * dv * d
  | softmax H p u _ => H * (4 * d * (2 * p + u))
  | tanh m => 2 * d * m
  | gelu m => 2 * d * m
  | swiglu m => 3 * d * m
  | geglu m => 3 * d * m

/-- **The scope of Appendix A** for one layer, in a network of width `d` on sequences of `T` tokens.
The widths of queries, keys and values are at least `1`, every group has a head, and every
normalization has a constant `ε > 0`. "The sequences have `T ≥ max(c, 2)` tokens […], and `T ≥ 3` if
softmax attention has rotary embeddings. Every fixed rotation turns its pairs by distinct angles in
`(0, π)`. The widths satisfy `r ≤ d` and `r ≤ H d_h` for products of rank `r`; `d_v ≤ d` and
`d_k + d_R/2 ≤ d` in Mamba-3, and `d_h ≤ d` in softmax attention"; an MLP layer has at least `d`
hidden units.

The condition `T ≥ 2` is a hypothesis of the theorems. Some conditions of the paper are not needed
and do not appear here: `d_v ≤ d` in Mamba-3 without output normalization, a positive width of the
queries and keys in gated softmax attention, and a head in Gated DeltaNet, Kimi Delta Attention,
Mamba-2 and softmax attention without an output gate. -/
def InScope (T d : ℕ) : HybridLayer → Prop
  | gatedDeltaNet _ _ c dk dv grp _ εq εk ε => 1 ≤ dk ∧ 1 ≤ dv ∧ 1 ≤ c ∧ c ≤ T
      ∧ Function.Surjective grp ∧ (∀ g, 0 < εq g) ∧ (∀ g, 0 < εk g) ∧ ∀ h, 0 < ε h
  | kimiLinear H c dh r εq εk ε => 1 ≤ dh ∧ 1 ≤ c ∧ c ≤ T ∧ 1 ≤ r ∧ r ≤ d ∧ r ≤ H * dh
      ∧ (∀ h, 0 < εq h) ∧ (∀ h, 0 < εk h) ∧ ∀ h, 0 < ε h
  | kimiK3 H c dh r εq εk ε => 1 ≤ dh ∧ 1 ≤ c ∧ c ≤ T ∧ 1 ≤ r ∧ r ≤ d ∧ r ≤ H * dh
      ∧ (∀ h, 0 < εq h) ∧ (∀ h, 0 < εk h) ∧ ∀ h, 0 < ε h
  | mamba2 _ _ c dk dv grp ε => 1 ≤ dk ∧ 1 ≤ dv ∧ 1 ≤ c ∧ c ≤ T ∧ Function.Surjective grp
      ∧ ∀ g, 0 < ε g
  | mamba3 H p u dv εq εk => 1 ≤ H ∧ 1 ≤ 2 * p + u ∧ 1 ≤ dv ∧ 2 * p + u + p ≤ d
      ∧ 0 < εq ∧ 0 < εk
  | mamba3Norm H p u dv εq εk ε => 1 ≤ H ∧ 1 ≤ 2 * p + u ∧ 1 ≤ dv ∧ dv ≤ d ∧ 2 * p + u + p ≤ d
      ∧ 0 < εq ∧ 0 < εk ∧ ∀ h, 0 < ε h
  | gatedSoftmax H _ p u dv grp ϑ εq εk => 1 ≤ H ∧ 1 ≤ dv ∧ 2 * p + u ≤ d
      ∧ Function.Surjective grp ∧ (1 ≤ p → 3 ≤ T) ∧ Angles ϑ ∧ (∀ h, 0 < εq h) ∧ ∀ g, 0 < εk g
  | softmax _ p u ϑ => 1 ≤ 2 * p + u ∧ 2 * p + u ≤ d ∧ (1 ≤ p → 3 ≤ T) ∧ Angles ϑ
  | tanh m => d ≤ m
  | gelu m => d ≤ m
  | swiglu m => d ≤ m
  | geglu m => d ≤ m

/-- **The additional hypothesis of Theorem 4.** "Let the values in every linear attention layer, and
in every softmax attention layer with an output gate, have at least `d` channels, all heads
together." For softmax attention without an output gate Appendix A asks for `H d_h = d`; here `H d_h
≥ d` is enough. The MLP layers have at least `d` hidden units by `InScope`. -/
def Wide (d : ℕ) : HybridLayer → Prop
  | gatedDeltaNet H _ _ _ dv _ _ _ _ _ => d ≤ H * dv
  | kimiLinear H _ dh _ _ _ _ => d ≤ H * dh
  | kimiK3 H _ dh _ _ _ _ => d ≤ H * dh
  | mamba2 H _ _ _ dv _ _ => d ≤ H * dv
  | mamba3 H _ _ dv _ _ => d ≤ H * dv
  | mamba3Norm H _ _ dv _ _ _ => d ≤ H * dv
  | gatedSoftmax H _ _ _ dv _ _ _ _ => d ≤ H * dv
  | softmax H p u _ => d ≤ H * (2 * p + u)
  | _ => True

end HybridLayer

end LinearHybrid
