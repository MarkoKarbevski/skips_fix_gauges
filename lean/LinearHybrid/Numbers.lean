import LinearHybrid.HybridLayer

/-!
# The numbers of the paper

Paper, **Table 2** (Redundant parameters of attention layers): the number of parameters of one layer
at the sizes of the published configurations, its layer symmetries, their percentage, and the
percentage for softmax attention without output gate, with rotary embeddings and heads of width
`128`, at the same width of the hidden states. All convolutions have four taps. The last column has
the layer symmetries of all layers of a kind together, in percent of the entire model. The number of
these layers and the number of all parameters of a model are the published ones, and are not derived
here (Nemotron 3 Nano has `31.6` billion).

The numbers do not depend on the groups of the heads, the function of the output gate and the
constants of the normalizations, so these are variables.

Also the numbers in the text of Section 6: the `0.52` million at the end, and the `2.1` million that
an identity skip adds. `table2_inScope`: "The layers of Table 2 meet these conditions" of Appendix
A.
-/

namespace LinearHybrid

/-- `x` is `y` to `n` decimal places: they differ by at most half a unit in the last place. -/
def Rounds (x y : ℚ) (n : ℕ) : Prop := |x - y| ≤ 1 / 2 / 10 ^ n

/-- The layer symmetries of a layer in percent of its parameters. -/
def HybridLayer.percent (κ : HybridLayer) (d : ℕ) : ℚ := 100 * κ.sym / κ.params d

/-- The layer symmetries of `n` such layers in percent of a model with `N` parameters. -/
def HybridLayer.percentOfModel (κ : HybridLayer) (n : ℕ) (N : ℚ) : ℚ := 100 * (n * κ.sym) / N

open HybridLayer HyperLatent

/-! ### The standard attention layer -/

/-- **The column "Standard" of Table 2:** softmax attention without output gate, with rotary
embeddings on all channels and heads of width `128`, has `12900 / (4 d)` percent redundant
parameters, for any number of heads. -/
theorem percent_standard {H d : ℕ} (hH : 1 ≤ H) (hd : 1 ≤ d) (ϑ : Fin 64 → ℝ) :
    (softmax H 64 0 ϑ).percent d = 12900 / (4 * d) := by
  have h1 : (H : ℚ) ≠ 0 := by exact_mod_cast (by omega : H ≠ 0)
  have h2 : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [percent, sym, params]
  push_cast
  field_simp
  norm_num

/-- The column "Standard" of Table 2 at the five widths of the table. -/
theorem table2_standard {H : ℕ} (hH : 1 ≤ H) (ϑ : Fin 64 → ℝ) :
    Rounds ((softmax H 64 0 ϑ).percent 2048) 1.57 2
      ∧ Rounds ((softmax H 64 0 ϑ).percent 4096) 0.79 2
      ∧ Rounds ((softmax H 64 0 ϑ).percent 2304) 1.40 2
      ∧ Rounds ((softmax H 64 0 ϑ).percent 7168) 0.45 2
      ∧ Rounds ((softmax H 64 0 ϑ).percent 2688) 1.20 2 := by
  simp only [Rounds]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [percent_standard hH (by norm_num)] <;> norm_num [abs_le]

/-! ### The seven rows -/

/-- **Table 2, Qwen3-Next, Gated DeltaNet:** 32 heads in 16 groups with `d_k = d_v = 128`. -/
theorem table2_qwen3Next (grp : Fin 32 → Fin 16) (a : Act) (εq εk : Fin 16 → ℝ) (ε : Fin 32 → ℝ) :
    let κ := gatedDeltaNet 32 16 4 128 128 grp a εq εk ε
    κ.params 2048 = 33718464 ∧ κ.sym = 8320 ∧ Rounds (κ.percent 2048) 0.025 3
      ∧ Rounds (κ.percentOfModel 36 (80 * 10 ^ 9)) 0.0004 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [Rounds, percent, percentOfModel, params, sym, channels, abs_le]

/-- **Table 2, Qwen3-Next, gated softmax attention:** 16 heads of width `256` in 2 groups, with
rotary embeddings on `64` channels. -/
theorem table2_qwen3Next_softmax (grp : Fin 16 → Fin 2) (ϑ : Fin 32 → ℝ)
    (εq : Fin 16 → ℝ) (εk : Fin 2 → ℝ) :
    let κ := gatedSoftmax 16 2 32 192 256 grp ϑ εq εk
    κ.params 2048 = 27263488 ∧ κ.sym = 736 ∧ Rounds (κ.percent 2048) 0.003 3
      ∧ Rounds (κ.percentOfModel 12 (80 * 10 ^ 9)) 0.00001 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [Rounds, percent, percentOfModel, params, sym, channels, abs_le]

/-- **Table 2, Qwen3.5, Gated DeltaNet:** 64 heads in 16 groups with `d_k = d_v = 128`. -/
theorem table2_qwen35 (grp : Fin 64 → Fin 16) (a : Act) (εq εk : Fin 16 → ℝ) (ε : Fin 64 → ℝ) :
    let κ := gatedDeltaNet 64 16 4 128 128 grp a εq εk ε
    κ.params 4096 = 118014208 ∧ κ.sym = 12416 ∧ Rounds (κ.percent 4096) 0.011 3
      ∧ Rounds (κ.percentOfModel 45 (397 * 10 ^ 9)) 0.0001 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [Rounds, percent, percentOfModel, params, sym, channels, abs_le]

/-- **Table 2, Kimi Linear, Kimi Delta Attention:** 32 heads of width `128`, products of rank
`128`. -/
theorem table2_kimiLinear (εq εk ε : Fin 32 → ℝ) :
    let κ := kimiLinear 32 4 128 128 εq εk ε
    κ.params 2304 = 39514272 ∧ κ.sym = 45184 ∧ Rounds (κ.percent 2304) 0.114 3
      ∧ Rounds (κ.percentOfModel 20 (48 * 10 ^ 9)) 0.002 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [Rounds, percent, percentOfModel, params, sym, channels, abs_le]

/-- **Table 2, Kimi K3, Kimi Delta Attention:** 96 heads of width `128`, a product of rank `128`. -/
theorem table2_kimiK3 (εq εk ε : Fin 96 → ℝ) :
    let κ := kimiK3 96 4 128 128 εq εk ε
    κ.params 7168 = 443740384 ∧ κ.sym = 53472 ∧ Rounds (κ.percent 7168) 0.012 3
      ∧ Rounds (κ.percentOfModel 69 (2.8 * 10 ^ 12)) 0.0001 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [Rounds, percent, percentOfModel, params, sym, channels, abs_le]

/-- **Table 2, Nemotron 3 Nano, Mamba-2:** 64 heads in 8 groups, `d_k = 128` and `d_v = 64`. The model
has `31.6` billion parameters. -/
theorem table2_nemotron (grp : Fin 64 → Fin 8) (ε : Fin 8 → ℝ) :
    let κ := mamba2 64 8 4 128 64 grp ε
    κ.params 2688 = 38742208 ∧ κ.sym = 10240 ∧ Rounds (κ.percent 2688) 0.026 3
      ∧ Rounds (κ.percentOfModel 23 (31.6 * 10 ^ 9)) 0.0007 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [Rounds, percent, percentOfModel, params, sym, channels, abs_le]

/-- **Table 2, Mamba-3 SISO 1.5B, Mamba-3:** 64 heads with `d_v = 64`, and `d_k = 128` with `64`
rotated channels, without output normalization. -/
theorem table2_mamba3 (εq εk : ℝ) :
    let κ := mamba3 64 32 64 64 εq εk
    κ.params 2048 = 26165632 ∧ κ.sym = 4193 ∧ Rounds (κ.percent 2048) 0.016 3
      ∧ Rounds (κ.percentOfModel 24 (1.5 * 10 ^ 9)) 0.007 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [Rounds, percent, percentOfModel, params, sym, channels, abs_le]

/-! ### The text of Section 6 -/

/-- "The largest share of a layer is that of Kimi Linear, and `2r² = 32,768` of its `45,184`
redundant parameters come from the two low-rank products." -/
theorem kimiLinear_lowRank (εq εk ε : Fin 32 → ℝ) :
    (kimiLinear 32 4 128 128 εq εk ε).sym
      = (kimiLinear 32 4 128 128 εq εk ε).channels + 128 + 32768 := by
  norm_num [sym, channels]

/-- "For one Gated DeltaNet layer of Qwen3-Next, in the place of `32` rotary softmax heads of width
`128` and a wider GELU layer, the difference is `0.52`M." It is the difference of the layer
symmetries. -/
theorem difference_qwen3Next (ϑ : Fin 64 → ℝ) (grp : Fin 32 → Fin 16) (a : Act)
    (εq εk : Fin 16 → ℝ) (ε : Fin 32 → ℝ) :
    (softmax 32 64 0 ϑ).sym = (gatedDeltaNet 32 16 4 128 128 grp a εq εk ε).sym + 520064
      ∧ Rounds (520064 / 10 ^ 6) 0.52 2 := by
  constructor <;> norm_num [Rounds, sym, channels, abs_le]

/-- "This is a quarter of the `d (d - 1)/2 = 2.1`M that an identity skip adds", at `d = 2048`. -/
theorem skip_qwen3Next : Rounds ((2048 * (2048 - 1) / 2) / 10 ^ 6) 2.1 1
    ∧ Rounds (520064 / (2048 * (2048 - 1) / 2)) 0.25 2 := by
  constructor <;> norm_num [Rounds, abs_le]

/-! ### The scope -/

/-- **"The layers of Table 2 meet these conditions",** the conditions of the scope in Appendix A,
for sequences of at least four tokens, with positive constants of the normalizations, groups that
all have a head, and distinct angles in `(0, π)`. -/
theorem table2_inScope {T : ℕ} (hT : 4 ≤ T) :
    (∀ (grp : Fin 32 → Fin 16) (a : Act) (εq εk : Fin 16 → ℝ) (ε : Fin 32 → ℝ),
      Function.Surjective grp → (∀ g, 0 < εq g) → (∀ g, 0 < εk g) → (∀ h, 0 < ε h) →
        (gatedDeltaNet 32 16 4 128 128 grp a εq εk ε).InScope T 2048)
    ∧ (∀ (grp : Fin 16 → Fin 2) (ϑ : Fin 32 → ℝ) (εq : Fin 16 → ℝ) (εk : Fin 2 → ℝ),
      Function.Surjective grp → Angles ϑ → (∀ h, 0 < εq h) → (∀ g, 0 < εk g) →
        (gatedSoftmax 16 2 32 192 256 grp ϑ εq εk).InScope T 2048)
    ∧ (∀ (grp : Fin 64 → Fin 16) (a : Act) (εq εk : Fin 16 → ℝ) (ε : Fin 64 → ℝ),
      Function.Surjective grp → (∀ g, 0 < εq g) → (∀ g, 0 < εk g) → (∀ h, 0 < ε h) →
        (gatedDeltaNet 64 16 4 128 128 grp a εq εk ε).InScope T 4096)
    ∧ (∀ εq εk ε : Fin 32 → ℝ, (∀ h, 0 < εq h) → (∀ h, 0 < εk h) → (∀ h, 0 < ε h) →
        (kimiLinear 32 4 128 128 εq εk ε).InScope T 2304)
    ∧ (∀ εq εk ε : Fin 96 → ℝ, (∀ h, 0 < εq h) → (∀ h, 0 < εk h) → (∀ h, 0 < ε h) →
        (kimiK3 96 4 128 128 εq εk ε).InScope T 7168)
    ∧ (∀ (grp : Fin 64 → Fin 8) (ε : Fin 8 → ℝ), Function.Surjective grp → (∀ g, 0 < ε g) →
        (mamba2 64 8 4 128 64 grp ε).InScope T 2688)
    ∧ (∀ εq εk : ℝ, 0 < εq → 0 < εk → (mamba3 64 32 64 64 εq εk).InScope T 2048) := by
  refine ⟨fun grp a εq εk ε h1 h2 h3 h4 =>
      ⟨by norm_num, by norm_num, by norm_num, hT, h1, h2, h3, h4⟩,
    fun grp ϑ εq εk h1 h2 h3 h4 =>
      ⟨by norm_num, by norm_num, by norm_num, h1, fun _ => by omega, h2, h3, h4⟩,
    fun grp a εq εk ε h1 h2 h3 h4 =>
      ⟨by norm_num, by norm_num, by norm_num, hT, h1, h2, h3, h4⟩,
    fun εq εk ε h1 h2 h3 =>
      ⟨by norm_num, by norm_num, hT, by norm_num, by norm_num, by norm_num, h1, h2, h3⟩,
    fun εq εk ε h1 h2 h3 =>
      ⟨by norm_num, by norm_num, hT, by norm_num, by norm_num, by norm_num, h1, h2, h3⟩,
    fun grp ε h1 h2 => ⟨by norm_num, by norm_num, by norm_num, hT, h1, h2⟩,
    fun εq εk h1 h2 => ⟨by norm_num, by norm_num, by norm_num, by norm_num, h1, h2⟩⟩

end LinearHybrid
