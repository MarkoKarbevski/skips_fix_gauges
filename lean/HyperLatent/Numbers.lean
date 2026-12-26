import HyperLatent.GainForms
import HyperLatent.Deployed.Defs

/-!
# The numbers of Section 5 and of Table 2

Paper, Section 5 and Table 2 evaluate the counts "at the sizes of published models, for one layer
and, summed over all layers, for the entire model". Here the arithmetic is checked: the numbers of
parameters `PaperLayer.params` and the layer symmetries `PaperLayer.sym` of
`HyperLatent/PaperForms.lean`, and the counts of Theorems 4, 5 and 14, at these sizes. The sizes
themselves, and the numbers of all parameters of the models, `671`B, `27`B and `1.6`T, are the
published ones and are not derived here.

* `deepseekV3_mla`, `mhc27B_mla`: the MLA rows of Table 2, with the gains of the latents
  (`HyperLatent/GainForms.lean`); `mhc27B_connections`, `deepseekV4_connections`: the rows on the
  connections.
* `rotary_percent`: the column "Standard" for MLA, `(d_h + 1) / (4 d)` for any number of heads.
* `innerParams_four`, `innerRedundant_four`: "`28 d + 10` of the `96 d + 27` connection parameters";
  `innerRedundantSteps_four`: "`16 d + 7`" with finitely many Sinkhorn steps, the count of Theorem
  14 (`connRedundant_steps_succ`).
* `deepseekV3_total`, `mhc27B_total_mla`, `mhc27B_total_connections`,
  `deepseekV4_total_connections`: the columns of Table 2 on the entire model.
* `staticGain_succ`: what one more layer of static hyper-connections adds.
* `innerRedundant_add`, `innerRedundantSteps_add`: what one layer of mHC adds.
* `deepseekV3_reads`, `keptLogits_four`, `staticGain_four`: the smaller numbers in the text.
-/

namespace HyperLatent

open PaperLayer

/-! ### Latent attention -/

/-- **Table 2, DeepSeek-V3:** `d = 7168`, `H = 128`, `d_h = 128`, `d_c = 512`, `d_c' = 1536`,
`d_R = 64`. -/
theorem deepseekV3_mla (ϑ : Fin 32 → ℝ) (ε ε' : ℝ) :
    (mla 128 128 512 1536 32 ϑ (.rms ε) (.rms ε')).params 7168
        + (mla 128 128 512 1536 32 ϑ (.rms ε) (.rms ε')).gains = 187107328
      ∧ (mla 128 128 512 1536 32 ϑ (.rms ε) (.rms ε')).sym
        + (mla 128 128 512 1536 32 ϑ (.rms ε) (.rms ε')).gains = 5506112 := by
  constructor <;> norm_num [params, sym, gains, Normalization.dim]

/-- Section 3: "The matrix `W_read` of an MLA layer has only `r = d_c + d_c' + d_R` columns, `2112`
in DeepSeek-V3". -/
theorem deepseekV3_reads : 512 + 1536 + 2 * 32 = 2112 := rfl

/-- "In MLA the heads hold most of the redundancy, 4.2M of 5.5M per layer in DeepSeek-V3." -/
theorem deepseekV3_heads : 2 * 128 * 128 ^ 2 = 4194304 := by norm_num

/-- "In DeepSeek-V3, 5.5M of the 187.1M weights of every attention layer are redundant, 2.9
percent." -/
theorem deepseekV3_percent : |(5506112 / 187107328 * 100 : ℚ) - 2.9| ≤ 0.05 := by
  rw [abs_le]; constructor <;> norm_num

/-- **Table 2, the MLA of the `27`B model of Xie et al. (2025):** `d = 2560`, `H = 32`,
`d_h = 128`, `d_c = 512`, `d_R = 64`, without query compression. -/
theorem mhc27B_mla (ϑ : Fin 32 → ℝ) (ε : ℝ) :
    (mlaDirect 32 128 512 32 ϑ (.rms ε)).params 2560 + (mlaDirect 32 128 512 32 ϑ (.rms ε)).gains
        = 31883776
      ∧ (mlaDirect 32 128 512 32 ϑ (.rms ε)).sym + (mlaDirect 32 128 512 32 ϑ (.rms ε)).gains
        = 1179968 := by
  constructor <;> norm_num [params, sym, gains, Normalization.dim]

/-- Table 2: `3.7` percent. -/
theorem mhc27B_percent : |(1179968 / 31883776 * 100 : ℚ) - 3.7| ≤ 0.05 := by
  rw [abs_le]; constructor <;> norm_num

/-- **Table 2, the column "Standard" for MLA:** the redundant part of standard rotary attention with
heads of width `d_h = 2 p` is `(d_h + 1) / (4 d)`, "for any number of heads". -/
theorem rotary_percent {H p d : ℕ} (hH : 0 < H) (hp : 0 < p) (ϑ : Fin p → ℝ) :
    ((rotary H p ϑ).sym : ℚ) / (rotary H p ϑ).params d = (2 * p + 1) / (4 * d) := by
  have h1 : (H : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hH.ne'
  have h2 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  rcases eq_or_ne (d : ℚ) 0 with h3 | h3
  · simp only [sym, params]
    push_cast
    rw [h3]
    norm_num
  · simp only [sym, params]
    push_cast
    field_simp

/-- Table 2: `0.45` percent at the sizes of DeepSeek-V3 and `1.3` percent at those of the `27`B
model. -/
theorem standard_percent : |((2 * 64 + 1) / (4 * 7168) * 100 : ℚ) - 0.45| ≤ 0.005
    ∧ |((2 * 64 + 1) / (4 * 2560) * 100 : ℚ) - 1.3| ≤ 0.05 := by
  constructor <;> rw [abs_le] <;> constructor <;> norm_num

/-! ### The connections of mHC -/

/-- The number of connection parameters of a layer of mHC (`finrank_gateIn`). -/
def innerParams (n d : ℕ) : ℕ := (n ^ 2 + 2 * n) * (n * d + 1) + 3

/-- The number of the redundant ones in an inner layer, the first term of `R` in Theorem 5. -/
def innerRedundant (n d : ℕ) : ℕ := (2 * n - 1) * (n * d + 1) + 3

/-- "For `n = 4` and exact `𝒮`, `28 d + 10` of the `96 d + 27` connection parameters of an inner
layer are redundant, `29` percent." -/
theorem innerParams_four (d : ℕ) : innerParams 4 d = 96 * d + 27 := by
  unfold innerParams; ring

/-- "For `n = 4` and exact `𝒮`, `28 d + 10` of the `96 d + 27` connection parameters of an inner
layer are redundant, `29` percent." -/
theorem innerRedundant_four (d : ℕ) : innerRedundant 4 d = 28 * d + 10 := by
  unfold innerRedundant; ring

/-- **Table 2, the connections of the `27`B model with exact `𝒮`,** `d = 2560`: `29.2` percent of
one layer. -/
theorem mhc27B_connections : innerParams 4 2560 = 245787 ∧ innerRedundant 4 2560 = 71690
    ∧ |(71690 / 245787 * 100 : ℚ) - 29.2| ≤ 0.05 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [abs_le]; constructor <;> norm_num

/-- **Table 2, the connections of DeepSeek-V4-Pro with exact `𝒮`,** `d = 7168`: `29.2` percent of
one layer. -/
theorem deepseekV4_connections : innerParams 4 7168 = 688155 ∧ innerRedundant 4 7168 = 200714
    ∧ |(200714 / 688155 * 100 : ℚ) - 29.2| ≤ 0.05 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [abs_le]; constructor <;> norm_num

/-- The number of the redundant connection parameters of each of the layers `2, …, L` in Theorem 14,
with finitely many Sinkhorn steps. -/
def innerRedundantSteps (n d : ℕ) : ℕ := n * (n * d + 1) + 3

/-- It is what one more layer adds to the count `R'` of Theorem 14. -/
theorem connRedundant_steps_succ (n d L : ℕ) :
    connRedundant n n d (L + 2) = connRedundant n n d (L + 1) + innerRedundantSteps n d := by
  rw [connRedundant, connRedundant, innerRedundantSteps, show L + 2 - 1 = L + 1 from rfl,
    show L + 1 - 1 = L from rfl]
  ring

/-- "With the `20` Sinkhorn steps of the models it is `16 d + 7`, `17` percent": of the `96 d + 27`
connection parameters of an inner layer for `n = 4`. -/
theorem innerRedundantSteps_four (d : ℕ) : innerRedundantSteps 4 d = 16 * d + 7 := by
  unfold innerRedundantSteps; ring

/-- **Table 2, the connections of the `27`B model and of DeepSeek-V4-Pro** with `20` Sinkhorn steps:
`16.7` percent of one layer. -/
theorem innerRedundantSteps_percent : innerRedundantSteps 4 2560 = 40967
    ∧ innerRedundantSteps 4 7168 = 114695 ∧ |(40967 / 245787 * 100 : ℚ) - 16.7| ≤ 0.05
    ∧ |(114695 / 688155 * 100 : ℚ) - 16.7| ≤ 0.05 := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- Section 4.2: the exact reduction of `φ^res` "deletes the `2n - 1` columns that give the last row
and the last column of `Ω_ℓ` and keeps the other `(n - 1)²`, `9` of `16` for `n = 4`". -/
theorem keptLogits_four : (4 - 1) ^ 2 = 9 ∧ 4 ^ 2 = 16 ∧ 4 ^ 2 - (2 * 4 - 1) = (4 - 1) ^ 2 := by
  refine ⟨rfl, rfl, rfl⟩

/-! ### The entire models -/

/-- **Table 2, DeepSeek-V3:** in its `61` MLA layers 336M parameters are redundant, `0.050` percent
of all `671`B. -/
theorem deepseekV3_total : 61 * 5506112 = 335872832
    ∧ |(335872832 / (671 * 10 ^ 9) * 100 : ℚ) - 0.050| ≤ 0.0005 := by
  refine ⟨rfl, ?_⟩
  rw [abs_le]; constructor <;> norm_num

/-- **Table 2, the MLA of the `27`B model:** in its `30` MLA layers 35.4M parameters are redundant,
`0.13` percent of all. -/
theorem mhc27B_total_mla : 30 * 1179968 = 35399040
    ∧ |(35399040 / (27 * 10 ^ 9) * 100 : ℚ) - 0.13| ≤ 0.005 := by
  refine ⟨rfl, ?_⟩
  rw [abs_le]; constructor <;> norm_num

/-- **Table 2, the connections of the `27`B model:** in all `60` layers 2.64M parameters are
redundant with finitely many Sinkhorn steps, `0.010` percent of all parameters of the model
(Theorem 14), and 4.55M with exact `𝒮`, `0.017` percent (Theorem 5). -/
theorem mhc27B_total_connections : connRedundant 4 4 2560 60 = 2642352
    ∧ mhcRedundant 4 2560 60 = 4547178
    ∧ |(2642352 / (27 * 10 ^ 9) * 100 : ℚ) - 0.010| ≤ 0.0005
    ∧ |(4547178 / (27 * 10 ^ 9) * 100 : ℚ) - 0.017| ≤ 0.0005 := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-- **Table 2, the connections of DeepSeek-V4-Pro:** in all `122` layers and the gates at the end
14.5M parameters are redundant with finitely many Sinkhorn steps, `0.0009` percent of all `1.6`T
parameters, and 24.9M with exact `𝒮`, `0.0016` percent (Theorem 14). -/
theorem deepseekV4_total_connections : connRedundant 4 4 7168 122 + 1 = 14508899
    ∧ connRedundant (2 * 4 - 1) 4 7168 122 + 1 = 24917198
    ∧ |(14508899 / (16 * 10 ^ 11) * 100 : ℚ) - 0.0009| ≤ 0.00005
    ∧ |(24917198 / (16 * 10 ^ 11) * 100 : ℚ) - 0.0016| ≤ 0.00005 := by
  refine ⟨rfl, rfl, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num

/-! ### What the streams add -/

/-- "At large depth a layer gains `2n - 2` degrees of freedom from its `n² + 2n` connection
parameters, and `2n - 1` under pre-RMSNorm": the numbers `e(n, L)` and `e(n, L) + L` of Theorem 4
grow by this much with every layer, if `2n ≤ L + 1`. -/
theorem staticGain_succ {n L : ℕ} (hn : 1 ≤ n) (h : 2 * n ≤ L + 1) :
    staticGain n (L + 1) = staticGain n L + (2 * n - 2)
      ∧ staticGain n (L + 1) + (L + 1) = staticGain n L + L + (2 * n - 1) := by
  have h1 : staticGain n (L + 1) = staticGain n L + (2 * n - 2) := by
    rw [staticGain, staticGain, ite_eq_left (by omega), ite_eq_left h]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, L = 2 * m + 1 + k := ⟨L - (2 * m + 1), by omega⟩
    have e1 : 2 * (2 * m + 1 + k + 1) - 2 * (m + 1) + 1 = 2 * m + 2 * k + 3 := by omega
    have e2 : 2 * (2 * m + 1 + k) - 2 * (m + 1) + 1 = 2 * m + 2 * k + 1 := by omega
    have e3 : 2 * (m + 1) - 2 = 2 * m := by omega
    rw [e1, e2, e3, Nat.add_sub_cancel]
    ring
  omega

/-- Section 4.1: under pre-RMSNorm a layer gains "`7` from `24` for `n = 4`": `2n - 1` degrees of
freedom from `n² + 2n` connection parameters. -/
theorem staticGain_four : 2 * 4 - 1 = 7 ∧ 4 ^ 2 + 2 * 4 = 24 := by
  refine ⟨rfl, rfl⟩

/-- Section 5: "far from the ends of the network, static hyper-connections add `2n - 1`, and mHC
adds `(n² + 1)(n d + 1)` with exact `𝒮` and `(n² + n)(n d + 1)` with finitely many Sinkhorn steps."
For mHC these are the connection parameters of an inner layer that are not redundant; here with
exact `𝒮`. -/
theorem innerRedundant_add {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    innerRedundant n d + (n ^ 2 + 1) * (n * d + 1) = innerParams n d := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [innerRedundant, innerParams, e1]
  ring

/-- The same with finitely many Sinkhorn steps. -/
theorem innerRedundantSteps_add (n d : ℕ) :
    innerRedundantSteps n d + (n ^ 2 + n) * (n * d + 1) = innerParams n d := by
  rw [innerRedundantSteps, innerParams]
  ring

/-- "In the `27`B model of Xie et al. (2025) these are 3.3M, `7`, 0.17M and 0.20M", for an identity
skip, static hyper-connections, and mHC with exact `𝒮` and with finitely many Sinkhorn steps. -/
theorem mhc27B_layer : 2560 * (2560 - 1) / 2 = 3275520 ∧ 2 * 4 - 1 = 7
    ∧ (4 ^ 2 + 1) * (4 * 2560 + 1) = 174097 ∧ (4 ^ 2 + 4) * (4 * 2560 + 1) = 204820 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

end HyperLatent
