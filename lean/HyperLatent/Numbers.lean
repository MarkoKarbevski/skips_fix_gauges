import HyperLatent.GainForms

/-!
# The numbers of Section 5 and of Table 2

Paper, Section 5 and Table 2 evaluate the counts "at the sizes of published models". Here the
arithmetic is checked: the numbers of parameters `PaperLayer.params` and the layer symmetries
`PaperLayer.sym` of `HyperLatent/PaperForms.lean`, and the counts of Theorems 4 and 5, at these
sizes. The sizes themselves are the published ones and are not derived here.

* `deepseekV3_mla`, `mhc27B_mla`: the MLA rows of Table 2, with the gains of the latents
  (`HyperLatent/GainForms.lean`); `mhc27B_connections`, `deepseekV4_connections`: the rows on the
  connections.
* `rotary_percent`: the column "Standard" for MLA, `(d_h + 1) / (4 d)` for any number of heads.
* `innerParams_four`, `innerRedundant_four`: "`28 d + 10` of `96 d + 27` parameters".
* `staticGain_succ`: what one more layer of static hyper-connections adds.
* `innerRedundant_add`: what one layer of mHC adds; `mhc27B_total`: what all layers add.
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

/-- "The heads hold most of the redundancy, 4.2M of 5.5M in DeepSeek-V3." -/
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

/-- "For `n = 4` and one of the inner layers it is `28 d + 10` of `96 d + 27` parameters […]." -/
theorem innerParams_four (d : ℕ) : innerParams 4 d = 96 * d + 27 := by
  unfold innerParams; ring

/-- "For `n = 4` and one of the inner layers it is `28 d + 10` of `96 d + 27` parameters […]." -/
theorem innerRedundant_four (d : ℕ) : innerRedundant 4 d = 28 * d + 10 := by
  unfold innerRedundant; ring

/-- **Table 2, the connections of the `27`B model,** `d = 2560`: `29.2` percent. -/
theorem mhc27B_connections : innerParams 4 2560 = 245787 ∧ innerRedundant 4 2560 = 71690
    ∧ |(71690 / 245787 * 100 : ℚ) - 29.2| ≤ 0.05 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [abs_le]; constructor <;> norm_num

/-- **Table 2, the connections of DeepSeek-V4-Pro,** `d = 7168`: `29.2` percent. -/
theorem deepseekV4_connections : innerParams 4 7168 = 688155 ∧ innerRedundant 4 7168 = 200714
    ∧ |(200714 / 688155 * 100 : ℚ) - 29.2| ≤ 0.05 := by
  refine ⟨rfl, rfl, ?_⟩
  rw [abs_le]; constructor <;> norm_num

/-- Section 4.2: the exact reduction of `φ^res` "deletes the `2n - 1` columns that give the last row
and the last column of `Ω_ℓ` and keeps the other `(n - 1)²`, `9` of `16` for `n = 4`". -/
theorem keptLogits_four : (4 - 1) ^ 2 = 9 ∧ 4 ^ 2 = 16 ∧ 4 ^ 2 - (2 * 4 - 1) = (4 - 1) ^ 2 := by
  refine ⟨rfl, rfl, rfl⟩

/-! ### What the streams add -/

/-- "At large depth, a layer thus gains `2n - 2` degrees of freedom from its `n² + 2n` connection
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

/-- Section 5: "far from the ends of the network, static hyper-connections add `2n - 1` and mHC adds
`(n² + 1)(n d + 1)`" degrees of freedom per layer. For mHC these are the connection parameters of an
inner layer that are not redundant. -/
theorem innerRedundant_add {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    innerRedundant n d + (n ^ 2 + 1) * (n * d + 1) = innerParams n d := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [innerRedundant, innerParams, e1]
  ring

/-- "In the `27`B model of Xie et al. (2025) these are 3.3M, `7` and `174` thousand", for an
identity skip, static hyper-connections and mHC. -/
theorem mhc27B_layer : 2560 * (2560 - 1) / 2 = 3275520 ∧ 2 * 4 - 1 = 7
    ∧ (4 ^ 2 + 1) * (4 * 2560 + 1) = 174097 := by
  refine ⟨rfl, rfl, rfl⟩

/-- "In all its `60` layers mHC adds 10.2M degrees of freedom": the connection parameters of the
`27`B model that are not redundant. Attention and MLP layers are counted separately. -/
theorem mhc27B_total : mhcRedundant 4 2560 60 + 10200042 = 60 * innerParams 4 2560 := by
  rfl

/-- "`0.04` percent of the parameters", for `27 · 10⁹` parameters. -/
theorem mhc27B_total_percent : |(10200042 / (27 * 10 ^ 9) * 100 : ℚ) - 0.04| ≤ 0.005 := by
  rw [abs_le]; constructor <;> norm_num

end HyperLatent
