import LinearHybrid.Numbers
import LSTM.MainWords
import LSTM.Mlstm

/-!
# The numbers of the paper

Paper, **Table 2** (Redundant parameters of published networks), the first three rows and the row of
xLSTM 7B: the formulas of Theorem 5 and Proposition 4 "at the sizes that the papers state, with one
bias per gate and a bias in the readout. Medium and Large LSTM have a vocabulary of `10,000` words,
and `19.8M` and `66.0M` parameters. BIG LSTM has recurrent projections, `793,471` words and `1.78B`
parameters. […] The percentages of the recurrent layers count the parameters that the reductions
remove there. For xLSTM 7B we have `H = 8`, `d_k = 256` and `d_v = 512`, so `561,152` of the
`67,178,512` parameters of a layer are redundant." (Appendix F). The three LSTM networks have no
skips and no normalization.

The number of all parameters of xLSTM 7B is the published one, and is not derived here. The other
rows count symmetries of networks that this library does not have: GNMT, ELMo and the speech
recognizer have further parts beside their LSTM layers, and the layers of AWD-LSTM have different
widths.

* `redundant`: the number of redundant parameters in Theorem 5.
* `table2_medium`, `table2_large`, `table2_big`, `table2_xlstm`: these rows of Table 2.
* `softmax_same_width`: "in a softmax attention layer with heads of the same width `d_v` it would be
  `6.25` percent."
-/

namespace LSTM

open LinearHybrid (Rounds)

/-- **The number of redundant parameters in Theorem 5,** without normalization: the bracket behind
the functional dimension in `funDimWords_languageModel_none`. -/
noncomputable def redundant (d : ℕ) {L : ℕ} (layers : Fin L → Layer) (skips : Fin L → Skip) : ℕ :=
  (numFree layers skips - 1) * d ^ 2 + ∑ ℓ, (layers ℓ).numSlstm d + (d ^ 2 + d) + (d + 1)

/-- Two plain LSTM layers without skips have one free segment. -/
theorem redundant_two_plain (d : ℕ) :
    redundant d (fun _ : Fin 2 => .lstm false) (fun _ => .none) = d ^ 2 + d + (d + 1) := by
  have h1 : numFree (fun _ : Fin 2 => .lstm false) (fun _ => .none) = 1 :=
    freeSegments_of_plain (fun _ => trivial) fun _ h => by cases h
  simp [redundant, h1, Layer.numSlstm]

/-- Two projected LSTM layers without skips have three free segments. -/
theorem redundant_two_projected (d n : ℕ) :
    redundant d (fun _ : Fin 2 => .projectedLstm n true false) (fun _ => .none)
      = 3 * d ^ 2 + d + (d + 1) := by
  have h1 : numFree (fun _ : Fin 2 => .projectedLstm n true false) (fun _ => .none) = 3 :=
    freeSegments_of_projected (fun _ h => h) fun _ h => by cases h
  simp only [redundant, h1, Layer.numSlstm, Finset.sum_const_zero]
  ring

/-- **Table 2, Medium LSTM:** two plain layers of `650` cells. All but `651` of the redundant
parameters are removed in the layers. -/
theorem table2_medium :
    numWordParams 650 10000 10000 true (fun _ : Fin 2 => .lstm false) (fun _ => .none) = 19775200
      ∧ redundant 650 (fun _ : Fin 2 => .lstm false) (fun _ => .none) = 423801
      ∧ Rounds (100 * (423801 - 651) / (2 * (Layer.lstm false).numParams 650 : ℕ)) 6.25 2
      ∧ Rounds (100 * 423801 / 19775200) 2.14 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [numWordParams, Layer.numParams, Skip.numParams]
  · rw [redundant_two_plain]
    norm_num
  · norm_num [Rounds, Layer.numParams, abs_le]
  · norm_num [Rounds, abs_le]

/-- **Table 2, Large LSTM:** two plain layers of `1500` cells. All but `1501` of the redundant
parameters are removed in the layers. -/
theorem table2_large :
    numWordParams 1500 10000 10000 true (fun _ : Fin 2 => .lstm false) (fun _ => .none) = 66022000
      ∧ redundant 1500 (fun _ : Fin 2 => .lstm false) (fun _ => .none) = 2253001
      ∧ Rounds (100 * (2253001 - 1501) / (2 * (Layer.lstm false).numParams 1500 : ℕ)) 6.25 2
      ∧ Rounds (100 * 2253001 / 66022000) 3.41 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [numWordParams, Layer.numParams, Skip.numParams]
  · rw [redundant_two_plain]
    norm_num
  · norm_num [Rounds, Layer.numParams, abs_le]
  · norm_num [Rounds, abs_le]

/-- **Table 2, BIG LSTM:** two layers of `8192` cells with recurrent projections to width `1024`.
All but `1025` of the redundant parameters are removed in the layers. -/
theorem table2_big :
    numWordParams 1024 793471 793471 true (fun _ : Fin 2 => .projectedLstm 8192 true false)
        (fun _ => .none) = 1776882559
      ∧ redundant 1024 (fun _ : Fin 2 => .projectedLstm 8192 true false) (fun _ => .none) = 3147777
      ∧ Rounds (100 * (3147777 - 1025)
        / (2 * (Layer.projectedLstm 8192 true false).numParams 1024 : ℕ)) 2.08 2
      ∧ Rounds (100 * 3147777 / 1776882559) 0.18 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [numWordParams, Layer.numParams, Skip.numParams]
  · rw [redundant_two_projected]
    norm_num
  · norm_num [Rounds, Layer.numParams, abs_le]
  · norm_num [Rounds, abs_le]

/-- **Table 2, xLSTM 7B:** `32` mLSTM layers with `8` heads, keys of width `256` and values of width
`512`, for hidden states of width `4096`. Proposition 4 counts `H (d_k² + d + d_v)` redundant
parameters in one layer. The model has `6,865,424,896` parameters. -/
theorem table2_xlstm :
    Module.finrank ℝ (MlstmWts (Fin 4096) (Fin 8) (Fin 256) (Fin 512)) = 67178512
      ∧ 8 * (256 ^ 2 + 4096 + 512) = 561152 ∧ 32 * 561152 = 17956864
      ∧ Rounds (100 * 561152 / 67178512) 0.84 2
      ∧ Rounds (100 * 17956864 / 6865424896) 0.26 2 := by
  refine ⟨?_, by norm_num, by norm_num, ?_, ?_⟩
  · rw [finrank_mlstmWts]
    simp only [Fintype.card_fin]
  · norm_num [Rounds, abs_le]
  · norm_num [Rounds, abs_le]

/-- **"[…] in a softmax attention layer with heads of the same width `d_v` it would be `6.25`
percent":** with `H d_v = d` it has `4 d²` parameters, `2 H d_v²` of them redundant, the changes of
basis between queries and keys and between values and outputs. -/
theorem softmax_same_width : (100 * (2 * 8 * 512 ^ 2) / (4 * 4096 ^ 2) : ℚ) = 6.25 := by
  norm_num

end LSTM
