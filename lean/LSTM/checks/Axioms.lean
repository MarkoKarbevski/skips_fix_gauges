import LSTM

/-!
# The axioms behind the library

Run it from the folder `lean/`, after `lake build LSTM`:

  `lake env lean LSTM/checks/Axioms.lean`

The command goes through all declarations of the library, collects the axioms that each of them
uses, and stops with an error if there is one besides the three of Lean's standard library,
`propext`, `Classical.choice` and `Quot.sound`. A proof that is not finished would show the axiom
`sorryAx`. Then the axioms behind the statements of the paper are printed one by one.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut bad : Array (Name × Array Name) := #[]
  let mut all : Nat := 0
  let mut thms : Nat := 0
  for (c, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? c | continue
    unless (`LSTM).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    all := all + (1 : Nat)
    if info.isTheorem then thms := thms + (1 : Nat)
    let axs ← liftCoreM (Lean.collectAxioms c)
    let extra := axs.filter fun a =>
      !(#[``propext, ``Classical.choice, ``Quot.sound].contains a)
    if extra.size > 0 then bad := bad.push (c, extra)
  if bad.size > 0 then
    throwError "declarations with other axioms: {bad}"
  logInfo m!"{all} declarations, {thms} of them theorems (those that Lean generates included): {
    ""}no axiom besides propext, Classical.choice and Quot.sound"

-- Theorem 1
#print axioms LSTM.funDim_lstm_none
#print axioms LSTM.funDim_lstm_rms
-- Corollary 2
#print axioms LSTM.funDim_identity_eq_plain
#print axioms LSTM.funDim_identity_eq_projected
-- Proposition 3
#print axioms LSTM.funDim_recurrent_none
#print axioms LSTM.funDim_recurrent_rms
-- Proposition 4
#print axioms LSTM.mlstm_changeKeys
#print axioms LSTM.mlstm_shiftValues
#print axioms LSTM.mlstm_scaleGains
#print axioms LSTM.generically_mlstm_symmetries
#print axioms LSTM.ae_funDimOf_mlstm_le
-- Theorem 5
#print axioms LSTM.funDimWords_languageModel_none
#print axioms LSTM.funDimWords_languageModel_rms
-- Proposition 8 (a) and (c)
#print axioms LSTM.exists_funDimWords
-- Proposition 8 (b) and (c)
#print axioms LSTM.exists_funDimWords_skip
-- Proposition 9
#print axioms LSTM.exists_funDimWords_tied
#print axioms LSTM.exists_funDimWords_tied_identity
#print axioms LSTM.exists_funDimWords_tied_table
-- Lemma 7
#print axioms LSTM.freeLstm_extends
#print axioms LSTM.freeGru_extends
#print axioms LSTM.freeSlstm_extends
#print axioms LSTM.lstm_oneLayer
#print axioms LSTM.gru_oneLayer
#print axioms LSTM.slstm_oneLayer
-- the maps (3) keep the function
#print axioms LSTM.Named.network_eq
-- Appendix D, the exact reductions
#print axioms LSTM.count_reducedEntries
#print axioms LSTM.distinct_reducedEntries
#print axioms LSTM.ae_exists_reduced
#print axioms LSTM.funDim_add_count_reduced
#print axioms LSTM.exists_content_eq_one
#print axioms LSTM.exists_content_triangular
#print axioms LSTM.exists_content_words_none
#print axioms LSTM.exists_content_words_rms
#print axioms LSTM.languageModel_subtract
#print axioms LSTM.count_languageModelEntries
#print axioms LSTM.distinct_languageModelEntries
#print axioms LSTM.ae_exists_reduced_languageModel
#print axioms LSTM.exists_funDimWords_add_count
-- Section 6, no lossless reduction goes further
#print axioms LSTM.no_further_reduction
#print axioms LSTM.no_smaller_model
#print axioms LSTM.exists_funDimWords_languageModel
#print axioms LSTM.no_further_reduction_words
#print axioms LSTM.no_smaller_model_words
-- Section 6, local identifiability
#print axioms LSTM.ae_identifiable
#print axioms LSTM.ae_isolated_plain
-- Table 2
#print axioms LSTM.table2_medium
#print axioms LSTM.table2_large
#print axioms LSTM.table2_big
#print axioms LSTM.table2_xlstm
