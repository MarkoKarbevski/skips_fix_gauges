import LinearHybrid

/-!
# The axioms behind the library

Run it from the folder `lean/`, after `lake build LinearHybrid`:

  `lake env lean LinearHybrid/checks/Axioms.lean`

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
    unless (`LinearHybrid).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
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

-- Proposition 1
#print axioms LinearHybrid.memory_changeOfBasis
#print axioms LinearHybrid.readout_changeOfBasis_iff
#print axioms LinearHybrid.basisChanges_scalar
#print axioms LinearHybrid.basisChanges_rotation
#print axioms LinearHybrid.basisChanges_diagonal
#print axioms LinearHybrid.basisChanges_delta
#print axioms LinearHybrid.basisChanges_delta_diagonal
#print axioms LinearHybrid.groupDim_scalar
#print axioms LinearHybrid.groupDim_rotation
#print axioms LinearHybrid.groupDim_diagonal
#print axioms LinearHybrid.groupDim_delta
#print axioms LinearHybrid.groupDim_delta_diagonal
-- Proposition 2, the maps
#print axioms LinearHybrid.deltaCore_scaleChannels
#print axioms LinearHybrid.mamba2Core_scaleChannels
#print axioms LinearHybrid.gated_scaleGains
#print axioms LinearHybrid.gatedNorm_scaleGains
#print axioms LinearHybrid.mamba3_scaleValues
#print axioms LinearHybrid.Forget.perChannel_changeFactors
#print axioms LinearHybrid.Forget.bounded_changeFactors
#print axioms LinearHybrid.Forget.bounded_scale
#print axioms LinearHybrid.Gate.lowRank_changeFactors
#print axioms LinearHybrid.deltaCore_congr_forget
#print axioms LinearHybrid.mamba3Core_scaleGains
#print axioms LinearHybrid.softmaxCore_scaleGains
#print axioms LinearHybrid.gatedSoftmax_scaleValues
-- Proposition 2, the exact reduction
#print axioms LinearHybrid.HybridLayer.generically_exists_reduced
#print axioms LinearHybrid.HybridLayer.count_entries
#print axioms LinearHybrid.HybridLayer.distinct_entries
-- Theorem 3
#print axioms LinearHybrid.funDim_hybrid
#print axioms LinearHybrid.funDim_hybrid_none
#print axioms LinearHybrid.funDim_hybrid_rms
#print axioms LinearHybrid.finrank_hybridParams
-- Theorem 4 and Corollary 5
#print axioms LinearHybrid.funDim_skipless
#print axioms LinearHybrid.funDim_skipless_none
#print axioms LinearHybrid.funDim_skipless_rms
#print axioms LinearHybrid.funDim_residual_eq_skipless_none
#print axioms LinearHybrid.funDim_residual_eq_skipless_rms
-- Proposition 9 and Theorem 10
#print axioms LinearHybrid.funDim_hybrid_softmax
#print axioms LinearHybrid.funDim_hybrid_softmax_none
#print axioms LinearHybrid.funDim_hybrid_softmax_rms
#print axioms LinearHybrid.funDim_skipless_softmax
#print axioms LinearHybrid.funDim_skipless_softmax_none
#print axioms LinearHybrid.funDim_skipless_softmax_rms
#print axioms LinearHybrid.funDimWords_hybrid
#print axioms LinearHybrid.funDimWords_hybrid_none
#print axioms LinearHybrid.funDimWords_hybrid_rms
#print axioms LinearHybrid.funDimWords_eq_funDimOf_hybrid
-- Lemma 7
#print axioms LinearHybrid.HybridLayer.oneLayer
#print axioms LinearHybrid.HybridLayer.free_extends
#print axioms LinearHybrid.HybridLayer.finrank_still
-- Lemma 6, the properties of one layer that the theorems use, and Lemma 8
#print axioms LinearHybrid.freeNumbers
#print axioms LinearHybrid.finrank_iInf_ker_le_of_freeNumbers
#print axioms LinearHybrid.HybridLayer.hasSymmetries
#print axioms LinearHybrid.HybridLayer.isolated
#print axioms LinearHybrid.HybridLayer.chained
#print axioms LinearHybrid.gains
#print axioms LinearHybrid.ae_gains
-- Section 6 and Appendix C
#print axioms LinearHybrid.ae_exists_reduced_hybrid
#print axioms LinearHybrid.ae_exists_reduced_hybrid_skipless
#print axioms LinearHybrid.count_hybridEntries
#print axioms LinearHybrid.count_hybridSkiplessEntries
#print axioms LinearHybrid.distinct_hybridEntries
#print axioms LinearHybrid.distinct_hybridSkiplessEntries
#print axioms LinearHybrid.funDim_add_count_hybrid
#print axioms LinearHybrid.funDim_add_count_hybrid_skipless
#print axioms LinearHybrid.no_further_reduction_hybrid
#print axioms LinearHybrid.no_further_reduction_hybrid_skipless
#print axioms LinearHybrid.no_smaller_model_hybrid
#print axioms LinearHybrid.no_smaller_model_hybrid_skipless
#print axioms LinearHybrid.funDim_eq_add_of_params_eq
-- Table 2 and the numbers of Section 6
#print axioms LinearHybrid.table2_standard
#print axioms LinearHybrid.table2_qwen3Next
#print axioms LinearHybrid.table2_qwen3Next_softmax
#print axioms LinearHybrid.table2_qwen35
#print axioms LinearHybrid.table2_kimiLinear
#print axioms LinearHybrid.table2_kimiK3
#print axioms LinearHybrid.table2_nemotron
#print axioms LinearHybrid.table2_mamba3
#print axioms LinearHybrid.kimiLinear_lowRank
#print axioms LinearHybrid.difference_qwen3Next
#print axioms LinearHybrid.skip_qwen3Next
#print axioms LinearHybrid.table2_inScope
-- Appendix B.1, the second write of Mamba-3
#print axioms LinearHybrid.readout_changeOfBasis_mamba3
-- local identifiability
#print axioms LinearHybrid.HybridLayer.Inside.out_eq
#print axioms LinearHybrid.HybridLayer.generically_surface
#print axioms LinearHybrid.HybridNamed.residualFam_eq
#print axioms LinearHybrid.HybridSkiplessNamed.skiplessFam_eq
#print axioms LinearHybrid.ae_identifiable_hybrid
#print axioms LinearHybrid.ae_identifiable_hybrid_skipless
