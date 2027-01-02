import MoE

/-!
# The axioms behind the library

Run it from the folder `lean/`, after `lake build MoE`:

  `lake env lean MoE/checks/Axioms.lean`

The command goes through all declarations of the library, collects the axioms that each of them
uses, and stops with an error if there is one besides the three of Lean's standard library,
`propext`, `Classical.choice` and `Quot.sound`. A proof that is not finished would show the axiom
`sorryAx`. Then the axioms behind the main statements are printed one by one.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut bad : Array (Name × Array Name) := #[]
  let mut all : Nat := 0
  let mut thms : Nat := 0
  for (c, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? c | continue
    unless (`MoE).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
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

-- every token uses all experts
#print axioms MoE.funDim_residual_moe_none
#print axioms MoE.funDim_residual_moe_rms
#print axioms MoE.funDim_skipless_moe_none
#print axioms MoE.funDim_skipless_moe_rms
#print axioms MoE.funDim_residual_eq_skipless_moe_none
#print axioms MoE.funDim_residual_eq_skipless_moe_rms
-- top-k routing
#print axioms MoE.ae_funDimOn_moe
#print axioms MoE.ae_funDimOn_moe_le
#print axioms MoE.ae_funDimOn_moe_of_covers
#print axioms MoE.ae_funDimOn_moe_skipless
#print axioms MoE.ae_funDimOn_moe_skipless_of_covers
#print axioms MoE.ae_funDimOn_moe_gain
#print axioms MoE.exists_open_full
#print axioms MoE.exists_open_gain
#print axioms MoE.ae_admissible
-- top-k routing at inference and at training
#print axioms MoE.ae_exists_layerInput_mem
#print axioms MoE.ae_allSelected
#print axioms MoE.ae_funDimOn_moe_eq
#print axioms MoE.exists_ae_funDimOn_moe
#print axioms MoE.hasFDerivAt_frozen
#print axioms MoE.funDimOn_frozen
#print axioms MoE.funDimOn_frozen_moe
#print axioms MoE.exists_open_unused
#print axioms MoE.exists_open_funDimOn_lt
#print axioms MoE.ae_funDimOn_moe_skipless_le
#print axioms MoE.ae_funDimOn_moe_gain_le
#print axioms MoE.ae_exists_admissible_skipless
-- language models: a softmax at the end, and one-hot inputs
#print axioms MoE.funDim_residual_moe_softmax
#print axioms MoE.funDim_skipless_moe_softmax
#print axioms MoE.exists_ae_funDimWords_residual
#print axioms MoE.exists_ae_funDimWords_skipless
#print axioms MoE.funDimWords_residual_moe
#print axioms MoE.funDimWords_skipless_moe
#print axioms MoE.funDimWords_moe_gain
#print axioms MoE.funDimWords_residual_moe_of_gated
#print axioms MoE.ae_funDimWords_skiplessFam_le
#print axioms MoE.ae_funDimOn_words_moe_le
#print axioms MoE.ae_funDimOn_words_moe_skipless_le
#print axioms MoE.ae_funDimOn_words_moe_skipless_le_of_wide
-- the reductions
#print axioms MoE.ae_exists_reduced_moe
#print axioms MoE.ae_exists_reduced_moe_skipless
#print axioms MoE.funDim_add_count_moe
#print axioms MoE.funDim_add_count_moe_skipless
#print axioms MoE.no_further_reduction_moe
#print axioms MoE.no_further_reduction_moe_skipless
#print axioms MoE.ae_identifiable_moe
#print axioms MoE.ae_identifiable_moe_skipless
#print axioms MoE.topkMoE_maps
-- the gating rules
#print axioms MoE.finrank_still_softmaxSelected
#print axioms MoE.finrank_still_softmaxAll
#print axioms MoE.finrank_still_sigmoidSelected
