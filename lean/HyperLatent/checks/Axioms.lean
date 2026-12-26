import HyperLatent

/-!
# The axioms behind the library

Run it from the folder `lean/`, after `lake build HyperLatent`:

  `lake env lean HyperLatent/checks/Axioms.lean`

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
    unless (`HyperLatent).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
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
#print axioms HyperLatent.mlaLayer_act
#print axioms HyperLatent.ae_exists_normalForm
#print axioms HyperLatent.normalForm_iff
#print axioms HyperLatent.card_fixedEntry
#print axioms HyperLatent.directLayer_act
#print axioms HyperLatent.ae_exists_directNormalForm
#print axioms HyperLatent.card_directFixedEntry
-- the change of basis (2)
#print axioms HyperLatent.residualFam_changeBasis
#print axioms HyperLatent.staticFam_changeBasis
#print axioms HyperLatent.mhcFam_changeBasis
-- Theorem 2
#print axioms HyperLatent.functionalDimension_residual
#print axioms HyperLatent.funDim_residual_none
#print axioms HyperLatent.funDim_residual_rms
-- trainable gains of the latents
#print axioms HyperLatent.mlaLayerGain_eq
#print axioms HyperLatent.ae_funDimOf_residual_gains
#print axioms HyperLatent.ae_funDimOf_static_gains
#print axioms HyperLatent.ae_funDimOf_mhc_gains
#print axioms HyperLatent.funDim_residual_rms_gains
#print axioms HyperLatent.funDim_mhc_gains
-- Theorem 3
#print axioms HyperLatent.exists_identity_mixing
-- Theorem 4
#print axioms HyperLatent.functionalDimension_static
#print axioms HyperLatent.functionalDimension_doublyStochastic
#print axioms HyperLatent.funDim_static_none
#print axioms HyperLatent.funDim_static_rms
#print axioms HyperLatent.funDim_doublyStochastic_none
#print axioms HyperLatent.funDim_doublyStochastic_rms
-- Theorem 5
#print axioms HyperLatent.functionalDimension_mhc
#print axioms HyperLatent.funDim_mhc
-- Theorem 14, Lemmas 15 and 16, the convergence of the Sinkhorn iteration
#print axioms HyperLatent.functionalDimension_mhc_steps
#print axioms HyperLatent.functionalDimension_mhc_end
#print axioms HyperLatent.functionalDimension_mhc_deployed
#print axioms HyperLatent.funDim_mhc_steps
#print axioms HyperLatent.funDim_mhc_end
#print axioms HyperLatent.funDim_mhc_deployed
#print axioms HyperLatent.gateEnds
#print axioms HyperLatent.mem_columnLogits_of_sum_col
#print axioms HyperLatent.tendsto_sinkhornIter
-- Lemma 6, as in the paper and in the form that the theorems use
#print axioms HyperLatent.LayerKind.ae_free_variables
#print axioms HyperLatent.ae_free_sigmoids
#print axioms HyperLatent.FreeOn.exists_finrank_le
#print axioms HyperLatent.exists_scales
#print axioms HyperLatent.freeOn_softmax
#print axioms HyperLatent.exists_freeOn_gateNums
-- Lemmas 7 and 8, Corollary 9, Lemmas 10 to 13
#print axioms HyperLatent.ends
#print axioms HyperLatent.ae_rank_connFamily
#print axioms HyperLatent.ae_rank_connFamilyEnds
#print axioms HyperLatent.range_connFamilyEnds
#print axioms HyperLatent.ae_exists_fixed_weights
#print axioms HyperLatent.LayerKind.ae_rank_seesMatrix
#print axioms HyperLatent.LayerKind.ae_sees
#print axioms HyperLatent.LayerKind.ae_reaches
#print axioms HyperLatent.LayerKind.ae_reaches_rows
#print axioms HyperLatent.LayerKind.exists_freeForm
#print axioms HyperLatent.exists_flat_dense_le
#print axioms HyperLatent.mem_trivialLogits_of_fderiv_sinkhorn
-- Section 5 and Appendix E
#print axioms HyperLatent.no_smaller_model_residual
#print axioms HyperLatent.no_smaller_model_static
#print axioms HyperLatent.no_smaller_model_mhc
#print axioms HyperLatent.no_further_reduction_residual
#print axioms HyperLatent.no_further_reduction_static
#print axioms HyperLatent.no_further_reduction_mhc
#print axioms HyperLatent.funDim_standard_mla
#print axioms HyperLatent.funDim_mla_lt_standard
#print axioms HyperLatent.funDim_mla_lt_standard_heads
#print axioms HyperLatent.funDim_standard_static
#print axioms HyperLatent.funDim_standard_mhc
#print axioms HyperLatent.ae_exists_static_normalForm
#print axioms HyperLatent.ae_exists_static_normalForm_scaled
#print axioms HyperLatent.card_fixed_static
#print axioms HyperLatent.exists_reducedGates
#print axioms HyperLatent.card_fixedGates
#print axioms HyperLatent.ae_exists_reduced_residual
#print axioms HyperLatent.ae_exists_reduced_static
#print axioms HyperLatent.ae_exists_reduced_mhc
#print axioms HyperLatent.card_reduced_residual
#print axioms HyperLatent.card_reduced_static
#print axioms HyperLatent.card_reduced_mhc
#print axioms HyperLatent.ResidualNamed.residualFam_eq
#print axioms HyperLatent.StaticNamed.staticFam_eq
#print axioms HyperLatent.MhcNamed.mhcFam_eq
#print axioms HyperLatent.ae_identifiable_residual
#print axioms HyperLatent.ae_identifiable_static
#print axioms HyperLatent.ae_identifiable_mhc
-- the same for the networks of Theorem 14
#print axioms HyperLatent.no_smaller_model_mhc_steps
#print axioms HyperLatent.no_further_reduction_mhc_steps
#print axioms HyperLatent.no_smaller_model_mhcEnd
#print axioms HyperLatent.no_further_reduction_mhcEnd
#print axioms HyperLatent.ae_exists_reduced_mhc_steps
#print axioms HyperLatent.ae_exists_reduced_mhcEnd
#print axioms HyperLatent.card_reduced_mhc_steps
#print axioms HyperLatent.card_reduced_mhcEnd
#print axioms HyperLatent.StepsNamed.mhcFamWith_eq
#print axioms HyperLatent.EndNamed.mhcEndFam_eq
#print axioms HyperLatent.ae_identifiable_mhc_steps
#print axioms HyperLatent.ae_identifiable_mhcEnd
-- Appendix F
#print axioms HyperLatent.ae_funDimOf_softmaxFam
#print axioms HyperLatent.funDim_softmax_residual
#print axioms HyperLatent.funDim_softmax_static
#print axioms HyperLatent.funDim_softmax_doublyStochastic
#print axioms HyperLatent.funDim_softmax_mhc
#print axioms HyperLatent.funDim_softmax_mhc_steps
#print axioms HyperLatent.funDim_softmax_mhc_end
#print axioms HyperLatent.funDim_softmax_mhc_deployed
#print axioms HyperLatent.funDimOf_add_le_of_product
#print axioms HyperLatent.funDimOf_readStateFam_add_le
#print axioms HyperLatent.ae_funDimOf_residual_zero_le
#print axioms HyperLatent.ae_funDimOf_static_zero_le
#print axioms HyperLatent.ae_funDimOf_mhc_zero_le
#print axioms HyperLatent.ae_funDimOf_mhc_one_stream_zero_le
#print axioms HyperLatent.ae_funDimOf_mhc_steps_zero_le
#print axioms HyperLatent.ae_funDimOf_mhcEnd_zero_le
#print axioms HyperLatent.funDim_dynamic_le
