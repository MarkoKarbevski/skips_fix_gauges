import NanoRecord

/-!
# The axioms behind the library

Run it from the folder `lean/`, after `lake build NanoRecord`:

  `lake env lean NanoRecord/checks/Axioms.lean`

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
    unless (`NanoRecord).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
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

-- Lemma "Rows with signs"
#print axioms NanoRecord.signs_iff
#print axioms NanoRecord.signs_diagonal
#print axioms NanoRecord.orthogonal_diagonal
#print axioms NanoRecord.card_not_told_apart_le
-- Lemma "A weight per group"
#print axioms NanoRecord.groups_tfae
#print axioms NanoRecord.exists_subgroup_passesGroups
#print axioms NanoRecord.blockDiagonal_of_isPreconnected
#print axioms NanoRecord.det_block_pos_of_isPreconnected
#print axioms NanoRecord.block_orthogonal
#print axioms NanoRecord.finrank_skewBlockDiagonal
-- Lemma "A row read in slices"
#print axioms NanoRecord.slices_iff
#print axioms NanoRecord.slices_orthogonal
-- Lemma "Leading channels"
#print axioms NanoRecord.leading_iff_fromBlocks
#print axioms NanoRecord.finrank_skew_leading
#print axioms NanoRecord.isCompact_leading
-- Lemma "Normalized and rotated scores"
#print axioms NanoRecord.rotary_eq_zpow
#print axioms NanoRecord.scores_eps_pos
#print axioms NanoRecord.scores_eps_zero
#print axioms NanoRecord.score_mul_orthogonal
#print axioms NanoRecord.score_zero_smul_orthogonal
#print axioms NanoRecord.orthogonal_commute_rotary_iff
#print axioms NanoRecord.exists_subgroup_commute_rotary
#print axioms NanoRecord.finrank_skewCommute
#print axioms NanoRecord.scoresOffset_eps_pos
#print axioms NanoRecord.scoresOffset_eps_zero
#print axioms NanoRecord.scoreOffset_mul_orthogonal
#print axioms NanoRecord.scoreOffset_zero_smul_orthogonal
#print axioms NanoRecord.exists_scores_zero_not_commute
#print axioms NanoRecord.scores_zero_of_isEmpty_pos
#print axioms NanoRecord.scores_zero_of_isEmpty_zero
#print axioms NanoRecord.scores_one_two_eps_pos
#print axioms NanoRecord.scores_one_two_eps_zero
-- Lemma "A projection on the value"
#print axioms NanoRecord.projOut_equivariant_iff
-- Lemma "Capped logits"
#print axioms NanoRecord.softmax_eq_iff
#print axioms NanoRecord.softmax_cap_eq_iff
#print axioms NanoRecord.softmax_cap_eq_iff_of_columns_eq
-- Lemma "A coefficient and its offsets"
#print axioms NanoRecord.offsets_iff
#print axioms NanoRecord.finrank_ker_offsetsMap
#print axioms NanoRecord.finrank_range_offsetsMap
-- Lemma "Tables behind affine coefficients"
#print axioms NanoRecord.tables_iff
#print axioms NanoRecord.tables_fixed_iff
#print axioms NanoRecord.sub_one_mem_fixedDirections_iff
#print axioms NanoRecord.finrank_fixedDirections
#print axioms NanoRecord.isOpen_isUnit_fixedDirections
-- Proposition 1, first sentence: the maps keep the function
#print axioms NanoRecord.forward_congr
#print axioms NanoRecord.forward_S1_layer0
#print axioms NanoRecord.forward_S1_layer1
#print axioms NanoRecord.forward_S1_layer2
#print axioms NanoRecord.forward_S1_layer3
#print axioms NanoRecord.forward_S1_layer5
#print axioms NanoRecord.forward_S1_layer8
#print axioms NanoRecord.forward_S1_layer10
#print axioms NanoRecord.forward_S2a_layer0
#print axioms NanoRecord.forward_S2a_layer5
#print axioms NanoRecord.forward_S2b
#print axioms NanoRecord.forward_S2b_orthogonal
#print axioms NanoRecord.forward_S2c
#print axioms NanoRecord.forward_S2d_layer1
#print axioms NanoRecord.forward_S2d_layer2
#print axioms NanoRecord.forward_S2d_layer8
#print axioms NanoRecord.forward_S2e
#print axioms NanoRecord.forward_S3
#print axioms NanoRecord.forward_S4a
#print axioms NanoRecord.forward_S4b
#print axioms NanoRecord.forward_S5_line1
#print axioms NanoRecord.forward_S5_line2
#print axioms NanoRecord.forward_S5_line3
#print axioms NanoRecord.forward_S5_line4
#print axioms NanoRecord.forward_S5_line5
#print axioms NanoRecord.forward_S5_line5_layer8
#print axioms NanoRecord.forward_S5_line5_layer9
#print axioms NanoRecord.forward_S5_line6
#print axioms NanoRecord.forward_S5_line7_layer3
#print axioms NanoRecord.forward_S5_line7_layer10
#print axioms NanoRecord.forward_S5_line8
#print axioms NanoRecord.forward_S5_line9
#print axioms NanoRecord.forward_S5_line9'
#print axioms NanoRecord.forward_S5_line10
#print axioms NanoRecord.forward_S5_line11
#print axioms NanoRecord.forward_S5_line12
#print axioms NanoRecord.forward_S5_line13
#print axioms NanoRecord.forward_S5_line14
#print axioms NanoRecord.forward_S5_line15
#print axioms NanoRecord.forward_S5_line16
#print axioms NanoRecord.forward_S5_line17
#print axioms NanoRecord.forward_S5_last
-- Proposition 1, second sentence: the tangent directions are independent
#print axioms NanoRecord.isLinearMap_tangentFun
#print axioms NanoRecord.symCount_record
#print axioms NanoRecord.symCount_eq_sum
#print axioms NanoRecord.symCountItems_record
#print axioms NanoRecord.finrank_dirs
#print axioms NanoRecord.finrank_dirs_record
#print axioms NanoRecord.tangent_injective
#print axioms NanoRecord.finrank_range_tangent
#print axioms NanoRecord.ae_generic
#print axioms NanoRecord.ae_tangent_injective
#print axioms NanoRecord.tangentFun_eq_sum
#print axioms NanoRecord.velocity_S1
#print axioms NanoRecord.velocity_S2a
#print axioms NanoRecord.velocity_S2b
#print axioms NanoRecord.velocity_S2b_orthogonal
#print axioms NanoRecord.velocity_S2c
#print axioms NanoRecord.velocity_S2d
#print axioms NanoRecord.velocity_S2d_layers28
#print axioms NanoRecord.velocity_S2e
#print axioms NanoRecord.velocity_S3
#print axioms NanoRecord.velocity_L1
#print axioms NanoRecord.velocity_L2
#print axioms NanoRecord.velocity_L3
#print axioms NanoRecord.velocity_L4
#print axioms NanoRecord.velocity_L5
#print axioms NanoRecord.velocity_L6
#print axioms NanoRecord.velocity_L7a
#print axioms NanoRecord.velocity_L7b
#print axioms NanoRecord.velocity_L8
#print axioms NanoRecord.velocity_L10
#print axioms NanoRecord.velocity_L11
#print axioms NanoRecord.velocity_L12
#print axioms NanoRecord.velocity_L13
#print axioms NanoRecord.velocity_L14
#print axioms NanoRecord.velocity_L15
#print axioms NanoRecord.velocity_L16
#print axioms NanoRecord.velocity_L17
#print axioms NanoRecord.velocity_S4a
#print axioms NanoRecord.velocity_S4b
#print axioms NanoRecord.velocity_L9
#print axioms NanoRecord.velocity_L18
#print axioms NanoRecord.forward_unread
#print axioms NanoRecord.Params.HasVelocity.hasDerivAt_chart
#print axioms NanoRecord.fderiv_tangent_eq_zero
#print axioms NanoRecord.fderiv_tangent_eq_zero_of_orthogonal
#print axioms NanoRecord.finrank_range_fderiv_add_le
#print axioms NanoRecord.finrank_range_fderiv_add_le_of_differentiable
#print axioms NanoRecord.ae_finrank_range_fderiv_add_le
#print axioms NanoRecord.differentiableAt_forward
#print axioms NanoRecord.differentiableAt_forward_batch
#print axioms NanoRecord.ae_rank_jacobian_le
#print axioms NanoRecord.ae_rank_jacobian_le_record
#print axioms NanoRecord.isLinearMap_only
#print axioms NanoRecord.finrank_range_only
#print axioms NanoRecord.finrank_tangent_item
#print axioms NanoRecord.ae_finrank_tangent_item
#print axioms NanoRecord.isOpen_valuesAbove
#print axioms NanoRecord.exists_valuesAbove
#print axioms NanoRecord.measure_valuesAbove_pos
#print axioms NanoRecord.signsTwoY₀_le
#print axioms NanoRecord.ae_finrank_signsTwoY
