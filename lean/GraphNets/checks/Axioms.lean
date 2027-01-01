import GraphNets

/-!
# The axioms behind the library

Run it from the folder `lean/`, after `lake build GraphNets`:

  `lake env lean GraphNets/checks/Axioms.lean`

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
    unless (`GraphNets).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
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

-- Section 2, the functional dimension, and Lemma 4
#print axioms GraphNets.funDim_le_finrank_of_factor
#print axioms GraphNets.funDim_le_of_formula
#print axioms GraphNets.le_redundant_of_formula
#print axioms GraphNets.funDim_add_le_of_injective
-- Theorem 1, networks for many graphs
#print axioms GraphNets.ae_funDim_gcnNode
#print axioms GraphNets.gcn_cora
#print axioms GraphNets.ae_funDim_sage
#print axioms GraphNets.sage_reddit
#print axioms GraphNets.funDim_gat
#print axioms GraphNets.gat_proteins
#print axioms GraphNets.ae_funDim_gin
#print axioms GraphNets.gin_molecules
#print axioms GraphNets.ae_funDim_mpnn
#print axioms GraphNets.mpnn_molecules
#print axioms GraphNets.ae_funDim_schnet
#print axioms GraphNets.schnet_qm9
#print axioms GraphNets.ae_funDim_egnn
#print axioms GraphNets.egnn_qm9
#print axioms GraphNets.ae_funDim_graphcast
#print axioms GraphNets.graphcast_numbers
-- Theorem 2, networks in economics
#print axioms GraphNets.ae_funDim_xfraud
#print axioms GraphNets.xfraud_numbers
#print axioms GraphNets.ae_funDim_morpheus
#print axioms GraphNets.morpheus_numbers
#print axioms GraphNets.ae_funDim_multiGin
#print axioms GraphNets.multiGin_numbers
#print axioms GraphNets.ae_funDim_nexus
#print axioms GraphNets.nexus_numbers
#print axioms GraphNets.funDim_rsr
#print axioms GraphNets.rsr_numbers
#print axioms GraphNets.ae_funDim_gdes
#print axioms GraphNets.gdes_numbers
#print axioms GraphNets.ae_funDim_sctgn
#print axioms GraphNets.sctgn_numbers
#print axioms GraphNets.gcn_bitcoin
#print axioms GraphNets.ae_funDim_metamodel
#print axioms GraphNets.metamodel_numbers
-- Theorem 3, networks for one graph
#print axioms GraphNets.exists_directions
#print axioms GraphNets.dof_eq_finrank
#print axioms GraphNets.dof_le_of_probabilities
#print axioms GraphNets.le_redundant_of_probabilities
#print axioms GraphNets.gcn_eq_table
#print axioms GraphNets.dof_gcn_le
#print axioms GraphNets.exists_gcn_eq_linearModel
#print axioms GraphNets.dof_linearModel
#print axioms GraphNets.exists_linearModel_eq_gcn
