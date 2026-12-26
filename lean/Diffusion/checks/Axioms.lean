import Diffusion

/-!
# The axioms behind the main statements

Run `lake env lean Diffusion/checks/Axioms.lean` after `lake build Diffusion`. Every line must show
only `propext`, `Classical.choice` and `Quot.sound`.
-/

#print axioms Diffusion.isSignedPerm_of_scales
#print axioms Diffusion.isSignedPerm_of_scales_eq
#print axioms Diffusion.exists_scales_of_isSignedPerm
#print axioms Diffusion.isSignedPerm_of_gates
#print axioms Diffusion.isSignedPerm_of_gates_eq
#print axioms Diffusion.exists_gates_of_isSignedPerm
#print axioms Diffusion.exists_perm_of_scales_layerNorm
#print axioms Diffusion.diagonals
#print axioms Diffusion.modEval_eq
#print axioms Diffusion.Design.finrank_params
#print axioms Diffusion.Design.theorem2
#print axioms Diffusion.Design.theorem2_one
#print axioms Diffusion.Design.corollary3_one
#print axioms Diffusion.Design.corollary3_two
#print axioms Diffusion.Design.corollary3_second
#print axioms Diffusion.Design.finrank_adaWts
#print axioms Diffusion.Design.finrank_qwenWts
#print axioms Diffusion.Design.theorem4_one
#print axioms Diffusion.Design.theorem4_one_qwen
#print axioms Diffusion.Design.theorem4_two
#print axioms Diffusion.Design.theorem4_two_qwen
#print axioms Diffusion.Admissible.ae_funDimOn
#print axioms Diffusion.Admissible.ae_funDimOn_one
#print axioms Diffusion.Admissible.ae_funDimOn_times
#print axioms Diffusion.Admissible.ae_funDimOn_comp
#print axioms Diffusion.exists_linearIndependent_pathway
#print axioms Diffusion.eq_zero_of_specialWts
#print axioms Diffusion.exists_times_pathway
#print axioms Diffusion.generically_linearIndependent_pathway
#print axioms Diffusion.generically_linearIndependent_noBias
#print axioms Diffusion.exists_times_sinh
#print axioms Diffusion.five_coordinates
#print axioms Diffusion.scores
#print axioms Diffusion.scores_plain
#print axioms Diffusion.separatesPlanes_of_cos_ne
#print axioms Diffusion.Qwen21.Design.ae_exists_reduced
#print axioms Diffusion.Qwen21.Design.card_entry
#print axioms Diffusion.Qwen21.Design.card_fixed
#print axioms Diffusion.Qwen21.params_released
#print axioms Diffusion.Qwen21.redundant_released
#print axioms Diffusion.QwenImage.ae_exists_reduced
#print axioms Diffusion.QwenImage.card_entry
#print axioms Diffusion.QwenImage.card_fixed
#print axioms Diffusion.QwenImage.params_released
#print axioms Diffusion.QwenImage.redundant_released
#print axioms Diffusion.Wan.ae_exists_reduced
#print axioms Diffusion.Wan.card_entry
#print axioms Diffusion.Wan.card_fixed
#print axioms Diffusion.Wan.params_releasedA14B
#print axioms Diffusion.Wan.redundant_releasedA14B
#print axioms Diffusion.Wan.params_released5B
#print axioms Diffusion.Wan.redundant_released5B
#print axioms Diffusion.score_eq_zero
#print axioms Diffusion.normFlat_affine
#print axioms Diffusion.exists_antisymmetric
#print axioms Diffusion.exists_rotation
#print axioms Diffusion.unit_flat
#print axioms Diffusion.units_two_timesteps
#print axioms Diffusion.heads_flat
#print axioms Diffusion.eq_zero_of_heads
#print axioms Diffusion.exists_common
#print axioms Diffusion.exists_rescaling
#print axioms Diffusion.exists_head_symmetry
#print axioms Diffusion.scores_of_self
#print axioms Diffusion.fderiv_qkScore_rescaled
#print axioms Diffusion.geluLike_tanhGelu
#print axioms Diffusion.geluLike_gelu
#print axioms Diffusion.text_rigid
#print axioms Diffusion.Qwen21.Design.theorem5
#print axioms Diffusion.Qwen21.Design.ae_funDimOn_add_redundant_le
#print axioms Diffusion.Qwen21.inScope_released
#print axioms Diffusion.Qwen21.nonempty_rich_textImage
#print axioms Diffusion.Qwen21.Design.hasDerivAt_eval
#print axioms Diffusion.Qwen21.Design.outDir_eq_zero_iff
#print axioms Diffusion.Qwen21.Design.tendsto_fderiv_eval
#print axioms Diffusion.Qwen21.Design.exists_finrank_flatOn_le
#print axioms Diffusion.Qwen21.Design.ae_freeAt
#print axioms Diffusion.Qwen21.Design.generically_good
#print axioms Diffusion.Qwen21.Design.later_heads
#print axioms Diffusion.Qwen21.Design.later_units
#print axioms Diffusion.Qwen21.Design.first_rigid
#print axioms Diffusion.Qwen21.Design.eq_zero_of_freeFlat
#print axioms Diffusion.Qwen21.Design.finrank_le_of_freeFlat
