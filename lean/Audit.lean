module

public import AlphaGnd

/-!
# Axiom and Signature Audit for `AlphaGnd`

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Verifies exact type signatures and axiom dependencies for all flagship theorems across the
three modules of `AlphaGnd`. Every audited declaration must depend strictly on a subset of
`[propext, Classical.choice, Quot.sound]` with zero `sorry`, zero `Lean.ofReduceBool`,
and zero warnings.
-/

-- Module 1: AlphaGnd.FirstMomentAndShift
#check @AlphaGnd.descFactorial_config_nat
#print axioms AlphaGnd.descFactorial_config_nat
#check @AlphaGnd.config_count_ratio_eq
#print axioms AlphaGnd.config_count_ratio_eq
#check @AlphaGnd.strict_forbidden_decomp
#print axioms AlphaGnd.strict_forbidden_decomp
#check @AlphaGnd.first_moment_matching_term_factorization
#print axioms AlphaGnd.first_moment_matching_term_factorization
#check @AlphaGnd.n_mul_Bk_eq
#print axioms AlphaGnd.n_mul_Bk_eq
#check @AlphaGnd.phi_exponent_assembly
#print axioms AlphaGnd.phi_exponent_assembly
#check @AlphaGnd.pReg_sub_pBin
#print axioms AlphaGnd.pReg_sub_pBin
#check @AlphaGnd.qReg_div_qBin
#print axioms AlphaGnd.qReg_div_qBin
#check @AlphaGnd.aBin_lt_aReg
#print axioms AlphaGnd.aBin_lt_aReg
#check @AlphaGnd.aReg_sub_aBin_le
#print axioms AlphaGnd.aReg_sub_aBin_le
#check @AlphaGnd.c0_add_t_eq_one
#print axioms AlphaGnd.c0_add_t_eq_one
#check @AlphaGnd.denom_fv_coeff_eq_one
#print axioms AlphaGnd.denom_fv_coeff_eq_one
#check @AlphaGnd.JPoly_order_average_identity
#print axioms AlphaGnd.JPoly_order_average_identity
#check @AlphaGnd.twoClique_overlap_zero
#print axioms AlphaGnd.twoClique_overlap_zero
#check @AlphaGnd.log_R0_poly_eq
#print axioms AlphaGnd.log_R0_poly_eq
#check @AlphaGnd.twoClique_overlap_one
#print axioms AlphaGnd.twoClique_overlap_one
#check @AlphaGnd.log_R1_poly_eq
#print axioms AlphaGnd.log_R1_poly_eq
#check @AlphaGnd.reg_shift_leading_formula
#print axioms AlphaGnd.reg_shift_leading_formula
#check @AlphaGnd.reg_degree_shift_product
#print axioms AlphaGnd.reg_degree_shift_product
#check @AlphaGnd.reg_shift_downward_bounds
#print axioms AlphaGnd.reg_shift_downward_bounds
#check @AlphaGnd.two_sided_slope_of_deriv_bounds
#print axioms AlphaGnd.two_sided_slope_of_deriv_bounds
#check @AlphaGnd.coupling_window_nonempty_iff
#print axioms AlphaGnd.coupling_window_nonempty_iff
#check @AlphaGnd.balanced_coupling_margins_eq
#print axioms AlphaGnd.balanced_coupling_margins_eq
#check @AlphaGnd.balanced_coupling_margins_pos_iff
#print axioms AlphaGnd.balanced_coupling_margins_pos_iff
#check @AlphaGnd.balanced_coupling_benchmark_9_20
#print axioms AlphaGnd.balanced_coupling_benchmark_9_20
#check @AlphaGnd.present_edge_threshold_iff
#print axioms AlphaGnd.present_edge_threshold_iff
#check @AlphaGnd.all_growing_degree_exponent_seam_coverage
#print axioms AlphaGnd.all_growing_degree_exponent_seam_coverage
#check @AlphaGnd.all_growing_degree_discrete_partition
#print axioms AlphaGnd.all_growing_degree_discrete_partition

-- Module 2: AlphaGnd.TruncationAndSecondMoment
#check @AlphaGnd.unrestrictedForbidden_diff
#print axioms AlphaGnd.unrestrictedForbidden_diff
#check @AlphaGnd.strictForbidden_diff
#print axioms AlphaGnd.strictForbidden_diff
#check @AlphaGnd.strict_sub_unrestricted_eq
#print axioms AlphaGnd.strict_sub_unrestricted_eq
#check @AlphaGnd.humpPoly_neg_of_lt_one_third
#print axioms AlphaGnd.humpPoly_neg_of_lt_one_third
#check @AlphaGnd.humpPoly_pos_of_gt_one_third
#print axioms AlphaGnd.humpPoly_pos_of_gt_one_third
#check @AlphaGnd.rCutoff_ratio_le
#print axioms AlphaGnd.rCutoff_ratio_le
#check @AlphaGnd.rCutoff_hump_free
#print axioms AlphaGnd.rCutoff_hump_free
#check @AlphaGnd.truncation_step_ratio_bound
#print axioms AlphaGnd.truncation_step_ratio_bound
#check @AlphaGnd.repaired_threshold_spec
#print axioms AlphaGnd.repaired_threshold_spec
#check @AlphaGnd.range3_overlap_algebraic_factorization
#print axioms AlphaGnd.range3_overlap_algebraic_factorization
#check @AlphaGnd.pow_div_le_exp_div_e
#print axioms AlphaGnd.pow_div_le_exp_div_e
#check @AlphaGnd.FinProb.markov_ge
#print axioms AlphaGnd.FinProb.markov_ge
#check @AlphaGnd.FinProb.cauchy_schwarz
#print axioms AlphaGnd.FinProb.cauchy_schwarz
#check @AlphaGnd.FinProb.paley_zygmund
#print axioms AlphaGnd.FinProb.paley_zygmund
#check @AlphaGnd.FinProb.paley_zygmund_zero
#print axioms AlphaGnd.FinProb.paley_zygmund_zero
#check @AlphaGnd.FinProb.prob_eq_zero_le_var_div_second_moment
#print axioms AlphaGnd.FinProb.prob_eq_zero_le_var_div_second_moment
#check @AlphaGnd.FinProb.prob_eq_zero_le_of_var_ratio
#print axioms AlphaGnd.FinProb.prob_eq_zero_le_of_var_ratio
#check @AlphaGnd.FinProb.prob_eq_zero_of_second_moment_bound
#print axioms AlphaGnd.FinProb.prob_eq_zero_of_second_moment_bound
#check @AlphaGnd.exists_isIndepSet_of_inducedMatchingConfig
#print axioms AlphaGnd.exists_isIndepSet_of_inducedMatchingConfig
#check @AlphaGnd.le_alpha_of_inducedMatchingConfig
#print axioms AlphaGnd.le_alpha_of_inducedMatchingConfig
#check @AlphaGnd.exists_relaxed_config_of_alpha_eq
#print axioms AlphaGnd.exists_relaxed_config_of_alpha_eq
#check @AlphaGnd.one_point_concentration_of_tails
#print axioms AlphaGnd.one_point_concentration_of_tails
#check @AlphaGnd.two_point_concentration_pred
#print axioms AlphaGnd.two_point_concentration_pred
#check @AlphaGnd.two_point_concentration_succ
#print axioms AlphaGnd.two_point_concentration_succ
#check @AlphaGnd.two_point_concentration_master
#print axioms AlphaGnd.two_point_concentration_master

-- Module 3: AlphaGnd.PoissonGumbelAndUltraDense
#check @AlphaGnd.poissonZeroProb_add_pos
#print axioms AlphaGnd.poissonZeroProb_add_pos
#check @AlphaGnd.poissonZeroProb_mem_Ioo
#print axioms AlphaGnd.poissonZeroProb_mem_Ioo
#check @AlphaGnd.poissonZeroProb_strictAnti
#print axioms AlphaGnd.poissonZeroProb_strictAnti
#check @AlphaGnd.gumbel_survival_eq_poisson_pos
#print axioms AlphaGnd.gumbel_survival_eq_poisson_pos
#check @AlphaGnd.gumbelCDF_mem_Ioo
#print axioms AlphaGnd.gumbelCDF_mem_Ioo
#check @AlphaGnd.gumbelCDF_strictMono
#print axioms AlphaGnd.gumbelCDF_strictMono
#check @AlphaGnd.gumbelSurvival_strictAnti
#print axioms AlphaGnd.gumbelSurvival_strictAnti
#check @AlphaGnd.gumbelCDF_eq_iff
#print axioms AlphaGnd.gumbelCDF_eq_iff
#check @AlphaGnd.mul_exp_neg_le_exp_neg_one
#print axioms AlphaGnd.mul_exp_neg_le_exp_neg_one
#check @AlphaGnd.hasDerivAt_gumbelCDF
#print axioms AlphaGnd.hasDerivAt_gumbelCDF
#check @AlphaGnd.gumbelCDF_lipschitz
#print axioms AlphaGnd.gumbelCDF_lipschitz
#check @AlphaGnd.gumbelSurvival_lipschitz
#print axioms AlphaGnd.gumbelSurvival_lipschitz
#check @AlphaGnd.unique_crossing_of_strictAnti
#print axioms AlphaGnd.unique_crossing_of_strictAnti
#check @AlphaGnd.exists_unique_zero_of_strictAnti_continuous
#print axioms AlphaGnd.exists_unique_zero_of_strictAnti_continuous
#check @AlphaGnd.poisson_window_prob_transfer
#print axioms AlphaGnd.poisson_window_prob_transfer
#check @AlphaGnd.isIndepSet_iff_isCliqueSet_compl
#print axioms AlphaGnd.isIndepSet_iff_isCliqueSet_compl
#check @AlphaGnd.alpha_eq_omega_compl
#print axioms AlphaGnd.alpha_eq_omega_compl
#check @AlphaGnd.degree_compl_eq
#print axioms AlphaGnd.degree_compl_eq
#check @AlphaGnd.isRegular_compl_iff
#print axioms AlphaGnd.isRegular_compl_iff
#check @AlphaGnd.even_mul_compl_deg_iff
#print axioms AlphaGnd.even_mul_compl_deg_iff
#check @AlphaGnd.dbar_one_omega_and_alpha_eq_two
#print axioms AlphaGnd.dbar_one_omega_and_alpha_eq_two
#check @AlphaGnd.choose_pow_ge_choose_pow
#print axioms AlphaGnd.choose_pow_ge_choose_pow
#check @AlphaGnd.ultradense_ineq_U1
#print axioms AlphaGnd.ultradense_ineq_U1
#check @AlphaGnd.ultradense_delta_step
#print axioms AlphaGnd.ultradense_delta_step
#check @AlphaGnd.ultradense_upper_drop
#print axioms AlphaGnd.ultradense_upper_drop
#check @AlphaGnd.sum_choose_two_le_choose_two_sum
#print axioms AlphaGnd.sum_choose_two_le_choose_two_sum
#check @AlphaGnd.sum_choose_two_le_of_lt
#print axioms AlphaGnd.sum_choose_two_le_of_lt
#check @AlphaGnd.ultradense_poisson_b_exponent
#print axioms AlphaGnd.ultradense_poisson_b_exponent
#check @AlphaGnd.cycle5_sanity
#print axioms AlphaGnd.cycle5_sanity
#check @AlphaGnd.k33_sanity
#print axioms AlphaGnd.k33_sanity
#check @AlphaGnd.k6MinusMatching_sanity
#print axioms AlphaGnd.k6MinusMatching_sanity
#check @AlphaGnd.cycle5RelaxedWitness_isRelaxed
#print axioms AlphaGnd.cycle5RelaxedWitness_isRelaxed
