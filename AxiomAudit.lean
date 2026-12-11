import Erdos538

example : ∀ r : ℕ, 2 ≤ r →
    Asymptotics.IsEquivalent Filter.atTop (Erdos538.maxMass r) (Erdos538.erdos_538.answer r) :=
  Erdos538.erdos_538

/-- info: 'Erdos538.erdos_538' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.erdos_538
/-- info: 'Erdos538.erdos_538_quantitative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.erdos_538_quantitative
/-- info: 'Erdos538.main_package' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.main_package
/-- info: 'Erdos538.cCoeff_eq_normalized_deg_polyI' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.cCoeff_eq_normalized_deg_polyI
/-- info: 'Erdos538.turanLim_antitone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.turanLim_antitone
/-- info: 'Erdos538.one_div_two_mul_sq_le_turanLim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.one_div_two_mul_sq_le_turanLim
/-- info: 'Erdos538.turanLim_le_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.turanLim_le_div
/-- info: 'Erdos538.weighted_simplex_sum_le_turanLim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.weighted_simplex_sum_le_turanLim
/-- info: 'Erdos538.cCoeff_mul_le_turanLim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.cCoeff_mul_le_turanLim
/-- info: 'Erdos538.turanLim_le_cCoeff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.turanLim_le_cCoeff
/-- info: 'Erdos538.maxMass_div_harmonic_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.maxMass_div_harmonic_le
/-- info: 'Erdos538.harmonic_turanLim_le_maxMass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.harmonic_turanLim_le_maxMass
/-- info: 'Erdos538.smoothedTuranShift_le_maxMass_div_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.smoothedTuranShift_le_maxMass_div_harmonic
/-- info: 'Erdos538.poisson_upper_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.poisson_upper_tail
/-- info: 'Erdos538.poisson_lower_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.poisson_lower_tail
/-- info: 'Erdos538.smoothedTuran_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.smoothedTuran_lower_bound
/-- info: 'Erdos538.smoothedTuranShift_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.smoothedTuranShift_approx
/-- info: 'Erdos538.entireF_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.entireF_pos
/-- info: 'Erdos538.exp_neg_mul_entireF_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.exp_neg_mul_entireF_approx
/-- info: 'Erdos538.deltaErr_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.deltaErr_tendsto_zero
/-- info: 'Erdos538.one_div_le_deltaErr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.one_div_le_deltaErr
/-- info: 'Erdos538.maxMass_eq_harmonic_of_lt_firstLossThreshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.maxMass_eq_harmonic_of_lt_firstLossThreshold
/-- info: 'Erdos538.maxMass_firstLossThreshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.maxMass_firstLossThreshold
/-- info: 'Erdos538.firstLossThreshold_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.firstLossThreshold_two
/-- info: 'Erdos538.firstLossThreshold_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.firstLossThreshold_three
/-- info: 'Erdos538.firstLossThreshold_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.firstLossThreshold_four
/-- info: 'Erdos538.maxMass_two_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.maxMass_two_fifteen
/-- info: 'Erdos538.mertens_first_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.mertens_first_bounded
/-- info: 'Erdos538.mertens_second_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.mertens_second_bounded
/-- info: 'Erdos538.harmonicReal_sub_log_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.harmonicReal_sub_log_bounded
/-- info: 'Erdos538.harmonicReal_mul_exp_neg_log_log_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.harmonicReal_mul_exp_neg_log_log_tendsto
/-- info: 'Erdos538.middleMass_sub_log_log_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.middleMass_sub_log_log_le
/-- info: 'Erdos538.middlePrimes_sum_log_div_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.middlePrimes_sum_log_div_sub_one
/-- info: 'Erdos538.middlePrimes_sum_inv_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Erdos538.middlePrimes_sum_inv_sq
