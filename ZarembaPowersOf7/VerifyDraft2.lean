/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

import ZarembaPowersOf7

-- Defs.lean (100% of public theorems)
#print axioms ZarembaPowersOf7.Mat2N.one_mul
#print axioms ZarembaPowersOf7.Mat2N.mul_one
#print axioms ZarembaPowersOf7.Mat2N.mul_assoc
#print axioms ZarembaPowersOf7.Mat2N.transpose_one
#print axioms ZarembaPowersOf7.Mat2N.transpose_M
#print axioms ZarembaPowersOf7.Mat2N.transpose_mul
#print axioms ZarembaPowersOf7.Mat2N.M_zero_merge
#print axioms ZarembaPowersOf7.Mat2Z.one_mul
#print axioms ZarembaPowersOf7.Mat2Z.mul_one
#print axioms ZarembaPowersOf7.Mat2Z.mul_assoc
#print axioms ZarembaPowersOf7.Mat2Z.det_one
#print axioms ZarembaPowersOf7.Mat2Z.det_M
#print axioms ZarembaPowersOf7.Mat2Z.det_mul
#print axioms ZarembaPowersOf7.Mat2Z.transpose_one
#print axioms ZarembaPowersOf7.Mat2Z.transpose_M
#print axioms ZarembaPowersOf7.Mat2Z.transpose_mul
#print axioms ZarembaPowersOf7.Mat2Z.M_zero_merge
#print axioms ZarembaPowersOf7.Mat2N.toZ_one
#print axioms ZarembaPowersOf7.Mat2N.toZ_M
#print axioms ZarembaPowersOf7.Mat2N.toZ_mul
#print axioms ZarembaPowersOf7.Mat2N.toZ_transpose
#print axioms ZarembaPowersOf7.wordFirstCol_eq_wordMatN
#print axioms ZarembaPowersOf7.wordMatN_append
#print axioms ZarembaPowersOf7.wordMatZ_append
#print axioms ZarembaPowersOf7.wordMatN_toZ
#print axioms ZarembaPowersOf7.wordMatN_reverse
#print axioms ZarembaPowersOf7.det_wordMatZ
#print axioms ZarembaPowersOf7.det_wordMatN
#print axioms ZarembaPowersOf7.coprime_wordMatN_firstCol
#print axioms ZarembaPowersOf7.coprime_wordMatN_topRow
#print axioms ZarembaPowersOf7.getLastD_singleton_nat
#print axioms ZarembaPowersOf7.getLastD_append_singleton
#print axioms ZarembaPowersOf7.getLastD_append_cons_nat
#print axioms ZarembaPowersOf7.maxList_append
#print axioms ZarembaPowersOf7.maxList_reverse
#print axioms ZarembaPowersOf7.maxList_le_iff
#print axioms ZarembaPowersOf7.le_maxList_of_mem
#print axioms ZarembaPowersOf7.maxList_eq_zero_of_nil
#print axioms ZarembaPowersOf7.oddPart_mul_two_pow
#print axioms ZarembaPowersOf7.odd_oddPart
#print axioms ZarembaPowersOf7.oddPart_mul_pow_two
#print axioms ZarembaPowersOf7.wordMatN_pos_bounds
#print axioms ZarembaPowersOf7.wordMatN_pos_c_pos
#print axioms ZarembaPowersOf7.wordMatN_pos_c_lt_a_of_canonical
#print axioms ZarembaPowersOf7.wordMatN_pos_c_lt_a_of_a_ge_two
#print axioms ZarembaPowersOf7.wordMatN_pos_b_bounds
#print axioms ZarembaPowersOf7.cfVal_eq_wordMatN
#print axioms ZarembaPowersOf7.cfEuclidAux_step
#print axioms ZarembaPowersOf7.cfEuclid_of_canonical
#print axioms ZarembaPowersOf7.wordMatN_cfEuclidAux
#print axioms ZarembaPowersOf7.wordMatN_cfEuclid
#print axioms ZarembaPowersOf7.wordMatN_normalizeZerosAux
#print axioms ZarembaPowersOf7.wordMatN_normalizeZeros
#print axioms ZarembaPowersOf7.normalizeZeros_of_pos
#print axioms ZarembaPowersOf7.wordFirstCol_mergeTrailingOnesRev
#print axioms ZarembaPowersOf7.wordFirstCol_canonicalize
#print axioms ZarembaPowersOf7.wordMatN_firstCol_canonicalize
#print axioms ZarembaPowersOf7.canonicalize_of_isCanonical
#print axioms ZarembaPowersOf7.posWord_eq_canonical_or_other
#print axioms ZarembaPowersOf7.canonicalize_eq_cfEuclid
#print axioms ZarembaPowersOf7.convergentDenomsAux_eq_map_prefix

-- Folding.lean (Lemma 3 — 100% of public theorems)
#print axioms ZarembaPowersOf7.normalizeZerosAux_of_pos_append
#print axioms ZarembaPowersOf7.normalizeZerosAux_of_pos
#print axioms ZarembaPowersOf7.foldWord_eq_of_ge_two
#print axioms ZarembaPowersOf7.foldWord_eq_of_z_one_ge_two
#print axioms ZarembaPowersOf7.foldWord_eq_of_ge_two_last_one
#print axioms ZarembaPowersOf7.foldWord_eq_of_z_one_last_one
#print axioms ZarembaPowersOf7.wordMatZ_foldWord
#print axioms ZarembaPowersOf7.lemma3_classical_fold
#print axioms ZarembaPowersOf7.lemma3_classical_fold_max
#print axioms ZarembaPowersOf7.lemma3_twisted_fold_iff
#print axioms ZarembaPowersOf7.lemma3_twisted_fold_tail
#print axioms ZarembaPowersOf7.lemma3_obstruction_t1
#print axioms ZarembaPowersOf7.lemma3_obstruction_bound5_t
#print axioms ZarembaPowersOf7.mem_canonicalize_foldWord_sub_one
#print axioms ZarembaPowersOf7.lemma3_no_classical_fold_odd_power_7

-- Doubling.lean (Proposition 4 — 100% of public theorems)
#print axioms ZarembaPowersOf7.hasZarembaWitness_of_hasS1Witness
#print axioms ZarembaPowersOf7.hasZarembaWitness_of_hasS2Witness
#print axioms ZarembaPowersOf7.prop4_s1_preservation
#print axioms ZarembaPowersOf7.prop4_s1_doubling_base
#print axioms ZarembaPowersOf7.prop4_s1_doubling
#print axioms ZarembaPowersOf7.prop4_s2_preservation
#print axioms ZarembaPowersOf7.prop4_s2_doubling_base
#print axioms ZarembaPowersOf7.prop4_s2_doubling
#print axioms ZarembaPowersOf7.base_witness_7_s1_6
#print axioms ZarembaPowersOf7.prop4_bound6_s1_all_powers_of_7
#print axioms ZarembaPowersOf7.prop4_bound6_closure_all_powers_of_7

-- WitnessesBound5.lean (Theorem 1 — 100% of public theorems)
#print axioms ZarembaPowersOf7.isS1_of_checkS1Witness
#print axioms ZarembaPowersOf7.canonWitness_of_checkCanonWitness
#print axioms ZarembaPowersOf7.bound5S1Table_length
#print axioms ZarembaPowersOf7.bound5S1Table_exponents
#print axioms ZarembaPowersOf7.bound5S1Table_all_valid
#print axioms ZarembaPowersOf7.bound5S1Table_stats
#print axioms ZarembaPowersOf7.bound5S1Table_twoStep_convergents
#print axioms ZarembaPowersOf7.hasS1Witness_bound5_odd_le_41
#print axioms ZarembaPowersOf7.bound5N43Table_all_valid
#print axioms ZarembaPowersOf7.bound5N43Table_nodup
#print axioms ZarembaPowersOf7.bound5N43Table_stats
#print axioms ZarembaPowersOf7.bound5N43Table_every_valid_not_s1
#print axioms ZarembaPowersOf7.thm1_bound5_odd_part_le_41
#print axioms ZarembaPowersOf7.thm1_bound5_n43
#print axioms ZarembaPowersOf7.thm1_bound5_powers_of_7
#print axioms ZarembaPowersOf7.thm1_bound5_all_le_44

-- SmallerBounds.lean (Proposition 2 — 100% of public theorems)
#print axioms ZarembaPowersOf7.bound4S1Table_exponents
#print axioms ZarembaPowersOf7.bound4S1Table_all_valid
#print axioms ZarembaPowersOf7.hasS1Witness_bound4_odd_le_15
#print axioms ZarembaPowersOf7.prop2_bound4_powers_of_7
#print axioms ZarembaPowersOf7.prop2_bound4_all_le_16
#print axioms ZarembaPowersOf7.isS2_of_checkS2Witness
#print axioms ZarembaPowersOf7.bound3S2Table_exponents
#print axioms ZarembaPowersOf7.bound3S2Table_all_valid
#print axioms ZarembaPowersOf7.komatsu_seed_5_7
#print axioms ZarembaPowersOf7.komatsu_seed_30_49
#print axioms ZarembaPowersOf7.hasS2Witness_bound3_odd_3_to_13
#print axioms ZarembaPowersOf7.prop2_bound3_powers_of_7
#print axioms ZarembaPowersOf7.prop2_bound3_all_le_14
#print axioms ZarembaPowersOf7.hasS1Witness_mono
#print axioms ZarembaPowersOf7.hasZarembaWitness_mono
#print axioms ZarembaPowersOf7.bound3Seed15Word_valid
#print axioms ZarembaPowersOf7.bound3Seed17Word_valid
#print axioms ZarembaPowersOf7.prop2_bound3_seed_7_pow_15_s2
#print axioms ZarembaPowersOf7.prop2_bound3_seed_7_pow_17_s1
#print axioms ZarembaPowersOf7.prop2_bound3_doubling_15
#print axioms ZarembaPowersOf7.prop2_bound3_doubling_17
#print axioms ZarembaPowersOf7.prop2_bound3_powers_of_7_odd_part_le_17
#print axioms ZarembaPowersOf7.prop2_bound3_all_le_18
#print axioms ZarembaPowersOf7.hasS1Witness_bound4_odd_le_17
#print axioms ZarembaPowersOf7.prop2_bound4_odd_part_le_17
#print axioms ZarembaPowersOf7.prop2_bound4_powers_of_7_odd_part_le_17
#print axioms ZarembaPowersOf7.prop2_bound4_all_le_18
#print axioms ZarembaPowersOf7.komatsu2005_all_11_verified
#print axioms ZarembaPowersOf7.bound2_canonical_tail_bounds
#print axioms ZarembaPowersOf7.collectBound2Aux_complete
#print axioms ZarembaPowersOf7.collectBound2_complete
#print axioms ZarembaPowersOf7.collectBound2_7_pow_1
#print axioms ZarembaPowersOf7.collectBound2_7_pow_2
#print axioms ZarembaPowersOf7.collectBound2_7_pow_3
#print axioms ZarembaPowersOf7.collectBound2_7_pow_4
#print axioms ZarembaPowersOf7.collectBound2_7_pow_5
#print axioms ZarembaPowersOf7.collectBound2_7_pow_6
#print axioms ZarembaPowersOf7.collectBound2_7_pow_7
#print axioms ZarembaPowersOf7.collectBound2_7_pow_8
#print axioms ZarembaPowersOf7.bound2WitnessTable_all_valid
#print axioms ZarembaPowersOf7.prop2_bound2_fails_at_7_pow_7
#print axioms ZarembaPowersOf7.prop2_bound2_ge3_at_7_pow_7
#print axioms ZarembaPowersOf7.prop2_bound2_holds_1_to_6_and_8
#print axioms ZarembaPowersOf7.prop2_bound2_exact_census
#print axioms ZarembaPowersOf7.prop2_bound2_exact_counts

-- PaperDraft2.lean (18 theorems: sanity witnesses, exact Table 1 K, n=43 route ranges/median, otherExpansion_valid, n=86 folding, exact per-entry fold linkage, bundled wrappers, Edition 5 summary)
#print axioms ZarembaPowersOf7.example_fold1_3_2
#print axioms ZarembaPowersOf7.example_fold1_iter
#print axioms ZarembaPowersOf7.example_fold7_3_2
#print axioms ZarembaPowersOf7.example_five_six
#print axioms ZarembaPowersOf7.example_totient_7_7
#print axioms ZarembaPowersOf7.example_totient_7_8
#print axioms ZarembaPowersOf7.bound5S1Table_exact_max_quotients
#print axioms ZarembaPowersOf7.bound5N43Table_route_lengths_and_median
#print axioms ZarembaPowersOf7.otherExpansion_valid
#print axioms ZarembaPowersOf7.lemma3_twisted_fold_t1_headD
#print axioms ZarembaPowersOf7.lemma3_twisted_fold_bound5_t_gt
#print axioms ZarembaPowersOf7.fold1_bound5_of_head5_last_le4
#print axioms ZarembaPowersOf7.bound5N43Table_forty_fold_to_n86
#print axioms ZarembaPowersOf7.bound5N43Table_forty_fold_to_n86_exact
#print axioms ZarembaPowersOf7.thm1_bound5_n86
#print axioms ZarembaPowersOf7.thm1_bound5_powers_of_7_with_n86
#print axioms ZarembaPowersOf7.paper_zaremba_main_summary
#print axioms ZarembaPowersOf7.paper_zaremba_main_summary_edition5
