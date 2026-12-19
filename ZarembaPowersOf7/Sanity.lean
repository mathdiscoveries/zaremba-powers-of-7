/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import ZarembaPowersOf7

import Mathlib.Tactic

/-!
# Sanity and Definition Calibration Suite for `ZarembaPowersOf7`

Hypothesis-satisfiability witnesses and binder-inhabitation checks for quantified compared theorems
in `Challenge.lean`, plus affirmative/negative calibration tests for all 33 `Challenge.lean`
definitions (`Mat2N.{one, M, mul, transpose, toZ}`, `Mat2Z.{one, M, mul, det, transpose}`,
`wordMatN`, `wordMatZ`, `wordFirstCol`, `cfEuclidAux`, `cfEuclid`, `cfVal`, `maxList`, `maxQuot`,
`HasZarembaWitness`, `IsPosWord`, `IsCanonical`, `otherExpansion`, `normalizeZerosAux`,
`normalizeZeros`, `mergeTrailingOnesRev`, `canonicalize`, `foldWord`, `IsS1`, `IsS2`, `oddPart`,
`HasS1Witness`, `HasS2Witness`, and `bound5N43Table`; proof-library helper definitions such as
`checkN43Row` and `collectBound2` are outside this calibration suite).
Pure-kernel Lean 4, zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section

namespace ZarembaPowersOf7Sanity

open ZarembaPowersOf7

/-! ## 1. Affirmative and Negative Definition Calibration Tests -/

theorem Mat2N_one_pos : Mat2N.one = ⟨1, 0, 0, 1⟩ := rfl
theorem Mat2N_one_neg : Mat2N.one ≠ ⟨0, 0, 0, 0⟩ := by decide

theorem Mat2N_M_pos : Mat2N.M 3 = ⟨3, 1, 1, 0⟩ := rfl
theorem Mat2N_M_neg : Mat2N.M 3 ≠ Mat2N.one := by decide

theorem Mat2N_mul_pos : Mat2N.mul (Mat2N.M 3) (Mat2N.M 2) = ⟨7, 3, 2, 1⟩ := rfl
theorem Mat2N_mul_neg : Mat2N.mul (Mat2N.M 3) (Mat2N.M 2) ≠ Mat2N.mul (Mat2N.M 2) (Mat2N.M 3) := by decide

theorem Mat2N_transpose_pos : Mat2N.transpose ⟨7, 3, 2, 1⟩ = ⟨7, 2, 3, 1⟩ := rfl
theorem Mat2N_transpose_neg : Mat2N.transpose ⟨7, 3, 2, 1⟩ ≠ ⟨7, 3, 2, 1⟩ := by decide

theorem Mat2N_toZ_pos : Mat2N.toZ ⟨7, 3, 2, 1⟩ = ⟨7, 3, 2, 1⟩ := rfl
theorem Mat2N_toZ_neg : Mat2N.toZ ⟨7, 3, 2, 1⟩ ≠ Mat2Z.one := by decide

theorem Mat2Z_one_pos : Mat2Z.one = ⟨1, 0, 0, 1⟩ := rfl
theorem Mat2Z_one_neg : Mat2Z.one ≠ ⟨0, 0, 0, 0⟩ := by decide

theorem Mat2Z_M_pos : Mat2Z.M 3 = ⟨3, 1, 1, 0⟩ := rfl
theorem Mat2Z_M_neg : Mat2Z.M 3 ≠ Mat2Z.one := by decide

theorem Mat2Z_mul_pos : Mat2Z.mul (Mat2Z.M 3) (Mat2Z.M 2) = ⟨7, 3, 2, 1⟩ := rfl
theorem Mat2Z_mul_neg : Mat2Z.mul (Mat2Z.M 3) (Mat2Z.M 2) ≠ Mat2Z.one := by decide

theorem Mat2Z_det_pos : Mat2Z.det (Mat2Z.M 3) = -1 := by decide
theorem Mat2Z_det_neg : Mat2Z.det (Mat2Z.M 3) ≠ 1 := by decide

theorem Mat2Z_transpose_pos : Mat2Z.transpose ⟨7, 3, 2, 1⟩ = ⟨7, 2, 3, 1⟩ := rfl
theorem Mat2Z_transpose_neg : Mat2Z.transpose ⟨7, 3, 2, 1⟩ ≠ ⟨7, 3, 2, 1⟩ := by decide

theorem wordMatN_pos : wordMatN [3, 2] = ⟨7, 3, 2, 1⟩ := rfl
theorem wordMatN_neg : wordMatN [3, 2] ≠ Mat2N.one := by decide

theorem wordMatZ_pos : wordMatZ [3, 2] = ⟨7, 3, 2, 1⟩ := rfl
theorem wordMatZ_neg : wordMatZ [3, 2] ≠ Mat2Z.one := by decide

theorem wordFirstCol_pos : wordFirstCol [3, 2] = (7, 2) := rfl
theorem wordFirstCol_neg : wordFirstCol [3, 2] ≠ (7, 3) := by decide

theorem cfEuclid_pos : cfEuclid 2 7 = [3, 2] :=
  (cfEuclid_of_canonical (w := [3, 2]) ⟨⟨by decide, by intro c hc; simp at hc; omega⟩, by decide⟩).2.2.2.1

theorem cfEuclid_neg : cfEuclid 2 7 ≠ [3, 1, 1] := by
  rw [cfEuclid_pos]; decide

theorem cfEuclidAux_pos : cfEuclidAux 7 2 = [3, 2] := cfEuclid_pos
theorem cfEuclidAux_neg : cfEuclidAux 7 2 ≠ [2, 3] := by
  rw [cfEuclidAux_pos]; decide

theorem cfVal_pos : cfVal [3, 2] = (2 : ℚ) / 7 := by
  simp [cfVal]
  norm_num

theorem cfVal_neg : cfVal [3, 2] ≠ (3 : ℚ) / 7 := by
  simp [cfVal]
  norm_num

theorem maxList_pos : maxList [3, 2, 5, 1] = 5 := rfl
theorem maxList_neg : maxList [3, 2, 5, 1] ≠ 3 := by decide

theorem maxQuot_pos : maxQuot 2 7 = 3 := by
  unfold maxQuot; rw [cfEuclid_pos]; rfl

theorem maxQuot_neg : maxQuot 2 7 ≠ 2 := by
  rw [maxQuot_pos]; decide

theorem HasZarembaWitness_pos : HasZarembaWitness 7 2 := by
  refine ⟨5, by decide, by decide, by decide, ?_⟩
  have hcf : cfEuclid 5 7 = [1, 2, 2] :=
    (cfEuclid_of_canonical (w := [1, 2, 2]) ⟨⟨by decide, by intro c hc; simp at hc; omega⟩, by decide⟩).2.2.2.1
  unfold maxQuot; rw [hcf]; decide

theorem HasZarembaWitness_neg : ¬ HasZarembaWitness 7 1 := by
  rintro ⟨a, ha0, ha7, _, hmq⟩
  unfold maxQuot at hmq
  interval_cases a
  · have hcf : cfEuclid 1 7 = [7] :=
      (cfEuclid_of_canonical (w := [7]) ⟨⟨by decide, by intro c hc; simp at hc; omega⟩, by decide⟩).2.2.2.1
    rw [hcf] at hmq; exact absurd hmq (by decide)
  · rw [cfEuclid_pos] at hmq; exact absurd hmq (by decide)
  · have hcf : cfEuclid 3 7 = [2, 3] :=
      (cfEuclid_of_canonical (w := [2, 3]) ⟨⟨by decide, by intro c hc; simp at hc; omega⟩, by decide⟩).2.2.2.1
    rw [hcf] at hmq; exact absurd hmq (by decide)
  · have hcf : cfEuclid 4 7 = [1, 1, 3] :=
      (cfEuclid_of_canonical (w := [1, 1, 3]) ⟨⟨by decide, by intro c hc; simp at hc; omega⟩, by decide⟩).2.2.2.1
    rw [hcf] at hmq; exact absurd hmq (by decide)
  · have hcf : cfEuclid 5 7 = [1, 2, 2] :=
      (cfEuclid_of_canonical (w := [1, 2, 2]) ⟨⟨by decide, by intro c hc; simp at hc; omega⟩, by decide⟩).2.2.2.1
    rw [hcf] at hmq; exact absurd hmq (by decide)
  · have hcf : cfEuclid 6 7 = [1, 6] :=
      (cfEuclid_of_canonical (w := [1, 6]) ⟨⟨by decide, by intro c hc; simp at hc; omega⟩, by decide⟩).2.2.2.1
    rw [hcf] at hmq; exact absurd hmq (by decide)

theorem IsPosWord_pos : IsPosWord [3, 2] := by
  refine ⟨by decide, ?_⟩
  intro c hc
  simp at hc
  omega

theorem IsPosWord_neg : ¬ IsPosWord [3, 0] := by
  rintro ⟨_, h⟩
  have := h 0 (by simp)
  omega

theorem IsCanonical_pos : IsCanonical [3, 2] :=
  ⟨IsPosWord_pos, by decide⟩

theorem IsCanonical_neg : ¬ IsCanonical [3, 1] := by
  rintro ⟨_, h⟩
  exact absurd h (by decide)

theorem otherExpansion_pos : otherExpansion [3, 2] = [3, 1, 1] := rfl
theorem otherExpansion_neg : otherExpansion [3, 2] ≠ [3, 2] := by decide

theorem normalizeZerosAux_pos : normalizeZerosAux [] [2, 0, 3] = [5] := rfl
theorem normalizeZerosAux_neg : normalizeZerosAux [] [2, 0, 3] ≠ [2, 0, 3] := by decide

theorem normalizeZeros_pos : normalizeZeros [2, 0, 3] = [5] := rfl
theorem normalizeZeros_neg : normalizeZeros [2, 0, 3] ≠ [2, 3] := by decide

theorem mergeTrailingOnesRev_pos : mergeTrailingOnesRev [1, 2, 3] = [3, 3] := by
  rw [mergeTrailingOnesRev]
  simp [mergeTrailingOnesRev]

theorem mergeTrailingOnesRev_neg : mergeTrailingOnesRev [1, 2, 3] ≠ [1, 2, 3] := by
  rw [mergeTrailingOnesRev_pos]; decide

theorem canonicalize_pos : canonicalize [3, 2, 1] = [3, 3] := by
  unfold canonicalize
  have hnorm : (normalizeZeros [3, 2, 1]).reverse = [1, 2, 3] := rfl
  rw [hnorm, mergeTrailingOnesRev_pos]
  rfl

theorem canonicalize_neg : canonicalize [3, 2, 1] ≠ [3, 2, 1] := by
  rw [canonicalize_pos]; decide

theorem foldWord_pos : foldWord [3, 2] 1 = [3, 3, 1, 3] := rfl
theorem foldWord_neg : foldWord [3, 2] 1 ≠ [3, 2] := by decide

theorem IsS1_pos : IsS1 [3, 2] 5 :=
  ⟨IsCanonical_pos, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem IsS1_neg : ¬ IsS1 [1, 2] 5 := by
  rintro ⟨_, _, _, hhead, _, _, _⟩
  exact absurd hhead (by decide)

theorem IsS2_pos : IsS2 [1, 1, 2] 3 := by
  refine ⟨⟨⟨by decide, ?_⟩, by decide⟩, by decide, by decide, by decide, rfl, rfl, rfl⟩
  intro c hc
  simp at hc
  omega

theorem IsS2_neg : ¬ IsS2 [3, 2] 3 := by
  rintro ⟨_, _, hlen, _, _, _, _⟩
  exact absurd hlen (by decide)

theorem oddPart_pos : oddPart 12 = 3 := by
  simpa using oddPart_mul_pow_two (c := 3) (j := 2) ⟨1, rfl⟩

theorem oddPart_neg : oddPart 12 ≠ 12 := by
  rw [oddPart_pos]
  decide

theorem HasS1Witness_pos : HasS1Witness 7 5 :=
  ⟨[3, 2], IsS1_pos, rfl⟩

theorem HasS1Witness_neg : ¬ HasS1Witness 1 5 := by
  rintro ⟨w, ⟨hcan, _, _, _, _, _, _⟩, hwa⟩
  have hc := wordMatN_pos_c_pos hcan.1
  have hlt := wordMatN_pos_c_lt_a_of_canonical hcan
  omega

theorem HasS2Witness_pos : HasS2Witness 5 3 :=
  ⟨[1, 1, 2], IsS2_pos, rfl⟩

theorem HasS2Witness_neg : ¬ HasS2Witness 1 3 := by
  rintro ⟨w, ⟨hcan, _, _, _, _, _, _⟩, hwa⟩
  have hc := wordMatN_pos_c_pos hcan.1
  have hlt := wordMatN_pos_c_lt_a_of_canonical hcan
  omega

theorem bound5N43Table_pos : bound5N43Table.length = 47 := by decide
theorem bound5N43Table_neg : bound5N43Table ≠ [] := by decide

/-! ## 2. Hypothesis-Satisfiability Witnesses and Binder-Inhabitation Checks -/

private theorem oddPart_one : oddPart 1 = 1 := by
  simp [oddPart]

theorem thm1_bound5_powers_of_7_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (_ : oddPart n ≤ 41 ∨ n = 43), True :=
  ⟨1, le_rfl, Or.inl (by rw [oddPart_one]; omega), trivial⟩

theorem thm1_bound5_odd_part_le_41_nonvacuous :
    ∃ (c : ℕ) (_j : ℕ) (_ : Odd c) (_ : c ≤ 41), True :=
  ⟨1, 0, ⟨0, rfl⟩, by omega, trivial⟩

theorem thm1_bound5_all_le_44_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ 44), True :=
  ⟨1, le_rfl, by omega, trivial⟩

theorem prop2_bound4_powers_of_7_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (_ : oddPart n ≤ 15), True :=
  ⟨1, le_rfl, by rw [oddPart_one]; omega, trivial⟩

theorem prop2_bound4_all_le_16_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ 16), True :=
  ⟨1, le_rfl, by omega, trivial⟩

theorem prop2_bound3_powers_of_7_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (_ : oddPart n ≤ 13), True :=
  ⟨1, le_rfl, by rw [oddPart_one]; omega, trivial⟩

theorem prop2_bound3_all_le_14_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ 14), True :=
  ⟨1, le_rfl, by omega, trivial⟩

theorem prop2_bound2_ge3_at_7_pow_7_nonvacuous :
    ∃ (a : ℕ) (_ : 0 < a) (_ : a < 7 ^ 7) (_ : Nat.Coprime a (7 ^ 7)), True :=
  ⟨1, by decide, by decide, by decide, trivial⟩

theorem prop2_bound2_holds_1_to_6_and_8_nonvacuous :
    ∃ (n : ℕ) (_ : n ∈ ([1, 2, 3, 4, 5, 6, 8] : List ℕ)), True :=
  ⟨1, by decide, trivial⟩

theorem lemma3_classical_fold_nonvacuous :
    ∃ (w : List ℕ) (a : ℕ) (q : ℕ) (z : ℕ)
      (_ : IsPosWord w) (_ : (wordMatN w).a = q) (_ : (wordMatN w).c = a)
      (_ : 2 ≤ q) (_ : 1 ≤ z), True :=
  ⟨[3, 2], 2, 7, 1, IsPosWord_pos, rfl, rfl, by decide, le_rfl, trivial⟩

theorem lemma3_classical_fold_max_nonvacuous :
    ∃ (init : List ℕ) (last : ℕ) (z : ℕ)
      (_ : ∀ x ∈ init, 1 ≤ x) (_ : 2 ≤ last) (_ : 1 ≤ z), True :=
  ⟨[3], 2, 1, by intro x hx; simp at hx; omega, le_rfl, le_rfl, trivial⟩

theorem lemma3_twisted_fold_iff_nonvacuous :
    ∃ (w : List ℕ) (a : ℕ) (q : ℕ) (z : ℕ) (_A : ℕ)
      (_ : IsPosWord w) (_ : (wordMatN w).a = q) (_ : (wordMatN w).c = a)
      (_ : 2 ≤ q) (_ : 2 ≤ z), True :=
  ⟨[3, 2], 2, 7, 2, 1, IsPosWord_pos, rfl, rfl, by decide, le_rfl, trivial⟩

private theorem isPosWord_6113 : IsPosWord [6, 1, 1, 3] := by
  refine ⟨by decide, ?_⟩
  intro c hc
  simp at hc
  omega

theorem lemma3_twisted_fold_tail_nonvacuous :
    ∃ (w : List ℕ) (u : List ℕ) (a : ℕ) (q : ℕ) (z : ℕ) (t : ℕ) (A : ℕ)
      (_ : IsPosWord w) (_ : IsPosWord u)
      (_ : (wordMatN w).a = q) (_ : (wordMatN w).c = a) (_ : 2 ≤ q)
      (_ : (wordMatN (w ++ u)).a = z * q ^ 2)
      (_ : (wordMatN (w ++ u)).c = A)
      (_ : (A : ℤ) = (a : ℤ) * z * q - (t : ℤ) * ((a : ℤ) * (wordMatN w).b - (wordMatN w).d * q)), True :=
  ⟨[3, 2], [6, 1, 1, 3], 2, 7, 7, 1, 99,
    IsPosWord_pos, isPosWord_6113, rfl, rfl, by decide, rfl, rfl, by decide, trivial⟩

theorem lemma3_obstruction_t1_nonvacuous :
    ∃ (w : List ℕ) (q : ℕ) (j : ℕ)
      (_ : IsPosWord w) (_ : (wordMatN w).a = q) (_ : 2 ≤ q) (_ : 1 ≤ j), True :=
  ⟨[3, 2], 7, 1, IsPosWord_pos, rfl, by decide, le_rfl, trivial⟩

theorem lemma3_obstruction_bound5_t_nonvacuous :
    ∃ (w : List ℕ) (q : ℕ) (j : ℕ) (t : ℕ)
      (_ : IsPosWord w) (_ : (wordMatN w).a = q) (_ : 2 ≤ q) (_ : 1 ≤ j) (_ : 1 ≤ t)
      (_ : t * (q + (wordMatN w).b) < 7 ^ j * q)
      (_ : (7 ^ j * q - t * (wordMatN w).b) / (t * q) ≤ 5), True :=
  ⟨[3, 2], 7, 1, 2, IsPosWord_pos, rfl, by decide, le_rfl, by decide, by decide, by decide, trivial⟩

theorem lemma3_no_classical_fold_odd_power_7_nonvacuous :
    ∃ (w : List ℕ) (a : ℕ) (q : ℕ) (z : ℕ) (n : ℕ)
      (_ : IsPosWord w) (_ : (wordMatN w).a = q) (_ : (wordMatN w).c = a)
      (_ : 2 ≤ q) (_ : 1 ≤ z) (_ : Odd n) (_ : z * q ^ 2 = 7 ^ n), True :=
  ⟨[3, 2], 2, 7, 7, 3, IsPosWord_pos, rfl, rfl, by decide, by decide, ⟨1, rfl⟩, rfl, trivial⟩

theorem lemma3_twisted_fold_t1_headD_nonvacuous :
    ∃ (w : List ℕ) (u : List ℕ) (a : ℕ) (q : ℕ) (j : ℕ) (A : ℕ)
      (_ : IsPosWord w) (_ : IsPosWord u)
      (_ : (wordMatN w).a = q) (_ : (wordMatN w).c = a) (_ : 2 ≤ q) (_ : 1 ≤ j)
      (_ : (wordMatN (w ++ u)).a = 7 ^ j * q ^ 2)
      (_ : (wordMatN (w ++ u)).c = A)
      (_ : (A : ℤ) = (a : ℤ) * 7 ^ j * q - 1 * ((a : ℤ) * (wordMatN w).b - (wordMatN w).d * q)), True :=
  ⟨[3, 2], [6, 1, 1, 3], 2, 7, 1, 99,
    IsPosWord_pos, isPosWord_6113, rfl, rfl, by decide, le_rfl, rfl, rfl, by decide, trivial⟩

theorem lemma3_twisted_fold_bound5_t_gt_nonvacuous :
    ∃ (w : List ℕ) (u : List ℕ) (a : ℕ) (q : ℕ) (j : ℕ) (t : ℕ) (A : ℕ)
      (_ : IsPosWord w) (_ : IsPosWord u)
      (_ : (wordMatN w).a = q) (_ : (wordMatN w).c = a) (_ : 2 ≤ q) (_ : 1 ≤ j)
      (_ : (wordMatN (w ++ u)).a = 7 ^ j * q ^ 2)
      (_ : (wordMatN (w ++ u)).c = A)
      (_ : (A : ℤ) = (a : ℤ) * 7 ^ j * q - (t : ℤ) * ((a : ℤ) * (wordMatN w).b - (wordMatN w).d * q))
      (_ : maxList (w ++ u) ≤ 5), True := by
  refine ⟨[1, 2], [1, 2, 2, 2], 2, 3, 1, 4, 46,
    ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, rfl, rfl, by decide, le_rfl, rfl, rfl, by decide, by decide, trivial⟩
  · intro c hc; simp at hc; omega
  · intro c hc; simp at hc; omega

theorem prop4_s1_preservation_nonvacuous :
    ∃ (w : List ℕ) (k : ℕ) (z : ℕ) (_ : IsS1 w k) (_ : 3 ≤ k) (_ : 1 ≤ z) (_ : z ≤ k + 1), True :=
  ⟨[3, 2], 5, 1, IsS1_pos, by decide, le_rfl, by decide, trivial⟩

theorem prop4_s1_doubling_base_nonvacuous :
    ∃ (q : ℕ) (k : ℕ) (_ : 3 ≤ k) (_ : HasS1Witness q k) (_j : ℕ), True :=
  ⟨7, 5, by decide, HasS1Witness_pos, 0, trivial⟩

theorem prop4_s1_doubling_nonvacuous :
    ∃ (c : ℕ) (k : ℕ) (_ : 3 ≤ k) (_ : HasS1Witness (7 ^ c) k) (_j : ℕ), True :=
  ⟨1, 5, by decide, HasS1Witness_pos, 0, trivial⟩

theorem prop4_s2_preservation_nonvacuous :
    ∃ (w : List ℕ) (k : ℕ) (_ : IsS2 w k), True :=
  ⟨[1, 1, 2], 3, IsS2_pos, trivial⟩

theorem prop4_s2_doubling_base_nonvacuous :
    ∃ (q : ℕ) (k : ℕ) (_ : HasS2Witness q k) (_j : ℕ), True :=
  ⟨5, 3, HasS2Witness_pos, 0, trivial⟩

theorem prop4_s2_doubling_nonvacuous :
    ∃ (c : ℕ) (k : ℕ) (_ : HasS2Witness (7 ^ c) k) (_j : ℕ), True := by
  refine ⟨2, 7, ⟨[1, 1, 7, 1, 2], ?_, rfl⟩, 0, trivial⟩
  refine ⟨⟨⟨by decide, ?_⟩, by decide⟩, by decide, by decide, by decide, rfl, rfl, rfl⟩
  intro x hx
  simp at hx
  omega

theorem prop4_bound6_s1_all_powers_of_7_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨1, le_rfl, trivial⟩

theorem prop4_bound6_closure_all_powers_of_7_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨1, le_rfl, trivial⟩

theorem otherExpansion_valid_nonvacuous :
    ∃ (w : List ℕ) (_ : IsCanonical w), True :=
  ⟨[3, 2], IsCanonical_pos, trivial⟩

theorem posWord_eq_canonical_or_other_nonvacuous :
    ∃ (w : List ℕ) (a : ℕ) (q : ℕ)
      (_ : IsPosWord w) (_ : (wordMatN w).a = q) (_ : (wordMatN w).c = a) (_ : a < q), True :=
  ⟨[3, 2], 2, 7, IsPosWord_pos, rfl, rfl, by decide, trivial⟩

theorem fold1_bound5_of_head5_last_le4_nonvacuous :
    ∃ (w : List ℕ) (q : ℕ)
      (_ : IsCanonical w) (_ : 2 ≤ w.length) (_ : (wordMatN w).a = q) (_ : 2 ≤ q)
      (_ : maxList w ≤ 5) (_ : w.headD 0 = 5) (_ : w.getLastD 0 ≤ 4), True := by
  refine ⟨[5, 2], 11, ⟨⟨by decide, ?_⟩, by decide⟩, by decide, rfl, by decide, by decide, rfl, by decide, trivial⟩
  intro c hc
  simp at hc
  omega

theorem thm1_bound5_powers_of_7_with_n86_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (_ : oddPart n ≤ 41 ∨ n = 43 ∨ n = 86), True :=
  ⟨1, le_rfl, Or.inl (by rw [oddPart_one]; omega), trivial⟩

theorem prop2_bound3_doubling_15_nonvacuous :
    ∃ (_j : ℕ), True :=
  ⟨0, trivial⟩

theorem prop2_bound3_doubling_17_nonvacuous :
    ∃ (_j : ℕ), True :=
  ⟨0, trivial⟩

theorem prop2_bound3_powers_of_7_odd_part_le_17_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (_ : oddPart n ≤ 17), True := by
  refine ⟨15, by decide, ?_, trivial⟩
  have h15 : oddPart (15 * 2 ^ 0) = 15 := oddPart_mul_pow_two ⟨7, by omega⟩
  have heq : (15 : ℕ) = 15 * 2 ^ 0 := by decide
  rw [heq, h15]
  decide

theorem prop2_bound3_all_le_18_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ 18), True :=
  ⟨18, by decide, le_rfl, trivial⟩

theorem prop2_bound4_odd_part_le_17_nonvacuous :
    ∃ (c : ℕ) (_j : ℕ) (_ : Odd c) (_ : c ≤ 17), True :=
  ⟨17, 0, ⟨8, by omega⟩, le_rfl, trivial⟩

theorem prop2_bound4_powers_of_7_odd_part_le_17_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (_ : oddPart n ≤ 17), True := by
  refine ⟨17, by decide, ?_, trivial⟩
  have h17 : oddPart (17 * 2 ^ 0) = 17 := oddPart_mul_pow_two ⟨8, by omega⟩
  have heq : (17 : ℕ) = 17 * 2 ^ 0 := by decide
  rw [heq, h17]
  decide

theorem prop2_bound4_all_le_18_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (_ : n ≤ 18), True :=
  ⟨18, by decide, le_rfl, trivial⟩

end ZarembaPowersOf7Sanity
