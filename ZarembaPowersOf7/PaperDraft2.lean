/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import ZarembaPowersOf7.WitnessesBound5
public import ZarembaPowersOf7.SmallerBounds
public import Mathlib.Data.Nat.Totient

import Mathlib.Tactic

/-!
# Draft 2 Sanity Witnesses and Bundled Paper Wrappers (`zaremba-powers-of-7`)

Adds pure-kernel sanity witnesses for every Section 2 worked example and Table 4 unit count,
exact Table 1 max-quotient verification, exact `n = 43` per-route length ranges and median,
validity of the non-canonical partner expansion (`otherExpansion_valid`), and bundled
statement-level wrappers for Lemma 3(2) obstructions and the 4 headline results.
-/

@[expose] public section

namespace ZarembaPowersOf7

/-! ## Section 1: Pure-Kernel Sanity Witnesses (Section 2 & Proposition 2) -/

/-- Section 2 worked example: `F₁(3, 2) = (3, 3, 1, 3)` with reduced value `15 / 49`. -/
theorem example_fold1_3_2 :
    foldWord [3, 2] 1 = [3, 3, 1, 3] ∧
    (wordMatN [3, 3, 1, 3]).a = 49 ∧
    (wordMatN [3, 3, 1, 3]).c = 15 :=
  ⟨rfl, rfl, rfl⟩

/-- Section 2 worked example: `F₁(3, 3, 1, 3) = (3, 3, 1, 4, 2, 1, 3, 3)` with value `736 / 7^4`. -/
theorem example_fold1_iter :
    canonicalize (foldWord [3, 3, 1, 3] 1) = [3, 3, 1, 4, 2, 1, 3, 3] ∧
    (wordMatN [3, 3, 1, 4, 2, 1, 3, 3]).a = 7 ^ 4 ∧
    (wordMatN [3, 3, 1, 4, 2, 1, 3, 3]).c = 736 := by
  refine ⟨?_, rfl, rfl⟩
  have hfold : foldWord [3, 3, 1, 3] 1 = [3, 3, 1, 4, 2, 1, 3, 3] := rfl
  rw [hfold]
  exact canonicalize_of_isCanonical ⟨⟨by decide, by decide⟩, by decide⟩

/-- Section 2 worked example: `F₇(3, 2) = (3, 2, 6, 1, 1, 3)` with value `99 / 343`. -/
theorem example_fold7_3_2 :
    foldWord [3, 2] 7 = [3, 2, 6, 1, 1, 3] ∧
    (wordMatN [3, 2, 6, 1, 1, 3]).a = 343 ∧
    (wordMatN [3, 2, 6, 1, 1, 3]).c = 99 :=
  ⟨rfl, rfl, rfl⟩

/-- Section 2 convention contrast: `5/6 = [0; 1, 5] = [0; 1, 4, 1]`. -/
theorem example_five_six :
    cfEuclid 5 6 = [1, 5] ∧
    otherExpansion [1, 5] = [1, 4, 1] ∧
    (wordMatN [1, 5]).a = 6 ∧ (wordMatN [1, 5]).c = 5 ∧
    (wordMatN [1, 4, 1]).a = 6 ∧ (wordMatN [1, 4, 1]).c = 5 := by
  have hcf := (cfEuclid_of_canonical (w := [1, 5]) ⟨⟨by decide, by decide⟩, by decide⟩).2.2.2.1
  exact ⟨hcf, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact unit count `φ(7^7) = 705,894` cited in Proposition 2(3). -/
theorem example_totient_7_7 : Nat.totient (7 ^ 7) = 705894 := by
  rw [Nat.totient_prime_pow (by decide : Nat.Prime 7) (by omega)]
  norm_num

/-- Exact unit count `φ(7^8) = 4,941,258` cited in Proposition 2(3) and Table 4. -/
theorem example_totient_7_8 : Nat.totient (7 ^ 8) = 4941258 := by
  rw [Nat.totient_prime_pow (by decide : Nat.Prime 7) (by omega)]
  norm_num

/-! ## Section 2: Table 1 Exact Max Quotients, `n = 43` Route Lengths & Median, Second Expansion -/

set_option maxRecDepth 32768 in
/-- Exact `K` column of Table 1 across all 21 S1 bound-5 witnesses (`c ∈ {1, 3, ..., 41}`). -/
theorem bound5S1Table_exact_max_quotients :
    bound5S1Table.map (fun r => maxList r.2.2) =
      [3, 4, 5, 5, 5, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5] := rfl

set_option maxRecDepth 32768 in
/-- Exact per-route length ranges for `n = 43` (route `a`: `90..102`, route `b`: `97..111`)
and exact median `99` (`25` of `47` witnesses have length `≤ 99` and `27` of `47` have length `≥ 99`). -/
theorem bound5N43Table_route_lengths_and_median :
    (bound5N43Table.filter (fun r => r.isRouteA)).all (fun r => Nat.ble 90 r.w.length && Nat.ble r.w.length 102) = true ∧
    (bound5N43Table.filter (fun r => r.isRouteA)).any (fun r => r.w.length == 90) = true ∧
    (bound5N43Table.filter (fun r => r.isRouteA)).any (fun r => r.w.length == 102) = true ∧
    (bound5N43Table.filter (fun r => !r.isRouteA)).all (fun r => Nat.ble 97 r.w.length && Nat.ble r.w.length 111) = true ∧
    (bound5N43Table.filter (fun r => !r.isRouteA)).any (fun r => r.w.length == 97) = true ∧
    (bound5N43Table.filter (fun r => !r.isRouteA)).any (fun r => r.w.length == 111) = true ∧
    (bound5N43Table.filter (fun r => Nat.ble r.w.length 99)).length = 25 ∧
    (bound5N43Table.filter (fun r => Nat.ble 99 r.w.length)).length = 27 ∧
    bound5N43Table.all (fun r =>
      if r.isRouteA then r.pexp == 17 && r.j == 9 else r.pexp == 18 && r.j == 7) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every canonical word `w` has a valid distinct non-canonical partner `otherExpansion w`
representing the exact same reduced fraction `(wordMatN w).c / (wordMatN w).a`. Combined with
`posWord_eq_canonical_or_other`, every reduced `a / q` (`0 < a < q`, `q ≥ 2`) has exactly two
positive continued-fraction expansions. -/
theorem otherExpansion_valid {w : List ℕ} (hw : IsCanonical w) :
    IsPosWord (otherExpansion w) ∧
    otherExpansion w ≠ w ∧
    (wordMatN (otherExpansion w)).a = (wordMatN w).a ∧
    (wordMatN (otherExpansion w)).c = (wordMatN w).c := by
  cases hrev : w.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hw.1.1
  | cons last revInit =>
    have hw_eq : w = revInit.reverse ++ [last] := by
      simpa [hrev] using (List.reverse_reverse w).symm
    have hlast : 2 ≤ last := by
      have h2 := hw.2
      rw [hw_eq, getLastD_append_singleton] at h2
      exact h2
    have hoth : otherExpansion w = revInit.reverse ++ [last - 1, 1] := by
      simp [otherExpansion, hrev]
    rw [hoth]
    refine ⟨⟨by simp, ?_⟩, ?_, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with hc | rfl | rfl
      · exact hw.1.2 c (by rw [hw_eq]; exact List.mem_append_left [last] hc)
      · omega
      · omega
    · intro heq
      have hlen := congrArg List.length heq
      rw [hw_eq] at hlen
      simp at hlen
    · rw [hw_eq, wordMatN_append, wordMatN_append]
      cases wordMatN revInit.reverse
      simp only [wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one]
      have hl : last = (last - 1) + 1 := by omega
      conv_rhs => rw [hl]
      ring
    · rw [hw_eq, wordMatN_append, wordMatN_append]
      cases wordMatN revInit.reverse
      simp only [wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one]
      have hl : last = (last - 1) + 1 := by omega
      conv_rhs => rw [hl]
      ring

/-! ## Section 3: Bundled Wrappers for Lemma 3(2) Obstructions and Headline Summary -/

/-- Bundled Lemma 3(2) unimodular `t = 1` obstruction directly on the tail `u` of `(w, u)`. -/
theorem lemma3_twisted_fold_t1_headD {w u : List ℕ} {a q j A : ℕ}
    (hw : IsPosWord w) (hu : IsPosWord u)
    (hq : (wordMatN w).a = q) (ha : (wordMatN w).c = a) (hq2 : 2 ≤ q) (hj : 1 ≤ j)
    (hQa : (wordMatN (w ++ u)).a = 7 ^ j * q ^ 2)
    (hAc : (wordMatN (w ++ u)).c = A)
    (hA_eq : (A : ℤ) = (a : ℤ) * 7 ^ j * q - 1 * ((a : ℤ) * (wordMatN w).b - (wordMatN w).d * q)) :
    u.headD 0 = 7 ^ j - 1 ∧ 6 ≤ u.headD 0 := by
  have htail := lemma3_twisted_fold_tail (z := 7 ^ j) (t := 1) hw hu hq ha hq2 hQa hAc
    (by simpa using hA_eq)
  have hobs := lemma3_obstruction_t1 hw hq hq2 hj
  rw [htail.2.2.1, hobs.1]
  exact ⟨rfl, hobs.2⟩

/-- Bundled Lemma 3(2) bound-5 twisted-fold threshold directly from `maxList (w ++ u) ≤ 5`. -/
theorem lemma3_twisted_fold_bound5_t_gt {w u : List ℕ} {a q j t A : ℕ}
    (hw : IsPosWord w) (hu : IsPosWord u)
    (hq : (wordMatN w).a = q) (ha : (wordMatN w).c = a) (hq2 : 2 ≤ q) (hj : 1 ≤ j)
    (hQa : (wordMatN (w ++ u)).a = 7 ^ j * q ^ 2)
    (hAc : (wordMatN (w ++ u)).c = A)
    (hA_eq : (A : ℤ) = (a : ℤ) * 7 ^ j * q - (t : ℤ) * ((a : ℤ) * (wordMatN w).b - (wordMatN w).d * q))
    (hmax : maxList (w ++ u) ≤ 5) :
    7 ^ (j - 1) < t ∧ 2 ≤ t := by
  have htail := lemma3_twisted_fold_tail (z := 7 ^ j) (t := t) hw hu hq ha hq2 hQa hAc hA_eq
  have ht_pos : 1 ≤ t := by
    have hc := wordMatN_pos_c_pos hu
    rw [htail.2.1] at hc
    by_contra h0
    have ht0 : t = 0 := by omega
    subst ht0; simp at hc
  have huc_ge2 : 2 ≤ (wordMatN u).c := by
    rw [htail.2.1]
    exact le_trans hq2 (Nat.le_mul_of_pos_left q ht_pos)
  have hua_ge_uc : (wordMatN u).c ≤ (wordMatN u).a := (wordMatN_pos_bounds hu.2).2
  have hult : (wordMatN u).c < (wordMatN u).a :=
    wordMatN_pos_c_lt_a_of_a_ge_two hu (le_trans huc_ge2 hua_ge_uc)
  have ht_lt : t * (q + (wordMatN w).b) < 7 ^ j * q := by
    have hmul_a : q * (wordMatN u).a + (wordMatN w).b * (wordMatN u).c = 7 ^ j * q ^ 2 := by
      rw [wordMatN_append] at hQa
      simpa [Mat2N.mul, hq] using hQa
    have hsum : (wordMatN u).a + t * (wordMatN w).b = 7 ^ j * q := by
      have h1 : q * ((wordMatN u).a + t * (wordMatN w).b) = q * (7 ^ j * q) := by
        calc q * ((wordMatN u).a + t * (wordMatN w).b)
            = q * (wordMatN u).a + (wordMatN w).b * (t * q) := by ring
          _ = q * (wordMatN u).a + (wordMatN w).b * (wordMatN u).c := by rw [htail.2.1]
          _ = 7 ^ j * q ^ 2 := hmul_a
          _ = q * (7 ^ j * q) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    rw [htail.2.1] at hult
    nlinarith
  have hu1_le : (7 ^ j * q - t * (wordMatN w).b) / (t * q) ≤ 5 := by
    rw [← htail.2.2.1]
    cases hu_cons : u with
    | nil => exact absurd hu_cons hu.1
    | cons u1 us =>
      simp only [List.headD_cons]
      have hmem : u1 ∈ w ++ (u1 :: us) := List.mem_append_right w (List.mem_cons_self ..)
      rw [← hu_cons] at hmem
      exact le_trans (le_maxList_of_mem hmem) hmax
  have hobs := lemma3_obstruction_bound5_t hw hq hq2 hj ht_pos ht_lt hu1_le
  exact ⟨hobs.1, hobs.2.1⟩

/-- Unified headline summary combining the Zaremba existence and obstruction results across
bounds 2, 3, 4, 5, and 6 (Theorem 1, Proposition 2, and Proposition 4(3)). -/
theorem paper_zaremba_main_summary :
    (∀ n : ℕ, 1 ≤ n → (oddPart n ≤ 41 ∨ n = 43) → HasZarembaWitness (7 ^ n) 5) ∧
    (∀ n : ℕ, 1 ≤ n → oddPart n ≤ 15 → HasZarembaWitness (7 ^ n) 4) ∧
    (∀ n : ℕ, 1 ≤ n → oddPart n ≤ 13 → HasZarembaWitness (7 ^ n) 3) ∧
    (¬ HasZarembaWitness (7 ^ 7) 2) ∧
    (∀ n ∈ ([1, 2, 3, 4, 5, 6, 8] : List ℕ), HasZarembaWitness (7 ^ n) 2) ∧
    (∀ n : ℕ, 1 ≤ n → HasZarembaWitness (7 ^ n) 6) :=
  ⟨thm1_bound5_powers_of_7, prop2_bound4_powers_of_7, prop2_bound3_powers_of_7,
   prop2_bound2_fails_at_7_pow_7, prop2_bound2_holds_1_to_6_and_8,
   prop4_bound6_closure_all_powers_of_7⟩

end ZarembaPowersOf7
