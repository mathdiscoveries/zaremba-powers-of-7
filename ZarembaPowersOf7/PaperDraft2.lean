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

/-- Section 2 worked example: `F₁(3, 2) = (3, 3, 1, 3)` with `wordMatN` first column `(49, 15)` (value `15 / 49`). -/
theorem example_fold1_3_2 :
    foldWord [3, 2] 1 = [3, 3, 1, 3] ∧
    (wordMatN [3, 3, 1, 3]).a = 49 ∧
    (wordMatN [3, 3, 1, 3]).c = 15 :=
  ⟨rfl, rfl, rfl⟩

/-- Section 2 worked example: `canonicalize (F₁(3, 3, 1, 3)) = (3, 3, 1, 4, 2, 1, 3, 3)` with `wordMatN` first column `(7^4, 736)`. -/
theorem example_fold1_iter :
    canonicalize (foldWord [3, 3, 1, 3] 1) = [3, 3, 1, 4, 2, 1, 3, 3] ∧
    (wordMatN [3, 3, 1, 4, 2, 1, 3, 3]).a = 7 ^ 4 ∧
    (wordMatN [3, 3, 1, 4, 2, 1, 3, 3]).c = 736 := by
  refine ⟨?_, rfl, rfl⟩
  have hfold : foldWord [3, 3, 1, 3] 1 = [3, 3, 1, 4, 2, 1, 3, 3] := rfl
  rw [hfold]
  exact canonicalize_of_isCanonical ⟨⟨by decide, by decide⟩, by decide⟩

/-- Section 2 worked example: `F₇(3, 2) = (3, 2, 6, 1, 1, 3)` with `wordMatN` first column `(343, 99)` (value `99 / 343`). -/
theorem example_fold7_3_2 :
    foldWord [3, 2] 7 = [3, 2, 6, 1, 1, 3] ∧
    (wordMatN [3, 2, 6, 1, 1, 3]).a = 343 ∧
    (wordMatN [3, 2, 6, 1, 1, 3]).c = 99 :=
  ⟨rfl, rfl, rfl⟩

/-- Section 2 convention contrast: `cfEuclid 5 6 = [1, 5]` and `otherExpansion [1, 5] = [1, 4, 1]`,
both with `wordMatN` first column `(6, 5)` (`5/6 = [0; 1, 5] = [0; 1, 4, 1]`). -/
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

private theorem fold1_bound5_of_head5_last_le4_word {w : List ℕ} {q : ℕ}
    (hw : IsCanonical w) (hlen : 2 ≤ w.length)
    (hq : (wordMatN w).a = q) (hq2 : 2 ≤ q)
    (hmax : maxList w ≤ 5) (hhead : w.headD 0 = 5) (hlast : w.getLastD 0 ≤ 4) :
    let w' := foldWord w 1
    let a' := (wordMatN w').c
    IsCanonical w' ∧
    (wordMatN w').a = q ^ 2 ∧
    maxList w' ≤ 5 ∧
    w'.getLastD 0 = 5 ∧
    0 < a' ∧ a' < q ^ 2 ∧ Nat.Coprime a' (q ^ 2) ∧
    cfEuclid a' (q ^ 2) = w' ∧
    maxQuot a' (q ^ 2) ≤ 5 := by
  cases hrev : w.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hw.1.1
  | cons last revInit =>
    have hw_eq : w = revInit.reverse ++ [last] := by
      simpa [hrev] using (List.reverse_reverse w).symm
    have hinit_ne : revInit.reverse ≠ [] := by
      intro hnil
      rw [hw_eq, hnil] at hlen
      simp at hlen
    have hinit_pos : ∀ x ∈ revInit.reverse, 1 ≤ x :=
      fun x hx => hw.1.2 x (by rw [hw_eq]; exact List.mem_append_left [last] hx)
    have hlast_ge2 : 2 ≤ last := by
      have h2 := hw.2
      rw [hw_eq, getLastD_append_singleton] at h2
      exact h2
    have hlast_le4 : last ≤ 4 := by
      rw [hw_eq, getLastD_append_singleton] at hlast
      exact hlast
    have hinit_max : maxList revInit.reverse ≤ 5 := by
      rw [hw_eq, maxList_append] at hmax
      omega
    have hinit_head : revInit.reverse.headD 0 = 5 := by
      cases hcons : revInit.reverse with
      | nil => exact absurd hcons hinit_ne
      | cons a as =>
        rw [hw_eq, hcons] at hhead
        simpa using hhead
    have hfold_eq : foldWord w 1 = revInit.reverse ++ [last + 1, last - 1] ++ revInit := by
      rw [hw_eq, foldWord_eq_of_z_one_ge_two hinit_pos hlast_ge2, List.reverse_reverse]
    have hfold_last : (foldWord w 1).getLastD 0 = 5 := by
      rw [hfold_eq]
      cases hcons : revInit.reverse with
      | nil => exact absurd hcons hinit_ne
      | cons a as =>
        have ha5 : a = 5 := by simpa [hcons] using hinit_head
        have hri : revInit = as.reverse ++ [a] := by
          have := congrArg List.reverse hcons
          simpa [List.reverse_reverse] using this
        rw [hri, ← List.append_assoc, getLastD_append_singleton, ha5]
    have hcf := lemma3_classical_fold hw.1 hq rfl hq2 (le_refl 1)
    have hmax_fold : maxList (foldWord w 1) ≤ 5 := by
      rw [hw_eq]
      have hm := (lemma3_classical_fold_max hinit_pos hlast_ge2 (le_refl 1)).2 rfl
      rw [hm]
      omega
    have hcanon_fold : IsCanonical (foldWord w 1) := ⟨hcf.1, by rw [hfold_last]; omega⟩
    have hcf_euclid := cfEuclid_of_canonical hcanon_fold
    have hq2_eq : (wordMatN (foldWord w 1)).a = q ^ 2 := by simpa using hcf.2.1
    have hcf_eq : cfEuclid (wordMatN (foldWord w 1)).c (q ^ 2) = foldWord w 1 := by
      rw [← hq2_eq]
      exact hcf_euclid.2.2.2.1
    refine ⟨hcanon_fold, hq2_eq, hmax_fold, hfold_last, hcf.2.2.2.1,
      by simpa using hcf.2.2.2.2.1, by simpa using hcf.2.2.2.2.2.1, hcf_eq, ?_⟩
    unfold maxQuot
    rw [hcf_eq]
    exact hmax_fold

/-- Weaker wrapper for one-step `F₁` folding of any canonical bound-5 witness `w` of length `≥ 2`
beginning with `a₁ = 5` and ending with `a_L ≤ 4`: this compared declaration guarantees existence
of a bound-5 witness for `q²` (`HasZarembaWitness (q ^ 2) 5`) and separately that the folded word
`foldWord w 1` ends in `5` (blocking a second `F₁` fold at bound 5). The direct linkage proving that
`foldWord w 1` itself is that canonical bound-5 witness is established in the private helper
`fold1_bound5_of_head5_last_le4_word` above and exposed in Comparator for the `7^43` table in
`bound5N43Table_forty_fold_to_n86_exact` (C54). -/
theorem fold1_bound5_of_head5_last_le4 {w : List ℕ} {q : ℕ}
    (hw : IsCanonical w) (hlen : 2 ≤ w.length)
    (hq : (wordMatN w).a = q) (hq2 : 2 ≤ q)
    (hmax : maxList w ≤ 5) (hhead : w.headD 0 = 5) (hlast : w.getLastD 0 ≤ 4) :
    HasZarembaWitness (q ^ 2) 5 ∧ (foldWord w 1).getLastD 0 = 5 := by
  have h := fold1_bound5_of_head5_last_le4_word hw hlen hq hq2 hmax hhead hlast
  exact ⟨⟨(wordMatN (foldWord w 1)).c, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2⟩, h.2.2.2.1⟩

set_option maxRecDepth 32768 in
/-- Exact per-entry form of `bound5N43Table_forty_fold_to_n86`: `bound5N43Table` has length `47`,
exactly `40` of its `47` entries satisfy `r.w.getLastD 0 ≤ 4`, and for every such entry `r`,
the single `F₁`-folded word `w' = foldWord r.w 1` is itself a canonical bound-5 continued-fraction
witness for `7^86` ending in `5`, with reduced numerator `a' = (wordMatN w').c`. -/
theorem bound5N43Table_forty_fold_to_n86_exact :
    bound5N43Table.length = 47 ∧
    (bound5N43Table.filter (fun r => Nat.ble (r.w.getLastD 0) 4)).length = 40 ∧
    ∀ r ∈ bound5N43Table, r.w.getLastD 0 ≤ 4 →
      let w' := foldWord r.w 1
      let a' := (wordMatN w').c
      IsCanonical w' ∧
      (wordMatN w').a = 7 ^ 86 ∧
      maxList w' ≤ 5 ∧
      w'.getLastD 0 = 5 ∧
      0 < a' ∧ a' < 7 ^ 86 ∧ Nat.Coprime a' (7 ^ 86) ∧
      cfEuclid a' (7 ^ 86) = w' ∧
      maxQuot a' (7 ^ 86) ≤ 5 := by
  refine ⟨rfl, rfl, fun r hr hlast => ?_⟩
  have hv := bound5N43Table_every_valid_not_s1 r hr
  have hcf := hv.2.2.2.1
  have hlen : 2 ≤ r.w.length := by
    have h90 : bound5N43Table.all (fun x => Nat.ble 90 x.w.length) = true := rfl
    have hmem := List.all_eq_true.mp h90 r hr
    have := Nat.ble_eq.mp hmem
    omega
  have hcanon : IsCanonical r.w := by
    have hall : bound5N43Table.all (fun x =>
        !x.w.isEmpty && x.w.all (fun c => Nat.ble 1 c) && Nat.ble 2 (x.w.getLastD 0)) = true := rfl
    have hmem := List.all_eq_true.mp hall r hr
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, Nat.ble_eq] at hmem
    exact ⟨⟨hmem.1.1, hmem.1.2⟩, hmem.2⟩
  have hwa : (wordMatN r.w).a = 7 ^ 43 := by
    have hred := wordMatN_cfEuclidAux r.a (7 ^ 43) hv.1 hv.2.1
    have hgcd : Nat.gcd (7 ^ 43) r.a = 1 := by simpa [Nat.gcd_comm] using hv.2.2.1.gcd_eq_one
    have h1 := hred.2.1
    rw [hgcd, mul_one] at h1
    change (wordMatN (cfEuclid r.a (7 ^ 43))).a = 7 ^ 43 at h1
    rwa [hcf] at h1
  have hmax : maxList r.w ≤ 5 := by
    have hm := hv.2.2.2.2.1
    unfold maxQuot at hm
    rwa [hcf] at hm
  have hhead : r.w.headD 0 = 5 := by
    have hall : bound5N43Table.all (fun x => x.w.headD 0 == 5) = true := rfl
    exact beq_iff_eq.mp (List.all_eq_true.mp hall r hr)
  have hres := fold1_bound5_of_head5_last_le4_word hcanon hlen hwa (by norm_num) hmax hhead hlast
  simpa [← pow_mul] using hres

/-- Legacy backward-compatible summary of `bound5N43Table_forty_fold_to_n86_exact` retained for
frozen Comparator compatibility. -/
theorem bound5N43Table_forty_fold_to_n86 :
    (bound5N43Table.filter (fun r => Nat.ble (r.w.getLastD 0) 4)).length = 40 ∧
    ∀ r ∈ bound5N43Table, r.w.getLastD 0 ≤ 4 →
      HasZarembaWitness (7 ^ 86) 5 ∧ (foldWord r.w 1).getLastD 0 = 5 := by
  refine ⟨bound5N43Table_forty_fold_to_n86_exact.2.1, fun r hr hlast => ?_⟩
  have h := bound5N43Table_forty_fold_to_n86_exact.2.2 r hr hlast
  exact ⟨⟨(wordMatN (foldWord r.w 1)).c, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2⟩, h.2.2.2.1⟩

/-- Pure-kernel bound-5 witness for `7^86` obtained by applying one `F₁` fold to an eligible entry
(`r.w.getLastD 0 ≤ 4`) from the 40 eligible rows of `bound5N43Table`. -/
theorem thm1_bound5_n86 : HasZarembaWitness (7 ^ 86) 5 := by
  have hne : (bound5N43Table.filter (fun r => Nat.ble (r.w.getLastD 0) 4)) ≠ [] := by
    intro h
    have hlen := bound5N43Table_forty_fold_to_n86.1
    rw [h] at hlen
    exact absurd hlen (by decide)
  obtain ⟨r, hr_mem⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hr, hble⟩ := List.mem_filter.mp hr_mem
  exact (bound5N43Table_forty_fold_to_n86.2 r hr (Nat.ble_eq.mp hble)).1

/-- Extended Theorem 1 including `n = 86` via one `F₁` fold from `n = 43`. -/
theorem thm1_bound5_powers_of_7_with_n86 (n : ℕ) (hn : 1 ≤ n)
    (h : oddPart n ≤ 41 ∨ n = 43 ∨ n = 86) : HasZarembaWitness (7 ^ n) 5 := by
  rcases h with hle | rfl | rfl
  · exact thm1_bound5_powers_of_7 n hn (Or.inl hle)
  · exact thm1_bound5_n43
  · exact thm1_bound5_n86

/-- Unified headline summary combining the Zaremba existence and obstruction results across
bounds 2, 3, 4, 5, and 6: Theorem 1 (including `n = 86`), Proposition 2 base frontiers (odd part
`≤ 15` at bound 4, odd part `≤ 13` at bound 3, bound-2 failure at `7^7`, and bound-2 existence for
`n ∈ {1, 2, 3, 4, 5, 6, 8}`), and Proposition 4(3). -/
theorem paper_zaremba_main_summary :
    (∀ n : ℕ, 1 ≤ n → (oddPart n ≤ 41 ∨ n = 43 ∨ n = 86) → HasZarembaWitness (7 ^ n) 5) ∧
    (∀ n : ℕ, 1 ≤ n → oddPart n ≤ 15 → HasZarembaWitness (7 ^ n) 4) ∧
    (∀ n : ℕ, 1 ≤ n → oddPart n ≤ 13 → HasZarembaWitness (7 ^ n) 3) ∧
    (¬ HasZarembaWitness (7 ^ 7) 2) ∧
    (∀ n ∈ ([1, 2, 3, 4, 5, 6, 8] : List ℕ), HasZarembaWitness (7 ^ n) 2) ∧
    (∀ n : ℕ, 1 ≤ n → HasZarembaWitness (7 ^ n) 6) :=
  ⟨thm1_bound5_powers_of_7_with_n86, prop2_bound4_powers_of_7, prop2_bound3_powers_of_7,
   prop2_bound2_fails_at_7_pow_7, prop2_bound2_holds_1_to_6_and_8,
   prop4_bound6_closure_all_powers_of_7⟩

/-- Unified Edition 5 headline summary combining Theorem 1 (including `n = 86`), Proposition 2
extended through odd part `17` at both bound 4 and bound 3 (via the `7^15` S2 and `7^17` S1
bound-3 seeds), the bound-2 existence/nonexistence clauses for `1 ≤ n ≤ 8` (failure at `7^7`,
existence for `n ∈ {1, 2, 3, 4, 5, 6, 8}`), and Proposition 4(3). For the complete exact bound-2
numerator lists and counts through `7^8`, see the separately compared theorems
`prop2_bound2_exact_census` and `prop2_bound2_exact_counts`. -/
theorem paper_zaremba_main_summary_edition5 :
    (∀ n : ℕ, 1 ≤ n → (oddPart n ≤ 41 ∨ n = 43 ∨ n = 86) → HasZarembaWitness (7 ^ n) 5) ∧
    (∀ n : ℕ, 1 ≤ n → oddPart n ≤ 17 → HasZarembaWitness (7 ^ n) 4) ∧
    (∀ n : ℕ, 1 ≤ n → oddPart n ≤ 17 → HasZarembaWitness (7 ^ n) 3) ∧
    (¬ HasZarembaWitness (7 ^ 7) 2) ∧
    (∀ n ∈ ([1, 2, 3, 4, 5, 6, 8] : List ℕ), HasZarembaWitness (7 ^ n) 2) ∧
    (∀ n : ℕ, 1 ≤ n → HasZarembaWitness (7 ^ n) 6) :=
  ⟨thm1_bound5_powers_of_7_with_n86, prop2_bound4_powers_of_7_odd_part_le_17,
   prop2_bound3_powers_of_7_odd_part_le_17, prop2_bound2_fails_at_7_pow_7,
   prop2_bound2_holds_1_to_6_and_8, prop4_bound6_closure_all_powers_of_7⟩

end ZarembaPowersOf7
