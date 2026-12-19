/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import ZarembaPowersOf7.WitnessesBound5

import Mathlib.Tactic

/-!
# Proposition 2: Smaller-Bound Frontier for Powers of 7 (Bounds 4, 3, and 2)

Formalizes Proposition 2 (`prop:smaller-bounds`) of *Zaremba's Conjecture at Bound 5 for
Powers of 7 through Odd Part 41 and Exponent 43* (Tyler B. Hughes):

1. **Proposition 2(1) (Bound 4)**: all 8 explicit S1 witnesses for odd `c ∈ {1, 3, ..., 15}`
   plus Proposition 4(1) (`F₁` doubling) prove `HasZarembaWitness (7^n) 4` for every `n ≥ 1`
   with `oddPart n ≤ 15` (and hence every `1 ≤ n ≤ 16`; historical limit of this base table
   before the Edition 5 extension in Section 2b below, which settles odd part `≤ 17` and all `1 ≤ n ≤ 18`).
2. **Proposition 2(2) (Bound 3)**: Komatsu's seeds `5/7 = [0; 1, 2, 2]` and
   `30/49 = [0; 1, 1, 1, 1, 2, 1, 2]` (shape S2) plus 6 explicit S2 witnesses for
   `c ∈ {3, 5, ..., 13}` (extending Komatsu's `c ≤ 11` via `59,478,693,243 / 7^13`) and
   Proposition 4(2) prove `HasZarembaWitness (7^n) 3` for every `n ≥ 1` with `oddPart n ≤ 13`
   (and hence every `1 ≤ n ≤ 14`; historical limit of this base table before the Edition 5
   extension in Section 2b below, which settles odd part `≤ 17` and all `1 ≤ n ≤ 18`). Also verifies all 11 printed
   expansions from Komatsu (2005).
3. **Proposition 2(3) (Bound 2, exhaustive through `7^8`)**: certified Stern-Brocot /
   continued-fraction interval-pruning search `collectBound2` (using the self-inductive
   tail bound `4/3 ≤ x/y ≤ 11/4` for canonical words over `{1, 2}`) proves in pure-kernel
   Lean 4 (`rfl`, zero `native_decide`) the exact complete list of bound-2 coprime
   numerators for every `7^n` (`1 ≤ n ≤ 8`), confirming counts `1, 4, 4, 1, 5, 1, 0, 4`,
   existence for `n ∈ {1, 2, 3, 4, 5, 6, 8}`, and **exhaustive non-existence at `7^7`**
   (`¬ HasZarembaWitness (7^7) 2`).
-/

@[expose] public section

namespace ZarembaPowersOf7

/-! ## Section 1: Proposition 2(1) — Bound 4 through Odd Part 15 -/

def bound4S1Table : List (ℕ × ℕ × List ℕ) := [
  -- c = 1, len = 2, ends = (3, 2), a = 2
  (1, 2, [3, 2]),
  -- c = 3, len = 6, ends = (3, 2), a = 90
  (3, 90, [3, 1, 4, 3, 2, 2]),
  -- c = 5, len = 12, ends = (3, 3), a = 4397
  (5, 4397, [3, 1, 4, 1, 1, 1, 2, 2, 1, 3, 2, 3]),
  -- c = 7, len = 20, ends = (3, 2), a = 229435
  (7, 229435, [3, 1, 1, 2, 3, 2, 1, 1, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 1, 2]),
  -- c = 9, len = 21, ends = (2, 2), a = 15353104
  (9, 15353104, [2, 1, 1, 1, 2, 4, 3, 1, 3, 1, 1, 1, 2, 4, 4, 1, 3, 2, 1, 4, 2]),
  -- c = 11, len = 29, ends = (2, 2), a = 895227286
  (11, 895227286, [2, 4, 1, 3, 1, 3, 2, 4, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 2, 2, 3, 1, 2, 1, 2]),
  -- c = 13, len = 37, ends = (2, 3), a = 42583757710
  (13, 42583757710, [2, 3, 1, 1, 1, 2, 1, 1, 1, 2, 2, 1, 2, 1, 1, 1, 2, 3, 1, 1, 3, 1, 1, 1, 2, 1, 2, 1, 4, 1, 2, 2, 1, 1, 2, 1, 3]),
  -- c = 15, len = 39, ends = (3, 2), a = 1271091970240
  (15, 1271091970240, [3, 1, 2, 1, 3, 2, 2, 1, 3, 1, 1, 1, 4, 1, 2, 1, 2, 1, 4, 1, 2, 3, 1, 1, 2, 3, 1, 1, 2, 2, 1, 2, 1, 2, 2, 1, 1, 3, 2])
]

theorem bound4S1Table_exponents :
    bound4S1Table.map Prod.fst = [1, 3, 5, 7, 9, 11, 13, 15] := rfl

set_option maxRecDepth 32768 in
theorem bound4S1Table_all_valid :
    bound4S1Table.all (fun r => checkS1Witness (7 ^ r.1) r.2.1 4 r.2.2) = true := rfl

theorem hasS1Witness_bound4_odd_le_15 {c : ℕ} (hodd : Odd c) (hle : c ≤ 15) :
    HasS1Witness (7 ^ c) 4 := by
  have hmem : c ∈ bound4S1Table.map Prod.fst := by
    rw [bound4S1Table_exponents]
    rcases hodd with ⟨k, rfl⟩
    have hk : k ≤ 7 := by omega
    interval_cases k <;> decide
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨c', a, w⟩, hrow, rfl⟩
  have hchk : checkS1Witness (7 ^ c') a 4 w = true :=
    List.all_eq_true.mp bound4S1Table_all_valid ⟨c', a, w⟩ hrow
  have hvalid := isS1_of_checkS1Witness hchk
  exact ⟨w, hvalid.1, hvalid.2.1⟩

/-- **Proposition 2(1) (Bound 4)**: for every `n ≥ 1` with `oddPart n ≤ 15`, `7^n` admits
a coprime numerator with `K(a / 7^n) ≤ 4`. -/
theorem prop2_bound4_powers_of_7 (n : ℕ) (hn : 1 ≤ n) (hle : oddPart n ≤ 15) :
    HasZarembaWitness (7 ^ n) 4 := by
  have hodd : Odd (oddPart n) := odd_oddPart (by omega)
  have hmul : oddPart n * 2 ^ n.factorization 2 = n := oddPart_mul_two_pow n
  rw [← hmul]
  exact hasZarembaWitness_of_hasS1Witness
    (prop4_s1_doubling (by omega) (hasS1Witness_bound4_odd_le_15 hodd hle) (n.factorization 2))

/-- **Proposition 2(1) Corollary**: every `1 ≤ n ≤ 16` is settled at bound 4 from the
odd-part `≤ 15` base table (extended to all odd parts `≤ 17` and `1 ≤ n ≤ 18` in Section 2b below). -/
theorem prop2_bound4_all_le_16 (n : ℕ) (hn1 : 1 ≤ n) (hn16 : n ≤ 16) :
    HasZarembaWitness (7 ^ n) 4 := by
  apply prop2_bound4_powers_of_7 n hn1
  by_cases h15 : n ≤ 15
  · exact le_trans (Nat.div_le_self n _) h15
  · have h16 : n = 16 := by omega
    subst h16
    have h1 : oddPart (1 * 2 ^ 4) = 1 := oddPart_mul_pow_two ⟨0, by omega⟩
    have heq : (16 : ℕ) = 1 * 2 ^ 4 := rfl
    rw [heq, h1]
    omega

/-! ## Section 2: Proposition 2(2) — Bound 3 through Odd Part 13 & Komatsu (2005) -/

def checkS2Witness (q a k : ℕ) (w : List ℕ) : Bool :=
  let col := wordFirstCol w
  col.1 == q && col.2 == a &&
  Nat.ble 3 k && Nat.ble 3 w.length &&
  w.all (fun c => Nat.ble 1 c && Nat.ble c k) &&
  w.headD 0 == 1 && w.tail.headD 0 == 1 && w.getLastD 0 == 2

theorem isS2_of_checkS2Witness {q a k : ℕ} {w : List ℕ}
    (h : checkS2Witness q a k w = true) :
    IsS2 w k ∧ (wordMatN w).a = q ∧ (wordMatN w).c = a := by
  unfold checkS2Witness at h
  simp only [Bool.and_eq_true, and_assoc, beq_iff_eq, Nat.ble_eq, List.all_eq_true,
    wordFirstCol_eq_wordMatN] at h
  rcases h with ⟨hq, ha, hk, hlen, hall, hh1, hh2, hlast⟩
  have hne : w ≠ [] := by intro hemp; subst hemp; simp at hlen
  have hcanon : IsCanonical w := ⟨⟨hne, fun c hc => (hall c hc).1⟩, by omega⟩
  have hmax : maxList w ≤ k := maxList_le_iff.mpr (fun c hc => (hall c hc).2)
  exact ⟨⟨hcanon, hk, hlen, hmax, hh1, hh2, hlast⟩, hq, ha⟩

def bound3S2Table : List (ℕ × ℕ × List ℕ) := [
  -- c = 3, len = 9, a = 198
  (3, 198, [1, 1, 2, 1, 2, 1, 3, 1, 2]),
  -- c = 5, len = 15, a = 9423
  (5, 9423, [1, 1, 3, 1, 1, 1, 1, 1, 3, 1, 2, 3, 1, 1, 2]),
  -- c = 7, len = 20, a = 459782
  (7, 459782, [1, 1, 3, 1, 3, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 3, 2, 2]),
  -- c = 9, len = 26, a = 23244491
  (9, 23244491, [1, 1, 2, 1, 3, 1, 2, 1, 2, 2, 3, 1, 1, 1, 1, 2, 3, 1, 1, 1, 1, 3, 1, 2, 1, 2]),
  -- c = 11, len = 31, a = 1205149989
  (11, 1205149989, [1, 1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 2, 3, 3, 1, 2, 1, 1, 1, 2, 3, 1, 2, 1, 1, 2, 1, 3, 3, 2, 2]),
  -- c = 13, len = 44, a = 59478693243
  (13, 59478693243, [1, 1, 1, 1, 2, 3, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2])
]

theorem bound3S2Table_exponents :
    bound3S2Table.map Prod.fst = [3, 5, 7, 9, 11, 13] := rfl

set_option maxRecDepth 32768 in
theorem bound3S2Table_all_valid :
    bound3S2Table.all (fun r => checkS2Witness (7 ^ r.1) r.2.1 3 r.2.2) = true := rfl

/-- Komatsu's seed `5 / 7 = [0; 1, 2, 2]` (bound 3 for `7^1`). -/
theorem komatsu_seed_5_7 : HasZarembaWitness (7 ^ 1) 3 := by
  have hchk : checkCanonWitness (7 ^ 1) 5 3 [1, 2, 2] = true := rfl
  have hv := canonWitness_of_checkCanonWitness hchk
  exact ⟨5, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩

/-- Komatsu's S2 seed `30 / 49 = [0; 1, 1, 1, 1, 2, 1, 2]` (bound 3 for `7^2`, doubling
to `7^(2^j)` for all `j ≥ 1`). -/
theorem komatsu_seed_30_49 : HasS2Witness (7 ^ 2) 3 := by
  have hchk : checkS2Witness (7 ^ 2) 30 3 [1, 1, 1, 1, 2, 1, 2] = true := rfl
  have hv := isS2_of_checkS2Witness hchk
  exact ⟨[1, 1, 1, 1, 2, 1, 2], hv.1, hv.2.1⟩

theorem hasS2Witness_bound3_odd_3_to_13 {c : ℕ} (hodd : Odd c) (h3 : 3 ≤ c) (hle : c ≤ 13) :
    HasS2Witness (7 ^ c) 3 := by
  have hmem : c ∈ bound3S2Table.map Prod.fst := by
    rw [bound3S2Table_exponents]
    rcases hodd with ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by omega
    have hk6 : k ≤ 6 := by omega
    interval_cases k <;> decide
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨c', a, w⟩, hrow, rfl⟩
  have hchk : checkS2Witness (7 ^ c') a 3 w = true :=
    List.all_eq_true.mp bound3S2Table_all_valid ⟨c', a, w⟩ hrow
  have hvalid := isS2_of_checkS2Witness hchk
  exact ⟨w, hvalid.1, hvalid.2.1⟩

/-- **Proposition 2(2) (Bound 3)**: for every `n ≥ 1` with `oddPart n ≤ 13`, `7^n` admits
a coprime numerator with `K(a / 7^n) ≤ 3`. -/
theorem prop2_bound3_powers_of_7 (n : ℕ) (hn : 1 ≤ n) (hle : oddPart n ≤ 13) :
    HasZarembaWitness (7 ^ n) 3 := by
  have hodd : Odd (oddPart n) := odd_oddPart (by omega)
  have hmul : oddPart n * 2 ^ n.factorization 2 = n := oddPart_mul_two_pow n
  by_cases hc1 : oddPart n = 1
  · cases hj : n.factorization 2 with
    | zero =>
      have hn1 : n = 1 := by rw [← hmul, hc1, hj]; norm_num
      subst hn1; exact komatsu_seed_5_7
    | succ j' =>
      have hn_eq : n = 2 * 2 ^ j' := by rw [← hmul, hc1, hj, one_mul, pow_succ']
      rw [hn_eq]
      exact hasZarembaWitness_of_hasS2Witness (prop4_s2_doubling komatsu_seed_30_49 j')
  · have h3 : 3 ≤ oddPart n := by rcases hodd with ⟨k, hk⟩; omega
    rw [← hmul]
    exact hasZarembaWitness_of_hasS2Witness
      (prop4_s2_doubling (hasS2Witness_bound3_odd_3_to_13 hodd h3 hle) (n.factorization 2))

/-- **Proposition 2(2) Corollary**: every `1 ≤ n ≤ 14` is settled at bound 3 from the
odd-part `≤ 13` base table (extended to all odd parts `≤ 17` and `1 ≤ n ≤ 18` in Section 2b below). -/
theorem prop2_bound3_all_le_14 (n : ℕ) (hn1 : 1 ≤ n) (hn14 : n ≤ 14) :
    HasZarembaWitness (7 ^ n) 3 := by
  apply prop2_bound3_powers_of_7 n hn1
  by_cases h13 : n ≤ 13
  · exact le_trans (Nat.div_le_self n _) h13
  · have h14 : n = 14 := by omega
    subst h14
    have h7 : oddPart (7 * 2 ^ 1) = 7 := oddPart_mul_pow_two ⟨3, by omega⟩
    have heq : (14 : ℕ) = 7 * 2 ^ 1 := rfl
    rw [heq, h7]
    omega

/-! ## Section 2b: Edition 5 Extension — Bound-3 Seeds for `7^15` (S2) and `7^17` (S1) -/

/-- Monotonicity of `HasS1Witness` in the partial-quotient bound `k`. -/
theorem hasS1Witness_mono {q k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : HasS1Witness q k₁) :
    HasS1Witness q k₂ := by
  rcases h with ⟨w, ⟨hcan, hlen, hmax, hh1, hh2, hl1, hl2⟩, hq⟩
  exact ⟨w, ⟨hcan, hlen, le_trans hmax hk, hh1, by omega, hl1, by omega⟩, hq⟩

/-- Monotonicity of `HasZarembaWitness` in the partial-quotient bound `k`. -/
theorem hasZarembaWitness_mono {q k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (h : HasZarembaWitness q k₁) :
    HasZarembaWitness q k₂ := by
  rcases h with ⟨a, ha0, hlt, hcop, hmax⟩
  exact ⟨a, ha0, hlt, hcop, le_trans hmax hk⟩

/-- Explicit S2 bound-3 continued fraction word for `2934154380156 / 7^15` (length 44, starts `(1, 1)`, ends `2`). -/
def bound3Seed15Word : List ℕ :=
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 1, 3, 1, 1, 1, 2, 2, 3, 2,
   1, 3, 2, 3, 2, 1, 1, 2, 2, 3, 2, 3, 2]

/-- Explicit S1 bound-3 continued fraction word for `96358713938786 / 7^17` (length 43, ends `(2, 2)`). -/
def bound3Seed17Word : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 2, 3, 3, 1, 3, 3, 2, 1, 3, 2, 1, 1, 1, 1, 2,
   1, 1, 2, 1, 1, 1, 3, 1, 2, 3, 1, 2]

set_option maxRecDepth 32768 in
theorem bound3Seed15Word_valid :
    checkS2Witness (7 ^ 15) 2934154380156 3 bound3Seed15Word = true := rfl

set_option maxRecDepth 32768 in
theorem bound3Seed17Word_valid :
    checkS1Witness (7 ^ 17) 96358713938786 3 bound3Seed17Word = true := rfl

/-- Explicit S2 bound-3 seed for `7^15`: `a = 2,934,154,380,156`, `gcd(a, 7^15) = 1`,
continued fraction length 44, exact maximum partial quotient 3, shape S2 (`(1, 1)` to `2`). -/
theorem prop2_bound3_seed_7_pow_15_s2 :
    0 < 2934154380156 ∧ 2934154380156 < 7 ^ 15 ∧
    Nat.Coprime 2934154380156 (7 ^ 15) ∧
    maxQuot 2934154380156 (7 ^ 15) = 3 ∧
    IsS2 (cfEuclid 2934154380156 (7 ^ 15)) 3 ∧
    (cfEuclid 2934154380156 (7 ^ 15)).length = 44 ∧
    HasS2Witness (7 ^ 15) 3 ∧ HasZarembaWitness (7 ^ 15) 3 := by
  have hv := isS2_of_checkS2Witness bound3Seed15Word_valid
  have hcf := cfEuclid_of_canonical hv.1.1
  rw [hv.2.1, hv.2.2] at hcf
  have hmax : maxQuot 2934154380156 (7 ^ 15) = 3 := by
    unfold maxQuot; rw [hcf.2.2.2.1]; rfl
  have hlen : bound3Seed15Word.length = 44 := rfl
  refine ⟨hcf.1, hcf.2.1, hcf.2.2.1, hmax, ?_, ?_, ⟨bound3Seed15Word, hv.1, hv.2.1⟩,
    ⟨2934154380156, hcf.1, hcf.2.1, hcf.2.2.1, le_of_eq hmax⟩⟩
  · rw [hcf.2.2.2.1]; exact hv.1
  · rw [hcf.2.2.2.1]; exact hlen

/-- Explicit S1 bound-3 seed for `7^17`: `a = 96,358,713,938,786`, `gcd(a, 7^17) = 1`,
continued fraction length 43, exact maximum partial quotient 3, shape S1 (endpoints `(2, 2)`). -/
theorem prop2_bound3_seed_7_pow_17_s1 :
    0 < 96358713938786 ∧ 96358713938786 < 7 ^ 17 ∧
    Nat.Coprime 96358713938786 (7 ^ 17) ∧
    maxQuot 96358713938786 (7 ^ 17) = 3 ∧
    IsS1 (cfEuclid 96358713938786 (7 ^ 17)) 3 ∧
    (cfEuclid 96358713938786 (7 ^ 17)).length = 43 ∧
    HasS1Witness (7 ^ 17) 3 ∧ HasZarembaWitness (7 ^ 17) 3 := by
  have hv := isS1_of_checkS1Witness bound3Seed17Word_valid
  have hcf := cfEuclid_of_canonical hv.1.1
  rw [hv.2.1, hv.2.2.1] at hcf
  have hmax : maxQuot 96358713938786 (7 ^ 17) = 3 := by
    unfold maxQuot; rw [hcf.2.2.2.1]; rfl
  have hlen : bound3Seed17Word.length = 43 := rfl
  refine ⟨hcf.1, hcf.2.1, hcf.2.2.1, hmax, ?_, ?_, ⟨bound3Seed17Word, hv.1, hv.2.1⟩,
    ⟨96358713938786, hcf.1, hcf.2.1, hcf.2.2.1, le_of_eq hmax⟩⟩
  · rw [hcf.2.2.2.1]; exact hv.1
  · rw [hcf.2.2.2.1]; exact hlen

/-- Infinite S2 doubling corollary at bound 3 for `7^(15 * 2^j)` (`j ≥ 0`). -/
theorem prop2_bound3_doubling_15 (j : ℕ) :
    HasS2Witness (7 ^ (15 * 2 ^ j)) 3 ∧ HasZarembaWitness (7 ^ (15 * 2 ^ j)) 3 := by
  have hs2 := prop4_s2_doubling prop2_bound3_seed_7_pow_15_s2.2.2.2.2.2.2.1 j
  exact ⟨hs2, hasZarembaWitness_of_hasS2Witness hs2⟩

/-- Infinite S1 doubling corollary at bound 3 for `7^(17 * 2^j)` (`j ≥ 0`). -/
theorem prop2_bound3_doubling_17 (j : ℕ) :
    HasS1Witness (7 ^ (17 * 2 ^ j)) 3 ∧ HasZarembaWitness (7 ^ (17 * 2 ^ j)) 3 := by
  have hs1 := prop4_s1_doubling (by omega) prop2_bound3_seed_7_pow_17_s1.2.2.2.2.2.2.1 j
  exact ⟨hs1, hasZarembaWitness_of_hasS1Witness hs1⟩

/-- **Proposition 2(2) (Edition 5, Bound 3 through Odd Part 17)**: for every `n ≥ 1` with
`oddPart n ≤ 17`, `7^n` admits a coprime numerator with `K(a / 7^n) ≤ 3`. -/
theorem prop2_bound3_powers_of_7_odd_part_le_17 (n : ℕ) (hn : 1 ≤ n) (hle : oddPart n ≤ 17) :
    HasZarembaWitness (7 ^ n) 3 := by
  have hodd : Odd (oddPart n) := odd_oddPart (by omega)
  have hmul : oddPart n * 2 ^ n.factorization 2 = n := oddPart_mul_two_pow n
  by_cases h13 : oddPart n ≤ 13
  · exact prop2_bound3_powers_of_7 n hn h13
  · have hcases : oddPart n = 15 ∨ oddPart n = 17 := by
      rcases hodd with ⟨k, hk⟩
      omega
    rcases hcases with h15 | h17
    · rw [← hmul, h15]
      exact (prop2_bound3_doubling_15 (n.factorization 2)).2
    · rw [← hmul, h17]
      exact (prop2_bound3_doubling_17 (n.factorization 2)).2

/-- **Proposition 2(2) Corollary (Edition 5)**: every `1 ≤ n ≤ 18` is settled at bound 3
(this theorem covers `1 ≤ n ≤ 18`; `n = 19` is the smallest exponent outside this formalized range). -/
theorem prop2_bound3_all_le_18 (n : ℕ) (hn1 : 1 ≤ n) (hn18 : n ≤ 18) :
    HasZarembaWitness (7 ^ n) 3 := by
  apply prop2_bound3_powers_of_7_odd_part_le_17 n hn1
  by_cases h17 : n ≤ 17
  · exact le_trans (Nat.div_le_self n _) h17
  · have h18 : n = 18 := by omega
    subst h18
    have h9 : oddPart (9 * 2 ^ 1) = 9 := oddPart_mul_pow_two ⟨4, by omega⟩
    have heq : (18 : ℕ) = 9 * 2 ^ 1 := rfl
    rw [heq, h9]
    omega

/-- S1 bound-4 witnesses for every odd `c ≤ 17` (combining `bound4S1Table` through `c = 15`
with the S1 bound-3 seed at `c = 17`). -/
theorem hasS1Witness_bound4_odd_le_17 {c : ℕ} (hodd : Odd c) (hle : c ≤ 17) :
    HasS1Witness (7 ^ c) 4 := by
  by_cases h15 : c ≤ 15
  · exact hasS1Witness_bound4_odd_le_15 hodd h15
  · have h17 : c = 17 := by rcases hodd with ⟨k, hk⟩; omega
    subst h17
    exact hasS1Witness_mono (by omega) prop2_bound3_seed_7_pow_17_s1.2.2.2.2.2.2.1

/-- **Proposition 2(1) Doubling Family (Edition 5, Bound 4 through Odd Part 17)**: for every odd
`c ≤ 17` and every `j ≥ 0`, `7^(c * 2^j)` admits both an S1 bound-4 witness and a Zaremba
bound-4 witness. -/
theorem prop2_bound4_odd_part_le_17 (c j : ℕ) (hodd : Odd c) (hle : c ≤ 17) :
    HasS1Witness (7 ^ (c * 2 ^ j)) 4 ∧ HasZarembaWitness (7 ^ (c * 2 ^ j)) 4 := by
  have hs1 := prop4_s1_doubling (by omega) (hasS1Witness_bound4_odd_le_17 hodd hle) j
  exact ⟨hs1, hasZarembaWitness_of_hasS1Witness hs1⟩

/-- **Proposition 2(1) (Edition 5, Bound 4 through Odd Part 17)**: for every `n ≥ 1` with
`oddPart n ≤ 17`, `7^n` admits a coprime numerator with `K(a / 7^n) ≤ 4`. -/
theorem prop2_bound4_powers_of_7_odd_part_le_17 (n : ℕ) (hn : 1 ≤ n) (hle : oddPart n ≤ 17) :
    HasZarembaWitness (7 ^ n) 4 := by
  have hodd : Odd (oddPart n) := odd_oddPart (by omega)
  have hmul : oddPart n * 2 ^ n.factorization 2 = n := oddPart_mul_two_pow n
  rw [← hmul]
  exact (prop2_bound4_odd_part_le_17 (oddPart n) (n.factorization 2) hodd hle).2

/-- **Proposition 2(1) Corollary (Edition 5)**: every `1 ≤ n ≤ 18` is settled at bound 4
(this theorem covers `1 ≤ n ≤ 18`; `n = 19` is the smallest exponent outside this formalized range). -/
theorem prop2_bound4_all_le_18 (n : ℕ) (hn1 : 1 ≤ n) (hn18 : n ≤ 18) :
    HasZarembaWitness (7 ^ n) 4 :=
  hasZarembaWitness_mono (by omega) (prop2_bound3_all_le_18 n hn1 hn18)

/-- All 11 printed expansions in Komatsu (2005) for powers of 7 verified in pure kernel. -/
def komatsu2005Table : List (ℕ × ℕ × List ℕ) := [
  (7, 5, [1, 2, 2]),
  (49, 30, [1, 1, 1, 1, 2, 1, 2]),
  (2401, 1469, [1, 1, 1, 1, 2, 1, 3, 1, 1, 2, 1, 1, 2]),
  (2401, 1471, [1, 1, 1, 1, 2, 1, 1, 3, 1, 2, 1, 1, 2]),
  (5764801, 3531870, [1, 1, 1, 1, 2, 1, 1, 3, 1, 2, 1, 1, 3, 1, 1, 1, 2, 1, 3, 1, 1, 2, 1, 1, 2]),
  (5764801, 3531872, [1, 1, 1, 1, 2, 1, 1, 3, 1, 2, 1, 1, 1, 3, 1, 1, 2, 1, 3, 1, 1, 2, 1, 1, 2]),
  (343, 199, [1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2]),
  (16807, 9861, [1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 2]),
  (823543, 475635, [1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 3, 2, 1, 1, 1, 2, 1, 2, 1, 2, 1, 2]),
  (40353607, 23670145, [1, 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1, 2]),
  (1977326743, 1141612802, [1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 2, 2, 2, 2, 2, 1, 1, 1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2])
]

set_option maxRecDepth 32768 in
theorem komatsu2005_all_11_verified :
    komatsu2005Table.length = 11 ∧
    komatsu2005Table.all (fun r => checkCanonWitness r.1 r.2.1 3 r.2.2) = true := ⟨rfl, rfl⟩

/-! ## Section 3: Proposition 2(3) — Exhaustive Bound-2 Search through `7^8` & Failure at `7^7` -/

/-- Self-inductive tail ratio invariant for canonical words over `{1, 2}`:
every nonempty canonical word `u` with all entries `∈ {1, 2}` and `(x, y) = ((wordMatN u).a, (wordMatN u).c)`
has `1 ≤ y`, `2 ≤ x`, `4 * y ≤ 3 * x` (`x/y ≥ 4/3`), and `4 * x ≤ 11 * y` (`x/y ≤ 11/4`). -/
theorem bound2_canonical_tail_bounds {u : List ℕ}
    (hcanon : IsCanonical u) (hmax : maxList u ≤ 2) :
    1 ≤ (wordMatN u).c ∧ 2 ≤ (wordMatN u).a ∧
    4 * (wordMatN u).c ≤ 3 * (wordMatN u).a ∧
    4 * (wordMatN u).a ≤ 11 * (wordMatN u).c := by
  induction u with
  | nil => exact absurd rfl hcanon.1.1
  | cons d ds ih =>
    have hpos := hcanon.1.2
    have hlast := hcanon.2
    have hd1 : 1 ≤ d := hpos d (by simp)
    have hd2 : d ≤ 2 := by simp only [maxList, Nat.max_le] at hmax; exact hmax.1
    cases ds with
    | nil =>
      simp only [getLastD_singleton_nat] at hlast
      have hd_eq : d = 2 := by omega
      subst hd_eq
      simp [wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one]
    | cons d2 ds2 =>
      have hpos' : ∀ c ∈ d2 :: ds2, 1 ≤ c := fun c hc => hpos c (by simp [hc])
      have hlast' : 2 ≤ (d2 :: ds2).getLastD 0 := by simpa [List.getLastD_cons] using hlast
      have hmax' : maxList (d2 :: ds2) ≤ 2 := by
        simp only [maxList, Nat.max_le] at hmax ⊢; exact hmax.2
      obtain ⟨hy, hx, hlo, hhi⟩ := ih ⟨⟨List.cons_ne_nil _ _, hpos'⟩, hlast'⟩ hmax'
      rw [wordMatN]
      simp only [Mat2N.mul, Mat2N.M, one_mul, zero_mul, add_zero]
      have hd_cases : d = 1 ∨ d = 2 := by omega
      rcases hd_cases with rfl | rfl <;> refine ⟨by omega, by omega, by omega, by omega⟩

/-- Auxiliary Stern-Brocot / continued-fraction interval-pruning enumerator for canonical
bound-2 extensions of a supplied prefix state `(q, qPrev, p, pPrev, parity, lastD)` reaching
denominator `Q` (`7 ∣ Q`). Returns `none` only if `fuel` runs out; `some hits` guarantees that
every coprime `a ∈ (0, Q)` whose canonical bound-2 expansion extends the supplied prefix state
(together with all elements already in `acc`) belongs to `hits`. Global completeness over all
coprime `a ∈ (0, Q)` with `K(a / Q) ≤ 2` is obtained from the top-level call `collectBound2 Q fuel`
below (which starts from the empty prefix). -/
def collectBound2Aux (Q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, _, _, _, _, _ => none
  | fuel + 1, q, qPrev, p, pPrev, parity, lastD, acc =>
    if q == Q then
      some (if lastD == 2 then p :: acc else acc)
    else if Q < q then
      some acc
    else
      let nA := 4 * p + 3 * pPrev
      let dA := 4 * q + 3 * qPrev
      let nB := 11 * p + 4 * pPrev
      let dB := 11 * q + 4 * qPrev
      let loA := if !parity then (Q * nB + dB - 1) / dB else (Q * nA + dA - 1) / dA
      let hiA := if !parity then (Q * nA) / dA else (Q * nB) / dB
      if hiA < loA then
        some acc
      else if loA == hiA && loA % 7 == 0 then
        some acc
      else
        match collectBound2Aux Q fuel (2 * q + qPrev) q (2 * p + pPrev) p (!parity) 2 acc with
        | none => none
        | some acc2 =>
          collectBound2Aux Q fuel (q + qPrev) q (p + pPrev) p (!parity) 1 acc2

def collectBound2 (Q fuel : ℕ) : Option (List ℕ) :=
  collectBound2Aux Q fuel 1 0 0 1 false 0 []

private theorem collectBound2Aux_mono {Q fuel q qPrev p pPrev parity lastD acc res x}
    (h : collectBound2Aux Q fuel q qPrev p pPrev parity lastD acc = some res)
    (hx : x ∈ acc) : x ∈ res := by
  induction fuel generalizing q qPrev p pPrev parity lastD acc res with
  | zero => simp [collectBound2Aux] at h
  | succ fuel ih =>
    unfold collectBound2Aux at h
    by_cases h1 : (q == Q) = true
    · simp only [h1, ↓reduceIte] at h
      injection h with h; subst h
      by_cases hd : (lastD == 2) = true <;> simp [hd, hx]
    · simp only [h1] at h
      by_cases h2 : Q < q
      · simp only [h2, ↓reduceIte] at h
        injection h with h; subst h; exact hx
      · simp only [h2, ↓reduceIte] at h
        set nA := 4 * p + 3 * pPrev
        set dA := 4 * q + 3 * qPrev
        set nB := 11 * p + 4 * pPrev
        set dB := 11 * q + 4 * qPrev
        set loA := if !parity then (Q * nB + dB - 1) / dB else (Q * nA + dA - 1) / dA
        set hiA := if !parity then (Q * nA) / dA else (Q * nB) / dB
        change (if hiA < loA then some acc else if (loA == hiA && loA % 7 == 0) = true then some acc else _) = some res at h
        by_cases h3 : hiA < loA
        · simp only [h3, ↓reduceIte] at h
          injection h with h; subst h; exact hx
        · simp only [h3, ↓reduceIte] at h
          by_cases h4 : (loA == hiA && loA % 7 == 0) = true
          · simp only [h4, ↓reduceIte] at h
            injection h with h; subst h; exact hx
          · simp only [h4, ↓reduceIte] at h
            cases hrec : collectBound2Aux Q fuel (2 * q + qPrev) q (2 * p + pPrev) p (!parity) 2 acc with
            | none => rw [hrec] at h; simp at h
            | some acc2 =>
              rw [hrec] at h
              dsimp only at h
              exact ih h (ih hrec hx)

private theorem nat_ceil_div_le {A N D : ℕ} (hD : 0 < D) (h : N ≤ A * D) :
    (N + D - 1) / D ≤ A := by
  have hmul : (A + 1) * D = A * D + D := by ring
  have h1 : N + D - 1 < (A + 1) * D := by omega
  have h2 : (N + D - 1) / D < A + 1 := (Nat.div_lt_iff_lt_mul hD).mpr h1
  omega

/-- **Completeness theorem for `collectBound2Aux`**: whenever `collectBound2Aux` succeeds
on prefix `w`, every canonical bound-2 extension `w ++ u` with denominator `Q` (`7 ∣ Q`) and
coprime numerator `A` has `A ∈ res`. -/
theorem collectBound2Aux_complete {Q : ℕ} (h7 : 7 ∣ Q) :
    ∀ (fuel : ℕ) (w u : List ℕ) (acc res : List ℕ),
      IsCanonical (w ++ u) →
      maxList (w ++ u) ≤ 2 →
      (wordMatN (w ++ u)).a = Q →
      Nat.Coprime (wordMatN (w ++ u)).c Q →
      collectBound2Aux Q fuel (wordMatN w).a (wordMatN w).b (wordMatN w).c (wordMatN w).d
        (w.length % 2 == 1) (w.getLastD 0) acc = some res →
      (wordMatN (w ++ u)).c ∈ res := by
  intro fuel
  induction fuel with
  | zero =>
    intro w u acc res _ _ _ _ hrun
    simp [collectBound2Aux] at hrun
  | succ fuel ih =>
    intro w u acc res hcanon hmax hQ hcop hrun
    set q := (wordMatN w).a
    set qPrev := (wordMatN w).b
    set p := (wordMatN w).c
    set pPrev := (wordMatN w).d
    set parity := (w.length % 2 == 1)
    set lastD := w.getLastD 0
    cases u with
    | nil =>
      simp only [List.append_nil] at hcanon hmax hQ hcop ⊢
      have hlast2 : lastD = 2 := by
        have hge2 : 2 ≤ lastD := hcanon.2
        have hmem_last : lastD ∈ w := by
          cases hrev : w.reverse with
          | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hcanon.1.1
          | cons l rs =>
            have hw_eq : w = rs.reverse ++ [l] := by
              simpa [hrev] using (List.reverse_reverse w).symm
            have hl : lastD = l := by
              simp only [lastD]; rw [hw_eq, getLastD_append_singleton]
            rw [hl, hw_eq]; simp
        have hle2 : lastD ≤ 2 := maxList_le_iff.mp hmax lastD hmem_last
        omega
      have hqQ : q = Q := hQ
      unfold collectBound2Aux at hrun
      simp only [hqQ, beq_self_eq_true, ↓reduceIte, hlast2] at hrun
      injection hrun with hres
      change p ∈ res
      rw [← hres]
      exact List.mem_cons_self
    | cons d u' =>
      have hu_canon : IsCanonical (d :: u') := by
        refine ⟨⟨List.cons_ne_nil _ _, fun c hc => hcanon.1.2 c (by simp [hc])⟩, ?_⟩
        have hlast := hcanon.2
        rwa [getLastD_append_cons_nat] at hlast
      have hu_max : maxList (d :: u') ≤ 2 := by
        rw [maxList_append] at hmax
        exact le_trans (le_max_right _ _) hmax
      have hw_pos : ∀ c ∈ w, 1 ≤ c := fun c hc => hcanon.1.2 c (by simp [hc])
      have hq_ge1 : 1 ≤ q := (wordMatN_pos_bounds hw_pos).1
      obtain ⟨hy1, hx2, hlo_xy, hhi_xy⟩ := bound2_canonical_tail_bounds hu_canon hu_max
      set x := (wordMatN (d :: u')).a
      set y := (wordMatN (d :: u')).c
      set A := (wordMatN (w ++ d :: u')).c
      have hQ_eq : Q = q * x + qPrev * y := by
        rw [← hQ, wordMatN_append]; rfl
      have hA_eq : A = p * x + pPrev * y := by
        simp only [A, wordMatN_append]; rfl
      have hq_lt_Q : q < Q := by
        have h1 : q * 2 ≤ q * x := Nat.mul_le_mul_left q hx2
        omega
      have hdet : (q : ℤ) * pPrev - (qPrev : ℤ) * p = (-1 : ℤ) ^ w.length := det_wordMatN w
      set nA := 4 * p + 3 * pPrev
      set dA := 4 * q + 3 * qPrev
      set nB := 11 * p + 4 * pPrev
      set dB := 11 * q + 4 * qPrev
      have hdA_pos : 0 < dA := by omega
      have hdB_pos : 0 < dB := by omega
      have hcrossA : (A : ℤ) * dA - (Q : ℤ) * nA =
          ((q : ℤ) * pPrev - (qPrev : ℤ) * p) * (4 * (y : ℤ) - 3 * (x : ℤ)) := by
        have hQZ : (Q : ℤ) = (q : ℤ) * x + (qPrev : ℤ) * y := by exact_mod_cast hQ_eq
        have hAZ : (A : ℤ) = (p : ℤ) * x + (pPrev : ℤ) * y := by exact_mod_cast hA_eq
        have hnAZ : (nA : ℤ) = 4 * (p : ℤ) + 3 * (pPrev : ℤ) := by simp only [nA]; push_cast; ring
        have hdAZ : (dA : ℤ) = 4 * (q : ℤ) + 3 * (qPrev : ℤ) := by simp only [dA]; push_cast; ring
        rw [hQZ, hAZ, hnAZ, hdAZ]; ring
      have hcrossB : (A : ℤ) * dB - (Q : ℤ) * nB =
          ((q : ℤ) * pPrev - (qPrev : ℤ) * p) * (11 * (y : ℤ) - 4 * (x : ℤ)) := by
        have hQZ : (Q : ℤ) = (q : ℤ) * x + (qPrev : ℤ) * y := by exact_mod_cast hQ_eq
        have hAZ : (A : ℤ) = (p : ℤ) * x + (pPrev : ℤ) * y := by exact_mod_cast hA_eq
        have hnBZ : (nB : ℤ) = 11 * (p : ℤ) + 4 * (pPrev : ℤ) := by simp only [nB]; push_cast; ring
        have hdBZ : (dB : ℤ) = 11 * (q : ℤ) + 4 * (qPrev : ℤ) := by simp only [dB]; push_cast; ring
        rw [hQZ, hAZ, hnBZ, hdBZ]; ring
      set loA := if !parity then (Q * nB + dB - 1) / dB else (Q * nA + dA - 1) / dA
      set hiA := if !parity then (Q * nA) / dA else (Q * nB) / dB
      have hlo_Z : 4 * (y : ℤ) ≤ 3 * (x : ℤ) := by exact_mod_cast hlo_xy
      have hhi_Z : 4 * (x : ℤ) ≤ 11 * (y : ℤ) := by exact_mod_cast hhi_xy
      have hbounds : loA ≤ A ∧ A ≤ hiA := by
        by_cases hpar : w.length % 2 = 0
        · have hp_false : parity = false := by simp only [parity, hpar]; decide
          have hpow1 : (-1 : ℤ) ^ w.length = 1 := by
            obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hpar
            rw [hk, pow_mul]; norm_num
          rw [hpow1] at hdet
          have hAdA : A * dA ≤ Q * nA := by
            have hZ : (A : ℤ) * dA - (Q : ℤ) * nA ≤ 0 := by rw [hcrossA, hdet]; linarith
            exact_mod_cast (by linarith : (A : ℤ) * dA ≤ (Q : ℤ) * nA)
          have hQnB : Q * nB ≤ A * dB := by
            have hZ : 0 ≤ (A : ℤ) * dB - (Q : ℤ) * nB := by rw [hcrossB, hdet]; linarith
            exact_mod_cast (by linarith : (Q : ℤ) * nB ≤ (A : ℤ) * dB)
          simp only [loA, hiA, hp_false, Bool.not_false, ↓reduceIte]
          exact ⟨nat_ceil_div_le hdB_pos hQnB, (Nat.le_div_iff_mul_le hdA_pos).mpr hAdA⟩
        · have hpar1 : w.length % 2 = 1 := by omega
          have hp_true : parity = true := by simp only [parity, hpar1]; decide
          have hpow1 : (-1 : ℤ) ^ w.length = -1 := by
            have hodd : w.length = 2 * (w.length / 2) + 1 := by omega
            rw [hodd, pow_succ, pow_mul]; norm_num
          rw [hpow1] at hdet
          have hQnA : Q * nA ≤ A * dA := by
            have hZ : 0 ≤ (A : ℤ) * dA - (Q : ℤ) * nA := by rw [hcrossA, hdet]; linarith
            exact_mod_cast (by linarith : (Q : ℤ) * nA ≤ (A : ℤ) * dA)
          have hAdB : A * dB ≤ Q * nB := by
            have hZ : (A : ℤ) * dB - (Q : ℤ) * nB ≤ 0 := by rw [hcrossB, hdet]; linarith
            exact_mod_cast (by linarith : (A : ℤ) * dB ≤ (Q : ℤ) * nB)
          simp only [loA, hiA, hp_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨nat_ceil_div_le hdA_pos hQnA, (Nat.le_div_iff_mul_le hdB_pos).mpr hAdB⟩
      have hnot_eq : (q == Q) = false := beq_false_of_ne (Nat.ne_of_lt hq_lt_Q)
      have hnot_gt : ¬ (Q < q) := by omega
      have hnot_empty : ¬ (hiA < loA) := by omega
      have hnot_div7 : ¬ (loA == hiA && loA % 7 == 0) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq]
        rintro ⟨heq, hmod⟩
        have hAeq : A = loA := by omega
        have h7A : 7 ∣ A := Nat.dvd_of_mod_eq_zero (by rw [hAeq]; exact hmod)
        have h7g : 7 ∣ Nat.gcd A Q := Nat.dvd_gcd h7A h7
        rw [hcop] at h7g
        omega
      unfold collectBound2Aux at hrun
      simp only [hnot_eq, Bool.false_eq_true, ↓reduceIte, hnot_gt] at hrun
      change (if hiA < loA then some acc else if (loA == hiA && loA % 7 == 0) = true then some acc else _) = some res at hrun
      simp only [hnot_empty, hnot_div7, ↓reduceIte] at hrun
      cases h2 : collectBound2Aux Q fuel (2 * q + qPrev) q (2 * p + pPrev) p (!parity) 2 acc with
      | none => rw [h2] at hrun; simp at hrun
      | some acc2 =>
        rw [h2] at hrun
        dsimp only at hrun
        have hd_range : d = 1 ∨ d = 2 := by
          have hd1 : 1 ≤ d := hu_canon.1.2 d (by simp)
          have hd2 : d ≤ 2 := maxList_le_iff.mp hu_max d (by simp)
          omega
        have hpar_step : ∀ d0 : ℕ, ((w ++ [d0]).length % 2 == 1) = !parity := by
          intro d0; simp only [parity, List.length_append, List.length_singleton]
          cases Nat.mod_two_eq_zero_or_one w.length with
          | inl h0 => simp [Nat.add_mod, h0]
          | inr h1 => simp [Nat.add_mod, h1]
        have hmat_step : ∀ d0 : ℕ, wordMatN (w ++ [d0]) = ⟨d0 * q + qPrev, q, d0 * p + pPrev, p⟩ := by
          intro d0; rw [wordMatN_append]
          simp only [wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one, mul_one, mul_zero, add_zero, zero_add,
            Mat2N.mk.injEq]
          exact ⟨by simp only [q, qPrev]; ring, rfl, by simp only [p, pPrev]; ring, rfl⟩
        rcases hd_range with rfl | rfl
        · have hcall := ih (w ++ [1]) u' acc2 res
            (by simpa [List.append_assoc] using hcanon)
            (by simpa [List.append_assoc] using hmax)
            (by simpa [List.append_assoc] using hQ)
            (by simpa [List.append_assoc] using hcop)
            (by
              rw [hmat_step 1, hpar_step 1, getLastD_append_singleton]
              simpa [one_mul] using hrun)
          simpa [List.append_assoc] using hcall
        · have hcall := ih (w ++ [2]) u' acc acc2
            (by simpa [List.append_assoc] using hcanon)
            (by simpa [List.append_assoc] using hmax)
            (by simpa [List.append_assoc] using hQ)
            (by simpa [List.append_assoc] using hcop)
            (by
              rw [hmat_step 2, hpar_step 2, getLastD_append_singleton]
              exact h2)
          have hmono := collectBound2Aux_mono hrun hcall
          simpa [List.append_assoc] using hmono

/-- Top-level completeness of `collectBound2`: if `collectBound2 Q fuel = some hits` (`7 ∣ Q`),
then EVERY coprime `a ∈ (0, Q)` with `maxQuot a Q ≤ 2` belongs to `hits`. -/
theorem collectBound2_complete {Q fuel : ℕ} {hits : List ℕ}
    (h7 : 7 ∣ Q) (hrun : collectBound2 Q fuel = some hits)
    {a : ℕ} (ha0 : 0 < a) (hlt : a < Q) (hcop : Nat.Coprime a Q) (hmax : maxQuot a Q ≤ 2) :
    a ∈ hits := by
  have hcf := wordMatN_cfEuclid ha0 hlt hcop
  have hmem := collectBound2Aux_complete h7 fuel [] (cfEuclid a Q) [] hits
    hcf.1 hmax hcf.2.1 (by rw [List.nil_append, hcf.2.2.1]; exact hcop) hrun
  simpa [hcf.2.2.1] using hmem

/-! ### Exact Pure-Kernel Evaluations of `collectBound2` for `7^1` through `7^8` -/

theorem collectBound2_7_pow_1 :
    collectBound2 (7 ^ 1) 36 = some [5] := rfl

theorem collectBound2_7_pow_2 :
    collectBound2 (7 ^ 2) 36 = some [30, 31, 19, 18] := rfl

theorem collectBound2_7_pow_3 :
    collectBound2 (7 ^ 3) 36 = some [212, 199, 131, 144] := rfl

theorem collectBound2_7_pow_4 :
    collectBound2 (7 ^ 4) 36 = some [1699] := rfl

set_option maxRecDepth 32768 in
theorem collectBound2_7_pow_5 :
    collectBound2 (7 ^ 5) 36 = some [10286, 9861, 11891, 6521, 6946] := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem collectBound2_7_pow_6 :
    collectBound2 (7 ^ 6) 36 = some [82700] := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 16000000 in
theorem collectBound2_7_pow_7 :
    collectBound2 (7 ^ 7) 36 = some [] := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 32000000 in
theorem collectBound2_7_pow_8 :
    collectBound2 (7 ^ 8) 36 = some [3562112, 3645753, 2202689, 2119048] := rfl

/-- All 20 bound-2 coprime witnesses across `7^1, 7^2, 7^3, 7^4, 7^5, 7^6, 7^8`.
Tuple: `(n, a, cfEuclid a (7^n))`. -/
def bound2WitnessTable : List (ℕ × ℕ × List ℕ) := [
  (1, 5, [1, 2, 2]),
  (2, 30, [1, 1, 1, 1, 2, 1, 2]),
  (2, 31, [1, 1, 1, 2, 1, 1, 2]),
  (2, 19, [2, 1, 1, 2, 1, 2]),
  (2, 18, [2, 1, 2, 1, 1, 2]),
  (3, 212, [1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2]),
  (3, 199, [1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2]),
  (3, 131, [2, 1, 1, 1, 1, 1, 1, 1, 2, 2]),
  (3, 144, [2, 2, 1, 1, 1, 1, 1, 1, 1, 2]),
  (4, 1699, [1, 2, 2, 2, 1, 1, 1, 2, 1, 2, 1, 2]),
  (5, 10286, [1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 2, 2, 2]),
  (5, 9861, [1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 2]),
  (5, 11891, [1, 2, 2, 2, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 2]),
  (5, 6521, [2, 1, 1, 2, 1, 2, 1, 2, 1, 1, 1, 1, 2, 2, 2]),
  (5, 6946, [2, 2, 2, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 2]),
  (6, 82700, [1, 2, 2, 1, 2, 1, 2, 2, 1, 2, 2, 2, 2, 2, 1, 2]),
  (8, 3562112, [1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 1, 2, 1, 2]),
  (8, 3645753, [1, 1, 1, 2, 1, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2, 1, 1, 1, 1, 1, 1, 2]),
  (8, 2202689, [2, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 1, 2, 2, 1, 2, 1, 2, 1, 1, 2, 1, 2]),
  (8, 2119048, [2, 1, 2, 1, 1, 2, 1, 2, 1, 2, 2, 1, 2, 2, 2, 1, 2, 1, 1, 1, 1, 1, 1, 2])
]

set_option maxRecDepth 32768 in
theorem bound2WitnessTable_all_valid :
    bound2WitnessTable.all (fun r => checkCanonWitness (7 ^ r.1) r.2.1 2 r.2.2) = true := rfl

/-- **Proposition 2(3) (Exhaustive non-existence at `7^7 = 823,543`)**: no coprime
numerator `a ∈ (0, 7^7)` satisfies `K(a / 7^7) ≤ 2`. -/
theorem prop2_bound2_fails_at_7_pow_7 : ¬ HasZarembaWitness (7 ^ 7) 2 := by
  rintro ⟨a, ha0, hlt, hcop, hmax⟩
  have h7 : 7 ∣ 7 ^ 7 := dvd_pow_self 7 (by omega)
  have hmem := collectBound2_complete h7 collectBound2_7_pow_7 ha0 hlt hcop hmax
  simp at hmem

/-- Equivalent lower-bound form at `7^7`: every coprime numerator has `K(a / 7^7) ≥ 3`. -/
theorem prop2_bound2_ge3_at_7_pow_7 (a : ℕ) (ha0 : 0 < a) (hlt : a < 7 ^ 7)
    (hcop : Nat.Coprime a (7 ^ 7)) : 3 ≤ maxQuot a (7 ^ 7) := by
  by_contra hlt3
  exact prop2_bound2_fails_at_7_pow_7 ⟨a, ha0, hlt, hcop, by omega⟩

/-- **Proposition 2(3) (Bound-2 existence for `n ∈ {1, 2, 3, 4, 5, 6, 8}`)**: every
exponent in `{1, 2, 3, 4, 5, 6, 8}` admits a bound-2 coprime numerator. -/
theorem prop2_bound2_holds_1_to_6_and_8 (n : ℕ) (hn : n ∈ [1, 2, 3, 4, 5, 6, 8]) :
    HasZarembaWitness (7 ^ n) 2 := by
  have hmem : n ∈ bound2WitnessTable.map Prod.fst := by
    have hexp : bound2WitnessTable.map Prod.fst =
        [1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 5, 5, 5, 5, 5, 6, 8, 8, 8, 8] := rfl
    rw [hexp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨n', a, w⟩, hrow, rfl⟩
  have hchk : checkCanonWitness (7 ^ n') a 2 w = true :=
    List.all_eq_true.mp bound2WitnessTable_all_valid ⟨n', a, w⟩ hrow
  have hv := canonWitness_of_checkCanonWitness hchk
  exact ⟨a, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩

/-- Exact bidirectional characterization helper for a bound-2 numerator list. -/
private theorem exact_bound2_iff_of_table {n : ℕ} {hits : List ℕ}
    (hn : 1 ≤ n)
    (hrun : collectBound2 (7 ^ n) 36 = some hits)
    (hsub : hits.all (fun a => (bound2WitnessTable.filter (fun r => r.1 == n)).any (fun r => r.2.1 == a)) = true) :
    ∀ a : ℕ, (0 < a ∧ a < 7 ^ n ∧ Nat.Coprime a (7 ^ n) ∧ maxQuot a (7 ^ n) ≤ 2) ↔ a ∈ hits := by
  intro a
  constructor
  · rintro ⟨ha0, hlt, hcop, hmax⟩
    have h7 : 7 ∣ 7 ^ n := dvd_pow_self 7 (by omega)
    exact collectBound2_complete h7 hrun ha0 hlt hcop hmax
  · intro ha_mem
    have hany := List.all_eq_true.mp hsub a ha_mem
    rw [List.any_eq_true] at hany
    rcases hany with ⟨⟨n', a', w⟩, hfilt, heqa⟩
    rw [List.mem_filter] at hfilt
    have hrow := hfilt.1
    have hn_eq : n' = n := beq_iff_eq.mp hfilt.2
    have ha_eq : a' = a := beq_iff_eq.mp heqa
    subst n'; subst a'
    have hchk : checkCanonWitness (7 ^ n) a 2 w = true :=
      List.all_eq_true.mp bound2WitnessTable_all_valid ⟨n, a, w⟩ hrow
    have hv := canonWitness_of_checkCanonWitness hchk
    exact ⟨hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.2⟩

/-- **Proposition 2(3) (Complete Exact Bound-2 Census for `7^1` through `7^8`)**:
characterizes the EXACT set of bound-2 coprime numerators for every `1 ≤ n ≤ 8`
(pairwise distinctness and exact counts `1, 4, 4, 1, 5, 1, 0, 4` are proved separately in
`prop2_bound2_exact_counts`). -/
theorem prop2_bound2_exact_census :
    (∀ a, (0 < a ∧ a < 7 ^ 1 ∧ Nat.Coprime a (7 ^ 1) ∧ maxQuot a (7 ^ 1) ≤ 2) ↔ a ∈ ([5] : List ℕ)) ∧
    (∀ a, (0 < a ∧ a < 7 ^ 2 ∧ Nat.Coprime a (7 ^ 2) ∧ maxQuot a (7 ^ 2) ≤ 2) ↔ a ∈ ([30, 31, 19, 18] : List ℕ)) ∧
    (∀ a, (0 < a ∧ a < 7 ^ 3 ∧ Nat.Coprime a (7 ^ 3) ∧ maxQuot a (7 ^ 3) ≤ 2) ↔ a ∈ ([212, 199, 131, 144] : List ℕ)) ∧
    (∀ a, (0 < a ∧ a < 7 ^ 4 ∧ Nat.Coprime a (7 ^ 4) ∧ maxQuot a (7 ^ 4) ≤ 2) ↔ a ∈ ([1699] : List ℕ)) ∧
    (∀ a, (0 < a ∧ a < 7 ^ 5 ∧ Nat.Coprime a (7 ^ 5) ∧ maxQuot a (7 ^ 5) ≤ 2) ↔ a ∈ ([10286, 9861, 11891, 6521, 6946] : List ℕ)) ∧
    (∀ a, (0 < a ∧ a < 7 ^ 6 ∧ Nat.Coprime a (7 ^ 6) ∧ maxQuot a (7 ^ 6) ≤ 2) ↔ a ∈ ([82700] : List ℕ)) ∧
    (∀ a, (0 < a ∧ a < 7 ^ 7 ∧ Nat.Coprime a (7 ^ 7) ∧ maxQuot a (7 ^ 7) ≤ 2) ↔ a ∈ ([] : List ℕ)) ∧
    (∀ a, (0 < a ∧ a < 7 ^ 8 ∧ Nat.Coprime a (7 ^ 8) ∧ maxQuot a (7 ^ 8) ≤ 2) ↔ a ∈ ([3562112, 3645753, 2202689, 2119048] : List ℕ)) :=
  ⟨exact_bound2_iff_of_table (by omega) collectBound2_7_pow_1 rfl,
   exact_bound2_iff_of_table (by omega) collectBound2_7_pow_2 rfl,
   exact_bound2_iff_of_table (by omega) collectBound2_7_pow_3 rfl,
   exact_bound2_iff_of_table (by omega) collectBound2_7_pow_4 rfl,
   exact_bound2_iff_of_table (by omega) collectBound2_7_pow_5 rfl,
   exact_bound2_iff_of_table (by omega) collectBound2_7_pow_6 rfl,
   exact_bound2_iff_of_table (by omega) collectBound2_7_pow_7 rfl,
   exact_bound2_iff_of_table (by omega) collectBound2_7_pow_8 rfl⟩

/-- Exact pairwise distinctness and counts (`1, 4, 4, 1, 5, 1, 0, 4`) of the complete bound-2
numerator lists in `prop2_bound2_exact_census`. -/
theorem prop2_bound2_exact_counts :
    ([5] : List ℕ).Nodup ∧ ([5] : List ℕ).length = 1 ∧
    ([30, 31, 19, 18] : List ℕ).Nodup ∧ ([30, 31, 19, 18] : List ℕ).length = 4 ∧
    ([212, 199, 131, 144] : List ℕ).Nodup ∧ ([212, 199, 131, 144] : List ℕ).length = 4 ∧
    ([1699] : List ℕ).Nodup ∧ ([1699] : List ℕ).length = 1 ∧
    ([10286, 9861, 11891, 6521, 6946] : List ℕ).Nodup ∧ ([10286, 9861, 11891, 6521, 6946] : List ℕ).length = 5 ∧
    ([82700] : List ℕ).Nodup ∧ ([82700] : List ℕ).length = 1 ∧
    ([] : List ℕ).Nodup ∧ ([] : List ℕ).length = 0 ∧
    ([3562112, 3645753, 2202689, 2119048] : List ℕ).Nodup ∧ ([3562112, 3645753, 2202689, 2119048] : List ℕ).length = 4 := by
  refine ⟨by decide, rfl, by decide, rfl, by decide, rfl, by decide, rfl,
    by decide, rfl, by decide, rfl, by decide, rfl, by decide, rfl⟩

end ZarembaPowersOf7
