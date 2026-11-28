/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Totient

@[expose] public section

namespace ZarembaPowersOf7

/-- Exact `2 × 2` matrix over `ℕ`, representing `[[a, b], [c, d]]`. -/
structure Mat2N where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq, Repr

/-- Exact `2 × 2` matrix over `ℤ`, representing `[[a, b], [c, d]]`. -/
structure Mat2Z where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq, Repr

namespace Mat2N
def one : Mat2N := ⟨1, 0, 0, 1⟩
def M (k : ℕ) : Mat2N := ⟨k, 1, 1, 0⟩
def mul (X Y : Mat2N) : Mat2N :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩
def transpose (X : Mat2N) : Mat2N := ⟨X.a, X.c, X.b, X.d⟩
def toZ (X : Mat2N) : Mat2Z := ⟨X.a, X.b, X.c, X.d⟩
end Mat2N

namespace Mat2Z
def one : Mat2Z := ⟨1, 0, 0, 1⟩
def M (k : ℤ) : Mat2Z := ⟨k, 1, 1, 0⟩
def mul (X Y : Mat2Z) : Mat2Z :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩
def det (X : Mat2Z) : ℤ := X.a * X.d - X.b * X.c
def transpose (X : Mat2Z) : Mat2Z := ⟨X.a, X.c, X.b, X.d⟩
end Mat2Z

def wordMatN : List ℕ → Mat2N
  | [] => Mat2N.one
  | k :: ks => Mat2N.mul (Mat2N.M k) (wordMatN ks)

def wordMatZ : List ℤ → Mat2Z
  | [] => Mat2Z.one
  | k :: ks => Mat2Z.mul (Mat2Z.M k) (wordMatZ ks)

def wordFirstCol : List ℕ → ℕ × ℕ
  | [] => (1, 0)
  | k :: ks =>
    let p := wordFirstCol ks
    (k * p.1 + p.2, p.1)

def cfEuclidAux (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | y + 1 => (x / (y + 1)) :: cfEuclidAux (y + 1) (x % (y + 1))
termination_by y => y
decreasing_by exact Nat.mod_lt x (Nat.succ_pos y)

def cfEuclid (a q : ℕ) : List ℕ := cfEuclidAux q a

def cfVal : List ℕ → ℚ
  | [] => 0
  | k :: ks => ((k : ℚ) + cfVal ks)⁻¹

def maxList : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (maxList xs)

def maxQuot (a q : ℕ) : ℕ := maxList (cfEuclid a q)

def HasZarembaWitness (q k : ℕ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ a < q ∧ Nat.Coprime a q ∧ maxQuot a q ≤ k

def IsPosWord (w : List ℕ) : Prop :=
  w ≠ [] ∧ ∀ c ∈ w, 1 ≤ c

def IsCanonical (w : List ℕ) : Prop :=
  IsPosWord w ∧ 2 ≤ w.getLastD 0

def otherExpansion (w : List ℕ) : List ℕ :=
  List.casesOn w.reverse [] (fun last revInit => revInit.reverse ++ [last - 1, 1])

def normalizeZerosAux : List ℕ → List ℕ → List ℕ
  | acc, [] => acc.reverse
  | 0 :: x :: acc, c :: rest => normalizeZerosAux ((x + c) :: acc) rest
  | acc, c :: rest => normalizeZerosAux (c :: acc) rest

def normalizeZeros (w : List ℕ) : List ℕ := normalizeZerosAux [] w

def mergeTrailingOnesRev : List ℕ → List ℕ
  | 1 :: x :: rest => mergeTrailingOnesRev ((x + 1) :: rest)
  | xs => xs
termination_by xs => xs.length

def canonicalize (w : List ℕ) : List ℕ :=
  (mergeTrailingOnesRev (normalizeZeros w).reverse).reverse

def foldWord (w : List ℕ) (z : ℕ) : List ℕ :=
  List.casesOn w.reverse [] (fun last revInit => normalizeZeros (w ++ [z - 1, 1, last - 1] ++ revInit))

def IsS1 (w : List ℕ) (k : ℕ) : Prop :=
  IsCanonical w ∧ 2 ≤ w.length ∧ maxList w ≤ k ∧
    2 ≤ w.headD 0 ∧ w.headD 0 ≤ k - 1 ∧
    2 ≤ w.getLastD 0 ∧ w.getLastD 0 ≤ k - 1

def IsS2 (w : List ℕ) (k : ℕ) : Prop :=
  IsCanonical w ∧ 3 ≤ k ∧ 3 ≤ w.length ∧ maxList w ≤ k ∧
    w.headD 0 = 1 ∧ w.tail.headD 0 = 1 ∧ w.getLastD 0 = 2

def oddPart (n : ℕ) : ℕ := n / 2 ^ n.factorization 2

def HasS1Witness (q k : ℕ) : Prop :=
  ∃ w : List ℕ, IsS1 w k ∧ (wordMatN w).a = q

def HasS2Witness (q k : ℕ) : Prop :=
  ∃ w : List ℕ, IsS2 w k ∧ (wordMatN w).a = q

/-! ## Compared Theorems (39 total) -/

theorem thm1_bound5_powers_of_7 (n : ℕ) (hn : 1 ≤ n) (h : oddPart n ≤ 41 ∨ n = 43) :
    HasZarembaWitness (7 ^ n) 5 := by sorry

theorem thm1_bound5_odd_part_le_41 (c j : ℕ) (hodd : Odd c) (hle : c ≤ 41) :
    HasS1Witness (7 ^ (c * 2 ^ j)) 5 ∧ HasZarembaWitness (7 ^ (c * 2 ^ j)) 5 := by sorry

theorem thm1_bound5_n43 : HasZarembaWitness (7 ^ 43) 5 := by sorry

theorem thm1_bound5_all_le_44 (n : ℕ) (hn1 : 1 ≤ n) (hn44 : n ≤ 44) :
    HasZarembaWitness (7 ^ n) 5 := by sorry

theorem prop2_bound4_powers_of_7 (n : ℕ) (hn : 1 ≤ n) (hle : oddPart n ≤ 15) :
    HasZarembaWitness (7 ^ n) 4 := by sorry

theorem prop2_bound4_all_le_16 (n : ℕ) (hn1 : 1 ≤ n) (hn16 : n ≤ 16) :
    HasZarembaWitness (7 ^ n) 4 := by sorry

theorem prop2_bound3_powers_of_7 (n : ℕ) (hn : 1 ≤ n) (hle : oddPart n ≤ 13) :
    HasZarembaWitness (7 ^ n) 3 := by sorry

theorem prop2_bound3_all_le_14 (n : ℕ) (hn1 : 1 ≤ n) (hn14 : n ≤ 14) :
    HasZarembaWitness (7 ^ n) 3 := by sorry

theorem prop2_bound2_fails_at_7_pow_7 : ¬ HasZarembaWitness (7 ^ 7) 2 := by sorry

theorem prop2_bound2_ge3_at_7_pow_7 (a : ℕ) (ha0 : 0 < a) (hlt : a < 7 ^ 7)
    (hcop : Nat.Coprime a (7 ^ 7)) : 3 ≤ maxQuot a (7 ^ 7) := by sorry

theorem prop2_bound2_holds_1_to_6_and_8 (n : ℕ) (hn : n ∈ [1, 2, 3, 4, 5, 6, 8]) :
    HasZarembaWitness (7 ^ n) 2 := by sorry

theorem prop2_bound2_exact_census :
    (∀ a, (0 < a ∧ a < 7 ^ 1 ∧ Nat.Coprime a (7 ^ 1) ∧ maxQuot a (7 ^ 1) ≤ 2) ↔ a ∈ ([5] : List ℕ)) ∧
    (∀ a, (0 < a ∧ a < 7 ^ 2 ∧ Nat.Coprime a (7 ^ 2) ∧ maxQuot a (7 ^ 2) ≤ 2) ↔ a ∈ ([30, 31, 19, 18] : List ℕ)) ∧
    (∀ a, (0 < a ∧ a < 7 ^ 3 ∧ Nat.Coprime a (7 ^ 3) ∧ maxQuot a (7 ^ 3) ≤ 2) ↔ a ∈ ([212, 199, 131, 144] : List ℕ)) ∧
    (∀ a, (0 < a ∧ a < 7 ^ 4 ∧ Nat.Coprime a (7 ^ 4) ∧ maxQuot a (7 ^ 4) ≤ 2) ↔ a ∈ ([1699] : List ℕ)) ∧
    (∀ a, (0 < a ∧ a < 7 ^ 5 ∧ Nat.Coprime a (7 ^ 5) ∧ maxQuot a (7 ^ 5) ≤ 2) ↔ a ∈ ([10286, 9861, 11891, 6521, 6946] : List ℕ)) ∧
    (∀ a, (0 < a ∧ a < 7 ^ 6 ∧ Nat.Coprime a (7 ^ 6) ∧ maxQuot a (7 ^ 6) ≤ 2) ↔ a ∈ ([82700] : List ℕ)) ∧
    (∀ a, (0 < a ∧ a < 7 ^ 7 ∧ Nat.Coprime a (7 ^ 7) ∧ maxQuot a (7 ^ 7) ≤ 2) ↔ a ∈ ([] : List ℕ)) ∧
    (∀ a, (0 < a ∧ a < 7 ^ 8 ∧ Nat.Coprime a (7 ^ 8) ∧ maxQuot a (7 ^ 8) ≤ 2) ↔ a ∈ ([3562112, 3645753, 2202689, 2119048] : List ℕ)) := by sorry

theorem prop2_bound2_exact_counts :
    ([5] : List ℕ).Nodup ∧ ([5] : List ℕ).length = 1 ∧
    ([30, 31, 19, 18] : List ℕ).Nodup ∧ ([30, 31, 19, 18] : List ℕ).length = 4 ∧
    ([212, 199, 131, 144] : List ℕ).Nodup ∧ ([212, 199, 131, 144] : List ℕ).length = 4 ∧
    ([1699] : List ℕ).Nodup ∧ ([1699] : List ℕ).length = 1 ∧
    ([10286, 9861, 11891, 6521, 6946] : List ℕ).Nodup ∧ ([10286, 9861, 11891, 6521, 6946] : List ℕ).length = 5 ∧
    ([82700] : List ℕ).Nodup ∧ ([82700] : List ℕ).length = 1 ∧
    ([] : List ℕ).Nodup ∧ ([] : List ℕ).length = 0 ∧
    ([3562112, 3645753, 2202689, 2119048] : List ℕ).Nodup ∧ ([3562112, 3645753, 2202689, 2119048] : List ℕ).length = 4 := by sorry

theorem lemma3_classical_fold {w : List ℕ} {a q z : ℕ}
    (hw : IsPosWord w) (hq : (wordMatN w).a = q) (ha : (wordMatN w).c = a)
    (hq2 : 2 ≤ q) (hz : 1 ≤ z) :
    IsPosWord (foldWord w z) ∧
    (wordMatN (foldWord w z)).a = z * q ^ 2 ∧
    ((wordMatN (foldWord w z)).c : ℤ) = (z : ℤ) * a * q + (-1 : ℤ) ^ w.length ∧
    0 < (wordMatN (foldWord w z)).c ∧
    (wordMatN (foldWord w z)).c < z * q ^ 2 ∧
    Nat.Coprime (wordMatN (foldWord w z)).c (z * q ^ 2) ∧
    cfVal (foldWord w z) = (a : ℚ) / (q : ℚ) + (-1 : ℚ) ^ w.length / ((z : ℚ) * (q : ℚ) ^ 2) := by sorry

theorem lemma3_classical_fold_max {init : List ℕ} {last z : ℕ}
    (hinit : ∀ x ∈ init, 1 ≤ x) (hlast : 2 ≤ last) (_hz : 1 ≤ z) :
    (2 ≤ z → maxList (foldWord (init ++ [last]) z) = max (maxList (init ++ [last])) (z - 1)) ∧
    (z = 1 → maxList (foldWord (init ++ [last]) 1) = max (maxList init) (last + 1)) := by sorry

theorem lemma3_twisted_fold_iff {w : List ℕ} {a q z A : ℕ}
    (hw : IsPosWord w) (hq : (wordMatN w).a = q) (ha : (wordMatN w).c = a)
    (hq2 : 2 ≤ q) (_hz : 2 ≤ z) :
    (∃ u : List ℕ, IsPosWord u ∧
      (wordMatN (w ++ u)).a = z * q ^ 2 ∧
      (wordMatN (w ++ u)).c = A) ↔
    (∃ t : ℕ, 1 ≤ t ∧
      t * (q + (wordMatN w).b) < z * q ∧
      Nat.Coprime t (z * q) ∧
      (A : ℤ) = (a : ℤ) * z * q - (t : ℤ) * ((a : ℤ) * (wordMatN w).b - (wordMatN w).d * q)) := by sorry

theorem lemma3_twisted_fold_tail {w u : List ℕ} {a q z t A : ℕ}
    (_hw : IsPosWord w) (hu : IsPosWord u)
    (hq : (wordMatN w).a = q) (ha : (wordMatN w).c = a) (hq2 : 2 ≤ q)
    (hQa : (wordMatN (w ++ u)).a = z * q ^ 2)
    (hAc : (wordMatN (w ++ u)).c = A)
    (hA_eq : (A : ℤ) = (a : ℤ) * z * q - (t : ℤ) * ((a : ℤ) * (wordMatN w).b - (wordMatN w).d * q)) :
    (wordMatN u).a = z * q - t * (wordMatN w).b ∧
    (wordMatN u).c = t * q ∧
    u.headD 0 = (z * q - t * (wordMatN w).b) / (t * q) ∧
    (u.headD 0 : ℤ) = ⌊(z : ℚ) / (t : ℚ) - ((wordMatN w).b : ℚ) / (q : ℚ)⌋ := by sorry

theorem lemma3_obstruction_t1 {w : List ℕ} {q j : ℕ}
    (hw : IsPosWord w) (hq : (wordMatN w).a = q) (hq2 : 2 ≤ q) (hj : 1 ≤ j) :
    (7 ^ j * q - 1 * (wordMatN w).b) / (1 * q) = 7 ^ j - 1 ∧
    6 ≤ 7 ^ j - 1 := by sorry

theorem lemma3_obstruction_bound5_t {w : List ℕ} {q j t : ℕ}
    (hw : IsPosWord w) (hq : (wordMatN w).a = q) (hq2 : 2 ≤ q) (hj : 1 ≤ j) (ht : 1 ≤ t)
    (ht_lt : t * (q + (wordMatN w).b) < 7 ^ j * q)
    (hu1_le : (7 ^ j * q - t * (wordMatN w).b) / (t * q) ≤ 5) :
    7 ^ (j - 1) < t ∧ 2 ≤ t ∧
    (7 ^ j : ℚ) / (6 + ((wordMatN w).b : ℚ) / (q : ℚ)) < (t : ℚ) ∧
    (7 ^ j : ℚ) / 7 < (7 ^ j : ℚ) / (6 + ((wordMatN w).b : ℚ) / (q : ℚ)) := by sorry

theorem lemma3_no_classical_fold_odd_power_7 {w : List ℕ} {a q z n : ℕ}
    (hw : IsPosWord w) (hq : (wordMatN w).a = q) (ha : (wordMatN w).c = a)
    (hq2 : 2 ≤ q) (hz : 1 ≤ z) (hodd : Odd n)
    (hden : z * q ^ 2 = 7 ^ n) :
    6 ≤ maxQuot (wordMatN (foldWord w z)).c (7 ^ n) := by sorry

theorem lemma3_twisted_fold_t1_headD {w u : List ℕ} {a q j A : ℕ}
    (hw : IsPosWord w) (hu : IsPosWord u)
    (hq : (wordMatN w).a = q) (ha : (wordMatN w).c = a) (hq2 : 2 ≤ q) (hj : 1 ≤ j)
    (hQa : (wordMatN (w ++ u)).a = 7 ^ j * q ^ 2)
    (hAc : (wordMatN (w ++ u)).c = A)
    (hA_eq : (A : ℤ) = (a : ℤ) * 7 ^ j * q - 1 * ((a : ℤ) * (wordMatN w).b - (wordMatN w).d * q)) :
    u.headD 0 = 7 ^ j - 1 ∧ 6 ≤ u.headD 0 := by sorry

theorem lemma3_twisted_fold_bound5_t_gt {w u : List ℕ} {a q j t A : ℕ}
    (hw : IsPosWord w) (hu : IsPosWord u)
    (hq : (wordMatN w).a = q) (ha : (wordMatN w).c = a) (hq2 : 2 ≤ q) (hj : 1 ≤ j)
    (hQa : (wordMatN (w ++ u)).a = 7 ^ j * q ^ 2)
    (hAc : (wordMatN (w ++ u)).c = A)
    (hA_eq : (A : ℤ) = (a : ℤ) * 7 ^ j * q - (t : ℤ) * ((a : ℤ) * (wordMatN w).b - (wordMatN w).d * q))
    (hmax : maxList (w ++ u) ≤ 5) :
    7 ^ (j - 1) < t ∧ 2 ≤ t := by sorry

theorem prop4_s1_preservation {w : List ℕ} {k z : ℕ}
    (hs1 : IsS1 w k) (hk : 3 ≤ k) (hz1 : 1 ≤ z) (hzk : z ≤ k + 1) :
    IsS1 (foldWord w z) k ∧
    canonicalize (foldWord w z) = foldWord w z ∧
    (foldWord w z).headD 0 = w.headD 0 ∧
    (foldWord w z).getLastD 0 = w.headD 0 ∧
    (wordMatN (foldWord w z)).a = z * (wordMatN w).a ^ 2 := by sorry

theorem prop4_s1_doubling_base {q k : ℕ} (hk : 3 ≤ k) (h : HasS1Witness q k) :
    ∀ j : ℕ, HasS1Witness (q ^ (2 ^ j)) k := by sorry

theorem prop4_s1_doubling {c k : ℕ} (hk : 3 ≤ k) (h : HasS1Witness (7 ^ c) k) :
    ∀ j : ℕ, HasS1Witness (7 ^ (c * 2 ^ j)) k := by sorry

theorem prop4_s2_preservation {w : List ℕ} {k : ℕ} (hs2 : IsS2 w k) :
    IsS2 (canonicalize (foldWord w 1)) k ∧
    (wordMatN (canonicalize (foldWord w 1))).a = (wordMatN w).a ^ 2 := by sorry

theorem prop4_s2_doubling_base {q k : ℕ} (h : HasS2Witness q k) :
    ∀ j : ℕ, HasS2Witness (q ^ (2 ^ j)) k := by sorry

theorem prop4_s2_doubling {c k : ℕ} (h : HasS2Witness (7 ^ c) k) :
    ∀ j : ℕ, HasS2Witness (7 ^ (c * 2 ^ j)) k := by sorry

theorem prop4_bound6_s1_all_powers_of_7 : ∀ n : ℕ, 1 ≤ n → HasS1Witness (7 ^ n) 6 := by sorry

theorem prop4_bound6_closure_all_powers_of_7 (n : ℕ) (hn : 1 ≤ n) :
    HasZarembaWitness (7 ^ n) 6 := by sorry

theorem otherExpansion_valid {w : List ℕ} (hw : IsCanonical w) :
    IsPosWord (otherExpansion w) ∧
    otherExpansion w ≠ w ∧
    (wordMatN (otherExpansion w)).a = (wordMatN w).a ∧
    (wordMatN (otherExpansion w)).c = (wordMatN w).c := by sorry

theorem posWord_eq_canonical_or_other {w : List ℕ} {a q : ℕ}
    (hw : IsPosWord w) (hq : (wordMatN w).a = q) (ha : (wordMatN w).c = a) (hlt : a < q) :
    w = cfEuclid a q ∨ w = otherExpansion (cfEuclid a q) := by sorry

theorem example_fold1_3_2 :
    foldWord [3, 2] 1 = [3, 3, 1, 3] ∧
    (wordMatN [3, 3, 1, 3]).a = 49 ∧
    (wordMatN [3, 3, 1, 3]).c = 15 := by sorry

theorem example_fold1_iter :
    canonicalize (foldWord [3, 3, 1, 3] 1) = [3, 3, 1, 4, 2, 1, 3, 3] ∧
    (wordMatN [3, 3, 1, 4, 2, 1, 3, 3]).a = 7 ^ 4 ∧
    (wordMatN [3, 3, 1, 4, 2, 1, 3, 3]).c = 736 := by sorry

theorem example_fold7_3_2 :
    foldWord [3, 2] 7 = [3, 2, 6, 1, 1, 3] ∧
    (wordMatN [3, 2, 6, 1, 1, 3]).a = 343 ∧
    (wordMatN [3, 2, 6, 1, 1, 3]).c = 99 := by sorry

theorem example_five_six :
    cfEuclid 5 6 = [1, 5] ∧
    otherExpansion [1, 5] = [1, 4, 1] ∧
    (wordMatN [1, 5]).a = 6 ∧ (wordMatN [1, 5]).c = 5 ∧
    (wordMatN [1, 4, 1]).a = 6 ∧ (wordMatN [1, 4, 1]).c = 5 := by sorry

theorem example_totient_7_7 : Nat.totient (7 ^ 7) = 705894 := by sorry

theorem example_totient_7_8 : Nat.totient (7 ^ 8) = 4941258 := by sorry

theorem paper_zaremba_main_summary :
    (∀ n : ℕ, 1 ≤ n → (oddPart n ≤ 41 ∨ n = 43) → HasZarembaWitness (7 ^ n) 5) ∧
    (∀ n : ℕ, 1 ≤ n → oddPart n ≤ 15 → HasZarembaWitness (7 ^ n) 4) ∧
    (∀ n : ℕ, 1 ≤ n → oddPart n ≤ 13 → HasZarembaWitness (7 ^ n) 3) ∧
    (¬ HasZarembaWitness (7 ^ 7) 2) ∧
    (∀ n ∈ ([1, 2, 3, 4, 5, 6, 8] : List ℕ), HasZarembaWitness (7 ^ n) 2) ∧
    (∀ n : ℕ, 1 ≤ n → HasZarembaWitness (7 ^ n) 6) := by sorry

end ZarembaPowersOf7
