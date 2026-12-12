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

/-! ## Compared Theorems (54 total) -/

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

structure N43Witness where
  isRouteA : Bool
  pexp : ℕ
  j : ℕ
  pnum : ℕ
  signPos : Bool
  t : ℕ
  a : ℕ
  w : List ℕ

def bound5N43Table : List N43Witness := [
  -- #1 route a, len = 101, ends = (5, 4), a = 373084134902175310658617589772064157
  ⟨true, 17, 9, 39742734097237, true, 12327656, 373084134902175310658617589772064157, [5, 1, 5, 1, 4, 1, 1, 1, 1, 3, 2, 3, 2, 5, 1, 2, 3, 1, 1, 1, 1, 3, 2, 5, 1, 2, 3, 1, 3, 3, 1, 1, 1, 5, 1, 5, 1, 2, 2, 2, 1, 5, 1, 1, 2, 1, 2, 1, 5, 2, 3, 1, 1, 3, 1, 1, 1, 3, 5, 1, 3, 1, 1, 1, 4, 1, 3, 1, 1, 4, 1, 1, 1, 4, 1, 2, 2, 1, 2, 2, 1, 3, 1, 3, 2, 2, 4, 1, 2, 5, 1, 2, 3, 1, 2, 2, 3, 1, 1, 4, 4]⟩,
  -- #2 route a, len = 99, ends = (5, 2), a = 373084134902175310658617589764542493
  ⟨true, 17, 9, 39742734097237, true, 19849320, 373084134902175310658617589764542493, [5, 1, 5, 1, 4, 1, 1, 1, 1, 3, 2, 3, 2, 5, 1, 2, 3, 1, 1, 1, 1, 3, 2, 5, 1, 2, 3, 1, 3, 3, 1, 1, 1, 5, 1, 5, 1, 2, 2, 1, 1, 1, 1, 1, 4, 1, 2, 2, 3, 4, 2, 1, 3, 4, 2, 1, 2, 1, 2, 4, 4, 1, 3, 2, 2, 5, 5, 1, 4, 2, 3, 4, 5, 2, 1, 1, 1, 3, 1, 1, 1, 1, 2, 1, 2, 1, 2, 4, 1, 2, 1, 3, 4, 1, 1, 2, 1, 1, 2]⟩,
  -- #3 route a, len = 101, ends = (5, 5), a = 373084134902175310658617589760454475
  ⟨true, 17, 9, 39742734097237, true, 23937338, 373084134902175310658617589760454475, [5, 1, 5, 1, 4, 1, 1, 1, 1, 3, 2, 3, 2, 5, 1, 2, 3, 1, 1, 1, 1, 3, 2, 5, 1, 2, 3, 1, 3, 3, 1, 1, 1, 5, 1, 5, 1, 2, 2, 1, 3, 1, 5, 3, 2, 1, 1, 5, 3, 1, 1, 1, 5, 4, 1, 1, 3, 1, 1, 1, 1, 3, 4, 1, 2, 2, 2, 1, 4, 1, 1, 2, 3, 2, 2, 2, 1, 3, 2, 1, 1, 2, 1, 2, 2, 1, 3, 1, 1, 1, 3, 1, 5, 1, 4, 4, 1, 1, 2, 1, 5]⟩,
  -- #4 route a, len = 97, ends = (5, 4), a = 373084134902175310658617589794893823
  ⟨true, 17, 9, 39742734097237, false, 10502010, 373084134902175310658617589794893823, [5, 1, 5, 1, 4, 1, 1, 1, 1, 3, 2, 3, 2, 5, 1, 2, 3, 1, 1, 1, 1, 3, 2, 5, 1, 2, 3, 1, 3, 3, 1, 1, 1, 5, 1, 5, 1, 2, 1, 1, 3, 3, 1, 2, 1, 2, 1, 3, 1, 4, 2, 2, 2, 1, 1, 1, 5, 1, 1, 5, 1, 2, 5, 1, 5, 3, 4, 1, 2, 1, 2, 1, 4, 5, 3, 1, 4, 1, 5, 5, 5, 2, 4, 2, 1, 1, 1, 1, 1, 2, 1, 4, 1, 1, 1, 3, 4]⟩,
  -- #5 route a, len = 99, ends = (5, 2), a = 373084134902175310658617589798516507
  ⟨true, 17, 9, 39742734097237, false, 14124694, 373084134902175310658617589798516507, [5, 1, 5, 1, 4, 1, 1, 1, 1, 3, 2, 3, 2, 5, 1, 2, 3, 1, 1, 1, 1, 3, 2, 5, 1, 2, 3, 1, 3, 3, 1, 1, 1, 5, 1, 5, 1, 2, 1, 1, 2, 3, 1, 1, 5, 1, 1, 1, 1, 1, 1, 2, 1, 2, 2, 2, 4, 3, 2, 4, 1, 2, 1, 1, 1, 1, 1, 2, 3, 1, 2, 2, 2, 1, 1, 2, 1, 4, 1, 4, 5, 5, 3, 4, 5, 2, 1, 2, 3, 4, 2, 2, 3, 1, 2, 3, 2, 1, 2]⟩,
  -- #6 route a, len = 101, ends = (5, 2), a = 373620542170367167107454431406937883
  ⟨true, 17, 9, 39799874804743, true, 9955324, 373620542170367167107454431406937883, [5, 1, 5, 2, 4, 1, 2, 3, 1, 2, 3, 1, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 2, 3, 1, 2, 3, 1, 2, 4, 1, 3, 1, 5, 1, 2, 2, 3, 1, 1, 1, 2, 4, 1, 3, 2, 2, 5, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 3, 2, 1, 1, 1, 1, 1, 2, 3, 2, 2, 3, 4, 1, 1, 4, 1, 2, 4, 1, 2, 1, 1, 5, 2, 1, 3, 1, 2, 3, 1, 3, 1, 3, 1, 1, 5, 1, 3, 3, 1, 2, 2]⟩,
  -- #7 route a, len = 97, ends = (5, 2), a = 373620542170367167107454431402501836
  ⟨true, 17, 9, 39799874804743, true, 14391371, 373620542170367167107454431402501836, [5, 1, 5, 2, 4, 1, 2, 3, 1, 2, 3, 1, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 2, 3, 1, 2, 3, 1, 2, 4, 1, 3, 1, 5, 1, 2, 2, 2, 2, 1, 1, 1, 3, 1, 2, 1, 5, 1, 4, 3, 3, 1, 1, 2, 3, 3, 4, 1, 4, 2, 2, 1, 2, 5, 3, 3, 1, 1, 2, 1, 2, 2, 1, 1, 3, 5, 1, 5, 2, 2, 3, 1, 1, 1, 3, 1, 1, 2, 1, 5, 1, 1, 4, 3, 1, 1, 2]⟩,
  -- #8 route a, len = 90, ends = (5, 2), a = 373620542170367167107454431396403034
  ⟨true, 17, 9, 39799874804743, true, 20490173, 373620542170367167107454431396403034, [5, 1, 5, 2, 4, 1, 2, 3, 1, 2, 3, 1, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 2, 3, 1, 2, 3, 1, 2, 4, 1, 3, 1, 5, 1, 2, 2, 1, 1, 1, 5, 5, 2, 2, 2, 3, 5, 1, 4, 1, 1, 2, 4, 3, 1, 1, 2, 1, 2, 1, 2, 5, 5, 2, 1, 2, 2, 1, 5, 1, 1, 3, 2, 2, 4, 5, 2, 2, 3, 2, 4, 4, 2, 3, 5, 2, 2, 1, 3, 2]⟩,
  -- #9 route a, len = 99, ends = (5, 5), a = 373620542170367167107454431426202259
  ⟨true, 17, 9, 39799874804743, false, 9309052, 373620542170367167107454431426202259, [5, 1, 5, 2, 4, 1, 2, 3, 1, 2, 3, 1, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 2, 3, 1, 2, 3, 1, 2, 4, 1, 3, 1, 5, 1, 2, 1, 1, 3, 1, 3, 5, 1, 4, 3, 1, 2, 2, 1, 2, 3, 1, 3, 2, 5, 1, 4, 1, 3, 2, 1, 1, 1, 1, 5, 2, 3, 2, 2, 1, 1, 1, 4, 1, 2, 2, 1, 3, 2, 3, 2, 1, 1, 3, 3, 1, 1, 5, 1, 1, 1, 4, 1, 1, 1, 2, 1, 1, 5]⟩,
  -- #10 route a, len = 99, ends = (5, 3), a = 373620542170367167107454431427538815
  ⟨true, 17, 9, 39799874804743, false, 10645608, 373620542170367167107454431427538815, [5, 1, 5, 2, 4, 1, 2, 3, 1, 2, 3, 1, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 2, 3, 1, 2, 3, 1, 2, 4, 1, 3, 1, 5, 1, 2, 1, 1, 3, 4, 1, 1, 1, 2, 4, 1, 1, 2, 3, 2, 2, 1, 3, 1, 1, 3, 1, 4, 2, 1, 1, 2, 3, 2, 1, 1, 5, 3, 4, 4, 4, 2, 3, 1, 1, 3, 1, 1, 3, 1, 4, 1, 2, 3, 1, 1, 1, 2, 1, 3, 1, 1, 1, 1, 1, 4, 4, 1, 3]⟩,
  -- #11 route a, len = 100, ends = (5, 2), a = 373620542170367167107454431428675324
  ⟨true, 17, 9, 39799874804743, false, 11782117, 373620542170367167107454431428675324, [5, 1, 5, 2, 4, 1, 2, 3, 1, 2, 3, 1, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 2, 3, 1, 2, 3, 1, 2, 4, 1, 3, 1, 5, 1, 2, 1, 1, 2, 1, 5, 1, 2, 5, 1, 1, 3, 2, 1, 4, 4, 5, 1, 1, 2, 1, 1, 5, 3, 1, 5, 2, 1, 1, 2, 3, 1, 1, 4, 1, 1, 2, 1, 5, 1, 1, 1, 4, 1, 1, 4, 1, 1, 2, 1, 1, 5, 3, 3, 1, 3, 1, 2, 1, 1, 1, 3, 1, 2, 2]⟩,
  -- #12 route a, len = 93, ends = (5, 2), a = 373620542170367167107454431433969633
  ⟨true, 17, 9, 39799874804743, false, 17076426, 373620542170367167107454431433969633, [5, 1, 5, 2, 4, 1, 2, 3, 1, 2, 3, 1, 3, 3, 3, 1, 1, 1, 1, 3, 3, 3, 2, 3, 1, 2, 3, 1, 2, 4, 1, 3, 1, 5, 1, 2, 1, 1, 1, 1, 3, 1, 2, 1, 2, 3, 1, 2, 4, 4, 3, 1, 3, 1, 2, 2, 3, 3, 4, 3, 2, 1, 2, 3, 3, 4, 3, 3, 2, 1, 1, 4, 1, 1, 2, 3, 4, 2, 1, 2, 4, 2, 5, 3, 1, 1, 1, 4, 1, 3, 4, 1, 2]⟩,
  -- #13 route a, len = 102, ends = (5, 2), a = 373672440331216950662882611459055180
  ⟨true, 17, 9, 39805403248903, true, 26897867, 373672440331216950662882611459055180, [5, 1, 5, 2, 2, 1, 1, 3, 1, 3, 1, 4, 2, 1, 1, 1, 2, 4, 1, 2, 1, 2, 5, 2, 5, 3, 4, 3, 1, 1, 4, 1, 2, 1, 4, 1, 4, 1, 3, 2, 2, 2, 1, 3, 2, 1, 2, 3, 4, 2, 3, 1, 2, 3, 4, 3, 4, 1, 3, 1, 1, 3, 1, 1, 1, 3, 2, 1, 2, 1, 1, 1, 1, 1, 3, 1, 3, 1, 3, 1, 1, 5, 1, 2, 1, 2, 1, 1, 3, 2, 1, 1, 1, 2, 1, 1, 2, 1, 3, 3, 1, 2]⟩,
  -- #14 route a, len = 99, ends = (5, 4), a = 373672440331254500584233202494990686
  ⟨true, 17, 9, 39805403248907, true, 8184957, 373672440331254500584233202494990686, [5, 1, 5, 2, 2, 1, 1, 3, 1, 3, 1, 4, 2, 1, 1, 1, 2, 5, 3, 3, 5, 2, 5, 3, 4, 3, 1, 1, 4, 1, 2, 1, 4, 1, 4, 4, 1, 2, 1, 1, 1, 1, 3, 2, 1, 1, 3, 2, 1, 1, 1, 2, 1, 1, 1, 3, 2, 1, 3, 3, 1, 1, 1, 3, 3, 3, 3, 3, 5, 1, 1, 2, 1, 1, 1, 1, 2, 4, 2, 1, 1, 1, 2, 4, 1, 5, 1, 1, 1, 1, 4, 4, 1, 4, 1, 1, 3, 2, 4]⟩,
  -- #15 route a, len = 97, ends = (5, 4), a = 373672440331254500584233202492830929
  ⟨true, 17, 9, 39805403248907, true, 10344714, 373672440331254500584233202492830929, [5, 1, 5, 2, 2, 1, 1, 3, 1, 3, 1, 4, 2, 1, 1, 1, 2, 5, 3, 3, 5, 2, 5, 3, 4, 3, 1, 1, 4, 1, 2, 1, 4, 1, 4, 3, 1, 2, 3, 1, 3, 1, 1, 2, 1, 2, 1, 2, 5, 4, 1, 2, 2, 1, 1, 3, 4, 3, 3, 1, 1, 1, 1, 1, 2, 1, 1, 2, 2, 5, 2, 1, 1, 1, 3, 1, 1, 1, 4, 1, 1, 1, 3, 1, 3, 3, 2, 1, 3, 2, 5, 1, 1, 1, 3, 5, 4]⟩,
  -- #16 route a, len = 102, ends = (5, 3), a = 373672440331254500584233202486238312
  ⟨true, 17, 9, 39805403248907, true, 16937331, 373672440331254500584233202486238312, [5, 1, 5, 2, 2, 1, 1, 3, 1, 3, 1, 4, 2, 1, 1, 1, 2, 5, 3, 3, 5, 2, 5, 3, 4, 3, 1, 1, 4, 1, 2, 1, 4, 1, 4, 2, 5, 1, 2, 2, 1, 1, 1, 1, 4, 3, 1, 1, 1, 1, 2, 1, 2, 3, 2, 1, 1, 1, 3, 3, 1, 3, 1, 1, 1, 1, 2, 2, 1, 1, 1, 2, 1, 3, 1, 3, 1, 1, 1, 2, 2, 3, 2, 2, 2, 1, 1, 2, 1, 2, 1, 5, 1, 4, 1, 5, 1, 3, 4, 1, 1, 3]⟩,
  -- #17 route a, len = 101, ends = (5, 5), a = 373672440331254500584233202483214416
  ⟨true, 17, 9, 39805403248907, true, 19961227, 373672440331254500584233202483214416, [5, 1, 5, 2, 2, 1, 1, 3, 1, 3, 1, 4, 2, 1, 1, 1, 2, 5, 3, 3, 5, 2, 5, 3, 4, 3, 1, 1, 4, 1, 2, 1, 4, 1, 4, 1, 1, 4, 2, 1, 1, 2, 1, 1, 5, 1, 1, 1, 3, 1, 4, 1, 2, 1, 1, 1, 1, 1, 2, 3, 2, 1, 1, 5, 1, 1, 2, 2, 2, 2, 1, 1, 1, 1, 1, 5, 1, 2, 3, 3, 3, 1, 4, 4, 1, 2, 2, 1, 1, 1, 5, 2, 4, 1, 1, 1, 1, 1, 4, 1, 5]⟩,
  -- #18 route a, len = 94, ends = (5, 3), a = 373672440331254500584233202519428478
  ⟨true, 17, 9, 39805403248907, false, 16252835, 373672440331254500584233202519428478, [5, 1, 5, 2, 2, 1, 1, 3, 1, 3, 1, 4, 2, 1, 1, 1, 2, 5, 3, 3, 5, 2, 5, 3, 4, 3, 1, 1, 4, 1, 2, 1, 4, 1, 3, 1, 1, 1, 2, 4, 2, 2, 3, 2, 1, 3, 4, 1, 2, 4, 1, 1, 5, 4, 1, 3, 4, 1, 2, 2, 1, 2, 1, 5, 2, 5, 5, 2, 1, 2, 1, 1, 2, 1, 5, 3, 4, 1, 1, 3, 2, 2, 2, 1, 1, 2, 4, 1, 2, 1, 1, 1, 1, 3]⟩,
  -- #19 route a, len = 96, ends = (5, 3), a = 373980041109336670465608978187855243
  ⟨true, 17, 9, 39838170377787, true, 10363520, 373980041109336670465608978187855243, [5, 1, 5, 4, 2, 2, 1, 2, 5, 3, 1, 3, 4, 4, 1, 2, 1, 2, 4, 4, 2, 4, 2, 1, 2, 4, 1, 3, 3, 1, 4, 1, 4, 3, 1, 2, 5, 4, 3, 1, 1, 2, 1, 2, 3, 3, 5, 1, 1, 4, 2, 3, 1, 1, 1, 4, 1, 1, 1, 1, 4, 2, 1, 2, 1, 4, 2, 2, 3, 1, 3, 1, 4, 1, 2, 1, 3, 1, 2, 1, 1, 3, 4, 1, 1, 1, 1, 1, 5, 1, 2, 1, 1, 1, 1, 3]⟩,
  -- #20 route a, len = 90, ends = (5, 3), a = 373980041109336670465608978169701658
  ⟨true, 17, 9, 39838170377787, true, 28517105, 373980041109336670465608978169701658, [5, 1, 5, 4, 2, 2, 1, 2, 5, 3, 1, 3, 4, 4, 1, 2, 1, 2, 4, 4, 2, 4, 2, 1, 2, 4, 1, 3, 3, 1, 4, 1, 4, 1, 4, 1, 4, 3, 1, 1, 1, 1, 1, 1, 3, 1, 3, 3, 1, 1, 2, 1, 1, 2, 1, 3, 2, 1, 2, 1, 2, 2, 1, 1, 2, 2, 1, 4, 1, 2, 4, 4, 3, 3, 5, 3, 4, 1, 5, 1, 3, 2, 1, 5, 5, 5, 3, 3, 2, 3]⟩,
  -- #21 route a, len = 97, ends = (5, 2), a = 373980041109336670465608978216157499
  ⟨true, 17, 9, 39838170377787, false, 17938736, 373980041109336670465608978216157499, [5, 1, 5, 4, 2, 2, 1, 2, 5, 3, 1, 3, 4, 4, 1, 2, 1, 2, 4, 4, 2, 4, 2, 1, 2, 4, 1, 3, 3, 1, 4, 1, 3, 1, 1, 2, 5, 3, 1, 1, 1, 2, 1, 5, 2, 1, 1, 1, 2, 1, 1, 2, 2, 1, 1, 1, 1, 3, 4, 3, 3, 1, 1, 1, 5, 1, 1, 2, 5, 1, 4, 1, 1, 2, 1, 1, 2, 3, 1, 1, 1, 2, 3, 3, 3, 3, 1, 2, 1, 1, 4, 2, 2, 3, 1, 4, 2]⟩,
  -- #22 route a, len = 93, ends = (5, 4), a = 373980041109374220386959569206642512
  ⟨true, 17, 9, 39838170377791, true, 8798847, 373980041109374220386959569206642512, [5, 1, 5, 4, 2, 2, 1, 2, 5, 3, 1, 3, 4, 5, 3, 3, 4, 4, 2, 4, 2, 1, 2, 4, 1, 3, 3, 1, 4, 1, 4, 4, 2, 1, 1, 1, 3, 4, 3, 3, 1, 1, 2, 1, 1, 1, 3, 1, 1, 2, 3, 2, 2, 1, 4, 3, 2, 2, 1, 2, 1, 2, 3, 1, 4, 1, 1, 1, 2, 1, 1, 1, 5, 1, 1, 4, 1, 1, 1, 5, 3, 2, 1, 4, 1, 1, 1, 2, 3, 4, 3, 1, 4]⟩,
  -- #23 route a, len = 92, ends = (5, 2), a = 373980041109374220386959569203523508
  ⟨true, 17, 9, 39838170377791, true, 11917851, 373980041109374220386959569203523508, [5, 1, 5, 4, 2, 2, 1, 2, 5, 3, 1, 3, 4, 5, 3, 3, 4, 4, 2, 4, 2, 1, 2, 4, 1, 3, 3, 1, 4, 1, 4, 3, 5, 1, 1, 2, 5, 2, 1, 2, 1, 1, 1, 1, 4, 1, 5, 1, 3, 5, 1, 3, 4, 3, 1, 5, 1, 3, 1, 3, 1, 3, 2, 1, 1, 1, 1, 1, 3, 1, 1, 3, 1, 2, 2, 4, 1, 1, 2, 1, 5, 1, 4, 2, 2, 1, 1, 2, 2, 1, 5, 2]⟩,
  -- #24 route a, len = 98, ends = (5, 4), a = 373980041109374220386959569227033344
  ⟨true, 17, 9, 39838170377791, false, 11591985, 373980041109374220386959569227033344, [5, 1, 5, 4, 2, 2, 1, 2, 5, 3, 1, 3, 4, 5, 3, 3, 4, 4, 2, 4, 2, 1, 2, 4, 1, 3, 3, 1, 4, 1, 3, 1, 2, 1, 2, 4, 1, 3, 1, 3, 2, 2, 3, 2, 1, 1, 1, 3, 1, 1, 2, 1, 5, 1, 1, 1, 1, 2, 1, 1, 2, 2, 1, 2, 1, 1, 1, 1, 2, 4, 3, 2, 5, 1, 1, 3, 1, 1, 5, 1, 1, 2, 1, 1, 3, 3, 1, 2, 3, 2, 1, 1, 3, 1, 1, 2, 1, 4]⟩,
  -- #25 route a, len = 90, ends = (5, 3), a = 373980041109374220386959569228897229
  ⟨true, 17, 9, 39838170377791, false, 13455870, 373980041109374220386959569228897229, [5, 1, 5, 4, 2, 2, 1, 2, 5, 3, 1, 3, 4, 5, 3, 3, 4, 4, 2, 4, 2, 1, 2, 4, 1, 3, 3, 1, 4, 1, 3, 1, 2, 4, 1, 5, 1, 2, 2, 2, 1, 1, 1, 3, 3, 1, 4, 2, 1, 3, 1, 1, 5, 3, 3, 1, 2, 1, 1, 3, 1, 2, 1, 5, 3, 5, 1, 2, 5, 2, 2, 2, 2, 1, 2, 1, 2, 1, 5, 1, 2, 5, 1, 2, 4, 4, 1, 1, 1, 3]⟩,
  -- #26 route a, len = 100, ends = (5, 4), a = 374723283383599454688621061206123032
  ⟨true, 17, 9, 39917344154725, false, 8581507, 374723283383599454688621061206123032, [5, 1, 4, 1, 4, 5, 4, 1, 1, 2, 5, 2, 2, 1, 5, 1, 2, 1, 1, 1, 5, 1, 1, 1, 2, 5, 1, 1, 2, 1, 4, 1, 2, 2, 2, 2, 2, 3, 4, 2, 2, 3, 1, 4, 2, 1, 4, 1, 1, 3, 1, 1, 1, 2, 1, 1, 5, 1, 4, 1, 1, 3, 2, 3, 1, 5, 3, 1, 2, 1, 1, 1, 2, 4, 1, 5, 1, 3, 1, 1, 1, 5, 1, 2, 3, 2, 1, 5, 1, 1, 1, 1, 2, 1, 1, 2, 2, 3, 2, 4]⟩,
  -- #27 route a, len = 100, ends = (5, 2), a = 374723283383599454688621061217905758
  ⟨true, 17, 9, 39917344154725, false, 20364233, 374723283383599454688621061217905758, [5, 1, 4, 1, 4, 5, 4, 1, 1, 2, 5, 2, 2, 1, 5, 1, 2, 1, 1, 1, 5, 1, 1, 1, 2, 5, 1, 1, 2, 1, 4, 1, 2, 2, 2, 2, 2, 3, 1, 1, 2, 4, 1, 2, 2, 5, 2, 2, 2, 1, 1, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 2, 2, 3, 2, 1, 3, 1, 2, 1, 5, 1, 1, 1, 1, 3, 5, 2, 4, 1, 2, 4, 2, 2, 1, 1, 4, 4, 3, 1, 3, 1, 1, 1, 5, 1, 2, 1, 2]⟩,
  -- #28 route a, len = 94, ends = (5, 2), a = 374723283383599454688621061221509300
  ⟨true, 17, 9, 39917344154725, false, 23967775, 374723283383599454688621061221509300, [5, 1, 4, 1, 4, 5, 4, 1, 1, 2, 5, 2, 2, 1, 5, 1, 2, 1, 1, 1, 5, 1, 1, 1, 2, 5, 1, 1, 2, 1, 4, 1, 2, 2, 2, 2, 2, 3, 1, 2, 1, 1, 3, 1, 2, 1, 2, 2, 4, 1, 4, 4, 5, 3, 5, 2, 2, 1, 3, 2, 1, 5, 2, 4, 5, 1, 2, 3, 3, 1, 1, 1, 5, 2, 1, 2, 5, 1, 1, 2, 2, 2, 2, 3, 2, 4, 2, 1, 3, 2, 1, 1, 2, 2]⟩,
  -- #29 route a, len = 92, ends = (5, 5), a = 374723283383599454688621061223013107
  ⟨true, 17, 9, 39917344154725, false, 25471582, 374723283383599454688621061223013107, [5, 1, 4, 1, 4, 5, 4, 1, 1, 2, 5, 2, 2, 1, 5, 1, 2, 1, 1, 1, 5, 1, 1, 1, 2, 5, 1, 1, 2, 1, 4, 1, 2, 2, 2, 2, 2, 3, 1, 3, 2, 3, 5, 2, 2, 3, 1, 4, 1, 2, 2, 1, 2, 3, 1, 2, 4, 3, 1, 5, 1, 3, 3, 2, 1, 2, 1, 2, 4, 1, 5, 2, 3, 1, 2, 1, 1, 4, 3, 2, 4, 4, 3, 5, 2, 1, 1, 1, 4, 1, 3, 5]⟩,
  -- #30 route a, len = 100, ends = (5, 5), a = 374723283383599454688621061189890037
  ⟨true, 17, 9, 39917344154725, true, 7651488, 374723283383599454688621061189890037, [5, 1, 4, 1, 4, 5, 4, 1, 1, 2, 5, 2, 2, 1, 5, 1, 2, 1, 1, 1, 5, 1, 1, 1, 2, 5, 1, 1, 2, 1, 4, 1, 2, 2, 2, 2, 2, 2, 1, 4, 1, 1, 3, 4, 5, 1, 2, 1, 1, 2, 2, 1, 1, 1, 2, 4, 2, 4, 4, 1, 1, 1, 3, 1, 2, 1, 2, 3, 1, 2, 2, 3, 1, 5, 1, 1, 3, 5, 1, 2, 1, 4, 1, 1, 1, 3, 1, 3, 4, 1, 1, 2, 1, 3, 1, 1, 3, 1, 2, 5]⟩,
  -- #31 route a, len = 96, ends = (5, 2), a = 375759731325638313531304976649596344
  ⟨true, 17, 9, 40027751623477, false, 27474771, 375759731325638313531304976649596344, [5, 1, 4, 3, 4, 1, 3, 3, 1, 4, 1, 2, 1, 1, 5, 1, 1, 1, 2, 1, 5, 1, 2, 1, 1, 5, 1, 5, 4, 2, 2, 1, 2, 1, 2, 2, 2, 3, 1, 5, 1, 2, 4, 2, 1, 5, 1, 4, 1, 2, 1, 4, 3, 2, 1, 1, 5, 2, 1, 1, 2, 1, 1, 4, 2, 2, 3, 4, 1, 2, 5, 1, 5, 1, 4, 2, 1, 1, 2, 2, 3, 1, 2, 2, 4, 4, 4, 1, 4, 1, 1, 1, 1, 1, 4, 2]⟩,
  -- #32 route a, len = 97, ends = (5, 4), a = 375759731325638313531304976611978220
  ⟨true, 17, 9, 40027751623477, true, 10143353, 375759731325638313531304976611978220, [5, 1, 4, 3, 4, 1, 3, 3, 1, 4, 1, 2, 1, 1, 5, 1, 1, 1, 2, 1, 5, 1, 2, 1, 1, 5, 1, 5, 4, 2, 2, 1, 2, 1, 2, 2, 2, 2, 1, 3, 3, 1, 2, 5, 1, 1, 1, 1, 1, 4, 1, 5, 2, 1, 4, 2, 1, 3, 1, 1, 3, 3, 2, 2, 1, 4, 3, 2, 4, 1, 2, 1, 1, 1, 2, 1, 1, 5, 2, 4, 1, 1, 2, 1, 3, 2, 4, 3, 2, 2, 2, 2, 1, 3, 2, 3, 4]⟩,
  -- #33 route a, len = 102, ends = (5, 2), a = 375759731325638313531304976609177785
  ⟨true, 17, 9, 40027751623477, true, 12943788, 375759731325638313531304976609177785, [5, 1, 4, 3, 4, 1, 3, 3, 1, 4, 1, 2, 1, 1, 5, 1, 1, 1, 2, 1, 5, 1, 2, 1, 1, 5, 1, 5, 4, 2, 2, 1, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 3, 2, 1, 2, 1, 2, 2, 2, 4, 2, 4, 2, 1, 1, 2, 1, 2, 2, 1, 2, 1, 1, 2, 3, 1, 1, 5, 3, 2, 4, 3, 2, 1, 1, 1, 2, 4, 1, 1, 4, 5, 1, 3, 1, 1, 1, 2, 2, 1, 1, 1, 5, 1, 1, 1, 2, 2, 1, 1, 2]⟩,
  -- #34 route a, len = 102, ends = (5, 3), a = 375759731325638313531304976609009679
  ⟨true, 17, 9, 40027751623477, true, 13111894, 375759731325638313531304976609009679, [5, 1, 4, 3, 4, 1, 3, 3, 1, 4, 1, 2, 1, 1, 5, 1, 1, 1, 2, 1, 5, 1, 2, 1, 1, 5, 1, 5, 4, 2, 2, 1, 2, 1, 2, 2, 2, 2, 1, 2, 2, 1, 2, 3, 4, 1, 1, 1, 1, 5, 1, 1, 4, 1, 5, 1, 1, 3, 1, 1, 1, 2, 1, 2, 1, 5, 1, 1, 2, 2, 1, 1, 1, 5, 2, 1, 1, 2, 4, 2, 5, 2, 1, 2, 1, 2, 4, 1, 2, 1, 1, 1, 1, 3, 5, 2, 1, 1, 3, 5, 1, 3]⟩,
  -- #35 route b, len = 100, ends = (5, 2), a = 373414464801816218593428615940034735
  ⟨false, 18, 7, 278445457097776, true, 270497, 373414464801816218593428615940034735, [5, 1, 5, 1, 1, 2, 3, 4, 4, 4, 1, 2, 2, 1, 1, 1, 2, 1, 4, 5, 1, 2, 3, 5, 1, 3, 1, 4, 1, 2, 1, 1, 1, 1, 1, 2, 4, 1, 1, 3, 2, 2, 1, 1, 1, 1, 5, 1, 3, 1, 1, 1, 4, 1, 1, 2, 1, 4, 4, 4, 1, 1, 1, 2, 2, 4, 1, 5, 3, 1, 3, 4, 1, 1, 1, 4, 4, 1, 3, 1, 2, 2, 2, 3, 1, 4, 1, 2, 1, 3, 1, 2, 3, 1, 1, 5, 1, 4, 1, 2]⟩,
  -- #36 route b, len = 100, ends = (5, 2), a = 374706615361103556585496094570006044
  ⟨false, 18, 7, 279408980172092, false, 327800, 374706615361103556585496094570006044, [5, 1, 4, 1, 4, 2, 3, 1, 1, 2, 4, 2, 3, 2, 4, 1, 1, 3, 4, 1, 1, 2, 1, 5, 2, 1, 2, 1, 1, 5, 1, 3, 2, 2, 3, 1, 5, 1, 3, 1, 1, 1, 2, 1, 1, 4, 2, 1, 2, 1, 2, 1, 2, 1, 1, 3, 5, 3, 1, 2, 1, 1, 2, 2, 1, 4, 2, 3, 1, 4, 1, 5, 5, 1, 1, 1, 1, 2, 2, 3, 1, 2, 2, 5, 1, 4, 1, 3, 2, 3, 1, 1, 4, 1, 1, 4, 1, 1, 2, 2]⟩,
  -- #37 route b, len = 105, ends = (5, 2), a = 374883523690453311195046466086580471
  ⟨false, 18, 7, 279540896113421, false, 149724, 374883523690453311195046466086580471, [5, 1, 4, 1, 2, 1, 1, 1, 2, 2, 2, 1, 1, 1, 4, 1, 3, 1, 1, 5, 1, 3, 3, 1, 1, 2, 1, 2, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 3, 1, 2, 1, 2, 2, 1, 1, 2, 5, 5, 3, 5, 1, 1, 1, 5, 2, 3, 1, 4, 3, 1, 5, 2, 4, 1, 2, 1, 1, 2, 5, 2, 4, 1, 1, 2, 2, 1, 3, 1, 1, 1, 1, 2, 1, 1, 1, 2, 3, 1, 3, 1, 1, 1, 2, 3, 5, 2, 3, 1, 2, 4, 3, 1, 1, 2]⟩,
  -- #38 route b, len = 100, ends = (5, 3), a = 375437735437232614496169626113851031
  ⟨false, 18, 7, 279954157402704, false, 268903, 375437735437232614496169626113851031, [5, 1, 4, 2, 5, 5, 1, 1, 5, 2, 3, 2, 2, 1, 1, 2, 1, 3, 3, 3, 4, 4, 1, 4, 2, 1, 1, 1, 1, 1, 5, 1, 1, 5, 3, 1, 1, 1, 1, 1, 2, 2, 3, 1, 3, 1, 2, 1, 3, 3, 1, 1, 4, 4, 1, 1, 2, 1, 4, 1, 1, 4, 1, 1, 3, 1, 3, 1, 4, 1, 1, 3, 2, 1, 3, 1, 5, 1, 2, 1, 1, 1, 1, 4, 1, 1, 1, 4, 2, 2, 1, 3, 1, 4, 2, 4, 1, 5, 1, 3]⟩,
  -- #39 route b, len = 105, ends = (5, 3), a = 377249246423569241502235871836806018
  ⟨false, 18, 7, 281304954043364, false, 211270, 377249246423569241502235871836806018, [5, 1, 3, 1, 2, 1, 3, 3, 1, 1, 2, 1, 1, 3, 4, 1, 2, 2, 2, 1, 3, 1, 1, 1, 1, 4, 1, 2, 3, 3, 2, 1, 1, 1, 1, 5, 1, 1, 1, 1, 1, 2, 5, 5, 3, 1, 2, 2, 1, 1, 4, 1, 2, 5, 1, 5, 1, 3, 1, 2, 1, 2, 1, 3, 1, 2, 1, 1, 1, 2, 3, 3, 1, 1, 1, 1, 2, 1, 2, 4, 1, 1, 1, 2, 1, 1, 2, 3, 4, 1, 2, 4, 1, 1, 1, 1, 4, 3, 3, 5, 3, 2, 1, 1, 3]⟩,
  -- #40 route b, len = 102, ends = (5, 2), a = 377340162909729093873275691645178388
  ⟨false, 18, 7, 281372748103136, true, 452364, 377340162909729093873275691645178388, [5, 1, 3, 1, 2, 2, 1, 2, 4, 1, 1, 1, 2, 1, 1, 5, 1, 3, 3, 2, 1, 1, 2, 1, 4, 5, 2, 1, 4, 3, 1, 4, 5, 1, 1, 3, 1, 2, 1, 1, 5, 1, 1, 1, 1, 3, 1, 2, 3, 2, 3, 1, 1, 5, 4, 5, 1, 1, 2, 1, 1, 4, 2, 1, 3, 3, 5, 1, 3, 4, 1, 2, 1, 4, 2, 1, 3, 1, 3, 1, 1, 1, 1, 1, 2, 2, 2, 1, 3, 4, 1, 2, 1, 3, 1, 1, 1, 1, 1, 4, 1, 2]⟩,
  -- #41 route b, len = 111, ends = (5, 4), a = 378159547741143982060504320712518049
  ⟨false, 18, 7, 281983742066756, false, 245957, 378159547741143982060504320712518049, [5, 1, 3, 2, 3, 1, 3, 2, 1, 2, 3, 5, 1, 2, 1, 2, 2, 1, 2, 2, 1, 3, 1, 1, 4, 2, 1, 1, 1, 2, 1, 3, 1, 1, 4, 1, 2, 1, 1, 1, 2, 3, 1, 1, 1, 1, 2, 1, 2, 1, 4, 1, 1, 2, 1, 2, 2, 1, 2, 2, 3, 3, 3, 1, 1, 1, 1, 3, 2, 2, 1, 1, 1, 3, 1, 5, 2, 2, 1, 2, 1, 2, 2, 1, 1, 1, 1, 1, 3, 1, 1, 4, 1, 1, 1, 1, 1, 2, 1, 4, 1, 4, 1, 4, 1, 4, 1, 1, 3, 1, 4]⟩,
  -- #42 route b, len = 98, ends = (5, 2), a = 378272814530123369418509469492680861
  ⟨false, 18, 7, 282068202166201, true, 343346, 378272814530123369418509469492680861, [5, 1, 3, 2, 2, 4, 1, 5, 1, 2, 2, 4, 3, 1, 1, 5, 4, 1, 2, 1, 1, 2, 1, 3, 1, 1, 3, 5, 4, 3, 1, 1, 1, 3, 4, 1, 4, 2, 1, 1, 1, 2, 2, 4, 1, 2, 2, 2, 1, 4, 1, 1, 5, 1, 1, 4, 1, 3, 1, 2, 2, 3, 4, 1, 1, 2, 1, 1, 5, 1, 2, 5, 3, 1, 1, 1, 2, 4, 2, 1, 1, 5, 1, 4, 4, 1, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 1, 2]⟩,
  -- #43 route b, len = 97, ends = (5, 4), a = 378637616930736313613299671584095915
  ⟨false, 18, 7, 282340225830959, true, 587998, 378637616930736313613299671584095915, [5, 1, 3, 3, 3, 4, 2, 1, 3, 1, 2, 2, 2, 1, 3, 3, 1, 1, 1, 4, 2, 1, 5, 3, 1, 3, 1, 1, 1, 3, 4, 1, 3, 3, 2, 1, 4, 1, 4, 1, 5, 5, 1, 3, 1, 1, 3, 3, 1, 1, 2, 1, 4, 1, 1, 4, 2, 1, 3, 4, 2, 2, 1, 2, 2, 1, 2, 2, 2, 5, 3, 4, 1, 1, 2, 5, 1, 4, 1, 1, 1, 1, 1, 1, 1, 1, 5, 3, 2, 1, 3, 1, 1, 2, 1, 3, 4]⟩,
  -- #44 route b, len = 98, ends = (5, 3), a = 378985751308964668400397016134843619
  ⟨false, 18, 7, 282599820584817, true, 403700, 378985751308964668400397016134843619, [5, 1, 3, 4, 1, 5, 1, 1, 2, 1, 3, 3, 1, 1, 1, 1, 4, 3, 5, 1, 4, 2, 1, 1, 1, 2, 4, 5, 1, 4, 1, 2, 1, 1, 3, 2, 1, 1, 4, 3, 1, 1, 3, 1, 1, 1, 1, 3, 1, 3, 2, 5, 1, 3, 3, 3, 1, 1, 2, 4, 2, 1, 3, 2, 1, 2, 1, 1, 4, 3, 1, 1, 2, 5, 4, 1, 5, 1, 2, 2, 4, 2, 5, 1, 1, 1, 1, 1, 3, 1, 2, 1, 4, 2, 3, 1, 3, 3]⟩,
  -- #45 route b, len = 100, ends = (5, 2), a = 380708618721344656563041105056116253
  ⟨false, 18, 7, 283884518017236, true, 193199, 380708618721344656563041105056116253, [5, 1, 2, 1, 3, 1, 3, 2, 2, 2, 2, 1, 3, 5, 1, 1, 1, 3, 1, 1, 5, 1, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 1, 5, 2, 4, 2, 2, 1, 2, 2, 3, 1, 5, 3, 1, 2, 5, 1, 5, 1, 5, 1, 4, 1, 1, 1, 2, 1, 1, 2, 2, 3, 1, 1, 1, 1, 3, 2, 5, 1, 1, 2, 1, 4, 2, 1, 2, 1, 1, 4, 3, 4, 1, 4, 1, 1, 1, 1, 1, 3, 1, 4, 2, 2, 4, 1, 2, 2, 2]⟩,
  -- #46 route b, len = 105, ends = (5, 5), a = 380708618721344656563041105056468748
  ⟨false, 18, 7, 283884518017236, false, 159296, 380708618721344656563041105056468748, [5, 1, 2, 1, 3, 1, 3, 2, 2, 2, 2, 1, 3, 5, 1, 1, 1, 3, 1, 1, 5, 1, 2, 2, 3, 1, 3, 1, 1, 4, 2, 2, 1, 5, 2, 4, 2, 2, 1, 2, 1, 1, 4, 1, 1, 2, 4, 1, 1, 1, 1, 4, 1, 1, 2, 1, 2, 3, 3, 1, 2, 3, 2, 1, 1, 1, 1, 3, 2, 4, 2, 1, 1, 5, 4, 1, 1, 1, 2, 1, 1, 1, 1, 2, 1, 2, 1, 1, 3, 1, 2, 2, 3, 1, 1, 2, 1, 1, 3, 2, 2, 2, 3, 1, 5]⟩,
  -- #47 route b, len = 101, ends = (5, 5), a = 380826052515957741194320059239105922
  ⟨false, 18, 7, 283972085344434, true, 452316, 380826052515957741194320059239105922, [5, 1, 2, 1, 3, 3, 1, 5, 2, 3, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 1, 3, 1, 1, 2, 2, 2, 1, 1, 2, 3, 2, 2, 1, 1, 5, 4, 1, 2, 1, 1, 3, 1, 1, 1, 5, 1, 1, 2, 3, 1, 1, 3, 3, 3, 2, 1, 1, 4, 1, 3, 1, 1, 1, 2, 1, 3, 1, 1, 2, 1, 3, 5, 1, 3, 2, 1, 1, 2, 3, 2, 5, 1, 2, 3, 1, 1, 4, 4, 1, 5, 2, 1, 3, 3, 4, 5, 5]⟩
]

theorem fold1_bound5_of_head5_last_le4 {w : List ℕ} {q : ℕ}
    (hw : IsCanonical w) (hlen : 2 ≤ w.length)
    (hq : (wordMatN w).a = q) (hq2 : 2 ≤ q)
    (hmax : maxList w ≤ 5) (hhead : w.headD 0 = 5) (hlast : w.getLastD 0 ≤ 4) :
    HasZarembaWitness (q ^ 2) 5 ∧ (foldWord w 1).getLastD 0 = 5 := by sorry

theorem bound5N43Table_forty_fold_to_n86 :
    (bound5N43Table.filter (fun r => Nat.ble (r.w.getLastD 0) 4)).length = 40 ∧
    ∀ r ∈ bound5N43Table, r.w.getLastD 0 ≤ 4 →
      HasZarembaWitness (7 ^ 86) 5 ∧ (foldWord r.w 1).getLastD 0 = 5 := by sorry

theorem thm1_bound5_n86 : HasZarembaWitness (7 ^ 86) 5 := by sorry

theorem thm1_bound5_powers_of_7_with_n86 (n : ℕ) (hn : 1 ≤ n)
    (h : oddPart n ≤ 41 ∨ n = 43 ∨ n = 86) : HasZarembaWitness (7 ^ n) 5 := by sorry

theorem paper_zaremba_main_summary :
    (∀ n : ℕ, 1 ≤ n → (oddPart n ≤ 41 ∨ n = 43 ∨ n = 86) → HasZarembaWitness (7 ^ n) 5) ∧
    (∀ n : ℕ, 1 ≤ n → oddPart n ≤ 15 → HasZarembaWitness (7 ^ n) 4) ∧
    (∀ n : ℕ, 1 ≤ n → oddPart n ≤ 13 → HasZarembaWitness (7 ^ n) 3) ∧
    (¬ HasZarembaWitness (7 ^ 7) 2) ∧
    (∀ n ∈ ([1, 2, 3, 4, 5, 6, 8] : List ℕ), HasZarembaWitness (7 ^ n) 2) ∧
    (∀ n : ℕ, 1 ≤ n → HasZarembaWitness (7 ^ n) 6) := by sorry

/-! ### Edition 5 Extension — Bound-3 Seeds (`7^15` S2, `7^17` S1) and Odd Part ≤ 17 Frontier -/

theorem prop2_bound3_seed_7_pow_15_s2 :
    0 < 2934154380156 ∧ 2934154380156 < 7 ^ 15 ∧
    Nat.Coprime 2934154380156 (7 ^ 15) ∧
    maxQuot 2934154380156 (7 ^ 15) = 3 ∧
    IsS2 (cfEuclid 2934154380156 (7 ^ 15)) 3 ∧
    (cfEuclid 2934154380156 (7 ^ 15)).length = 44 ∧
    HasS2Witness (7 ^ 15) 3 ∧ HasZarembaWitness (7 ^ 15) 3 := by sorry

theorem prop2_bound3_seed_7_pow_17_s1 :
    0 < 96358713938786 ∧ 96358713938786 < 7 ^ 17 ∧
    Nat.Coprime 96358713938786 (7 ^ 17) ∧
    maxQuot 96358713938786 (7 ^ 17) = 3 ∧
    IsS1 (cfEuclid 96358713938786 (7 ^ 17)) 3 ∧
    (cfEuclid 96358713938786 (7 ^ 17)).length = 43 ∧
    HasS1Witness (7 ^ 17) 3 ∧ HasZarembaWitness (7 ^ 17) 3 := by sorry

theorem prop2_bound3_doubling_15 (j : ℕ) :
    HasS2Witness (7 ^ (15 * 2 ^ j)) 3 ∧ HasZarembaWitness (7 ^ (15 * 2 ^ j)) 3 := by sorry

theorem prop2_bound3_doubling_17 (j : ℕ) :
    HasS1Witness (7 ^ (17 * 2 ^ j)) 3 ∧ HasZarembaWitness (7 ^ (17 * 2 ^ j)) 3 := by sorry

theorem prop2_bound3_powers_of_7_odd_part_le_17 (n : ℕ) (hn : 1 ≤ n) (hle : oddPart n ≤ 17) :
    HasZarembaWitness (7 ^ n) 3 := by sorry

theorem prop2_bound3_all_le_18 (n : ℕ) (hn1 : 1 ≤ n) (hn18 : n ≤ 18) :
    HasZarembaWitness (7 ^ n) 3 := by sorry

theorem prop2_bound4_odd_part_le_17 (c j : ℕ) (hodd : Odd c) (hle : c ≤ 17) :
    HasS1Witness (7 ^ (c * 2 ^ j)) 4 ∧ HasZarembaWitness (7 ^ (c * 2 ^ j)) 4 := by sorry

theorem prop2_bound4_powers_of_7_odd_part_le_17 (n : ℕ) (hn : 1 ≤ n) (hle : oddPart n ≤ 17) :
    HasZarembaWitness (7 ^ n) 4 := by sorry

theorem prop2_bound4_all_le_18 (n : ℕ) (hn1 : 1 ≤ n) (hn18 : n ≤ 18) :
    HasZarembaWitness (7 ^ n) 4 := by sorry

theorem paper_zaremba_main_summary_edition5 :
    (∀ n : ℕ, 1 ≤ n → (oddPart n ≤ 41 ∨ n = 43 ∨ n = 86) → HasZarembaWitness (7 ^ n) 5) ∧
    (∀ n : ℕ, 1 ≤ n → oddPart n ≤ 17 → HasZarembaWitness (7 ^ n) 4) ∧
    (∀ n : ℕ, 1 ≤ n → oddPart n ≤ 17 → HasZarembaWitness (7 ^ n) 3) ∧
    (¬ HasZarembaWitness (7 ^ 7) 2) ∧
    (∀ n ∈ ([1, 2, 3, 4, 5, 6, 8] : List ℕ), HasZarembaWitness (7 ^ n) 2) ∧
    (∀ n : ℕ, 1 ≤ n → HasZarembaWitness (7 ^ n) 6) := by sorry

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
      maxQuot a' (7 ^ 86) ≤ 5 := by sorry

end ZarembaPowersOf7
