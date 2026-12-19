/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Int.GCD

import Mathlib.Tactic

/-!
# Core Definitions and Continued-Fraction Calculus for `ZarembaPowersOf7`

Formalizes the continued-fraction, continuant-matrix, Euclidean-algorithm, and boundary-shape
foundations for *Zaremba's Conjecture at Bound 5 for Powers of 7 through Odd Part 41 and
Exponent 43* (Tyler B. Hughes):

1. Exact `2 × 2` continuant matrices `Mat2N` (over `ℕ`) and `Mat2Z` (over `ℤ`), word matrix
   products `wordMatN` / `wordMatZ`, determinant identity `det (wordMatZ w) = (-1)^w.length`,
   reversal transpose `wordMatN w.reverse = (wordMatN w).transpose`, and zero-merging
   `M x * M 0 * M y = M (x + y)`.
2. Exact Euclidean continued-fraction expansion `cfEuclid a q`, rational evaluation `cfVal w`,
   `maxList`, `maxQuot`, and `HasZarembaWitness q k`.
3. Canonical words `IsCanonical`, non-canonical partner `otherExpansion`, zero-merging
   `normalizeZeros`, `canonicalize`, classical `z`-fold `foldWord`, convergent denominators
   `convergentDenoms`, boundary shapes `IsS1` (Dubno) and `IsS2` (Komatsu), and `oddPart`.
4. Exact bidirectional correspondence between `cfEuclid a q` and canonical words with matching
   `wordMatN` first column (`cfEuclid_of_canonical`, `wordMatN_cfEuclid`, and
   `posWord_eq_canonical_or_other`).
-/

@[expose] public section

namespace ZarembaPowersOf7

/-! ## Section 1: 2×2 Continuant Matrices over `ℕ` and `ℤ` -/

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

theorem one_mul (X : Mat2N) : mul one X = X := by
  cases X; simp [mul, one]

theorem mul_one (X : Mat2N) : mul X one = X := by
  cases X; simp [mul, one]

theorem mul_assoc (X Y Z : Mat2N) : mul (mul X Y) Z = mul X (mul Y Z) := by
  cases X; cases Y; cases Z
  simp only [mul, mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem transpose_one : transpose one = one := rfl

theorem transpose_M (k : ℕ) : transpose (M k) = M k := rfl

theorem transpose_mul (X Y : Mat2N) :
    transpose (mul X Y) = mul (transpose Y) (transpose X) := by
  cases X; cases Y
  simp only [transpose, mul, mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem M_zero_merge (x y : ℕ) : mul (mul (M x) (M 0)) (M y) = M (x + y) := by
  simp [mul, M]; ring

end Mat2N

namespace Mat2Z

def one : Mat2Z := ⟨1, 0, 0, 1⟩

def M (k : ℤ) : Mat2Z := ⟨k, 1, 1, 0⟩

def mul (X Y : Mat2Z) : Mat2Z :=
  ⟨X.a * Y.a + X.b * Y.c, X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c, X.c * Y.b + X.d * Y.d⟩

def det (X : Mat2Z) : ℤ := X.a * X.d - X.b * X.c

def transpose (X : Mat2Z) : Mat2Z := ⟨X.a, X.c, X.b, X.d⟩

theorem one_mul (X : Mat2Z) : mul one X = X := by
  cases X; simp [mul, one]

theorem mul_one (X : Mat2Z) : mul X one = X := by
  cases X; simp [mul, one]

theorem mul_assoc (X Y Z : Mat2Z) : mul (mul X Y) Z = mul X (mul Y Z) := by
  cases X; cases Y; cases Z
  simp only [mul, mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem det_one : det one = 1 := by simp [det, one]

theorem det_M (k : ℤ) : det (M k) = -1 := by simp [det, M]

theorem det_mul (X Y : Mat2Z) : det (mul X Y) = det X * det Y := by
  cases X; cases Y; simp only [det, mul]; ring

theorem transpose_one : transpose one = one := rfl

theorem transpose_M (k : ℤ) : transpose (M k) = M k := rfl

theorem transpose_mul (X Y : Mat2Z) :
    transpose (mul X Y) = mul (transpose Y) (transpose X) := by
  cases X; cases Y
  simp only [transpose, mul, mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem M_zero_merge (x y : ℤ) : mul (mul (M x) (M 0)) (M y) = M (x + y) := by
  simp [mul, M]; ring

end Mat2Z

theorem Mat2N.toZ_one : Mat2N.one.toZ = Mat2Z.one := rfl

theorem Mat2N.toZ_M (k : ℕ) : (Mat2N.M k).toZ = Mat2Z.M (k : ℤ) := rfl

theorem Mat2N.toZ_mul (X Y : Mat2N) :
    (Mat2N.mul X Y).toZ = Mat2Z.mul X.toZ Y.toZ := by
  cases X; cases Y
  simp only [Mat2N.toZ, Mat2N.mul, Mat2Z.mul, Mat2Z.mk.injEq]
  refine ⟨by push_cast; ring, by push_cast; ring, by push_cast; ring, by push_cast; ring⟩

theorem Mat2N.toZ_transpose (X : Mat2N) :
    X.transpose.toZ = X.toZ.transpose := by
  cases X; rfl

/-- Continuant matrix product `M(a₁) ⋯ M(aᵣ)` over `ℕ`. -/
def wordMatN : List ℕ → Mat2N
  | [] => Mat2N.one
  | k :: ks => Mat2N.mul (Mat2N.M k) (wordMatN ks)

/-- Continuant matrix product `M(a₁) ⋯ M(aᵣ)` over `ℤ`. -/
def wordMatZ : List ℤ → Mat2Z
  | [] => Mat2Z.one
  | k :: ks => Mat2Z.mul (Mat2Z.M k) (wordMatZ ks)

/-- Fast first-column evaluator `(q, a)` of `wordMatN w`: 1 mul + 1 add per digit. -/
def wordFirstCol : List ℕ → ℕ × ℕ
  | [] => (1, 0)
  | k :: ks =>
    let p := wordFirstCol ks
    (k * p.1 + p.2, p.1)

theorem wordFirstCol_eq_wordMatN (w : List ℕ) :
    wordFirstCol w = ((wordMatN w).a, (wordMatN w).c) := by
  induction w with
  | nil => rfl
  | cons k ks ih =>
    simp [wordFirstCol, wordMatN, Mat2N.mul, Mat2N.M, ih]

theorem wordMatN_append (u v : List ℕ) :
    wordMatN (u ++ v) = Mat2N.mul (wordMatN u) (wordMatN v) := by
  induction u with
  | nil => simp [wordMatN, Mat2N.one_mul]
  | cons k ks ih => simp [wordMatN, ih, Mat2N.mul_assoc]

theorem wordMatZ_append (u v : List ℤ) :
    wordMatZ (u ++ v) = Mat2Z.mul (wordMatZ u) (wordMatZ v) := by
  induction u with
  | nil => simp [wordMatZ, Mat2Z.one_mul]
  | cons k ks ih => simp [wordMatZ, ih, Mat2Z.mul_assoc]

theorem wordMatN_toZ (w : List ℕ) :
    (wordMatN w).toZ = wordMatZ (w.map Int.ofNat) := by
  induction w with
  | nil => rfl
  | cons k ks ih =>
    simp [wordMatN, wordMatZ, Mat2N.toZ_mul, Mat2N.toZ_M, ih]

theorem wordMatN_reverse (w : List ℕ) :
    wordMatN w.reverse = (wordMatN w).transpose := by
  induction w with
  | nil => rfl
  | cons k ks ih =>
    simp [List.reverse_cons, wordMatN_append, wordMatN, Mat2N.mul_one,
      Mat2N.transpose_mul, Mat2N.transpose_M, ih]

theorem det_wordMatZ (w : List ℤ) :
    (wordMatZ w).det = (-1 : ℤ) ^ w.length := by
  induction w with
  | nil => simp [wordMatZ, Mat2Z.det_one]
  | cons k ks ih =>
    simp [wordMatZ, Mat2Z.det_mul, Mat2Z.det_M, ih, pow_succ']

theorem det_wordMatN (w : List ℕ) :
    ((wordMatN w).a : ℤ) * (wordMatN w).d - ((wordMatN w).b : ℤ) * (wordMatN w).c =
      (-1 : ℤ) ^ w.length := by
  have h := det_wordMatZ (w.map Int.ofNat)
  rw [← wordMatN_toZ] at h
  simpa [Mat2Z.det, Mat2N.toZ] using h

theorem coprime_wordMatN_firstCol (w : List ℕ) :
    Nat.Coprime (wordMatN w).c (wordMatN w).a := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd (wordMatN w).c (wordMatN w).a
  have hgc : (g : ℤ) ∣ ((wordMatN w).c : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hga : (g : ℤ) ∣ ((wordMatN w).a : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hdet := det_wordMatN w
  have hgd : (g : ℤ) ∣ (-1 : ℤ) ^ w.length := by
    rw [← hdet]
    exact dvd_sub (dvd_mul_of_dvd_left hga _) (dvd_mul_of_dvd_right hgc _)
  have hg1 : (g : ℤ) ∣ 1 := by
    have hunit : IsUnit ((-1 : ℤ) ^ w.length) := IsUnit.pow _ (by simp)
    exact hgd.trans hunit.dvd
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp hg1)

theorem coprime_wordMatN_topRow (w : List ℕ) :
    Nat.Coprime (wordMatN w).b (wordMatN w).a := by
  have h := coprime_wordMatN_firstCol w.reverse
  rw [wordMatN_reverse] at h
  simpa [Mat2N.transpose] using h

/-! ## Section 2: Continued-Fraction Evaluation, Euclid's Algorithm, and Shapes -/

/-- Auxiliary Euclidean quotient sequence on `(x, y)`. -/
def cfEuclidAux (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | y + 1 => (x / (y + 1)) :: cfEuclidAux (y + 1) (x % (y + 1))
termination_by y => y
decreasing_by exact Nat.mod_lt x (Nat.succ_pos y)

/-- Canonical continued-fraction partial quotients `[a₁, ..., a_L]` of `a / q` (`0 < a < q`). -/
def cfEuclid (a q : ℕ) : List ℕ := cfEuclidAux q a

/-- Exact rational value `[0; a₁, ..., aᵣ]` of a continued-fraction word. -/
def cfVal : List ℕ → ℚ
  | [] => 0
  | k :: ks => ((k : ℚ) + cfVal ks)⁻¹

/-- Maximum entry of a word (`0` on the empty list). -/
def maxList : List ℕ → ℕ
  | [] => 0
  | x :: xs => max x (maxList xs)

/-- Largest partial quotient `K(a / q)` of the canonical Euclidean expansion of `a / q`. -/
def maxQuot (a q : ℕ) : ℕ := maxList (cfEuclid a q)

/-- Existence of a coprime numerator `0 < a < q` with canonical partial quotients `≤ k`. -/
def HasZarembaWitness (q k : ℕ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ a < q ∧ Nat.Coprime a q ∧ maxQuot a q ≤ k

/-- Nonempty list of positive integers (`aᵢ ≥ 1`). -/
def IsPosWord (w : List ℕ) : Prop :=
  w ≠ [] ∧ ∀ c ∈ w, 1 ≤ c

/-- Canonical continued-fraction word: nonempty, all entries `≥ 1`, last entry `≥ 2`. -/
def IsCanonical (w : List ℕ) : Prop :=
  IsPosWord w ∧ 2 ≤ w.getLastD 0

/-- Non-canonical partner `[a₁, ..., a_{L-1}, a_L - 1, 1]` of a canonical word. -/
def otherExpansion (w : List ℕ) : List ℕ :=
  List.casesOn w.reverse [] (fun last revInit => revInit.reverse ++ [last - 1, 1])

/-- Auxiliary zero-merging accumulator (left-to-right pass). -/
def normalizeZerosAux : List ℕ → List ℕ → List ℕ
  | acc, [] => acc.reverse
  | 0 :: x :: acc, c :: rest => normalizeZerosAux ((x + c) :: acc) rest
  | acc, c :: rest => normalizeZerosAux (c :: acc) rest

/-- Zero-merging rule `(..., x, 0, y, ...) ↦ (..., x + y, ...)`. -/
def normalizeZeros (w : List ℕ) : List ℕ := normalizeZerosAux [] w

/-- Helper merging trailing `1` into the preceding entry on a reversed word. -/
def mergeTrailingOnesRev : List ℕ → List ℕ
  | 1 :: x :: rest => mergeTrailingOnesRev ((x + 1) :: rest)
  | xs => xs
termination_by xs => xs.length

/-- Normalize zeros and merge any trailing `1` into the penultimate entry. -/
def canonicalize (w : List ℕ) : List ℕ :=
  (mergeTrailingOnesRev (normalizeZeros w).reverse).reverse

/-- Classical Mendès France `z`-fold `F_z(w)`. -/
def foldWord (w : List ℕ) (z : ℕ) : List ℕ :=
  List.casesOn w.reverse [] (fun last revInit => normalizeZeros (w ++ [z - 1, 1, last - 1] ++ revInit))

/-- Sequence of convergent denominators `q₁, ..., q_L` of `[0; w]`. -/
def convergentDenomsAux (qPrev qCurr : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: cs =>
    let qNext := c * qCurr + qPrev
    qNext :: convergentDenomsAux qCurr qNext cs

/-- Convergent denominators `[q₁, ..., q_L]` of a word `w`. -/
def convergentDenoms (w : List ℕ) : List ℕ := convergentDenomsAux 0 1 w

/-- Dubno's shape S1 at bound `k`: canonical, `L ≥ 2`, `max ≤ k`, and `2 ≤ a₁, a_L ≤ k - 1`. -/
def IsS1 (w : List ℕ) (k : ℕ) : Prop :=
  IsCanonical w ∧ 2 ≤ w.length ∧ maxList w ≤ k ∧
    2 ≤ w.headD 0 ∧ w.headD 0 ≤ k - 1 ∧
    2 ≤ w.getLastD 0 ∧ w.getLastD 0 ≤ k - 1

/-- Komatsu's shape S2 at bound `k ≥ 3`: canonical, `L ≥ 3`, `max ≤ k`, starts `1, 1`, ends `2`. -/
def IsS2 (w : List ℕ) (k : ℕ) : Prop :=
  IsCanonical w ∧ 3 ≤ k ∧ 3 ≤ w.length ∧ maxList w ≤ k ∧
    w.headD 0 = 1 ∧ w.tail.headD 0 = 1 ∧ w.getLastD 0 = 2

/-- Odd part of a positive integer `n`: `n / 2 ^ v₂(n)`. -/
def oddPart (n : ℕ) : ℕ := n / 2 ^ n.factorization 2

/-! ## Section 3: Basic Lemmas on `getLastD`, `maxList`, `wordMatN`, and `oddPart` -/

@[simp] theorem getLastD_singleton_nat (a d : ℕ) : ([a] : List ℕ).getLastD d = a := rfl

@[simp] theorem getLastD_append_singleton (l : List ℕ) (a d : ℕ) :
    (l ++ [a]).getLastD d = a := by
  induction l generalizing d with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.getLastD_cons]
    exact ih x

@[simp] theorem getLastD_append_cons_nat (l₁ l₂ : List ℕ) (a d : ℕ) :
    (l₁ ++ a :: l₂).getLastD d = (a :: l₂).getLastD d := by
  induction l₁ generalizing d with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, List.getLastD_cons]
    rw [ih x]
    simp only [List.getLastD_cons]

theorem maxList_append (u v : List ℕ) :
    maxList (u ++ v) = max (maxList u) (maxList v) := by
  induction u with
  | nil => simp [maxList]
  | cons x xs ih => simp [maxList, ih, max_assoc]

theorem maxList_reverse (w : List ℕ) : maxList w.reverse = maxList w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp [List.reverse_cons, maxList_append, maxList, ih, max_comm]

theorem maxList_le_iff {w : List ℕ} {k : ℕ} :
    maxList w ≤ k ↔ ∀ x ∈ w, x ≤ k := by
  induction w with
  | nil => simp [maxList]
  | cons x xs ih =>
    simp only [maxList, Nat.max_le, List.mem_cons, forall_eq_or_imp, ih]

theorem le_maxList_of_mem {w : List ℕ} {x : ℕ} (hx : x ∈ w) : x ≤ maxList w :=
  maxList_le_iff.mp (le_refl _) x hx

theorem maxList_eq_zero_of_nil : maxList [] = 0 := rfl

theorem oddPart_mul_two_pow (n : ℕ) :
    oddPart n * 2 ^ n.factorization 2 = n := by
  exact Nat.div_mul_cancel (Nat.ordProj_dvd n 2)

theorem odd_oddPart {n : ℕ} (hn : 0 < n) : Odd (oddPart n) := by
  have hndvd : ¬ (2 ∣ oddPart n) := by
    have hcop := Nat.coprime_ordCompl Nat.prime_two (Nat.ne_of_gt hn)
    intro hdvd
    have h2 : 2 ∣ Nat.gcd 2 (oddPart n) := Nat.dvd_gcd (dvd_refl 2) hdvd
    unfold oddPart at h2
    rw [hcop] at h2
    omega
  exact Nat.odd_iff.mpr (by omega)

theorem oddPart_mul_pow_two {c j : ℕ} (hc : Odd c) :
    oddPart (c * 2 ^ j) = c := by
  have hc_pos : 0 < c := by
    rcases hc with ⟨m, rfl⟩; omega
  have hcop : Nat.Coprime c 2 := by
    rw [Nat.coprime_comm]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hc with ⟨m, rfl⟩; omega)
  have hfac : (c * 2 ^ j).factorization 2 = j := by
    rw [Nat.factorization_mul (Nat.ne_of_gt hc_pos) (by positivity)]
    simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two, mul_one]
    have hc0 : c.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by rcases hc with ⟨m, rfl⟩; omega)
    omega
  simp only [oddPart, hfac]
  exact Nat.mul_div_cancel c (by positivity)

/-! ## Section 4: Monotonicity of `wordMatN` and Bidirectional Correspondence with `cfEuclid` -/

theorem wordMatN_pos_bounds {w : List ℕ} (hw : ∀ c ∈ w, 1 ≤ c) :
    1 ≤ (wordMatN w).a ∧ (wordMatN w).c ≤ (wordMatN w).a := by
  induction w with
  | nil => simp [wordMatN, Mat2N.one]
  | cons k ks ih =>
    have hk : 1 ≤ k := hw k (by simp)
    have hks : ∀ c ∈ ks, 1 ≤ c := fun c hc => hw c (by simp [hc])
    obtain ⟨ha, hca⟩ := ih hks
    simp only [wordMatN, Mat2N.mul, Mat2N.M, one_mul, zero_mul, add_zero]
    constructor <;> nlinarith

theorem wordMatN_pos_c_pos {w : List ℕ} (hw : IsPosWord w) :
    1 ≤ (wordMatN w).c := by
  rcases hw with ⟨hne, hpos⟩
  cases w with
  | nil => exact absurd rfl hne
  | cons k ks =>
    have hks : ∀ c ∈ ks, 1 ≤ c := fun c hc => hpos c (by simp [hc])
    have ha := (wordMatN_pos_bounds hks).1
    simpa [wordMatN, Mat2N.mul, Mat2N.M] using ha

theorem wordMatN_pos_c_lt_a_of_canonical {w : List ℕ} (hw : IsCanonical w) :
    (wordMatN w).c < (wordMatN w).a := by
  rcases hw with ⟨⟨hne, hpos⟩, hlast⟩
  induction w with
  | nil => exact absurd rfl hne
  | cons k ks ih =>
    cases ks with
    | nil =>
      simp only [getLastD_singleton_nat] at hlast
      simp only [wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one]
      omega
    | cons k2 ks2 =>
      have hpos' : ∀ c ∈ k2 :: ks2, 1 ≤ c := fun c hc => hpos c (by simp [hc])
      have hlast' : 2 ≤ (k2 :: ks2).getLastD 0 := by simpa [List.getLastD_cons] using hlast
      have hlt := ih hlast' (List.cons_ne_nil _ _) hpos'
      have hk : 1 ≤ k := hpos k (by simp)
      have hc1 : 1 ≤ (wordMatN (k2 :: ks2)).c := wordMatN_pos_c_pos ⟨List.cons_ne_nil _ _, hpos'⟩
      rw [wordMatN]
      simp only [Mat2N.mul, Mat2N.M, one_mul, zero_mul, add_zero]
      nlinarith

theorem wordMatN_pos_c_lt_a_of_a_ge_two {w : List ℕ} (hw : IsPosWord w)
    (hq : 2 ≤ (wordMatN w).a) :
    (wordMatN w).c < (wordMatN w).a := by
  rcases hw with ⟨hne, hpos⟩
  cases w with
  | nil => exact absurd rfl hne
  | cons k ks =>
    cases ks with
    | nil =>
      simp only [wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one] at hq ⊢
      omega
    | cons k2 ks2 =>
      have hpos' : ∀ c ∈ k2 :: ks2, 1 ≤ c := fun c hc => hpos c (by simp [hc])
      have hk : 1 ≤ k := hpos k (by simp)
      have hc1 : 1 ≤ (wordMatN (k2 :: ks2)).c := wordMatN_pos_c_pos ⟨List.cons_ne_nil _ _, hpos'⟩
      have ha1 := (wordMatN_pos_bounds hpos').1
      rw [wordMatN]
      simp only [Mat2N.mul, Mat2N.M, one_mul, zero_mul, add_zero]
      nlinarith

theorem wordMatN_pos_b_bounds {w : List ℕ} (hw : IsPosWord w)
    (hq : 2 ≤ (wordMatN w).a) :
    1 ≤ (wordMatN w).b ∧ (wordMatN w).b < (wordMatN w).a := by
  have hwrev : IsPosWord w.reverse :=
    ⟨by simpa using hw.1, fun c hc => hw.2 c (List.mem_reverse.mp hc)⟩
  have hqrev : 2 ≤ (wordMatN w.reverse).a := by
    rw [wordMatN_reverse]; exact hq
  have h1 := wordMatN_pos_c_pos hwrev
  have h2 := wordMatN_pos_c_lt_a_of_a_ge_two hwrev hqrev
  rw [wordMatN_reverse] at h1 h2
  exact ⟨h1, h2⟩

theorem cfVal_eq_wordMatN {w : List ℕ} (hw : ∀ c ∈ w, 1 ≤ c) :
    cfVal w = ((wordMatN w).c : ℚ) / ((wordMatN w).a : ℚ) := by
  induction w with
  | nil => simp [cfVal, wordMatN, Mat2N.one]
  | cons k ks ih =>
    have hks : ∀ c ∈ ks, 1 ≤ c := fun c hc => hw c (by simp [hc])
    have hk : 1 ≤ k := hw k (by simp)
    have ha_pos : (0 : ℚ) < ((wordMatN ks).a : ℚ) := by
      exact_mod_cast (wordMatN_pos_bounds hks).1
    have hka_pos : (0 : ℚ) < (k : ℚ) * ((wordMatN ks).a : ℚ) + ((wordMatN ks).c : ℚ) := by
      have hk' : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
      have hc' : (0 : ℚ) ≤ ((wordMatN ks).c : ℚ) := Nat.cast_nonneg _
      nlinarith
    rw [cfVal, ih hks]
    simp only [wordMatN, Mat2N.mul, Mat2N.M, one_mul, zero_mul, add_zero, Nat.cast_add,
      Nat.cast_mul]
    have ha_ne : ((wordMatN ks).a : ℚ) ≠ 0 := ne_of_gt ha_pos
    have hka_ne : (k : ℚ) * ((wordMatN ks).a : ℚ) + ((wordMatN ks).c : ℚ) ≠ 0 := ne_of_gt hka_pos
    field_simp

theorem cfEuclidAux_step {k q a : ℕ} (hq : 0 < q) (ha : a < q) :
    cfEuclidAux (k * q + a) q = k :: cfEuclidAux q a := by
  cases q with
  | zero => omega
  | succ q' =>
    rw [cfEuclidAux]
    have hdiv : (k * (q' + 1) + a) / (q' + 1) = k := by
      rw [mul_comm k (q' + 1), Nat.mul_add_div (Nat.succ_pos q'), Nat.div_eq_of_lt ha, add_zero]
    have hmod : (k * (q' + 1) + a) % (q' + 1) = a := by
      rw [mul_comm k (q' + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    rw [hdiv, hmod]

/-- **Golden Witness Bridge**: every canonical word `w` with first column `(q, a)` is the exact
Euclidean continued fraction of `a / q`, with `0 < a < q`, `Nat.Coprime a q`, and `cfVal w = a / q`. -/
theorem cfEuclid_of_canonical {w : List ℕ} (hw : IsCanonical w) :
    0 < (wordMatN w).c ∧
    (wordMatN w).c < (wordMatN w).a ∧
    Nat.Coprime (wordMatN w).c (wordMatN w).a ∧
    cfEuclid (wordMatN w).c (wordMatN w).a = w ∧
    cfVal w = ((wordMatN w).c : ℚ) / ((wordMatN w).a : ℚ) := by
  refine ⟨wordMatN_pos_c_pos hw.1, wordMatN_pos_c_lt_a_of_canonical hw,
    coprime_wordMatN_firstCol w, ?_, cfVal_eq_wordMatN hw.1.2⟩
  rcases hw with ⟨⟨hne, hpos⟩, hlast⟩
  induction w with
  | nil => exact absurd rfl hne
  | cons k ks ih =>
    cases ks with
    | nil =>
      simp only [getLastD_singleton_nat] at hlast
      simp only [cfEuclid, wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one, mul_one, add_zero, one_mul,
        zero_mul]
      rw [cfEuclidAux]
      simp only [zero_add, Nat.div_one, Nat.mod_one]
      rw [cfEuclidAux]
    | cons k2 ks2 =>
      have hpos' : ∀ c ∈ k2 :: ks2, 1 ≤ c := fun c hc => hpos c (by simp [hc])
      have hlast' : 2 ≤ (k2 :: ks2).getLastD 0 := by simpa [List.getLastD_cons] using hlast
      have hcanon' : IsCanonical (k2 :: ks2) := ⟨⟨List.cons_ne_nil _ _, hpos'⟩, hlast'⟩
      have hrec := ih hlast' (List.cons_ne_nil _ _) hpos'
      have hlt := wordMatN_pos_c_lt_a_of_canonical hcanon'
      have hqpos : 0 < (wordMatN (k2 :: ks2)).a := (wordMatN_pos_bounds hpos').1
      unfold cfEuclid at hrec ⊢
      rw [wordMatN]
      simp only [Mat2N.mul, Mat2N.M, one_mul, zero_mul, add_zero]
      rw [cfEuclidAux_step hqpos hlt]
      exact congrArg (k :: ·) hrec

/-- Converse bridge: Euclid's algorithm on `0 < y < x` produces a canonical word whose
`wordMatN` first column satisfies `.a * Nat.gcd x y = x` and `.c * Nat.gcd x y = y`
(hence first column `(x, y)` when `Nat.Coprime x y`). -/
theorem wordMatN_cfEuclidAux : ∀ y x : ℕ, 0 < y → y < x →
    IsCanonical (cfEuclidAux x y) ∧
    (wordMatN (cfEuclidAux x y)).a * Nat.gcd x y = x ∧
    (wordMatN (cfEuclidAux x y)).c * Nat.gcd x y = y := by
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro x hy hlt
    cases y with
    | zero => omega
    | succ y' =>
      rw [cfEuclidAux]
      set y := y' + 1
      have hq_ge1 : 1 ≤ x / y := Nat.div_pos (le_of_lt hlt) hy
      by_cases hrem : x % y = 0
      · rw [hrem, cfEuclidAux]
        have hdvd : y ∣ x := Nat.dvd_of_mod_eq_zero hrem
        have hq_ge2 : 2 ≤ x / y := by
          rcases hdvd with ⟨m, rfl⟩
          rw [Nat.mul_div_cancel_left m hy]
          nlinarith
        have hgcd : Nat.gcd x y = y := Nat.gcd_eq_right hdvd
        refine ⟨⟨⟨List.cons_ne_nil _ _, ?_⟩, ?_⟩, ?_, ?_⟩
        · intro c hc; simp only [List.mem_singleton] at hc; omega
        · simpa [getLastD_singleton_nat] using hq_ge2
        · simp only [wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one, mul_one, add_zero, hgcd]
          exact Nat.div_mul_cancel hdvd
        · simp [wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one, hgcd]
      · have hrem_pos : 0 < x % y := Nat.pos_of_ne_zero hrem
        have hrem_lt : x % y < y := Nat.mod_lt x hy
        obtain ⟨hcanon', ha', hc'⟩ := ih (x % y) hrem_lt y hrem_pos hrem_lt
        have hgcd_eq : Nat.gcd y (x % y) = Nat.gcd x y := by
          rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
        rw [hgcd_eq] at ha' hc'
        have hne' : cfEuclidAux y (x % y) ≠ [] := hcanon'.1.1
        refine ⟨⟨⟨List.cons_ne_nil _ _, ?_⟩, ?_⟩, ?_, ?_⟩
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hq_ge1
          · exact hcanon'.1.2 c hc'
        · cases hcf : cfEuclidAux y (x % y) with
          | nil => exact absurd hcf hne'
          | cons b bs =>
            have hlast' := hcanon'.2
            rw [hcf] at hlast'
            simpa [List.getLastD_cons] using hlast'
        · rw [wordMatN]
          simp only [Mat2N.mul, Mat2N.M, one_mul, zero_mul, add_zero]
          calc
            (x / y * (wordMatN (cfEuclidAux y (x % y))).a +
              (wordMatN (cfEuclidAux y (x % y))).c) * Nat.gcd x y
              = x / y * ((wordMatN (cfEuclidAux y (x % y))).a * Nat.gcd x y) +
                (wordMatN (cfEuclidAux y (x % y))).c * Nat.gcd x y := by ring
            _ = x / y * y + x % y := by rw [ha', hc']
            _ = x := by rw [mul_comm]; exact Nat.div_add_mod x y
        · rw [wordMatN]
          simp only [Mat2N.mul, Mat2N.M, one_mul, zero_mul, add_zero]
          exact ha'

/-- Exact properties of `cfEuclid a q` for any reduced fraction `0 < a < q`. -/
theorem wordMatN_cfEuclid {a q : ℕ} (ha : 0 < a) (hlt : a < q) (hcop : Nat.Coprime a q) :
    IsCanonical (cfEuclid a q) ∧
    (wordMatN (cfEuclid a q)).a = q ∧
    (wordMatN (cfEuclid a q)).c = a ∧
    cfVal (cfEuclid a q) = (a : ℚ) / (q : ℚ) := by
  obtain ⟨hcanon, hqa, hca⟩ := wordMatN_cfEuclidAux a q ha hlt
  have hgcd : Nat.gcd q a = 1 := by rw [Nat.gcd_comm]; exact hcop
  rw [hgcd, mul_one] at hqa hca
  unfold cfEuclid
  refine ⟨hcanon, hqa, hca, ?_⟩
  rw [cfVal_eq_wordMatN hcanon.1.2, hqa, hca]

/-! ## Section 5: Matrix Preservation of `normalizeZeros` and First-Column Preservation of `canonicalize` -/

theorem wordMatN_normalizeZerosAux (acc rest : List ℕ) :
    wordMatN (normalizeZerosAux acc rest) = wordMatN (acc.reverse ++ rest) := by
  induction rest generalizing acc with
  | nil => simp [normalizeZerosAux]
  | cons c rest ih =>
    cases acc with
    | nil =>
      simp [normalizeZerosAux, ih]
    | cons a1 acc1 =>
      cases a1 with
      | zero =>
        cases acc1 with
        | nil =>
          simp [normalizeZerosAux, ih]
        | cons x acc2 =>
          simp only [normalizeZerosAux]
          rw [ih ((x + c) :: acc2)]
          simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append,
            wordMatN_append]
          congr 1
          simp only [wordMatN, ← Mat2N.mul_assoc, Mat2N.M_zero_merge]
      | succ k =>
        simp only [normalizeZerosAux]
        rw [ih (c :: (k + 1) :: acc1)]
        simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

theorem wordMatN_normalizeZeros (w : List ℕ) :
    wordMatN (normalizeZeros w) = wordMatN w := by
  simpa [normalizeZeros] using wordMatN_normalizeZerosAux [] w

theorem normalizeZeros_of_pos {w : List ℕ} (hw : ∀ x ∈ w, 1 ≤ x) :
    normalizeZeros w = w := by
  have haux : ∀ acc rest : List ℕ,
      (∀ x ∈ acc, 1 ≤ x) → (∀ x ∈ rest, 1 ≤ x) →
      normalizeZerosAux acc rest = acc.reverse ++ rest := by
    intro acc rest
    induction rest generalizing acc with
    | nil => intro _ _; simp [normalizeZerosAux]
    | cons c rest ih =>
      intro hacc hrest
      have hc : 1 ≤ c := hrest c (by simp)
      have hrest' : ∀ x ∈ rest, 1 ≤ x := fun x hx => hrest x (by simp [hx])
      cases acc with
      | nil =>
        simpa [normalizeZerosAux] using
          ih [c] (fun x hx => by simp only [List.mem_singleton] at hx; rw [hx]; exact hc) hrest'
      | cons a1 acc1 =>
        have ha1 : 1 ≤ a1 := hacc a1 (by simp)
        cases a1 with
        | zero => omega
        | succ k =>
          simp only [normalizeZerosAux]
          rw [ih (c :: (k + 1) :: acc1)]
          · simp
          · intro x hx
            rcases List.mem_cons.mp hx with hxc | hx'
            · rw [hxc]; exact hc
            · exact hacc x hx'
          · exact hrest'
  exact haux [] w (by simp) hw

theorem wordFirstCol_mergeTrailingOnesRev : ∀ xs : List ℕ,
    wordFirstCol (mergeTrailingOnesRev xs).reverse = wordFirstCol xs.reverse := by
  intro xs
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    match xs with
    | [] => simp [mergeTrailingOnesRev]
    | [a] =>
      cases a with
      | zero => simp [mergeTrailingOnesRev]
      | succ k => cases k <;> simp [mergeTrailingOnesRev]
    | 1 :: x :: rest =>
      rw [mergeTrailingOnesRev]
      have hlt : ((x + 1) :: rest).length < n := by simp [← hn]
      rw [ih ((x + 1) :: rest).length hlt ((x + 1) :: rest) rfl]
      simp only [wordFirstCol_eq_wordMatN, List.reverse_cons, List.append_assoc,
        List.cons_append, List.nil_append, wordMatN_append]
      have hcol : ∀ Y : Mat2N,
          ((Mat2N.mul Y (wordMatN [x + 1])).a, (Mat2N.mul Y (wordMatN [x + 1])).c) =
          ((Mat2N.mul Y (wordMatN [x, 1])).a, (Mat2N.mul Y (wordMatN [x, 1])).c) := by
        intro Y; cases Y
        simp only [wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one, Prod.mk.injEq]
        refine ⟨by ring, by ring⟩
      exact hcol (wordMatN rest.reverse)
    | 0 :: x :: rest => simp [mergeTrailingOnesRev]
    | (k + 2) :: x :: rest => simp [mergeTrailingOnesRev]

theorem wordFirstCol_canonicalize (w : List ℕ) :
    wordFirstCol (canonicalize w) = wordFirstCol w := by
  unfold canonicalize
  rw [wordFirstCol_mergeTrailingOnesRev, List.reverse_reverse,
    wordFirstCol_eq_wordMatN, wordFirstCol_eq_wordMatN, wordMatN_normalizeZeros]

theorem wordMatN_firstCol_canonicalize (w : List ℕ) :
    (wordMatN (canonicalize w)).a = (wordMatN w).a ∧
    (wordMatN (canonicalize w)).c = (wordMatN w).c := by
  have h := wordFirstCol_canonicalize w
  rw [wordFirstCol_eq_wordMatN, wordFirstCol_eq_wordMatN, Prod.mk.injEq] at h
  exact h

theorem canonicalize_of_isCanonical {w : List ℕ} (hw : IsCanonical w) :
    canonicalize w = w := by
  have hnz : normalizeZeros w = w := normalizeZeros_of_pos hw.1.2
  unfold canonicalize
  rw [hnz]
  cases hrev : w.reverse with
  | nil =>
    have := List.reverse_eq_nil_iff.mp hrev
    exact absurd this hw.1.1
  | cons last revInit =>
    have hlast_eq : w.getLastD 0 = last := by
      have hw_eq : w = revInit.reverse ++ [last] := by
        simpa [hrev] using (List.reverse_reverse w).symm
      rw [hw_eq, getLastD_append_singleton]
    have hlast : 2 ≤ last := by rw [← hlast_eq]; exact hw.2
    have hmerge : mergeTrailingOnesRev (last :: revInit) = last :: revInit := by
      cases last with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ m2 => simp [mergeTrailingOnesRev]
    rw [hmerge, ← hrev, List.reverse_reverse]

/-- Every positive word `w` with `wordMatN w` having first column `(q, a)` and `a < q`
(positivity `0 < a` and `Nat.Coprime a q` follow from `IsPosWord w`) is either `cfEuclid a q`
or `otherExpansion (cfEuclid a q)`. -/
theorem posWord_eq_canonical_or_other {w : List ℕ} {a q : ℕ}
    (hw : IsPosWord w) (hq : (wordMatN w).a = q) (ha : (wordMatN w).c = a) (hlt : a < q) :
    w = cfEuclid a q ∨ w = otherExpansion (cfEuclid a q) := by
  cases hrev : w.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hw.1
  | cons last revInit =>
    have hw_eq : w = revInit.reverse ++ [last] := by
      simpa [hrev] using (List.reverse_reverse w).symm
    have hlast_pos : 1 ≤ last := hw.2 last (by rw [hw_eq]; simp)
    have hlastD : w.getLastD 0 = last := by
      rw [hw_eq, getLastD_append_singleton]
    by_cases hge2 : 2 ≤ last
    · left
      have hcanon : IsCanonical w := ⟨hw, by rw [hlastD]; exact hge2⟩
      have hcf := (cfEuclid_of_canonical hcanon).2.2.2.1
      rw [hq, ha] at hcf
      exact hcf.symm
    · have hlast1 : last = 1 := by omega
      subst hlast1
      cases revInit with
      | nil =>
        rw [hw_eq] at hq ha
        simp [wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one] at hq ha
        omega
      | cons pen revRest =>
        right
        have hpen_pos : 1 ≤ pen := hw.2 pen (by rw [hw_eq]; simp)
        let w' := revRest.reverse ++ [pen + 1]
        have hw'_pos : IsPosWord w' := by
          refine ⟨by simp [w'], fun c hc => ?_⟩
          simp only [w', List.mem_append, List.mem_reverse, List.mem_singleton] at hc
          rcases hc with hc | rfl
          · exact hw.2 c (by rw [hw_eq]; simp [hc])
          · omega
        have hw'_canon : IsCanonical w' := by
          refine ⟨hw'_pos, ?_⟩
          simp only [w', getLastD_append_singleton]
          omega
        have hcol_eq : wordFirstCol w' = wordFirstCol w := by
          simp only [w', hw_eq, wordFirstCol_eq_wordMatN, List.reverse_cons, List.append_assoc,
            List.cons_append, List.nil_append, wordMatN_append]
          cases wordMatN revRest.reverse
          simp only [wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one, Prod.mk.injEq]
          refine ⟨by ring, by ring⟩
        rw [wordFirstCol_eq_wordMatN, wordFirstCol_eq_wordMatN, Prod.mk.injEq] at hcol_eq
        have hcf := (cfEuclid_of_canonical hw'_canon).2.2.2.1
        rw [hcol_eq.1, hcol_eq.2, hq, ha] at hcf
        rw [hcf]
        simp only [otherExpansion, w', List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.reverse_reverse, Nat.add_sub_cancel]
        rw [hw_eq]
        simp

/-- Canonicalizing any positive word `w` with `(wordMatN w).a ≥ 2` yields a canonical word
equal to `cfEuclid (wordMatN w).c (wordMatN w).a`. -/
theorem canonicalize_eq_cfEuclid {w : List ℕ} (hw : IsPosWord w)
    (hq : 2 ≤ (wordMatN w).a) :
    IsCanonical (canonicalize w) ∧
    canonicalize w = cfEuclid (wordMatN w).c (wordMatN w).a := by
  have hlt : (wordMatN w).c < (wordMatN w).a := wordMatN_pos_c_lt_a_of_a_ge_two hw hq
  rcases posWord_eq_canonical_or_other hw rfl rfl hlt with h1 | h2
  · have hcanon : IsCanonical w := by
      have ha_pos := wordMatN_pos_c_pos hw
      have hcop := coprime_wordMatN_firstCol w
      rw [h1]
      exact (wordMatN_cfEuclid ha_pos hlt hcop).1
    rw [canonicalize_of_isCanonical hcanon]
    exact ⟨hcanon, h1⟩
  · have ha_pos := wordMatN_pos_c_pos hw
    have hcop := coprime_wordMatN_firstCol w
    have hcf_canon := (wordMatN_cfEuclid ha_pos hlt hcop).1
    set u := cfEuclid (wordMatN w).c (wordMatN w).a
    have hnz : normalizeZeros w = w := normalizeZeros_of_pos hw.2
    have hcan_eq : canonicalize w = u := by
      unfold canonicalize
      rw [hnz, h2]
      cases hrev : u.reverse with
      | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hcf_canon.1.1
      | cons last revInit =>
        have hu_eq : u = revInit.reverse ++ [last] := by
          simpa [hrev] using (List.reverse_reverse u).symm
        have hlast : 2 ≤ last := by
          have := hcf_canon.2
          rw [hu_eq, getLastD_append_singleton] at this
          exact this
        simp only [otherExpansion, hrev, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.reverse_reverse]
        rw [mergeTrailingOnesRev]
        have hsub : last - 1 + 1 = last := by omega
        rw [hsub]
        have hmerge : mergeTrailingOnesRev (last :: revInit) = last :: revInit := by
          cases last with
          | zero => omega
          | succ m =>
            cases m with
            | zero => omega
            | succ m2 => simp [mergeTrailingOnesRev]
        rw [hmerge, ← hrev, List.reverse_reverse]
    rw [hcan_eq]
    exact ⟨hcf_canon, rfl⟩

/-! ## Section 6: Convergent Denominators Lemma -/

theorem convergentDenomsAux_eq_map_prefix (qPrev qCurr : ℕ) (w : List ℕ) :
    ∀ u v : List ℕ, w = u ++ v → u ≠ [] →
      qPrev = (wordMatN []).b → qCurr = (wordMatN []).a →
      (wordMatN u).a ∈ convergentDenoms w := by
  intro u v hwu hune _ _
  have hgen : ∀ (p u v : List ℕ), u ≠ [] →
      (wordMatN (p ++ u)).a ∈
        convergentDenomsAux (wordMatN p).b (wordMatN p).a (u ++ v) := by
    intro p u
    induction u generalizing p with
    | nil => intro _ h; exact absurd rfl h
    | cons c cs ih =>
      intro v _
      simp only [List.cons_append, convergentDenomsAux]
      have hstep_a : (wordMatN (p ++ [c])).a = c * (wordMatN p).a + (wordMatN p).b := by
        rw [wordMatN_append]
        simp only [wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one]
        ring
      have hstep_b : (wordMatN (p ++ [c])).b = (wordMatN p).a := by
        rw [wordMatN_append]
        simp [wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one]
      cases cs with
      | nil =>
        simp [hstep_a]
      | cons c2 cs2 =>
        have hrec := ih (p ++ [c]) v (List.cons_ne_nil _ _)
        rw [hstep_a, hstep_b] at hrec
        exact List.mem_cons_of_mem _ (by simpa [List.append_assoc] using hrec)
  rw [hwu]
  simpa [convergentDenoms, wordMatN, Mat2N.one] using hgen [] u v hune

end ZarembaPowersOf7
