/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import ZarembaPowersOf7.Defs

import Mathlib.Tactic

/-!
# Lemma 3: Classical Folding, Twisted-Fold Characterization, and Odd-Fold Obstruction

Formalizes Lemma 3 (`lem:folding`) of *Zaremba's Conjecture at Bound 5 for Powers of 7 through
Odd Part 41 and Exponent 43* (Tyler B. Hughes):

1. **Classical `z`-fold (Mendès France, Lemma 3(1))**: explicit zero-merged forms of `foldWord w z`,
   matrix identity `(wordMatN (foldWord w z)).toZ = W * ⟨z, -1, 1, 0⟩ * W.transpose`, exact
   value `[0; F_z(w)] = a/q + (-1)^r / (z q^2)` in lowest terms with denominator `z q^2`, and
   exact maximum partial quotient formula when `a_r ≥ 2`.
2. **Twisted-fold characterization (Lemma 3(2))**: exact if-and-only-if characterization of
   positive extensions `w ++ u` with exact reduced denominator `z q^2` and exact reduced
   numerator `A` (`z ≥ 2`) in terms of `A = a z q - t e` with `1 ≤ t < z / (1 + r_rev)` and
   `Nat.Coprime t (z * q)`, together with the natural-number division formula
   `u₁ = ⌊(z q - t q') / (t q)⌋ = ⌊z/t - r_rev⌋`.
3. **Unimodular and bound-5 odd-fold obstruction for `z = 7^j`** (`j ≥ 1`):
   - `t = 1` forces `u₁ = 7^j - 1 ≥ 6`;
   - bound 5 (`u₁ ≤ 5`) forces `t > 7^(j - 1)` (hence `t ≥ 2`);
   - no classical `z`-fold (and in particular no composition whose final step is a classical
     `z`-fold) reaches any odd power `7^n` with canonical bound `≤ 5`.
-/

@[expose] public section

namespace ZarembaPowersOf7

/-! ## Section 1: Explicit Zero-Merged Forms of `foldWord` -/

theorem normalizeZerosAux_of_pos_append {acc u v : List ℕ}
    (hacc : ∀ h t, acc = h :: t → 1 ≤ h)
    (hu : ∀ x ∈ u, 1 ≤ x) :
    normalizeZerosAux acc (u ++ v) = normalizeZerosAux (u.reverse ++ acc) v := by
  induction u generalizing acc with
  | nil => simp
  | cons c cs ih =>
    have hc : 1 ≤ c := hu c (by simp)
    have hcs : ∀ x ∈ cs, 1 ≤ x := fun x hx => hu x (by simp [hx])
    have hstep : normalizeZerosAux acc (c :: (cs ++ v)) =
        normalizeZerosAux (c :: acc) (cs ++ v) := by
      cases acc with
      | nil => rfl
      | cons a1 acc1 =>
        have ha1 : 1 ≤ a1 := hacc a1 acc1 rfl
        cases a1 with
        | zero => omega
        | succ k => rfl
    simp only [List.cons_append, List.reverse_cons, List.append_assoc]
    rw [hstep]
    exact ih (fun h t ht => by injection ht with h1 _; subst h1; exact hc) hcs

theorem normalizeZerosAux_of_pos {acc rest : List ℕ}
    (hacc : ∀ h t, acc = h :: t → 1 ≤ h)
    (hrest : ∀ x ∈ rest, 1 ≤ x) :
    normalizeZerosAux acc rest = acc.reverse ++ rest := by
  have h := normalizeZerosAux_of_pos_append (v := []) hacc hrest
  simpa [normalizeZerosAux] using h

theorem foldWord_eq_of_ge_two {init : List ℕ} {last z : ℕ}
    (hinit : ∀ x ∈ init, 1 ≤ x) (hlast : 2 ≤ last) (hz : 2 ≤ z) :
    foldWord (init ++ [last]) z =
      init ++ [last, z - 1, 1, last - 1] ++ init.reverse := by
  unfold foldWord
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
  unfold normalizeZeros
  have h1 : init ++ [last] ++ [z - 1, 1, last - 1] ++ init.reverse =
      (init ++ [last, z - 1, 1, last - 1] ++ init.reverse) := by simp [List.append_assoc]
  rw [h1]
  have hall : ∀ x ∈ init ++ [last, z - 1, 1, last - 1] ++ init.reverse, 1 ≤ x := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil, or_false] at hx
    rcases hx with (hx | rfl | rfl | rfl | rfl) | hx
    · exact hinit x hx
    · omega
    · omega
    · omega
    · omega
    · exact hinit x hx
  simpa using normalizeZerosAux_of_pos (acc := []) (by simp) hall

theorem foldWord_eq_of_z_one_ge_two {init : List ℕ} {last : ℕ}
    (hinit : ∀ x ∈ init, 1 ≤ x) (hlast : 2 ≤ last) :
    foldWord (init ++ [last]) 1 =
      init ++ [last + 1, last - 1] ++ init.reverse := by
  unfold foldWord
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
  unfold normalizeZeros
  have h1 : init ++ [last] ++ [1 - 1, 1, last - 1] ++ init.reverse =
      init ++ ([last, 0, 1, last - 1] ++ init.reverse) := by simp [List.append_assoc]
  rw [h1, normalizeZerosAux_of_pos_append (by simp) hinit]
  have hlast_pos : 1 ≤ last := by omega
  have hlast1_pos : 1 ≤ last - 1 := by omega
  have hstep1 : normalizeZerosAux init.reverse (last :: 0 :: 1 :: (last - 1) :: init.reverse) =
      normalizeZerosAux (last :: init.reverse) (0 :: 1 :: (last - 1) :: init.reverse) := by
    cases hrev : init.reverse with
    | nil => rfl
    | cons a1 acc1 =>
      have ha1 : 1 ≤ a1 := hinit a1 (List.mem_reverse.mp (by rw [hrev]; simp))
      cases a1 with
      | zero => omega
      | succ k => rfl
  have hstep2 : normalizeZerosAux (last :: init.reverse) (0 :: 1 :: (last - 1) :: init.reverse) =
      normalizeZerosAux (0 :: last :: init.reverse) (1 :: (last - 1) :: init.reverse) := by
    cases last with
    | zero => omega
    | succ k => rfl
  have hstep3 : normalizeZerosAux (0 :: last :: init.reverse) (1 :: (last - 1) :: init.reverse) =
      normalizeZerosAux ((last + 1) :: init.reverse) ((last - 1) :: init.reverse) := rfl
  have hstep4 : normalizeZerosAux ((last + 1) :: init.reverse) ((last - 1) :: init.reverse) =
      ((last + 1) :: init.reverse).reverse ++ ((last - 1) :: init.reverse) := by
    apply normalizeZerosAux_of_pos
    · intro h t ht; injection ht with h1 _; subst h1; omega
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hlast1_pos
      · exact hinit x (List.mem_reverse.mp hx')
  simp only [List.cons_append, List.append_nil, List.nil_append] at *
  rw [hstep1, hstep2, hstep3, hstep4]
  simp [List.append_assoc]

theorem foldWord_eq_of_ge_two_last_one {init2 : List ℕ} {pen z : ℕ}
    (hinit2 : ∀ x ∈ init2, 1 ≤ x) (hpen : 1 ≤ pen) (hz : 2 ≤ z) :
    foldWord (init2 ++ [pen, 1]) z =
      init2 ++ [pen, 1, z - 1, 1 + pen] ++ init2.reverse := by
  have heq : init2 ++ [pen, 1] = (init2 ++ [pen]) ++ [1] := by simp [List.append_assoc]
  rw [heq]
  unfold foldWord
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
  unfold normalizeZeros
  have hinit_pos : ∀ x ∈ init2 ++ [pen, 1, z - 1, 1], 1 ≤ x := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl | rfl | rfl
    · exact hinit2 x hx
    · exact hpen
    · omega
    · omega
    · omega
  have h1 : (init2 ++ [pen]) ++ [1] ++ [z - 1, 1, 1 - 1] ++ (pen :: init2.reverse) =
      (init2 ++ [pen, 1, z - 1, 1]) ++ (0 :: pen :: init2.reverse) := by
    simp [List.append_assoc]
  rw [h1, normalizeZerosAux_of_pos_append (by simp) hinit_pos]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.append_nil]
  have hstep1 : normalizeZerosAux (1 :: (z - 1) :: 1 :: pen :: init2.reverse)
      (0 :: pen :: init2.reverse) =
      normalizeZerosAux (0 :: 1 :: (z - 1) :: 1 :: pen :: init2.reverse)
        (pen :: init2.reverse) := rfl
  have hstep2 : normalizeZerosAux (0 :: 1 :: (z - 1) :: 1 :: pen :: init2.reverse)
      (pen :: init2.reverse) =
      normalizeZerosAux ((1 + pen) :: (z - 1) :: 1 :: pen :: init2.reverse)
        init2.reverse := rfl
  rw [hstep1, hstep2]
  rw [normalizeZerosAux_of_pos]
  · simp [List.append_assoc]
  · intro h t ht; injection ht with h1 _; subst h1; omega
  · intro x hx; exact hinit2 x (List.mem_reverse.mp hx)

theorem foldWord_eq_of_z_one_last_one {init2 : List ℕ} {pen : ℕ}
    (hinit2 : ∀ x ∈ init2, 1 ≤ x) (hpen : 1 ≤ pen) :
    foldWord (init2 ++ [pen, 1]) 1 =
      init2 ++ [pen, 2 + pen] ++ init2.reverse := by
  have heq : init2 ++ [pen, 1] = (init2 ++ [pen]) ++ [1] := by simp [List.append_assoc]
  rw [heq]
  unfold foldWord
  simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
  unfold normalizeZeros
  have hinit_pos : ∀ x ∈ init2 ++ [pen, 1], 1 ≤ x := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hinit2 x hx
    · exact hpen
    · omega
  have h1 : (init2 ++ [pen]) ++ [1] ++ [1 - 1, 1, 1 - 1] ++ (pen :: init2.reverse) =
      (init2 ++ [pen, 1]) ++ (0 :: 1 :: 0 :: pen :: init2.reverse) := by
    simp [List.append_assoc]
  rw [h1, normalizeZerosAux_of_pos_append (by simp) hinit_pos]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.append_nil]
  have hstep : normalizeZerosAux (1 :: pen :: init2.reverse) (0 :: 1 :: 0 :: pen :: init2.reverse) =
      normalizeZerosAux ((2 + pen) :: pen :: init2.reverse) init2.reverse := rfl
  rw [hstep, normalizeZerosAux_of_pos]
  · simp [List.append_assoc]
  · intro h t ht; injection ht with h1 _; subst h1; omega
  · intro x hx; exact hinit2 x (List.mem_reverse.mp hx)

/-! ## Section 2: Matrix Identity and Lemma 3(1) (Classical Mendès France `z`-fold) -/

/-- Exact matrix identity for the classical `z`-fold `F_z(w)`. -/
theorem wordMatZ_foldWord {w : List ℕ} {z : ℕ} (hw : IsPosWord w) (hz : 1 ≤ z) :
    (wordMatN (foldWord w z)).toZ =
      Mat2Z.mul (Mat2Z.mul (wordMatN w).toZ ⟨(z : ℤ), -1, 1, 0⟩) (wordMatN w).toZ.transpose := by
  cases hrev : w.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hw.1
  | cons last revInit =>
    have hw_eq : w = revInit.reverse ++ [last] := by
      simpa [hrev] using (List.reverse_reverse w).symm
    have hlast : 1 ≤ last := hw.2 last (by rw [hw_eq]; simp)
    have hfold_mat : wordMatN (foldWord w z) =
        wordMatN (w ++ [z - 1, 1, last - 1] ++ revInit) := by
      unfold foldWord
      rw [hrev, wordMatN_normalizeZeros]
    rw [hfold_mat]
    simp only [wordMatN_append, Mat2N.toZ_mul]
    rw [Mat2Z.mul_assoc, Mat2Z.mul_assoc]
    congr 1
    -- Show (wordMatN [z - 1, 1, last - 1]).toZ * (wordMatN revInit).toZ = ⟨z, -1, 1, 0⟩ * W^T
    have hW_eq : (wordMatN w).toZ =
        Mat2Z.mul (wordMatN revInit.reverse).toZ (Mat2Z.M (last : ℤ)) := by
      rw [hw_eq, wordMatN_append, Mat2N.toZ_mul]
      simp [wordMatN, Mat2N.mul_one, Mat2N.toZ_M]
    have hWT : (wordMatN w).toZ.transpose =
        Mat2Z.mul (Mat2Z.M (last : ℤ)) (wordMatN revInit).toZ := by
      rw [hW_eq, Mat2Z.transpose_mul, Mat2Z.transpose_M, ← Mat2N.toZ_transpose, ← wordMatN_reverse,
        List.reverse_reverse]
    rw [hWT, ← Mat2Z.mul_assoc]
    congr 1
    have hmid : (wordMatN [z - 1, 1, last - 1]).toZ =
        Mat2Z.mul (Mat2Z.mul (Mat2Z.M ((z : ℤ) - 1)) (Mat2Z.M 1)) (Mat2Z.M ((last : ℤ) - 1)) := by
      simp only [wordMatN, Mat2N.mul_one, Mat2N.toZ_mul, Mat2N.toZ_M]
      rw [← Mat2Z.mul_assoc]
      have hz' : ((z - 1 : ℕ) : ℤ) = (z : ℤ) - 1 := by omega
      have hl' : ((last - 1 : ℕ) : ℤ) = (last : ℤ) - 1 := by omega
      rw [hz', hl', Nat.cast_one]
    rw [hmid]
    simp only [Mat2Z.mul, Mat2Z.M, Mat2Z.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Lemma 3(1) (Classical Mendès France `z`-fold)**: for any positive expansion `w` (`IsPosWord w`)
with first column `(q, a)` (`q ≥ 2`, from which `0 < a < q` and `Nat.Coprime a q` follow) and any
`z ≥ 1`, `foldWord w z` is a positive word with denominator `z q²`, numerator `z a q + (-1)^|w|`
(coprime to `z q²` and in `(0, z q²)`), and exact rational value `a / q + (-1)^|w| / (z q²)`. -/
theorem lemma3_classical_fold {w : List ℕ} {a q z : ℕ}
    (hw : IsPosWord w) (hq : (wordMatN w).a = q) (ha : (wordMatN w).c = a)
    (hq2 : 2 ≤ q) (hz : 1 ≤ z) :
    IsPosWord (foldWord w z) ∧
    (wordMatN (foldWord w z)).a = z * q ^ 2 ∧
    ((wordMatN (foldWord w z)).c : ℤ) = (z : ℤ) * a * q + (-1 : ℤ) ^ w.length ∧
    0 < (wordMatN (foldWord w z)).c ∧
    (wordMatN (foldWord w z)).c < z * q ^ 2 ∧
    Nat.Coprime (wordMatN (foldWord w z)).c (z * q ^ 2) ∧
    cfVal (foldWord w z) = (a : ℚ) / (q : ℚ) + (-1 : ℚ) ^ w.length / ((z : ℚ) * (q : ℚ) ^ 2) := by
  have hpos_fold : IsPosWord (foldWord w z) := by
    cases hrev : w.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hw.1
    | cons last revInit =>
      have hw_eq : w = revInit.reverse ++ [last] := by
        simpa [hrev] using (List.reverse_reverse w).symm
      have hinit_pos : ∀ x ∈ revInit.reverse, 1 ≤ x :=
        fun x hx => hw.2 x (by rw [hw_eq]; simp [hx])
      have hlast_pos : 1 ≤ last := hw.2 last (by rw [hw_eq]; simp)
      by_cases hlast2 : 2 ≤ last
      · by_cases hz2 : 2 ≤ z
        · rw [hw_eq, foldWord_eq_of_ge_two hinit_pos hlast2 hz2]
          refine ⟨by simp, fun x hx => ?_⟩
          simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil,
            or_false] at hx
          rcases hx with (hx | rfl | rfl | rfl | rfl) | hx
          · exact hinit_pos x (List.mem_reverse.mpr hx)
          · omega
          · omega
          · omega
          · omega
          · exact hinit_pos x (List.mem_reverse.mpr hx)
        · have hz1 : z = 1 := by omega
          subst hz1
          rw [hw_eq, foldWord_eq_of_z_one_ge_two hinit_pos hlast2]
          refine ⟨by simp, fun x hx => ?_⟩
          simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil,
            or_false] at hx
          rcases hx with (hx | rfl | rfl) | hx
          · exact hinit_pos x (List.mem_reverse.mpr hx)
          · omega
          · omega
          · exact hinit_pos x (List.mem_reverse.mpr hx)
      · have hlast1 : last = 1 := by omega
        subst hlast1
        cases revInit with
        | nil =>
          rw [hw_eq] at hq
          simp [wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one] at hq
          omega
        | cons pen revRest =>
          have hw_eq2 : w = revRest.reverse ++ [pen, 1] := by
            rw [hw_eq]; simp [List.append_assoc]
          have hinit2_pos : ∀ x ∈ revRest.reverse, 1 ≤ x :=
            fun x hx => hw.2 x (by rw [hw_eq2]; simp [hx])
          have hpen_pos : 1 ≤ pen := hw.2 pen (by rw [hw_eq2]; simp)
          by_cases hz2 : 2 ≤ z
          · rw [hw_eq2, foldWord_eq_of_ge_two_last_one hinit2_pos hpen_pos hz2]
            refine ⟨by simp, fun x hx => ?_⟩
            simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil,
              or_false] at hx
            rcases hx with (hx | rfl | rfl | rfl | rfl) | hx
            · exact hinit2_pos x (List.mem_reverse.mpr hx)
            · exact hpen_pos
            · omega
            · omega
            · omega
            · exact hinit2_pos x (List.mem_reverse.mpr hx)
          · have hz1 : z = 1 := by omega
            subst hz1
            rw [hw_eq2, foldWord_eq_of_z_one_last_one hinit2_pos hpen_pos]
            refine ⟨by simp, fun x hx => ?_⟩
            simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil,
              or_false] at hx
            rcases hx with (hx | rfl | rfl) | hx
            · exact hinit2_pos x (List.mem_reverse.mpr hx)
            · exact hpen_pos
            · omega
            · exact hinit2_pos x (List.mem_reverse.mpr hx)
  have hmat := wordMatZ_foldWord hw hz
  have hdet := det_wordMatN w
  have ha_fold_Z : ((wordMatN (foldWord w z)).a : ℤ) = (z : ℤ) * (q : ℤ) ^ 2 := by
    have h := congrArg Mat2Z.a hmat
    simp only [Mat2N.toZ, Mat2Z.mul, Mat2Z.transpose, hq] at h
    linarith
  have ha_fold : (wordMatN (foldWord w z)).a = z * q ^ 2 := by
    exact_mod_cast ha_fold_Z
  have hc_fold_Z : ((wordMatN (foldWord w z)).c : ℤ) =
      (z : ℤ) * (a : ℤ) * (q : ℤ) + (-1 : ℤ) ^ w.length := by
    have h := congrArg Mat2Z.c hmat
    simp only [Mat2N.toZ, Mat2Z.mul, Mat2Z.transpose, hq, ha] at h
    rw [hq, ha] at hdet
    nlinarith
  have ha_pos : 1 ≤ a := by rw [← ha]; exact wordMatN_pos_c_pos hw
  have ha_lt : a < q := by rw [← ha, ← hq]; exact wordMatN_pos_c_lt_a_of_a_ge_two hw (by omega)
  have hcop : Nat.Coprime (wordMatN (foldWord w z)).c (z * q ^ 2) := by
    rw [← ha_fold]; exact coprime_wordMatN_firstCol (foldWord w z)
  have hc_pos : 0 < (wordMatN (foldWord w z)).c := wordMatN_pos_c_pos hpos_fold
  have hc_lt : (wordMatN (foldWord w z)).c < z * q ^ 2 := by
    rw [← ha_fold]
    exact wordMatN_pos_c_lt_a_of_a_ge_two hpos_fold (by rw [ha_fold]; nlinarith)
  have hval : cfVal (foldWord w z) =
      (a : ℚ) / (q : ℚ) + (-1 : ℚ) ^ w.length / ((z : ℚ) * (q : ℚ) ^ 2) := by
    rw [cfVal_eq_wordMatN hpos_fold.2, ha_fold]
    have hq_ne : (q : ℚ) ≠ 0 := by positivity
    have hz_ne : (z : ℚ) ≠ 0 := by positivity
    have hc_Q : ((wordMatN (foldWord w z)).c : ℚ) =
        (z : ℚ) * (a : ℚ) * (q : ℚ) + (-1 : ℚ) ^ w.length := by
      exact_mod_cast hc_fold_Z
    rw [hc_Q]
    push_cast
    field_simp
  exact ⟨hpos_fold, ha_fold, hc_fold_Z, hc_pos, hc_lt, hcop, hval⟩

/-- Exact maximum partial quotient formula in Lemma 3(1) when `a_r ≥ 2`. -/
theorem lemma3_classical_fold_max {init : List ℕ} {last z : ℕ}
    (hinit : ∀ x ∈ init, 1 ≤ x) (hlast : 2 ≤ last) (_hz : 1 ≤ z) :
    (2 ≤ z → maxList (foldWord (init ++ [last]) z) = max (maxList (init ++ [last])) (z - 1)) ∧
    (z = 1 → maxList (foldWord (init ++ [last]) 1) = max (maxList init) (last + 1)) := by
  constructor
  · intro hz2
    rw [foldWord_eq_of_ge_two hinit hlast hz2]
    simp only [maxList_append, maxList_reverse, maxList]
    omega
  · intro _
    rw [foldWord_eq_of_z_one_ge_two hinit hlast]
    simp only [maxList_append, maxList_reverse, maxList]
    omega

/-! ## Section 3: Lemma 3(2) — Twisted-Fold Characterization & `z = 7^j` Obstruction -/

/-- **Lemma 3(2) (Twisted-fold characterization)**: for `z ≥ 2` and a positive expansion `w` with
exact reduced denominator `q = (wordMatN w).a ≥ 2` and reduced numerator `a = (wordMatN w).c`,
setting `q' = (wordMatN w).b`, `p' = (wordMatN w).d`, and `e = a q' - p' q = (-1)^{|w|-1}`, there
exists a positive extension `w ++ u` (`IsPosWord u`) whose exact reduced denominator is
`(wordMatN (w ++ u)).a = z q²` and exact reduced numerator is `(wordMatN (w ++ u)).c = A`
(hence necessarily `Nat.Coprime A (z q²)`, not merely an unreduced rational equal to `A / (z q²)`)
if and only if `A = a z q - t e` for some integer `t` with `1 ≤ t`, `t (q + q') < z q` (i.e.
`t < z / (1 + q'/q)`), and `Nat.Coprime t (z q)`. (The companion theorem `lemma3_twisted_fold_tail`
gives the first column `(z q - t q', t q)` and leading entry
`u₁ = ⌊(z q - t q') / (t q)⌋ = ⌊z/t - q'/q⌋` (natural-number quotient `(z * q - t * q') / (t * q)`)
of any such tail `u`.) -/
theorem lemma3_twisted_fold_iff {w : List ℕ} {a q z A : ℕ}
    (hw : IsPosWord w) (hq : (wordMatN w).a = q) (ha : (wordMatN w).c = a)
    (hq2 : 2 ≤ q) (_hz : 2 ≤ z) :
    (∃ u : List ℕ, IsPosWord u ∧
      (wordMatN (w ++ u)).a = z * q ^ 2 ∧
      (wordMatN (w ++ u)).c = A) ↔
    (∃ t : ℕ, 1 ≤ t ∧
      t * (q + (wordMatN w).b) < z * q ∧
      Nat.Coprime t (z * q) ∧
      (A : ℤ) = (a : ℤ) * z * q - (t : ℤ) * ((a : ℤ) * (wordMatN w).b - (wordMatN w).d * q)) := by
  set q' := (wordMatN w).b
  set p' := (wordMatN w).d
  set e : ℤ := (a : ℤ) * q' - (p' : ℤ) * q
  have hdet : (q : ℤ) * p' - (q' : ℤ) * a = (-1 : ℤ) ^ w.length := by
    have := det_wordMatN w; rwa [hq, ha] at this
  have he_eq : e = -((-1 : ℤ) ^ w.length) := by simp only [e]; linarith
  have he_sq : e * e = 1 := by
    rw [he_eq]; simp [← mul_pow]
  have hq'_bds : 1 ≤ q' ∧ q' < q := by
    have := wordMatN_pos_b_bounds hw (by rw [hq]; exact hq2)
    rwa [hq] at this
  have hcop_qq' : Nat.Coprime q' q := by
    have := coprime_wordMatN_topRow w; rwa [hq] at this
  constructor
  · rintro ⟨u, hu, hQa, hAc⟩
    set x := (wordMatN u).a
    set y := (wordMatN u).c
    have hmul_a : q * x + q' * y = z * q ^ 2 := by
      rw [wordMatN_append] at hQa
      simpa [Mat2N.mul, hq] using hQa
    have hmul_c : a * x + p' * y = A := by
      rw [wordMatN_append] at hAc
      simpa [Mat2N.mul, ha] using hAc
    have hy_pos : 1 ≤ y := wordMatN_pos_c_pos hu
    have hlin : (q : ℤ) * (A : ℤ) - (a : ℤ) * (z : ℤ) * (q : ℤ) ^ 2 = -e * (y : ℤ) := by
      have h1 : (q : ℤ) * x + (q' : ℤ) * y = (z : ℤ) * (q : ℤ) ^ 2 := by exact_mod_cast hmul_a
      have h2 : (a : ℤ) * x + (p' : ℤ) * y = (A : ℤ) := by exact_mod_cast hmul_c
      calc (q : ℤ) * (A : ℤ) - (a : ℤ) * (z : ℤ) * (q : ℤ) ^ 2
          = (q : ℤ) * ((a : ℤ) * x + (p' : ℤ) * y) - (a : ℤ) * ((q : ℤ) * x + (q' : ℤ) * y) := by
            rw [h1, h2]; ring
        _ = -e * (y : ℤ) := by simp only [e]; ring
    have hy_eq_Z : (y : ℤ) = (q : ℤ) * (e * ((a : ℤ) * z * q - (A : ℤ))) := by
      have hmul := congrArg (fun v => e * v) hlin
      have h1 : e * (-e * (y : ℤ)) = -(y : ℤ) := by
        calc e * (-e * (y : ℤ)) = -(e * e) * (y : ℤ) := by ring
          _ = -(y : ℤ) := by rw [he_sq]; ring
      rw [h1] at hmul
      linarith
    set tZ : ℤ := e * ((a : ℤ) * z * q - (A : ℤ))
    have htZ_pos : 1 ≤ tZ := by
      by_contra hle
      have hnonpos : tZ ≤ 0 := by omega
      have : (y : ℤ) ≤ 0 := by
        rw [hy_eq_Z]
        exact mul_nonpos_of_nonneg_of_nonpos (by omega) hnonpos
      omega
    set t : ℕ := tZ.toNat
    have ht_cast : (t : ℤ) = tZ := Int.toNat_of_nonneg (by omega)
    have ht_pos : 1 ≤ t := by omega
    have hy_eq : y = t * q := by
      have : (y : ℤ) = (t : ℤ) * (q : ℤ) := by rw [hy_eq_Z, ht_cast]; ring
      exact_mod_cast this
    have hA_eq : (A : ℤ) = (a : ℤ) * z * q - (t : ℤ) * e := by
      have hmul := congrArg (fun v => e * v) ht_cast
      simp only [tZ] at hmul
      have h1 : e * (e * ((a : ℤ) * z * q - (A : ℤ))) = (a : ℤ) * z * q - (A : ℤ) := by
        calc e * (e * ((a : ℤ) * z * q - (A : ℤ))) = (e * e) * ((a : ℤ) * z * q - (A : ℤ)) := by ring
          _ = (a : ℤ) * z * q - (A : ℤ) := by rw [he_sq]; ring
      rw [h1] at hmul
      linarith
    have hx_eq : x + t * q' = z * q := by
      have h1 : q * (x + t * q') = q * (z * q) := by
        calc q * (x + t * q') = q * x + q' * (t * q) := by ring
          _ = q * x + q' * y := by rw [hy_eq]
          _ = z * q ^ 2 := hmul_a
          _ = q * (z * q) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) h1
    have hx_ge2 : 2 ≤ x := by
      have hle := (wordMatN_pos_bounds hu.2).2
      have : 2 ≤ y := by rw [hy_eq]; exact le_trans hq2 (Nat.le_mul_of_pos_left q ht_pos)
      omega
    have hy_lt_x : y < x := wordMatN_pos_c_lt_a_of_a_ge_two hu hx_ge2
    have ht_lt : t * (q + q') < z * q := by
      rw [hy_eq] at hy_lt_x
      have hexp : t * (q + q') = t * q + t * q' := by ring
      omega
    have hcop_yx : Nat.Coprime y x := coprime_wordMatN_firstCol u
    have hcop_t : Nat.Coprime t (z * q) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      set g := Nat.gcd t (z * q)
      have hgt : g ∣ t := Nat.gcd_dvd_left _ _
      have hgzq : g ∣ z * q := Nat.gcd_dvd_right _ _
      have hgy : g ∣ y := by rw [hy_eq]; exact dvd_mul_of_dvd_left hgt q
      have hgx : g ∣ x := by
        have h1 : g ∣ x + t * q' := by rw [hx_eq]; exact hgzq
        have h2 : g ∣ t * q' := dvd_mul_of_dvd_left hgt q'
        exact (Nat.dvd_add_left h2).mp h1
      have hgd : g ∣ Nat.gcd y x := Nat.dvd_gcd hgy hgx
      rw [hcop_yx] at hgd
      exact Nat.eq_one_of_dvd_one hgd
    exact ⟨t, ht_pos, ht_lt, hcop_t, hA_eq⟩
  · rintro ⟨t, ht_pos, ht_lt, hcop_t, hA_eq⟩
    set y := t * q
    set x := z * q - t * q'
    have htx_le : t * q' ≤ z * q := by
      have h1 : t * q' ≤ t * (q + q') := Nat.mul_le_mul_left t (Nat.le_add_left q' q)
      omega
    have hy_pos : 0 < y := by positivity
    have hy_lt_x : y < x := by
      have h1 : t * (q + q') = t * q + t * q' := by ring
      omega
    have hcop_yx : Nat.Coprime y x := by
      apply Nat.Coprime.mul_left
      · rw [Nat.coprime_iff_gcd_eq_one]
        set g := Nat.gcd t x
        have hgt : g ∣ t := Nat.gcd_dvd_left _ _
        have hgx : g ∣ x := Nat.gcd_dvd_right _ _
        have hgzq : g ∣ z * q := by
          have : x + t * q' = z * q := Nat.sub_add_cancel htx_le
          rw [← this]
          exact dvd_add hgx (dvd_mul_of_dvd_left hgt q')
        have hgd : g ∣ Nat.gcd t (z * q) := Nat.dvd_gcd hgt hgzq
        rw [hcop_t] at hgd
        exact Nat.eq_one_of_dvd_one hgd
      · rw [Nat.coprime_iff_gcd_eq_one]
        set g := Nat.gcd q x
        have hgq : g ∣ q := Nat.gcd_dvd_left _ _
        have hgx : g ∣ x := Nat.gcd_dvd_right _ _
        have hgtq' : g ∣ t * q' := by
          have : x + t * q' = z * q := Nat.sub_add_cancel htx_le
          have hgzq : g ∣ z * q := dvd_mul_of_dvd_right hgq z
          rw [← this] at hgzq
          exact (Nat.dvd_add_right hgx).mp hgzq
        have hcop_qt : Nat.Coprime q t := by
          have h1 : Nat.Coprime t q := Nat.Coprime.coprime_mul_left_right hcop_t
          exact h1.symm
        have hcop_qtq' : Nat.Coprime q (t * q') :=
          Nat.Coprime.mul_right hcop_qt hcop_qq'.symm
        have hgd : g ∣ Nat.gcd q (t * q') := Nat.dvd_gcd hgq hgtq'
        rw [hcop_qtq'] at hgd
        exact Nat.eq_one_of_dvd_one hgd
    refine ⟨cfEuclid y x, ?_, ?_, ?_⟩
    · exact (wordMatN_cfEuclid hy_pos hy_lt_x hcop_yx).1.1
    · have hcf := wordMatN_cfEuclid hy_pos hy_lt_x hcop_yx
      rw [wordMatN_append]
      simp only [Mat2N.mul, hq, hcf.2.1, hcf.2.2.1]
      have hx_add : x + t * q' = z * q := Nat.sub_add_cancel htx_le
      calc q * x + q' * y = q * (x + t * q') := by simp only [y]; ring
        _ = q * (z * q) := by rw [hx_add]
        _ = z * q ^ 2 := by ring
    · have hcf := wordMatN_cfEuclid hy_pos hy_lt_x hcop_yx
      rw [wordMatN_append]
      simp only [Mat2N.mul, ha, hcf.2.1, hcf.2.2.1]
      have hx_Z : (x : ℤ) = (z : ℤ) * q - (t : ℤ) * q' := by
        simp only [x]
        rw [Nat.cast_sub htx_le]
        push_cast
        ring
      have hval_Z : ((a * x + p' * y : ℕ) : ℤ) = (A : ℤ) := by
        push_cast
        rw [hx_Z, hA_eq]
        simp only [y, e]
        push_cast
        ring
      exact_mod_cast hval_Z

/-- Explicit rational inequality and tail-first-entry formula for Lemma 3(2): for any positive tail
`u` with `(wordMatN (w ++ u)).a = z * q^2` and `(wordMatN (w ++ u)).c = A` (where `A = a z q - t e`),
`u` has exact reduced denominator `z q - t q'` and exact reduced numerator `t q`, with first
partial quotient `u₁ = ⌊(z q - t q') / (t q)⌋ = ⌊z/t - q'/q⌋` (stated in Lean using natural-number
division `(z * q - t * (wordMatN w).b) / (t * q)`). -/
theorem lemma3_twisted_fold_tail {w u : List ℕ} {a q z t A : ℕ}
    (_hw : IsPosWord w) (hu : IsPosWord u)
    (hq : (wordMatN w).a = q) (ha : (wordMatN w).c = a) (hq2 : 2 ≤ q)
    (hQa : (wordMatN (w ++ u)).a = z * q ^ 2)
    (hAc : (wordMatN (w ++ u)).c = A)
    (hA_eq : (A : ℤ) = (a : ℤ) * z * q - (t : ℤ) * ((a : ℤ) * (wordMatN w).b - (wordMatN w).d * q)) :
    (wordMatN u).a = z * q - t * (wordMatN w).b ∧
    (wordMatN u).c = t * q ∧
    u.headD 0 = (z * q - t * (wordMatN w).b) / (t * q) ∧
    (u.headD 0 : ℤ) = ⌊(z : ℚ) / (t : ℚ) - ((wordMatN w).b : ℚ) / (q : ℚ)⌋ := by
  set q' := (wordMatN w).b
  set p' := (wordMatN w).d
  set e : ℤ := (a : ℤ) * q' - (p' : ℤ) * q
  have hdet : (q : ℤ) * p' - (q' : ℤ) * a = (-1 : ℤ) ^ w.length := by
    have := det_wordMatN w; rwa [hq, ha] at this
  have he_eq : e = -((-1 : ℤ) ^ w.length) := by simp only [e]; linarith
  have he_sq : e * e = 1 := by rw [he_eq]; simp [← mul_pow]
  have hmul_a : q * (wordMatN u).a + q' * (wordMatN u).c = z * q ^ 2 := by
    rw [wordMatN_append] at hQa; simpa [Mat2N.mul, hq] using hQa
  have hmul_c : a * (wordMatN u).a + p' * (wordMatN u).c = A := by
    rw [wordMatN_append] at hAc; simpa [Mat2N.mul, ha] using hAc
  have hy_eq : (wordMatN u).c = t * q := by
    have h1 : (q : ℤ) * (wordMatN u).a + (q' : ℤ) * (wordMatN u).c = (z : ℤ) * (q : ℤ) ^ 2 := by
      exact_mod_cast hmul_a
    have h2 : (a : ℤ) * (wordMatN u).a + (p' : ℤ) * (wordMatN u).c = (A : ℤ) := by
      exact_mod_cast hmul_c
    have h3 : -e * ((wordMatN u).c : ℤ) = -e * ((t : ℤ) * q) := by
      have hlin : (q : ℤ) * (A : ℤ) - (a : ℤ) * (z : ℤ) * (q : ℤ) ^ 2 = -e * ((wordMatN u).c : ℤ) := by
        calc (q : ℤ) * (A : ℤ) - (a : ℤ) * (z : ℤ) * (q : ℤ) ^ 2
            = (q : ℤ) * ((a : ℤ) * (wordMatN u).a + (p' : ℤ) * (wordMatN u).c) -
              (a : ℤ) * ((q : ℤ) * (wordMatN u).a + (q' : ℤ) * (wordMatN u).c) := by
              rw [h1, h2]; ring
          _ = -e * ((wordMatN u).c : ℤ) := by simp only [e]; ring
      rw [hA_eq] at hlin
      linarith
    have h4 : ((wordMatN u).c : ℤ) = (t : ℤ) * q := by
      have hmul := congrArg (fun v => -e * v) h3
      have hsq : ∀ v : ℤ, -e * (-e * v) = v := fun v => by
        calc -e * (-e * v) = (e * e) * v := by ring
          _ = v := by rw [he_sq]; ring
      rw [hsq, hsq] at hmul
      exact hmul
    exact_mod_cast h4
  have hx_eq : (wordMatN u).a = z * q - t * q' := by
    have h1 : q * ((wordMatN u).a + t * q') = q * (z * q) := by
      calc q * ((wordMatN u).a + t * q') = q * (wordMatN u).a + q' * (t * q) := by ring
        _ = q * (wordMatN u).a + q' * (wordMatN u).c := by rw [hy_eq]
        _ = z * q ^ 2 := hmul_a
        _ = q * (z * q) := by ring
    have h2 : (wordMatN u).a + t * q' = z * q := Nat.eq_of_mul_eq_mul_left (by omega) h1
    omega
  have ht_pos : 1 ≤ t := by
    have hy_pos : 1 ≤ (wordMatN u).c := wordMatN_pos_c_pos hu
    rw [hy_eq] at hy_pos
    by_contra h0
    have : t = 0 := by omega
    subst this; simp at hy_pos
  have htq_ge2 : 2 ≤ t * q := le_trans hq2 (Nat.le_mul_of_pos_left q ht_pos)
  have hu1 : u.headD 0 = (z * q - t * q') / (t * q) := by
    cases u with
    | nil => exact absurd rfl hu.1
    | cons u1 uRest =>
      cases uRest with
      | nil =>
        simp [wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one] at hy_eq
        omega
      | cons u2 uRest2 =>
        have hpos_rest : IsPosWord (u2 :: uRest2) :=
          ⟨List.cons_ne_nil _ _, fun c hc => hu.2 c (by simp [hc])⟩
        have hy_rest : (wordMatN (u2 :: uRest2)).a = t * q := by
          rw [wordMatN] at hy_eq
          simpa [Mat2N.mul, Mat2N.M] using hy_eq
        have hlt_rest : (wordMatN (u2 :: uRest2)).c < t * q := by
          rw [← hy_rest]
          exact wordMatN_pos_c_lt_a_of_a_ge_two hpos_rest (by rw [hy_rest]; exact htq_ge2)
        have hx_step : u1 * (t * q) + (wordMatN (u2 :: uRest2)).c = z * q - t * q' := by
          rw [wordMatN] at hx_eq
          simpa [Mat2N.mul, Mat2N.M, hy_rest] using hx_eq
        rw [← hx_step, List.headD_cons]
        have hty_pos : 0 < t * q := by omega
        rw [mul_comm u1 (t * q), Nat.mul_add_div hty_pos, Nat.div_eq_of_lt hlt_rest, add_zero]
  have hfloor : (u.headD 0 : ℤ) = ⌊(z : ℚ) / (t : ℚ) - (q' : ℚ) / (q : ℚ)⌋ := by
    rw [hu1]
    have htq_pos : 0 < t * q := by positivity
    have hsub_le : t * q' ≤ z * q := by
      have h1 : q * ((wordMatN u).a + t * q') = q * (z * q) := by
        calc q * ((wordMatN u).a + t * q') = q * (wordMatN u).a + q' * (t * q) := by ring
          _ = q * (wordMatN u).a + q' * (wordMatN u).c := by rw [hy_eq]
          _ = z * q ^ 2 := hmul_a
          _ = q * (z * q) := by ring
      have h2 := Nat.eq_of_mul_eq_mul_left (by omega) h1
      omega
    have hq_rat : (z : ℚ) / (t : ℚ) - (q' : ℚ) / (q : ℚ) =
        (((z * q - t * q' : ℕ) : ℚ) / ((t * q : ℕ) : ℚ)) := by
      have ht_ne : (t : ℚ) ≠ 0 := by positivity
      have hq_ne : (q : ℚ) ≠ 0 := by positivity
      rw [Nat.cast_sub hsub_le]
      push_cast
      field_simp
    rw [hq_rat]
    symm
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by exact_mod_cast htq_pos : (0 : ℚ) < ((t * q : ℕ) : ℚ))]
      exact_mod_cast Nat.div_mul_le_self (z * q - t * q') (t * q)
    · rw [div_lt_iff₀ (by exact_mod_cast htq_pos : (0 : ℚ) < ((t * q : ℕ) : ℚ))]
      have hlt := Nat.lt_mul_div_succ (z * q - t * q') htq_pos
      have h1 : z * q - t * q' < ((z * q - t * q') / (t * q) + 1) * (t * q) := by
        simpa [mul_comm] using hlt
      exact_mod_cast h1
  exact ⟨hx_eq, hy_eq, hu1, hfloor⟩

/-- **Lemma 3(2), bullet 1 (Unimodular `t = 1` obstruction)**: for `z = 7^j` (`j ≥ 1`), the
unimodular fold `t = 1` always produces `u₁ = 7^j - 1 ≥ 6`. -/
theorem lemma3_obstruction_t1 {w : List ℕ} {q j : ℕ}
    (hw : IsPosWord w) (hq : (wordMatN w).a = q) (hq2 : 2 ≤ q) (hj : 1 ≤ j) :
    (7 ^ j * q - 1 * (wordMatN w).b) / (1 * q) = 7 ^ j - 1 ∧
    6 ≤ 7 ^ j - 1 := by
  have hq'_bds := wordMatN_pos_b_bounds hw (by rw [hq]; exact hq2)
  rw [hq] at hq'_bds
  have h7_ge : 7 ≤ 7 ^ j := by
    calc 7 = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ j := Nat.pow_le_pow_right (by omega) hj
  constructor
  · simp only [one_mul]
    have heq : 7 ^ j * q - (wordMatN w).b = (7 ^ j - 1) * q + (q - (wordMatN w).b) := by
      have h1 : (7 ^ j - 1) * q + q = 7 ^ j * q := by
        calc (7 ^ j - 1) * q + q = (7 ^ j - 1 + 1) * q := by ring
          _ = 7 ^ j * q := by rw [Nat.sub_add_cancel (by omega)]
      omega
    rw [heq, mul_comm (7 ^ j - 1) q, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
  · omega

/-- **Lemma 3(2), bullet 2 (Bound-5 twisted-fold threshold)**: for `z = 7^j` (`j ≥ 1`), every
bound-5 twisted fold (`u₁ ≤ 5`) satisfies `t > 7^(j - 1)` (in particular `t ≥ 2`) and
`(t : ℚ) > (7^j : ℚ) / (6 + q'/q) > (7^j : ℚ) / 7`. -/
theorem lemma3_obstruction_bound5_t {w : List ℕ} {q j t : ℕ}
    (hw : IsPosWord w) (hq : (wordMatN w).a = q) (hq2 : 2 ≤ q) (hj : 1 ≤ j) (ht : 1 ≤ t)
    (ht_lt : t * (q + (wordMatN w).b) < 7 ^ j * q)
    (hu1_le : (7 ^ j * q - t * (wordMatN w).b) / (t * q) ≤ 5) :
    7 ^ (j - 1) < t ∧ 2 ≤ t ∧
    (7 ^ j : ℚ) / (6 + ((wordMatN w).b : ℚ) / (q : ℚ)) < (t : ℚ) ∧
    (7 ^ j : ℚ) / 7 < (7 ^ j : ℚ) / (6 + ((wordMatN w).b : ℚ) / (q : ℚ)) := by
  set q' := (wordMatN w).b
  have hq'_bds : 1 ≤ q' ∧ q' < q := by
    have := wordMatN_pos_b_bounds hw (by rw [hq]; exact hq2)
    rwa [hq] at this
  have hdiv_lt : 7 ^ j * q - t * q' < 6 * (t * q) := by
    have hlt := Nat.lt_mul_div_succ (7 ^ j * q - t * q') (by positivity : 0 < t * q)
    have hle : (7 ^ j * q - t * q') / (t * q) + 1 ≤ 6 := by omega
    calc 7 ^ j * q - t * q' < (t * q) * ((7 ^ j * q - t * q') / (t * q) + 1) := hlt
      _ ≤ (t * q) * 6 := Nat.mul_le_mul_left _ hle
      _ = 6 * (t * q) := by ring
  have hsub_le : t * q' ≤ 7 ^ j * q := by nlinarith
  have h7q_lt : 7 ^ j * q < t * (6 * q + q') := by
    have h1 : 7 ^ j * q - t * q' + t * q' = 7 ^ j * q := Nat.sub_add_cancel hsub_le
    nlinarith
  have h7_lt : 7 ^ j < 7 * t := by
    have h1 : 7 ^ j * q < (7 * t) * q := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right h1
  have hpow : 7 ^ j = 7 * 7 ^ (j - 1) := by
    cases j with
    | zero => omega
    | succ k => simp [pow_succ']
  have ht_gt : 7 ^ (j - 1) < t := by rw [hpow] at h7_lt; omega
  have ht_ge2 : 2 ≤ t := by
    have h1 : 1 ≤ 7 ^ (j - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
  have hden_pos : (0 : ℚ) < 6 + (q' : ℚ) / (q : ℚ) := by positivity
  have hden_lt : 6 + (q' : ℚ) / (q : ℚ) < 7 := by
    have hlt1 : (q' : ℚ) / (q : ℚ) < 1 := by
      rw [div_lt_one hq_pos]; exact_mod_cast hq'_bds.2
    linarith
  have hrat1 : (7 ^ j : ℚ) / (6 + (q' : ℚ) / (q : ℚ)) < (t : ℚ) := by
    rw [div_lt_iff₀ hden_pos]
    have h7q_Q : (7 ^ j : ℚ) * (q : ℚ) < (t : ℚ) * (6 * (q : ℚ) + (q' : ℚ)) := by
      exact_mod_cast h7q_lt
    have hmul : (t : ℚ) * (6 + (q' : ℚ) / (q : ℚ)) * (q : ℚ) =
        (t : ℚ) * (6 * (q : ℚ) + (q' : ℚ)) := by field_simp
    nlinarith
  have hrat2 : (7 ^ j : ℚ) / 7 < (7 ^ j : ℚ) / (6 + (q' : ℚ) / (q : ℚ)) := by
    exact div_lt_div_of_pos_left (by positivity) hden_pos hden_lt
  exact ⟨ht_gt, ht_ge2, hrat1, hrat2⟩

/-- Helper: `z - 1` always appears in `canonicalize (foldWord w z)` whenever `z ≥ 2` and `q ≥ 2`. -/
theorem mem_canonicalize_foldWord_sub_one {w : List ℕ} {z : ℕ}
    (hw : IsPosWord w) (hq2 : 2 ≤ (wordMatN w).a) (hz : 2 ≤ z) :
    z - 1 ∈ canonicalize (foldWord w z) := by
  have hfold_pos : IsPosWord (foldWord w z) :=
    (lemma3_classical_fold hw rfl rfl hq2 (by omega)).1
  have hnz : normalizeZeros (foldWord w z) = foldWord w z := by
    simpa [normalizeZeros] using normalizeZerosAux_of_pos (acc := []) (by simp) hfold_pos.2
  cases hrev : w.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hw.1
  | cons last revInit =>
    have hw_eq : w = revInit.reverse ++ [last] := by
      simpa [hrev] using (List.reverse_reverse w).symm
    have hinit_pos : ∀ x ∈ revInit.reverse, 1 ≤ x :=
      fun x hx => hw.2 x (by rw [hw_eq]; simp [hx])
    have hlast_pos : 1 ≤ last := hw.2 last (by rw [hw_eq]; simp)
    -- Helper: merging trailing ones on `a :: b :: rest` (`1 ≤ b`) preserves membership in `rest`
    have hmerge_pres : ∀ (a b : ℕ) (rest : List ℕ) (target : ℕ),
        1 ≤ b → target ∈ rest → target ∈ mergeTrailingOnesRev (a :: b :: rest) := by
      intro a b rest target hb hmem
      cases a with
      | zero => simp [mergeTrailingOnesRev, hmem]
      | succ k =>
        cases k with
        | zero =>
          rw [mergeTrailingOnesRev]
          cases b with
          | zero => omega
          | succ b' => simp [mergeTrailingOnesRev, hmem]
        | succ m => simp [mergeTrailingOnesRev, hmem]
    unfold canonicalize
    rw [hnz, List.mem_reverse]
    by_cases hlast2 : 2 ≤ last
    · rw [hw_eq, foldWord_eq_of_ge_two hinit_pos hlast2 hz]
      simp only [List.reverse_append, List.reverse_cons, List.nil_append,
        List.cons_append, List.reverse_reverse, List.append_assoc]
      -- Reversed list is `revInit.reverse ++ [last - 1, 1, z - 1, last] ++ revInit`
      cases hinit_cases : revInit.reverse with
      | nil =>
        -- List is `(last - 1) :: 1 :: (z - 1) :: last :: revInit`
        exact hmerge_pres (last - 1) 1 ((z - 1) :: last :: revInit) (z - 1) (by omega) (by simp)
      | cons c1 cs1 =>
        cases cs1 with
        | nil =>
          -- List is `c1 :: (last - 1) :: 1 :: (z - 1) :: last :: revInit`
          exact hmerge_pres c1 (last - 1) (1 :: (z - 1) :: last :: revInit) (z - 1) (by omega)
            (by simp)
        | cons c2 cs2 =>
          have hc2 : 1 ≤ c2 := hinit_pos c2 (by rw [hinit_cases]; simp)
          exact hmerge_pres c1 c2 (cs2 ++ (last - 1) :: 1 :: (z - 1) :: last :: revInit) (z - 1)
            hc2 (by simp)
    · have hlast1 : last = 1 := by omega
      subst hlast1
      cases revInit with
      | nil =>
        rw [hw_eq] at hq2
        simp [wordMatN, Mat2N.mul, Mat2N.M, Mat2N.one] at hq2
      | cons pen revRest =>
        have hw_eq2 : w = revRest.reverse ++ [pen, 1] := by
          rw [hw_eq]; simp [List.append_assoc]
        have hinit2_pos : ∀ x ∈ revRest.reverse, 1 ≤ x :=
          fun x hx => hw.2 x (by rw [hw_eq2]; simp [hx])
        have hpen_pos : 1 ≤ pen := hw.2 pen (by rw [hw_eq2]; simp)
        rw [hw_eq2, foldWord_eq_of_ge_two_last_one hinit2_pos hpen_pos hz]
        simp only [List.reverse_append, List.reverse_cons, List.nil_append,
          List.cons_append, List.reverse_reverse, List.append_assoc]
        -- Reversed list is `revRest.reverse ++ [1 + pen, z - 1, 1, pen] ++ revRest`
        cases hinit2_cases : revRest.reverse with
        | nil =>
          -- List is `(1 + pen) :: (z - 1) :: 1 :: pen :: revRest`; since `1 + pen ≥ 2`, unchanged!
          have hge2 : 2 ≤ 1 + pen := by omega
          cases hp : 1 + pen with
          | zero => omega
          | succ m =>
            cases m with
            | zero => omega
            | succ m2 => simp [mergeTrailingOnesRev]
        | cons c1 cs1 =>
          cases cs1 with
          | nil =>
            exact hmerge_pres c1 (1 + pen) ((z - 1) :: 1 :: pen :: revRest) (z - 1) (by omega)
              (by simp)
          | cons c2 cs2 =>
            have hc2 : 1 ≤ c2 := hinit2_pos c2 (by rw [hinit2_cases]; simp)
            exact hmerge_pres c1 c2 (cs2 ++ (1 + pen) :: (z - 1) :: 1 :: pen :: revRest) (z - 1)
              hc2 (by simp)

/-- **Lemma 3(2), bullet 3 (Odd-power classical-fold obstruction)**: any classical `z`-fold
ending at denominator `z * q^2 = 7^n` with `n` odd satisfies `6 ≤ maxQuot ... (7^n)` (so its
canonical expansion always contains an entry `≥ 6`, which in particular rules out any composition
whose final step is a classical `z`-fold at bound `≤ 5`). -/
theorem lemma3_no_classical_fold_odd_power_7 {w : List ℕ} {a q z n : ℕ}
    (hw : IsPosWord w) (hq : (wordMatN w).a = q) (ha : (wordMatN w).c = a)
    (hq2 : 2 ≤ q) (hz : 1 ≤ z) (hodd : Odd n)
    (hden : z * q ^ 2 = 7 ^ n) :
    6 ≤ maxQuot (wordMatN (foldWord w z)).c (7 ^ n) := by
  have hz_dvd : z ∣ 7 ^ n := ⟨q ^ 2, by linarith⟩
  have hq_dvd : q ∣ 7 ^ n := by
    have hq2_dvd : q ^ 2 ∣ 7 ^ n := ⟨z, by linarith⟩
    exact (dvd_pow_self q (by omega : 2 ≠ 0)).trans hq2_dvd
  have hp7 : Nat.Prime 7 := by decide
  obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp7).mp hz_dvd
  obtain ⟨m, -, rfl⟩ := (Nat.dvd_prime_pow hp7).mp hq_dvd
  have hexp : j + 2 * m = n := by
    have h1 : 7 ^ (j + 2 * m) = 7 ^ n := by
      calc 7 ^ (j + 2 * m) = 7 ^ j * (7 ^ m) ^ 2 := by rw [pow_add, mul_comm 2 m, pow_mul]
        _ = 7 ^ n := hden
    exact Nat.pow_right_injective (by omega : 1 < 7) h1
  have hj_pos : 1 ≤ j := by
    rcases hodd with ⟨k, hk⟩
    omega
  have hz_ge7 : 7 ≤ 7 ^ j := by
    calc 7 = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ j := Nat.pow_le_pow_right (by omega) hj_pos
  have hfold := lemma3_classical_fold hw hq ha hq2 hz
  have h7m_ge1 : 1 ≤ 7 ^ m := Nat.one_le_pow _ _ (by omega)
  have hcan := canonicalize_eq_cfEuclid hfold.1 (by rw [hfold.2.1]; nlinarith)
  have hmem := mem_canonicalize_foldWord_sub_one (z := 7 ^ j) hw (by rw [hq]; exact hq2) (by omega)
  rw [hcan.2, hfold.2.1, hden] at hmem
  have hle : 7 ^ j - 1 ≤ maxQuot (wordMatN (foldWord w (7 ^ j))).c (7 ^ n) :=
    le_maxList_of_mem hmem
  omega

end ZarembaPowersOf7
