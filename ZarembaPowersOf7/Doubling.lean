/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
-/
module

public import ZarembaPowersOf7.Folding

import Mathlib.Tactic

/-!
# Proposition 4: Preservation of Shapes S1 and S2, Infinite Doubling, and Bound-6 Closure

Formalizes Proposition 4 (`prop:s1-doubling`) of *Zaremba's Conjecture at Bound 5 for Powers of 7
through Odd Part 41 and Exponent 43* (Tyler B. Hughes):

1. **Proposition 4(1) (S1 preservation and doubling, Dubno)**: if `w` has shape S1 at bound
   `k ≥ 3`, then for every `z` with `1 ≤ z ≤ k + 1`, `foldWord w z` is already canonical, has
   shape S1 at bound `k`, has both endpoints equal to `w.headD 0`, and evaluates to denominator
   `z * q^2`. Consequently, any S1 bound-`k` witness for `7^c` yields an S1 bound-`k` witness
   for `7^(c * 2^j)` for every `j ≥ 0`.
2. **Proposition 4(2) (S2 doubling, Komatsu)**: if `w` has shape S2 at bound `k ≥ 3`, then
   `canonicalize (foldWord w 1)` is canonical, has shape S2 at bound `k`, and evaluates to
   denominator `q^2`. Consequently, any S2 bound-`k` witness for `7^c` yields an S2 bound-`k`
   witness for `7^(c * 2^j)` for every `j ≥ 0`.
3. **Proposition 4(3) (Bound-6 closure for all powers of 7, reproducing Shulga on `7^n`)**:
   starting from `2/7 = [0; 3, 2]` (shape S1 at bound 6) and applying `F_1` (`m ↦ 2m`) and
   `F_7` (`m ↦ 2m + 1`), every `n ≥ 1` admits a coprime numerator `a` with `K(a / 7^n) ≤ 6`.
-/

@[expose] public section

namespace ZarembaPowersOf7

/-! ## Section 1: Proposition 4(1) — S1 Preservation and Doubling -/

/-- Existence of an S1 bound-`k` continued-fraction witness for denominator `q`. -/
def HasS1Witness (q k : ℕ) : Prop :=
  ∃ w : List ℕ, IsS1 w k ∧ (wordMatN w).a = q

/-- Existence of an S2 bound-`k` continued-fraction witness for denominator `q`. -/
def HasS2Witness (q k : ℕ) : Prop :=
  ∃ w : List ℕ, IsS2 w k ∧ (wordMatN w).a = q

theorem hasZarembaWitness_of_hasS1Witness {q k : ℕ} (h : HasS1Witness q k) :
    HasZarembaWitness q k := by
  rcases h with ⟨w, hs1, hq⟩
  have hcf := cfEuclid_of_canonical hs1.1
  rw [hq] at hcf
  refine ⟨(wordMatN w).c, hcf.1, hcf.2.1, hcf.2.2.1, ?_⟩
  unfold maxQuot
  rw [hcf.2.2.2.1]
  exact hs1.2.2.1

theorem hasZarembaWitness_of_hasS2Witness {q k : ℕ} (h : HasS2Witness q k) :
    HasZarembaWitness q k := by
  rcases h with ⟨w, hs2, hq⟩
  have hcf := cfEuclid_of_canonical hs2.1
  rw [hq] at hcf
  refine ⟨(wordMatN w).c, hcf.1, hcf.2.1, hcf.2.2.1, ?_⟩
  unfold maxQuot
  rw [hcf.2.2.2.1]
  exact hs2.2.2.2.1

/-- **Proposition 4(1) (S1 preservation under `z`-folds, Dubno)**: if `w` has shape S1 at bound
`k ≥ 3` and `1 ≤ z ≤ k + 1`, then `foldWord w z` is canonical, has shape S1 at bound `k`, has
first and last entry both equal to `w.headD 0`, and has denominator `z * (wordMatN w).a ^ 2`. -/
theorem prop4_s1_preservation {w : List ℕ} {k z : ℕ}
    (hs1 : IsS1 w k) (hk : 3 ≤ k) (hz1 : 1 ≤ z) (hzk : z ≤ k + 1) :
    IsS1 (foldWord w z) k ∧
    canonicalize (foldWord w z) = foldWord w z ∧
    (foldWord w z).headD 0 = w.headD 0 ∧
    (foldWord w z).getLastD 0 = w.headD 0 ∧
    (wordMatN (foldWord w z)).a = z * (wordMatN w).a ^ 2 := by
  rcases hs1 with ⟨hcanon, hlen, hmax, ha1_lo, ha1_hi, hal_lo, hal_hi⟩
  cases hrev : w.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hcanon.1.1
  | cons last revInit =>
    have hw_eq : w = revInit.reverse ++ [last] := by
      simpa [hrev] using (List.reverse_reverse w).symm
    have hinit_ne : revInit.reverse ≠ [] := by
      intro hemp
      rw [hw_eq, hemp] at hlen
      simp at hlen
    cases hinit : revInit.reverse with
    | nil => exact absurd hinit hinit_ne
    | cons first mid =>
      have hw_eq2 : w = (first :: mid) ++ [last] := by rw [hw_eq, hinit]
      have hhead : w.headD 0 = first := by simp [hw_eq2]
      have hlast : w.getLastD 0 = last := by
        rw [hw_eq2, getLastD_append_singleton]
      rw [hhead] at ha1_lo ha1_hi
      rw [hlast] at hal_lo hal_hi
      have hinit_pos : ∀ x ∈ first :: mid, 1 ≤ x :=
        fun x hx => hcanon.1.2 x (by rw [hw_eq2]; exact List.mem_append_left [last] hx)
      have hq2 : 2 ≤ (wordMatN w).a := by
        have hlt := wordMatN_pos_c_lt_a_of_canonical hcanon
        have hpos := wordMatN_pos_c_pos hcanon.1
        omega
      have hfold := lemma3_classical_fold hcanon.1 rfl rfl hq2 hz1
      have hmax_formula := lemma3_classical_fold_max hinit_pos hal_lo hz1
      have hfold_s1 : IsS1 (foldWord w z) k ∧
          (foldWord w z).headD 0 = first ∧
          (foldWord w z).getLastD 0 = first := by
        by_cases hz2 : 2 ≤ z
        · have hform : foldWord w z =
              (first :: mid) ++ [last, z - 1, 1, last - 1] ++ (first :: mid).reverse := by
            rw [hw_eq2, foldWord_eq_of_ge_two hinit_pos hal_lo hz2]
          have hhd : (foldWord w z).headD 0 = first := by rw [hform]; simp
          have hlst : (foldWord w z).getLastD 0 = first := by
            rw [hform, List.reverse_cons, ← List.append_assoc, getLastD_append_singleton]
          have hln : 2 ≤ (foldWord w z).length := by
            rw [hform]; simp; omega
          have hmx : maxList (foldWord w z) ≤ k := by
            rw [hw_eq2, hmax_formula.1 hz2, ← hw_eq2]
            exact max_le hmax (by omega)
          refine ⟨⟨⟨hfold.1, by rw [hlst]; exact ha1_lo⟩, hln, hmx,
            by rw [hhd]; exact ha1_lo, by rw [hhd]; exact ha1_hi,
            by rw [hlst]; exact ha1_lo, by rw [hlst]; exact ha1_hi⟩, hhd, hlst⟩
        · have hz1_eq : z = 1 := by omega
          subst hz1_eq
          have hform : foldWord w 1 =
              (first :: mid) ++ [last + 1, last - 1] ++ (first :: mid).reverse := by
            rw [hw_eq2, foldWord_eq_of_z_one_ge_two hinit_pos hal_lo]
          have hhd : (foldWord w 1).headD 0 = first := by rw [hform]; simp
          have hlst : (foldWord w 1).getLastD 0 = first := by
            rw [hform, List.reverse_cons, ← List.append_assoc, getLastD_append_singleton]
          have hln : 2 ≤ (foldWord w 1).length := by
            rw [hform]; simp; omega
          have hmx_init : maxList (first :: mid) ≤ k := by
            rw [hw_eq2, maxList_append] at hmax
            exact le_trans (le_max_left _ _) hmax
          have hmx : maxList (foldWord w 1) ≤ k := by
            rw [hw_eq2, hmax_formula.2 rfl]
            exact max_le hmx_init (by omega)
          refine ⟨⟨⟨hfold.1, by rw [hlst]; exact ha1_lo⟩, hln, hmx,
            by rw [hhd]; exact ha1_lo, by rw [hhd]; exact ha1_hi,
            by rw [hlst]; exact ha1_lo, by rw [hlst]; exact ha1_hi⟩, hhd, hlst⟩
      refine ⟨hfold_s1.1, canonicalize_of_isCanonical hfold_s1.1.1,
        by rw [hhead]; exact hfold_s1.2.1,
        by rw [hhead]; exact hfold_s1.2.2,
        hfold.2.1⟩

/-- **Proposition 4(1) (Infinite S1 doubling)**: if `q` admits an S1 witness at bound `k ≥ 3`,
then `q ^ (2 ^ j)` admits an S1 witness at bound `k` for every `j ≥ 0`. -/
theorem prop4_s1_doubling_base {q k : ℕ} (hk : 3 ≤ k) (h : HasS1Witness q k) :
    ∀ j : ℕ, HasS1Witness (q ^ (2 ^ j)) k := by
  intro j
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rcases ih with ⟨w, hs1, hq⟩
    have hp := prop4_s1_preservation hs1 hk (z := 1) (by omega) (by omega)
    refine ⟨foldWord w 1, hp.1, ?_⟩
    rw [hp.2.2.2.2, hq, one_mul, ← pow_mul, pow_succ]

/-- Specialization of Proposition 4(1) to powers of 7: an S1 bound-`k` witness for `7^c` yields
an S1 bound-`k` witness for `7^(c * 2^j)` for every `j ≥ 0`. -/
theorem prop4_s1_doubling {c k : ℕ} (hk : 3 ≤ k) (h : HasS1Witness (7 ^ c) k) :
    ∀ j : ℕ, HasS1Witness (7 ^ (c * 2 ^ j)) k := by
  intro j
  have h1 := prop4_s1_doubling_base hk h j
  rwa [← pow_mul] at h1

/-! ## Section 2: Proposition 4(2) — Komatsu's S2 Doubling -/

/-- **Proposition 4(2) (S2 preservation under `F₁`, Komatsu)**: if `w` has shape S2 at bound
`k ≥ 3`, then `canonicalize (foldWord w 1)` is canonical, has shape S2 at bound `k`, and has
denominator `(wordMatN w).a ^ 2`. -/
theorem prop4_s2_preservation {w : List ℕ} {k : ℕ} (hs2 : IsS2 w k) :
    IsS2 (canonicalize (foldWord w 1)) k ∧
    (wordMatN (canonicalize (foldWord w 1))).a = (wordMatN w).a ^ 2 := by
  rcases hs2 with ⟨hcanon, hk, hlen, hmax, ha1, ha2, hlast⟩
  -- Decompose w = 1 :: 1 :: mid ++ [2]
  cases w with
  | nil => exact absurd rfl hcanon.1.1
  | cons a1 t1 =>
    simp only [List.headD_cons] at ha1
    subst ha1
    cases t1 with
    | nil => simp at hlen
    | cons a2 t2 =>
      simp only [List.tail_cons, List.headD_cons] at ha2
      subst ha2
      cases hrev : t2.reverse with
      | nil =>
        have : t2 = [] := List.reverse_eq_nil_iff.mp hrev
        subst this; simp at hlen
      | cons last revMid =>
        have ht2_eq : t2 = revMid.reverse ++ [last] := by
          simpa [hrev] using (List.reverse_reverse t2).symm
        have hw_eq : 1 :: 1 :: t2 = (1 :: 1 :: revMid.reverse) ++ [last] := by
          rw [ht2_eq]; rfl
        have hlast_eq : (1 :: 1 :: t2).getLastD 0 = last := by
          rw [hw_eq, getLastD_append_singleton]
        rw [hlast_eq] at hlast
        subst hlast
        set mid := revMid.reverse
        have hinit_pos : ∀ x ∈ (1 :: 1 :: mid), 1 ≤ x :=
          fun x hx => hcanon.1.2 x (by rw [hw_eq]; exact List.mem_append_left [2] hx)
        have hmid_pos : ∀ x ∈ mid, 1 ≤ x := fun x hx => hinit_pos x (by simp [hx])
        have hfold_eq : foldWord ((1 :: 1 :: mid) ++ [2]) 1 =
            (1 :: 1 :: mid) ++ [3, 1] ++ mid.reverse ++ [1, 1] := by
          rw [foldWord_eq_of_z_one_ge_two hinit_pos (by omega)]
          simp [List.append_assoc]
        have hcan_eq : canonicalize (foldWord ((1 :: 1 :: mid) ++ [2]) 1) =
            (1 :: 1 :: mid) ++ [3, 1] ++ mid.reverse ++ [2] := by
          rw [hfold_eq]
          have hall_pos : ∀ x ∈ (1 :: 1 :: mid) ++ [3, 1] ++ mid.reverse ++ [1, 1], 1 ≤ x := by
            intro x hx
            simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil,
              or_false] at hx
            rcases hx with (((rfl | rfl | hx) | (rfl | rfl)) | hx) | (rfl | rfl)
            · omega
            · omega
            · exact hmid_pos x hx
            · omega
            · omega
            · exact hmid_pos x hx
            · omega
            · omega
          have hnz : normalizeZeros ((1 :: 1 :: mid) ++ [3, 1] ++ mid.reverse ++ [1, 1]) =
              (1 :: 1 :: mid) ++ [3, 1] ++ mid.reverse ++ [1, 1] :=
            normalizeZeros_of_pos hall_pos
          have hrev_eq : ((1 :: 1 :: mid) ++ [3, 1] ++ mid.reverse ++ [1, 1]).reverse =
              1 :: 1 :: (mid ++ [1, 3] ++ mid.reverse ++ [1, 1]) := by
            simp [List.append_assoc]
          unfold canonicalize
          rw [hnz, hrev_eq, mergeTrailingOnesRev]
          have hstop : mergeTrailingOnesRev (2 :: (mid ++ [1, 3] ++ mid.reverse ++ [1, 1])) =
              2 :: (mid ++ [1, 3] ++ mid.reverse ++ [1, 1]) := by
            rw [mergeTrailingOnesRev]
            intro x rest h
            injection h with h1
            omega
          rw [hstop]
          simp [List.append_assoc]
        have hcanon' : IsCanonical ((1 :: 1 :: mid) ++ [2]) := by rwa [← hw_eq]
        have hq2 : 2 ≤ (wordMatN ((1 :: 1 :: mid) ++ [2])).a := by
          have hlt := wordMatN_pos_c_lt_a_of_canonical hcanon'
          have hpos := wordMatN_pos_c_pos hcanon'.1
          omega
        have hfold_den : (wordMatN (foldWord ((1 :: 1 :: mid) ++ [2]) 1)).a =
            (wordMatN ((1 :: 1 :: mid) ++ [2])).a ^ 2 := by
          have h := (lemma3_classical_fold (z := 1) hcanon'.1 rfl rfl hq2 (by omega)).2.1
          simpa using h
        have hcan_den : (wordMatN (canonicalize (foldWord ((1 :: 1 :: mid) ++ [2]) 1))).a =
            (wordMatN ((1 :: 1 :: mid) ++ [2])).a ^ 2 := by
          rw [(wordMatN_firstCol_canonicalize _).1, hfold_den]
        have hmax_mid : maxList mid ≤ k := by
          rw [hw_eq, maxList_append] at hmax
          have h1 : maxList (1 :: 1 :: mid) ≤ k := le_trans (le_max_left _ _) hmax
          simp only [maxList, Nat.max_le] at h1
          exact h1.2.2
        rw [hw_eq, hcan_eq]
        refine ⟨?_, ?_⟩
        · refine ⟨⟨⟨by simp, fun x hx => ?_⟩, ?_⟩, hk, ?_, ?_, rfl, rfl, ?_⟩
          · simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil,
              or_false] at hx
            rcases hx with (((rfl | rfl | hx) | (rfl | rfl)) | hx) | rfl
            · omega
            · omega
            · exact hmid_pos x hx
            · omega
            · omega
            · exact hmid_pos x hx
            · omega
          · have hlast2 := getLastD_append_singleton ((1 :: 1 :: mid) ++ [3, 1] ++ mid.reverse) 2 0
            omega
          · simp; omega
          · simp only [maxList_append, maxList_reverse, maxList]
            omega
          · rw [getLastD_append_singleton]
        · rw [← hcan_eq]; exact hcan_den

/-- **Proposition 4(2) (Infinite S2 doubling)**: if `q` admits an S2 witness at bound `k ≥ 3`,
then `q ^ (2 ^ j)` admits an S2 witness at bound `k` for every `j ≥ 0`. -/
theorem prop4_s2_doubling_base {q k : ℕ} (h : HasS2Witness q k) :
    ∀ j : ℕ, HasS2Witness (q ^ (2 ^ j)) k := by
  intro j
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rcases ih with ⟨w, hs2, hq⟩
    have hp := prop4_s2_preservation hs2
    refine ⟨canonicalize (foldWord w 1), hp.1, ?_⟩
    rw [hp.2, hq, ← pow_mul, pow_succ]

/-- Specialization of Proposition 4(2) to powers of 7: an S2 bound-`k` witness for `7^c` yields
an S2 bound-`k` witness for `7^(c * 2^j)` for every `j ≥ 0`. -/
theorem prop4_s2_doubling {c k : ℕ} (h : HasS2Witness (7 ^ c) k) :
    ∀ j : ℕ, HasS2Witness (7 ^ (c * 2 ^ j)) k := by
  intro j
  have h1 := prop4_s2_doubling_base h j
  rwa [← pow_mul] at h1

/-! ## Section 3: Proposition 4(3) — Bound-6 Closure for All Powers of 7 -/

/-- Base S1 bound-6 witness `2 / 7 = [0; 3, 2]`. -/
theorem base_witness_7_s1_6 : HasS1Witness (7 ^ 1) 6 := by
  refine ⟨[3, 2], ?_, rfl⟩
  refine ⟨⟨⟨by decide, fun x hx => by simp at hx; omega⟩, by decide⟩, by decide, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide

/-- **Proposition 4(3) (S1 bound-6 closure for all powers of 7)**: every `n ≥ 1` admits an S1
bound-6 witness for `7^n`, constructed inductively from `2/7 = [0; 3, 2]` via `F₁` (`m ↦ 2m`)
and `F₇` (`m ↦ 2m + 1`). -/
theorem prop4_bound6_s1_all_powers_of_7 : ∀ n : ℕ, 1 ≤ n → HasS1Witness (7 ^ n) 6 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; exact base_witness_7_s1_6
    · have hm_pos : 1 ≤ n / 2 := by omega
      have hm_lt : n / 2 < n := by omega
      obtain ⟨w, hs1, hq⟩ := ih (n / 2) hm_lt hm_pos
      by_cases heven : n % 2 = 0
      · have hp := prop4_s1_preservation hs1 (by omega) (z := 1) (by omega) (by omega)
        refine ⟨foldWord w 1, hp.1, ?_⟩
        rw [hp.2.2.2.2, hq, one_mul, ← pow_mul]
        have hexp : n / 2 * 2 = n := by omega
        rw [hexp]
      · have hp := prop4_s1_preservation hs1 (by omega) (z := 7) (by omega) (by omega)
        refine ⟨foldWord w 7, hp.1, ?_⟩
        rw [hp.2.2.2.2, hq, ← pow_mul, ← pow_succ']
        have hexp : n / 2 * 2 + 1 = n := by omega
        rw [hexp]

/-- **Proposition 4(3) (Bound-6 closure for all powers of 7, reproducing Shulga on `7^n`)**:
every integer `n ≥ 1` admits a coprime numerator `a` with `0 < a < 7^n` and `K(a / 7^n) ≤ 6`. -/
theorem prop4_bound6_closure_all_powers_of_7 (n : ℕ) (hn : 1 ≤ n) :
    HasZarembaWitness (7 ^ n) 6 :=
  hasZarembaWitness_of_hasS1Witness (prop4_bound6_s1_all_powers_of_7 n hn)

end ZarembaPowersOf7
