# Zaremba's Conjecture at Bound 5 for Powers of 7 through Odd Part 41 and Exponents 43 and 86 (Lean 4)

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 4 of 4 proved main results** (`Theorem 1` including `n = 86`, `Proposition 2`, `Lemma 3`, and `Proposition 4`; `150` audited declarations, `43` compared theorems, `0 sorry`, `0 native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).

- **Companion paper and verification archive:** https://mathdiscoveries.org/results/zaremba-powers-of-7
- **Author / Director:** Tyler B. Hughes (AI-assisted mathematical research; unrefereed)

## Building & Verification

```sh
lake build ZarembaPowersOf7 Challenge Solution
```

## Prior Work and Antecedents

- **E. Dubno**, *"Zaremba's conjecture for geometric sequences: an algorithm"* (`https://arxiv.org/abs/2310.11279`) — Formalizes the S1 boundary condition and z-fold preservation used in Proposition 4(1).
- **N. Shulga**, *"Radical bound for Zaremba's conjecture"* (`https://arxiv.org/abs/2310.09801`) — Proves bound 6 for all powers of 7; reproduced directly via S1 closure in Proposition 4(3).
