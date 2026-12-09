# Zaremba's Conjecture at Bound 5 for Powers of 7 through Odd Part 41 and Exponents 43 and 86 (Lean 4)

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 4 of 4 proved main results** (`Theorem 1` including `n = 86`, `Proposition 2`, `Lemma 3`, and `Proposition 4`; `150` audited declarations, `43` compared theorems, `0 sorry`, `0 native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).

- **Companion paper and verification archive:** https://mathdiscoveries.org/results/zaremba-powers-of-7
- **Author / Director:** Tyler B. Hughes (AI-assisted mathematical research; unrefereed)

## Building & Verification

```sh
lake build ZarembaPowersOf7 Challenge Solution
```

## Prior Work and Antecedents

- **E. Dubno**, *"Zaremba's conjecture for geometric sequences: an algorithm"* ([arXiv:2310.11279](https://arxiv.org/abs/2310.11279)) — Formalizes the S1 boundary condition and z-fold preservation used in Proposition 4(1).
- **N. Shulga**, *"Radical bound for Zaremba's conjecture"* ([arXiv:2310.09801](https://arxiv.org/abs/2310.09801)) — Proves bound 6 for all powers of 7; reproduced directly via S1 closure in Proposition 4(3).
- **Xin Zhang**, *"Expansion in SL_2(Z/qZ) and Zaremba's conjecture"* ([arXiv:2605.02518](https://arxiv.org/abs/2605.02518)) — Zhang (2026, arXiv:2605.02518) establishes Zaremba's conjecture with an absolute bound M and notes in Remark 1.3 that lowering M to 5 requires a new idea.
- **Khalil Ayadi, Takao Komatsu**, *"Continued fraction expansions towards Zaremba's conjecture"* ([doi:10.1080/10586458.2023.2293285](https://doi.org/10.1080/10586458.2023.2293285)) — Ayadi and Komatsu (2024), Exp. Math. (DOI 10.1080/10586458.2023.2293285; published abstract consulted), study Zaremba's conjecture for small bases and recurrence families.
