# Zaremba's Conjecture at Bound 5 for Powers of 7 through Odd Part 41 and Exponents 43 and 86 (Lean 4)

Pure-kernel Lean 4.35 + Mathlib formalization covering **all 4 of 4 proved main results** (`Theorem 1` including `n = 86`, `Proposition 2` extended in Edition 5 through odd part `17` at both bound `4` and bound `3` via explicit bound-`3` seeds for `7^15` of shape `S2` and `7^17` of shape `S1`, `Lemma 3`, and `Proposition 4`; `54` compared theorems stated in `Challenge.lean` with intentional Palomar Comparator `sorry` placeholders and proved in `Solution.lean`, configured so Palomar Comparator will check `Solution.lean` against `Challenge.lean` after submission; `166` public theorems and lemmas explicitly listed in `ZarembaPowersOf7/Verify.lean` and mirrored in `ZarembaPowersOf7/VerifyDraft2.lean` axiom-audited with `0 sorry` in `Solution.lean` and the audited library modules, `0 native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).

- **Companion paper and verification archive:** https://mathdiscoveries.org/results/zaremba-powers-of-7
- **Author / Director:** Tyler B. Hughes (AI-assisted mathematical research; unrefereed)

## Building & Verification

```sh
lake build ZarembaPowersOf7 Challenge Solution
```

## Prior Work and Antecedents

- **E. Dubno**, *"Zaremba's conjecture for geometric sequences: an algorithm"* (`https://arxiv.org/abs/2310.11279`) — Formalizes the S1 boundary condition and z-fold preservation used in Proposition 4(1).
- **Takao Komatsu**, *"On a Zaremba's conjecture for powers"* (`https://zbmath.org/1068.11004`, *Sarajevo Journal of Mathematics* 1 (2005), no. 1, 9–13, Zbl 1068.11004) — Full text read; bound 3 for $7^{c \cdot 2^j}$ with $c \in \{1, 3, 5, 7, 9, 11\}$, shape S2 doubling, seeds $5/7$ and $30/49$, bound-2 failure at $7^7$, and all 11 printed expansions verified in Lean.
- **N. Shulga**, *"Radical bound for Zaremba's conjecture"* (`https://arxiv.org/abs/2310.09801`) — Proves bound 6 for all powers of 7; independently reproduced directly via S1 closure in Proposition 4(3).
- **Khalil Ayadi and Takao Komatsu**, *"Continued fraction expansions towards Zaremba's conjecture"* (`https://doi.org/10.1080/10586458.2023.2293285`, *Experimental Mathematics* 33 (2024), no. 4, 755–767) — Bibliographic metadata verified (Crossref/OpenAlex; primary text paywalled and not read); cited in the companion paper for background attribution only.
- **Jean Bourgain and Alex Kontorovich**, *"On Zaremba's conjecture"* (`https://doi.org/10.4007/annals.2014.180.1.3`, `https://arxiv.org/abs/1107.3776`, *Annals of Mathematics* 180 (2014), no. 1, 137–196) — Full text read (arXiv v2 PDF); background reference on Zaremba's conjecture cited in the companion paper.
- **ShinnYih Huang**, *"An improvement to Zaremba's conjecture"* (`https://doi.org/10.1007/s00039-015-0327-6`, `https://arxiv.org/abs/1310.3772`, *Geometric and Functional Analysis* 25 (2015), no. 3, 860–914) — Full text read (arXiv v4 PDF); background reference on Zaremba's conjecture cited in the companion paper.
- **Michel Mendès France**, *"Sur les fractions continues limitées"* (`https://doi.org/10.4064/aa-23-2-207-215`, *Acta Arithmetica* 23 (1973), no. 2, 207–215) — Full text read (IMPAN open-access scan); background folding-lemma reference cited in the companion paper.
- **Harald Niederreiter**, *"Dyadic fractions with small partial quotients"* (`https://doi.org/10.1007/BF01559394`, *Monatshefte für Mathematik* 101 (1986), no. 4, 309–315) — Partial full text read (pp. 309 and 311–315; p. 310 not read); background bounds for powers of 2 and 3 cited in the companion paper.
- **Ilya D. Shkredov**, *"On some results of Korobov and Larcher and Zaremba's conjecture"* (`https://arxiv.org/abs/2603.14116`, preprint, 2026) — arXiv v2 PDF statements and structure read (proofs not checked); background reference cited in the companion paper.
- **Stanisław K. Zaremba**, *"La méthode des 'bons treillis' pour le calcul des intégrales multiples"* (`https://doi.org/10.1016/B978-0-12-775950-0.50009-1`, in *Applications of Number Theory to Numerical Analysis*, Academic Press, New York, 1972, pp. 39–119) — Bibliographic metadata verified (Crossref; primary text paywalled and not read); cited in the companion paper for attribution only via Bourgain–Kontorovich (2014), Huang (2015), and Zhang (2026).
- **Xin Zhang**, *"Expansion in SL_2(Z/qZ) and Zaremba's conjecture"* (`https://arxiv.org/abs/2605.02518`, preprint, 2026) — arXiv v2 PDF statements and structure read (proofs not checked); background reference cited in the companion paper.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
