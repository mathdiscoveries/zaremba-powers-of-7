# Independent Check of Correia (2026) — S1 Bound-5 Seeds and Doubling

This directory bundles our own verification scripts and summary logs backing
the `our_check` record for Conjecture 6 (`conj_correia_n43_n45_s1`) in
`../../trust-boundary.json`, checking T. Correia, *Computer-verified continued
fractions for $7^{c\cdot 2^j}$, $c = 43$ or $45$, $j \ge 0$, with digits at
most five and endpoints from two to four* (Preprint v2.0, December 2026,
DOI `10.5281/zenodo.24867026`; accompanying repository
`https://github.com/Toolbloxindex/solved-problems/tree/main/research/zaremba-seven-exponent-45/v2`).

No third-party files are bundled here.

## Files in This Directory

- `verify_correia.py` — Independent exact-integer verifier checking both
  transcribed S1 seeds ($7^{43}$, $L=100$, endpoints $(3,3)$; $7^{45}$,
  $L=109$, endpoints $(4,3)$), replaying classical 1-fold doubling by matrix
  product, bottom-up evaluation, numerator recurrence, and Euclid through
  $j = 1..6$ (explicitly covering $7^{86}, 7^{172}, \dots, 7^{2752}$ and
  $7^{90}, 7^{180}, \dots, 7^{2880}$), sweeping the fold lemma over all
  $48{,}677$ reduced fractions with $q \le 400$, all $4{,}147$ S1 fractions
  with $q \le 400$, and all $35{,}154$ S1 bound-5 words of length $2..7$,
  plus 4 necessity tests.
- `mutate_check.py` — Negative-control mutation suite verifying that 10
  planted perturbations of the seeds all exit non-zero while the clean input
  exits 0.
- `verify_correia.log` — Archived output of the full 169-check run including
  verbatim PDF-text transcription checks against Correia's v2.0 preprint PDF
  (`checks=169 failed=0`).
- `mutate_check.log` — Archived output of `mutate_check.py` (`mutation failures=0`).
- `lean-replay.log` — Archived `#print axioms` output from locally building
  Correia's Lean 4 file (`SevenRays.lean`) from the Zenodo v2.0 certificate
  archive (`SevenRays.{s1_spec,seed43_valid,seed45_valid,ray43,ray45,seed43_euclid,seed45_euclid}`
  all depend only on `[propext, Classical.choice, Quot.sound]`).
- `verdict.json` — Dated structured summary (originally recorded 2026-12-09 against Draft 3 and refreshed 2026-12-10 for Edition 5 numbering, where $7^{15}$ and $7^{17}$ at bounds 3 and 4 are proved in pure-kernel Lean 4, leaving $c = 19$ as the least uncovered smaller-bound odd part and $n = 47$ as the least uncovered bound-5 exponent).

## Reproduction Commands

1. **Offline exact-integer replay (161 checks, no network required):**
   ```bash
   python3 verify_correia.py
   ```
   Expected final line: `checks=161 failed=0` (exit code `0`), covering
   `seed c=43`, `c=43 j=1..6` (`n=86, 172, 344, 688, 1376, 2752`),
   `seed c=45`, `c=45 j=1..6` (`n=90, 180, 360, 720, 1440, 2880`), and all
   lemma sweeps and necessity checks.

2. **Offline mutation self-test (10 mutants + clean):**
   ```bash
   python3 mutate_check.py
   ```
   Expected final line: `mutation failures=0` (exit code `0`).

3. **Full 169-check replay including verbatim PDF-text verification (requires fetching third-party PDF):**
   Download Correia's v2.0 preprint PDF from `https://doi.org/10.5281/zenodo.24867026`,
   extract text with `pdftotext <correia-v2-pdf> <correia-v2-txt>`, and run:
   ```bash
   python3 verify_correia.py -t <correia-v2-txt>
   python3 mutate_check.py -t <correia-v2-txt>
   ```
   Expected final lines: `checks=169 failed=0` and `mutation failures=0`.

4. **Local Lean 4 rebuild of Correia's `SevenRays` file (requires fetching third-party archive):**
   Fetch `zaremba-seven-exponent-45-v2-certificates.tar.gz` from
   `https://doi.org/10.5281/zenodo.24867026` (or the `v2` directory at the
   GitHub URL above), build the Lean project with `lake build`, and run
   `#print axioms` on the seven `SevenRays.*` theorems to reproduce
   `lean-replay.log`.

## Scope Not Re-Run

Correia's C++ search code and Python search/checkers were not re-run. No human mathematician has yet refereed this check.
