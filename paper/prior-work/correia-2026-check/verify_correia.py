#!/usr/bin/env python3
"""Exact-integer check of Correia's bound-5 S1 seeds for 7^43 and 7^45.

Checks the two seeds of doi:10.5281/zenodo.24867026 (v2.0) against the S1
definition of our paper (canonical word, L >= 2, max <= 5, both endpoints
in [2, 4], reduced numerator 0 < a < 7^n), then replays the classical
1-fold by three independent routes for every requested j and sweeps the
fold lemma over small denominators and all short S1 words.

When -t/--txt is supplied (pdftotext output of Correia's v2.0 preprint PDF),
also verifies that both digit strings, numerators, and denominators appear
verbatim in that text (169 checks). When -t/--txt is omitted, runs all 161
exact-integer seed, doubling, sweep, and necessity checks offline.

Integers only.  Exits non-zero when any check fails.
"""
# Standard Library
import argparse
import hashlib
import itertools
import json
import sys
from math import gcd

BOUND = 7
K = 5

# Transcribed from Correia (2026), v2.0, Section 3 (doi:10.5281/zenodo.24867026).
# When --txt is supplied, `check_txt` confirms each line, numerator, and
# denominator occurs verbatim in the pdftotext output of the fetched PDF.
SEEDS = {
    43: {
        'num': 686910449675497095171700293519969190,
        'den': 2183814375991796599109312252753832343,
        'lines': [
            '35112112442111111521131131311212515111452512451114',
            '24311141121114152241121112412222114251133341111343',
        ],
        'len': 100,
        'ends': (3, 3),
        # Section 4 search data: prefix exponent m, prefix numerator b,
        # multiplier exponent of z and hit t.
        'search': (17, 73173037382640, 9, 6564170),
    },
    45: {
        'num': 22416077890849759739015837091772759830,
        'den': 107006904423598033356356300384937784807,
        'lines': [
            '4132211312112115311224222113511211213112231414414421215',
            '511122151122122121111331432123511211154111315121311113',
        ],
        'len': 109,
        'ends': (4, 3),
        'search': (18, 341124212927233, 9, 27885311),
    },
}


class Checks:
    """Named pass/fail ledger; any failure makes the run exit non-zero."""

    def __init__(self):
        self.rows = []

    def add(self, name, ok, detail=''):
        self.rows.append({'name': name, 'ok': bool(ok), 'detail': detail})
        print(('PASS ' if ok else 'FAIL ') + name
              + (' :: ' + detail if detail else ''))
        return ok

    @property
    def failed(self):
        return [row['name'] for row in self.rows if not row['ok']]


def euclid(a, q):
    """Canonical partial quotients of a/q (0 < a < q) and gcd(a, q)."""
    word = []
    x, y = q, a
    while y:
        d, rem = divmod(x, y)
        word.append(d)
        x, y = y, rem
    return word, x


def first_col(word):
    """(Q, A) with A/Q = [0; word], from the product of M(d) matrices."""
    a, b, c, d = 1, 0, 0, 1
    for x in word:
        a, b, c, d = a * x + b, a, c * x + d, c
    return a, c


def convergent(word):
    """(Q, A) by the bottom-up evaluation, independent of `first_col`."""
    num, den = 0, 1
    for x in reversed(word):
        num, den = den, x * den + num
    return den, num


def fold1(word):
    """Classical 1-fold (u, x) -> (u, x + 1, x - 1, reversed u)."""
    u, x = word[:-1], word[-1]
    return u + [x + 1, x - 1] + u[::-1]


def canonical(word):
    return bool(word) and min(word) >= 1 and word[-1] >= 2


def is_s1(word, k=K):
    return (canonical(word) and len(word) >= 2 and max(word) <= k
            and 2 <= word[0] <= k - 1 and 2 <= word[-1] <= k - 1)


def digest(n):
    return hashlib.sha256(str(n).encode()).hexdigest()


def check_txt(chk, txt):
    """The transcribed seeds occur verbatim in the preprint text."""
    lines = {line.strip() for line in open(txt, encoding='utf-8')}
    body = ' '.join(sorted(lines))
    for c, seed in SEEDS.items():
        for i, line in enumerate(seed['lines']):
            chk.add(f'txt c={c} digit line {i + 1} verbatim', line in lines)
        chk.add(f'txt c={c} numerator verbatim', str(seed['num']) in body)
        chk.add(f'txt c={c} denominator verbatim', str(seed['den']) in body)


def check_seed(chk, c, seed):
    q = BOUND**c
    a = seed['num']
    printed = [int(ch) for ch in ''.join(seed['lines'])]
    word, g = euclid(a, q)
    chk.add(f'seed c={c} denominator is 7^{c}', seed['den'] == q)
    chk.add(f'seed c={c} 0 < a < 7^{c}', 0 < a < q)
    chk.add(f'seed c={c} gcd(a, 7^{c}) = 1', g == 1 and a % BOUND != 0,
            f'gcd={g}')
    chk.add(f'seed c={c} Euclid word equals printed word', word == printed)
    chk.add(f'seed c={c} printed word evaluates to a/7^{c} (matrix)',
            first_col(printed) == (q, a))
    chk.add(f'seed c={c} printed word evaluates to a/7^{c} (bottom-up)',
            convergent(printed) == (q, a))
    chk.add(f'seed c={c} length', len(word) == seed['len'],
            f'L={len(word)}')
    chk.add(f'seed c={c} max partial quotient <= 5', max(word) <= K,
            f'max={max(word)} min={min(word)}')
    chk.add(f'seed c={c} endpoints', (word[0], word[-1]) == seed['ends'],
            f'({word[0]}, {word[-1]})')
    chk.add(f'seed c={c} is S1 at bound 5 (our definition)', is_s1(word))
    m, b, zexp, t = seed['search']
    qm, z = BOUND**m, BOUND**zexp
    eps = (-1)**len(euclid(b, qm)[0])
    chk.add(f'seed c={c} search identity a = z q b + eps t',
            c == 2 * m + zexp and a == z * qm * b + eps * t
            and gcd(b, qm) == 1 and t % BOUND != 0,
            f'm={m} z=7^{zexp} t={t} eps={eps}')
    return word


def check_family(chk, c, word, folds):
    """Replay j = 1..folds by fold, by recurrence and by Euclid."""
    rows = []
    q, a = first_col(word)
    first = word[0]
    for j in range(1, folds + 1):
        length = len(word)
        x = word[-1]
        new = fold1(word)
        new_q, new_a = first_col(new)
        exp = c * 2**j
        tag = f'c={c} j={j} n={exp}'
        chk.add(f'{tag} fold hypotheses 2 <= a_1, a_L <= 4 on parent',
                2 <= word[0] <= 4 and 2 <= x <= 4 and length >= 2,
                f'a_1={word[0]} a_L={x} L={length}')
        chk.add(f'{tag} folded word has denominator 7^{exp}',
                new_q == BOUND**exp and new_q == q * q)
        chk.add(f'{tag} numerator recurrence A q + (-1)^L',
                new_a == a * q + (-1)**length)
        chk.add(f'{tag} bottom-up evaluation agrees',
                convergent(new) == (new_q, new_a))
        chk.add(f'{tag} 0 < A < 7^{exp} and gcd = 1',
                0 < new_a < new_q and gcd(new_a, new_q) == 1
                and new_a % BOUND != 0)
        got, g = euclid(new_a, new_q)
        chk.add(f'{tag} Euclid on (A, 7^{exp}) recovers folded word',
                got == new and g == 1)
        chk.add(f'{tag} length 2L', len(got) == 2 * length,
                f'L={len(got)}')
        chk.add(f'{tag} max partial quotient <= 5', max(got) <= K,
                f'max={max(got)} min={min(got)}')
        chk.add(f'{tag} inserted pair is (a_L + 1, a_L - 1)',
                got[length - 1:length + 1] == [x + 1, x - 1],
                f'{got[length - 1:length + 1]}')
        chk.add(f'{tag} endpoints both equal seed first digit',
                (got[0], got[-1]) == (first, first),
                f'({got[0]}, {got[-1]})')
        chk.add(f'{tag} is S1 at bound 5 (our definition)', is_s1(got))
        rows.append({
            'c': c, 'j': j, 'exponent': exp, 'length': len(got),
            'max': max(got), 'endpoints': [got[0], got[-1]],
            'numerator_digits': len(str(new_a)),
            'numerator_sha256': digest(new_a),
            'numerator': str(new_a) if j <= 2 else None,
            'word': ''.join(map(str, got)) if j <= 2 else None,
        })
        word, q, a = new, new_q, new_a
    return rows


def sweep_lemma(chk, qmax, lmax):
    """Fold identity on all a/q with q <= qmax; S1 closure on short words."""
    cases = bad = s1_cases = s1_bad = 0
    for q in range(2, qmax + 1):
        for a in range(1, q):
            if gcd(a, q) != 1:
                continue
            word, _ = euclid(a, q)
            new = fold1(word)
            cases += 1
            sign = (-1)**len(word)
            if first_col(new) != (q * q, a * q + sign):
                bad += 1
            if is_s1(word):
                s1_cases += 1
                got, g = euclid(a * q + sign, q * q)
                if not (got == new and g == 1 and is_s1(new)
                        and new[0] == new[-1] == word[0]):
                    s1_bad += 1
    chk.add(f'lemma sweep: identity on all reduced a/q, q <= {qmax}',
            bad == 0 and cases > 0, f'cases={cases} bad={bad}')
    chk.add(f'lemma sweep: S1 closure on S1 words with q <= {qmax}',
            s1_bad == 0 and s1_cases > 0,
            f'cases={s1_cases} bad={s1_bad}')
    words = wbad = 0
    for length in range(2, lmax + 1):
        for mid in itertools.product(range(1, K + 1), repeat=length - 2):
            for lo in (2, 3, 4):
                for hi in (2, 3, 4):
                    word = [lo, *mid, hi]
                    q, a = first_col(word)
                    new = fold1(word)
                    got, g = euclid(a * q + (-1)**length, q * q)
                    words += 1
                    if not (got == new and g == 1 and is_s1(new)
                            and new[0] == new[-1] == lo
                            and first_col(new)[0] == q * q):
                        wbad += 1
    chk.add(f'lemma sweep: all S1 bound-5 words of length 2..{lmax}',
            wbad == 0 and words > 0, f'words={words} bad={wbad}')
    # Each hypothesis is needed: drop one and the conclusion fails.
    chk.add('necessity: a_L = 5 creates entry 6', max(fold1([3, 5])) == 6)
    chk.add('necessity: a_L = 1 creates entry 0', min(fold1([3, 1])) == 0)
    chk.add('necessity: a_1 = 1 gives non-canonical last entry 1',
            not canonical(fold1([1, 3])))
    chk.add('necessity: a_1 = 5 fails on the second fold',
            max(fold1(fold1([5, 3]))) == 6)
    return {'fractions': cases, 's1_fractions': s1_cases, 's1_words': words}


def init_parser():
    parser = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    parser.add_argument('-t', '--txt', default=None,
                        help='optional pdftotext output of Correia v2.0 PDF')
    parser.add_argument('-j', '--folds', type=int, default=6,
                        help='number of folds replayed per family')
    parser.add_argument('-q', '--qmax', type=int, default=400,
                        help='largest denominator in the lemma sweep')
    parser.add_argument('-l', '--lmax', type=int, default=7,
                        help='longest S1 word in the exhaustive sweep')
    parser.add_argument('-o', '--outfile', default=None,
                        help='optional JSON receipt output path')
    return parser


def main(argv=None):
    args = init_parser().parse_args(argv)
    chk = Checks()
    if args.txt:
        check_txt(chk, args.txt)
    families = []
    for c, seed in sorted(SEEDS.items()):
        word = check_seed(chk, c, seed)
        families += check_family(chk, c, word, args.folds)
    sweep = sweep_lemma(chk, args.qmax, args.lmax)
    if args.outfile:
        out = {
            'checks': chk.rows,
            'n_checks': len(chk.rows),
            'failed': chk.failed,
            'families': families,
            'sweep': sweep,
            'args': vars(args),
        }
        with open(args.outfile, 'w', encoding='utf-8') as fh:
            json.dump(out, fh, indent=1)
            fh.write('\n')
    print(f'checks={len(chk.rows)} failed={len(chk.failed)}')
    return 1 if chk.failed else 0


if __name__ == '__main__':
    sys.exit(main())
