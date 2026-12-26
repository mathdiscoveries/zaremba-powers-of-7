"""Hermetic exact replay of every computed number in the fifth edition.

Zaremba's conjecture at bound 5 for powers of 7. Integer and Fraction
arithmetic only: no float enters any continued fraction, count, share or
comparison (the Gauss-Kuzmin share is bracketed by exact power comparisons).
Every number that the manuscript prints through a value macro or a generated
table is emitted here, and the Section 1 box runs verbatim, line for line,
inside `instant_box`.

Verified here (ported from the Draft 2 standalone checker):
  1. The S1 bound-5 witnesses for 7^c (odd c up to 41): coprimality, Euclid
     maximum, S1 endpoints, quotient distribution, one-step F_1 doubling to
     7^(2c), and the two-step fold convergent denominators.
  2. The bound-5 witnesses for 7^43: the twisted-fold relation, convergent
     denominators, lengths, endpoint pairs, non-S1 status, and the F_1 fold
     to 7^86 together with the entry 6 created by a second fold.
  3. Smaller bounds: bound-4 S1 and bound-3 S2 witnesses, Komatsu's seeds and
     printed expansions, exhaustive counts for 7^1..7^7, the convention check
     at 7^7, and the exhaustive bound-2 scan at 7^8.
  4. Finite sweeps of the folding lemmas, S1/S2 preservation and bound-6
     closure; four negative-mutation suites.

The figure scripts import this module for the witness tables and `cf_euclid`;
`main()` runs only when executed directly.
"""

# Standard Library
from collections import Counter
from fractions import Fraction
from math import gcd

# First Party
from ouropen_emit import Emitter
from ouropen_emit import format_tex_int

# --- Witness tables (input data; every derived quantity is computed) --------

# S1 bound-5 witnesses for odd powers 7^c: (c, construction tag, numerator).
BOUND5_S1_ODD_WITNESSES = [
    (1, 'komatsu-range', 2),
    (3, 'komatsu-range', 72),
    (5, 'komatsu-range', 3469),
    (7, 'komatsu-range', 187440),
    (9, 'komatsu-range', 8453376),
    (11, 'komatsu-range', 410505146),
    (13, 'search', 25426309987),
    (15, 'search', 995852075430),
    (17, 'search', 73173037382640),
    (19, 'search', 4402150398387787),
    (21, 'search', 207554712365340118),
    (23, 'near-fold', 6170059067117542465),
    (25, 'near-fold', 288665623902836712685),
    (27, 'near-fold', 25474718333286523242163),
    (29, 'near-fold', 872922286595579805281859),
    (31, 'two-step', 41397447227219683289779486),
    (33, 'two-step', 1665414111637194325590308939),
    (35, 'two-step', 118903299791246734296535922530),
    (37, 'two-step', 3897277329654900988945994676548),
    (39, 'two-step', 263487412404315666951444803889837),
    (41, 'two-step', 15859035814871362026134566648355513),
]

# Two-step fold lines: c -> (m, z1, z2, t2) with c = 2 (2m + v7(z1)) + v7(z2).
TWO_STEP_FOLD_META = {
    31: (6, 343, 7, 2),
    33: (6, 343, 343, 117),
    35: (7, 343, 7, 2),
    37: (7, 343, 343, 67),
    39: (8, 49, 343, 184),
    41: (8, 343, 343, 90),
}

TAG_LABELS = {
    'komatsu-range': 'Komatsu range (S1)',
    'search': 'Random search',
    'near-fold': 'Near-fold probe',
}

# Bound-5 witnesses for 7^43, none of them S1:
# (route, parent exponent m, fold exponent j, parent numerator, sign e, t,
#  numerator A, expected length).
BOUND5_N43_WITNESSES = [
    ('a', 17, 9, 39742734097237, 1, 12327656,
     373084134902175310658617589772064157, 101),
    ('a', 17, 9, 39742734097237, 1, 19849320,
     373084134902175310658617589764542493, 99),
    ('a', 17, 9, 39742734097237, 1, 23937338,
     373084134902175310658617589760454475, 101),
    ('a', 17, 9, 39742734097237, -1, 10502010,
     373084134902175310658617589794893823, 97),
    ('a', 17, 9, 39742734097237, -1, 14124694,
     373084134902175310658617589798516507, 99),
    ('a', 17, 9, 39799874804743, 1, 9955324,
     373620542170367167107454431406937883, 101),
    ('a', 17, 9, 39799874804743, 1, 14391371,
     373620542170367167107454431402501836, 97),
    ('a', 17, 9, 39799874804743, 1, 20490173,
     373620542170367167107454431396403034, 90),
    ('a', 17, 9, 39799874804743, -1, 9309052,
     373620542170367167107454431426202259, 99),
    ('a', 17, 9, 39799874804743, -1, 10645608,
     373620542170367167107454431427538815, 99),
    ('a', 17, 9, 39799874804743, -1, 11782117,
     373620542170367167107454431428675324, 100),
    ('a', 17, 9, 39799874804743, -1, 17076426,
     373620542170367167107454431433969633, 93),
    ('a', 17, 9, 39805403248903, 1, 26897867,
     373672440331216950662882611459055180, 102),
    ('a', 17, 9, 39805403248907, 1, 8184957,
     373672440331254500584233202494990686, 99),
    ('a', 17, 9, 39805403248907, 1, 10344714,
     373672440331254500584233202492830929, 97),
    ('a', 17, 9, 39805403248907, 1, 16937331,
     373672440331254500584233202486238312, 102),
    ('a', 17, 9, 39805403248907, 1, 19961227,
     373672440331254500584233202483214416, 101),
    ('a', 17, 9, 39805403248907, -1, 16252835,
     373672440331254500584233202519428478, 94),
    ('a', 17, 9, 39838170377787, 1, 10363520,
     373980041109336670465608978187855243, 96),
    ('a', 17, 9, 39838170377787, 1, 28517105,
     373980041109336670465608978169701658, 90),
    ('a', 17, 9, 39838170377787, -1, 17938736,
     373980041109336670465608978216157499, 97),
    ('a', 17, 9, 39838170377791, 1, 8798847,
     373980041109374220386959569206642512, 93),
    ('a', 17, 9, 39838170377791, 1, 11917851,
     373980041109374220386959569203523508, 92),
    ('a', 17, 9, 39838170377791, -1, 11591985,
     373980041109374220386959569227033344, 98),
    ('a', 17, 9, 39838170377791, -1, 13455870,
     373980041109374220386959569228897229, 90),
    ('a', 17, 9, 39917344154725, -1, 8581507,
     374723283383599454688621061206123032, 100),
    ('a', 17, 9, 39917344154725, -1, 20364233,
     374723283383599454688621061217905758, 100),
    ('a', 17, 9, 39917344154725, -1, 23967775,
     374723283383599454688621061221509300, 94),
    ('a', 17, 9, 39917344154725, -1, 25471582,
     374723283383599454688621061223013107, 92),
    ('a', 17, 9, 39917344154725, 1, 7651488,
     374723283383599454688621061189890037, 100),
    ('a', 17, 9, 40027751623477, -1, 27474771,
     375759731325638313531304976649596344, 96),
    ('a', 17, 9, 40027751623477, 1, 10143353,
     375759731325638313531304976611978220, 97),
    ('a', 17, 9, 40027751623477, 1, 12943788,
     375759731325638313531304976609177785, 102),
    ('a', 17, 9, 40027751623477, 1, 13111894,
     375759731325638313531304976609009679, 102),
    ('b', 18, 7, 278445457097776, 1, 270497,
     373414464801816218593428615940034735, 100),
    ('b', 18, 7, 279408980172092, -1, 327800,
     374706615361103556585496094570006044, 100),
    ('b', 18, 7, 279540896113421, -1, 149724,
     374883523690453311195046466086580471, 105),
    ('b', 18, 7, 279954157402704, -1, 268903,
     375437735437232614496169626113851031, 100),
    ('b', 18, 7, 281304954043364, -1, 211270,
     377249246423569241502235871836806018, 105),
    ('b', 18, 7, 281372748103136, 1, 452364,
     377340162909729093873275691645178388, 102),
    ('b', 18, 7, 281983742066756, -1, 245957,
     378159547741143982060504320712518049, 111),
    ('b', 18, 7, 282068202166201, 1, 343346,
     378272814530123369418509469492680861, 98),
    ('b', 18, 7, 282340225830959, 1, 587998,
     378637616930736313613299671584095915, 97),
    ('b', 18, 7, 282599820584817, 1, 403700,
     378985751308964668400397016134843619, 98),
    ('b', 18, 7, 283884518017236, 1, 193199,
     380708618721344656563041105056116253, 100),
    ('b', 18, 7, 283884518017236, -1, 159296,
     380708618721344656563041105056468748, 105),
    ('b', 18, 7, 283972085344434, 1, 452316,
     380826052515957741194320059239105922, 101),
]
N43_EXPONENT = 43

# Bound-4 S1 witnesses (odd c up to 17; c = 17 reuses the S1 bound-3 seed) and
# bound-3 witnesses (odd c from 3 to 15 in S2, plus c = 17 in S1); Komatsu's
# seeds 5/7 and 30/49 cover c = 1 at bound 3.
BOUND4_S1_ODD_WITNESSES = [
    (1, 2),
    (3, 90),
    (5, 4397),
    (7, 229435),
    (9, 15353104),
    (11, 895227286),
    (13, 42583757710),
    (15, 1271091970240),
    (17, 96358713938786),
]
BOUND3_ODD_WITNESSES = [
    (3, 'S2', 198),
    (5, 'S2', 9423),
    (7, 'S2', 459782),
    (9, 'S2', 23244491),
    (11, 'S2', 1205149989),
    (13, 'S2', 59478693243),
    (15, 'S2', 2934154380156),
    (17, 'S1', 96358713938786),
]
KOMATSU_SEEDS = [(5, 1), (30, 2)]
EXPECTED_NONCANON_BOUND2_COUNTS = {
    1: 3, 2: 4, 3: 4, 4: 3, 5: 7, 6: 3, 7: 0, 8: 4,
}

# Every expansion for a power of 7 printed in Komatsu (2005): (a, n, word).
KOMATSU_2005_EXPANSIONS = [
    (5, 1, [1, 2, 2]),
    (30, 2, [1, 1, 1, 1, 2, 1, 2]),
    (1469, 4, [1, 1, 1, 1, 2, 1, 3, 1, 1, 2, 1, 1, 2]),
    (1471, 4, [1, 1, 1, 1, 2, 1, 1, 3, 1, 2, 1, 1, 2]),
    (3531870, 8, [1, 1, 1, 1, 2, 1, 1, 3, 1, 2, 1, 1, 3, 1, 1, 1, 2, 1, 3,
                  1, 1, 2, 1, 1, 2]),
    (3531872, 8, [1, 1, 1, 1, 2, 1, 1, 3, 1, 2, 1, 1, 1, 3, 1, 1, 2, 1, 3,
                  1, 1, 2, 1, 1, 2]),
    (199, 3, [1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 2]),
    (9861, 5, [1, 1, 2, 2, 1, 1, 1, 1, 2, 1, 2, 1, 2, 1, 1, 2]),
    (475635, 7, [1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 3, 2, 1, 1, 1, 2, 1, 2, 1, 2,
                 1, 2]),
    (23670145, 9, [1, 1, 2, 2, 1, 1, 2, 1, 2, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1,
                   1, 2, 1, 2, 1, 1, 2, 1, 1, 2]),
    (1141612802, 11, [1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 2, 2, 2, 2, 2, 1, 1,
                      1, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1, 2, 1, 2]),
]

# Regression targets for the exhaustive census of 7^1..7^7 (Draft 2 values):
# n -> (units, k <= 2, k <= 3, k <= 4, k <= 5). The printed numbers are the
# freshly computed ones; these targets only guard against silent drift.
EXPECTED_CENSUS = {
    1: (6, 1, 4, 4, 4),
    2: (42, 4, 8, 13, 16),
    3: (294, 4, 12, 31, 55),
    4: (2058, 1, 36, 102, 216),
    5: (14406, 5, 52, 271, 784),
    6: (100842, 1, 162, 968, 3054),
    7: (705894, 0, 278, 3337, 11693),
}
EXPECTED_BOUND2_AT_7_8 = [2119048, 2202689, 3562112, 3645753]

# Finite sweep ranges (inputs, printed through input_param values).
FOLD_Q_MAX = 40
FOLD_Z_MAX = 9
TWIST_Q_MAX = 25
TWIST_Z_MAX = 7
CLOSURE_N_MAX = 64
CENSUS_N_MAX = 7
SCAN_N = 8


# --- Exact continued-fraction primitives --------------------------------------

def cf_euclid(a, q):
    """Canonical partial quotients [a_1, ..., a_L] of a/q for 0 < a < q."""
    if not 0 < a < q:
        raise ValueError(f'fraction out of range: {a}/{q}')
    out = []
    x, y = q, a
    while y:
        out.append(x // y)
        x, y = y, x % y
    return out


def cf_value(word):
    """Exact value [0; word]."""
    val = Fraction(0)
    for c in reversed(word):
        val = Fraction(1, c + val)
    return val


def convergent_denoms(word):
    """Convergent denominators q_1, ..., q_L of [0; word]."""
    q_prev, q_curr = 0, 1
    out = []
    for c in word:
        q_prev, q_curr = q_curr, c * q_curr + q_prev
        out.append(q_curr)
    return out


def normalize_zeros(word):
    """Zero-merging rule (..., x, 0, y, ...) -> (..., x + y, ...)."""
    out = []
    for c in word:
        if out and out[-1] == 0:
            out.pop()
            out[-1] += c
        else:
            out.append(c)
    return out


def canonicalize(word):
    """Merge zeros, then fold a trailing 1 into the entry before it."""
    w = normalize_zeros(word)
    while len(w) > 1 and w[-1] == 1:
        w = w[:-2] + [w[-2] + 1]
    return w


def other_expansion(word):
    """Non-canonical expansion (..., a_L - 1, 1) of a canonical word."""
    return word[:-1] + [word[-1] - 1, 1]


def fold_word(word, z):
    """Classical z-fold F_z(w) = (w, z - 1, 1, a_r - 1, a_{r-1}, ..., a_1)."""
    return normalize_zeros(word + [z - 1, 1, word[-1] - 1] + word[-2::-1])


def is_s1(word, k):
    """Shape S1 at bound k: length >= 2, max <= k, end entries in [2, k-1]."""
    return (len(word) >= 2 and max(word) <= k and 2 <= word[0] <= k - 1
            and 2 <= word[-1] <= k - 1)


def is_s2(word, k):
    """Komatsu's shape S2 at bound k >= 3: (1, 1, ..., 2), length >= 3."""
    return (k >= 3 and len(word) >= 3 and word[0] == 1 and word[1] == 1
            and word[-1] == 2 and max(word) <= k)


def v7(n):
    """7-adic valuation of a positive integer."""
    out = 0
    while n % 7 == 0:
        n //= 7
        out += 1
    return out


def max_quotient_capped(a, q, cap):
    """Largest Euclid quotient of a/q, stopping early once it exceeds cap."""
    mx = 0
    x, y = q, a
    while y:
        qt = x // y
        if qt > mx:
            mx = qt
            if mx > cap:
                return mx
        x, y = y, x % y
    return mx


def noncanonical_bound2(a, q):
    """True if the expansion of a/q ending in 1 has every entry <= 2."""
    x, y = q, a
    while y:
        qt, rem = divmod(x, y)
        if rem == 0:
            # Last canonical entry a_L becomes (a_L - 1, 1).
            return qt <= 3
        if qt > 2:
            return False
        x, y = y, rem
    return True


def tenths(num, den):
    """Percentage 100 num / den rounded half up to one decimal, as text."""
    scaled = Fraction(1000 * num, den) + Fraction(1, 2)
    whole = scaled.numerator // scaled.denominator
    return f'{whole // 10}.{whole % 10}'


def group(n):
    """Integer with {,} thousands grouping from 1,000 upward (table style)."""
    return format_tex_int(n) if n < 1000 else '{,}'.join(
        format(n, ',').split(','))


def decimal5(num, den):
    """Fraction num / den rounded half up to five decimals, as text."""
    scaled = Fraction(100000 * num, den) + Fraction(1, 2)
    whole = scaled.numerator // scaled.denominator
    return f'{whole // 100000}.{whole % 100000:05d}'


def log_ratio_ge(r, big_r, p, q):
    """Exact test of log(r) / log(R) >= p / q for 1 < r < R and p, q >= 0."""
    return r**q >= big_r**p


def gk_conditioned_share(k, bound):
    """Gauss-Kuzmin mass of digit k conditioned on {1..bound}: (r, R).

    The share is log(r) / log(R) with r = 1 + 1 / (k (k + 2)) and R the
    telescoped product of the same ratios for 1..bound.
    """
    r = 1 + Fraction(1, k * (k + 2))
    big_r = Fraction(1)
    for d in range(1, bound + 1):
        big_r *= 1 + Fraction(1, d * (d + 2))
    return r, big_r


def gk_tenths(k, bound):
    """Conditioned Gauss-Kuzmin share of k in percent to one decimal (exact)."""
    r, big_r = gk_conditioned_share(k, bound)
    lo, hi = 0, 1000
    while hi - lo > 1:  # largest m with share >= m / 1000
        mid = (lo + hi) // 2
        if log_ratio_ge(r, big_r, mid, 1000):
            lo = mid
        else:
            hi = mid
    if log_ratio_ge(r, big_r, 2 * lo + 1, 2000):
        lo += 1
    return f'{lo // 10}.{lo % 10}'


def share_exceeds_gk(count, total, k, bound):
    """Exact test count / total > conditioned Gauss-Kuzmin share of k."""
    r, big_r = gk_conditioned_share(k, bound)
    return big_r**count > r**total


def quotient_hist(words):
    """Partial-quotient histogram (digits 1..5) of a list of words."""
    hist = Counter()
    for w in words:
        hist.update(w)
    return hist


# --- Section 1 box -------------------------------------------------------------

def instant_box():
    """Section 1 box, verbatim line for line; returns its two words."""
    def cf(a, q):
        w = []
        while a:
            w.append(q // a); a, q = q % a, a
        return w
    a41 = 15859035814871362026134566648355513
    w41 = cf(a41, 7**41)
    assert max(w41) <= 5 and 2 <= w41[0] <= 4 and 2 <= w41[-1] <= 4
    a43 = 373620542170367167107454431396403034
    w43 = cf(a43, 7**43)
    assert len(w41) == 90 and len(w43) == 90
    assert max(w43) <= 5 and w43[0] == 5
    return w41, w43


def check_instant_box(e):
    """Run the box and tie its witnesses to the tables."""
    w41, w43 = instant_box()
    last_c, _, last_a = BOUND5_S1_ODD_WITNESSES[-1]
    shortest = min(BOUND5_N43_WITNESSES, key=lambda r: (r[7], r[6]))
    e.check('box_matches_tables',
            w41 == cf_euclid(last_a, 7**last_c)
            and w43 == cf_euclid(shortest[6], 7**N43_EXPONENT))


# --- 1. Bound-5 S1 witnesses -----------------------------------------------------

def s1_method_label(c, tag):
    if tag == 'two-step':
        m, z1, z2, _ = TWO_STEP_FOLD_META[c]
        return f'Two-step fold ($m={m}$; ${z1}, {z2}$)'
    return TAG_LABELS[tag]


def run_bound5_s1(e):
    """Verify the S1 witnesses and emit Table 1 and the S1 statistics."""
    cs = [c for c, _, _ in BOUND5_S1_ODD_WITNESSES]
    e.check('s1_odd_parts_consecutive',
            cs == list(range(1, cs[-1] + 1, 2)))
    rows = []
    words = []
    for c, tag, a in BOUND5_S1_ODD_WITNESSES:
        q = 7**c
        w = cf_euclid(a, q)
        e.check(f's1_c{c}_valid',
                gcd(a, q) == 1 and cf_value(w) == Fraction(a, q)
                and max(w) <= 5 and is_s1(w, 5))
        f1 = fold_word(w, 1)
        v1 = cf_value(f1)
        e.check(f's1_c{c}_doubling',
                f1 == canonicalize(f1) and is_s1(f1, 5)
                and f1[0] == w[0] and f1[-1] == w[0]
                and v1 == Fraction(a, q) + Fraction((-1)**len(w), q * q)
                and v1.denominator == 7**(2 * c))
        if tag == 'two-step':
            m, z1, z2, _ = TWO_STEP_FOLD_META[c]
            mid = 2 * m + v7(z1)
            denoms = set(convergent_denoms(w))
            e.check(f's1_c{c}_two_step',
                    2 * mid + v7(z2) == c and 7**m in denoms
                    and 7**mid in denoms)
        words.append(w)
        rows.append(f'{c} & {s1_method_label(c, tag)} & {len(w)} & '
                    f'$({w[0]}, {w[-1]})$ & {max(w)} & '
                    f'\\texttt{{{a}}} \\\\')
    e.emit_table('s1_witnesses_table', '\n'.join(rows))
    e.emit('n_s1', len(words), note='S1 bound-5 witnesses (odd c <= 41)')
    e.emit('s1_c_max', cs[-1], note='Largest odd part with an S1 witness')
    e.emit('s1_twostep_count',
           sum(1 for _, tag, _ in BOUND5_S1_ODD_WITNESSES
               if tag == 'two-step'),
           note='Rows built by two-step twisted folds')
    for tag, key in (('komatsu-range', 'komatsu'), ('search', 'search'),
                     ('near-fold', 'nearfold'), ('two-step', 'twostep')):
        tag_cs = [c for c, t, _ in BOUND5_S1_ODD_WITNESSES if t == tag]
        e.check(f's1_{key}_range_contiguous',
                tag_cs == list(range(tag_cs[0], tag_cs[-1] + 1, 2)))
        if key != 'komatsu':
            e.emit(f'{key}_c_lo', tag_cs[0],
                   note=f'Smallest odd part built by method {tag}')
        if key != 'twostep':
            e.emit(f'{key}_c_hi', tag_cs[-1],
                   note=f'Largest odd part built by method {tag}')
    hist = quotient_hist(words)
    total = sum(len(w) for w in words)
    e.check('s1_hist_total', sum(hist[d] for d in range(1, 6)) == total)
    e.emit('s1_q_total', total, note='Partial quotients over S1 witnesses')
    e.emit('s1_p1', tenths(hist[1], total),
           note='Percent of S1 quotients equal to 1')
    return words


# --- 2. Bound-5 witnesses for 7^43 --------------------------------------------

def run_bound5_n43(e):
    """Verify the n = 43 witnesses, the fold to 7^86 and emit Table 2."""
    q43 = 7**N43_EXPONENT
    words = []
    seen = set()
    route_rows = {'a': [], 'b': []}
    parents = {'a': set(), 'b': set()}
    end_pairs = Counter()
    s1_count = 0
    for row in BOUND5_N43_WITNESSES:
        route, pexp, j, pnum, sign, t, a, exp_len = row
        w = cf_euclid(a, q43)
        denoms = set(convergent_denoms(w))
        e.check(f'n43_{a}_valid',
                2 * pexp + j == N43_EXPONENT and gcd(a, q43) == 1
                and a not in seen
                and a == pnum * 7**(pexp + j) - sign * t
                and len(w) == exp_len and max(w) <= 5
                and cf_value(w) == Fraction(a, q43)
                and 7**8 in denoms and 7**pexp in denoms
                and Fraction(1, 6) < Fraction(pnum, 7**pexp) < Fraction(1, 5))
        seen.add(a)
        s1_count += is_s1(w, 5)
        route_rows[route].append(row)
        parents[route].add(pnum)
        end_pairs[(w[0], w[-1])] += 1
        words.append(w)
    lengths = sorted(len(w) for w in words)
    e.check('n43_all_start_5', all(w[0] == 5 for w in words))
    e.emit('n43_count', len(words), note='Bound-5 witnesses for 7^43')
    e.emit_ratio('n43_s1', s1_count, len(words),
                 note='S1 witnesses among the n = 43 witnesses')
    for r in ('a', 'b'):
        e.emit(f'route_{r}_count', len(route_rows[r]),
               note=f'Witnesses on route {r}')
        e.emit(f'route_{r}_parents', len(parents[r]),
               note=f'Distinct parent numerators on route {r}')
    e.emit('n43_len_min', lengths[0], note='Shortest n = 43 witness')
    e.emit('n43_len_max', lengths[-1], note='Longest n = 43 witness')
    e.check('n43_len_odd_count', len(lengths) % 2 == 1)
    for (a1, al), cnt in sorted(end_pairs.items()):
        e.emit(f'ep{a1}{al}', cnt, note=f'Endpoint pair ({a1}, {al})')

    # One F_1 fold to 7^86 from every witness with a_L <= 4; a second F_1
    # fold creates the entry 6.
    n86 = 0
    for w in words:
        if w[-1] <= 4:
            f1 = fold_word(w, 1)
            v86 = cf_value(f1)
            f2 = fold_word(f1, 1)
            e.check(f'n86_fold_{n86}',
                    f1 == canonicalize(f1) and max(f1) <= 5 and f1[-1] == 5
                    and v86.denominator == 7**(2 * N43_EXPONENT)
                    and max(f2) == 6)
            n86 += 1
    e.emit('n86_count', n86, note='n = 43 witnesses folding to 7^86')

    table = []
    for r in ('a', 'b'):
        best = min(route_rows[r], key=lambda x: (x[7], x[6]))
        _, pexp, j, _, _, t, a, length = best
        w = cf_euclid(a, q43)
        table.append(f'Route ${r}$ (shortest of {len(route_rows[r])}) & '
                     f'$7^{{{pexp}}}$ & $7^{{{j}}}$ & ${format_tex_int(t)}$ & '
                     f'${length}$ & $({w[0]}, {w[-1]})$ & '
                     f'\\texttt{{{a}}} \\\\')
    e.emit_table('n43_table', '\n'.join(table))

    hist = quotient_hist(words)
    total = sum(lengths)
    e.check('n43_hist_total', sum(hist[d] for d in range(1, 6)) == total)
    e.emit('n43_q_total', total, note='Partial quotients over n = 43')
    e.emit('n43_p1', tenths(hist[1], total),
           note='Percent of n = 43 quotients equal to 1')
    return words


def run_gauss_kuzmin(e, s1_words, n43_words):
    """Compare both quotient profiles with conditioned Gauss-Kuzmin shares."""
    for label, words in (('s1', s1_words), ('n43', n43_words)):
        hist = quotient_hist(words)
        total = sum(len(w) for w in words)
        e.check(f'{label}_less_weight_on_1',
                not share_exceeds_gk(hist[1], total, 1, 5))
        e.check(f'{label}_more_weight_on_3_4_5',
                all(share_exceeds_gk(hist[d], total, d, 5)
                    for d in (3, 4, 5)))
    e.emit('gk_p1', gk_tenths(1, 5),
           note='Gauss-Kuzmin share of 1 given digits 1..5 (percent)')


# --- 3. Smaller bounds, Komatsu, exhaustive census ---------------------------

def run_smaller_bounds(e):
    """Verify bound-4 S1 and bound-3 S2 witnesses and emit Table 3."""
    b4_rows = []
    for c, a in BOUND4_S1_ODD_WITNESSES:
        q = 7**c
        w = cf_euclid(a, q)
        f1 = fold_word(w, 1)
        e.check(f'b4_c{c}',
                gcd(a, q) == 1 and is_s1(w, 4) and is_s1(f1, 4)
                and cf_value(f1).denominator == 7**(2 * c))
        b4_rows.append((c, len(w), a))
    seed_words = []
    for a, n in KOMATSU_SEEDS:
        seed_words.append(cf_euclid(a, 7**n))
    e.check('komatsu_seed_5_7', max(seed_words[0]) <= 3)
    e.check('komatsu_seed_30_49', is_s2(seed_words[1], 3))
    f1_seed = canonicalize(fold_word(seed_words[1], 1))
    e.check('komatsu_seed_doubles',
            is_s2(f1_seed, 3) and cf_value(f1_seed).denominator == 7**4)
    b3_rows = []
    for c, kind, a in BOUND3_ODD_WITNESSES:
        q = 7**c
        w = cf_euclid(a, q)
        f1 = canonicalize(fold_word(w, 1))
        shape_ok = (is_s2(w, 3) and is_s2(f1, 3)) if kind == 'S2' else (
            is_s1(w, 3) and is_s1(f1, 3))
        e.check(f'b3_c{c}',
                gcd(a, q) == 1 and max(w) <= 3 and shape_ok
                and cf_value(f1).denominator == 7**(2 * c))
        b3_rows.append((c, kind, len(w), a))
    for a, n, word in KOMATSU_2005_EXPANSIONS:
        e.check(f'komatsu_{a}',
                gcd(a, 7**n) == 1 and cf_euclid(a, 7**n) == word
                and max(word) <= 3)
    e.emit('n_komatsu', len(KOMATSU_2005_EXPANSIONS),
           note='Expansions for powers of 7 printed in Komatsu (2005)')

    b4_frontier = b4_rows[-1][0]
    b3_frontier = b3_rows[-1][0]
    b4_next_uncovered = b4_frontier + 2
    b3_next_uncovered = b3_frontier + 2
    assert b4_frontier == 17 and b3_frontier == 17
    assert b4_next_uncovered == 19 and b3_next_uncovered == 19
    e.emit('b4_lean_frontier', b4_frontier,
           note='Lean-verified odd-part frontier at bound 4')
    e.emit('b3_lean_frontier', b3_frontier,
           note='Lean-verified odd-part frontier at bound 3')
    e.emit('small_bounds_first_uncovered', b3_next_uncovered,
           note='Least odd part not covered by our bound-3/bound-4 constructions')
    seed_lens = ', '.join(str(len(w)) for w in seed_words)
    seed_cells = ', '.join(f'\\texttt{{{a}}} ($7^{n}$)'
                           for a, n in KOMATSU_SEEDS)
    rows = []
    for i, (c, length, a) in enumerate(b4_rows):
        left = f'{c} & {length} & \\texttt{{{a}}}'
        if i == 0:
            right = f'$1^*$ & {seed_lens} & {seed_cells}'
        else:
            c3, k3, l3, a3 = b3_rows[i - 1]
            right = f'{c3} & {l3} & \\texttt{{{a3}}}'
        rows.append(f'{left} & {right} \\\\')
    rows.append('\\midrule')
    rows.append(
        f'\\multicolumn{{3}}{{@{{}}l}}{{\\emph{{Lean:}} $c \\le {b4_frontier}$; '
        f'\\emph{{next:}} ${b4_next_uncovered}$}} & '
        f'\\multicolumn{{3}}{{l@{{}}}}{{\\emph{{Lean:}} $c \\le {b3_frontier}$; '
        f'\\emph{{next:}} ${b3_next_uncovered}$}} \\\\'
    )
    e.emit_table('small_bounds_table', '\n'.join(rows))


def census(n):
    """Exhaustive counts (units, k<=2, k<=3, k<=4, k<=5) for q = 7^n."""
    q = 7**n
    counts = [0, 0, 0, 0, 0]
    for a in range(1, q):
        if a % 7 == 0:
            continue
        counts[0] += 1
        mx = max_quotient_capped(a, q, 5)
        for idx, k in enumerate((2, 3, 4, 5), start=1):
            if mx <= k:
                counts[idx] += 1
    return tuple(counts)


def run_census(e):
    """Exhaustive census of 7^1..7^7, convention check for 7^1..7^8, and the 7^8 scan."""
    rows = []
    noncanon_counts = {}
    for n in range(1, CENSUS_N_MAX + 1):
        units, c2, c3, c4, c5 = census(n)
        e.check(f'census_7_{n}', (units, c2, c3, c4, c5)
                == EXPECTED_CENSUS[n])
        q = 7**n
        nied = sum(1 for a in range(1, q)
                   if a % 7 and noncanonical_bound2(a, q))
        noncanon_counts[n] = nied
        e.check(f'convention_check_7_{n}',
                nied == EXPECTED_NONCANON_BOUND2_COUNTS[n]
                and (nied > 0) == (c2 > 0))
        c2_tex = f'\\textbf{{{c2}}}' if c2 == 0 else str(c2)
        rows.append(f'{n} & ${group(units)}$ & {c2_tex} & {c3} & '
                    f'${group(c4)}$ & ${group(c5)}$ & '
                    f'${decimal5(c5, units)}$ \\\\')
        if n == CENSUS_N_MAX:
            e.emit('units7', units, note='Units modulo 7^7')
            e.emit('census_nmax', n, note='input_param: census range')
    e.emit_table('exhaustive_table', '\n'.join(rows))

    q8 = 7**SCAN_N
    good = [a for a in range(1, q8)
            if a % 7 and max_quotient_capped(a, q8, 2) <= 2]
    nied8 = sum(1 for a in range(1, q8)
                if a % 7 and noncanonical_bound2(a, q8))
    noncanon_counts[SCAN_N] = nied8
    assert nied8 == EXPECTED_NONCANON_BOUND2_COUNTS[SCAN_N]
    assert all((noncanon_counts[k] > 0) == ((k != 7)) for k in range(1, SCAN_N + 1))
    e.check('convention_check_7_8',
            nied8 == EXPECTED_NONCANON_BOUND2_COUNTS[SCAN_N]
            and (nied8 > 0) == (len(good) > 0))
    units8 = q8 - q8 // 7
    e.check('bound2_scan_7_8', good == EXPECTED_BOUND2_AT_7_8)
    e.emit('b2_count8', len(good), note='Bound-2 numerators of 7^8')
    e.emit('units8', units8, note='Units modulo 7^8')
    e.emit('b2_list8', ', '.join(str(a) for a in good),
           tex=', '.join(format_tex_int(a) for a in good),
           note='The bound-2 numerators of 7^8')


# --- 4. Finite sweeps -----------------------------------------------------------

def run_sweeps(e):
    """Folding lemma, twisted folds, S1/S2 preservation, bound-6 closure."""
    fold_cases = 0
    for q in range(2, FOLD_Q_MAX + 1):
        for a in range(1, q):
            if gcd(a, q) != 1:
                continue
            base = cf_euclid(a, q)
            for w in (base, other_expansion(base)):
                for z in range(1, FOLD_Z_MAX + 1):
                    out = fold_word(w, z)
                    val = cf_value(out)
                    want = Fraction(a, q) + Fraction((-1)**len(w), z * q * q)
                    ok = (min(out) >= 1 and val == want
                          and val.denominator == z * q * q)
                    if w[-1] >= 2:
                        top = (max(max(w), z - 1) if z >= 2
                               else max(w[:-1] + [w[-1] + 1]))
                        ok = ok and max(out) == top
                    if not ok:
                        e.check(f'fold_q{q}_a{a}_z{z}', False)
                    fold_cases += 1

    shape_cases = 0
    for q in range(2, FOLD_Q_MAX + 1):
        for a in range(1, q):
            if gcd(a, q) != 1:
                continue
            w = cf_euclid(a, q)
            for k in (3, 4, 5):
                if is_s1(w, k):
                    for z in range(1, k + 2):
                        out = fold_word(w, z)
                        ok = (out == canonicalize(out) and is_s1(out, k)
                              and out[0] == w[0] and out[-1] == w[0]
                              and cf_value(out).denominator == z * q * q)
                        if not ok:
                            e.check(f's1_pres_q{q}_a{a}_k{k}_z{z}', False)
                        shape_cases += 1
                if is_s2(w, k):
                    out = canonicalize(fold_word(w, 1))
                    if not (is_s2(out, k)
                            and cf_value(out).denominator == q * q):
                        e.check(f's2_pres_q{q}_a{a}_k{k}', False)
                    shape_cases += 1

    tf_cases = 0
    for q in range(2, TWIST_Q_MAX + 1):
        for a in range(1, q):
            if gcd(a, q) != 1:
                continue
            base = cf_euclid(a, q)
            for w in (base, other_expansion(base)):
                if len(w) >= 2:
                    q_prev = convergent_denoms(w)[-2]
                    p_prev = cf_value(w[:-1]).numerator
                else:
                    q_prev, p_prev = 1, 0
                e_sign = a * q_prev - p_prev * q
                r_rev = Fraction(q_prev, q)
                for z in range(2, TWIST_Z_MAX + 1):
                    for t in range(1, z):
                        if (Fraction(t) >= Fraction(z) / (1 + r_rev)
                                or gcd(t, z * q) != 1):
                            continue
                        big_a = a * z * q - t * e_sign
                        u = cf_euclid(t * q, z * q - t * q_prev)
                        val = cf_value(w + u)
                        ok = (e_sign in (-1, 1)
                              and val == Fraction(big_a, z * q * q)
                              and val.denominator == z * q * q
                              and u[0] == (z * q - t * q_prev) // (t * q))
                        if not ok:
                            e.check(f'twist_q{q}_a{a}_z{z}_t{t}', False)
                        tf_cases += 1

    words = {1: [3, 2]}
    for n in range(2, CLOSURE_N_MAX + 1):
        words[n] = fold_word(words[n // 2], 1 if n % 2 == 0 else 7)
    closure_ok = sum(1 for n, w in words.items()
                     if w == canonicalize(w) and is_s1(w, 6)
                     and cf_value(w).denominator == 7**n)
    e.check('bound6_closure', closure_ok == len(words))
    e.check('sweeps_complete', fold_cases > 0 and tf_cases > 0
            and shape_cases > 0 and len(words) == CLOSURE_N_MAX)
    e.emit('fold_cases', fold_cases, note='Classical-fold sweep cases')
    e.emit('shape_cases', shape_cases, note='S1/S2 preservation cases')
    e.emit('tf_cases', tf_cases, note='Twisted-fold sweep cases')
    e.emit('fold_qmax', FOLD_Q_MAX, note='input_param: largest q, folds')
    e.emit('fold_zmax', FOLD_Z_MAX, note='input_param: largest z, folds')
    e.emit('tf_qmax', TWIST_Q_MAX, note='input_param: largest q, twists')
    e.emit('tf_zmax', TWIST_Z_MAX, note='input_param: largest z, twists')
    e.emit('b6_nmax', CLOSURE_N_MAX, note='input_param: closure range')
    e.emit_ratio('b6_ratio', closure_ok, len(words),
                 note='Exponents with a bound-6 S1 witness from 2/7')


# --- 5. Negative-mutation controls -------------------------------------------

def run_mutations(e):
    """Planted faults that the checker must reject."""
    s1 = BOUND5_S1_ODD_WITNESSES
    coprime = sum(1 for c, _, a in s1 if gcd((7 * a) % 7**c, 7**c) != 1)
    f7 = 0
    for c, _, a in s1:
        out = fold_word(cf_euclid(a, 7**c), 7)
        e.check(f'mut_f7_c{c}_denominator',
                cf_value(out).denominator == 7**(2 * c + 1))
        f7 += max(out) == 6
    q43 = 7**N43_EXPONENT
    n43 = 0
    for row in BOUND5_N43_WITNESSES:
        mut = row[6] + 7
        e.check(f'mut_n43_{row[6]}_coprime', gcd(mut, q43) == 1)
        n43 += max(cf_euclid(mut, q43)) > 5
    shifted = [(c, a) for c, _, a in s1 if c > 1]
    s1_shift = 0
    for c, a in shifted:
        w = cf_euclid(a + 7, 7**c)
        s1_shift += max(w) > 5 or not is_s1(w, 5)
    e.check('mutations_all_caught',
            coprime == len(s1) and f7 == len(s1)
            and n43 == len(BOUND5_N43_WITNESSES) and s1_shift == len(shifted))
    e.emit_ratio('mut_coprime', coprime, len(s1),
                 note='Coprimality faults caught')
    e.emit_ratio('mut_f7', f7, len(s1), note='F_7 folds creating entry 6')
    e.emit_ratio('mut_n43', n43, len(BOUND5_N43_WITNESSES),
                 note='Shifted n = 43 numerators breaking bound 5')
    e.emit_ratio('mut_s1', s1_shift, len(shifted),
                 note='Shifted S1 numerators breaking bound 5 or S1')


# --- 6. Independent exact-arithmetic check of Correia (2026) S1 seeds --------

CORREIA_2026_S1_SEEDS = [
    (43, 686910449675497095171700293519969190, 100, (3, 3)),
    (45, 22416077890849759739015837091772759830, 109, (4, 3)),
]


def run_correia_seeds(e):
    """Independently verify Correia (2026) S1 bound-5 seeds for 7^43 and 7^45."""
    for c, a, exp_len, exp_ends in CORREIA_2026_S1_SEEDS:
        q = 7**c
        w = cf_euclid(a, q)
        f1 = fold_word(w, 1)
        f2 = fold_word(f1, 1)
        e.check(
            f'correia2026_c{c}_s1_and_two_folds',
            gcd(a, q) == 1
            and len(w) == exp_len
            and (w[0], w[-1]) == exp_ends
            and is_s1(w, 5)
            and cf_value(w) == Fraction(a, q)
            and f1 == canonicalize(f1)
            and is_s1(f1, 5)
            and cf_value(f1).denominator == 7**(2 * c)
            and f2 == canonicalize(f2)
            and is_s1(f2, 5)
            and cf_value(f2).denominator == 7**(4 * c),
        )


# --- 7. Edition 5 bound-3 seed word replay (7^15 S2 and 7^17 S1, in Lean 4) --

BOUND3_EXTRA_WORDS = [
    (15, 'S2', [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
                3, 1, 3, 1, 1, 1, 2, 2, 3, 2, 1, 3, 2, 3, 2, 1, 1, 2, 2, 3, 2, 3, 2]),
    (17, 'S1', [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2,
                1, 1, 2, 1, 2, 3, 3, 1, 3, 3, 2, 1, 3, 2, 1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 1, 3, 1, 2, 3, 1, 2]),
]


def run_bound3_extra_witnesses(e):
    """Cross-check explicit bound-3 S2/S1 words for 7^15 and 7^17 (formalized in Lean 4)."""
    for c, kind, w in BOUND3_EXTRA_WORDS:
        frac = cf_value(w)
        a, q = frac.numerator, frac.denominator
        f1 = canonicalize(fold_word(w, 1))
        shape_ok = is_s2(w, 3) and is_s2(f1, 3) if kind == 'S2' else is_s1(w, 3) and is_s1(f1, 3)
        e.check(
            f'bound3_extra_c{c}_{kind.lower()}',
            q == 7**c
            and gcd(a, q) == 1
            and cf_euclid(a, q) == w
            and max(w) <= 3
            and shape_ok
            and cf_value(f1).denominator == 7**(2 * c),
        )
        e.emit(f'b3_extra_{c}_num', a, tex=group(a),
               note=f'Bound-3 {kind} numerator for 7^{c} (proved in Lean 4)')
        e.emit(f'b3_extra_{c}_len', len(w),
               note=f'Canonical word length of bound-3 witness for 7^{c}')


def main():
    e = Emitter()
    check_instant_box(e)
    s1_words = run_bound5_s1(e)
    n43_words = run_bound5_n43(e)
    run_gauss_kuzmin(e, s1_words, n43_words)
    run_smaller_bounds(e)
    run_census(e)
    run_sweeps(e)
    run_mutations(e)
    run_correia_seeds(e)
    run_bound3_extra_witnesses(e)
    e.save()


if __name__ == '__main__':
    main()
