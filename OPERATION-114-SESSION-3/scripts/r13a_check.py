#!/usr/bin/env python3
"""
r13a_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA13a_stream.lean
(seat r13a: the spine window, the break law and the u*-stream of the monolith — GSTUSTARSpine.lean
Section 4 and 5 and the static laws of GSTUSTARSocket.lean — ported to core Lean).

Everything here is plain Python integer arithmetic (run with `python3 -I`).  The Lean definitions are
mirrored exactly:

  d p x               = x / 3 ^ p % 3                                          (spine.lean)
  e s                 = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1)                       (spine.lean)
  v3 n                = the 3-adic valuation (v3 0 = 0)                       (spine.lean)
  uStarMulDigit n i   = d i (n * e i)                                          (R11A)
  uStarStream m       : every digit of 4 ^ m is at most 1                     (R13A)
  Shadow m            : no digit of 4 ^ m is 2                                (R4D)
  deg c               = 0, 1, 5 on the anchors 0, 1, 4                        (R11A)
  anchorOf m          = 4 if 5 <= v3 (m - 4), else 1 if 1 <= v3 (m - 1), else 0 (R11A)
  CoveredAnchor m c k j: m = c + 3 ^ k * j, c in {0, 1, 4}, k = v3 (m - c), deg c <= k, 3 ∤ j
  ustar s             = e (s - 1) % 3 ^ s  (s >= 1), 0 otherwise              (R11A)
  ustarInv n          = the unique x < 3 ^ n with ustar n * x % 3 ^ n = 1 (n >= 1); 1 at n = 0
  cleanList n         = the numbers < 3 ^ n whose ternary digits are 0 or 1   (R7A)
  MsetList n          = [ustarInv n * c % 3 ^ n | c in cleanList n]           (R11A)
  InStrata j          : j % 3 ^ w in MsetList w for every w                    (R11A)
  udigit j w          = d w (ustar (w + 1) * j)                                (R13A)

Every read of a power goes through residues: rows < R of 4 ^ m are the digits of pow (4, m, 3 ^ R);
uStarMulDigit n i depends on e i only through e i mod 3 ^ (i + 1).

Checks (each line prints MATCH/MISMATCH counts):
  1. the spine window (the monolith's `spine_window_read`, `spine_window_read_all`) on all paid
     anchors c in {0, 1, 4}, k <= 12, j < 3 ^ 6 (all j, also those divisible by 3);
     the refuted form without the roof hypothesis and its smallest counterexample;
  2. the break law (`spine_break_law`, `spine_break_law_of_split`), its exact break row
     (`spine_break_row`) and the trap door (`spine_break_trap`) on the same anchors with 0 < j
     and the floor 1 <= k + v3 j; the refuted form without the floor and its smallest
     counterexample;
  3. the stream: `shadow_iff_ustar_stream_clean` on all m < 3 ^ 12 (through the survivor depth
     44 and the exact survivor tree of level 17), and the paid streams 0, 1, 4;
  4. the window and the socket on all m < 3 ^ 12 with the covered anchor of m: rows 0 .. 2 k + 1
     clean iff the core rides MsetList (k + 1); the refuted level extension (smallest
     counterexample m = 10);
  5. the socket laws: the inverse congruence of consecutive levels, `multiple_ifs` on the levels
     n <= 8, the descent and ascent laws and the decimation recursion on all j < 3 ^ 8;
  6. the receipts: the stream of 13, its window, the head contact.

Usage: python3 -I r13a_check.py [--fast]      (--fast: all m < 3 ^ 10 instead of 3 ^ 12)
"""
import functools
import sys

FAST = '--fast' in sys.argv
M_EXP = 10 if FAST else 12             # the stream and window statements on all m < 3 ^ M_EXP
K_MAX = 12                             # the anchor scale of the window and break laws
J_MAX = 3 ** 6                         # the cores of the window and break laws
N_MAX = 8                              # the socket laws on the levels n <= N_MAX
DEPTH = 44                             # the clean-row depth of the stream check (the deepest
                                       # clean run of a non-shadow below 3 ^ 12 ends at row 36)

MATCH = {}
MISMATCH = {}
FAILS = []


def check(name, ok, info=None):
    MATCH[name] = MATCH.get(name, 0) + (1 if ok else 0)
    MISMATCH[name] = MISMATCH.get(name, 0) + (0 if ok else 1)
    if not ok and len(FAILS) < 20:
        FAILS.append((name, info))


# ---------------------------------------------------------------- the definitions

def d(p, x):
    return x // 3 ** p % 3


@functools.lru_cache(maxsize=None)
def emod(i):
    """e i mod 3 ^ (i + 1)."""
    M = 3 ** (i + 1)
    return ((pow(4, 3 ** i, M * M) - 1) // M) % M


@functools.lru_cache(maxsize=None)
def efull(s):
    """The full integer e s (small s only; used for the receipts)."""
    return (4 ** (3 ** s) - 1) // 3 ** (s + 1)


def v3(n):
    v = 0
    while n and n % 3 == 0:
        n //= 3
        v += 1
    return v


def umd(n, i):
    """uStarMulDigit n i = d i (n * e i), read through e i mod 3 ^ (i + 1)."""
    M = 3 ** (i + 1)
    return d(i, (n % M) * emod(i) % M)


def rows(m, R):
    """Rows 0 .. R - 1 of 4 ^ m."""
    x = pow(4, m, 3 ** R)
    return [x // 3 ** p % 3 for p in range(R)]


def deg(c):
    return 0 if c == 0 else (1 if c == 1 else 5)


def anchor_of(m):
    if 5 <= v3(m - 4):
        return 4
    if 1 <= v3(m - 1):
        return 1
    return 0


def covered(m):
    """The covered anchor (c, k, j) of m >= 5."""
    c = anchor_of(m)
    k = v3(m - c)
    return c, k, (m - c) // 3 ** k


def ustar(s):
    return emod(s - 1) if s >= 1 else 0


@functools.lru_cache(maxsize=None)
def ustar_inv(n):
    """The inverse of ustar n below 3 ^ n (unique when it exists); 1 at n = 0."""
    if n == 0:
        return 1
    u = ustar(n)
    B = 3 ** n
    x = pow(u, -1, B)
    assert u * x % B == 1 and 0 <= x < B
    if n <= 8:
        # the lane's search returns the largest y < B with u * y % B = 1: the same x (uniqueness)
        for y in range(B - 1, -1, -1):
            if u * y % B == 1:
                assert y == x
                break
    return x


@functools.lru_cache(maxsize=None)
def clean_list(n):
    """cleanList n: the words 3 z and 3 z + 1 of the words z of level n - 1 (R7A.cleanList_succ)."""
    if n == 0:
        return [0]
    prev = clean_list(n - 1)
    return [3 * z for z in prev] + [3 * z + 1 for z in prev]


@functools.lru_cache(maxsize=None)
def mset_list(n):
    return [ustar_inv(n) * c % 3 ** n for c in clean_list(n)]


@functools.lru_cache(maxsize=None)
def mset_set(n):
    return set(mset_list(n))


def in_strata(j, W):
    """InStrata j read through the levels w <= W (and the clean stream through digit W)."""
    return all(j % 3 ** w in mset_set(w) for w in range(0, W + 1))


def clean_stream(j, W):
    return all(umd(j, w) != 2 for w in range(0, W + 1))


def udigit(j, w):
    return d(w, ustar(w + 1) * j)


def quiet_depth(m, R):
    return all(x != 2 for x in rows(m, R))


# ---------------------------------------------------------------- sanity of the mirrors

assert [efull(s) for s in range(4)] == [1, 7, 9709, 222399981598543]
assert all(efull(s) % 3 ** (s + 1) == emod(s) for s in range(6))
assert all(d(i, 13 * efull(5)) == umd(13, i) for i in range(6))
assert [ustar(s) for s in range(5)] == [0, 1, 7, 16, 16]
assert [ustar_inv(s) for s in range(4)] == [1, 1, 4, 22]
assert sorted(mset_list(2)) == [0, 3, 4, 7] and mset_list(2) == [0, 3, 4, 7]
assert sorted(clean_list(3)) == [0, 1, 3, 4, 9, 10, 12, 13]
assert all(len(mset_list(n)) == 2 ** n and len(set(mset_list(n))) == 2 ** n for n in range(N_MAX + 2))

# ---------------------------------------------------------------- 1. the spine window

PAID = [(c, k) for c in (0, 1, 4) for k in range(0, K_MAX + 1) if 4 ** c < 3 ** (k + 1)]

for c, k in PAID:
    R = 2 * k + 2
    for j in range(J_MAX):
        r = rows(c + 3 ** k * j, R)
        ok = all(r[k + 1 + i] == umd(j * 4 ** c, i) for i in range(k + 1))
        check('spine_window_read_all (paid anchors, k <= %d, all j < 3^6)' % K_MAX, ok, (c, k, j))
        if j % 3 != 0:
            check('spine_window_read (the monolith form, 3 ∤ j)', ok, (c, k, j))

# the refuted form: without the roof hypothesis the law fails; smallest counterexample (1, 0, 1)
first = None
tot = 0
for c in (0, 1, 4):
    for k in range(0, 4):
        for j in range(0, 3):
            for i in range(k + 1):
                tot += 1
                if d(k + 1 + i, pow(4, c + 3 ** k * j, 3 ** (k + 2 + i))) != umd(j * 4 ** c, i):
                    if first is None or (c, k, j, i) < first:
                        first = (c, k, j, i)
check('refuted_window_without_roof (first failure at (1, 0, 0, 0))', first == (1, 0, 0, 0), first)
check('refuted_window_without_roof (the instance: row 1 of 4^1 is 1, digit 0 of the zero core is 0)',
      d(1, 4 ** (1 + 3 ** 0 * 0)) == 1 and umd(0 * 4 ** 1, 0) == 0)

# ---------------------------------------------------------------- 2. the break law

for c, k in PAID:
    for j in range(1, J_MAX):
        v = v3(j)
        if k + v < 1:
            continue
        R = 2 * k + 3 + 2 * v
        r = rows(c + 3 ** k * j, R)
        wpart = all(r[k + 1 + i] == umd(j * 4 ** c, i) for i in range(k + 2 * v + 1))
        bpart = r[2 * k + 2 + 2 * v] != umd(j * 4 ** c, k + 1 + 2 * v)
        check('spine_break_law (window part, paid anchors, 0 < j < 3^6, 1 <= k + v3 j)', wpart, (c, k, j))
        check('spine_break_law (break part, paid anchors, 0 < j < 3^6, 1 <= k + v3 j)', bpart, (c, k, j))
        L = umd(j * 4 ** c, k + 1 + 2 * v)
        check('spine_break_row (paid anchors, 0 < j < 3^6, 1 <= k + v3 j)',
              r[2 * k + 2 + 2 * v] == (L + 2) % 3, (c, k, j))
        check('spine_break_trap (paid anchors, 0 < j < 3^6, 1 <= k + v3 j)',
              (r[2 * k + 2 + 2 * v] == 2) == (L == 0), (c, k, j))
        # the explicit split form
        jp = j // 3 ** v
        r2 = rows(c + 3 ** k * (3 ** v * jp), R)
        ok2 = all(r2[k + 1 + i] == umd(3 ** v * jp * 4 ** c, i) for i in range(k + 2 * v + 1)) and \
            r2[2 * k + 2 + 2 * v] != umd(3 ** v * jp * 4 ** c, k + 1 + 2 * v)
        check('spine_break_law_of_split (explicit splits 3 ∤ j\')', ok2, (c, k, v, jp))

# explicit splits with arbitrary 3-free j' (not arising from a j < 3^6)
for c, k in PAID:
    for v in range(0, 4):
        if k + v < 1:
            continue
        for jp in range(1, 40, 1):
            if jp % 3 == 0:
                continue
            R = 2 * k + 3 + 2 * v
            r = rows(c + 3 ** k * (3 ** v * jp), R)
            ok = all(r[k + 1 + i] == umd(3 ** v * jp * 4 ** c, i) for i in range(k + 2 * v + 1)) and \
                r[2 * k + 2 + 2 * v] != umd(3 ** v * jp * 4 ** c, k + 1 + 2 * v)
            check('spine_break_law_of_split (all 3-free j\' < 40, v <= 3)', ok, (c, k, v, jp))

# the refuted form: without the floor the law fails first at (0, 0, 2)
first = None
tot = 0
for c in (0, 1, 4):
    k = 0
    if 4 ** c >= 3:
        continue
    for j in range(1, 300):
        if j % 3 == 0:
            continue
        tot += 1
        r = rows(c + j, 3)
        ok = r[1] == umd(j * 4 ** c, 0) and r[2] != umd(j * 4 ** c, 1)
        if not ok and first is None:
            first = (c, k, j)
check('refuted_break_without_floor (first failure at (0, 0, 2))', first == (0, 0, 2), first)
check('refuted_break_without_floor (the instance: row 2 of 4^2 equals digit 1 of 2 * u*)',
      d(2, 4 ** (0 + 3 ** 0 * 2)) == umd(2 * 4 ** 0, 1))

# ---------------------------------------------------------------- 3. the stream

# the exact survivor tree of level 17 (residues below 3 ^ 16 clean through row 16)
def surv_tree(L):
    """surv (L + 1): residues r < 3 ^ L with rows 0 .. L of 4 ^ r clean."""
    cur = [0]
    for n in range(0, L):
        nxt = []
        for r in cur:
            for t in (0, 1, 2):
                x = r + t * 3 ** n
                if d(n + 1, pow(4, x, 3 ** (n + 2))) != 2:
                    nxt.append(x)
        cur = nxt
    return cur


S17 = surv_tree(16)
assert len(S17) == 2 ** 16
M_LIMIT = 3 ** M_EXP
shadow_classes_below = sorted(x for x in S17 if x < M_LIMIT)
# every m < 3 ^ M_EXP with 44 clean rows is 0, 1 or 4, and 0, 1, 4 are shadows (their powers
# 1, 4, 256 are quiet numbers below 3 ^ 9); the survivor tree of level 17 agrees
bad_depth = []
for m in range(M_LIMIT):
    r = rows(m, DEPTH)
    q44 = all(x != 2 for x in r)
    shadow = (m in (0, 1, 4))
    check('shadow_iff_ustar_stream_clean (m < 3^%d: rows 0..43 Cantor iff no digit 2)' % M_EXP,
          q44 == all(x <= 1 for x in r))
    if q44 != shadow:
        bad_depth.append(m)
deep = sorted(x for x in S17 if x < M_LIMIT and quiet_depth(x, DEPTH))
check('the shadows below 3^%d are 0, 1, 4 (rows 0..43; survivor tree of level 17 agrees)' % M_EXP,
      not bad_depth and deep == [0, 1, 4]
      and all(d(p, x) != 2 for x in (1, 4, 256) for p in range(9)),
      bad_depth[:5])
check('stream_receipts_paid (0, 1, 4)', all(quiet_depth(m, DEPTH) for m in (0, 1, 4)))

# ---------------------------------------------------------------- 4. the window and the socket

first_ext = None
cnt_window = 0
for m in range(5, M_LIMIT):
    c, k, j = covered(m)
    r = rows(m, 2 * k + 3)
    window = all(x != 2 for x in r[:2 * k + 2])
    core_in = (j * 4 ** c) % 3 ** (k + 1) in mset_set(k + 1)
    check('window_clean_iff_core_in_mset (all 5 <= m < 3^%d at the covered anchor)' % M_EXP,
          window == core_in, (m, c, k, j))
    if window:
        cnt_window += 1
        # a shadow (all rows clean) would put the core in the stratum; here: clean window -> core in
        check('core_in_mset_of_window / shadow_core_in_mset (clean windows)', core_in, (m, c, k, j))
    # the refuted level extension: rows 0 .. 2k+2 clean but digit k+1 of the core is 2
    ext_fail = all(x <= 1 for x in r[:2 * k + 3]) and umd(j * 4 ** c, k + 1) == 2
    if ext_fail and first_ext is None:
        first_ext = (m, c, k, j)
check('refuted_window_extension_covered (first failure at a covered anchor: m = 10, anchor (1, 2, 1))',
      first_ext == (10, 1, 2, 1), first_ext)
check('refuted_window_extension_covered (the instance: rows 0..6 of 4^10 clean, digit 3 of 4 is 2)',
      all(x <= 1 for x in rows(10, 7)) and umd(1 * 4 ** 1, 3) == 2)
# the smallest counterexample over all paid anchors (any k with 4 ^ c < 3 ^ (k + 1), any j)
first_paid = None
for c in (0, 1, 4):
    for k in range(0, 8):
        if 4 ** c >= 3 ** (k + 1):
            continue
        for j in range(0, 60):
            m = c + 3 ** k * j
            if first_paid is not None and m >= first_paid[0]:
                continue
            r = rows(m, 2 * k + 3)
            if all(x <= 1 for x in r[:2 * k + 3]) and any(umd(j * 4 ** c, i) == 2 for i in range(k + 2)):
                first_paid = (m, c, k, j)
check('refuted_window_extension (smallest instance over paid anchors: (c, k, j) = (0, 0, 1), m = 1)',
      first_paid == (1, 0, 0, 1) and all(x <= 1 for x in rows(1, 3)) and umd(1 * 4 ** 0, 1) == 2,
      first_paid)

# ---------------------------------------------------------------- 5. the socket laws

for n in range(0, N_MAX + 1):
    check('ustarInv_succ_congr (n <= %d)' % N_MAX,
          ustar_inv(n) % 3 ** n == ustar_inv(n + 1) % 3 ** n, n)
    check('ustarInv_succ_mul_congr (n <= %d, all c < 3^%d)' % (N_MAX, N_MAX),
          all(ustar_inv(n) * c % 3 ** n == ustar_inv(n + 1) * c % 3 ** n for c in range(3 ** N_MAX)), n)
    check('ustarInv_mod_three (n + 1 <= %d)' % (N_MAX + 1), ustar_inv(n + 1) % 3 == 1, n)

for n in range(0, N_MAX):
    M0 = mset_set(n)
    ok_ifs = True
    ok_res = True
    for y in range(3 ** (n + 1)):
        lhs = y in mset_set(n + 1)
        rhs = any(y == 3 * x for x in M0) or any(y == (ustar_inv(n + 1) + 3 * x) % 3 ** (n + 1) for x in M0)
        if lhs != rhs:
            ok_ifs = False
    for x in M0:
        if 3 * x % 3 != 0 or (ustar_inv(n + 1) + 3 * x) % 3 ** (n + 1) % 3 != 1:
            ok_res = False
    check('multiple_ifs (levels n <= %d, all y < 3^(n+1))' % N_MAX, ok_ifs, n)
    check('multiple_ifs residues (levels n <= %d)' % N_MAX, ok_res, n)

W = 8
# level w of 3 * j is level w - 1 of j (the residue of 3 * j below 3 ^ w is 3 times the residue of j
# below 3 ^ (w - 1)), and level w of j is the clean stream through digit w - 1 (mem_MsetList_iff)
for j in range(3 ** W):
    check('in_strata_mul_three (j < 3^8, levels <= 8)', in_strata(3 * j, W) == in_strata(j, W - 1), j)
    check('in_strata_mul_three (clean stream form)', clean_stream(3 * j, W) == clean_stream(j, W - 1), j)
    if j % 3 == 0:
        check('strata_descent_iff (3 | j, j < 3^8)', in_strata(j, W) == in_strata(j // 3, W - 1), j)
    check('in_strata_iff_clean (j < 3^8, levels <= 8)', in_strata(j, W) == clean_stream(j, W - 1), j)
    for w in range(0, W + 1):
        check('decimation_recursion (j < 3^8, w <= 8)',
              udigit(j, w) == (j // 3 ** w + udigit(j % 3 ** w, w)) % 3, (j, w))
        check('udigit_eq (j < 3^8, w <= 8)', udigit(j, w) == umd(j, w), (j, w))

# ---------------------------------------------------------------- 6. the receipts

r13 = rows(13, 12)
check('stream_thirteen (rows 0..9 clean, row 10 is 2)',
      all(x <= 1 for x in r13[:10]) and r13[10] == 2, r13)
check('not_stream_thirteen', not all(x <= 1 for x in rows(13, DEPTH)))
check('stream_thirteen_digits', r13 == [1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 2, 0], r13)
check('stream_thirteen_window (anchor (1, 1, 4): rows 2, 3 read 16, row 4 breaks)',
      r13[2] == umd(16, 0) and r13[3] == umd(16, 1) and r13[4] != umd(16, 2) and covered(13) == (1, 1, 4))
check('head_contact_receipts (m < 13)', all(rows(m, 2)[1] == umd(m, 0) for m in range(13)))

# ---------------------------------------------------------------- the report

print('r13a_check.py — exact-arithmetic cross-check of rA13a_stream.lean')
print('ranges: anchors c in {0, 1, 4}, k <= %d, j < %d; m < 3 ^ %d; socket levels n <= %d'
      % (K_MAX, J_MAX, M_EXP, N_MAX))
tm = sum(MATCH.values())
tb = sum(MISMATCH.values())
for name in sorted(MATCH):
    print('  %-88s MATCH %8d   MISMATCH %d' % (name, MATCH[name], MISMATCH[name]))
print('TOTAL MATCH %d   MISMATCH %d' % (tm, tb))
for f in FAILS:
    print('FAIL', f)
sys.exit(1 if tb else 0)
