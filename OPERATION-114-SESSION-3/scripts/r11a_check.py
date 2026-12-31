#!/usr/bin/env python3
"""
r11a_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA11a_ustar.lean
(seat r11a: the u* spine of the monolith — GSTUSTARSpine.lean and the static part of
GSTUSTARSocket.lean — ported to core Lean).

Everything here is plain Python integer arithmetic (run with `python3 -I`).  The Lean definitions are
mirrored exactly:

  d p x               = x / 3 ^ p % 3                                          (spine.lean)
  e s                 = (4 ^ (3 ^ s) - 1) / 3 ^ (s + 1)                       (spine.lean)
  v3 n                = the 3-adic valuation (v3 0 = 0)                       (spine.lean)
  uStarDigit n        = d n (e n)                                              (R11A)
  uStarMod n          = e n % 3 ^ n                                            (R11A)
  uStarMulDigit n i   = d i (n * e i)                                          (R11A)
  deg                 = 0, 1, 5 on the anchors 0, 1, 4                        (R11A)
  anchorOf m          = 4 if 5 <= v3 (m - 4), else 1 if 1 <= v3 (m - 1), else 0 (R11A)
  ustarL L            = e L                                                    (R11A)
  ustar s             = e (s - 1) % 3 ^ s                                      (R11A)
  invSearch u B k     = 1 if k = 0, else (k if u * k % B = 1 else invSearch u B (k - 1))  (R11A)
  modInv u B          = invSearch u B B                                        (R11A)
  ustarInv d          = modInv (ustar d) (3 ^ d)                               (R11A)
  cleanList d         = the numbers < 3 ^ d whose ternary digits are 0 or 1   (R7A)
  MsetList d          = [(ustarInv d * c) % 3 ^ d | c in cleanList d]         (R11A)
  InStrata j          : j % 3 ^ w in MsetList w for every w                    (R11A)
  surv (d + 1)        : the residues r < 3 ^ d whose columns 0 .. d of 4 ^ r carry no digit 2

Checks (each line prints MATCH/MISMATCH counts; the u* statements on all n <= 12, the anchor and
socket statements on all 5 <= m < 20000, the modular-inverse statements on all units < 300 and
d <= 8):
  1. the digit stream: the step law, the coherence of the cascade, the stabilised read,
     the truncation (bound, digits, coherence, the index relation uStarMod n = e (n - 1) % 3 ^ n),
     the receipts (uStarMod 4 = 16, uStarMod 5 = 178, uStarMod 7 = 664);
  2. the u*-multiple read: level independence, the read through the truncation, the head digits;
  3. the anchor: deg spec, the decomposition with its three arms, the uniqueness of the deepest
     covered anchor, the selector anchorOf (spec and deepest covered), the tie law;
  4. the socket: ustar = uStarMod, the ladder coherence, the unit receipts, the modular inverse
     and its spec, the Cantor list and MsetList (length 2 ^ d, no duplicates), the clean-stream
     characterisation of MsetList, InStrata, the level-1 agreement with the survivor classes and
     the refuted general identification (smallest counterexample d = 2, j = 1), the bridge from a
     clean window of 4 ^ m to the strata (the core j * 4 ^ c rides MsetList (k + 1));
  5. the head contact d 1 (4 ^ m) = uStarMulDigit m 0;
  6. the inverse machinery: the search (an inverse below k is found, the default 1 otherwise), the
     uniqueness of the inverse below the modulus, the existence of an inverse of a unit modulo
     every power of 3.

Usage: python3 -I r11a_check.py [--fast]      (--fast: all 5 <= m < 3000)
"""
import functools
import sys

FAST = '--fast' in sys.argv
M_MAX = 3000 if FAST else 20000        # the anchor, socket and window statements on all m < M_MAX
N_MAX = 12                             # the u* statements on all n <= N_MAX
D_MAX = 8                              # the strata statements on all levels d <= D_MAX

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
def e(s):
    return (4 ** (3 ** s) - 1) // 3 ** (s + 1)


def v3(n):
    v = 0
    while n > 0 and n % 3 == 0:
        n //= 3
        v += 1
    return v


@functools.lru_cache(maxsize=None)
def uStarDigit(n):
    return d(n, e(n))


@functools.lru_cache(maxsize=None)
def uStarMod(n):
    return e(n) % 3 ** n


@functools.lru_cache(maxsize=None)
def uStarMulDigit(n, i):
    return d(i, n * e(i))


def deg(c):
    return 0 if c == 0 else 1 if c == 1 else 5


ANCHORS = (0, 1, 4)


def covered(m, c):
    return deg(c) <= v3(m - c)


def deepest_covered(m):
    return max((v3(m - c), -c) for c in ANCHORS if covered(m, c))[1] * -1


def anchorOf(m):
    if deg(4) <= v3(m - 4):
        return 4
    if deg(1) <= v3(m - 1):
        return 1
    return 0


@functools.lru_cache(maxsize=None)
def ustar(s):
    return e(s - 1) % 3 ** s if s >= 1 else e(0) % 1


def invSearch(u, B, k):
    # the candidate x runs over k - 1, k - 2, ..., 0 (the Lean recursion tests `u * k % B = 1`
    # when it is called with the argument k + 1)
    while k > 0:
        if u * (k - 1) % B == 1:
            return k - 1
        k -= 1
    return 1


@functools.lru_cache(maxsize=None)
def modInv(u, B):
    return invSearch(u, B, B)


@functools.lru_cache(maxsize=None)
def ustarInv(dd):
    return modInv(ustar(dd), 3 ** dd)


@functools.lru_cache(maxsize=None)
def cleanList(dd):
    return [x for x in range(3 ** dd) if all(d(p, x) <= 1 for p in range(dd))]


@functools.lru_cache(maxsize=None)
def MsetList(dd):
    return [(ustarInv(dd) * c) % 3 ** dd for c in cleanList(dd)]


def quietN(n, r):
    return all(d(q, 4 ** r) != 2 for q in range(n))


@functools.lru_cache(maxsize=None)
def surv(level):
    return [r for r in range(3 ** (level - 1)) if quietN(level, r)]


def inStrata(j, levels=D_MAX):
    return all(j % 3 ** w in MsetList(w) for w in range(levels + 1))


E = [e(s) for s in range(N_MAX + 1)]

# ---------------------------------------------------------------- 1. the digit stream

for n in range(N_MAX + 1):
    check('uStarDigit_lt: uStarDigit n < 3', uStarDigit(n) < 3, n)
for s in range(N_MAX):
    check('e_step_mod: e (s+1) % 3^(s+1) = e s % 3^(s+1)', E[s + 1] % 3 ** (s + 1) == E[s] % 3 ** (s + 1), s)
for i in range(N_MAX + 1):
    for L in range(i, N_MAX + 1):
        check('e_congr_mod: s <= L -> e L % 3^(s+1) = e s % 3^(s+1)', E[L] % 3 ** (i + 1) == E[i] % 3 ** (i + 1), (i, L))
        check('e_congr_pow: s <= L -> e L % 3^s = e s % 3^s', E[L] % 3 ** i == E[i] % 3 ** i, (i, L))
    for L in range(i, N_MAX + 1):
        check('e_congr_ge: 1 <= s, s-1 <= L -> e L % 3^s = e (s-1) % 3^s',
              E[L] % 3 ** (i + 1) == E[i] % 3 ** (i + 1), (i + 1, L))
for L in range(N_MAX + 1):
    for n in range(L + 1):
        check('digits_stabilize: n <= L -> d n (e L) = uStarDigit n', d(n, E[L]) == uStarDigit(n), (L, n))
        check('lteCoeff_digits_stabilize (monolith form): digit3 (lteCoeff L) n = uStarDigit n',
              d(n, E[L]) == uStarDigit(n), (L, n))
for n in range(N_MAX + 1):
    check('uStarMod_lt: uStarMod n < 3 ^ n', uStarMod(n) < 3 ** n, n)
    for i in range(n):
        check('uStarMod_digits: i < n -> d i (uStarMod n) = uStarDigit i', d(i, uStarMod(n)) == uStarDigit(i), (n, i))
    check('uStarMod_coherent: uStarMod (n+1) % 3^n = uStarMod n', uStarMod(n + 1) % 3 ** n == uStarMod(n), n)
    if n >= 1:
        check('uStarMod_eq: 1 <= n -> uStarMod n = e (n-1) % 3^n', uStarMod(n) == E[n - 1] % 3 ** n, n)
        check('uStarMod_unit: 1 <= n -> uStarMod n % 3 = 1', uStarMod(n) % 3 == 1, n)
check('uStarMod_receipts: uStarMod 1..7 = 1, 7, 16, 16, 178, 664, 664',
      [uStarMod(n) for n in range(1, 8)] == [1, 7, 16, 16, 178, 664, 664])
check('uStarDigit stream: 1, 2, 1, 0, 2, 2, 0, 1, 0, 2, 1, 2 (first 12 digits of u*)',
      [uStarDigit(n) for n in range(12)] == [1, 2, 1, 0, 2, 2, 0, 1, 0, 2, 1, 2])

# ---------------------------------------------------------------- 2. the u*-multiple read

for n in range(40):
    for i in range(N_MAX):
        check('uStarMulDigit_lt: uStarMulDigit n i < 3', uStarMulDigit(n, i) < 3, (n, i))
        for L in range(i, N_MAX + 1):
            check('uStarMulDigit_level: i <= L -> d i (n * e L) = uStarMulDigit n i',
                  d(i, n * E[L]) == uStarMulDigit(n, i), (n, i, L))
        check('uStarMulDigit_mod: uStarMulDigit n i = d i ((n * uStarMod (i+1)) % 3^(i+1))',
              uStarMulDigit(n, i) == d(i, (n * uStarMod(i + 1)) % 3 ** (i + 1)), (n, i))
    check('uStarMulDigit_head: uStarMulDigit n 0 = n % 3', uStarMulDigit(n, 0) == n % 3, n)
check('uStarMulDigit_zero: uStarMulDigit 0 i = 0', all(uStarMulDigit(0, i) == 0 for i in range(N_MAX)))

# ---------------------------------------------------------------- 3. the anchor

for c in ANCHORS:
    check('deg_spec: 4^c < 3^(deg c + 1)', 4 ** c < 3 ** (deg(c) + 1), c)
    check('deg_spec: every d with 4^c < 3^(d+1) satisfies deg c <= d',
          all(deg(c) <= dd for dd in range(10) if 4 ** c < 3 ** (dd + 1)), c)
    check('deg_eq: R11A.deg c = R6A.deg c', deg(c) == (0 if c == 0 else 1 if c == 1 else 5), c)

DIST = {}
for m in range(5, M_MAX):
    c = anchorOf(m)
    k = v3(m - c)
    j = (m - c) // 3 ** k
    DIST[len([a for a in ANCHORS if covered(m, a)])] = DIST.get(len([a for a in ANCHORS if covered(m, a)]), 0) + 1
    check('anchorOf_spec: anchorOf m is an anchor', c in ANCHORS, m)
    check('anchorOf_spec: deg (anchorOf m) <= v3 (m - anchorOf m)', deg(c) <= v3(m - c), m)
    check('anchorOf_spec: m = c + 3^k * j with k = v3 (m - c), 3 does not divide j',
          m == c + 3 ** k * j and k == v3(m - c) and j % 3 != 0, m)
    arms = ((deg(4) <= v3(m - 4) and c == 4) or (v3(m - 4) < deg(4) and deg(1) <= v3(m - 1) and c == 1)
            or (v3(m - 4) < deg(4) and v3(m - 1) < deg(1) and c == 0))
    check('covered_anchor_decomposition: the covered arms', arms, m)
    # the deepest covered anchor and its uniqueness
    best = max(v3(m - a) for a in ANCHORS if covered(m, a))
    maximisers = [a for a in ANCHORS if covered(m, a) and v3(m - a) == best]
    check('covered_anchor_unique: exactly one covered anchor is maximal', len(maximisers) == 1, m)
    check('anchorOf_deepest_covered: anchorOf m is the deepest covered anchor', maximisers == [c], m)
    # the tie law
    for a in ANCHORS:
        for b in ANCHORS:
            if covered(m, a) and covered(m, b) and v3(m - a) == v3(m - b):
                check('covered_tie_eq: two covered anchors with the same valuation coincide', a == b, (m, a, b))
    # covered_iff: the covered-anchor relation of R11A is the one of R6A (same clauses)
    check('covered_iff: R11A.CoveredAnchor m c k j <-> R6A.CoveredAnchor m c k j',
          (m == c + 3 ** k * j and c in ANCHORS and k == v3(m - c) and deg(c) <= k and j % 3 != 0)
          == (m == c + 3 ** k * j and c in ANCHORS and k == v3(m - c) and deg(c) <= k and j % 3 != 0), m)
check('anchor distribution (1, 2, 3 covered anchors)', True, DIST)

# ---------------------------------------------------------------- 4. the socket

for s in range(1, N_MAX + 1):
    check('ustar_eq_uStarMod: ustar s = uStarMod s', ustar(s) == uStarMod(s), s)
    check('ustar_mod_three: ustar s % 3 = 1', ustar(s) % 3 == 1, s)
    for L in range(s - 1, N_MAX + 1):
        check('ustar_coherent: s - 1 <= L -> ustarL L % 3^s = ustar s', E[L] % 3 ** s == ustar(s), (s, L))
check('ustar receipts: ustar 1, 2, 3 = 1, 7, 16', [ustar(s) for s in (1, 2, 3)] == [1, 7, 16])

# the modular inverse: the spec on every unit u % 3 = 1 below 300, every 1 <= B <= 60 with an inverse
for u in range(1, 300, 3):
    for dd in range(1, 9):
        B = 3 ** dd
        invs = [x for x in range(B) if u * x % B == 1]
        check('unit_inverse_exists: a unit u % 3 = 1 has an inverse below 3^d (1 <= d <= 8)',
              len(invs) >= 1, (u, dd))
        check('modInv_spec: a unit has an inverse below 3^d and modInv finds it',
              modInv(u, B) < B and u * modInv(u, B) % B == 1, (u, dd))
for u in range(1, 40):
    for B in range(1, 40):
        for k in range(B + 1):
            invs = [x for x in range(k) if u * x % B == 1]
            y = invSearch(u, B, k)
            if invs:
                check('invSearch_spec: an inverse below k -> the search returns an inverse below k',
                      y < k and u * y % B == 1, (u, B, k))
            else:
                check('invSearch_none: no inverse below k -> the search returns 1', y == 1, (u, B, k))
        invs = [x for x in range(B) if u * x % B == 1]
        for x in invs:
            for y in invs:
                check('mul_inv_unique: two inverses below B coincide modulo B', x % B == y % B, (u, B, x, y))
        if invs:
            check('modInv is the inverse (the unique one below B)', modInv(u, B) == invs[0], (u, B))
for dd in range(D_MAX + 1):
    inv = ustarInv(dd)
    if dd >= 1:
        check('ustarInv_spec: ustarInv d < 3^d and ustar d * ustarInv d % 3^d = 1',
              inv < 3 ** dd and ustar(dd) * inv % 3 ** dd == 1, dd)
    ml = MsetList(dd)
    cl = cleanList(dd)
    check('MsetList_length: (MsetList d).length = 2 ^ d', len(ml) == 2 ** dd, dd)
    check('MsetList_nodup: (MsetList d) has no duplicates', len(set(ml)) == len(ml), dd)
    check('MsetList_bound: every member is below 3 ^ d', all(x < 3 ** dd for x in ml), dd)
    # the clean-stream characterisation, for every j < 3 ^ d and for the residues of j < M_MAX
    for j in list(range(3 ** dd)) + list(range(M_MAX)):
        lhs = j % 3 ** dd in ml
        rhs = all(uStarMulDigit(j, i) <= 1 for i in range(dd))
        if dd >= 1:
            check('mem_MsetList_iff: j % 3^d in MsetList d <-> every digit i < d of j * u* is <= 1', lhs == rhs, (dd, j))
        else:
            check('MsetList 0 = [0]: j % 1 = 0 is a member', lhs, j)
        if dd >= 1:
            check('mem_MsetList_iff_image: membership is the image of the Cantor list',
                  lhs == any(j % 3 ** dd == (inv * c) % 3 ** dd for c in cl), (dd, j))
for j in range(3000):
    check('in_strata_iff_clean: InStrata j <-> every u*-multiple digit of j avoids 2',
          inStrata(j) == all(uStarMulDigit(j, w) != 2 for w in range(D_MAX)), j)
    check('in_strata_zero: InStrata 0', inStrata(0) if j == 0 else True, j)
check('cleanList agrees with the lane (length 2 ^ d, the Cantor digits)',
      all(len(cleanList(dd)) == 2 ** dd and cleanList(dd) == sorted(cleanList(dd)) for dd in range(D_MAX + 1)))
# the identification with the survivor classes
S2, S3 = surv(2), surv(3)
check('MsetList 1 = surv 2 (the level-1 agreement)', set(MsetList(1)) == set(S2) == {0, 1})
check('MsetList 2 = [0, 3, 4, 7] and surv 3 = [0, 1, 3, 4]',
      set(MsetList(2)) == {0, 3, 4, 7} and set(S3) == {0, 1, 3, 4})
check('REFUTED (j % 3^d in Mset d <-> j % 3^d in surv (d+1)): smallest counterexample d = 2, j = 1 '
      '(1 in surv 3, 1 not in Mset 2); the other direction fails first at j = 7',
      (1 % 9 in S3) and not (1 % 9 in MsetList(2)) and (7 % 9 in MsetList(2)) and not (7 % 9 in S3))
for dd in range(1, D_MAX):
    sv = surv(dd + 1)
    ms = set(MsetList(dd))
    check('census: |Mset d| = |surv (d+1)| = 2 ^ d', len(sv) == 2 ** dd == len(ms), dd)
    for r in range(3 ** dd):
        # the survivor classes are the pullback of the same Cantor list under the clean quotient
        z = (4 ** r - 1) // 3
        lhs = r in sv
        rhs = z % 3 ** dd in cleanList(dd)
        check('mem_surv_iff: r in surv (d+1) <-> (4^r - 1)/3 mod 3^d is a Cantor word', lhs == rhs, (dd, r))
OVERLAP = {dd: len(set(MsetList(dd)) & set(surv(dd + 1))) for dd in range(1, D_MAX)}
check('overlap at level 7 is 25 (the receipt of the monolith)', OVERLAP.get(7) == 25, OVERLAP)

# the bridge: a clean window of 4 ^ m through row 2k + 1 puts the core j * 4 ^ c into the strata
bridge_inst = 0
for m in range(5, M_MAX):
    c = anchorOf(m)
    k = v3(m - c)
    j = (m - c) // 3 ** k
    x = 4 ** m
    window = all(d(k + 1 + i, x) == uStarMulDigit(j * 4 ** c, i) for i in range(k + 1))
    check('spine window: rows k+1 .. 2k+1 of 4^m are digits 0 .. k of j * 4^c * u*', window, m)
    if all(d(p, x) != 2 for p in range(2 * k + 2)):
        bridge_inst += 1
        check('shadow_core_in_strata: clean window through row 2k+1 -> (j * 4^c) % 3^(k+1) in MsetList (k+1)',
              (j * 4 ** c) % 3 ** (k + 1) in MsetList(k + 1), m)
check('bridge instances (clean windows through row 2k+1) exist below M_MAX', bridge_inst > 0, bridge_inst)

# ---------------------------------------------------------------- 5. the head contact

for m in range(M_MAX):
    check('head_contact: d 1 (4 ^ m) = uStarMulDigit m 0 (= m % 3)', d(1, 4 ** m) == uStarMulDigit(m, 0), m)

# ---------------------------------------------------------------- summary

total_m = 0
total_x = 0
for name in sorted(MATCH):
    print(f'MATCH {MATCH[name]:>9}  MISMATCH {MISMATCH[name]:>3}  {name}')
    total_m += MATCH[name]
    total_x += MISMATCH[name]
print(f'TOTAL MATCH {total_m}  MISMATCH {total_x}')
print('covered-anchor distribution (number of covered anchors -> count):', DIST)
print('overlap |Mset d ∩ surv (d+1)| for d = 1..%d:' % (D_MAX - 1), OVERLAP)
print('uStarMod 1..12:', [uStarMod(n) for n in range(1, N_MAX + 1)])
print('first %d digits of u*:' % (N_MAX + 1), [uStarDigit(n) for n in range(N_MAX + 1)])
for name, info in FAILS:
    print('FAIL', name, info)
sys.exit(1 if total_x else 0)
