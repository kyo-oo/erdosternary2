#!/usr/bin/env python3
"""Exact-arithmetic cross-check for `lean/rA18d_mahler.lean` (selector round r18d).

Run with `python3 -I r18d_check.py`.  Every universal theorem of the Lean file is translated to
exact integer arithmetic and tested on a large sample; the counts of matching and mismatching
instances are printed.  Exit code 0 iff there is no mismatch.

  A. the witness factor and the baseline (every core u < 60, every depth s <= 6)
  B. the head laws (u < 1000)
  C. the ghost lock: every core whose ghost condition holds through level N (3 <= N <= 10) carries
     every relative precision q <= N from depth max(2, q) on while s + 1 <= N; the conditional
     ghost congruence on every three-free core below 3 ^ 9
  D. the rigidity of the lock: every pair of three-free cores u, v < 3 ^ 9 with one head, every
     depth 2 <= s <= 6 and precision 1 <= q <= 10: a common divisibility 3 ^ (s + q) | W u s, W v s
     forces 3 ^ (q - 1) | u - v
  E. the Mahler input on the small cores: for every three-free u < 3 ^ 9 and every admissible head
     a the relative precision fails at some q <= 14 (the fracture exists; the largest one is 13, at
     the rider core u = 10021 with head 1), and the fracture is never below 2 (the baseline)
  F. pair_read_formula (j <= 8, T < 30, u < 100), pair_residue_mod27, digit3_row_two_of_residue
  G. pair_read_fire_general (T < 60, u < 100, 4 <= j <= 8), pair_read_fire (j <= 10),
     the two demo families
  H. top_split and window_congr (no hypothesis on K), window_row_two (H <= 7)
  I. the refuted forms at their smallest counterexamples
"""
import sys

MATCH = 0
MISMATCH = 0
FIRST_BAD = []


def check(cond, what):
    global MATCH, MISMATCH
    if cond:
        MATCH += 1
    else:
        MISMATCH += 1
        if len(FIRST_BAD) < 10:
            FIRST_BAD.append(what)


def d(p, x):
    return x // 3 ** p % 3


def e(s):
    return (4 ** (3 ** s) - 1) // 3 ** (s + 1)


def head(u):
    return (e(1) * u) % 9


def W(u, s, a=None):
    if a is None:
        a = head(u)
    return 2 * u * (4 ** (3 ** s) - 1) - (6 * a - 27) * 3 ** s


def ghost(u, N):
    return all(3 ** (k - 1) <= (e(k - 1) * u) % 3 ** k < 2 * 3 ** (k - 1) for k in range(3, N + 1))


def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def divs(a, b):
    """a | b for integers."""
    return b % a == 0


# ---------------------------------------------------------------- A. witness factor and baseline
for u in range(0, 60):
    for s in range(0, 7):
        w = W(u, s)
        check(w == 3 ** (s + 1) * (2 * u * e(s) - 2 * head(u) + 9), ('factor', u, s))
        check(divs(3 ** (s + 1), w), ('baseline', u, s))
# the refuted stronger baseline 3 ^ (s + 3): smallest counterexample (1, 0)
check(W(1, 0) == -9 and not divs(3 ** 3, W(1, 0)), 'baseline sharp at (1, 0)')
check(all(divs(3 ** (s + 3), W(u, s)) for u in range(0, 60) for s in range(0, 7)
          if (u, s) != (1, 0)) is False, 'baseline 3^(s+3) fails elsewhere too')

# ---------------------------------------------------------------- B. the head laws
for u in range(0, 1000):
    h = head(u)
    check(h < 9, ('head<9', u))
    check(h % 3 == u % 3, ('head mod 3', u))
    check(h == u % 3 + 3 * d(1, 7 * u), ('head = D0 + 3 D1', u))
    if u % 3:
        check(h % 3 != 0, ('head unit', u))
check(head(0) == 0 and head(1) == 7 and head(2) == 5 and head(4) == 1, 'head values')

# ---------------------------------------------------------------- C. the ghost lock
ghost_cores = {}
for N in range(3, 11):
    cores = [u for u in range(1, 3 ** N) if u % 3 != 0 and ghost(u, N)]
    ghost_cores[N] = cores
    for u in cores:
        for n in range(3, N + 1):
            check((2 * u * e(n - 1) + 9) % 3 ** n == (2 * head(u)) % 3 ** n, ('ghost congruence', u, n))
        for q in range(1, N + 1):
            for s in range(max(2, q), N):
                check(divs(3 ** (s + q), W(u, s)), ('ghost lock', u, s, q))
# the conditional congruence on every three-free core below 3 ^ 9
for u in range(1, 3 ** 9):
    if u % 3 == 0:
        continue
    for n in range(3, 10):
        if ghost(u, n):
            check((2 * u * e(n - 1) + 9) % 3 ** n == (2 * head(u)) % 3 ** n, ('conditional congruence', u, n))
print('truncated ghost cores (k <= N, u < 3^N):',
      {N: cores for N, cores in ghost_cores.items()})

# ---------------------------------------------------------------- D. the rigidity of the lock
M9 = 3 ** 9
free = [u for u in range(M9) if u % 3 != 0]
rigid_pairs = 0
for s in range(2, 7):
    es = e(s)
    four = 4 ** (3 ** s)
    for q in range(1, 11):
        mod = 3 ** (s + q)
        groups = {}
        for u in free:
            if W(u, s) % mod == 0:
                groups.setdefault(head(u), []).append(u)
        for h, members in groups.items():
            residues = {u % 3 ** (q - 1) for u in members}
            ok = len(residues) <= 1
            rigid_pairs += len(members) * (len(members) - 1) // 2
            check(ok, ('rigidity', s, q, h, members))
            if not ok:
                break
# the finite form of the rigidity law at the level of the witness: 3 ^ (s+q) | W u s, W v s with
# one head implies 3 ^ (q-1) | u - v (checked exhaustively for q <= 4 on all pairs below 3 ^ 7)
M7 = 3 ** 7
free7 = [u for u in range(M7) if u % 3 != 0]
for s in (2, 3):
    for q in (1, 2, 3, 4):
        mod = 3 ** (s + q)
        locked = {}
        for u in free7:
            if W(u, s) % mod == 0:
                locked.setdefault(head(u), []).append(u)
        for h, members in locked.items():
            for i, u in enumerate(members):
                for v in members[i + 1:]:
                    check(divs(3 ** (q - 1), u - v), ('rigidity pairs', u, v, s, q))
print('rigidity: same-head pairs examined', rigid_pairs)

# ---------------------------------------------------------------- E. the Mahler input on small cores
# `emod S k` is e(S) modulo 3 ^ k (the modular arithmetic of the lane); the fracture precision of
# the pair (u, a) is v3 (2 u e S - 2 a + 9) + 2 once S is deep enough for the stabilization of e.
S = 16


def emod(S, k):
    m = 3 ** (S + 1 + k)
    return ((pow(4, 3 ** S, m) - 1) % m) // 3 ** (S + 1)


E16 = emod(S, 20)
E15 = emod(S - 1, 20)
check(E16 % 3 ** 13 == E15 % 3 ** 13, 'stabilization of e between depths 15 and 16')
max_fracture = 0
histogram = {}
for u in free:
    for a in (1, 2, 4, 5, 7, 8):
        val = (2 * u * E16 - 2 * a + 9) % 3 ** 20
        check(val != 0, ('nonzero', u, a))
        v = v3(val)
        # stabilization: the same valuation at depth S - 1
        check(v3((2 * u * E15 - 2 * a + 9) % 3 ** 20) == min(v, S), ('stabilization', u, a))
        check(v + 2 <= 14, ('fracture exists', u, a))
        check(v + 2 >= 2, ('fracture >= 2', u, a))
        max_fracture = max(max_fracture, v + 2)
        histogram[v + 2] = histogram.get(v + 2, 0) + 1
print('largest fracture precision q on three-free u < 3^9:', max_fracture)
print('histogram of the fracture precision q:', sorted(histogram.items()))

# ---------------------------------------------------------------- F. the pair-read formula
for j in range(1, 9):
    p27 = 3 ** (j + 2)
    for T in range(0, 30):
        if 4 ** T >= p27:
            continue
        p4 = 4 ** T
        for u in range(0, 100):
            check(d(j + 4, 4 ** (T + 3 ** (j + 1) * u)) == d(2, p4 * u * e(j + 1)),
                  ('pair_read_formula', T, u, j))
for j in range(2, 12):
    for T in range(0, 30):
        p4 = 4 ** T
        for u in range(0, 50):
            check((p4 * u * e(j + 1)) % 27 == (p4 * u * 16) % 27, ('pair_residue_mod27', T, u, j))
for x in range(0, 20000):
    check((d(2, x) == 2) == (x % 27 >= 18), ('row two of residue', x))

# ---------------------------------------------------------------- G. the fire families
fires = 0
for j in range(4, 9):
    p27 = 3 ** (j + 2)
    for T in range(0, 60):
        p4 = 4 ** T
        if p4 >= p27:
            continue
        for u in range(0, 100):
            kill = (p4 * u * 16) % 27
            val = d(j + 4, 4 ** (T + 3 ** (j + 1) * u))
            if kill >= 18:
                fires += 1
                check(val == 2, ('fire general', T, u, j))
            else:
                check(val == d(2, p4 * u * e(j + 1)), ('no fire reads formula', T, u, j))
for j in range(4, 11):
    for u in (1, 4, 7):
        check(d(j + 4, 4 ** (4 + 3 ** (j + 1) * u)) == 2, ('fire family', u, j))
for j in range(15, 18):
    check(d(j + 4, 4 ** (13 + 3 ** (j + 1))) == 2, ('demo two', j))
for j in range(11, 14):
    check(d(j + 4, 4 ** (10 + 3 ** (j + 1) * 2)) == 2, ('demo three', j))
print('general fire instances:', fires)

# ---------------------------------------------------------------- H. the descent engine
for H in range(0, 7):
    eH = e(H)
    P = 3 ** (H + 1)
    Q = 3 ** (2 * H + 2)
    step = max(1, 3 ** H // 37)
    for K in range(0, 3 ** (H + 1) * 3, step):
        t, r = divmod(K, 3 ** H)
        lhs = 4 ** K - 4 ** r - P * (t * eH * 4 ** r)
        check(lhs % Q == 0, ('top_split', K, H))
        for rr in range(0, 2 * H + 2):
            check(d(rr, 4 ** K) == d(rr, 4 ** r + P * (t * eH * 4 ** r)), ('window_congr', K, H, rr))
for H in range(1, 8):
    eH = e(H)
    step = max(1, 3 ** H // 41)
    for K in range(0, 3 ** (H + 1), step):
        t, r = divmod(K, 3 ** H)
        A = 4 ** r
        X = t * eH * A
        rhs = (d(H + 2, A) + (X // 3) % 3 + (d(H + 1, A) + t) // 3) % 3
        check(d(H + 2, 4 ** K) == rhs, ('window_row_two', K, H))

# ---------------------------------------------------------------- I. the refuted forms
K, H = 2, 0
t, r = divmod(K, 3 ** H)
A = 4 ** r
rhs = (d(H + 2, A) + (t * e(H) * A // 3) % 3 + (d(H + 1, A) + t) // 3) % 3
check(d(H + 2, 4 ** K) != rhs, 'refuted window_row_two at (2, 0)')
check(all(d(H + 2, 4 ** k) == (d(H + 2, 4 ** (k % 3 ** H)) + ((k // 3 ** H) * e(H) * 4 ** (k % 3 ** H) // 3) % 3
                               + (d(H + 1, 4 ** (k % 3 ** H)) + k // 3 ** H) // 3) % 3
          for k in range(0, 2) for H in [0]), 'no smaller counterexample for H = 0')
K, H, rr = 6, 1, 4
check(d(rr, 4 ** K) != d(rr, 4 ** (K % 3 ** H) + 3 ** (H + 1) * ((K // 3 ** H) * e(H) * 4 ** (K % 3 ** H))),
      'refuted window_congr at (6, 1, 4)')
check(d(4, 4 ** 6) == 2 and d(4, 1 + 9 * 14) == 1, 'the counterexample values 2 and 1')
T, u, j = 3, 1, 1
check(d(j + 4, 4 ** (T + 3 ** (j + 1) * u)) != d(2, 4 ** T * u * e(j + 1)), 'refuted pair_read at (3, 1, 1)')
u, j = 10, 4
check(u % 3 == 1 and d(j + 4, 4 ** (4 + 3 ** (j + 1) * u)) != 2, 'refuted fire class at (10, 4)')
check((4 ** 4 * 10 * 16) % 27 == 1, 'kill residue of (10, 4) is 1')

print('MATCH', MATCH)
print('MISMATCH', MISMATCH)
if FIRST_BAD:
    print('first mismatches:', FIRST_BAD)
sys.exit(1 if MISMATCH else 0)
