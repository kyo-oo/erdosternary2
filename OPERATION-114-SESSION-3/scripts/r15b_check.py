#!/usr/bin/env python3
"""
r15b_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/rA15b_deep24.lean (seat r15b).

Everything here is plain Python integer arithmetic (run with `python3 -I`). The Lean definitions are
mirrored exactly:

  d p x          = x / 3 ^ p % 3                                   (spine.lean)
  quietN n r     : no digit 2 in the columns 0 .. n-1 of 4 ^ r     (quiet_tree.lean)
  lift n r t     = r + t * 3 ^ n                                   (quiet_tree.lean)
  surv (n + 1)   : the classes below 3 ^ n whose columns 0 .. n are free of 2, built by the lift law
                   (the odometer law) and compared with the direct enumeration below 3 ^ 12
  killColumn K   : the first column q < 2 * K with d q (4 ^ K) = 2, or none (`R4A.killColumn`)
  D K            : number of ternary digits of K (D 0 = 0)          (`R4A.D`)
  digitMod K p   = pow (4, K, 3 ^ (p + 1)) / 3 ^ p % 3              (`R7B.digitMod`)
  tail L M       : the members r of surv (L + 1) with: killColumn r = some c -> M <= c

Checks (each check prints MATCH/MISMATCH counts; the universal statements are tested on ALL members
of ALL levels surv (D + 1) with D <= 12, i.e. on all K < 3 ^ 12, which lie below 3 ^ 13):
  1. `lift_mem_surv` (every class of every level, every digit t < 3), `kill_lift_mono`,
     `kill_lift_step`, `kill_descendants` (every D <= E <= 12);
  2. `mem_tail`, `tail_descendant`, `tail_length_mono` (every D <= E <= 12, every M <= 60),
     `tail_thirteen` (the level-13 table of rA11b_tables.lean parsed from the source) and
     `tail_ge_table`;
  3. the receipts `record_<K>`, `kill_<K>`, `mem_surv_<K>` parsed from the source of the Lean file and
     recomputed by exact arithmetic (also against the exact integer 4 ^ K);
  4. the refuted form (the lift different from r): its smallest counterexample;
  5. with --deep: the maximiser claims of the receipts at D = 23 and D = 24, by a second independent
     construction of the residues of the survivors (the lift identity
     4 ^ (r + t * 3 ^ n) = 4 ^ r * (4 ^ (3 ^ n)) ^ t modulo 3 ^ m) against the direct modular powers.

Usage: python3 -I r15b_check.py [--fast] [--deep]    (--fast: levels to D = 10)
"""
import re
import sys
import time
from array import array
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / 'lean' / 'rA15b_deep24.lean'
LEAN_TABLES = HERE.parent / 'lean' / 'rA11b_tables.lean'
FAST = '--fast' in sys.argv
DEEP = '--deep' in sys.argv
NMAX = 10 if FAST else 12       # the levels surv (D + 1) with D <= NMAX are tested
LIMIT = 60                     # kill columns are searched in the columns 0 .. LIMIT

MATCH = {}
MISMATCH = {}
FAILS = []


def check(name, ok, info=None):
    MATCH[name] = MATCH.get(name, 0) + (1 if ok else 0)
    MISMATCH[name] = MISMATCH.get(name, 0) + (0 if ok else 1)
    if not ok and len(FAILS) < 20:
        FAILS.append((name, info))
    return ok


def d(p, x):
    return x // 3 ** p % 3


def digits(r, m):
    """The columns 0 .. m-1 of 4 ^ r."""
    x = pow(4, r, 3 ** m)
    out = []
    for _ in range(m):
        out.append(x % 3)
        x //= 3
    return out


def ternary(K):
    """The ternary digits of K, most significant first (empty for K = 0)."""
    out = []
    while K:
        out.append(K % 3)
        K //= 3
    return out[::-1]


def digit_count(K):
    return len(ternary(K))


def kill_column(K):
    """The first column <= LIMIT carrying the digit 2 in 4 ^ K (None if there is none; for K >= 1 every
    column at or above 2 * K carries 0, so None means that 4 ^ K is quiet)."""
    x = pow(4, K, 3 ** (LIMIT + 1))
    for p in range(LIMIT + 1):
        if x % 3 == 2:
            return p
        x //= 3
    return None


t0 = time.time()

# ----------------------------------------------------------------------------------------------
print('=== 0. the survivor tree by the odometer law')
levels = {0: array('Q', [0])}        # levels [D] = surv (D + 1)


def lifts(r, D):
    """The three lifts of r at level D with the column D + 1 of their powers (the odometer law)."""
    col = d(D + 1, pow(4, r, 3 ** (D + 2)))
    return [(r + t * 3 ** D, (col + t) % 3) for t in range(3)]


for D in range(0, NMAX + 1):
    nxt = array('Q')
    for r in levels[D]:
        for x, col in lifts(r, D):
            if col != 2:
                nxt.append(x)
    levels[D + 1] = nxt
    assert len(nxt) == 2 ** (D + 1)
    if D + 1 <= 12:
        direct = sorted(r for r in range(3 ** (D + 1)) if 2 not in digits(r, D + 2))
        check('tree agrees with the direct enumeration (surv %d)' % (D + 2), sorted(nxt) == direct)
print(f'    levels surv 1 .. surv {NMAX + 2} built ({time.time() - t0:.1f} s)')

# kill columns of every K < 3 ^ (NMAX + 1)  (all members of the tested levels are below it)
N3 = 3 ** (NMAX + 1)
kc = array('B', bytes(N3))
for K in range(N3):
    c = kill_column(K)
    kc[K] = 255 if c is None else c
print(f'    kill columns of all K < 3 ^ {NMAX + 1} computed ({time.time() - t0:.1f} s)')


def kcv(K):
    """The kill column of K as an integer (a large one when 4 ^ K is quiet)."""
    v = kc[K]
    return 10 ** 6 if v == 255 else v


# ----------------------------------------------------------------------------------------------
print('\n=== 1. the tree law of the kill column')
for D in range(0, NMAX + 1):
    S = levels[D]
    Snext = set(levels[D + 1])
    for r in S:
        ls = lifts(r, D)
        check('lift_mem_surv (residue and bound, level %d)' % D,
              all(x % 3 ** D == r % 3 ** D and x < 3 ** (D + 1) for x, _ in ls), (D, r))
        for x, col in ls:
            check('lift_mem_surv (membership, level %d)' % D, (col != 2) == (x in Snext), (D, r, x, col))
            check('odometer (level %d)' % D, d(D + 1, pow(4, x, 3 ** (D + 2))) == col, (D, r, x))
        c = kc[r]
        if c != 255:
            # kill_lift_mono: a lift in level D + 2 with the residue r whose kill column is at least c
            check('kill_lift_mono (level %d)' % D,
                  any(x in Snext and kcv(x) >= c for x, _ in ls), (D, r, c))
        # kill_lift_step: a lift in level D + 2 whose kill column (if any) dominates the one of r
        check('kill_lift_step (level %d)' % D,
              any(x in Snext and all(kcv(r) <= kc[x] for _ in [0] if kc[x] != 255) for x, _ in ls), (D, r))
for D in range(0, NMAX + 1):
    for E in range(D, NMAX + 1):
        SE = levels[E]
        P = 3 ** D
        fib = {}
        for x in SE:
            fib.setdefault(x % P, []).append(x)
        for r in levels[D]:
            ok = any(kc[x] == 255 or kc[r] != 255 and kc[r] <= kc[x] for x in fib[r])
            check('kill_descendants (D = %d, E = %d)' % (D, E), ok, (D, E, r))

# ----------------------------------------------------------------------------------------------
print('\n=== 2. the tail counts of the levels')


def tail(L, M):
    """The members of surv (L + 1) = levels [L] whose kill column, whenever it exists, is at least M."""
    return [r for r in levels[L] if kc[r] == 255 or kc[r] >= M]


for L in range(0, NMAX + 2):
    Sset = set(levels[L])
    for M in range(1, LIMIT + 1):
        tl = tail(L, M)
        check('mem_tail (level %d)' % L,
              all(r in Sset and (kc[r] == 255 or kc[r] >= M) for r in tl)
              and len(tl) == sum(1 for r in levels[L] if kc[r] == 255 or kc[r] >= M))
len_tail = {(L, M): len(tail(L, M)) for L in range(0, NMAX + 2) for M in range(1, LIMIT + 1)}
for D in range(0, NMAX + 1):
    for E in range(D, NMAX + 1):
        P = 3 ** D
        for M in range(1, LIMIT + 1):
            a, b = len_tail[(D, M)], len_tail[(E, M)]
            check('tail_length_mono (D = %d, E = %d)' % (D, E), a <= b, (D, E, M, a, b))
            res = set(x % P for x in tail(E, M))
            check('tail_descendant (D = %d, E = %d)' % (D, E), all(r in res for r in tail(D, M)), (D, E, M))

# the level-13 table of rA11b_tables.lean against surv (14) built by the odometer law
src = LEAN_TABLES.read_text()
m = re.search(r'def table13 : List Nat :=\s*\[(.*?)\]', src, re.S)
table13 = [int(z) for z in re.findall(r'\d+', m.group(1))]
if NMAX == 12:
    check('level-13 table has the 8192 members of surv 14', sorted(table13) == sorted(levels[13]) and len(table13) == 8192)
kc13 = {r: (kc[r] if r < N3 else (255 if kill_column(r) is None else kill_column(r))) for r in table13}
for M in range(1, LIMIT + 1):
    a = sum(1 for r in table13 if kc13[r] == 255 or kc13[r] >= M)
    if NMAX == 12:
        check('tail_thirteen (M = %d)' % M, a == len_tail[(13, M)], (M, a, len_tail[(13, M)]))
        check('tail_ge_table (D = 13, M = %d)' % M, a <= len_tail[(13, M)], (D, M))

# ----------------------------------------------------------------------------------------------
print('\n=== 3. the receipts')
src = LEAN.read_text()
pat = re.compile(r'theorem record_(\d+) : \(∀ p, p < (\d+) → R7B\.digitMod \1 p ≠ 2\) ∧\s*'
                 r'R7B\.digitMod \1 \2 = 2 ∧\s*R4A\.D \1 = (\d+)', re.S)
receipts = pat.findall(src)
print(f'    {len(receipts)} receipts in {LEAN.name}')
for K, c, Dk in receipts:
    K, c, Dk = int(K), int(c), int(Dk)
    x = 4 ** K if K <= 20000 else None         # the exact integer (small exponents only)
    # the digits of 4 ^ K below column c + 1 from the residue modulo 3 ^ (c + 1) ...
    res = pow(4, K, 3 ** (c + 1))
    dg = digits(K, c + 1)
    check('record_%d (no digit 2 below the kill column)' % K, all(dg[p] != 2 for p in range(c)), (K, c))
    check('record_%d (digit 2 in the kill column)' % K, dg[c] == 2, (K, c))
    check('record_%d (digit count)' % K, digit_count(K) == Dk, (K, Dk))
    # ... against the exact integer (small exponents) and against a second construction of the residue:
    # the product of the powers 4 ^ (3 ^ j) over the ternary digits of K (the lift identity of
    # quiet_tree.lean), in the opposite direction (most significant digit first)
    M = 3 ** (c + 1)
    y = 1
    for t in ternary(K):
        y = y * y % M * y % M                      # the cube: one ternary digit of the exponent
        if t == 1:
            y = y * 4 % M
        elif t == 2:
            y = y * 16 % M
    check('record_%d (residue by the ternary digits of K)' % K, y == res, (K, c))
    if x is not None:
        check('record_%d (the exact integer 4 ^ K)' % K, dg == [d(p, x) for p in range(c + 1)], (K, c))
    check('kill_%d (theorems present)' % K, ('theorem kill_%d : R4A.killColumn %d = some %d :=' % (K, K, c)) in src)
    check('kill_%d' % K, [p for p in range(c + 1) if dg[p] == 2] == [c] and c < 2 * K, (K, c))
    check('mem_surv_%d (theorem present)' % K, ('theorem mem_surv_%d : %d ∈ surv %d :=' % (K, K, c)) in src)
    check('mem_surv_%d' % K, K < 3 ** (c - 1) and all(dg[p] != 2 for p in range(c)), (K, c))
    check('record_%d (kill column <= 3 D (K) + 3)' % K, c <= 3 * Dk + 3, (K, c, Dk))
    print(f'    K = {K}: kill column {c}, D (K) = {Dk}, 3 D (K) + 3 - c = {3 * Dk + 3 - c}')

# ----------------------------------------------------------------------------------------------
print('\n=== 4. the refuted form: a lift different from r')
first = None
count = 0
for D in range(0, NMAX):
    Snext = set(levels[D + 1])
    for r in levels[D]:
        c = kc[r]
        if c == 255:
            continue
        if not any(x in Snext and kcv(x) >= c for x, _ in lifts(r, D)[1:]):
            count += 1
            if first is None:
                first = (D, r, c, [(x, kc[x] if kc[x] != 255 else None) for x, _ in lifts(r, D)[1:]])
print(f'    members r of a level with a kill column whose non-trivial lifts (t = 1, 2) in the next level '
      f'all have a smaller kill column: {count} (levels <= {NMAX - 1})')
print(f'    smallest counterexample (D, r, c, the non-trivial lifts with their kill columns): {first}')

# ----------------------------------------------------------------------------------------------
if DEEP:
    print('\n=== 5. the maximisers at D = 23 and D = 24 by two independent constructions')
    CH = 13
    T = 3 ** CH
    first2 = array('B', bytes(T))
    first2[0] = CH
    for v in range(1, T):
        a, w = v % 3, v // 3
        first2[v] = 0 if a == 2 else (CH if w == 0 else first2[w] + 1)

    def kill_from(x, nch):
        base = 0
        for _ in range(nch):
            x, v = divmod(x, T)
            f = first2[v]
            if f < CH:
                return base + f
            base += CH
        return None

    for D in (23, 24):
        lim = 3 * D + 6
        M = 3 ** (lim + 1)
        nch = (lim + 1 + CH - 1) // CH
        NB = (M.bit_length() + 7) // 8
        t1 = time.time()
        # construction A: the direct modular powers of the members of surv (D + 1)
        S = levels[0]
        for j in range(0, D):
            S = array('Q', (x for r in S for x, col in lifts(r, j) if col != 2))
        assert len(S) == 2 ** D
        distA = Counter()
        csA = array('B', bytes(len(S)))
        for i, r in enumerate(S):
            c = kill_from(pow(4, r, M), nch)
            distA[c] += 1
            csA[i] = 255 if c is None else c
        # construction B: the residues propagated by the lift identity from the level-13 table
        cur = array('Q', table13)
        res = bytearray()
        for r in table13:
            res += pow(4, r, M).to_bytes(NB, 'little')
        # the table is level 13 (= surv 14); the lift at j produces level j + 1, so the lifts at
        # j = 13 .. D - 1 produce level D = surv (D + 1)
        for j in range(13, D):
            last = j == D - 1
            g = pow(4, 3 ** j, M)
            g2 = g * g % M
            P = 3 ** (j + 1)
            nxt = array('Q')
            nres = bytearray()
            distB = Counter() if last else None
            for i in range(len(cur)):
                r = cur[i]
                x = int.from_bytes(res[i * NB:(i + 1) * NB], 'little')
                a = x // P % 3
                for t in range(3):
                    if (a + t) % 3 != 2:
                        y = x if t == 0 else (x * g % M if t == 1 else x * g2 % M)
                        if last:
                            distB[kill_from(y, nch)] += 1
                        else:
                            nxt.append(r + t * 3 ** j)
                            nres += y.to_bytes(NB, 'little')
            if last:
                break
            cur, res = nxt, nres
        key = lambda kv: (kv[0] is None, kv[0] if kv[0] is not None else 0)
        check('deep level %d: the two constructions give the same kill-column distribution' % D, distA == distB,
              (sorted(distA.items(), key=key)[:5], sorted(distB.items(), key=key)[:5]))
        mx = max(k for k in distA if k is not None)
        arg = [r for r, v in zip(S, csA) if v == mx]
        print(f'    D = {D}: maximum of the kill column {mx}, maximisers {arg}, quiet {distA[None]} '
              f'({time.time() - t1:.1f} s)')
        for K, c, Dk in receipts:
            K, c = int(K), int(c)
            if 3 ** (D - 1) <= K < 3 ** D:
                check('deep level %d: K = %d is a maximiser' % (D, K), c == mx and K in arg, (K, c, mx))
                check('deep level %d: %d is the smallest maximiser' % (D, K), K == min(arg), (K, min(arg)))
        del S, csA, res

# ----------------------------------------------------------------------------------------------
total_match = sum(MATCH.values())
total_mismatch = sum(MISMATCH.values())
print(f'\nMATCH: {total_match}  MISMATCH: {total_mismatch}  ({len(MATCH)} checks, {time.time() - t0:.1f} s)')
for name in sorted(MISMATCH):
    if MISMATCH[name]:
        print(f'  MISMATCH {name}: {MISMATCH[name]}')
for name, info in FAILS:
    print('  fail:', name, info)
sys.exit(1 if total_mismatch else 0)
