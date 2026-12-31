#!/usr/bin/env python3
"""
r10c_check.py — exact-arithmetic cross-check of the r10c additions to
OPERATION-114-SESSION-3/lean/r9a_crown.lean (the consolidation seat: the crown extended with the
modules that landed after it — the 2-adic laws of r8a_twoadic, the omega tail of r8c_omegatail, the
cube laws of r6c_cube / r6b_distances and the separation attack of r9c_separation).

Everything here is plain Python integer arithmetic (run with `python3 -I`).  The Lean definitions are
mirrored exactly:

  d p x            = x / 3 ^ p % 3                                            (spine.lean)
  quiet x          : no ternary digit of x equals 2
  Shadow m         : quiet (4 ^ m)                                            (R4D.Shadow)
  EternallyShadowed m : ∀ L p, p < L + 1 → d p (4 ^ m) ≠ 2                   (R9A / R9C)
  cleanQuot m      = (4 ^ m - 1) / 3                                          (R9A / R9C)
  RemainingContent : ∀ m ≥ 5, ¬ EternallyShadowed m                           (R9A / R9C)
  v2 n             : the 2-adic valuation (v2 0 = 0)                          (R8A.v2)
  D x              : the number of ternary digits of x (D 0 = 0)              (R4A.D)
  runsOf x         : the lengths of the maximal blocks of digits 1 of x      (R8A.runsOf, R5A.runsFrom)
  rho L            = v2 (1 + 3 + ... + 3 ^ (L - 1))                          (R8A.rho)
  countEq m l      : the number of entries of l equal to m                    (R8A.countEq)
  OmegaTail K      : the six clauses of the monolith's omegaShadowTailF      (R8C.OmegaTail)

The digits of 4 ^ K are read from the residue of 4 ^ K modulo 3 ^ 64 (exact); every exponent without a
digit 2 in those 64 columns is checked once more against the exact integer 4 ^ K.  The digit count
D (4 ^ K) of the exact integer 4 ^ K is computed by comparisons of the exact integers 4 ^ K and 3 ^ n.

Checks (each line prints MATCH/MISMATCH counts; everything on ALL K < 3 ^ 12 unless stated):
  1. the new equivalences on the sample: the shadows below 3 ^ 12 are exactly 0, 1, 4; the gate, the
     clean-word equation, the even-exponent form, the remaining content and the tail input are all true
     on the sample (hence equivalent on it); the pointwise identities behind them (column q + 1 of 4 ^ m
     is column q of cleanQuot m; Shadow m ↔ clean quotient quiet; 5 ≤ K < 8 loud; OmegaTail for the
     level-13 survivor classes above 500 with 1 ≤ v3 ≤ 4, the receipt of r8c);
  2. the new portrait conjuncts: on the shadows 0, 1, 4 (the cube core on the shadow 0, which is
     divisible by 3), and their ingredients on all K < 3 ^ 12 (the 2-adic valuation and the digit
     count of 4 ^ K; the bottom-half law; the clean-word reduction; the cube identities and the
     partial-shadow cube law; the parity law of the blocks on all quiet numbers below 3 ^ 12; the
     valuation of every block below 2 K; the cancellation on the shadow 4);
  3. the new loud-majority conjuncts: digit counts of 4 ^ K, the escape certificates (dirty column,
     leading digit 2), the trivial valuation bound;
  4. the new sufficient conditions: the two 2-adic laws on all quiet numbers below 3 ^ 18 (receipts);
     TailF and the clean-word equation have no instance below 3 ^ 12 (UNTESTED), their receipts are
     checked.

Usage: python3 -I r10c_check.py [--fast]      (--fast: all K < 3 ^ 10)
"""
import random
import sys
import time
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent / 'lean'
FAST = '--fast' in sys.argv
L = 10 if FAST else 12          # every K < 3 ^ L
N = 3 ** L
W = 64                         # columns of 4 ^ K read from the residue modulo 3 ^ W
SHADOWS = (0, 1, 4)
EXACT = 20000                  # exact integers 4 ^ K for every K < EXACT
SCALES_ALL = 21                # the bottom-half law at every scale ≤ 21 for every K, at 34, 55, 64 too
SCALES = list(range(1, SCALES_ALL + 1)) + [34, 55, 64]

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


def ternary(K):
    out = []
    while K:
        out.append(K % 3)
        K //= 3
    return out  # LSB first


def digit_count(K):
    return len(ternary(K))


def digits_mod(K, n=W):
    """Columns 0 .. n-1 of 4 ^ K from its residue modulo 3 ^ n (exact)."""
    x = pow(4, K, 3 ** n)
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out


def digits_exact(K):
    """All columns of the exact integer 4 ^ K."""
    x = 4 ** K
    out = []
    while x:
        out.append(x % 3)
        x //= 3
    return out


def digit_count_pow4(K):
    """D (4 ^ K) for a large K: the least n with 4 ^ K < 3 ^ n, by binary search on exact integers."""
    x = 1 << (2 * K)
    lo = (5 * K) // 4 - 2
    hi = 2 * K + 2
    while lo < hi:
        mid = (lo + hi) // 2
        if x < 3 ** mid:
            hi = mid
        else:
            lo = mid + 1
    return lo


def clean_quot_digits(m, n=W - 1):
    """Columns 0 .. n-1 of cleanQuot m = (4 ^ m - 1) / 3, from the residue of 4 ^ m modulo 3 ^ (n + 1)."""
    r = pow(4, m, 3 ** (n + 1))
    z = (r - 1) // 3            # exact: 4 ^ m ≡ 1 (mod 3), and z ≡ cleanQuot m (mod 3 ^ n)
    out = []
    for _ in range(n):
        out.append(z % 3)
        z //= 3
    return out


def first_two(dg):
    for p, v in enumerate(dg):
        if v == 2:
            return p
    return None


def v2(n):
    if n == 0:
        return 0
    return (n & -n).bit_length() - 1


def v3(n):
    s = 0
    while n > 0 and n % 3 == 0:
        n //= 3
        s += 1
    return s


def runs_of_digits(dg):
    """The lengths of the maximal blocks of digits 1 of a digit string (LSB first; R5A.runsFrom)."""
    out = []
    c = 0
    for v in dg:
        if v == 1:
            c += 1
        elif c:
            out.append(c)
            c = 0
    if c:
        out.append(c)
    return out


def runs_of(x):
    return runs_of_digits(ternary(x))


def rho(Len):
    s = 0
    p = 1
    for _ in range(Len):
        s += p
        p *= 3
    return v2(s)


def count_eq(m, l):
    return sum(1 for Len in l if rho(Len) == m)


# ---- the omega tail of r8c_omegatail (mirrored from r8c_check.py) ----
def e_mod(s, m):
    """e s % 3 ^ m through modular arithmetic (cutModB (3 ^ s) s m)."""
    M = 3 ** (m + s + 1)
    return ((pow(4, 3 ** s, M) - 1) // 3 ** (s + 1)) % 3 ** m


def cut_mod(K, s, m):
    """omegaCutWord s core % 3 ^ m for K = 3 ^ s * core, through modular arithmetic."""
    M = 3 ** (m + s + 1)
    return ((pow(4, K, M) - 1) // 3 ** (s + 1)) % 3 ** m


def omega_tail(K, s, core):
    """The clauses of OmegaTail for K = 3 ^ s * core with s ≥ 1 (clause 5 is void when s ≥ 1)."""
    ok = core % 9 == 4 or (1 <= s and core % 9 == 7)
    ok = ok and cut_mod(K, s, s + 2) < 2 * 3 ** (s + 1)
    x = (e_mod(s, s + 3) * core) % 3 ** (s + 3)
    ok = ok and (core % 9 != 4 or 3 ** (s + 2) <= x)
    ok = ok and (core % 9 != 7 or (x < 3 ** (s + 2) or 2 * 3 ** (s + 2) <= x))
    ok = ok and all(cut_mod(K, s, k) < 2 * 3 ** (k - 1) for k in range(3, s + 2))
    return ok


random.seed(114)

# ---- 0. the exponents below 3 ^ L: digits and shadows ----
t0 = time.time()
DIG = {}
KC = {}
for K in range(N):
    dg = digits_mod(K)
    DIG[K] = dg
    KC[K] = first_two(dg)
candidates = [K for K in range(N) if KC[K] is None]
for K in candidates:
    check(f'candidate {K}: exact integer 4 ^ {K} is quiet ({len(digits_exact(K))} ternary digits)',
          2 not in digits_exact(K))
check(f'the shadows below 3 ^ {L} are exactly 0, 1, 4 (exact integers)', sorted(candidates) == list(SHADOWS))
SH = set(candidates)
print(f'=== 0. {N} exponents read; shadows: {sorted(SH)}  ({time.time() - t0:.1f} s)')

# ==============================================================================================
print(f'=== 1. the new equivalences on all K < 3 ^ {L}')
# 1a. the clean-word reduction, pointwise identity
t0 = time.time()
for m in range(N):
    dg = DIG[m]
    cq = clean_quot_digits(m)
    check('column q + 1 of 4 ^ m is column q of cleanQuot m (q < 63)', cq == dg[1:])
    check('Shadow m ↔ cleanQuot m quiet (63 columns)', (2 not in dg) == (2 not in cq))
for m in range(0, 13):
    z = (4 ** m - 1) // 3
    check('cleanQuot m exact: 4 ^ m = 3 * cleanQuot m + 1 and its digits are columns 1.. of 4 ^ m',
          4 ** m == 3 * z + 1 and ternary(z) == digits_exact(m)[1:])
# 1b. the gate, the clean-word equation, the even-exponent form, the remaining content on the sample
gate_sample = all(K not in SH for K in range(5, N))
clean_sample = all(first_two(clean_quot_digits(m)) is not None for m in range(5, N))
eight_sample = all(KC[K] is not None for K in range(8, N))
remaining_sample = all(2 in DIG[m] for m in range(5, N))
check('Gate on the sample: no shadow with 5 ≤ K < 3 ^ L', gate_sample)
check('clean-word equation on the sample: every 5 ≤ m < 3 ^ L has a dirty column in cleanQuot m (< 63)',
      clean_sample)
check('even-exponent form on the sample: every 8 ≤ K < 3 ^ L has a digit 2 (< 64)', eight_sample)
check('the exponents 5, 6, 7 are loud (the kernel receipt behind gate_iff_eight)',
      all(KC[K] is not None for K in (5, 6, 7)))
check('RemainingContent on the sample: no exponent 5 ≤ m < 3 ^ L is eternally shadowed', remaining_sample)
check('Gate ↔ clean-word equation ↔ even-exponent form ↔ remaining content (all true on the sample)',
      gate_sample and clean_sample and eight_sample and remaining_sample)
for K in range(5, N):
    loud = 2 in DIG[K]
    check('pointwise (K ≥ 5): a digit 2 in 4 ^ K ↔ a digit 2 in cleanQuot K',
          loud == (first_two(clean_quot_digits(K)) is not None))
    check('pointwise (K ≥ 5): K is loud, so the even-exponent form and the gate agree at K', loud)
print(f'    ({time.time() - t0:.1f} s)')
# 1c. the tail input: OmegaTail for the level-13 survivor classes above 500 with 1 ≤ v3 ≤ 4 (r8c receipt)
LEVEL_DEPTH = min(L, 12)
level = [0]
for n in range(0, LEVEL_DEPTH):
    level = [r + t * 3 ** n for r in level for t in range(3) if DIG[r + t * 3 ** n][n + 1] != 2]
check(f'level {LEVEL_DEPTH + 1} has 2 ^ {LEVEL_DEPTH} classes', len(level) == 2 ** LEVEL_DEPTH)
count_tail = 0
if LEVEL_DEPTH == 12:
    # the receipt of r8c: the tail clauses of a survivor class need the digits of 4 ^ r up to column 13
    for r in level:
        if 500 < r and 1 <= v3(r) <= 4:
            count_tail += 1
            ok = omega_tail(r, v3(r), r // 3 ** v3(r))
            check('OmegaTail r for the level-13 survivors above 500 with 1 ≤ v3 ≤ 4 (tail_clauses_survivors)',
                  ok, r)
            check('TailF on the instance: OmegaTail r → r has a digit 2 (kill column %s)' % KC[r],
                  KC[r] is not None)
    check('number of level-13 survivors above 500 with 1 ≤ v3 ≤ 4 is 1918', count_tail == 1918)
else:
    print('    (fast mode: the tail receipt of r8c needs level 13; skipped)')
tail_sample = all(KC[K] is not None for K in range(501, N))
check('TailF on the sample: every 500 < K < 3 ^ L has a digit 2 (so TailF holds whatever OmegaTail says)',
      tail_sample)
check('Gate ↔ TailF (both true on the sample)', gate_sample and tail_sample)
count_random = 0
for _ in range(3000):
    K = random.randint(501, N - 1)
    s = v3(K)
    if s == 0:
        continue
    count_random += 1
    ot = omega_tail(K, s, K // 3 ** s)
    check('random exponent with v3 ≥ 1: OmegaTail K → K has a digit 2', (not ot) or KC[K] is not None,
          (K, s, ot))
check('random sample with v3 ≥ 1 is not empty', count_random > 0)

# ==============================================================================================
print('=== 2. the new portrait conjuncts')
# 2a. on the shadows 0, 1, 4
for m in SHADOWS:
    x = 4 ** m
    check(f'{m}: v2 (4 ^ m) = 2 m', v2(x) == 2 * m)
    if m >= 1:
        check(f'{m}: 4 ^ m < 3 ^ (2 m) (the bound needs m ≥ 1: 4 ^ 0 = 3 ^ 0 = 1)', x < 3 ** (2 * m))
    else:
        check('0: 4 ^ 0 = 3 ^ 0 (the valuation bound 4 ^ m < 3 ^ (2 m) is stated for m ≥ 1)',
              4 ** 0 == 3 ** 0)
    tr = runs_of(x)
    if m >= 1:
        check(f'{m}: an even number of blocks of odd length (blocks {tr})', count_eq(0, tr) % 2 == 0)
    if m >= 2:
        check(f'{m}: the blocks are not a single block (blocks {tr})', len(tr) != 1)
        m0 = min(rho(Len) for Len in tr)
        check(f'{m}: the least block valuation {m0} is attained by at least two blocks',
              all(rho(Len) >= m0 for Len in tr) and count_eq(m0, tr) >= 2)
    for k in range(0, 2 * m + 3):
        check(f'{m}: window at scale {k} lies in the bottom half', x % 3 ** k <= (3 ** k - 1) // 2)
    check(f'{m}: cleanQuot m is quiet (exact)', 2 not in ternary((x - 1) // 3))
    if m % 3 == 0:
        k = m // 3
        y = 4 ** k
        check(f'{m} = 3 · {k}: cube core: k % 3 ≠ 2, k % 9 ≠ 1, y ^ 3 = 4 ^ m quiet, d 0 y = 1, '
              f'y % 9 ∈ {{1, 4}}, d 2 (4 ^ m) = d 1 y, d 3 (4 ^ m) = (2 d 1 y + d 2 y) % 3',
              k % 3 != 2 and k % 9 != 1 and 2 not in ternary(y ** 3) and d(0, y) == 1
              and y % 9 in (1, 4) and d(2, x) == d(1, y) and d(3, x) == (2 * d(1, y) + d(2, y)) % 3)
        if 2 not in ternary(y):
            check(f'{m}: cube_force conjunct on the quiet core', d(1, y) != 1 or d(2, y) == 1)
    else:
        check(f'{m}: m % 3 ≠ 0 (the cube conjunct is void)', True)
check('the shadows divisible by 3 below 3 ^ L are exactly [0] (the cube conjunct has one instance)',
      sorted(K for K in SH if K % 3 == 0) == [0])
# 2b. the 2-adic valuation and the digit count of 4 ^ K
t0 = time.time()
x = 1
p3 = 3
n = 1                                   # D (4 ^ 0) = 1: 4 ^ 0 = 1 < 3 ^ 1
for K in range(EXACT):
    if K > 0:
        x *= 4
        while x >= p3:                  # 4 ^ K ≥ 3 ^ n: one more digit (the count grows by 1 or 2)
            n += 1
            p3 *= 3
    check('K < 20000: D (4 ^ K) is the least n with 4 ^ K < 3 ^ n (exact integers)',
          x < p3 and (n == 1 or x >= p3 // 3))
    check('K < 20000: v2 (4 ^ K) = 2 K (exact integer)', v2(x) == 2 * K)
    check('K < 20000: 5 K / 4 < D (4 ^ K) ≤ 2 K − 3 for K ≥ 5 (exact integer)',
          K < 5 or (5 * K // 4 < n <= 2 * K - 3))
    check('K < 20000: 4 ^ K < 3 ^ (2 K) for K ≥ 1 (exact integer)', K < 1 or x < 3 ** (2 * K))
sample = random.sample(range(EXACT, N), 600) if N > EXACT else []
for K in sample:
    xk = 1 << (2 * K)
    check('random K: v2 (4 ^ K) = 2 K (exact integer)', v2(xk) == 2 * K)
    check('random K: 5 K / 4 < D (4 ^ K) ≤ 2 K − 3 (exact integers)',
          5 * K // 4 < digit_count_pow4(K) <= 2 * K - 3)
    check('random K: 4 ^ K < 3 ^ (2 K) (exact integers)', xk < 3 ** (2 * K))
check('digit_count_pow4 agrees with ternary on the exact range',
      all(digit_count_pow4(K) == digit_count(4 ** K) for K in range(0, 300)))
print(f'    ({time.time() - t0:.1f} s)  exact 4 ^ K for K < {EXACT} and {len(sample)} random K')
# 2c. the bottom-half law and the escape certificates (window form, all K)
t0 = time.time()
for K in range(N):
    dg = DIG[K]
    win = 0
    p3 = 1
    c = KC[K]
    for k in range(1, SCALES[-1] + 1):
        win += dg[k - 1] * p3
        if k in SCALES:
            # one direction of the law at a single scale: clean below k → the window lies in the bottom half
            check(f'bottom-half law at scale {k}: no digit 2 below {k} → window ≤ (3 ^ {k} − 1) / 2',
                  (2 in dg[:k]) or (win <= (3 ** k - 1) // 2))
            # the converse at a single scale holds when the top column of the window is dirty
            check(f'dirty top column {k - 1} (window form): the window at scale {k} lies in the top half',
                  dg[k - 1] != 2 or (3 ** k - 1) // 2 < win)
            check(f'leading digit 2 at column {k - 1} (window form): 2 · 3 ^ {k - 1} ≤ window → digit 2',
                  (2 * p3 > win) or dg[k - 1] == 2)
            if c is not None and k == c + 1:
                check('the window at scale (kill column + 1) lies in the top half: the converse direction of '
                      'the bottom-half law', (3 ** k - 1) // 2 < win)
        p3 *= 3
print(f'    ({time.time() - t0:.1f} s)')
# the full law (every scale) on the exact integers: clean ↔ every window in the bottom half
refuted = None
for m in range(0, 400):
    x = 4 ** m
    dg = digits_exact(m)
    allwin = all(x % 3 ** k <= (3 ** k - 1) // 2 for k in range(0, len(dg) + 3))
    check('m < 400 (exact): 4 ^ m is quiet ↔ every window of 4 ^ m lies in the bottom half',
          (2 not in dg) == allwin)
    if refuted is None:
        for k in range(0, len(dg) + 3):
            if x % 3 ** k <= (3 ** k - 1) // 2 and 2 in dg[:k]:
                refuted = (m, x, k)
                break
check('REFUTED FORM recorded: a single window in the bottom half does not imply a clean window; the smallest '
      'power of four with a digit 2 below a scale whose window lies in the bottom half is 4 ^ 2 = 16 = 121₃ '
      'at scale 4 (16 ≤ 40 = 1111₃)', refuted is not None and refuted[0] == 2 and refuted[2] == 4, refuted)
print(f'    refuted single-scale converse: smallest instance {refuted}')
# the escape certificates in full form (4 ^ m < 3 ^ (ℓ + 1)) on the exact integers
for m in range(0, 400):
    x = 4 ** m
    dg = digits_exact(m)
    Dm = len(dg)
    half = 2 * 3 ** (Dm - 1)
    check('m < 400: a leading digit 2 (4 ^ m < 3 ^ D and 2 · 3 ^ (D − 1) ≤ 4 ^ m) makes m loud',
          half > x or dg[Dm - 1] == 2)
    c = first_two(dg)
    if c is not None:
        check('m < 400: dirty column c escapes the bottom half (exact)',
              (3 ** (c + 1) - 1) // 2 < x % 3 ** (c + 1))
# 2d. the cube identities and the partial-shadow cube law on all K = 3 k < 3 ^ L
print('--- the cube facts')
count_partial = 0
for k in range((N - 1) // 3 + 1):
    K = 3 * k
    dgk = DIG[k]
    dgK = DIG[K]
    check('d 0 (4 ^ k) = 1', dgk[0] == 1)
    check('cube identity: d 2 (4 ^ (3 k)) = d 1 (4 ^ k)', dgK[2] == dgk[1])
    if dgk[1] != 2:
        check('cube identity: d 3 (4 ^ (3 k)) = (2 d 1 (4 ^ k) + d 2 (4 ^ k)) % 3',
              dgK[3] == (2 * dgk[1] + dgk[2]) % 3)
    if k % 3 == 2:
        check('k ≡ 2 (mod 3): column 1 of 4 ^ k is 2, so column 2 of 4 ^ (3 k) is 2',
              dgk[1] == 2 and dgK[2] == 2)
    if k % 9 == 1 and k >= 1:
        check('k ≡ 1 (mod 9): columns 1, 2 of 4 ^ k are 1, 0 and column 3 of 4 ^ (3 k) is 2',
              dgk[1] == 1 and dgk[2] == 0 and dgK[3] == 2)
    if 2 not in dgK[:4]:
        count_partial += 1
        check('partial shadow K = 3 k (columns 0..3 of 4 ^ K quiet): k % 3 ≠ 2, k % 9 ≠ 1, '
              '4 ^ k % 9 ∈ {1, 4}, d 2 (4 ^ K) = d 1 (4 ^ k) ≠ 2, column 3 of 4 ^ K = (2 d 1 + d 2) % 3',
              k % 3 != 2 and k % 9 != 1 and pow(4, k, 9) in (1, 4)
              and dgK[2] == dgk[1] != 2 and dgK[3] == (2 * dgk[1] + dgk[2]) % 3)
print(f'    partial shadows K = 3 k with columns 0..3 quiet: {count_partial}')
count_force = 0
for k in range((N - 1) // 3 + 1):
    if 2 not in DIG[k] and 2 not in DIG[3 * k] and DIG[k][1] == 1:
        count_force += 1
        check('cube_force: 4 ^ k and 4 ^ (3 k) quiet, d 1 (4 ^ k) = 1 → d 2 (4 ^ k) = 1, '
              'and d 3 (4 ^ k) = 1 → d 4 (4 ^ k) = 1',
              DIG[k][2] == 1 and (DIG[k][3] != 1 or DIG[k][4] == 1))
print(f'    instances of the cube_force conjunct below 3 ^ {L}: {count_force}')
# the forced digits of a quiet y with a quiet cube on all quiet y < 3 ^ L (the lane's law, receipt)
count_cf = 0
for y in range(N):
    tr = ternary(y)
    if 2 in tr or y % 3 != 1:
        continue
    if 2 in ternary(y ** 3):
        continue
    if len(tr) > 1 and tr[1] == 1:
        count_cf += 1
        digt = lambda i: tr[i] if i < len(tr) else 0
        check('quiet y ≡ 1 (mod 3) with a quiet cube and d 1 y = 1: d 2 y = 1; d 3 y = 1 → d 4 y = 1',
              digt(2) == 1 and (digt(3) != 1 or digt(4) == 1), y)
print(f'    quiet y < 3 ^ {L} with a quiet cube and d 1 y = 1: {count_cf}')
# 2e. the blocks: parity law on all quiet x < 3 ^ L, valuations of the blocks
t0 = time.time()
quiet_small = []
for x in range(N):
    tr = ternary(x)
    if 2 not in tr:
        quiet_small.append(x)
check(f'the quiet numbers below 3 ^ {L} number 2 ^ {L}', len(quiet_small) == 2 ** L)
for x in quiet_small:
    check('quiet x: x % 2 = countEq 0 (runsOf x) % 2 (an even number of odd blocks iff x is even)',
          x % 2 == count_eq(0, runs_of(x)) % 2, x)
for Len in range(1, 65):
    check('rho L = 0 for odd L, rho (2 j) = 1 + v2 (2 j) for even L',
          rho(Len) == (0 if Len % 2 == 1 else 1 + v2(Len)), Len)
    for K in (2, 3, 5, 10):
        if Len <= 2 * K:
            check(f'rho L < 2 K for L ≤ 2 K (K = {K})', rho(Len) < 2 * K, (Len, K))
check('rho 3 = 0 and rho 1 = 0 (the two blocks of 256 = 100111₃)', rho(3) == 0 and rho(1) == 0)
check('the blocks of 256 are [3, 1] (R8A.runs_256)', runs_of(256) == [3, 1])
for m in range(0, 13):
    check('runsOf (4 ^ m) is not empty (column 0 is 1)', len(runs_of(4 ** m)) >= 1)
print(f'    ({time.time() - t0:.1f} s)')

# ==============================================================================================
print('=== 3. the trivial valuation bound')
for x in range(1, 200000):
    check('1 ≤ x < 200000: v2 x < 2 · D x', v2(x) < 2 * digit_count(x))
for _ in range(3000):
    x = random.randint(1, 10 ** 15)
    check('random x: v2 x < 2 · D x', v2(x) < 2 * digit_count(x))

# ==============================================================================================
print('=== 4. the new sufficient conditions (receipts)')
print('UNTESTED  TailF, the clean-word equation: no exponent ≥ 5 below 3 ^ L is a shadow, so the')
print('          hypotheses have no instance on which the implication could fail; both sides are true')
print('          on the sample (section 1).')
E = 18 if not FAST else 12
law_ok = True
ratio_ok = True
count_q = 0
maxdiff = -10 ** 9
pow3s = [3 ** i for i in range(E)]
for mask in range(1, 2 ** E):
    # the quiet numbers with at most E digits are the numbers whose ternary digits are the bits of mask
    mm = mask
    x = 0
    i = 0
    while mm:
        if mm & 1:
            x += pow3s[i]
        mm >>= 1
        i += 1
    Dx = i
    v = v2(x)
    count_q += 1
    if v > Dx + 2:
        law_ok = False
    if 3 * v > 4 * Dx:
        ratio_ok = False
    if v - Dx > maxdiff:
        maxdiff = v - Dx
check(f'TwoadicLaw receipt: v2 x ≤ D x + 2 for every quiet 1 ≤ x < 3 ^ {E} '
      f'({count_q} numbers; max v2 x − D x = {maxdiff})', law_ok)
check(f'TwoadicRatio receipt: 3 · v2 x ≤ 4 · D x for every quiet 1 ≤ x < 3 ^ {E}', ratio_ok)
check('the quiet numbers 1 ≤ x < 3 ^ E number 2 ^ E − 1', count_q == 2 ** E - 1)

print()
total_m = 0
total_x = 0
for name in sorted(MATCH):
    print(f'MATCH {MATCH[name]:>9}  MISMATCH {MISMATCH[name]:>3}  {name}')
    total_m += MATCH[name]
    total_x += MISMATCH[name]
print(f'TOTAL MATCH {total_m}  MISMATCH {total_x}')
if FAILS:
    print('FAILS:')
    for name, info in FAILS:
        print('  ', name, info)
sys.exit(1 if total_x else 0)
