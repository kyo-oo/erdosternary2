#!/usr/bin/env python3
"""
r7c_check.py — exact-arithmetic cross-check of OPERATION-114-SESSION-3/lean/r7c_records.lean (seat r7c).

Everything here is plain Python integer arithmetic (run with `python3 -I`). The Lean definitions are
mirrored literally:

  d p x          = x / 3 ^ p % 3                                   (spine.lean)
  quietN n r     : no digit 2 in the columns 0 .. n-1 of 4 ^ r     (quiet_tree.lean)
  surv (n + 1)   : the classes below 3 ^ n whose columns 0 .. n are free of 2, built by the lift law
                   (`liftRes`, the odometer law) and compared with the direct enumeration below 3 ^ 12
  killColumn K   : the first column q < 2 * K with d q (4 ^ K) = 2 (`firstTwoFrom 0 (2 * K) K`), or none
                   (for K >= 1 none ↔ 4 ^ K is quiet, R4A.killColumn_none_iff_quiet; every column of 4 ^ K
                   at or above 2 * K is 0, so the first 2 of the integer, if any, is the kill column)
  D K            : number of ternary digits of K (D 0 = 0)
  digitMod K p   = pow (4, K, 3 ^ (p + 1)) / 3 ^ p % 3              (r7b_modpow.lean)

Checks (each line prints MATCH/MISMATCH counts; everything on ALL K < 3 ^ 13 unless stated):
  1. the level laws: `surv_mono_digits`, `surv_mono` (every member of every level up to 14 against the
     tree built by the lift law and against the direct enumeration), `kill_ge_of_surv`, `surv_below`
     (every K < 3 ^ D for every D <= 13), `kill_max_surv` (D <= 12: the maximum over K < 3 ^ D equals
     max (D, maximum over surv (D + 1))), `kill_bound_iff_surv` (every K in [1, 3 ^ 13)),
     `killColumn_of_hasTwoBelow`, `digit_pow_zero_ne_two`, and the three refuted forms at their
     smallest counterexamples;
  2. the receipts: every `record_K` / `kill_K` theorem of the Lean file is parsed from the source and its
     kill column, its low digits and its digit count are recomputed by exact arithmetic (also against the
     exact integer 4 ^ K); the maximiser property of the new receipts is recomputed on the survivor
     levels (D <= 16, or up to the largest receipt with --full);
  3. the exact integer 4 ^ K against the modular digits for all K < 729 and 200 random K < 3 ^ 13.

Usage: python3 -I r7c_check.py [--fast] [--full]    (--fast: all K < 3 ^ 11; --full: levels to D = 22)
"""
import random
import re
from array import array
import sys
import time
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent / 'lean' / 'r7c_records.lean'
FAST = '--fast' in sys.argv
FULL = '--full' in sys.argv
N = 11 if FAST else 13          # every K < 3 ^ N
LIMIT = 72                      # kill columns are searched in the columns 0 .. LIMIT (largest receipt: 62)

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
    return out[::-1]


def digit_count(K):
    return len(ternary(K))


def digits_low(r, m):
    """Columns 0 .. m-1 of 4 ^ r from the residue modulo 3 ^ m."""
    x = pow(4, r, 3 ** m)
    out = []
    for _ in range(m):
        out.append(x % 3)
        x //= 3
    return out


def quietN(n, r):
    """quietN n r: no digit 2 in the columns 0 .. n-1 of 4 ^ r."""
    return 2 not in digits_low(r, n)


def first_two(r, lim):
    """The first column <= lim at which 4 ^ r carries the digit 2 (None if there is none)."""
    x = pow(4, r, 3 ** (lim + 1))
    for p in range(lim + 1):
        if x % 3 == 2:
            return p
        x //= 3
    return None


def exact_quiet(K):
    """Quietness of the exact integer 4 ^ K."""
    x = 4 ** K
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def kill_column(K):
    """R4A.killColumn K as an option: the first column below 2 * K carrying the digit 2 of 4 ^ K.
    The first 2 of the integer 4 ^ K, if any, lies below 2 * K (4 ^ K < 3 ^ (2 * K), K >= 1); it is
    looked up in the columns 0 .. LIMIT and the exponents without a 2 there are decided on the exact
    integer (so a kill column above LIMIT would be found and reported, not mistaken for quietness)."""
    if K == 0:
        return None
    c = first_two(K, LIMIT)
    if c is not None:
        return c
    if K <= 2000:                       # only small exponents are decided on the exact integer
        return None if exact_quiet(K) else 'ABOVE LIMIT'
    return 'UNDECIDED above the limit'


# ----------------------------------------------------------------------------------------------
# the survivor tree by the lift law (quiet_tree.lean: surv (n + 2) = (surv (n + 1)).flatMap (liftRes n))
print(f'=== 0. the survivor tree (levels 1 .. {N + 1}) by the odometer law, against the direct enumeration')
t0 = time.time()
levels = {0: [0]}                      # levels[n] = surv (n + 1)
S = [0]
for n in range(1, N + 2):
    out = []
    for r in S:
        col = pow(4, r, 3 ** (n + 1)) // 3 ** n % 3          # column n of 4 ^ r
        for t in range(3):
            if (col + t) % 3 != 2:                           # odometer: column n of the lift is col + t
                out.append(r + t * 3 ** (n - 1))
    S = out
    levels[n] = S
    check(f'0a surv {n + 1} has 2 ^ {n} members, all below 3 ^ {n}',
          len(S) == 2 ** n and all(r < 3 ** n for r in S))
    if n <= 12:
        direct = [r for r in range(3 ** n) if quietN(n + 1, r)]
        check(f'0b surv {n + 1} (lift law) = the classes below 3 ^ {n} with quietN {n + 1}', sorted(S) == direct)
sets = {n: set(levels[n]) for n in levels}
print(f'    ({time.time() - t0:.1f} s)')

# ----------------------------------------------------------------------------------------------
print(f'=== 1. level laws on all K < 3 ^ {N}')
t0 = time.time()
NK = 3 ** N
M13 = 3 ** (N + 1)
kc = array('i', bytes(4 * NK))        # kill column, -1 for none
lead = array('i', bytes(4 * NK))      # number of leading columns of 4 ^ K free of 2, capped at N + 1
quiet_list = []
for K in range(NK):
    x = pow(4, K, M13)
    lg = 0
    while lg < N + 1 and x % 3 != 2:
        x //= 3
        lg += 1
    lead[K] = lg
    c = kill_column(K)
    kc[K] = -1 if c is None else c
    if c is None:
        quiet_list.append(K)
    check('1a the kill column is found below column 73 or 4 ^ K is quiet (decided on the exact integer)', c not in ('ABOVE LIMIT', 'UNDECIDED above the limit'), K)
check(f'1b the exponents K < 3 ^ {N} without a digit 2 in 4 ^ K are exactly 0, 1, 4', quiet_list == [0, 1, 4], quiet_list)
check('1c digit_pow_zero_ne_two: columns 0 .. 60 of 4 ^ 0 carry no 2', quietN(61, 0) and d(0, 1) == 1)
def kcof(K):
    """The kill column of K as an option (None for the quiet exponents)."""
    c = kc[K]
    return None if c == -1 else c


check('1c2 the leading columns free of 2 agree with the kill column (lead = min (c, N + 1))   [all K < 3 ^ N]',
      all(lead[K] == (N + 1 if kc[K] == -1 else min(kc[K], N + 1)) for K in range(NK)))


# surv_mono_digits / surv_mono: the residue of a member of level m + 1 is a member of level n + 1 (n <= m)
for m in range(0, N + 1):
    for r in levels[m]:
        for n in range(0, m + 1):
            check(f'1d surv_mono: r ∈ surv (m + 1) → r % 3 ^ n ∈ surv (n + 1)   [all m <= {N + 1}, n <= m, all members]',
                  (r % 3 ** n) in sets[n], (m, n, r))
        check('1e surv_mono_digits: r ∈ surv (n + 2) → r % 3 ^ n ∈ surv (n + 1)   [all levels]', (r % 3 ** m) in sets[m], (m, r))

# kill_ge_of_surv, surv_below: every K < 3 ^ n, every n <= N
for n in range(0, N + 1):
    for K in range(3 ** n):
        mem = (K < 3 ** n) and (lead[K] > n)                       # K ∈ surv (n + 1): columns 0 .. n free of 2
        c = kcof(K)
        check(f'1f surv_below: K < 3 ^ n → (K ∈ surv (n + 1) ↔ ∀ c, killColumn K = some c → n + 1 ≤ c)   [n = {n}]',
              mem == (c is None or n + 1 <= c), (n, K, c, mem))
        if mem:
            check(f'1g kill_ge_of_surv: K ∈ surv (n + 1) → killColumn K = some c → n + 1 ≤ c   [n = {n}]',
                  c is None or n + 1 <= c, (n, K, c))
        check(f'1h membership agrees with the tree: K ∈ surv (n + 1) ↔ K ∈ levels[n]   [n = {n}]',
              mem == (K in sets[n]), (n, K))
# the window of the Lean search: every K >= 1 with a digit 2 has its first one below 2 * K
for K in range(1, NK):
    c = kcof(K)
    check('1i killColumn_of_hasTwoBelow (window): the first digit 2 of 4 ^ K lies below 2 * K   [1 <= K < 3 ^ N]',
          c is None or c < 2 * K, (K, c))
# killColumn_of_hasTwoBelow on the exact integers: a digit 2 below column n gives a first one below n
for K in range(1, 729):
    ex = 4 ** K
    first = None
    for p in range(2 * K):
        if d(p, ex) == 2:
            first = p
            break
    check('1j killColumn_of_hasTwoBelow: hasTwoBelow n K → the first digit 2 of 4 ^ K is some c < n   [K < 729, n in 9 values]',
          all((not any(d(q, ex) == 2 for q in range(n))) or (first is not None and first < n)
              for n in (1, 2, 3, 5, 8, 13, 21, 34, 55)) and kcof(K) == first, (K, first, kcof(K)))
    check('1j2 the windowed kill column (columns < 2 K, exact integer) is the first digit 2 or none   [K < 729]',
          first == kcof(K) and (first is not None or exact_quiet(K)))

# kill_max_surv: for D <= N - 1 the maximum over K < 3 ^ D is max (D, maximum over surv (D + 1))
for D in range(1, N):
    surv_max = max([kcof(r) for r in levels[D] if kcof(r) is not None] + [0])
    M = max(D, surv_max)
    all_max = max(kcof(K) for K in range(3 ** D) if kcof(K) is not None)
    check(f'1k kill_max_surv (D = {D}): every K < 3 ^ D has kill column <= max (D, max over surv (D + 1)) = {M}',
          all(kcof(K) is None or kcof(K) <= M for K in range(3 ** D)))
    check(f'1l the maximum over K < 3 ^ D equals max (D, max over surv (D + 1))   [D = {D}]', all_max == M)
    if M > D:
        check(f'1m sharpness (D = {D}): some member of surv (D + 1) has kill column {surv_max}', surv_max == M)

# kill_bound_iff_surv: KillBound at K ↔ K ∉ surv (3 D K + 4), every 1 <= K < 3 ^ N
viol = []
pow3 = {}
for K in range(1, NK):
    DK = digit_count(K)
    c = kcof(K)
    lhs = c is not None and c <= 3 * DK + 3
    if DK not in pow3:
        pow3[DK] = 3 ** (3 * DK + 3)
    rhs = not (K < pow3[DK] and (c is None or c >= 3 * DK + 4))
    check('1n kill_bound_iff_surv: (∃ p <= 3 D K + 3, d p (4 ^ K) = 2) ↔ K ∉ surv (3 D K + 4)   [1 <= K < 3 ^ N]',
          lhs == rhs and K < 3 ** (3 * DK + 3), (K, c, DK))
    if not lhs and K >= 5:
        viol.append(K)
    check('1o the corrected candidate bound KillBound5: 5 <= K → ∃ p <= 3 D K + 3, d p (4 ^ K) = 2   [5 <= K < 3 ^ N]',
          K < 5 or lhs, (K, c, DK))
check('1o2 R4A.KillBound (1 <= K) is REFUTED at K = 1 and K = 4: 4 ^ 1 = 11 subscript 3 and 4 ^ 4 = 100111 subscript 3',
      kcof(1) is None and kcof(4) is None and 2 not in digits_low(1, 7) and 2 not in digits_low(4, 9))
check('1o3 the level form of the corrected bound: 1 ∉ surv (3 * D 1 + 4) = surv 7 and 4 ∉ surv (3 * D 4 + 4) = surv 10 is false '
      '(both are members), so the corrected bound must start at 5',
      quietN(7, 1) and 1 < 3 ** 6 and quietN(10, 4) and 4 < 3 ** 9)
check('1p the exact digits of 4 ^ K in the columns 0 .. 3 D K + 3 agree with the modular ones   [K < 729]',
      all(all(d(p, 4 ** K) == digits_low(K, 3 * digit_count(K) + 4)[p] for p in range(3 * digit_count(K) + 4))
          for K in range(729)))
print(f'    ({time.time() - t0:.1f} s)')

# the three refuted forms, at their smallest counterexamples
check('1q REFUTED "K < 3 ^ D → (D <= c (K) ↔ K ∈ surv (D + 1))": false at K = 2, D = 1 (c = 1, 2 ∉ surv 2)',
      2 < 3 and kcof(2) == 1 and 2 not in sets[1])
check('1r REFUTED "K < 3 ^ D → (∃ c, killColumn K = some c ∧ D + 1 <= c) ↔ K ∈ surv (D + 1)": false at K = 0, D = 0',
      0 < 1 and kcof(0) is None and 0 in sets[0])
check('1s REFUTED "K ∈ surv (D + 1) ↔ ∀ c, killColumn K = some c → D + 1 <= c" without K < 3 ^ D: false at K = 3, D = 1',
      kcof(3) == 3 and 3 >= 3 ** 1 and 3 not in sets[1])
check(f'1t the quiet exponents are members of every level that reaches below them: 0 in surv 1 .. {N + 2}, '
      f'1 in surv 2 .. {N + 2}, 4 in surv 3 .. {N + 2}',
      all(0 in sets[n] for n in levels) and all(1 in sets[n] for n in levels if n >= 1) and
      all(4 in sets[n] for n in levels if n >= 2))
check('1u REFUTED form of the level law of the bound: "1 ∈ surv 7" and "4 ∈ surv 10" hold, so a bound starting at K = 1 '
      'cannot be an exclusion from a level', (1 in sets[6]) and (4 in sets[9]) if N >= 9 else quietN(7, 1) and quietN(10, 4))

# ----------------------------------------------------------------------------------------------
print('\n=== 2. the receipts of r7c_records.lean (parsed from the source)')
src = LEAN.read_text()
recs = re.findall(r'theorem record_(\d+) : \(∀ p, p < (\d+) → R7B\.digitMod \1 p ≠ 2\) ∧\s*R7B\.digitMod \1 (\d+) = 2 ∧\s*'
                  r'R4A\.D \1 = (\d+)', src)
kills = re.findall(r'theorem kill_(\d+) : R4A\.killColumn \1 = some (\d+)', src)
check(f'2a every record_K theorem of the file is well formed and its two column literals agree ({len(recs)} receipts)',
      len(recs) > 0 and all(c1 == c2 for _, c1, c2, _ in recs))
check('2b every record_K has a kill_K theorem with the same column',
      sorted(K for K, _ in kills) == sorted(K for K, _, _, _ in recs) and
      all(dict((K, c) for K, c in kills)[K] == c for K, c, _, _ in recs))
holders = []
for Ks, c1, _, Ds in recs:
    K, c, D = int(Ks), int(c1), int(Ds)
    exact = digits_low(K, c + 2)                        # modular digits 0 .. c + 1
    check(f'2c record_{K}: columns 0 .. {c - 1} of 4 ^ {K} free of 2, column {c} = 2 (modular)',
          all(exact[p] != 2 for p in range(c)) and exact[c] == 2)
    check(f'2d record_{K}: killColumn {K} = some {c} and {c} < 2 * {K}', kill_column(K) == c and c < 2 * K)
    check(f'2e record_{K}: D {K} = {D} and 3 ^ {D - 1} <= {K} < 3 ^ {D}', digit_count(K) == D and 3 ** (D - 1) <= K < 3 ** D)
    check(f'2f record_{K}: c = {c} <= 3 D + 3 = {3 * D + 3} (the candidate bound at this exponent)', c <= 3 * D + 3)
    if K <= 100000:
        ex = 4 ** K
        check(f'2g record_{K}: the exact integer 4 ^ {K} has its first digit 2 in column {c}',
              all(d(p, ex) != 2 for p in range(c)) and d(c, ex) == 2)
        sharers = {12} if K == 13 else set()        # 13 = 111 subscript 3 shares column 10 with 12 = 110 subscript 3
        check(f'2h record_{K}: every K\' < {K} has kill column < {c} or is quiet or is in {sharers or "{}"} with column {c}',
              all(kc2 is None or kc2 < c or (Kp in sharers and kc2 == c)
                  for Kp, kc2 in ((Kp, kill_column(Kp)) for Kp in range(K))))
        holders.append((K, c))
    print(f'    record_{K}: c = {c}, D = {D}, K = {"".join(map(str, ternary(K)))} subscript 3')
for Ks, cs in kills:
    check(f'2i kill_{Ks}: R4A.killColumn {Ks} = some {cs}', kill_column(int(Ks)) == int(cs))

# the digitMod form of every receipt against the literal definition of r7b_modpow.lean
def digitMod(K, p):
    return pow(4, K, 3 ** (p + 1)) // 3 ** p % 3
for Ks, c1, _, _ in recs:
    K, c = int(Ks), int(c1)
    check(f'2j record_{K}: digitMod {K} p for p < {c} is not 2 and digitMod {K} {c} = 2 (literal digitMod)',
          all(digitMod(K, p) != 2 for p in range(c)) and digitMod(K, c) == 2)

# the maximiser property of the receipts: the largest kill column over K < 3 ^ D for D <= 16 (or --full)
DMAX = 22 if FULL else 16
print(f'    maximiser property on the survivor levels D = 1 .. {DMAX}')
best = -1
first_at = {}
S = [0]
for Dn in range(1, DMAX + 2):
    out = []
    for r in S:
        col = pow(4, r, 3 ** (Dn + 1)) // 3 ** Dn % 3
        for t in range(3):
            if (col + t) % 3 != 2:
                out.append(r + t * 3 ** (Dn - 1))
    S = out
    if Dn <= DMAX:
        lim = 3 * Dn + 6
        cs = [first_two(r, lim) for r in S]
        loud = [c for c in cs if c is not None]
        check(f'2k the exponents below 3 ^ {Dn} with no digit 2 in the columns 0 .. {lim} are 0, 1, 4',
              (lambda ql: ql == [0, 1, 4][:len(ql)] and len(ql) == min(3, 2 ** Dn))([r for r, c in zip(S, cs) if c is None]))
        check(f'2l every member of surv ({Dn + 1}) has kill column >= {Dn + 1} or is quiet', all(c is None or c >= Dn + 1 for c in cs))
        m = max(loud) if loud else 0
        if loud and m > best:
            best = m
            first_at[m] = min(r for r, c in zip(S, cs) if c == m)   # the smallest exponent at column m
        check(f'2m c <= 3 D (K) + 3 for every member of surv ({Dn + 1}) (no violation below 3 ^ {Dn})',
              all(c is None or c <= 3 * digit_count(r) + 3 for r, c in zip(S, cs)))
        del cs
for Ks, c1, _, Ds in recs:
    K, c, D = int(Ks), int(c1), int(Ds)
    if K >= 3 ** DMAX:
        print(f'    record_{K} lies above 3 ^ {DMAX}: its maximiser property is not recomputed (use --full)')
        continue
    if c == 1:
        # column 1 = D is attained by K = 2 = 2 · 3 ^ 0 outside the survivor level (kill_max_surv: the max is max (D, ...))
        check('2n record_2 is the first exponent whose kill column reaches 1 (K = 0, 1 are quiet)',
              K == 2 and kcof(0) is None and kcof(1) is None)
    else:
        check(f'2n record_{K} (c = {c}): the smallest exponent below 3 ^ {DMAX} with kill column {c} is <= {K} '
              f'(it is {first_at.get(c)})', first_at.get(c, K + 1) <= K, first_at.get(c))
firsts = sorted(int(K) for K, c, _, _ in recs if first_at.get(int(c)) == int(K))
check(f'2o the exponents below 3 ^ {DMAX} at which the record grows are exactly the receipts that are the smallest at their '
      f'column ({firsts})', sorted(first_at.values()) == firsts, (sorted(first_at.values()), firsts))
# the window tables of the Lean file (kill_lt_of_table): every K' < K is 0, 1, 4 or has a modular digit 2 below c
tables = re.findall(r'theorem table_(\d+) : ∀ K\', K\' < \1 → K\' = 0 ∨ K\' = 1 ∨ K\' = 4 ∨ R7B\.quietMod (\d+) K\' = false', src)
for Ks, cs in tables:
    K, c = int(Ks), int(cs)
    check(f'2p table_{K}: every K\' < {K} is 0, 1 or 4 or has a modular digit 2 below column {c}',
          all(Kp in (0, 1, 4) or any(digitMod(Kp, p) == 2 for p in range(c)) for Kp in range(K)))
    check(f'2q table_{K} is sharp: some K\' < {K} has kill column {c - 1} or K itself has column {c}',
          kill_column(K) == c or any(kill_column(Kp) == c - 1 for Kp in range(K)))

# ----------------------------------------------------------------------------------------------
print('\n=== 3. the exact integer 4 ^ K against the modular digits')
rng = random.Random(20261231)
for K in range(729):
    ex = 4 ** K
    check('3a d p (4 ^ K) = digitMod K p for all p < 2 K + 2   [K < 729]',
          all(d(p, ex) == digitMod(K, p) for p in range(2 * K + 2)))
for K in rng.sample(range(729, NK), 200):
    ex = (4 ** K) % 3 ** 45                       # the columns 0 .. 44 of the exact integer
    check('3b d p (4 ^ K) = digitMod K p for all p < 45 and 4 ^ K < 3 ^ (2 K)   [200 random K < 3 ^ N]',
          all(d(p, ex) == digitMod(K, p) for p in range(45)) and (4 ** K).bit_length() <= (3 ** (2 * K) - 1).bit_length())

# ----------------------------------------------------------------------------------------------
print()
total_m = total_x = 0
for name in sorted(MATCH):
    print(f'MATCH {MATCH[name]:>9}  MISMATCH {MISMATCH[name]:>3}  {name}')
    total_m += MATCH[name]
    total_x += MISMATCH[name]
print(f'TOTAL MATCH {total_m}  MISMATCH {total_x}')
for name, info in FAILS:
    print('  FAIL', name, info)
sys.exit(1 if total_x else 0)
