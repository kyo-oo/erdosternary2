#!/usr/bin/env python3
"""
r7c_research.py — exact-arithmetic research of seat r7c: the kill column of 4 ^ K through D = 22
(Operation 114, session 3).  Run with `python3 -I r7c_research.py [--fast]` (--fast stops at D = 16).

Everything is exact Python integer arithmetic (`pow (4, r, 3 ^ m)` for the digits of 4 ^ r).

Definitions (as in the lane).
  d p x       = x / 3 ^ p % 3                 (spine.lean)
  quietN n r  : no digit 2 in the columns 0 .. n-1 of 4 ^ r
  surv (n+1)  : the classes r < 3 ^ n with quietN (n + 1) r  (columns 0 .. n free of 2); 2 ^ n of them
  c (K)       : the kill column, the least column of 4 ^ K carrying the digit 2 (none if 4 ^ K is quiet)
  D (K)       : the number of ternary digits of K (D 0 = 0)

Research shortcut (the identity `R7C.surv_below` of r7c_records.lean).  For K < 3 ^ D:
    K ∈ surv (D + 1)   ↔   c (K) ≥ D + 1 or 4 ^ K is quiet.
So the maximum of c (K) over K < 3 ^ D is the maximum of c (r) over the 2 ^ D members of surv (D + 1)
(the other K < 3 ^ D have c (K) ≤ D ≤ the maximum, which is at least D + 1 for every D ≥ 1: the
exponent 2 · 3 ^ (D − 1) ... see the table).  Every member of surv (D + 1) is below 3 ^ D.

Survivor lists.  Level n + 1 is built from level n by the odometer law of quiet_tree.lean: the three
lifts r + t · 3 ^ (n − 1) (t = 0, 1, 2) of a member r of surv n keep the columns 0 .. n − 1 and have
column n equal to (column n of 4 ^ r + t) % 3; the two lifts whose column n differs from 2 survive.
The construction is checked against the direct enumeration of the classes below 3 ^ n for n ≤ 12.

Output.
  1. the table D = 1 .. 22: number of survivors, maximum of c, the maximising exponents, the count of
     K < 3 ^ D with c (K) ≥ 3 D, the count of violations of the candidate bound c (K) ≤ 3 D (K) + 3
     (c (K) ≥ 3 D (K) + 4), the largest values of c (K) − 3 D and c (K) − 3 D (K), the random-model
     estimate D + log_{3/2} (2 ^ D) = 2.7095 D of the maximum;
  2. the record holders (the exponents at which the maximum over all K below 3 ^ D grows);
  3. the distribution of c (r) − D over the members of surv (D + 1) at D = 16 and D = 20 against the
     geometric law 2 ^ D · (1 / 3) · (2 / 3) ^ (c − D − 1);
  4. the maximising exponents: ternary digits, residues at smaller depths, tree path.
"""
import math
import sys
import time
from collections import Counter

FAST = '--fast' in sys.argv
DMAX = 16 if FAST else 22


def ternary(K):
    """The ternary digits of K, most significant first (empty for K = 0)."""
    out = []
    while K:
        out.append(K % 3)
        K //= 3
    return out[::-1]


def digit_count(K):
    """R4A.D."""
    return len(ternary(K))


def digits_mod(r, m):
    """The columns 0 .. m − 1 of 4 ^ r, from the residue of 4 ^ r modulo 3 ^ m."""
    x = pow(4, r, 3 ** m)
    out = []
    for _ in range(m):
        out.append(x % 3)
        x //= 3
    return out


def kill_column(r, lim):
    """The least column ≤ lim at which 4 ^ r carries the digit 2 (None if there is none)."""
    x = pow(4, r, 3 ** (lim + 1))
    for p in range(lim + 1):
        if x % 3 == 2:
            return p
        x //= 3
    return None


def kill_columns(S, D, lim, full=False):
    """The kill columns (≤ lim) of the members r of surv (D + 1).  Unless `full`, the columns 0 .. D
    are skipped: they are free of 2 for a member of surv (D + 1) by definition."""
    M = 3 ** (lim + 1)
    hi = 1 if full else 3 ** (D + 1)
    start = 0 if full else D + 1
    out = []
    for r in S:
        x = pow(4, r, M) // hi
        p = start
        while p <= lim and x % 3 != 2:
            x //= 3
            p += 1
        out.append(p if p <= lim else None)
    return out


def next_level(S, n):
    """surv (n + 1) from surv n by the odometer law (n ≥ 1): the lifts r + t · 3 ^ (n − 1) of the
    members r of surv n whose column n is not 2."""
    out = []
    for r in S:
        col = pow(4, r, 3 ** (n + 1)) // 3 ** n % 3
        for t in range(3):
            if (col + t) % 3 != 2:
                out.append(r + t * 3 ** (n - 1))
    return out


def log32(x):
    return math.log(x) / math.log(1.5)


# ----------------------------------------------------------------------------------------------
print('=== 0. the survivor tree by the odometer law, against the direct enumeration (n <= 12)')
t0 = time.time()
levels = {0: [0]}          # levels[n] = surv (n + 1): 2 ^ n classes below 3 ^ n
S = [0]
for n in range(1, DMAX + 2):
    S = next_level(S, n)
    levels[n] = S
    assert len(S) == 2 ** n and all(r < 3 ** n for r in S)
    if n <= 12:
        direct = [r for r in range(3 ** n) if 2 not in digits_mod(r, n + 1)]
        assert sorted(S) == direct, f'odometer law fails at n = {n}'
print(f'    levels 1 .. {DMAX + 2} built; levels 1 .. 12 agree with the direct enumeration '
      f'({time.time() - t0:.1f} s)')

# ----------------------------------------------------------------------------------------------
print(f'\n=== 1. the kill column through D = {DMAX}')
print('   D   2^D   max c   c/D   rand   maximiser   #max  ternary            '
      '#c>=3D  viol  max(c-3D)  max(c-3D(K))  maxc at D(K)')
rows = []
records = []
EQUALS = []
best = -1
for D in range(1, DMAX + 1):
    S = levels[D]
    t0 = time.time()
    lim = 3 * D + 6
    cs = kill_columns(S, D, lim, full=(D <= 16))
    if D <= 16:                      # the full scan must find nothing below column D + 1
        assert all(c is None or c >= D + 1 for c in cs)
    quiet = [r for r, c in zip(S, cs) if c is None]      # no digit 2 in the columns 0 .. 3 D + 5
    pairs = [(r, c, digit_count(r)) for r, c in zip(S, cs) if c is not None]
    assert quiet == [0, 1, 4][:len(quiet)], f'unexpected quiet exponent below 3 ^ {D}: {quiet}'
    S, cs, Ds = [p[0] for p in pairs], [p[1] for p in pairs], [p[2] for p in pairs]
    # the maximum over K < 3 ^ D is max (D, maximum over the members of surv (D + 1)): a member of
    # surv (D + 1) has c >= D + 1 or is quiet, and K = 2 · 3 ^ (D − 1) < 3 ^ D has c (K) = D
    cmax = max(cs) if cs else 0
    if cmax < D:
        cmax = D
        argmax = [2 * 3 ** (D - 1)]
    else:
        argmax = [r for r, c in zip(S, cs) if c == cmax]
    n3D = sum(1 for c in cs if c >= 3 * D)
    viol = [(r, c, Dk) for r, c, Dk in zip(S, cs, Ds) if c > 3 * Dk + 3]
    equal = [(r, c, Dk) for r, c, Dk in zip(S, cs, Ds) if c == 3 * Dk + 3]
    near = [(r, c, Dk) for r, c, Dk in zip(S, cs, Ds) if c >= 3 * Dk + 1]
    EQUALS.extend((D, r, c, Dk) for r, c, Dk in equal)
    gap = cmax - 3 * D
    gapK = max([c - 3 * Dk for c, Dk in zip(cs, Ds)] + [cmax - 3 * digit_count(argmax[0])])
    rand = D + D * log32(2)
    rows.append((D, cmax, argmax[0], len(argmax), n3D, viol, gap, gapK))
    atD = [c for c, Dk in zip(cs, Ds) if Dk == D]
    print(f'  {D:2d}  {2 ** D:5d}   {cmax:4d}   {cmax / D:4.2f}  {rand:4.1f}  {argmax[0]:10d}  '
          f'{len(argmax):4d}  {"".join(map(str, ternary(argmax[0]))):<18} {n3D:6d}  {len(viol):4d}  '
          f'{gap:8d}   {gapK:10d}   {max(atD) if atD else "-"}')
    if near:
        print(f'     c (K) >= 3 D (K) + 1 below 3 ^ {D}: ' + ', '.join(f'{r} (D {Dk}, c {c})' for r, c, Dk in near))
    if cmax > best:
        best = cmax
        records.append((D, min(argmax), cmax, len(argmax)))
    if D in (16, 20):
        dist = Counter(c - D for c in cs)
        print(f'     distribution of c(r) − D over surv ({D + 1}) against 2 ^ D · (1/3) · (2/3) ^ (c − D − 1):')
        for k in sorted(dist):
            model = 2 ** D / 3 * (2 / 3) ** (k - 1)
            print(f'        c − D = {k:3d}: {dist[k]:8d}   model {model:12.1f}   ratio {dist[k] / model:.3f}')
        tot = sum(dist.values())
        mean = sum(k * v for k, v in dist.items()) / tot
        print(f'     mean of c − D: {mean:.4f} (geometric model: 3), survivors {tot}, '
              f'largest c − D: {max(dist)}')
        # the tail: number of survivors with c − D >= j against 2 ^ D · (2 / 3) ^ j
        for j in (5, 10, 15, 20):
            tail_n = sum(v for k, v in dist.items() if k >= j)
            print(f'        P(c − D >= {j:2d}): {tail_n:8d} against {2 ** D * (2 / 3) ** (j - 1):10.1f}')
    if viol:
        print(f'     VIOLATIONS of c <= 3 D(K) + 3: {viol[:5]}')
    # brute force: every K < 3 ^ D (D <= 12) by direct modular arithmetic
    if D <= 12:
        lim = 3 * D + 6
        M = 3 ** (lim + 1)
        bf_max, bf_n3D, bf_viol, bf_arg = 0, 0, 0, []
        bf_members = set(levels[D])
        for K in range(3 ** D):
            x = pow(4, K, M)
            c = None
            for p in range(lim + 1):
                if x % 3 == 2:
                    c = p
                    break
                x //= 3
            if c is None:
                assert K in (0, 1, 4) and K in bf_members
                continue
            # the identity: c (K) >= D + 1 ↔ K ∈ surv (D + 1)
            assert (c >= D + 1) == (K in bf_members), (D, K, c)
            if c > bf_max:
                bf_max, bf_arg = c, K
            bf_n3D += c >= 3 * D
            bf_viol += c > 3 * digit_count(K) + 3
        assert bf_max == cmax and bf_arg == argmax[0] and bf_n3D == n3D and bf_viol == len(viol), \
            (D, bf_max, cmax, bf_arg, argmax, bf_n3D, n3D, bf_viol, len(viol))
        print(f'     brute force over all K < 3 ^ {D}: max c = {bf_max} at K = {bf_arg}, '
              f'#(c >= 3 D) = {bf_n3D}, violations = {bf_viol}  (agrees)')
    del cs
print(f'    (rows: rand = D + log_{3/2} (2 ^ D), the random-model estimate of the maximum; '
      f'#c>=3D counts K < 3 ^ D with c (K) >= 3 D; viol counts c (K) > 3 D (K) + 3)')

# ----------------------------------------------------------------------------------------------
print('\n=== 2. record holders (the maximum over all K < 3 ^ D grows)')
print('   D    K (smallest maximiser)   #max   ternary            D(K)   c    3 D(K) + 3 − c')
for D, r, c, nmax in records:
    print(f'  {D:2d}  {r:14d}  {nmax:4d}  {"".join(map(str, ternary(r))):<18}  {digit_count(r):3d}  {c:3d}  '
          f'{3 * digit_count(r) + 3 - c:6d}')

# ----------------------------------------------------------------------------------------------
print('\n=== 3. the maximising exponents: structure')
print('   D    K          ternary            residues K mod 3^k, k = 1 .. 6       '
      'digits of 4 ^ K at columns c−2 .. c+1   #digits of K with a 2   K mod 9  K mod 27')
for D, cmax, K, nmax, _, _, _, _ in rows:
    dg = digits_mod(K, cmax + 3)
    res = [K % 3 ** k for k in range(1, 7)]
    # a maximiser with c >= D + 1 is a member of surv (D + 1), so all its residues are survivors:
    # K mod 3 ^ k ∈ surv (k + 1) exactly when k < c (K)   (R7C.surv_mono_digits, R7C.surv_below)
    for k in range(1, min(D, 12) + 1):
        assert ((K % 3 ** k) in set(levels[k])) == (k < cmax), (D, K, k)
    t = ternary(K)
    print(f'  {D:2d}  {K:10d}  {"".join(map(str, t)):<18}  {" ".join(f"{x:5d}" for x in res)}  '
          f'{dg[max(cmax - 2, 0):cmax + 2]!s:<34}  {sum(1 for z in t if z == 2):3d}   '
          f'{K % 9:3d}   {K % 27:3d}')
print('  (the residues of every maximiser are survivors at every level k + 1 with k < c (K), as the laws '
      'R7C.surv_mono_digits and R7C.surv_below predict)')

print('\n   lowest ternary digits of the maximisers (columns 0 .. 7) and of 4 ^ K (columns 1 .. 6):')
for D, cmax, K, nmax, _, _, _, _ in rows:
    t = ternary(K)[::-1]
    dg = digits_mod(K, 8)
    print(f'  D = {D:2d}: K = {K:10d}  K digits 0..7: {(t + [0] * 8)[:8]}   4 ^ K digits 1..6: {dg[1:7]}')

# ----------------------------------------------------------------------------------------------
print(f'\n=== 4. the candidate bound c (K) <= 3 D (K) + 3 through D = {DMAX}')
ok = all(not row[5] for row in rows)
print('  ' + ('no violation: the candidate bound holds for every 1 <= K < 3 ^ %d' % DMAX if ok
              else 'VIOLATIONS FOUND'))
print(f'  equality cases c (K) = 3 D (K) + 3 among all K < 3 ^ {DMAX} (first level of appearance): '
      f'{sorted(set((r, c, Dk) for _, r, c, Dk in EQUALS))}')
print(f'  largest c − 3 D over K < 3 ^ D: {[(row[0], row[6]) for row in rows]}')
print(f'  largest c − 3 D (K) over K < 3 ^ D: {[(row[0], row[7]) for row in rows]}')
