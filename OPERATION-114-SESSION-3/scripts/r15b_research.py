#!/usr/bin/env python3
"""
r15b_research.py — exact-arithmetic research of seat r15b: the kill column of 4 ^ K through D = 24
(Operation 114, session 3).  Run with `python3 -I r15b_research.py [--fast] [--mid]`
(--fast stops at D = 16, --mid at D = 20).

Everything is exact Python integer arithmetic (`pow (4, r, 3 ^ m)` for the digits of 4 ^ r).

Definitions (as in the lane).
  d p x        = x / 3 ^ p % 3                      (spine.lean)
  quietN n r   : no digit 2 in the columns 0 .. n-1 of 4 ^ r
  surv (n+1)   : the classes r < 3 ^ n with quietN (n + 1) r; 2 ^ n of them (quiet_tree.lean)
  c (K)        : the kill column: the least column of 4 ^ K carrying the digit 2 (none if quiet)
  D (K)        : the number of ternary digits of K (D 0 = 0)
  H (K)        : the first Happy column: the least column p with d p (4 ^ K) = 2 and
                 d p (4 ^ (K + 1)) = 2 (a Happy cell, rA12a_happy.lean `happy_iff_shared_digit`)

Research shortcut (R7C.surv_below).  For K < 3 ^ D: K ∈ surv (D + 1) ↔ c (K) ≥ D + 1 or 4 ^ K quiet.
So the maximum of c (K) over K < 3 ^ D is the maximum of D and the maximum over the 2 ^ D members
of surv (D + 1); the exponents K < 3 ^ D with c (K) ≥ 3 D are exactly the members of surv (D + 1)
with c (r) ≥ 3 D; and c (K) ≤ 3 D (K) + 3 fails somewhere below 3 ^ D only at a member of a level
D' + 1 with D' ≤ D (a member below its own level is a member of that level too).

Survivor tree.  Level n + 2 is built from level n + 1 by the odometer law (quiet_tree.lean): the
lifts r + t · 3 ^ n (t = 0, 1, 2) of r ∈ surv (n + 1) keep the columns 0 .. n and have column n + 1
equal to (column n + 1 of 4 ^ r + t) % 3; the two lifts whose column n + 1 differs from 2 survive.
Level n + 1 is stored as an array of 64-bit words (16 777 216 members at D = 24: 134 MB); the
digits are read from the residue pow (4, r, 3 ^ (3 D + 7)) in blocks of 13 columns through tables
of size 3 ^ 13 (the first digit 2 of a block), so that the per-member work is a constant number of
big-integer divisions.  The construction is checked against the direct enumeration below 3 ^ 12.

Output.
  1. the table D = 1 .. 24: number of survivors, maximum of c, the smallest maximiser and their
     number, the count of K < 3 ^ D with c (K) ≥ 3 D, the violations of the candidate bound
     c (K) ≤ 3 D (K) + 3, the largest c − 3 D, the random-model estimate D + log_{3/2} (2 ^ D)
     = 2.7095 D of the maximum;
  2. the record holders;
  3. the tree law of the kill column (the Lean statements `kill_lift_mono` and `tail_length_mono`
     of rA15b_deep24.lean): every member r of surv (D + 1) that has a kill column owns a member r'
     of surv (D + 2) with the same residue modulo 3 ^ D whose kill column, if it exists, is at least
     that of r; the number of survivors with a kill column ≥ M is non-decreasing in the level;
  4. at D = 23 and D = 24: the distribution of c (r) − D over the survivors against the geometric law
     2 ^ D · (1/3) · (2/3) ^ (c − D − 1), the distribution of the first Happy column H (r) − D, and
     the fraction of survivors whose first digit 2 is Happy (H = c; the lane's law
     `first_two_happy_iff_zero_below` says: exactly when the digit below the first 2 is 0).
"""
import math
import sys
import time
from array import array
from collections import Counter

FAST = '--fast' in sys.argv
MID = '--mid' in sys.argv
DMAX = 16 if FAST else (20 if MID else 24)
HAPPY_AT = (23, 24)       # levels at which the first Happy column is tabulated
HLIM = 150                # the Happy columns are searched in the columns 0 .. HLIM
CHUNK = 13                # columns per table block
T = 3 ** CHUNK

t_start = time.time()


def log(msg):
    print(msg, flush=True)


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


# ----------------------------------------------------------------------------------------------
# tables on blocks of 13 columns
first2 = array('B', bytes(T))          # first2 [v]: first column (0 .. 12) of the digit 2 in v, 13 if none
first2[0] = CHUNK
m2 = array('H', bytes(2 * T))          # m2 [v]: 13-bit mask of the columns of the digit 2 in v
lowbit = array('B', bytes(8192))       # lowbit [m]: least set bit of m (m < 2 ^ 13)
for v in range(1, T):
    a = v % 3
    w = v // 3
    if a == 2:
        first2[v] = 0
    elif w == 0:
        first2[v] = CHUNK
    else:
        first2[v] = first2[w] + 1
    m2[v] = (m2[w] << 1) | (1 if a == 2 else 0)
for m in range(1, 8192):
    lowbit[m] = 0 if m % 2 else lowbit[m >> 1] + 1


def kill_from_residue(x, nch):
    """The first column (block index × 13 + position) carrying the digit 2 in the nch low blocks of
    x; None if there is none."""
    base = 0
    for _ in range(nch):
        x, v = divmod(x, T)
        f = first2[v]
        if f < CHUNK:
            return base + f
        base += CHUNK
    return None


def happy_from_residues(x, y, nch):
    """The first column carrying the digit 2 in both x and y (the first Happy column when x is the
    residue of 4 ^ r and y that of 4 ^ (r + 1)); None if there is none in the nch low blocks."""
    base = 0
    for _ in range(nch):
        x, vx = divmod(x, T)
        y, vy = divmod(y, T)
        m = m2[vx] & m2[vy]
        if m:
            return base + lowbit[m]
        base += CHUNK
    return None


def next_level(S, D):
    """surv (D + 2) from surv (D + 1) by the odometer law (quiet_tree.lean, `odometer`): the lifts
    r + t · 3 ^ D (t = 0, 1, 2) of a member r < 3 ^ D have the column D + 1 equal to (column D + 1 of
    4 ^ r + t) % 3; the two lifts whose column D + 1 is not 2 survive.  S is an array of 64-bit
    words; so is the result."""
    M = 3 ** (D + 2)
    P = 3 ** (D + 1)
    out = array('Q')
    ap = out.append
    for r in S:
        col = pow(4, r, M) // P % 3
        for t in range(3):
            if (col + t) % 3 != 2:
                ap(r + t * 3 ** D)
    return out


def log32(x):
    return math.log(x) / math.log(1.5)


p3 = [3 ** i for i in range(DMAX + 3)]

# ----------------------------------------------------------------------------------------------
log('=== 0. the survivor tree by the odometer law, against the direct enumeration (n <= 12)')
levels = {}                  # levels [n] = surv (n + 1)
S = array('Q', [0])
levels[0] = S
for n in range(1, DMAX + 1):
    S = next_level(S, n - 1)
    levels[n] = S
    assert len(S) == 2 ** n and all(r < 3 ** n for r in S)
    if n <= 12:
        direct = array('Q', (r for r in range(3 ** n) if 2 not in digits_mod(r, n + 1)))
        assert sorted(S) == sorted(direct), f'odometer law fails at n = {n}'
        del direct
log(f'    levels 1 .. {DMAX} built; levels 1 .. {min(DMAX, 12)} agree with the direct enumeration '
    f'({time.time() - t_start:.1f} s)')

# ----------------------------------------------------------------------------------------------
log(f'\n=== 1. the kill column through D = {DMAX}')
log('   D     2^D    max c  c/D   rand   maximiser         #max   #c>=3D   max(c-3D)  viol   eq')
rows = []
records = []
best = -1
kill_cols = {}                # D -> (kill columns of surv (D + 1) (255 for none), digit counts)
for D in range(0, DMAX + 1):
    S = levels[D]
    lim = 3 * D + 6
    nch = (lim + 1 + CHUNK - 1) // CHUNK
    M = 3 ** (lim + 1)
    t0 = time.time()
    cs = array('B', bytes(len(S)))
    Ds = array('B', bytes(len(S)))
    dist = Counter()
    cmax = 0
    n3D = 0
    viol = []
    equal = []
    quiet = []
    i = 0
    for r in S:
        c = kill_from_residue(pow(4, r, M), nch)
        if c is None:
            quiet.append(r)
            cs[i] = 255
            dist[255] += 1
        else:
            assert D + 1 <= c <= lim, ('survivor with a digit 2 below its level', D, r, c)
            cs[i] = c
            dk = D
            while r < p3[dk - 1]:
                dk -= 1
            Ds[i] = dk
            dist[c - D] += 1
            cmax = max(cmax, c)
            n3D += c >= 3 * D
            if c > 3 * dk + 3:
                viol.append((r, c, dk))
            elif c == 3 * dk + 3:
                equal.append((r, c, dk))
        i += 1
    assert quiet == [0, 1, 4][:len(quiet)], f'unexpected quiet exponent below 3 ^ {D}: {quiet}'
    nmax = sum(1 for v in cs if v == cmax)
    smax = min((r for r, v in zip(S, cs) if v == cmax), default=0)
    if cmax < D:
        # no member of the level reaches column D: the exponent 2 · 3 ^ (D − 1) < 3 ^ D has c = D
        cmax, smax, nmax = D, 2 * 3 ** (D - 1), -1
    kill_cols[D] = (cs, Ds)
    rand = D + D * log32(2)
    gap = cmax - 3 * D
    rows.append((D, cmax, smax, nmax, n3D, viol, equal, gap))
    log(f'  {D:2d}  {2 ** D:8d}  {cmax:4d}  {(cmax / D if D else 0):4.2f}  {rand:4.1f}  {smax:14d}  '
        f'{nmax:5d}  {n3D:8d}  {gap:8d}  {len(viol):4d}  {len(equal):4d}   ({time.time() - t0:.1f} s)')
    if viol:
        log(f'     VIOLATIONS of c <= 3 D (K) + 3: {viol[:5]}')
    if equal:
        log(f'     equality cases c = 3 D (K) + 3: {equal[:5]}')
    if D >= 1 and cmax > best:
        best = cmax
        records.append((D, smax, cmax, nmax))
    if D in HAPPY_AT or (FAST and D == 16) or (MID and D == 20):
        tot = sum(v for k, v in dist.items() if k != 255)
        log(f'     distribution of c (r) − D over the {tot} members of surv ({D + 1}) '
            f'against 2 ^ D · (1/3) · (2/3) ^ (c − D − 1):')
        for k in sorted(dist):
            if k == 255:
                continue
            model = 2 ** D / 3 * (2 / 3) ** (k - 1)
            log(f'        c − D = {k:3d}: {dist[k]:8d}   model {model:12.1f}   ratio {dist[k] / model:.3f}')
        mean = sum(k * v for k, v in dist.items() if k != 255) / tot
        geo = sum(k * (1 / 3) * (2 / 3) ** (k - 1) for k in range(1, 400))
        log(f'     mean of c − D: {mean:.4f} (geometric model: {geo:.4f}); largest c − D: '
            f'{max(k for k in dist if k != 255)}; quiet: {len(quiet)}')
        for j in (1, 2, 5, 10, 15, 20, 25, 30):
            tail_n = sum(v for k, v in dist.items() if k != 255 and k >= j)
            model = 2 ** D * (2 / 3) ** (j - 1)
            log(f'        #(c − D >= {j:2d}): {tail_n:8d} against {model:12.1f}   ratio {tail_n / model:.3f}')
        # the first Happy column
        t0 = time.time()
        MH = 3 ** (HLIM + 1)
        nchH = (HLIM + 1 + CHUNK - 1) // CHUNK
        hdist = Counter()
        hminus = Counter()
        first_happy_max = 0
        first_happy_arg = None
        i = 0
        for r in S:
            if cs[i] != 255:
                x = pow(4, r, MH)
                h = happy_from_residues(x, 4 * x % MH, nchH)
                if h is None:
                    hdist[None] += 1
                else:
                    assert h >= cs[i], (D, r, cs[i], h)
                    hdist[h - D] += 1
                    hminus[h - cs[i]] += 1
                    if h > first_happy_max:
                        first_happy_max, first_happy_arg = h, r
            i += 1
        totH = sum(hdist.values())
        log(f'     first Happy column H (r) over the {totH} members with a kill column '
            f'(columns < {HLIM + 1}; {time.time() - t0:.1f} s):')
        for k in sorted(hdist, key=lambda z: (z is None, z if z is not None else 0)):
            if k is None:
                log(f'        H − D = none (no Happy column < {HLIM + 1}): {hdist[k]:8d}')
            else:
                log(f'        H − D = {k:3d}: {hdist[k]:8d}')
        meanH = sum(k * v for k, v in hdist.items() if k is not None) / totH
        log(f'     mean of H − D: {meanH:.4f}; largest first Happy column: {first_happy_max} at '
            f'K = {first_happy_arg}; H = c in {hminus[0]} cases ({100 * hminus[0] / totH:.2f} %); '
            f'H − c distribution (first 8): {dict(sorted(hminus.items())[:8])}')
        ks = sorted(k for k in dist if k != 255)
        ratios = [dist[k + 1] / dist[k] for k in ks[:-1] if dist[k] > 0]
        hk = sorted(k for k in hdist if k is not None)
        hratio = [hdist[k + 1] / hdist[k] for k in hk[:-1] if hdist[k] > 0]
        log(f'     ratio N (k + 1) / N (k), kill column: {[round(x, 3) for x in ratios[:12]]} (model 0.667)')
        log(f'     ratio N (k + 1) / N (k), first Happy column: {[round(x, 3) for x in hratio[:16]]} '
            f'(kill-column model 0.667; the obstruction language of rA12a_happy.lean has the growth '
            f'rate 2.4812 / 3 = 0.827)')
        # the least-squares slope of the log-counts: the geometric ratio of the tail
        for name, cnt in (('kill column', dist), ('first Happy column', hdist)):
            ks = [k for k in sorted(cnt) if k is not None and k != 255 and 4 <= k <= 24 and cnt[k] > 0]
            if len(ks) > 3:
                xs = [float(k) for k in ks]
                ys = [math.log(cnt[k]) for k in ks]
                mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
                slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
                log(f'     tail of the {name} distribution for 4 <= k <= 24: N (k) ~ {math.exp(my - slope * mx):.1f} '
                    f'· {math.exp(slope):.4f} ^ k')
log('    (rand = D + log_{3/2} (2 ^ D), the random-model estimate of the maximum; #c>=3D counts the'
    ' K < 3 ^ D with c (K) >= 3 D; viol counts the K < 3 ^ D with c (K) > 3 D (K) + 3; eq counts'
    ' c (K) = 3 D (K) + 3)')

# ----------------------------------------------------------------------------------------------
log('\n=== 2. record holders (the maximum over all K < 3 ^ D grows)')
log('   D    K (smallest maximiser)  #max   ternary                      D(K)  c    3 D(K) + 3 − c')
for D, r, c, nmax in records:
    log(f'  {D:2d}  {r:22d}  {nmax:4d}  {"".join(map(str, ternary(r))):<28}  {digit_count(r):3d}  {c:3d}  '
        f'{3 * digit_count(r) + 3 - c:6d}')
log('   the maximisers at D = 22, 23, 24 (all, at most 10 each):')
for D in (22, 23, 24):
    if D > DMAX:
        continue
    cs = kill_cols[D][0]
    mx = max(v for v in cs if v != 255)
    arg = [r for r, v in zip(levels[D], cs) if v == mx]
    log(f'  D = {D}: ' + ', '.join(f'{r} (ternary {"".join(map(str, ternary(r)))}, D (K) = {digit_count(r)}, '
                                 f'c − 3 D (K) = {mx - 3 * digit_count(r)})' for r in arg[:10]))

# ----------------------------------------------------------------------------------------------
log('\n=== 3. the tree law of the kill column (Lean `kill_lift_mono`, `tail_length_mono`)')
log("   for every member r of surv (D + 1) with a kill column c: a lift r' of r in surv (D + 2) with")
log("   (kill column of r' >= c whenever it exists); the number of members whose kill column is >= M")
log("   whenever it exists is non-decreasing in the level")
viol_lift = 0
n_lift = 0
viol_count = 0
n_count = 0
nontriv = 0
ntriv_ok = 0


def tails(arr, lim):
    """The number of entries with a kill column >= M, for M = 1 .. lim (prefix sums)."""
    cnt = Counter(v for v in arr if v != 255)
    out = {}
    acc = 0
    for M in range(lim, 0, -1):
        acc += cnt.get(M, 0)
        out[M] = acc
    return out


for D in range(0, DMAX):
    cs = kill_cols[D][0]
    csn = kill_cols[D + 1][0]
    Sn = levels[D + 1]
    P = 3 ** D
    for i, r in enumerate(levels[D]):
        # the two surviving lifts of r are the entries 2 i and 2 i + 1 of the next level (the tree is
        # built parent by parent, in the order of the digits t); checked against the lifts themselves
        ch = [(Sn[2 * i], csn[2 * i]), (Sn[2 * i + 1], csn[2 * i + 1])]
        assert all(x in (r, r + P, r + 2 * P) for x, _ in ch)
        c = cs[i]
        if c == 255:
            continue
        n_lift += 1
        nontriv += 1
        if any(v == 255 or v >= c for _, v in ch):
            pass
        else:
            viol_lift += 1
        if any((v == 255 or v >= c) and x != r for x, v in ch):
            ntriv_ok += 1
    limM = 3 * (D + 1) + 8
    ta, tb = tails(cs, limM), tails(csn, limM)
    for M in range(1, limM + 1):
        n_count += 1
        viol_count += (ta[M] > tb[M])
log(f'   lift law tested on {n_lift} members (levels <= {DMAX - 1}): {viol_lift} violations')
log(f'   of these, {ntriv_ok} members own a lift r + t · 3 ^ D with t ≠ 0 and the property '
    f'(of {nontriv}); the others are their own lift t = 0')
log(f'   tail counts tested on {n_count} (level, M) pairs: {viol_count} violations')

# ----------------------------------------------------------------------------------------------
log(f'\n=== 4. the candidate bound c (K) <= 3 D (K) + 3 through D = {DMAX}')
ok = all(not row[5] for row in rows)
log('  ' + ('no violation: the candidate bound holds for every 1 <= K < 3 ^ %d' % DMAX if ok
          else 'VIOLATIONS FOUND'))
eqs = sorted(set((r, c, Dk) for row in rows for (r, c, Dk) in row[6]))
log(f'  equality cases c (K) = 3 D (K) + 3 among all K < 3 ^ {DMAX}: {eqs}')
log(f'  largest c − 3 D over K < 3 ^ D: {[(row[0], row[7]) for row in rows if row[0] >= 17]}')
log('  maximum against the random model: ' + ', '.join(
    f'D {row[0]}: {row[1]} vs {row[0] * (1 + log32(2)):.1f}' for row in rows if row[0] >= 17))
log(f'\ntotal time {time.time() - t_start:.1f} s')
