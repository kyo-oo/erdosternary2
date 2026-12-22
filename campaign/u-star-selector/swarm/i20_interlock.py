#!/usr/bin/env python3
"""I20 — BRIDGE B DESCENT v2: the odd-run interlock tree.

Part A: u* = log(4)/3 in Z_3 (exact integer recursion), V_c = 4^c u*.
Part B: drop formula re-verification (I14 LAW 2) on m in 5..3000.
Part C: Bridge-B automaton law on synthetic quiet words (b = firstTwo(X/4)+2).
Part D: ODD-RUN FORCING census — certified depth of first (2 or complete odd run)
        in the low window of 4^m, per core class c in {0,1,4}.
Part E: THE INTERLOCK TREE (the selector) — residues r mod 3^L such that
        4^m quiet-to-L  AND  (drop(4^(m-1)) visible => run structure pinned:
        odd run bottom at drop+2, all runs above even). Census per level.
"""
import sys
from collections import Counter

# ---------------- Part A: u* via exact recursion ----------------
D = 80; M3 = 3**D
u = 1
for L in range(0, D-1):            # u_{L+1} = u_L + 3^{L+1} u_L^2 + 3^{2L+1} u_L^3
    u = (u + 3**(L+1)*u*u + 3**(2*L+1)*u*u*u) % M3
ustar = u
assert ustar % 9 == 7 and ustar % 27 == 16 and ustar % 243 == 178 and ustar % 729 == 664
V = {c: (pow(4, c, M3) * ustar) % M3 for c in (0, 1, 4)}
print("A: u* ladder ok (7/16/178/664);  V_c low digits:",
      {c: [ (V[c]//3**i)%3 for i in range(8)] for c in (0,1,4)})

def digits3(x, k):
    ds = []
    for _ in range(k):
        ds.append(x % 3); x //= 3
    return ds

def rho(c, j):                       # first i with digit_i(j V_c) = 2
    x = (j * V[c]) % M3
    i = 0
    while True:
        if x % 3 == 2: return i
        x //= 3; i += 1

def drop4(m, k=60):                  # first 2-row of 4^m (rows 0..k-1), -1 if none
    x = pow(4, m, 3**k)
    for i in range(k):
        if x % 3 == 2: return i
        x //= 3
    return -1

def v3(n):
    v = 0
    while n % 3 == 0 and n > 0: n //= 3; v += 1
    return v

# ---------------- Part B: drop formula re-verification ----------------
bad = tot = 0; regimes = Counter()
mmax = 3000
for m in range(5, mmax+1):
    dm = drop4(m)
    best = None
    for c in (0,1,4):
        k = v3(m-c) if m > c else 10**9
        if m == c: k = 99
        j = (m-c)//3**k if k < 90 else 0
        deg = {0:0,1:1,4:5}[c]
        if k >= deg and j % 3 != 0:
            r = rho(c, j)
            if r <= k and dm != -1 and dm != k+1+r:
                bad += 1
            if r <= k: tot += 1; regimes['first-order'] += 1
            else: regimes['quadratic'] += 1
print("B: drop-formula mismatches (first-order regime):", bad, " | regimes:", dict(regimes))
# no shadow in 5..3000?
sh = [m for m in range(5, 3001) if drop4(m, 60) == -1]
print("B: shadows in 5..3000 (rows<60):", sh)

# ---------------- Part C: Bridge-B automaton law on synthetic quiet words ----------------
# law: X quiet, 4|X, Y=X/4:  Y quiet <=> all maximal 1-runs of X even;
#      and if Y dirty with first 2 at row d, the bottom of the HIGHEST odd run of X is b = d+2,
#      all runs above it even.
import random
random.seed(20)
def runs_of(ds):
    """maximal 1-runs as (bottom, top); ds[p] = digit at row p; returns full list"""
    out = []; p = 0; n = len(ds)
    while p < n:
        if ds[p] == 1:
            t = p
            while t+1 < n and ds[t+1] == 1: t += 1
            out.append((p, t)); p = t+1
        else: p += 1
    return out

fail = 0; tested = 0
for trial in range(4000):
    # random word, rows 0..W, forced clean-ish? No: build random {0,1} word, keep if X%4==0
    W = random.randint(4, 40)
    eps = [random.randint(0,1) for _ in range(W+1)]
    X = sum(eps[p]*3**p for p in range(W+1))
    if X % 4 != 0 or X == 0: continue
    tested += 1
    if any(e == 2 for e in eps): continue
    Y = X//4
    dy = drop4(Y, W+8)  # first 2 of Y
    rr = runs_of(eps)
    all_even = all((t-b+1) % 2 == 0 for (b,t) in rr)
    yq = dy == -1
    if yq != all_even: fail += 1; continue
    if yq: continue
    # highest odd run bottom:
    odds = [(b,t) for (b,t) in rr if (t-b+1) % 2 == 1]
    bmax = max(b for (b,t) in odds)
    if dy != bmax - 2: fail += 1; continue
    above = [(b,t) for (b,t) in rr if b > [t2 for (b2,t2) in odds if b2 == bmax][0]]
    if any((t-b+1)%2==1 for (b,t) in above): fail += 1
print(f"C: Bridge-B automaton law on {tested} synthetic quiet X (4|X): failures = {fail}")

# ---------------- Part D: ODD-RUN FORCING census on 4^m ----------------
# cert_depth(m): least d such that rows 0..d of 4^m contain a 2 or a COMPLETE odd 1-run.
def cert_depth(m, kmax=90):
    ds = digits3(pow(4, m, 3**kmax), kmax)
    for d in range(kmax):
        if ds[d] == 2: return d
        if ds[d] == 0 and d >= 1 and ds[d-1] == 1:   # run ending at d-1 is complete
            # find its bottom
            b = d-1
            while b-1 >= 0 and ds[b-1] == 1: b -= 1
            if (d-b) % 2 == 1: return d
    return -1

cens = {0: Counter(), 1: Counter(), 4: Counter()}
kdeltas = {0: [], 1: [], 4: []}
for m in range(5, 3001):
    # winner core: max v3(m-c)
    vs = [(v3(m-c) if m != c else 99, c) for c in (0,1,4)]
    k, c = max(vs)
    if m == c: c = m  # paid points: skip via c not in table
    if c not in cens: continue
    d = cert_depth(m)
    cens[c][d - (k+1) if d >= 0 else 999] += 1
    kdeltas[c].append(d - (k+1))
print("D: (cert_depth - (k+1)) histogram per winner core c:")
for c in (0,1,4):
    hs = sorted(cens[c].items())
    print(f"   c={c}: {hs[:14]}  max = {max(kdeltas[c]) if kdeltas[c] else None}")

# ---------------- Part E: THE INTERLOCK TREE ----------------
def interlock_ok(r, L, killstats):
    """alive(r mod 3^L)?  X rows 0..L from 4^r; Y rows 0..L from 4^{r-1} (3-adic)."""
    Mod = 3**(L+1)
    Xd = digits3(pow(4, r, Mod), L+1)
    Yd = digits3(pow(4, (r-1) % 3**L, Mod), L+1)
    if any(dd == 2 for dd in Xd):
        killstats['X-dirty'] += 1; return False
    d = next((i for i in range(L+1) if Yd[i] == 2), None)
    if d is None: return True               # pending (case A or deep case B): only X-clean binds
    b = d + 2
    if b-1 <= L and Xd[b-1] != 0: killstats['terminator'] += 1; return False
    if b   <= L and Xd[b]  != 1: killstats['bottom'] += 1; return False
    if b > L: return True                   # terminator ok (or invisible), rest deferred
    # run ending at b: scan top
    top = b
    while top+1 <= L and Xd[top+1] == 1: top += 1
    incomplete = (top == L)
    if not incomplete and (top-b+1) % 2 == 0:
        killstats['run-even'] += 1; return False
    # all complete runs strictly above 'top' must be even
    i = top+1
    while i <= L:
        if Xd[i] == 1:
            t2 = i
            while t2+1 <= L and Xd[t2+1] == 1: t2 += 1
            if t2 < L and (t2-i+1) % 2 == 1:
                killstats['odd-above'] += 1; return False
            i = t2+1
        else: i += 1
    return True

alive = {1: [0, 1]}   # level 1 residues mod 3 alive (survivor seed)
killstats = Counter()
print("E: INTERLOCK TREE census (level: #alive nodes):")
for L in range(1, 20):
    if not alive[L]:
        print(f"   level {L}: EMPTY"); break
    nxt = []
    for r in alive[L]:
        for t in (0,1,2):
            r2 = r + t*3**L
            if interlock_ok(r2, L+1, killstats): nxt.append(r2)
    alive[L+1] = nxt
    # census detail: how many are in the '4-peninsula' (r == 4 mod 3^L... track path of node 4)
    pen4 = sum(1 for r in nxt if r % 3**L == 4 % 3**L if L >= 1)
    print(f"   level {L+1}: {len(nxt)} alive   (cum kills: {dict(killstats)})")
    if L+1 <= 8 or len(nxt) <= 40:
        print(f"      alive residues: {sorted(nxt)[:60]}")

# path audit: which of the final alive nodes sit on the paid paths 0,1,4?
Lmax = max(k for k in alive if alive[k])
fin = alive[Lmax]
print(f"E: final level {Lmax}: {len(fin)} alive residues")
paid = {0: True, 1: True, 4: True}
for r in sorted(fin):
    # distance to paid points in Z_3: min v3(r - p)
    dmin = min((r - p) % 3**Lmax for p in (0,1,4))
    v = v3(dmin) if dmin > 0 else Lmax
    print(f"   r = {r}: 3-adic distance to {{0,1,4}} = 3^{v}" + ("  [PAID-ADJACENT]" if v >= Lmax-2 else ""))
