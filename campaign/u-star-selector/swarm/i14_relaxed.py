#!/usr/bin/env python3
"""I14b — relaxed drop-law test + table extraction for the report."""
import json
from collections import Counter

P = [3**i for i in range(130)]
P60 = P[60]

def first_dirty(x, k):
    for i in range(k):
        if x % 3 == 2: return i
        x //= 3
    return -1

def digits3(x, k):
    ds = []
    for _ in range(k):
        ds.append(x % 3); x //= 3
    return ds

def v3(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v

# u* = log(4)/3 mod 3^60 (lambda series), V_c = 4^c u*
lam = 0
for n in range(1, 80):
    s, m2 = 0, n
    while m2 % 3 == 0: m2 //= 3; s += 1
    e = n - 1 - s
    if e >= 60: break
    if e < 0: continue
    term = P[e] * pow(m2, -1, P60) % P60
    lam = (lam + (term if n % 2 == 1 else -term)) % P60
u_star = lam
V = {c: (pow(4, c, P60) * u_star) % P60 for c in (0, 1, 4)}

def rho(c, j):
    r = first_dirty((j * V[c]) % P60, 60)
    return 60 if r < 0 else r

def drop_of(m):
    W = pow(4, m, P[64])
    d = first_dirty(W, 64)
    if d < 0:
        x = 4**m; i = 0; d = -1
        while x > 0:
            if x % 3 == 2: d = i; break
            x //= 3; i += 1
    return d

# ---- 1. RELAXED LAW: drop(m) == min over c of (v3(m-c)+1+rho(c,j_c)), no side conditions
relaxed_match = 0; relaxed_fail = []
winner = Counter(); win_by_k = {}
for m in range(5, 3001):
    drop = drop_of(m)
    cands = []
    for c in (0, 1, 4):
        k = v3(m - c); j = (m - c) // P[k]
        cands.append((k + 1 + rho(c, j), c, k, j))
    mn = min(cands)
    if mn[0] == drop:
        relaxed_match += 1
        winner[mn[1]] += 1
    else:
        relaxed_fail.append((m, drop, mn, cands))
print("RELAXED law on 5..3000:", relaxed_match, "/ 2996 match")
for f in relaxed_fail[:12]:
    print("   fail: m=%d drop=%d minpred=%d (c=%d,k=%d,j=%d) all=%s" % (f[0], f[1], f[2][0], f[2][1], f[2][2], f[2][3], f[3]))

# ---- 2. relaxed law on deep family k=5..12 (including previously-invalid)
fam_ok = fam_tot = 0; fam_bad = []
for c0 in (0, 1, 4):
    for k in range(5, 13):
        for j in (1, 2, 4, 5, 7, 8, 10, 11, 13, 14):
            m = c0 + P[k] * j
            r = rho(c0, j); pred = k + 1 + r
            d = drop_of(m)
            fam_tot += 1
            if d == pred: fam_ok += 1
            else: fam_bad.append((c0, k, j, m, d, pred))
print("RELAXED family k=5..12:", fam_ok, "/", fam_tot, "bad:", fam_bad[:6])

# ---- 3. spine family drops vs prediction (k up to 12)
print("\nspine drops (c + 3^L):")
for c0 in (0, 1, 4):
    row = []
    for L in range(4, 13):
        m = c0 + P[L]
        if m < 5: continue
        d = drop_of(m); pred = L + 1 + rho(c0, 1)
        row.append((L, d, pred, d == pred))
    print("  c=%d:" % c0, row)

# ---- 4. drop histogram & e-histogram (recompute quickly)
dropm = {m: drop_of(m) for m in range(0, 3001)}
dh = Counter(dropm[m] for m in range(5, 3001))
eh = Counter(dropm[m] - (max(v3(m - c) for c in (0, 1, 4)) + 1) for m in range(5, 3001))
print("\ndrop_hist 5..3000:", dict(sorted(dh.items())))
print("e_hist 5..3000:", dict(sorted(eh.items())))
worst = sorted(((dropm[m], m) for m in range(5, 3001)))[-10:]
print("worst drops:", worst)

# winner c distribution
print("winner c (strict-valid runs): see JSON; relaxed winner:", dict(winner))

# ---- 5. paid-point children table
print("\npaid node children (from direct recompute):")
for c0 in (0, 1, 4):
    for L in range(max(0, c0 and 0 or 0), 12):
        if P[L] <= c0: continue
        m = c0  # node c0 at level L
        W = pow(4, m, P[L + 2])
        d = (W // P[L + 1]) % 3
        dead = (2 - d) % 3
        print("  level %2d node %d: next-digit d=%d, dead child t=%d, surviving children r=%s"
              % (L, c0, d, dead, [c0 + t * P[L] for t in (0, 1, 2) if t != dead]))

# ---- 6. delta table D1 sample + V_c digits
u6 = u_star % 729
print("\nu* digits[0:20]:", digits3(u_star, 20))
for c0 in (0, 1, 4):
    print("V_%d digits[0:16]:" % c0, digits3(V[c0], 16))
D1row = {}
for w in (1, 4, 13, 40, 121, 256):  # some clean windows incl. 4 (=11_3), 13(=111_3), 256
    D1row[w] = digits3((w * u6) % 729, 6)
print("D1 sample (w -> added digits at rows L+1..L+6):", D1row)

# ---- 7. rho growth summary already in JSON; print top records
for c0 in (0, 1, 4):
    V9 = V[c0] % P[9]
    best = (0, 0)
    for j in range(1, 100001):
        if j % 3 == 0: continue
        X = (j * V9) % P[9]
        if X % 3 != 2:
            r = rho(c0, j)
            if r > best[0]: best = (r, j)
    print("c=%d: max rho j<=1e5 = %d at j=%d" % (c0, best[0], best[1]))
