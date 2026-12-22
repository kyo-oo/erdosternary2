#!/usr/bin/env python3
"""A21 — quick verify of I14 §LAW 2 (closed-form drop level), extended to m ∈ 5..50000.

LAW 2 (I14-data.md): for c ∈ {0,1,4}, k = v3(m−c), j = (m−c)/3^k (3∤j),
u* = log(4)/3, V_c = 4^c·u*, ρ(c,j) = first i with digit_i(j·V_c) = 2:
    whenever k ≥ deg(c) = {0:0, 1:1, 4:5}   and   ρ(c,j) ≤ k:
        drop(m) = k + 1 + ρ(c,j)        (drop(m) = first dirty row of 4^m)

A21: (a) extend the exact-match scan 5..3000 -> 5..50000, (b) sup drop, sup ρ,
(c) quadratic-regime family drop(7·3^k) = 2k+2 for k ≤ 12.
Every I14 receipt (u* digits, ρ columns/records, drop/e census, winner census)
is re-cross-checked BEFORE the extension is trusted.
"""
import time
from collections import Counter

T0 = time.time()
def el(): return round(time.time() - T0, 2)

PR = 80                      # 3-adic working precision
M = 3 ** PR

# ---------------- u* = log(4)/3 mod 3^80 — two independent methods ----------------
# Method A: u_L = (4^(3^L) − 1)/3^(L+1) ≡ u* (mod 3^(L+1))     [I14 Law 6]
LA = PR - 1
A4 = pow(4, 3 ** LA, 3 ** (LA + 1 + PR))
uA = ((A4 - 1) // 3 ** (LA + 1)) % M
# Method B: λ-series  u* = Σ_{n≥1} (−1)^(n+1) · 3^(n−1)/n      [I14 PART E]
uB = 0
for n in range(1, 4 * PR):
    t, s = n, 0
    while t % 3 == 0:
        t //= 3; s += 1
    e = n - 1 - s
    if e >= PR:
        continue
    term = 3 ** e * pow(t, -1, M) % M
    uB = (uB + (term if n % 2 == 1 else -term)) % M
assert uA == uB, "FATAL: u* two-method disagreement"
_d = []; _x = uA
for _ in range(24):
    _d.append(_x % 3); _x //= 3
assert _d == [1,2,1,0,2,2,0,1,0,2,1,2,1,0,1,1,2,1,0,0,0,1,2,0], "FATAL: u* digits != I14"
print(f"[R0] u*: u_L-quotient == λ-series (mod 3^{PR}); digits[0:24] == I14 string  t={el()}s")

V = {c: pow(4, c, M) * uA % M for c in (0, 1, 4)}          # V_c = 4^c · u*
DEG = {0: 0, 1: 1, 4: 5}

def rho(c, j):
    X = j * V[c] % M
    i = 0
    while X:
        if X % 3 == 2:
            return i
        X //= 3; i += 1
    return PR                                              # clean through 3^PR (flag)

def v3(x):
    v = 0
    while x % 3 == 0:
        x //= 3; v += 1
    return v

assert (rho(0,1), rho(1,1), rho(4,1)) == (1, 3, 2)          # Law-3 anchor ρ(c,1)

# ---------------- true drop: first row i with digit_i(4^m) = 2 ----------------
MD1, MD2 = 3 ** 100, 3 ** 400
def true_drop(m):
    X = pow(4, m, MD1); i = 0
    while X:
        if X % 3 == 2:
            return i
        X //= 3; i += 1
    X = pow(4, m, MD2); i = 0                              # deep re-scan
    while X:
        if X % 3 == 2:
            return i
        X //= 3; i += 1
    return -1                                              # eternal-shadow flag

def exact_drop(m):                                         # brute-force receipt (4^m = 2^2m)
    X = 1 << (2 * m); i = 0
    while X:
        if X % 3 == 2:
            return i
        X //= 3; i += 1
    return -1

# ---------------- ρ tables over arising j (all (c,j) with k >= deg reachable, m <= 50000) ----------------
J0, J1, J4 = 50000, 16666, 205        # c=0: j<=50000; c=1: j=(m-1)/3<=16666; c=4: j=(m-4)/243<=205
def build(c, J):
    tab = [0] * (J + 1)
    for j in range(1, J + 1):
        if j % 3:
            tab[j] = rho(c, j)
    return tab
rho0, rho1, rho4 = build(0, J0), build(1, J1), build(4, J4)
def tab_max(tab):
    bj, br = 0, -1
    for j, r in enumerate(tab):
        if j % 3 and r > br:
            bj, br = j, r
    return bj, br
s0, s1, s4 = tab_max(rho0), tab_max(rho1), tab_max(rho4)
sup_ar = max(s0[1], s1[1], s4[1])
print(f"[R1] sup ρ over arising (c,j) [k>=deg]: c=0 (j={s0[0]}):{s0[1]}  "
      f"c=1 (j={s1[0]}):{s1[1]}  c=4 (j={s4[0]}):{s4[1]}  -> sup = {sup_ar}  t={el()}s")

# ---------------- I14 receipts: ρ columns J=10^2..10^5 + records ----------------
TH = [100, 1000, 10000, 100000]
I14_COLS = {0: [16, 19, 27, 27], 1: [7, 12, 18, 24], 4: [9, 22, 22, 28]}
cols = {}
for c in (0, 1, 4):
    sup = -1; marks = []; ti = 0
    for j in range(1, 100001):
        if j % 3 == 0:
            continue
        r = rho(c, j)
        if r > sup:
            sup = r
        if ti < 4 and j >= TH[ti]:
            marks.append(sup); ti += 1
    assert ti == 4
    cols[c] = marks
    assert marks == I14_COLS[c], (c, marks, I14_COLS[c])
assert rho(0, 5215) == 27 and rho(0, 822643) == 29          # I14 records
assert rho(1, 682309) == 33 and rho(4, 301630) == 30
print(f"[R2] ρ columns J=10²..10⁵ == I14 (c=0:{cols[0]} c=1:{cols[1]} c=4:{cols[4]}); "
      f"records 27/29/33/30 == I14  t={el()}s")

# ---------------- MAIN SCAN  m ∈ 5..50000 ----------------
N_LO, N_HI = 5, 50000
I14_DROP = {1:999, 2:666, 3:444, 4:296, 5:195, 6:132, 7:90, 8:50, 9:43, 10:34,
            11:18, 12:14, 13:7, 14:2, 15:4, 16:1, 21:1}
I14_ECENS = {0:2160, 1:278, 2:185, 3:126, 4:85, 5:49, 6:42, 7:24, 8:21, 9:10,
             10:8, 11:4, 13:2, 14:1, 16:1}
I14_MAXK  = {0:1, 1:16, 2:14, 3:15, 4:21, 5:12, 6:11, 7:11}
I14_WIN   = {0:1712, 1:713, 4:12}

drops = {}
cen = Counter(); ecen = Counter(); maxk = {}; win = Counter(); sub = Counter()
n_valid = n_match = n_strict = n_regime = n_multi = n_multi_bad = 0
mism = []; strict_bad = []; shadows = []
sup_drop = 0; arg_sd = None
sup_e = -10**9; arg_se = None
sup_rv = -1; arg_rv = None

for m in range(N_LO, N_HI + 1):
    d = true_drop(m)
    drops[m] = d
    if d < 0:
        shadows.append(m); continue
    cands = []
    for c in (0, 1, 4):
        k = v3(m - c)
        if k >= DEG[c]:
            j = (m - c) // 3 ** k
            r = rho0[j] if c == 0 else (rho1[j] if c == 1 else rho4[j])
            if r <= k:
                cands.append((k + 1 + r, c, k, j, r))
    kmax = max(v3(m), v3(m - 1), v3(m - 4))
    e = d - (kmax + 1)
    if m <= 3000:
        cen[d] += 1; ecen[e] += 1
        if d > maxk.get(kmax, 0):
            maxk[kmax] = d
    if cands:
        n_valid += 1
        best = min(cands)                                  # I14 rule
        if best[0] == d:
            n_match += 1
        else:
            mism.append((m, d, best))
        if all(p[0] == d for p in cands):                  # stricter: every valid c
            n_strict += 1
        else:
            strict_bad.append((m, d, cands))
        if len(cands) > 1:
            n_multi += 1
            if len({p[0] for p in cands}) > 1:
                n_multi_bad += 1
        for p in cands:
            if p[4] > sup_rv:
                sup_rv, arg_rv = p[4], (p[1], p[3], m)
        if m <= 3000:
            win[best[1]] += 1
            sub['valid'] += 1
            if best[0] == d:
                sub['match'] += 1
    else:
        n_regime += 1
        if m <= 3000:
            sub['regime'] += 1
    if d > sup_drop:
        sup_drop, arg_sd = d, m
    if e > sup_e:
        sup_e, arg_se = e, m

assert dict(cen) == I14_DROP,   f"drop census != I14: {dict(cen)}"
assert dict(ecen) == I14_ECENS, f"e census != I14: {dict(ecen)}"
assert maxk == I14_MAXK,        f"max-drop-by-k != I14: {maxk}"
assert dict(win) == I14_WIN,    f"winner-c census != I14: {dict(win)}"
assert sub['valid'] == 2437 and sub['match'] == 2437 and sub['regime'] == 559, dict(sub)
assert not shadows, f"SHADOWS FOUND: {shadows}"
print(f"[R3] 5..3000 reproduced exactly: drop census, e-census, max-drop-by-k, "
      f"winner-c 1712/713/12, 2437 valid / 559 regime / 2437 exact  t={el()}s")

# ---------------- quadratic-regime family  drop(7·3^k), k = 0..12 ----------------
quad = []
for k in range(13):
    m = 7 * 3 ** k
    d = true_drop(m)
    quad.append((k, m, d, 2 * k + 2, d == 2 * k + 2))
r07 = rho(0, 7)
for k in (11, 12):                                         # exact big-int re-check
    assert exact_drop(7 * 3 ** k) == true_drop(7 * 3 ** k)

# ---------------- exact big-int re-check of the 10 largest drops ----------------
top = sorted(((d, m) for m, d in drops.items()), reverse=True)[:10]
for d, m in top:
    assert exact_drop(m) == d, (m, d)
print(f"[R4] exact 4^m full-scan re-check (top-10 drops + 7·3^11/12): OK  t={el()}s")

# ---------------- report ----------------
n_all = N_HI - N_LO + 1
print("=" * 74)
print(f"[MAIN] m ∈ 5..{N_HI}  (n = {n_all}):")
print(f"   valid-c m: {n_valid} | LAW-2 exact (I14 rule): {n_match} | "
      f"strict (ALL valid c == drop): {n_strict}")
print(f"   mismatches: {len(mism)} | strict violations: {len(strict_bad)}")
if mism[:5]:     print("   mism sample:", mism[:5])
if strict_bad[:5]: print("   strict sample:", strict_bad[:5])
print(f"   carry/quadratic regime (no valid c): {n_regime}")
print(f"   multi-valid m: {n_multi} (prediction disagreements: {n_multi_bad})")
print(f"   sup drop = {sup_drop} at m = {arg_sd}   (I14 5..3000: 21 at m=567)")
print(f"   sup e = {sup_e} at m = {arg_se}")
print(f"   sup ρ (valid applications) = {sup_rv} at (c,j,m) = {arg_rv}")
print(f"   sup ρ (arising, k>=deg)    = {sup_ar}  per-c: c0(j={s0[0]})={s0[1]} "
      f"c1(j={s1[0]})={s1[1]} c4(j={s4[0]})={s4[1]}")
print(f"   top-10 (drop,m): {top}")
print(f"   shadows (clean to depth 400): {'NONE' if not shadows else shadows}")
print(f"[QUAD] drop(7·3^k) vs 2k+2: " +
      "  ".join(f"k={k}:{d}{'✓' if ok else '✗'}" for k, m, d, p, ok in quad))
print(f"       ρ(0,7) = {r07}  -> m=7·3^k stays in quadratic regime (ρ>k) for all k ≤ 12")
print(f"[TIME] total {el()}s")
