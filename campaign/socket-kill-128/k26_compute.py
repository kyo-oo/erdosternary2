#!/usr/bin/env python3
# K26 — COMPOSITE CARRIER: Laurent log-columns x K05 windowed tree cluster.
# Grid points (clean face, conjugated tree): base + per-level node e_{v-1}+t*3^(v-1).
# Log law (K04): v3(log3 z) = 1 + leading zero-run of z's clean digits (z = 1 mod 3).
# Modes: A = K04 reduced grid (all entries mod 3^P); B = exact powers x log lifted mod 3^(lam+2).
import sys
from math import log

PREC = 131; M = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * inv(k2, M) % M
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M; k += 1
ustar = L4 // 3
assert ustar % 3**20 == 235352482

def v3(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v

def clean_depth(j, cap):
    E = (j * ustar) % 3**cap; d = 0; x = E
    while d < cap and x % 3 <= 1: x //= 3; d += 1
    return d, E

# ---------------- champions w=8..16 (true + unit-clean, j = 1 mod 3) ----------------
cap = 18
champ = {}; uchamp = {}
for j in range(1, 4001):
    d, _ = clean_depth(j, cap)
    for w in range(1, d + 1):
        champ.setdefault(w, j)
        if j % 3 == 1: uchamp.setdefault(w, j)
print("unit-clean champions w=8..16:", [uchamp[w] for w in range(8, 17)])
print("true champions     w=8..16:", [champ[w] for w in range(8, 17)])
for w in range(8, 17):
    j = uchamp[w]; E = (j * ustar) % 3**17
    r = 0; i = 1
    while (E // 3**i) % 3 == 0: r += 1; i += 1
    print(f"  w={w:2d} j={j:5d} lam0={r+1}", end="")
print()

# ---------------- K05 repro: j-side deep windowed cluster, W=20..30 ----------------
def jside(j, s, W, doom=False):
    assert 3**(W - s) > j  # deep regime: path collapsed to j
    E = (j * ustar) % 3**(W + 1)
    nodes = [j]
    for v in range(W - s + 1, W + 1):
        dp = (E // 3**(v - 1)) % 3          # clean digit of j*ustar at v-1
        dsib = 1 if dp == 0 else 2
        nodes.append(j + dsib * 3**(v - 1))
        if doom: nodes.append(j + ((2 - dp) % 3) * 3**(v - 1))
    return nodes

def vdm_parts(nodes):
    dv = 0; sz = 0.0; n = len(nodes)
    for i in range(n):
        for j in range(i):
            d = nodes[i] - nodes[j]
            dv += v3(d); sz += log(abs(d), 3)
    return dv, sz, dv - sz

def linreg(xs, ys):
    n = len(xs); mx = sum(xs)/n; my = sum(ys)/n
    b = sum((x-mx)*(y-my) for x, y in zip(xs, ys)) / sum((x-mx)**2 for x in xs)
    return my - b*mx, b

champs = {20:2037,21:6111,22:4111,23:12333,24:36999,25:10363,26:31089,27:5215,28:15645,29:46935,30:140805}
print("\n=== K05 REPRO (j-side windows, W=20..30, Vandermonde) ===  [K05: +0.07/+0.30/+0.67/+0.75; doom 0.000]")
for s in (3, 4, 6, 8):
    R = [vdm_parts(jside(champs[W], s, W)) for W in range(20, 31)]
    Ws = list(range(20, 31))
    print(f" s={s} clean: mean sep {sum(r[2] for r in R)/11:8.2f}  slope sep {linreg(Ws,[r[2] for r in R])[1]:+.3f}"
          f"  slope v3 {linreg(Ws,[r[0] for r in R])[1]:6.2f}  slope l3 {linreg(Ws,[r[1] for r in R])[1]:6.2f}")
R = [vdm_parts(jside(champs[W], 6, W, True)) for W in range(20, 31)]
print(f" s=6 FULL : mean sep {sum(r[2] for r in R)/11:8.2f}  slope sep {linreg(Ws,[r[2] for r in R])[1]:+.3f}"
      f"  slope v3 {linreg(Ws,[r[0] for r in R])[1]:6.2f}  slope l3 {linreg(Ws,[r[1] for r in R])[1]:6.2f}  [K05: 0.000, 78.00]")

# ---------------- 3-adic log ----------------
def plog(z, P):
    Mp = 3**P
    t = (z - 1) % Mp
    if t == 0: return 0
    lam = v3(t); tot = 0; k = 1
    while True:
        e = 0; k2 = k
        while k2 % 3 == 0: k2 //= 3; e += 1
        if k * lam - e >= P: break
        m2 = 3**(P + e + 2)
        num = pow(t, k, m2)
        assert num % 3**e == 0
        num //= 3**e
        term = num * inv(k2, Mp) % Mp
        tot = (tot + term) if k % 2 == 1 else (tot - term)
        tot %= Mp; k += 1
        if k > 4 * P + 60: break
    return tot
for P in (12, 20, 40):
    assert plog(4, P) == (3 * ustar) % 3**P   # log(4) = 3u* exact (DOSSIER 1)
print("\nplog verified: log(4) = 3*ustar mod 3^12/20/40")

# ---------------- clean-side windowed cluster (composite grid) ----------------
def ccluster(j, s, w, doom=False):
    E = (j * ustar) % 3**(w + 1)
    nodes = [E % 3**(w - s)]
    for v in range(w - s + 1, w + 1):
        nodes.append((E % 3**(v - 1)) + 3**(v - 1))
        if doom: nodes.append((E % 3**(v - 1)) + 2 * 3**(v - 1))
    assert len(set(nodes)) == len(nodes)
    return nodes

# column families (square m x m)
def fam_vdm(m):  return [(a, 0) for a in range(m)]
def fam_lau(m):  # total degree graded, log-powers mixed in
    cols = []; d = 0
    while len(cols) < m:
        for a in range(d, -1, -1):
            cols.append((a, d - a))
            if len(cols) == m: break
        d += 1
    return cols
def fam_rect(m):  # b-major rectangle (log-heavy)
    B = max(1, int(round(m**0.5)) - 1); A = (m + B) // (B + 1) - 1
    cols = []; b = 0
    while len(cols) < m:
        for a in range(0, A + 1):
            cols.append((a, b))
            if len(cols) == m: break
        b += 1
    return cols
def fam_logv(m): return [(0, b) for b in range(m)]

def sum_b(cols): return sum(b for (a, b) in cols)

def det_bareiss(A):
    n = len(A); A = [r[:] for r in A]; sign = 1; prev = 1
    if n == 1: return A[0][0]
    for i in range(n - 1):
        if A[i][i] == 0:
            for r in range(i + 1, n):
                if A[r][i] != 0: A[i], A[r] = A[r], A[i]; sign = -sign; break
            else: return 0
        for r in range(i + 1, n):
            Ai = A[i]; Ar = A[r]
            for c in range(i + 1, n):
                Ar[c] = (Ar[c] * Ai[i] - Ar[i] * Ai[c]) // prev
            Ar[i] = 0
        prev = A[i][i]
    return sign * A[-1][-1]

def lmat_A(nodes, cols, P):        # K04 reduced: everything mod 3^P
    Mp = 3**P
    Ls = [plog(z, P) for z in nodes]
    return [[pow(z, a, Mp) * pow(L, b, Mp) % Mp for (a, b) in cols] for z, L in zip(nodes, Ls)]

def lmat_B(nodes, cols, Plift):    # exact powers x log lifted mod 3^Plift (value-bound-tight proxy)
    Ls = [plog(z, Plift) for z in nodes]
    return [[(z**a) * (L**b) for (a, b) in cols] for z, L in zip(nodes, Ls)]

def sep_det(mat):
    D = det_bareiss(mat)
    if D == 0: return None
    return v3(D) - log(abs(D), 3)

FAMS = {'VDM': fam_vdm, 'LAU': fam_lau, 'RECT': fam_rect, 'LOGV': fam_logv}

# ---------------- COMPOSITE MEASUREMENT ----------------
print("\n=== COMPOSITE: clean-face windowed cluster, per-w unit-clean champions, w=8..16 ===")
store = {}
for doom in (False, True):
    tag = 'FULL' if doom else 'CLEAN'
    # anchor: unreduced Vandermonde (K05 law, clean face)
    for s in range(4, 9):
        pts = []
        for w in range(max(8, s + 4), 17):
            nodes = ccluster(uchamp[w], s, w, doom)
            dv, sz, sep = vdm_parts(nodes)
            pts.append((w, sep, dv, sz, len(nodes)))
        store[('ANCHOR', tag, s)] = pts
    for fname in ('VDM', 'LAU', 'RECT', 'LOGV'):
        for mode in ('A', 'B'):
            for s in range(4, 9):
                pts = []
                for w in range(max(8, s + 4), 17):
                    j = uchamp[w]; nodes = ccluster(j, s, w, doom)
                    m = len(nodes); cols = FAMS[fname](m)
                    if mode == 'A':
                        sep = sep_det(lmat_A(nodes, cols, w))
                    else:
                        lams = [v3(plog(z, 40)) if plog(z, 40) else 99 for z in nodes]
                        Plift = min(lams) + 2
                        sep = sep_det(lmat_B(nodes, cols, Plift))
                    pts.append((w, sep, None, None, m))
                store[(fname + '-' + mode, tag, s)] = pts

def report(key):
    pts = store[key]
    ws = [p[0] for p in pts if p[1] is not None]
    seps = [p[1] for p in pts if p[1] is not None]
    ndeg = sum(1 for p in pts if p[1] is None)
    if len(ws) < 3: return f"{key}: DEGENERATE({ndeg}/{len(pts)})"
    a, b = linreg(ws, seps)
    return f"{key[0]:9s} {key[1]} s={key[2]}: m={pts[0][4]:2d} mean sep {sum(seps)/len(seps):9.2f} slope {b:+7.3f} sep(w=16) {seps[-1]:9.2f} deg {ndeg}"

print("\n--- anchors (unreduced VdM, K05 clean-face law) ---")
for tag in ('CLEAN', 'FULL'):
    for s in range(4, 9):
        print(report(('ANCHOR', tag, s)))
print("\n--- composite grids ---")
for tag in ('CLEAN', 'FULL'):
    for fname in ('VDM', 'LAU', 'RECT', 'LOGV'):
        for mode in ('A', 'B'):
            for s in range(4, 9):
                print(report((fname + '-' + mode, tag, s)))

# P-tax receipt: LAU mode A at P=2w, s=6, clean
pts = []
for w in range(10, 17):
    nodes = ccluster(uchamp[w], 6, w, False)
    pts.append((w, sep_det(lmat_A(nodes, fam_lau(len(nodes)), 2 * w))))
ws = [p[0] for p in pts if p[1] is not None]; seps = [p[1] for p in pts if p[1] is not None]
print(f"\nP-tax: LAU-A P=2w clean s=6: mean {sum(seps)/len(seps):.2f} slope {linreg(ws, seps)[1]:+.3f} (vs P=w above)")

# fixed-champion control (5215, unit-clean, D=27)
print("\n--- control: fixed champion 5215 (same stream, sliding window) ---")
for fname in ('VDM', 'LAU'):
    for mode in ('A', 'B'):
        for s in (4, 6, 8):
            pts = []
            for w in range(max(8, s + 4), 17):
                nodes = ccluster(5215, s, w, False)
                cols = FAMS[fname](len(nodes))
                if mode == 'A': sep = sep_det(lmat_A(nodes, cols, w))
                else:
                    lams = [v3(plog(z, 40)) if plog(z, 40) else 99 for z in nodes]
                    sep = sep_det(lmat_B(nodes, cols, min(lams) + 2))
                pts.append((w, sep))
            ws = [p[0] for p in pts if p[1] is not None]; seps = [p[1] for p in pts if p[1] is not None]
            if len(ws) >= 3:
                a, b = linreg(ws, seps)
                print(f" 5215 {fname}-{mode} s={s}: mean {sum(seps)/len(seps):9.2f} slope {b:+7.3f}")

# zero-run receipts + column dividend check (s=6 clean, LAU/RECT)
print("\n--- zero-run / dividend receipts (w=16, s=6..8) ---")
for s in (6, 8):
    w = 16; j = uchamp[w]; nodes = ccluster(j, s, w, False)
    lams = [v3(plog(z, 40)) for z in nodes]
    print(f" s={s} w=16 j={j} m={len(nodes)} lam per node: {lams} (uniform? {len(set(lams))==1})")
    for fname in ('LAU', 'RECT', 'LOGV'):
        cols = FAMS[fname](len(nodes))
        print(f"   {fname}: sum_b={sum_b(cols)} -> column dividend lam*sum_b = {min(lams)*sum_b(cols)}")
# dividend actually realized: v3(LAU-B) - v3(anchor)
print("\n--- realized v3 gain: LAU-B / RECT-B minus anchor v3 (clean rows) ---")
for s in range(4, 9):
    gains = []
    for w in range(max(8, s + 4), 17):
        nodes = ccluster(uchamp[w], s, w, False)
        va = vdm_parts(nodes)[0]
        lams = [v3(plog(z, 40)) if plog(z, 40) else 99 for z in nodes]
        D = det_bareiss(lmat_B(nodes, fam_lau(len(nodes)), min(lams) + 2))
        if D != 0: gains.append(v3(D) - va)
    if gains: print(f" s={s}: mean v3 gain LAU-B {sum(gains)/len(gains):6.2f}  {gains}")
