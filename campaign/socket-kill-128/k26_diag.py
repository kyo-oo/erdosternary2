#!/usr/bin/env python3
# K26 diagnostics: K05 repro head, V-vs-S crossing table, LOGV degeneracy, sep series.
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
    print(f"  w={w:2d} j={j:5d} D={clean_depth(j,30)[0]:2d} lam0={r+1}")
print()

# ---- K05 repro ----
def jside(j, s, W, doom=False):
    E = (j * ustar) % 3**(W + 1); nodes = [j]
    for v in range(W - s + 1, W + 1):
        dp = (E // 3**(v - 1)) % 3
        nodes.append(j + (1 if dp == 0 else 2) * 3**(v - 1))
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
print("=== K05 REPRO (j-side, W=20..30) [K05: +0.07/+0.30/+0.67/+0.75; doom 0.000/78.00] ===")
Ws = list(range(20, 31))
for s in (3, 4, 6, 8):
    R = [vdm_parts(jside(champs[W], s, W)) for W in Ws]
    print(f" s={s} clean: mean sep {sum(r[2] for r in R)/11:8.2f} slope {linreg(Ws,[r[2] for r in R])[1]:+.3f}"
          f" slope v3 {linreg(Ws,[r[0] for r in R])[1]:6.2f} slope l3 {linreg(Ws,[r[1] for r in R])[1]:6.2f}")
R = [vdm_parts(jside(champs[W], 6, W, True)) for W in Ws]
print(f" s=6 FULL : mean sep {sum(r[2] for r in R)/11:8.2f} slope {linreg(Ws,[r[2] for r in R])[1]:+.3f}"
      f" slope v3 {linreg(Ws,[r[0] for r in R])[1]:6.2f} slope l3 {linreg(Ws,[r[1] for r in R])[1]:6.2f}")
print()

def plog(z, P):
    Mp = 3**P; t = (z - 1) % Mp
    if t == 0: return 0
    lam = v3(t); tot = 0; k = 1
    while True:
        e = 0; k2 = k
        while k2 % 3 == 0: k2 //= 3; e += 1
        if k * lam - e >= P: break
        m2 = 3**(P + e + 2)
        num = pow(t, k, m2); num //= 3**e
        tot = (tot + num * inv(k2, Mp)) % Mp if k % 2 == 1 else (tot - num * inv(k2, Mp)) % Mp
        k += 1
        if k > 4 * P + 60: break
    return tot % Mp
assert plog(4, 20) == (3 * ustar) % 3**20
print("plog verified (log 4 = 3u*).")

def ccluster(j, s, w, doom=False):
    E = (j * ustar) % 3**(w + 1)
    nodes = [E % 3**(w - s)]
    for v in range(w - s + 1, w + 1):
        nodes.append((E % 3**(v - 1)) + 3**(v - 1))
        if doom: nodes.append((E % 3**(v - 1)) + 2 * 3**(v - 1))
    return nodes

# ---- V vs S crossing table (V = anchor v3 = sum pair v3 = EXACT; S = Hadamard m*w + log3(m!)) ----
from math import lgamma
def l3fact(m): return lgamma(m + 1) / log(3)
print("\n=== V-vs-S: forcing table (V = sum pair v3, S = m*w + log3(m!) at P=w) ===")
print(" rows  s :  w :  m :    V     S    V-S")
for doom in (False, True):
    for s in range(4, 9):
        line = f" {'FULL' if doom else 'CLEAN'} s={s}:"
        for w in range(max(8, s + 4), 17):
            nodes = ccluster(uchamp[w], s, w, doom)
            m = len(nodes); V = vdm_parts(nodes)[0]; S = m * w + l3fact(m)
            line += f" | w{w}: {V-S:+6.1f}"
        print(line)

# ---- LOGV degeneracy debug ----
print("\n=== LOGV debug (clean s=6, w=12) ===")
j = uchamp[12]; nodes = ccluster(j, 6, 12, False); m = len(nodes)
Ls = [plog(z, 12) for z in nodes]
print("nodes:", nodes); print("logs:", Ls)
pr = []
for i in range(m):
    for jj in range(i):
        d = Ls[i] - Ls[jj]
        pr.append((v3(d) if d else 'EQ', abs(d)))
print("log pair diffs (v3, |diff|):", pr)
D = 1
for i in range(m):
    for jj in range(i): D *= (Ls[i] - Ls[jj])
print("log-VdM det (product formula):", D, " v3:", v3(D) if D else 'ZERO', " log3|D|:", log(abs(D), 3) if D else '-')

# ---- exact det receipts for sep~0 cells + sep series for best configs ----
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

def fam_vdm(m):  return [(a, 0) for a in range(m)]
def fam_lau(m):
    cols = []; d = 0
    while len(cols) < m:
        for a in range(d, -1, -1):
            cols.append((a, d - a))
            if len(cols) == m: break
        d += 1
    return cols
def fam_rect(m):
    B = max(1, int(round(m**0.5)) - 1); A = (m + B) // (B + 1) - 1
    cols = []; b = 0
    while len(cols) < m:
        for a in range(0, A + 1):
            cols.append((a, b))
            if len(cols) == m: break
        b += 1
    return cols

def lmat_A(nodes, cols, P):
    Mp = 3**P
    Ls = [plog(z, P) for z in nodes]
    return [[pow(z, a, Mp) * pow(L, b, Mp) % Mp for (a, b) in cols] for z, L in zip(nodes, Ls)]

print("\n=== sep(w) series + det receipts (reduced P=w) ===")
for doom in (False, True):
    for fname, ff in (('VDM', fam_vdm), ('LAU', fam_lau), ('RECT', fam_rect)):
        for s in range(4, 9):
            if fname == 'VDM' and s not in (4, 6, 8): continue
            if fname == 'RECT' and s not in (4, 6, 8): continue
            ws = []; seps = []; dets = []
            for w in range(max(8, s + 4), 17):
                nodes = ccluster(uchamp[w], s, w, doom)
                D = det_bareiss(lmat_A(nodes, ff(len(nodes)), w))
                if D != 0:
                    ws.append(w); seps.append(v3(D) - log(abs(D), 3)); dets.append(D)
                else:
                    ws.append(w); seps.append(None); dets.append(0)
            ser = " ".join(f"{p if p is not None else 99.0:+6.2f}" for p in seps)
            print(f" {'FULL' if doom else 'CLEAN'} {fname:4s} s={s}: sep series {ser}   (99=det0)")
print("\n=== det unit receipts (sep ~ 0 cells) ===")
for (doom, fname, s, w) in [(False,'VDM',7,16),(False,'VDM',8,16),(True,'LAU',7,16),(False,'LAU',5,16),(True,'RECT',8,16)]:
    nodes = ccluster(uchamp[w], s, w, doom)
    D = det_bareiss(lmat_A(nodes, (fam_vdm if fname=='VDM' else fam_lau if fname=='LAU' else fam_rect)(len(nodes)), w))
    if D == 0: print(f" {fname} {'FULL' if doom else 'CLEAN'} s={s} w={w}: det = 0"); continue
    u = abs(D) // 3**v3(D)
    print(f" {fname} {'FULL' if doom else 'CLEAN'} s={s} w={w}: |det|={abs(D)} v3={v3(D)} unit={u} sep={v3(D)-log(abs(D),3):+.3f}")
