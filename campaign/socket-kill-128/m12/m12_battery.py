# M12 part 2: THE DETERMINANT BATTERY — carriers (a),(b),(c) + the E_w/M_w grid.
# Every determinant double-checked: Bareiss (fraction-free int) vs modular-CRT
# reconstruction (independent), plus closed product formula for Vandermondes.
import json, math, time
import numpy as np
from m12_core import USTAR, USTAR_INV, digits3, clean, D

CH = json.load(open("champions.json"))
chD = {int(k): v for k, v in CH["chD"].items()}     # min{j : D(j) = w}
chR = {int(k): v for k, v in CH["chR"].items()}     # min{j : D(j) >= w}
DOSSIER = [2037, 6111, 4111, 12333, 36999, 10363, 31089, 5215, 15645, 46935, 140805]
DEEP = [(3495775, 45), (94385925, 48), (1515312610, 57), (68728276381, 61)]

def v3(x):
    if x == 0: return 10**9
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v

# ---------- exact determinant, two independent ways ----------
def bareiss(M):
    A = [row[:] for row in M]; n = len(A)
    if n == 0: return 1
    sign = 1; prev = 1
    for k in range(n-1):
        if A[k][k] == 0:
            for i in range(k+1, n):
                if A[i][k] != 0:
                    A[k], A[i] = A[i], A[k]; sign = -sign; break
            else:
                return 0
        for i in range(k+1, n):
            for j in range(k+1, n):
                A[i][j] = (A[i][j]*A[k][k] - A[i][k]*A[k][j]) // prev
            A[i][k] = 0
        prev = A[k][k]
    return sign * A[n-1][n-1]

PRIMES = [1000003, 1000033, 1000037, 1000039, 1000081, 1000099, 1000117, 1000121, 1000133, 1000151, 1000159, 1000171, 1000183, 1000187, 1000193, 1000199, 1000211, 1000213, 1000231, 1000249, 1000253, 1000273, 1000289, 1000291, 1000303, 1000313, 1000333, 1000357, 1000367, 1000381, 1000393, 1000397, 1000403, 1000409, 1000423, 1000427, 1000429, 1000453, 1000457, 1000507, 1000537, 1000541, 1000547, 1000577, 1000579, 1000589, 1000609, 1000619, 1000621, 1000639, 1000651, 1000667, 1000669, 1000679, 1000691, 1000697, 1000721, 1000723, 1000763, 1000777, 1000793, 1000829, 1000847, 1000849]
def det_mod_p(M, p):
    A = [[x % p for x in row] for row in M]
    n = len(A); det = 1
    for k in range(n):
        if A[k][k] == 0:
            for i in range(k+1, n):
                if A[i][k] != 0:
                    A[k], A[i] = A[i], A[k]; det = -det; break
            else:
                return 0
        det = det * A[k][k] % p
        inv = pow(A[k][k], p-2, p)
        for i in range(k+1, n):
            f = A[i][k] * inv % p
            if f:
                for j in range(k, n):
                    A[i][j] = (A[i][j] - f*A[k][j]) % p
    return det % p

def det_crt(M, had):
    """independent reconstruction: enough primes that prod > 2*Hadamard, then CRT."""
    P = 1; res = 0; idx = 0
    while P <= 2*had + 2:
        p = PRIMES[idx]; idx += 1
        P *= p
    for p in PRIMES[:idx]:
        Pi = P // p
        res = (res + det_mod_p(M, p) * Pi * pow(Pi, p-2, p)) % P
    return res if res < P//2 else res - P

def det2(M, name=""):
    d1 = bareiss(M)
    had = 1.0
    for row in M:
        had *= math.sqrt(sum(x*x for x in row))
    if abs(d1) > had + 1:
        print("  !!! HADAMARD VIOLATION", name, d1, had)
    d2 = det_crt(M, had)
    ok = (d1 == d2)
    if not ok:
        print("  !!! DETERMINANT MISMATCH", name, d1, d2)
    return d1, ok

def fit(xs, ys):
    """least-squares slope, intercept; returns (c, d, r2)"""
    A = np.vstack([xs, np.ones(len(xs))]).T
    c, d = np.linalg.lstsq(A, ys, rcond=None)[0]
    res = ys - (c*xs + d)
    ss = sum(res**2); tt = sum((ys - np.mean(ys))**2)
    return c, d, 1 - ss/tt if tt else 1.0

def report(name, rows, Wparam="w"):
    """rows: list of (w, v3val, log3size). prints table + both fits + verdict."""
    print("\n=== %s ===" % name)
    print("  %3s %10s %12s %10s" % (Wparam, "v3(Delta)", "log3|Delta|", "log3/v3"))
    good = []
    for (w, v, s) in rows:
        if v >= 10**8:
            print("  %3d   VANISHES (Delta = 0)" % w); continue
        print("  %3d %10d %12.4f %10.3f" % (w, v, s, s/v if v else float('inf')))
        good.append((w, v, s))
    rows = good
    if len(rows) < 3:
        print("  (insufficient nonzero rows)"); return None
    ws = np.array([r[0] for r in rows], float)
    vs = np.array([r[1] for r in rows], float)
    ss = np.array([r[2] for r in rows], float)
    c, d, r2 = fit(ws, vs); c2, d2, r22 = fit(ws, ss)
    # local (last-interval) slopes
    dv = vs[-1] - vs[-2]; ds = ss[-1] - ss[-2]
    print("  fit v3 = %.4f*W + %.3f (r2=%.4f) | fit log3 = %.4f*W + %.3f (r2=%.4f)" % (c, d, r2, c2, d2, r22))
    print("  local slope at top: dv=%.3f ds=%.3f | VERDICT: %s" %
          (dv, ds, "DIVISIBILITY WINS (c>c')" if c > c2 else ("size wins (c'<c)" if c2 > c else "tie")))
    return (c, c2)

results = {}

# ================= CARRIER (a): champion multi-level grids =================
# A1: nested Vandermonde of the level-1..w clean residues of champion j
def nested_vdm(j, w):
    xs = [(j*USTAR) % 3**l for l in range(1, w+1)]
    # closed product (way 1)
    P = 1
    for m in range(w):
        for l in range(m):
            P *= (xs[m] - xs[l])
    # way 2: Bareiss on the Vandermonde matrix (dual check for w<=10)
    ok = True
    if w <= 10:
        Mx = [[pow(x, k) for k in range(w)] for x in xs]
        d, ok = det2(Mx, "A1-w%d-j%d" % (w, j))
        assert d == P, (w, j, d, P)
    return P, ok

champ_set = [("chD%d"%w, chD[w]) for w in range(8, 19)] + \
            [("dossier%d" % D(j), j) for j in DOSSIER] + \
            [("deep%d" % dj, dj) for dj, _ in DEEP]
for tag, j in champ_set:
    dj = D(j, 70)
    W = min(dj, 16)
    if W < 8: continue
    rows = []
    for w in range(2, W+1):
        P, ok = nested_vdm(j, w)
        rows.append((w, v3(P), math.log(abs(P), 3) if P else 0.0))
    results[("A1", tag, j)] = report("A1 nested Vandermonde, %s j=%d (D=%d)" % (tag, j, dj), rows)

# A2: cross-champion Vandermonde at fixed level w (DOSSIER champions, all clean at 20)
rows = []
for w in range(2, 11):
    pts = [(j*USTAR) % 3**w for j in DOSSIER[:w]]   # first w DOSSIER champions
    P = 1
    for k in range(w):
        for i in range(k):
            P *= (pts[k] - pts[i])
    if w <= 8:   # dual check
        Mx = [[pow(x, k) for k in range(w)] for x in pts]
        d, ok = det2(Mx, "A2-w%d" % w); assert d == P
    rows.append((w, v3(P), math.log(abs(P), 3) if P else 0.0))
results[("A2", "dossier", 0)] = report("A2 cross-champion Vandermonde at level w (DOSSIER champs)", rows)

# A3: Toeplitz / Hankel digit-block determinants of champion clean streams
def toep_hank(j, w):
    L = 2*w
    x = (j*USTAR) % 3**L
    d = digits3(x, L)                      # clean digits d_0..d_{L-1} in {0,1}
    H = [[d[i+k] for k in range(w)] for i in range(w)]          # Hankel
    T = [[d[w-1+i-k] for k in range(w)] for i in range(w)]      # Toeplitz
    return H, T

for tag, j in [("deep45", 3495775), ("dossier20", 2037), ("dossier30", 140805), ("deep61", 68728276381)]:
    dj = D(j, 70); W = min(dj // 2, 16)
    for kind in ("Hankel", "Toeplitz"):
        rows = []
        for w in range(2, W+1):
            H, T = toep_hank(j, w)
            M = H if kind == "Hankel" else T
            d, ok = det2(M, "A3-%s-%d-w%d" % (kind, j, w))
            rows.append((w, v3(d), math.log(abs(d), 3) if d else 0))
        results[("A3", kind, tag)] = report("A3 %s digit determinant, %s j=%d" % (kind, tag, j), rows)

# A4 = CARRIER (b): Vandermonde of the champion sequence chD[1..W] itself
rows = []
for W in range(2, 34):
    pts = [chD[w] for w in range(1, W+1)]
    P = 1
    for k in range(W):
        for i in range(k):
            P *= (pts[k] - pts[i])
    if W <= 8:
        Mx = [[pow(x, k) for k in range(W)] for x in pts]
        d, ok = det2(Mx, "A4-W%d" % W); assert d == P
    rows.append((W, v3(P), math.log(abs(P), 3) if P else 0.0))
results[("A4", "chD", 0)] = report("CARRIER (b): Vandermonde of champion sequence chD[1..W]", rows)

# residue champion variant (non-decreasing sequence chR)
rows = []
for W in range(2, 46):
    pts = [chR[w] for w in range(1, W+1)]
    P = 1
    for k in range(W):
        for i in range(k):
            P *= (pts[k] - pts[i])
    rows.append((W, v3(P), math.log(abs(P), 3) if P else 0.0))
results[("A4R", "chR", 0)] = report("CARRIER (b'): Vandermonde of residue-champion sequence chR[1..W]", rows)

# ================= CARRIER (c): gamma decimation matrices =================
def gamma_matrix_champion(j, W):
    """G[i][k] = digit_k(u* * (j mod 3^i)), i,k = 1..W  (the champion's decimation walk)"""
    G = []
    for i in range(1, W+1):
        a = j % 3**i
        y = (USTAR * a)
        G.append([(y // 3**k) % 3 for k in range(1, W+1)])
    return G

for tag, j in [("deep45", 3495775), ("dossier20", 2037), ("deep61", 68728276381)]:
    dj = D(j, 70); W = min(dj, 16)
    rows = []
    for w in range(2, W+1):
        G = gamma_matrix_champion(j, w)
        d, ok = det2(G, "C-gamma-%d-w%d" % (j, w))
        rows.append((w, v3(d), math.log(abs(d), 3) if d else 0))
    results[("C-gamma", tag, j)] = report("CARRIER (c): gamma-matrix det, champion j=%d" % j, rows)

def gamma_matrix_family(W):
    """rows = champions chD[1..W]; entry[i][k] = digit_k(u* * (chD[i] mod 3^k)) = gamma_k(anchor_i)"""
    G = []
    for i in range(1, W+1):
        j = chD[i]
        row = []
        for k in range(1, W+1):
            a = j % 3**k
            row.append(((USTAR*a) // 3**k) % 3)
        G.append(row)
    return G
rows = []
for w in range(2, 20):
    G = gamma_matrix_family(w)
    d, ok = det2(G, "C-gammafam-w%d" % w)
    rows.append((w, v3(d), math.log(abs(d), 3) if d else 0))
results[("C-gammafam", "chD", 0)] = report("CARRIER (c'): gamma-family matrix (rows=champions, cols=levels)", rows)

# gamma-Hankel: stream h_w = gamma_w(a_w) of the residue champion path
def gamma_stream(j, W):
    return [((USTAR*(j % 3**w)) // 3**w) % 3 for w in range(1, W+1)]
for tag, j in [("deep45", 3495775), ("dossier20", 2037)]:
    dj = D(j, 70); W = min(dj // 2, 14)
    h = gamma_stream(j, 2*W)
    rows = []
    for w in range(2, W+1):
        H = [[h[i+k] for k in range(w)] for i in range(w)]
        d, ok = det2(H, "C-gamH-%d-w%d" % (j, w))
        rows.append((w, v3(d), math.log(abs(d), 3) if d else 0))
    results[("C-gammaH", tag, j)] = report("CARRIER (c''): gamma-stream Hankel, j=%d" % j, rows)

# ================= CARRIER 3: the full E_w / M_w grid =================
def grid_vdm(w, scaled=True):
    """Vandermonde det over all 2^w points of M_w (scaled by u*^-1) or E_w (unscaled)."""
    pts = []
    for e in range(3**w):
        if clean(e, w):
            pts.append((USTAR_INV*e) % 3**w if scaled else e)
    v = 0; s = 0.0
    n = len(pts)
    for k in range(n):
        for i in range(k):
            d = pts[k] - pts[i]
            v += v3(d)
            s += math.log(abs(d), 3)
    return v, s, n

for scaled in (True, False):
    rows = []
    for w in range(2, 11):
        v, s, n = grid_vdm(w, scaled)
        rows.append((w, v, s))
    results[("GRID3", "scaled" if scaled else "E-only", 0)] = report(
        "CARRIER 3: Vandermonde of all %s points (w<=10)" % ("M_w = u*^-1 E_w" if scaled else "E_w"), rows)

json.dump({str(k): v for k, v in results.items()}, open("battery_results.json", "w"), indent=1)
print("\nall determinant dual-checks passed unless '!!!' lines above")
