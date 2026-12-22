#!/usr/bin/env python3
# M04 (D2b): stage B — champion scan to X = 1e9, exact-depth champions chD[w] (banked
# convention, locked in stage A), record champions chR[w], D_max(X), (3/2)^w fit + chi^2.
import sys, time, json
import numpy as np
from math import log
from scipy import stats as SP

PREC = 131
M131 = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0:
        k2 //= 3; v += 1
    return sign * pow(3, k - v, M131) * pow(k2, -1, M131) % M131
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M131
    k += 1
u = L4 // 3
M62 = 3**62
U62 = u % M62

X = 1_000_000_000
CH = 4_000_000
t0 = time.time()
first_eq = {}          # chD[w]  = min j with D(j) == w
chR = {}               # min j with D(j) >= w  (suffix-min of first_eq)
milestones = []        # running records (j, depth)
dmax = 0
depths = {}
for lo in range(1, X + 1, CH):
    hi = min(lo + CH, X + 1)
    S = np.arange(lo, hi, dtype=np.int64)
    for w in range(0, 19):                    # numpy-safe: m = 3^19, m^2 < 2^63
        m = 3**(w + 1); pw = 3**w; um = u % m
        P = (S % m) * um % m
        d = P // pw
        killed = S[d == 2]                     # D(x) = w exactly
        if killed.size and w not in first_eq:
            first_eq[w] = int(killed.min())
        S = S[d < 2]
        if S.size < 20000:
            break
    for x in S.tolist():                      # python big-int tail
        p = x * U62 % M62
        d = 0
        while p % 3 < 2:
            p //= 3; d += 1
            if d >= 61: break
        depths[d] = depths.get(d, 0) + 1
        if d not in first_eq:
            first_eq[d] = x
        if d > dmax:
            dmax = d; milestones.append((x, d))
    if (lo - 1) // CH % 25 == 24:
        print("  ... %d/%d  (%.0fs)  dmax=%d" % (hi - 1, X, time.time() - t0, dmax),
              flush=True)
print("scan done X=%d in %.0fs  D_max=%d" % (X, time.time() - t0, dmax))

# suffix mins -> chR
run = None
for w in range(dmax, -1, -1):
    f = first_eq.get(w)
    if f is not None and (run is None or f < run):
        run = f
    chR[w] = run

# census check at scan scale: survivors at level w (tail-complete: w >= 14)
print("[B1] scan census (j <= 1e9, levels >= 14 where tail histogram is complete):")
for w in (14, 16, 19):
    cnt = sum(v for d, v in depths.items() if d >= w)
    print("    level %2d: %9d  expected %9.0f  ratio %.3f"
          % (w, cnt, X * (2 / 3)**w, cnt / (X * (2 / 3)**w)))

W = 45
missing = [w for w in range(1, W + 1) if w not in first_eq]
print("[B2] chD[1..45] complete:", not missing, ("missing: %s" % missing if missing else ""))
print("[B3] chD champions (exact-depth first hit), w=1..%d:" % dmax)
for w in range(1, dmax + 1):
    print("    w=%2d  chD=%-12d  chR=%-12d  c_w=%.3f"
          % (w, first_eq.get(w, -1), chR.get(w, -1),
             (first_eq[w] / 1.5**w) if w in first_eq else float('nan')))

# banked cross-checks (DOSSIER + A19 chain)
banked = {20: 2037, 21: 6111, 22: 4111, 23: 12333, 24: 36999, 25: 10363,
          26: 31089, 27: 5215, 28: 15645, 29: 46935, 30: 140805}
chain = {14: 7, 18: 567, 19: 679, 45: 3495775, 48: 94385925}
ok1 = all(first_eq.get(w) == j for w, j in banked.items())
ok2 = all(first_eq.get(w) == j for w, j in chain.items() if j <= X)
print("[B4] banked chD w=20..30 match:", ok1, " A19-chain (45,48) match:", ok2)
print("[B5] milestones (running depth records):", milestones)
print("     D_max(1e9) = %d   log_{3/2}(1e9) = %.1f" % (dmax, log(X) / log(1.5)))

def fit(tab, name, wlo, whi):
    ws = np.arange(wlo, whi + 1)
    ys = np.log(np.array([tab[w] for w in ws], dtype=float))
    b, a = np.polyfit(ws, ys, 1)
    res = ys - (a + b * ws)
    n = len(ws)
    s2 = (res**2).sum() / (n - 2)
    seb = np.sqrt(s2 / ((ws - ws.mean())**2).sum())
    r2 = 1 - s2 / ys.var(ddof=1)
    ln32 = log(1.5)
    z = res / np.sqrt(s2)
    edges = np.concatenate(([-np.inf], SP.norm.ppf(np.arange(0.1, 1, 0.1)), [np.inf]))
    obs, _ = np.histogram(z, bins=edges)
    e = n / 10
    chi2 = ((obs - e)**2 / e).sum()
    pv = SP.chi2.sf(chi2, 7)
    cw = np.array([tab[w] / 1.5**w for w in ws])
    print("[%s] fit m_w = c*(3/2)^w, w=%d..%d:" % (name, wlo, whi))
    print("    slope = %.6f +/- %.6f (95%% CI [%.6f, %.6f]); ln(3/2) = %.6f in CI: %s"
          % (b, seb, b - 1.96 * seb, b + 1.96 * seb, ln32,
             b - 1.96 * seb <= ln32 <= b + 1.96 * seb))
    print("    R^2 = %.5f  resid sigma (log) = %.3f (x%.2f noise); chi2(10 equiprob bins)"
          " = %.1f (dof 7), p = %.3f" % (r2, np.sqrt(s2), np.exp(np.sqrt(s2)), chi2, pv))
    print("    c_w = m_w/(3/2)^w: min %.3f (w=%d), max %.3f (w=%d), median %.3f"
          % (cw.min(), ws[cw.argmin()], cw.max(), ws[cw.argmax()], np.median(cw)))
    return b, seb, chi2, pv

fit(first_eq, "B6a chD", 14, 45)
fit(first_eq, "B6b chD", 20, 45)
fit(chR, "B7 chR", 1, 45)

json.dump({"chD": {str(k): v for k, v in first_eq.items()},
           "chR": {str(k): v for k, v in chR.items()},
           "dmax": dmax, "X": X, "milestones": milestones},
          open("m04_champions.json", "w"))
print("saved m04_champions.json")
