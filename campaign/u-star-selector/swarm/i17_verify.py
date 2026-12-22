#!/usr/bin/env python3
"""I17 — LYAPUNOV RANK FUSION v2: certify the LADDER (band/rung) decomposition
and its fusion with the survivor-tree kill rule.

NEW CLAIMS TO CERTIFY (beyond I14):
  V1  Band-1 purity UNCONDITIONAL: rows k+1..2k+1 of 4^(c+3^k*j) = digits 0..k
      of 4^c*j*u*   (I14 LAW 2 stated this; here it is the rung-1 window, exact,
      no validity condition -- validity in I14 only gated drop = k+1+rho).
  V2  TREE KILL RULE = u*-SCAN: for every tree node r at level L with dominant
      anchor (c,k), k >= deg(c), L in [k, 2k]:  the pending digit d (row L+1 of
      4^r) satisfies d = digit_{L-k}(4^c * j(r) * u*).  I.e. the survivor
      tree's band-1 window IS the Cantor scan of the u*-multiple read.
  V3  RUNG-2 LANE: for deep-clean j (rung-1 window clean, the u*-lane escapees),
      drop(c + 3^k*j) fires inside the rung-2 window (rows 2k+2..3k+2), with
      rung-2 dirt position rho_2 = drop - (2k+2) <= k, and the rung-2 read
      gamma_2 = digits 0..k of floor(W/3^(k+1)) mod 3^(k+1),
      W = (4^m - 4^c)/3^(k+1)  -- EXACT integers, no conditions.
  V4  The deep-lift family (grave #4 shadows: 858, 1101, 3288, 7662, 33906 and
      K_J = 858 + sum_{j=7..J} 3^j) is eaten by the ladder: identify the firing
      rung for each.
"""
import json
from collections import Counter

P = [3 ** i for i in range(80)]
P60 = P[60]
DEG = {0: 0, 1: 1, 4: 5}

def digits3(x, k):
    ds = []
    for _ in range(k):
        ds.append(x % 3); x //= 3
    return ds

def first_dirty(x, k):
    for i in range(k):
        if x % 3 == 2:
            return i
        x //= 3
    return -1

def v3(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v

# ---- u* = log(4)/3 via the lambda series (I14 method, 60 digits) ----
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

def anchor(r):
    """dominant anchor (c, k) of a surviving node r (r % 3 != 2)."""
    best = None
    for c in (0, 1, 4):
        k = v3(r - c) if r != c else 10 ** 9   # r == c: paid node, infinite
        if best is None or k > best[1]:
            best = (c, k)
    return best

# ================= V1: band-1 purity =================
ok = tot = 0; bad = []
for c in (0, 1, 4):
    for k in range(DEG[c], 13):
        read = (pow(4, c, P60) * j_ if False else 0)
        pass
for c in (0, 1, 4):
    for k in range(DEG[c], 13):
        for j in range(1, 40):
            if j % 3 == 0: continue
            m = c + P[k] * j
            Wm = pow(4, m, P[2 * k + 3])          # rows 0..2k+2
            read = (pow(4, c, P60) * j % P60) * u_star % P60   # 4^c*j*u*
            rd = digits3(read, k + 1)
            for i in range(0, k + 1):
                tot += 1
                if (Wm // P[k + 1 + i]) % 3 == rd[i]: ok += 1
                else: bad.append((c, k, j, i))
print(f"[V1] band-1 purity (rows k+1..2k+1 == digits 0..k of 4^c*j*u*): "
      f"{ok}/{tot}  bad: {bad[:4]}")

# ================= V2: tree kill rule == u*-scan =================
d = json.load(open('/home/z/my-project/swarm/I14-data.json'))
ok2 = tot2 = 0; bad2 = []
skipped = Counter()
for Ls, rows in d['pernode_children_raw_L0_12'].items():
    L = int(Ls)
    for (r, drow, dead) in rows:
        c, k = anchor(r)
        if k >= 10 ** 8:            # node IS an anchor (paid spine)
            skipped['paid_node'] += 1; continue
        if k < DEG[c]:
            skipped[f'k<deg{c}'] += 1; continue
        if not (k <= L <= 2 * k):   # level outside band-1 window
            skipped['outside_window'] += 1; continue
        j = (r - c) // P[k]
        read = (pow(4, c, P60) * j % P60) * u_star % P60
        pred = (read // P[L - k]) % 3
        tot2 += 1
        if pred == drow: ok2 += 1
        else: bad2.append((L, r, c, k, L - k, drow, pred))
print(f"[V2] tree kill rule == u*-scan: {ok2}/{tot2}  bad: {bad2[:4]}  skipped: {dict(skipped)}")

# ================= V3: rung-2 lane (deep-clean j) =================
esc_ok = esc_tot = rung2_ok = rung2_tot = 0
esc_set, rho2_tab = [], {}
for c in (0, 1, 4):
    for k in range(DEG[c], 10):
        for j in range(1, 60):
            if j % 3 == 0: continue
            read = (pow(4, c, P60) * j % P60) * u_star % P60
            if first_dirty(read, k + 1) >= 0:
                continue                      # rung 1 fires; not an escapee
            esc_tot += 1
            m = c + P[k] * j
            W = pow(4, m, P[64])
            dr = first_dirty(W, 64)
            esc_ok += 1
            # rung-2 read gamma_2 = digits 0..k of floor(W/3^(k+1)) mod 3^(k+1)
            Wfull = (pow(4, m, P[3 * k + 8]) - pow(4, c, P[3 * k + 8])) // P[k + 1]
            gamma2 = (Wfull // P[k + 1]) % P[k + 1]
            rho2 = first_dirty(gamma2, k + 1)
            in_window = (2 * k + 2 <= dr <= 3 * k + 2)
            if in_window:
                rung2_ok += 1
                rho2_tab.setdefault((c, j), []).append((k, dr - (2 * k + 2), rho2))
            rung2_tot += 1
            if j == 7 and c == 0:
                esc_set.append((k, m, dr, rho2))
print(f"[V3] rung-2 lane: escapee cases {esc_tot}; drop inside rung-2 window: "
      f"{rung2_ok}/{rung2_tot}")
print(f"     j=7 spine (c=0) (k, m, drop, rho2): {esc_set}")
# k-uniformity of rho_2 for fixed (c,j)
uni = all(len(set(x[1] for x in v)) == 1 for v in rho2_tab.values())
print(f"     rho_2 k-uniform per (c,j): {uni};  table: "
      f"{ {kk: vv for kk, vv in list(rho2_tab.items())[:6]} }")

# ================= V4: deep-lift family vs the ladder =================
KJ = {}
s = 858
for J in range(7, 13):
    KJ[J] = s
    s += P[J]
report = []
for m in [858, 1101, 3288, 7662, 33906] + [KJ[J] for J in range(8, 13)]:
    c, k = anchor(m)
    j = (m - c) // P[k] if k < 10 ** 8 else 0
    read = (pow(4, c, P60) * j % P60) * u_star % P60 if j else 0
    rho = first_dirty(read, 60) if j else -1
    W = pow(4, m, P[64])
    dr = first_dirty(W, 64)
    if dr < 0:
        x = 4 ** m; i = 0; dr = -1
        while x > 0:
            if x % 3 == 2: dr = i; break
            x //= 3; i += 1
    rung = None
    if dr >= 0:
        rung = '1' if dr <= 2 * k + 1 else ('2' if dr <= 3 * k + 2 else '>=3')
    report.append((m, c, k, j, rho, dr, rung))
print("[V4] deep-lift family (m, c, k, j, rho(4^c*j*u*), drop(m), firing rung):")
for row in report:
    print("     ", row)
