#!/usr/bin/env python3
"""I17b — refined rung-2 lane census (stabilized zone k>=5) + extended tree scan."""
P = [3 ** i for i in range(80)]
P60 = P[60]
DEG = {0: 0, 1: 1, 4: 5}

def first_dirty(x, k):
    for i in range(k):
        if x % 3 == 2: return i
        x //= 3
    return -1

def v3(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v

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
Vc = {c: (pow(4, c, P60) * u_star) % P60 for c in (0, 1, 4)}

def anchor(r):
    best = None
    for c in (0, 1, 4):
        k = v3(r - c) if r != c else 10 ** 9
        if best is None or k > best[1]: best = (c, k)
    return best

# ---- rung-2 census, stabilized zone: k in 5..9, 3-free j <= 250 ----
from collections import Counter
census = Counter(); rho2_matches = rho2_tot = 0
esc = 0; max_rho2 = 0; nonr2 = []
for c in (0, 1, 4):
    for k in range(5, 10):
        for j in range(1, 251):
            if j % 3 == 0: continue
            if first_dirty((j * Vc[c]) % P60, k + 1) >= 0:
                continue                       # rung 1 fires
            esc += 1
            m = c + P[k] * j
            Wm = pow(4, m, P[5 * k + 12])
            dr = first_dirty(Wm, 5 * k + 12)
            if dr < 0:
                x = 4 ** m; i = 0; dr = -1
                while x > 0:
                    if x % 3 == 2: dr = i; break
                    x //= 3; i += 1
            # which rung window contains dr?  rung l: rows l(k+1)+1 .. (l+1)(k+1)
            rung = None
            for l in range(1, 30):
                if l * (k + 1) + 1 <= dr <= (l + 1) * (k + 1):
                    rung = l; break
            census[rung] += 1
            if rung == 2:
                # verify: dr - (2k+2) == first dirty digit of gamma_2 (window k+1)
                Wfull = (pow(4, m, P[4 * k + 10]) - pow(4, c, P[4 * k + 10])) // P[k + 1]
                gamma2 = (Wfull // P[k + 1]) % P[k + 1]
                r2 = first_dirty(gamma2, k + 1)
                rho2_tot += 1
                if r2 == dr - (2 * k + 2): rho2_matches += 1
                max_rho2 = max(max_rho2, r2)
            else:
                nonr2.append((c, k, j, m, dr, rung))
print(f"[V3b] stabilized-zone escapee census: {esc} cases (k in 5..9, j<=250)")
print(f"      firing-rung census: {dict(sorted(census.items(), key=lambda z: (z[0] is None, z[0])))}")
print(f"      rung-2 read formula gamma_2 exact: {rho2_matches}/{rho2_tot};  max rho_2 = {max_rho2}")
print(f"      non-rung-2 cases: {nonr2[:6]}  (total {len(nonr2)})")

# rho_2 k-uniformity for fixed (c,j), k >= 5
tab = {}
for c in (0, 1, 4):
    for k in range(5, 10):
        for j in range(1, 251):
            if j % 3 == 0: continue
            if first_dirty((j * Vc[c]) % P60, k + 1) >= 0: continue
            m = c + P[k] * j
            Wfull = (pow(4, m, P[4 * k + 10]) - pow(4, c, P[4 * k + 10])) // P[k + 1]
            gamma2 = (Wfull // P[k + 1]) % P[k + 1]
            r2 = first_dirty(gamma2, k + 1)
            if r2 >= 0: tab.setdefault((c, j), set()).add(r2)
uni = sum(1 for v in tab.values() if len(v) == 1)
print(f"[V3c] rho_2 k-uniform (k>=5) for fixed (c,j): {uni}/{len(tab)}")

# ---- extended V2: own tree walk to level 16, kill rule == u*-scan ----
ok = tot = 0; bad = []
M = P[20]
g = [pow(4, P[L], M) for L in range(17)]
g2 = [x * x % M for x in g]
cur = [(0, 1)]
for L in range(16):
    p3a = P[L + 1]
    nxt = []
    for (r, W) in cur:
        d = (W // p3a) % 3
        dead = (2 - d) % 3
        for t in (0, 1, 2):
            if t == dead: continue
            Wc = W % P[min(L + 3, 20)]
            Wc = (W * (1 if t == 0 else (g[L] if t == 1 else g2[L]))) % M
            nxt.append((r + t * P[L], Wc))
    cur = nxt
    if L + 1 > 12:                      # test levels 13..16 (fresh, beyond I14 JSON)
        for (r, W) in cur:
            Lv = L + 1
            d = (W // P[Lv + 1]) % 3
            c, k = anchor(r)
            if k >= 10 ** 8 or k < DEG[c] or not (k <= Lv <= 2 * k): continue
            j = (r - c) // P[k]
            pred = ((j * Vc[c]) // P[Lv - k]) % 3
            tot += 1
            if pred == d: ok += 1
            else: bad.append((Lv, r, c, k, d, pred))
print(f"[V2b] kill rule == u*-scan at levels 13..16 (fresh): {ok}/{tot}  bad: {bad[:4]}")
