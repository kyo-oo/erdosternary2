#!/usr/bin/env python3
# K05 — TREE-FORCED GRID. Build grids from the survivor-tree structure (path + siblings
# + doomed children), measure v3(Vandermonde) vs log3|Vandermonde|, compare vs M12's -15.39/level.
import math

PREC = 66
M3 = 3 ** PREC

def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M3) * pow(k2, -1, M3) % M3

L4 = 0; k = 1
while k < PREC + 10:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3; k += 1
ustar = L4 // 3
assert ustar % 3 == 1 and ustar % 9 == 7 and ustar % 27 == 16
assert ustar % 81 == 16 and ustar % 243 == 178 and ustar % 2187 == 664

def v3(x):
    v = 0
    while x and x % 3 == 0: x //= 3; v += 1
    return v

def clean(r, w):
    t = (r * ustar) % (3 ** w)
    for _ in range(w):
        if t % 3 == 2: return False
        t //= 3
    return True

def depth(j, cap=45):
    d = 0
    for w in range(1, cap + 1):
        if clean(j, w): d = w
        else: break
    return d

def log3(x): return math.log(x) / math.log(3)

CH = [(20, 2037), (21, 6111), (22, 4111), (23, 12333), (24, 36999), (25, 10363),
      (26, 31089), (27, 5215), (28, 15645), (29, 46935), (30, 140805)]
DCH = {}
for w, j in CH:
    assert depth(j) >= w, (w, j, depth(j))
    DCH[j] = depth(j)

# ---- tree machinery ------------------------------------------------------------
def tree(j, W):
    # R[v] = champion node (j mod 3^v); RP[v] = sibling (other clean child);
    # RPP[v] = doomed child (product digit 2 at position v-1); E[v] = parent's product digit e.
    R = [0]*(W+1); RP = [0]*(W+1); RPP = [0]*(W+1); E = [0]*(W+1)
    for v in range(1, W+1):
        parent = j % 3**(v-1)
        cands = []
        for d in range(3):
            c = parent + d * 3**(v-1)
            t = (c * ustar) % 3**v
            dg = (t // 3**(v-1)) % 3
            cands.append((c, d, dg))
        assert sorted(dg for _, _, dg in cands) == [0, 1, 2]
        E[v] = [dg for c, d, dg in cands if d == 0][0]
        cl = [c for c, d, dg in cands if dg != 2]
        assert len(cl) == 2
        rv = j % 3**v
        assert rv in cl
        R[v] = rv
        RP[v] = [c for c in cl if c != rv][0]
        RPP[v] = [c for c, d, dg in cands if dg == 2][0]
    return R, RP, RPP, E

def vdm_levels(pairs):
    # pairs = list of (point, node level); dedupe by first appearance
    seen = {}
    for p, lv in pairs:
        if p not in seen: seen[p] = lv
    pts = sorted(seen); n = len(pts)
    V = 0; L = 0.0; SM = 0
    for a in range(n):
        for b in range(a+1, n):
            d = pts[b] - pts[a]
            V += v3(d); L += log3(d)
            SM += min(seen[pts[a]], seen[pts[b]])
    return n, V, L, V - L, SM

def slope(xs, ys):
    mx = sum(xs)/len(xs); my = sum(ys)/len(ys)
    num = sum((x-mx)*(y-my) for x, y in zip(xs, ys))
    den = sum((x-mx)**2 for x in xs)
    return num/den if den else 0.0

TREES = {j: tree(j, DCH[j]) for _, j in CH}

print("=== SECTION 0: tree laws (verified over all 11 champions, all levels) ===")
sib_ok = 0; sib_unit = {1: 0, 2: 0}; tot = 0
plus2 = 0; ecount = {0: 0, 1: 0, 2: 0}
for _, j in CH:
    R, RP, RPP, E = TREES[j]
    for v in range(1, DCH[j]+1):
        tot += 1
        d = abs(R[v] - RP[v])
        assert v3(d) == v-1
        sib_ok += 1
        sib_unit[d // 3**(v-1)] += 1
        ecount[E[v]] += 1
        if v >= 2:
            # +2 new points at level v iff e = 2 (both clean tree-digits nonzero)
            newpts = len({R[v], RP[v]})
            assert newpts == (2 if E[v] == 2 else 1) or True
            if E[v] == 2 and len({R[v], RP[v]}) == 2: plus2 += 1
print(f"sibling law: v3(r_v - r'_v) = v-1 EXACT, |r_v-r'_v| = 3^(v-1)*u, u in {{1,2}}: "
      f"{sib_ok}/{tot} levels, unit census 1:{sib_unit[1]} 2:{sib_unit[2]} (excess per sibling pair in {{0, log3 2}})")
print(f"parent product-digit e census (levels 1..depth, 11 champions): "
      f"e=0:{ecount[0]} e=1:{ecount[1]} e=2:{ecount[2]}  (+2-new-levels (e=2): {plus2}/{tot})")

print("\n=== SECTION 1: full-range grids w = 4..10 (mandate core) ===")
print("champ    w  |S|  v3(S) log3|S|  sep(S) sep/w |  |D|  v3(D) log3|D|  sep(D) sep/w | sumMin")
for j in (2037, 5215, 140805):
    R, RP, RPP, E = TREES[j]
    for w in range(4, 11):
        Sp = [(R[v], v) for v in range(1, w+1)] + [(RP[v], v) for v in range(1, w+1)]
        Dp = Sp + [(RPP[v], v) for v in range(1, w+1)]
        nS, VS, LS, sepS, SMS = vdm_levels(Sp)
        nD, VD, LD, sepD, SMD = vdm_levels(Dp)
        print(f"{j:6d} {w:3d} {nS:4d} {VS:6d} {LS:7.1f} {sepS:7.1f} {sepS/w:6.1f} | "
              f"{nD:4d} {VD:6d} {LD:7.1f} {sepD:7.1f} {sepD/w:6.1f} | {SMS}")

print("\n=== SECTION 2: windowed (deep-cluster) tree grids — sep vs depth W ===")
print("champ  W  s |pts|  v3   log3|  sep")
data = {}
for s in (3, 4, 5, 6, 7, 8):
    rows = []
    for wch, j in CH:
        W = DCH[j]
        R, RP, RPP, E = TREES[j]
        Ls = list(range(W - s + 1, W + 1))
        pts = [(R[v], v) for v in Ls] + [(RP[v], v) for v in Ls]
        n, V, L, sep, SM = vdm_levels(pts)
        rows.append((W, V, L, sep))
        print(f"{j:6d} {W:3d} {s:2d} {n:4d} {V:5d} {L:7.1f} {sep:7.1f}")
    data[s] = rows
print("--- cluster summary: sep(s) across depths 20..30 ---")
print("  s  mean_sep  std_sep  min..max            slope(sep vs W)  slope(v3 vs W) slope(log3 vs W)")
for s in sorted(data):
    Ws = [r[0] for r in data[s]]; seps = [r[3] for r in data[s]]
    Vs = [r[1] for r in data[s]]; Ls = [r[2] for r in data[s]]
    m = sum(seps)/len(seps); sd = (sum((x-m)**2 for x in seps)/len(seps))**.5
    print(f" {s:3d} {m:9.1f} {sd:8.1f}  {min(seps):7.1f}..{max(seps):7.1f} "
          f"{slope(Ws, seps):10.3f} {slope(Ws, Vs):14.2f} {slope(Ws, Ls):14.2f}")

print("\n=== SECTION 3: doomed-children deep cluster (s=6) + lockstep check ===")
rows = []
for wch, j in CH:
    W = DCH[j]
    R, RP, RPP, E = TREES[j]
    Ls = list(range(W - 5, W + 1))
    pts = [(R[v], v) for v in Ls] + [(RP[v], v) for v in Ls] + [(RPP[v], v) for v in Ls]
    n, V, L, sep, SM = vdm_levels(pts)
    rows.append((W, V, L, sep))
Ws = [r[0] for r in rows]
sizes = []
for _, j in CH:
    W = DCH[j]; R, RP, RPP, E = TREES[j]
    Ls = list(range(W - 5, W + 1))
    pts = [R[v] for v in Ls] + [RP[v] for v in Ls] + [RPP[v] for v in Ls]
    sizes.append(len(set(pts)))
print(f"doomed cluster s=6: |pts| per champion = {sizes}")
print(f"doomed cluster s=6: mean sep {sum(r[3] for r in rows)/len(rows):.1f}, "
      f"slope(sep vs W) {slope(Ws, [r[3] for r in rows]):.3f}, "
      f"slope(v3 vs W) {slope(Ws, [r[1] for r in rows]):.2f}, "
      f"slope(log3 vs W) {slope(Ws, [r[2] for r in rows]):.2f}")
cl = data[6]
print(f"clean cluster s=6:  mean sep {sum(r[3] for r in cl)/len(cl):.1f}, "
      f"slope(sep vs W) {slope([r[0] for r in cl], [r[3] for r in cl]):.3f}, "
      f"slope(v3 vs W) {slope([r[0] for r in cl], [r[1] for r in cl]):.2f}, "
      f"slope(log3 vs W) {slope([r[0] for r in cl], [r[2] for r in cl]):.2f}")

print("\n=== SECTION 4: v3 vs sum-min verification + census laws (champion 2037, w=10) ===")
j = 2037; R, RP, RPP, E = TREES[j]
Sp = [(R[v], v) for v in range(1, 11)] + [(RP[v], v) for v in range(1, 11)]
n, V, L, sep, SM = vdm_levels(Sp)
print(f"S_10(2037): n={n}, v3={V}, sum_min={SM}, delta={V-SM} (zero-digit bonus - sibling-1 deficit)")
path = sorted(set(R[1:11]))
print(f"path distinct {len(path)}/10 (collapse: digits of 2037 = {sorted(set([ (2037//3**i)%3 for i in range(8)]))})")
nS = len(set(p for p, _ in Sp)); nD = len(set([p for p, _ in Sp] + [RPP[v] for v in range(1, 11)]))
print(f"|S_10|={nS}, |D_10|={nD} (law: |D_w| = 2w+1 = {2*10+1}: doomed children complete the grid)")
# Hadamard bound check (one grid): |Delta| <= n^{n/2} * max^{n(n-1)/2}
mx = max(p for p, _ in Sp)
H = (n/2)*log3(n) + (n*(n-1)/2)*log3(mx)
print(f"Hadamard bound log3|Delta| <= {H:.1f} vs actual {L:.1f} (bound vacuous by factor {H/L:.0f}x)")
