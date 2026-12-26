# kg04_t4.py — TASK 4: THE POWER-4 GAP — the minimal necessary-condition chain for the
# 4^v primitive and the FAILURE-MODE HISTOGRAM, v = 2..3000, both faces (sigma=0: cube
# 4^(3v), sigma=1: cube 4^(3v+1)).  Independent re-derivation + GTL verification + wall pass.
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KG-04")
from kg04_lib import first2, tdig, digs, quiet, d_pow4, d_pow4_direct, tri, split

t0 = time.time()
VMAX = 3000
zones = ["pre<=p", "seed=p+1", "win[p+2,2p]", "c-entry=2p+1", "c-zone(2p+2..3p-1)",
         "d-entry=3p", "post>3p", "QUIET?"]

def classify(p, delta):
    """Zone of the cube's first 2 at column delta, given the root's first2 = p."""
    if delta is None:
        return 7
    if delta <= p:
        return 0
    if delta == p + 1:
        return 1
    if delta <= 2 * p:              # nonempty iff p >= 2
        return 2
    if delta == 2 * p + 1:
        return 3
    if delta < 3 * p:               # nonempty iff p >= 3 (p=1: 2p+1 == 3p; p=2: empty)
        return 4
    if delta == 3 * p:
        return 5
    return 6

hist = {0: {z: 0 for z in zones}, 1: {z: 0 for z in zones}}
pdist = {}
xtab = {0: {}, 1: {}}
deepest = []            # (delta, v, sigma, p)
gtl_viol = 0
seed_arith_viol = 0
quiet_cubes = []
rows_csv = []

for v in range(2, VMAX + 1):
    if v == 4:
        continue                       # 4^4 = 256 = 100111_3 quiet: ladder escape, no seed
    root = 4 ** v
    p = first2(root)
    assert p is not None, f"4^{v} quiet — would contradict the banked ladder (v not in 0,1,4)"
    pdist[p] = pdist.get(p, 0) + 1
    n0 = pow(4, v, 3 ** p)            # quiet prefix of the root
    assert n0 % 3 == 1 and quiet(n0)
    w = (root - n0) // 3 ** p
    assert w % 3 == 2
    for sigma in (0, 1):
        mult = 4 ** sigma
        K = 3 * v + sigma
        cube = 4 ** K
        delta = first2(cube)
        if delta is None:
            quiet_cubes.append((v, sigma))
            z = 7
        else:
            z = classify(p, delta)
        # GTL two-route ground check: g from the prefix cube A vs (E-2) mod 3 from the cube
        A = mult * n0 ** 3
        g = tdig(A, p + 1)
        E = tdig(cube, p + 1)
        if g != (E - 2) % 3:
            gtl_viol += 1
        # seed arithmetic: mult*n0^2*w = 2 mod 3 (sigma = 0 or 1)
        if (mult * n0 * n0 * w) % 3 != 2:
            seed_arith_viol += 1
        hist[sigma][zones[z]] += 1
        xtab[sigma][p] = xtab[sigma].get(p, [0] * 8)
        xtab[sigma][p][z] += 1
        if delta is not None:
            deepest.append((delta, v, sigma, p, g))
        rows_csv.append((v, sigma, p, delta if delta is not None else -1, g, z))

tot = {s: sum(hist[s].values()) for s in (0, 1)}
print("=== KG-04 T4: POWER-4 FAILURE-MODE HISTOGRAM (v = 2..%d, v!=4; faces sigma=0,1) ===" % VMAX)
print(f"cubes tested per face: {tot[0]} (sigma=0), {tot[1]} (sigma=1); total {tot[0]+tot[1]}")
for s in (0, 1):
    print(f"--- sigma={s}: cube 4^(3v+{s}) ---")
    for z in zones:
        c = hist[s][z]
        print(f"   {z:<22} {c:>6}   ({100.0*c/tot[s]:.2f}%)")
print(f"\nGTL ground-law violations (two routes): {gtl_viol} / {tot[0]+tot[1]}")
print(f"seed-arithmetic violations (mult*n0^2*w = 2 mod 3): {seed_arith_viol}")
print(f"fully quiet cubes found (would kill the theorem): {len(quiet_cubes)} {quiet_cubes[:5]}")

print("\ndistribution of p = first2(4^v), v=2..%d:" % VMAX)
print(dict(sorted(pdist.items())))
# p=1 <=> v=2 mod 3 (4^v=7 mod 9); p=2 <=> v=7 mod 9 — structural receipts:
assert all((4 ** v) % 9 == 7 for v in range(2, VMAX + 1) if v != 4 and first2(4 ** v) == 1)
assert all((4 ** v) % 27 in (19, 22) for v in range(2, VMAX + 1) if v != 4 and first2(4 ** v) == 2)
print("structural receipts: p=1 <=> v=2 (mod 3) [4^v=21_3 mod 9]; p=2 <=> v=6,7 (mod 9)"
      " [4^v in {201,211}_3 mod 27]  OK")

print("\n--- failure-mode x p cross table (counts; sigma=0 upper, sigma=1 lower) ---")
hdr = "p\\bin " + "".join(f"{z[:10]:>12}" for z in zones)
for s in (0, 1):
    print(f"sigma={s}:")
    print(hdr)
    for p in sorted(xtab[s]):
        print(f"{p:>5} " + "".join(f"{c:>12}" for c in xtab[s][p]))

deepest.sort(reverse=True)
print("\n--- 15 deepest cube-surviving (v, sigma) [largest first-2 column delta] ---")
for d, v, s, p, g in deepest[:15]:
    print(f"   delta={d:>4}  v={v:>5} sigma={s} p={p:>3}  (delta-p={d-p:>4}, zone={zones[classify(p,d)]})")

# delay histogram delta - p (both faces pooled)
delay = {}
for d, v, s, p, g in deepest:
    delay[d - p] = delay.get(d - p, 0) + 1
print("\ndelay (delta - p) histogram extremes: min %d, max %d" % (min(delay), max(delay)))
print("count delta=p+1 (ground-zero deaths):", delay.get(1, 0), "of", len(deepest))

# ground-zero subset analysis: how many of the ground-zero deaths have p in {1,2}
gz = [(d, v, s, p, g) for d, v, s, p, g in deepest if d == p + 1]
gz_small = [x for x in gz if x[3] <= 2]
print(f"ground-zero deaths: {len(gz)}; of these with p<=2: {len(gz_small)}"
      f" (class-complete kills per KB-10 t2); with p>=3: {len(gz)-len(gz_small)}")

with open("t4_rows.csv", "w") as f:
    f.write("v,sigma,p,delta,ground_g,zone\n")
    for v, s, p, d, g, z in rows_csv:
        f.write(f"{v},{s},{p},{d},{g},{z}\n")
print(f"\nrows dumped: t4_rows.csv ({len(rows_csv)} rows); elapsed {time.time()-t0:.1f}s")
print("ALL CHECKS: PASS" if (gtl_viol == 0 and seed_arith_viol == 0 and not quiet_cubes) else "FAILURES PRESENT")
