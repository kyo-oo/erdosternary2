# A12 AUDIT PART 2 — delay scans + K_J deep-delay family, s=1, extend J to 15.
import sys; sys.path.insert(0, '/home/z/my-project/swarm/.work')
from a12_lib import *

def parent_row(s, k, m, Dmax=130):
    """first witness row w of Q_s(1+3^k*m); None if none within k+Dmax rows."""
    b = 1 + P3[k] * m
    X = tail_mod(s, b, k + Dmax + 2)
    return first_witness(X, k + Dmax)

def scan_entry(s, k, r, mmax, Dmax=130):
    best = (-1, None)
    wmax = (-1, None)
    n0 = 0
    for m in range(1, mmax + 1):
        if m % 3 != r:
            continue
        w = parent_row(s, k, m, Dmax)
        n0 += 1
        if w is None:
            return None, (m,)   # NO FIRE within Dmax rows -- catastrophic
        d = w - k
        if d > best[0]:  best = (d, m)
        if w > wmax[0]:  wmax = (w, m)
    return (best, wmax, n0)

# ---- A. all 31 entries (30 I02 + missing (3,2,2)), m <= 1200 ----
print("== A. per-entry delay scan, m<=1200 (I02 claims max 58 rows) ==")
ENTRIES = []
for s in (1, 2, 3):
    for k in range(1, 8):
        for r in (1, 2):
            if residual_boundary(s, k, r):
                ENTRIES.append((s, k, r))
ENTRIES += [(4, k, r) for k in (1, 2, 3, 4) for r in (1, 2) if residual_boundary(4, k, r)]
worst = []
for (s, k, r) in sorted(ENTRIES):
    res = scan_entry(s, k, r, 1200)
    if res is None:
        print(f"  s={s} k={k} r={r}: *** NO FIRE (m={res[1][0]}) ***"); continue
    (bd, bm), (bw, bwm), n0 = res
    mark = "  <-- NOT IN I02 TABLE" if (s, k, r) == (3, 2, 2) else ""
    print(f"  s={s} k={k} r={r}: maxdelay={bd:3d} (w={bw:3d}) at m={bwm}{mark}")
    worst.append((bw, s, k, r, bwm))
print("  global max parent row over all 31 entries, m<=1200:", max(worst))

# stability: delays at sigma=4 vs sigma=6 identical?
print("\n== B. stable-class sigma-stability of delays (sigma=4 vs 6, m<=400) ==")
for (k, r) in [(1,1),(3,1),(4,1),(1,2),(2,2),(3,2),(4,2)]:
    a = scan_entry(4, k, r, 400)[0][0]
    b = scan_entry(6, k, r, 400)[0][0]
    print(f"  (S,k={k},r={r}): maxdelay sigma4={a} sigma6={b} identical={a==b}")

# ---- C. the missing entry (3,2,2): morally closed or genuine residual? ----
print("\n== C. missing entry (3,2,2): parent Q_3(1+9m), m=2 mod 3, m<=1200 ==")
res = scan_entry(3, 2, 2, 1200)
print(f"  maxdelay={res[0][0]} at m={res[0][1]}, maxrow={res[1][0]} at m={res[1][1]}")
print("  (if maxdelay is small+constant, a cut closure exists but is UNBANKED => table bug,")
print("   not a proof gap; if deep, I02's dispatch theorem is unprovable as stated)")

# ---- D. K_J family at s=1, J=7..15 (BRIEF: survives every fixed window) ----
print("\n== D. K_J = 858 + sum_{j=7..J} 3^j at s=1, J=7..15 ==")
print("   reading (i): K_J as the seam multiplier n (b = 1+3n):")
for J in range(7, 16):
    K = 858 + sum(P3[j] for j in range(7, J + 1))
    b = 1 + 3 * K
    kk = v3n(K) + 1
    m = K // P3[kk - 1]
    w = parent_row(1, kk, m, 200)
    print(f"  J={J:2d} K={K:9d}: k={kk} m={m} r={m%3} parent row w={w} delay={w-kk}")
print("   reading (ii): K_J as the cut depth k (m=1, child = unit):")
for J in range(7, 16):
    K = 858 + sum(P3[j] for j in range(7, J + 1))
    w = parent_row(1, K, 1, 200)
    print(f"  J={J:2d} K={K:9d}: parent row w={w} delay={w-K}")
print("   BRIEF's K list at s=1 as seam multipliers (n=858,1101,3288,7662,33906):")
for K in (858, 1101, 3288, 7662, 33906):
    kk = v3n(K) + 1; m = K // P3[kk - 1]
    w = parent_row(1, kk, m, 200)
    print(f"  n={K:6d}: k={kk} m={m} r={m%3} parent row w={w} delay={w-kk}")
print("   BRIEF's K list as m directly (b=1+3^4*m, entry (1,k>=4,1)):")
for K in (858, 1101, 3288, 7662, 33906):
    w = parent_row(1, 4, K, 200)
    print(f"  m={K:6d} (r={K%3}): parent row w={w} delay={w-4}")
