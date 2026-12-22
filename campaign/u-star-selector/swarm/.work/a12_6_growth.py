# A12 AUDIT PART 6 — delay-record growth vs m-range (unboundedness evidence),
# K_J reading (ii) via the c_inf cascade window, large-k word-scan bound.
import sys; sys.path.insert(0, '/home/z/my-project/swarm/.work')
from a12_lib import *

def delay_record(s, k, r, mmax, Dcap=160):
    best_d, best_m, best_w, scanned = -1, None, -1, 0
    J = k + Dcap + 2
    for m in range(1, mmax + 1):
        if m % 3 != r: continue
        scanned += 1
        X = tail_mod(s, 1 + P3[k] * m, J)
        w = first_witness(X, J)
        if w is None:
            return None, m, scanned   # NO FIRE within cap -- catastrophic
        d = w - k
        if d > best_d:
            best_d, best_m, best_w = d, m, w
    return (best_d, best_m, best_w), None, scanned

print("== (ii) delay-record growth: max over m<=bound of (parent row - k) ==")
ENTRIES = [(1,1,1),(1,1,2),(1,2,1),(1,3,1),(1,3,2),(1,4,1),(2,1,1),(2,4,2),(3,3,1),(4,3,2)]
BOUNDS = [1200, 10000, 100000, 1000000]
table = {}
for (s,k,r) in ENTRIES:
    row = []
    for B in BOUNDS:
        res, nofire, scanned = delay_record(s,k,r,B)
        if res is None:
            row.append(f"NOFIRE@{nofire}")
            break
        row.append(f"{res[0]}")
    table[(s,k,r)] = row
    print(f"  s={s} k={k} r={r}: maxdelay @ m<= {BOUNDS[:len(row)]} = {row}")

print("\n  log-growth test: if maxdelay grows ~ c*log(mbound), delays are unbounded in m.")

print("\n== (iii) K_J reading (ii): k = K_J (huge), s=1, via cascade window (k >= D+1) ==")
print("   parent = 7 + 3^K * 64 * c_inf  ->  window stream = 64*m*c_inf trits, offset off=0")
cinf = c_mod(60, 200)
def delay_wordclass(sigma, mval, Dcap=200):
    """s=sigma, k huge (>= Dcap+1), parent rows>=k stream = A*(m*c_inf) with A=4^(3^sigma);
    off=0, z=0 (c_sigma/3^k = 0 for k >= #trits(c_sigma)); A mod 3^(D+2) via 4^(3^sigma)."""
    A = pow(4, P3[sigma], P3[Dcap + 3])
    X = (A * ((mval * cinf) % P3[Dcap + 2])) % P3[Dcap + 2]
    w = first_witness(X, Dcap + 1)
    return w
for J in range(7, 16):
    K = 858 + sum(P3[j] for j in range(7, J + 1))
    w1 = delay_wordclass(1, 1)
    print(f"  J={J:2d} k=K={K:9d} m=1: parent window fire row (class (1,k>=4,1)) = {w1}", end="")
    print(f"   [class-invariant in k: same for ALL k >= {K}]")
# the m-scan within the class: max over m<=1200, m=1 mod 3, of the window fire row
best = (-1, None)
for m in range(1, 1201):
    if m % 3 != 1: continue
    w = delay_wordclass(1, m)
    if w is None: print("  NO FIRE in word class, m=", m); break
    if w > best[0]: best = (w, m)
print(f"  class (1,k>=D+1,1) word-scan max over m<=1200: {best[0]} at m={best[1]}")
best2 = (-1, None)
for m in range(1, 100001):
    if m % 3 != 1: continue
    w = delay_wordclass(1, m)
    if w is None: print("  NO FIRE in word class, m=", m); break
    if w > best2[0]: best2 = (w, m)
print(f"  class (1,k>=D+1,1) word-scan max over m<=100000: {best2[0]} at m={best2[1]}")
print("  (for k >= D+1 the delay is m-determined by this FINITE word family -- bounded")
print("   iff this scan's max is the true max; records here bound ALL huge-k delays)")
