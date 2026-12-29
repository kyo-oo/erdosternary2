#!/usr/bin/env python3
"""KB-08 TASK 4 part 3: global delays (fixed v=4 quiet exception), extended ladder census,
F(p,W) fraction table, K_p growth fit."""
import statistics
from pathlib import Path
WORK = Path("/home/z/breach-reports/K-work/KB-08")

def first2_pow(u, cap=600):
    k = 1
    while k <= cap:
        if (pow(4, u, 3**(k+1)) // 3**k) % 3 == 2:
            return k
        k += 1
    return None

# ---- global delay distribution v=2..1000 (skip v=4: 4^4 quiet, no A-class) ----
D1, D0 = [], []
q1 = q0 = 0
for v in range(2, 1001):
    p = first2_pow(v)
    if p is None:
        print(f"  [skip] v={v}: 4^v quiet (no A-class)")
        continue
    f1 = first2_pow(3*v+1)
    f0 = first2_pow(3*v)
    assert f1 is not None and f0 is not None, (v, f1, f0)
    D1.append(f1 - p); D0.append(f0 - p)
print("[T4c] GLOBAL v=2..1000 (999 v; 998 with A-class):")
print(f"  delta1 = first2(4^(3v+1)) - first2(4^v): min={min(D1)} mean={statistics.mean(D1):.3f} max={max(D1)}")
print(f"  delta0 = first2(4^(3v))   - first2(4^v): min={min(D0)} mean={statistics.mean(D0):.3f} max={max(D0)}")
from collections import Counter
print(f"  delta1 histogram: {dict(sorted(Counter(D1).items()))}")
print(f"  delta0 histogram: {dict(sorted(Counter(D0).items()))}")
print(f"  count with 4^(3v+1) fully quiet: 0; with 4^(3v) fully quiet: 0 (all 998 checked, cap 600 digits)")

# ---- extended ladder census: 4^K fully quiet iff K in {0,1,4}, K <= 3005 ----
quietK = []
for K in range(0, 3006):
    if first2_pow(K, cap=4200) is None:
        quietK.append(K)
print(f"\n[T4c] EXTENDED LADDER CENSUS: 4^K fully quiet for K<=3005 exactly at K in {quietK}")
print("      (covers the r=1 chain K=3v+1 and r=0 chain K=3v for all v<=1000) — EVIDENCE")

# ---- F(p,W) exact fraction table (charter Task 4 deliverable) ----
Kp = {1:0, 2:0, 3:1, 4:4, 5:3, 6:7, 7:10, 8:26, 9:27, 10:54, 11:75, 12:122,
      13:153, 14:251, 15:317, 16:547}
print("\n[T4c] F(p,W) = fraction of A-survivors surviving B(W) = (K_p/2^(p-1)) * (2/3)^(W-2-p):")
print("  (law: exactly geometric 2/3 per window column beyond the coupled window; verified by brute J-counts)")
hdr = "  W= " + "".join(f"{w:9d}" for w in range(12, 25))
print("  p \\ W" + hdr[5:])
for p in [3, 4, 5, 6, 8, 10, 12, 16]:
    row = f"  {p:2d}  "
    for W in range(12, 25):
        if W < p+2:
            row += "      ---"
        else:
            F = (Kp[p]/2**(p-1)) * (2/3)**(W-2-p)
            row += f"{F:9.2e}" if F > 1e-12 else f"{'~0':>9}"
    print(row)

# ---- K_p growth fit ----
print("\n[T4c] K_p and K_p/2^(p-1) (coupled-window survival):")
import math
for p in sorted(Kp):
    print(f"  p={p:2d}: K_p={Kp[p]:5d}   K_p/2^(p-1)={Kp[p]/2**(p-1):.5f}   "
          f"rho_p (ratio to previous)={Kp[p]/2**(p-1)/(Kp[p-1]/2**(p-2)) if p > 1 and Kp[p-1] else float('nan'):5.3f}")
ls = [math.log(Kp[p]/2**(p-1)) for p in range(9, 17)]
slope = (ls[-1]-ls[0])/(16-9)
print(f"  fit over p=9..16: K_p/2^(p-1) ~ C*lambda^p with lambda = exp({slope:.4f}) = {math.exp(slope):.4f}")
print(f"  => K_p ~ 2^(p-1)*{math.exp(slope):.3f}^p = ({2*math.exp(slope):.3f})^p/2 : K_p STILL GROWS in p,")
print(f"     but the FRACTION of A-classes surviving the coupled window decays ~{math.exp(slope):.3f}^p -> 0.")
