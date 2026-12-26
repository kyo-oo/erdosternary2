#!/usr/bin/env python3
# KG-11: verify the FIBONACCI ADJACENCY LAW discovered in kg11_dep2.py:
#   nb(m) := #{e mod 3^m : e, e+1 both quiet mod 3^(m+1)}  (cyclic pairs)
# Measurements so far: m=5..9 -> 8, 13, 21, 34, 55 = F_6..F_10.
# Verify m = 1..13, list the pairs at small m, and summarize the full-lag scatter.

def quiet_mod(e, D):
    M = 3 ** D
    x = pow(4, e, M)
    for p in range(D):
        if (x // 3 ** p) % 3 == 2:
            return False
    return True

fib = [0, 1]
while len(fib) < 20:
    fib.append(fib[-1] + fib[-2])

print("Fibonacci adjacency law check: nb(m) vs F_{m+1}:")
allpairs = {}
for m in range(1, 14):
    per = 3 ** m
    q = [quiet_mod(e, m + 1) for e in range(per)]
    pairs = [e for e in range(per) if q[e] and q[(e + 1) % per]]
    nb = len(pairs)
    ok = (nb == fib[m + 1])
    allpairs[m] = pairs
    print(f"  m={m:>2}: nb={nb:>4}  F_{m+1}={fib[m+1]:>4}  {'OK' if ok else 'MISMATCH'}"
          + (f"   pairs={pairs}" if m <= 4 else ""))
    assert ok, f"fibonacci law fails at m={m}"

print("\nper-pair lift mechanism (children of adjacent quiet pairs):")
for m in range(1, 6):
    per = 3 ** m
    q = [quiet_mod(e, m + 1) for e in range(per)]
    lifts = {}
    for c in allpairs[m]:
        # children at level m+1: c + j*3^m, c+1 + j*3^m (no wraparound since c+1<3^m
        # except c = 3^m-1; cyclic pairs (per-1, 0) lift differently)
        jj = [j for j in range(3)
              if quiet_mod(c + j * per, m + 2) and quiet_mod(c + 1 + j * per, m + 2)]
        lifts[c] = jj
    total_next = sum(len(v) for v in lifts.values())
    wrap = allpairs[m + 1]
    print(f"  m={m}: pairs {allpairs[m]} lift-sets {lifts}; sum of lifts = {total_next};"
          f" nb(m+1) = {len(allpairs[m+1])} (pairs at m+1: {allpairs[m+1] if m+1 <= 5 else '...'})")

# full-lag scatter summary at m=7 (D=8): how wild is rho(h)?
m = 7
per = 3 ** m
p = 2 ** m / per
ind = p * p
q = [quiet_mod(e, m + 1) for e in range(per)]
rho = {}
for h in range(1, per):
    nb = sum(1 for e in range(per) if q[e] and q[(e + h) % per])
    if nb:
        rho[h] = (nb / per) / ind
vals = sorted(rho.values())
import statistics
print(f"\nfull-lag scatter at m=7 (period {per}): {len(rho)} lags with nb>0 of {per-1}:")
print(f"  rho: min={vals[0]:.3f}  median={statistics.median(vals):.3f}  max={vals[-1]:.3f}")
print(f"  #lags rho>2: {sum(1 for v in vals if v > 2)}; rho<0.5: {sum(1 for v in vals if v < 0.5)}; "
      f"0.5<=rho<=2: {sum(1 for v in vals if 0.5 <= v <= 2)}")
print("\nKG11_FIB: DONE")
