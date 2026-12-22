#!/usr/bin/env python3
# A18 (1) DEATH ROW CENSUS: r(m) = first ternary row of 4^m with digit 2, m = 5..10^6.
# Question: death row vs 2m (the 2-adic scale) — what does the 2-adic sieve actually see?
import numpy as np, time, sys

LO, HI = 5, 10**6
M46 = 3**46
DEEP = 3**200
r = np.zeros(HI - LO + 1, dtype=np.uint8)
t0 = time.time()
x = pow(4, LO, M46)
ndeep = 0
for idx in range(HI - LO + 1):
    m = LO + idx
    v = x; rr = 0
    while v:
        d = v % 3
        if d == 2:
            r[idx] = rr; break
        v //= 3; rr += 1
    else:
        # clean through row 45: recompute deep
        ndeep += 1
        xv = pow(4, m, DEEP); rr = 0
        while True:
            d = xv % 3
            if d == 2:
                r[idx] = rr; break
            xv //= 3; rr += 1
    x = (x * 4) % M46
    if idx % 200000 == 0:
        print(f"  m~{m}  t={time.time()-t0:.0f}s", flush=True)
print(f"census done in {time.time()-t0:.0f}s; deep recompute cases: {ndeep}")

np.savez_compressed("a18_death_rows.npz", r=r, lo=LO, hi=HI)

# ---- stats ----
rm = r.astype(np.int64)
ms = np.arange(LO, HI + 1)
two_m = 2 * ms
print("\n=== DEATH ROW r(m) vs 2m, m in [5, 10^6] ===")
print(f"shadows found (r undefined / clean>200 rows): {(rm==0).sum() if (rm==0).any() else 0}")
print(f"max r(m) = {rm.max()}  at m = {ms[rm.argmax()]}")
top = np.argsort(rm)[-12:][::-1]
print("top-12 records (m, r(m), 2m, r/2m):")
for i in top:
    print(f"   m={ms[i]}  r={rm[i]}  2m={2*ms[i]}  ratio={rm[i]/(2*ms[i]):.2e}")
print(f"mean r = {rm.mean():.3f}   median r = {np.median(rm)}")
hist = np.bincount(rm, minlength=int(rm.max())+1)
print("histogram r -> count (r: 0..max):")
print("  " + "  ".join(f"{i}:{hist[i]}" for i in range(min(12, len(hist)))))
# geometric decay check: P(r >= t) ~ (2/3)^t
for t in [5, 10, 15, 20, 25, 30, 35, 40]:
    if t < len(hist):
        print(f"  P(r >= {t}) = {max(0,(rm>=t).mean()):.2e}   (2/3)^{t} = {(2/3)**t:.2e}")
# 2-adic blindness: r << 2m always?
print(f"\nmax over m of r(m)/(2m) = {(rm/two_m).max():.3e} at m={ms[(rm/two_m).argmax()]}")
print(f"min 2m - r(m) (slack)   = {(two_m-rm).min()} at m={ms[(two_m-rm).argmin()]}")
print(f"for m >= 100: max r = {rm[ms>=100].max()};  for m >= 10^4: max r = {rm[ms>=10**4].max()}")
print(f"for m >= 10^5: max r = {rm[ms>=10**5].max()}")
# census consistency with I29: all m in 5..3000 dead by row 21?
print(f"\nI29 cross-check: max r for m in [5,3000] = {rm[ms<=3000].max()} (I29 claims all dead by row 21)")

# 2-adic invariants of m vs r(m): correlations
rng = np.random.default_rng(0)
def v2(n):
    v = np.zeros_like(n)
    w = n.copy()
    while True:
        odd = (w % 2) == 0
        if not odd.any(): break
        v[odd] += 1; w[odd] //= 2
    return v
c = lambda a, b: np.corrcoef(a, b)[0, 1]
print("\ncorrelations of r(m) with 2-adic invariants (expected ~0 = sieve blind):")
print(f"  corr(r, v2(m))   = {c(rm.astype(float), v2(ms).astype(float)):+.4f}")
print(f"  corr(r, v2(m-1)) = {c(rm.astype(float), v2(ms-1).astype(float)):+.4f}")
print(f"  corr(r, v2(m-4)) = {c(rm.astype(float), v2(ms-4).astype(float)):+.4f}")
print(f"  corr(r, m mod 2) = {c(rm.astype(float), (ms%2).astype(float)):+.4f}")
