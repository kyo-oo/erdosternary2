# KG-08 selftest + benchmark: engine agreement, odometer law, u* receipts, sweep timing.
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KG-08")
from kg08_lib import *

print("== S1: engine agreement A (pow) vs bigint, m <= 400 ==")
bad = 0
for m in range(0, 401):
    fa = first2_pow(m, cap=60)
    fb = first2_bigint(4 ** m) if m > 0 else -1
    # quiet points {0,1,4}: bigint gives -1, pow engine gives sentinel 61 — both mean quiet
    if m in (0, 1, 4):
        assert fa == 61 and fb == -1, (m, fa, fb)
        continue
    if fa != fb:
        bad += 1
        print("MISMATCH", m, fa, fb)
print("checked", 401, "mismatch", bad)
assert bad == 0

print("== S2: repunit conjugacy T4: first2(4^v) == 1 + first2(R_v), v <= 2000 (bigint) ==")
bad = 0
for v in range(1, 2001):
    R = (4 ** v - 1) // 3
    f4 = first2_bigint(4 ** v)
    fR = first2_bigint(R)
    if v in (1, 4):  # quiet repunits: both sides quiet (banked ladder)
        assert f4 == -1 and fR == -1, (v, f4, fR)
        continue
    ok = (f4 == fR + 1) and (quiet_bigint(4 ** v) == quiet_bigint(R))
    if not ok:
        bad += 1
        print("MISMATCH", v, f4, fR)
print("checked", 2000, "mismatch", bad)
assert bad == 0

print("== S3: odometer law d_p(4^(v + r*3^(p-1))) = d_p(4^v) + r mod 3 (spine tree engine), 5000 random ==")
rng = random.Random(1)
bad = 0
for _ in range(5000):
    p = rng.randint(1, 14)
    v = rng.randrange(0, 3 ** (p - 1))
    r = rng.randint(0, 2)
    d0 = pow_digit(v, p)
    d1 = pow_digit(v + r * 3 ** (p - 1), p)
    if d1 != (d0 + r) % 3:
        bad += 1
        print("ODOMETER FAIL", p, v, r)
print("checked 5000, mismatch", bad)
assert bad == 0

print("== S4: u* receipts ==")
u20 = u_star(20)
print("u* mod 3^20 =", u20, "brief says 235352482:", u20 == 235352482)
assert u20 == 235352482
u40 = u_star(40)
u40b = u_star(39)  # cross route: n=39 must agree mod 3^39
assert u40 % (3 ** 39) == u40b % (3 ** 39)
print("u* mod 3^40 OK (two witness routes agree); low trits:", digits_bigint(u40)[:10])
u60 = u_star(60)
assert u60 % (3 ** 40) == u40
print("u* mod 3^60 computed, agrees mod 3^40")
t0 = time.time()
e = exp3_check(u60, 60)
print("exp_3(3u*) mod 3^60 =", e, "== 4 ?", e == 4, f"({time.time()-t0:.1f}s)")
assert e == 4

print("== S5: u* congruence R_v = v*u* mod 3^(1+2*v3(v)), v <= 200 (bigint) ==")
bad = 0
for v in range(1, 201):
    R = (4 ** v - 1) // 3
    w = 1 + 2 * v3(v)
    if R % (3 ** w) != (v * u60) % (3 ** w):
        bad += 1
        print("CONGRUENCE FAIL", v)
print("checked 200, mismatch", bad)
assert bad == 0

print("== S6: sweep engine C benchmark on 10^5 ==")
t0 = time.time()
F = first2_sweep(0, 100000, cap=46)
t1 = time.time()
print(f"sweep 1e5: {t1-t0:.2f}s")
# cross vs engine A on all m <= 3000 + 500 random <= 1e5
bad = 0
for m in range(0, 3001):
    fa = first2_pow(m, cap=60)
    fc = F[m]
    if m in (0, 1, 4):
        continue  # quiet points, sentinel
    if fa != fc:
        bad += 1
        print("SWEEP MISMATCH", m, fa, fc)
rng = random.Random(2)
for _ in range(500):
    m = rng.randrange(0, 100000)
    if m in (0, 1, 4):
        continue
    if first2_pow(m, cap=60) != F[m]:
        bad += 1
        print("SWEEP MISMATCH", m)
print("sweep cross-checks mismatch:", bad)
assert bad == 0
mx = max(f for f in F)
am = [i for i, f in enumerate(F) if f == mx]
print("max first2 over m<1e5:", mx, "at", am[:5], "(KE-07 banked: 28 at 79570)")
qs = sorted(set(m for m, f in enumerate(F) if m not in (0,1,4) and f == 61))
print("quiet-through-46 sentinels:", qs, "(expect [0,1,4] only)")
print("ALL SELFTESTS PASS")
