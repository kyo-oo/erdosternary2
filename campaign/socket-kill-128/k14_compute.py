#!/usr/bin/env python3
# K14 — periodic clean classification: E ∩ Q = rational 3-adic Cantor points.
# Engine 1 (census): per denominator b (3-free), the purely-periodic clean tails -n/b are
# exactly units n whose x3-orbit mod b avoids the dirty residue class b mod 3.
# Engine 2 (verification): direct digit streams.
import json, time
from math import gcd, log

T0 = time.time()
BB, AA, LMAX = 10000, 10000, 9

# ---------- A. occurring denominators + clean unit numerators ----------
occur = {}
for b in range(2, BB + 1):
    if b % 3 == 0:
        continue
    dirty = b % 3
    visited = bytearray(b)
    units = []
    for n0 in range(1, b // 2 + 1):
        if visited[n0]:
            continue
        orb = [n0]; visited[n0] = 1
        x = 3 * n0 % b
        while x != n0:
            visited[x] = 1; orb.append(x); x = 3 * x % b
        if any(m % 3 == dirty for m in orb):
            continue
        for m in orb:
            if m > b // 2:
                raise AssertionError(f"clean orbit escapes half: b={b} m={m}")
            if gcd(m, b) == 1:
                units.append(m)
    if units:
        occur[b] = sorted(set(units))
print(f"[A] occurring denominators b<=10^4: {len(occur)}   ({time.time()-T0:.1f}s)", flush=True)

def ord3(b):
    if b == 1:
        return 1
    k, x = 1, 3 % b
    while x != 1:
        x = 3 * x % b; k += 1
    return k

ORD = {b: ord3(b) for b in occur}

# ---------- B. census points ----------
CI = [[0]]
for L in range(1, LMAX + 1):
    CI.append(sorted(CI[-1] + [c + 3 ** (L - 1) for c in CI[-1]]))

pts = {}
for P in CI[LMAX]:                       # integers: finite clean streams
    if P <= AA:
        pts[(P, 1)] = (0, P, 0, 1)
for b, ns in occur.items():
    p = ORD[b]
    for n in ns:
        for L in range(0, LMAX + 1):
            w = 3 ** L
            lo = -((AA - w * n) // b); hi = (w * n + AA) // b
            if hi > w - 1:
                hi = w - 1
            if hi < lo:
                continue
            for P in CI[L]:
                if lo <= P <= hi:
                    a = P * b - w * n
                    key = (a, b)
                    if key not in pts or L < pts[key][0]:
                        pts[key] = (L, P, n, p)
print(f"[B] census points |a|,b<=10^4: {len(pts)}   ({time.time()-T0:.1f}s)", flush=True)

for (a, b) in pts:
    if b >= 2:
        assert gcd(abs(a), b) == 1 and abs(a) <= AA and 2 <= b <= BB
        assert a % 3 in (0, b % 3), (a, b)   # numerator residue law

# ---------- C. dual-engine verification ----------
def digits3(a, b, depth):
    binv = pow(b, -1, 3)
    out = []
    for _ in range(depth):
        e = a * binv % 3
        out.append(e)
        a = (a - e * b) // 3
    return out

for (a, b), (L, P, n, p) in pts.items():
    dep = min(max(L + 2 * p, 30), 30000)
    d = digits3(a, b, dep)
    assert all(e <= 1 for e in d), (a, b)
    if b >= 2:
        seg = min(p, dep - L - p)
        for i in range(seg):
            assert d[L + i] == d[L + p + i], (a, b, L, p, i)
print(f"[C] all census points digit-verified (depth>=30, period-locked)  ({time.time()-T0:.1f}s)", flush=True)

mm = 0
for b in range(2, 61):
    if b % 3 == 0:
        continue
    for a in range(-200, 201):
        if a == 0 or gcd(abs(a), b) != 1:
            continue
        member = all(e <= 1 for e in digits3(a, b, 130))
        if member != ((a, b) in pts):
            mm += 1
assert mm == 0
print(f"[C2] exhaustive cross-check b<=60,|a|<=200: 0 mismatches  ({time.time()-T0:.1f}s)", flush=True)

# ---------- D. structure ----------
cnt = {}
for (a, b) in pts:
    if b >= 2:
        cnt[b] = cnt.get(b, 0) + 1
intg = sum(1 for (a, b) in pts if b == 1)
ppt = {b: len(occur[b]) for b in occur}   # purely periodic tails per b
Cs = {A_: sum(1 for (a, b) in pts if abs(a) <= A_) for A_ in (10, 100, 1000, 10000)}
Ds = {N: sum(1 for b in occur if b <= N) for N in (10, 100, 1000, 10000)}
PPs = {N: sum(len(occur[b]) for b in occur if b <= N) for N in (10, 100, 1000, 10000)}
kappa = log(Cs[10000] / Cs[100]) / log(100)
alpha = log(Ds[10000] / Ds[100]) / log(100) if Ds[100] else None
bases = sum(1 for (a, b) in pts if b >= 2 and a % 3 == b % 3)
ibases = sum(1 for (a, b) in pts if b == 1 and a % 3 == 1)
maxp = max(ORD.values()); minp = min(ORD.values())

# ---------- E. riders: m/(2u*) streams ----------
PREC = 86; M = 3 ** 86
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0:
        k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * pow(k2, -1, M) % M
L4 = 0; k = 1
while k < 91:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M; k += 1
ustar = L4 // 3
assert ustar % 2187 == 664 and ustar % 3 ** 20 == 235352482

def dig_int(v, depth):
    out = []
    for _ in range(depth):
        out.append(v % 3); v //= 3
    return out

inv2u = pow(2 * ustar % M, -1, M)
riders = {}
for m in (1, -1, 5, -5, 7, -7):
    v = (m % M) * inv2u % M
    d = dig_int(v, 60)
    clean = all(e <= 1 for e in d)
    matches = []
    for L in range(0, 56):
        for p in range(1, (60 - L) // 2 + 1):
            if all(d[L + i] == d[L + p + i] for i in range(60 - L - p)):
                matches.append((L, p))
    best = (0, None)
    for L in range(0, 59):
        for p in range(1, 60 - L):
            i = 0
            while L + p + i < 60 and d[L + i] == d[L + p + i]:
                i += 1
            if i > best[0]:
                best = (i, (L, p))
    comp = [len({tuple(d[j:j + n]) for j in range(60 - n + 1)}) for n in range(1, 13)]
    riders[m] = dict(v60=d[:60], clean=clean, matches=matches, bestrun=best, comp=comp)

# sanity: u* stream itself aperiodic-dirty; quick socket receipt j*u* j<=200 depth 45
ud = dig_int(ustar, 60)
u_twos = sum(1 for e in ud if e == 2)
noclean = 0
for j in range(1, 201):
    if all(e <= 1 for e in dig_int(j * ustar % (3 ** 45), 45)):
        noclean += 1

# M07 rigid riders ±m/2 (rational) for comparison
m07 = {}
for m in (1, -1, 5, -5, 7, -7):
    d = digits3(m, 2, 60)
    cl = all(e <= 1 for e in d)
    comp = [len({tuple(d[j:j + n]) for j in range(60 - n + 1)}) for n in range(1, 8)] if cl else None
    m07[m] = (cl, d[:8], comp)

out = dict(
    n_occur=len(occur), occur={str(b): occur[b] for b in sorted(occur)},
    ORD={str(b): ORD[b] for b in sorted(occur)}, cnt=cnt,
    pts_sorted=sorted([[a, b] + list(pts[(a, b)]) for (a, b) in pts]),
    n_pts=len(pts), integers=intg, Cs=Cs, Ds=Ds, PPs=PPs, kappa=kappa, alpha=alpha,
    bases=bases, ibases=ibases, maxp=maxp, minp=minp,
    riders={str(m): riders[m] for m in riders}, u_twos=u_twos, socket_noclean_j200=noclean,
    m07_half={str(m): m07[m] for m in m07},
)
with open('/home/z/my-project/socketwar/k14_census.json', 'w') as f:
    json.dump(out, f)

print(f"[D] total {len(pts)} = {intg} integers + {sum(cnt.values())} non-int "
      f"(b>=2); purely-periodic tails: {sum(ppt.values())}")
print(f"[D] Cs={Cs} kappa={kappa:.4f}  Ds={Ds} PPs={PPs} alpha={alpha}")
print(f"[D] chain bases: {bases} (b>=2) + {ibases} (integers); periods p=ord_b(3) in [{minp},{maxp}]")
print("[D] occurring b:", sorted(occur))
print(f"[E] riders m/(2u*): ", end="")
for m in riders:
    r = riders[m]
    print(f"m={m}:clean={r['clean']},2per-matches={len(r['matches'])},bestrun={r['bestrun']}", end=" | ")
print()
print(f"[E] u* digits w/ 2s: {u_twos}/60; clean j*u* for j<=200 @d45: {noclean} (banked: none)")
print(f"[E] M07 ±m/2 riders: {m07}")
print(f"TOTAL TIME {time.time()-T0:.1f}s")
