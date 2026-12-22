#!/usr/bin/env python3
# A17 part 2 — census cleanup: primitive records, deep-tail re-verification (independent u*),
# exact low-depth distribution (sign-fixed), mirror laws (j vs -j; t≡1 mod 3), drop formula.
from math import log
import sys

D = 64; M3 = 3**D
# u* method 1 (recursion)
U1 = 1
for r in range(D-1): U1 = (U1 + 3**(r+1)*U1*U1 + 3**(2*r+1)*U1*U1*U1) % M3
# u* method 2 (cubing) — independent
U2 = 4
for _ in range(D-1): U2 = pow(U2, 3, 3**(2*D))
U2 = ((U2-1)//3**D) % M3
assert U1 == U2, "u* mismatch"
U = U1

def rho_digits(j, Ux, maxd=D):
    t = j*Ux; r = 0
    for dd in range(maxd):
        if t % 3 == 2: return dd
        t //= 3
    return maxd
def v3(n):
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v
def fact_small(n):
    f = 1
    for i in range(2, n+1): f *= i
    return f

# ---------- rebuild cascade, keep all survivor sets ----------
d0 = 15; Md0 = 3**d0
v15 = pow(U % Md0, -1, Md0)
C = [0]
for d in range(d0): C = C + [c + 3**d for c in C]
A15 = sorted({(c*v15) % Md0 for c in C})
N7 = 10**7
Ssets = {15: [j for j in A15 if 1 <= j <= N7]}
d = 15
while Ssets[d] and d < D-2:
    m = 3**(d+1)
    Ssets[d+1] = [j for j in Ssets[d] if ((j*U) % m // 3**d) <= 1]
    d += 1

# ---------- deep tail re-verification with independent u* (cubing) ----------
tail_bad = 0
for dd in range(25, 47):
    for j in Ssets.get(dd, []):
        if rho_digits(j, U2) != dd and rho_digits(j, U2) >= dd:
            pass
        if not (rho_digits(j, U2) >= dd): tail_bad += 1
        if dd+1 in Ssets:
            pass
print(f"[TAIL] deep tail (d>=25, {sum(len(Ssets.get(dd,[])) for dd in range(25,47))} memberships) re-verified with cubing-u*: {'ALL OK' if tail_bad==0 else tail_bad}")

# ---------- records: all-j and primitive (3∤j) ----------
def records(N):
    best = 0; bj = 0; bestp = 0; bjp = 0
    for dd in range(15, 47):
        cands = [j for j in Ssets.get(dd, []) if j <= N]
        for j in cands:
            if rho_digits(j, U) >= best: best, bj = rho_digits(j, U), j
            if j % 3 != 0 and rho_digits(j, U) >= bestp: bestp, bjp = rho_digits(j, U), j
    return best, bj, bestp, bjp
print("[REC] N, rho_max(all j)@j, rho_max(3∤j)@j, log_{3/2}N:")
for k in range(2, 8):
    N = 10**k
    b, bj, bp, bpj = records(N)
    print(f"   1e{k}:  {b} @ {bj}   |   {bp} @ {bpj}   |  {k*2.302585/0.405465:.2f}")

# top-10 deepest j <= 1e7 with factorizations
print("[TOP] deepest j <= 1e7:")
allj = sorted({j for dd in range(30, 47) for j in Ssets.get(dd, [])})
rows = sorted(((rho_digits(j, U), j) for j in allj), reverse=True)[:10]
for r, j in rows:
    t = j; a = v3(j); t //= 3**a
    print(f"   j={j}  rho={r}  v3={a}  t={t} (t mod 3 = {t % 3})")

# ---------- exact low-depth distribution (fixed signs), N=1e7 ----------
N = N7
print("[DIST] rho distribution j<=1e7 (class-exact to 14):")
prev = N  # rho >= 0
out = []
for r in range(1, 16):
    Mr = 3**r; vr = pow(U % Mr, -1, Mr)
    Cr = [0]
    for dd in range(r): Cr = Cr + [c + 3**dd for c in Cr]
    Ar = sorted({(c*vr) % Mr for c in Cr})
    cnt = sum((N - a)//Mr + 1 for a in Ar if a <= N)   # count rho >= r
    out.append((r, prev - cnt))
    prev = cnt
out.append((0, N - (prev + sum(x for _, x in out))))   # placeholder; recompute below
# recompute rho=0 count directly: j ≡ 2 mod 3
cnt0 = N - N//3 - (1 if N % 3 == 2 else 0)
print("   " + " ".join(f"{r}:{c}" for r, c in out[:-1]) + f" | rho=0:{cnt0}")

# ---------- mirror laws ----------
# (a) t ≡ 1 mod 3 for all deep survivors
bad = [j for dd in range(18, 47) for j in Ssets.get(dd, []) if (j // 3**v3(j)) % 3 != 1]
print(f"[MIRROR-a] deep survivors (rho>=18) with t≡1 mod 3: {'ALL' if not bad else bad[:5]}")
# (b) min(rho(j), rho(-j)) == v3(j) for all j <= 1e5 (brute force, independent u* = U2)
ok = 0; bad = 0
for j in range(1, 10**5+1):
    rj = rho_digits(j, U2)
    # -j*u* mod 3^D:
    t = (M3 - (j*U2) % M3) % M3
    rm = 0
    for dd in range(D):
        if t % 3 == 2: rm = dd; break
        t //= 3
    else: rm = D
    if min(rj, rm) == v3(j): ok += 1
    else: bad += 1
print(f"[MIRROR-b] min(rho(j),rho(-j)) == v3(j), j<=1e5: ok={ok} bad={bad}")

# ---------- drop formula at the 1e7 record: drop(4^(3^k j)) = k+1+rho(j) ----------
jr = 3495775; rho_jr = rho_digits(jr, U)
k = 50
E = 3**k * jr
DD = k + 2 + rho_jr + 4
val = pow(4, E, 3**DD)
first = None
for p in range(DD):
    if (val // 3**p) % 3 == 2: first = p; break
# rows k+1..k+rho clean? rows < k+1 clean? (4^m ≡ 1 mod 3^{k+1})
print(f"[DROP] record j={jr}, rho={rho_jr}; m=3^{k}*j, k={k}: first dirty row = {first} (law: k+1+rho = {k+1+rho_jr})")
print(f"       4^m ≡ 1 mod 3^{k+1}: {pow(4, E, 3**(k+1)) == 1}")
# spine check: rows k+1+i = digit_i(j*u*) for i <= k-1 (I29 T7, c=0)
sp_ok = all(((pow(4, E, 3**(k+2+i)) // 3**(k+1+i)) % 3) == ((jr*U // 3**i) % 3) for i in range(0, min(k-1, 60)))
print(f"[DROP] spine rows k+1+i == digit_i(j*u*) for i<=min(k-1,60): {sp_ok}")
