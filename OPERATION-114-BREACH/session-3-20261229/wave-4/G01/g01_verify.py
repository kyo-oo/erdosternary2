#!/usr/bin/env python3
"""G01 (Division G) verification: cardinal identity (C), Navigation identity (N),
Navigation recurrence (R), 2-adic limit of d(j), 3-adic limit of Q_s(u),
and the cross-world ('coupling') statements.  Exact integer arithmetic throughout."""
import sys, math, importlib.util

SEAT = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d"
spec = importlib.util.spec_from_file_location("audit_intel", SEAT + "/scripts/audit_intelligence.py")
ai = importlib.util.module_from_spec(spec); spec.loader.exec_module(ai)

def v2(n):
    n = abs(n); return 0 if n == 0 else (n & -n).bit_length() - 1
def v3(n):
    n = abs(n); e = 0
    while n % 3 == 0: n //= 3; e += 1
    return e
def digs(x, b, n):
    out = []
    for _ in range(n):
        out.append(x % b); x //= b
    return out
def ndig(x, b):
    n = 0
    while x: x //= b; n += 1
    return n
def first2(K, limit):
    x = pow(4, K, 3 ** limit)
    d = digs(x, 3, limit)
    return d.index(2) if 2 in d else None

# ---------------------------------------------------------------- (C)
print("== (C) cardinal identity ==")
bad = 0
for j in range(1, 13):
    num = 3 ** (2 ** j) - 1
    d = num // 2 ** (j + 2)
    ok = (num == 2 ** (j + 2) * d) and (num % 2 ** (j + 3) != 0) and d % 2 == 1
    if not ok: bad += 1
    if j <= 6: print(f"  j={j}: d(j)={d}, v2(3^(2^j)-1)={v2(num)} (want {j+2}), d odd={d%2==1}")
print(f"  (C) exact valuation j+2 and d(j) odd unit: j=1..12 failures = {bad}")
print(f"  j=0: 3^1-1=2, 2^2=4 does not divide 2 -> d(0)=1/2 not an integer; v2=1 != 0+2")

print("== (C) quadratic lift d(j+1) = d(j) + 2^(j+1) d(j)^2 ==")
bad = 0
for j in range(1, 12):
    d1 = (3 ** (2 ** j) - 1) // 2 ** (j + 2)
    d2 = (3 ** (2 ** (j + 1)) - 1) // 2 ** (j + 3)
    if d2 != d1 + 2 ** (j + 1) * d1 * d1: bad += 1
print(f"  failures j=1..11: {bad}")

# 2-adic limit d = log(9)/8 = sum_{k>=1} (-1)^(k+1) 8^(k-1)/k  mod 2^64
M = 1 << 64
L = 0
for k in range(1, 70):
    e = v2(k)
    t = pow(8, k - 1, 1 << (64 + e)) >> e          # 8^(k-1)/2^e  (exact, e <= 3(k-1))
    t = t * pow(k >> e, -1, M) % M
    L = (L + t) if k % 2 == 1 else (L - t)
L %= M
dj = 1
seq = {1: 1}
for j in range(1, 66):
    dj = (dj + (1 << (j + 1)) * dj * dj) % M
    seq[j + 1] = dj
print(f"  d mod 2^16 = {L % (1<<16)},  d mod 2^32 = {L % (1<<32)},  d mod 2^64 = {L}")
print(f"  d(j) mod 2^16 for j=1..8: {[seq[j] % (1<<16) for j in range(1,9)]}")
print(f"  exact d(j) mod 2^64 for j=1..8 vs recurrence: {[(3**(2**j)-1)//2**(j+2) % M == seq[j] for j in range(1,9)]}")
bad = sum(1 for j in range(1, 64) if (seq[j] - L) % (1 << (j + 1)) != 0)
bad2 = sum(1 for j in range(1, 64) if (seq[j] - L) % (1 << (j + 2)) == 0)   # should ALL fail: valuation exactly j+1
print(f"  d(j) = d mod 2^(j+1): failures j=1..63 = {bad};  exactness (d(j)-d NOT div by 2^(j+2)), j=1..62 non-exact cases: "
      f"{sum(1 for j in range(1, 62) if (seq[j] - L) % (1 << (j + 2)) == 0)}")
print(f"  d(63) = d(64) = d mod 2^64 : {seq[63] == L == seq[64]}")
print("  stable values d mod 2^k (k=1..16), each equal to d(k-1) mod 2^k:", [L % (1 << k) for k in range(1, 17)])
print("  d(k-1) mod 2^k for k=1..16:                                     ", [seq[k - 1] % (1 << k) if k >= 2 else 1 for k in range(1, 17)])

# ---------------------------------------------------------------- (N)
print("\n== (N) v3(4^n - 1) = 1 + v3(n) ==")
bad = sum(1 for n in range(1, 5001) if v3(4 ** n - 1) != 1 + v3(n))
print(f"  n = 1..5000 failures: {bad}")
bad = 0; cnt = 0
for s in range(0, 5):
    for u in range(0, 31):
        num = 4 ** (3 ** s * u) - 1; den = 3 ** (s + 1)
        cnt += 1
        if num % den != 0: bad += 1
print(f"  Q_s(u) integral: s=0..4, u=0..30 -> {cnt} cases, failures {bad}")

print("== (N) 3-adic limit: Q_s(u) = u u* + 3^(s+1) R_s(u),  R_s(u) = (u u*)^2/2 mod 3^s ==")
bad1 = bad2 = cnt = 0
for s in range(1, 6):
    N = 2 * s + 2
    us = ai.ustar_mod(N)                      # reference implementation
    # cross-check reference against the limit definition c_{N-1} mod 3^N
    cNm1 = (4 ** (3 ** (N - 1)) - 1) // 3 ** N
    if cNm1 % 3 ** N != us: bad2 += 1000
    inv2 = pow(2, -1, 3 ** N)
    for u in range(1, 51):
        Q = (4 ** (3 ** s * u) - 1) // 3 ** (s + 1)
        uu = u * us % 3 ** N
        pred1 = (uu + 3 ** (s + 1) * (uu * uu % 3 ** N) * inv2) % 3 ** (2 * s + 1)
        pred0 = uu % 3 ** (s + 1)
        cnt += 1
        if Q % 3 ** (s + 1) != pred0: bad1 += 1
        if Q % 3 ** (2 * s + 1) != pred1: bad1 += 1
print(f"  s=1..5, u=1..50: {cnt} cases; failures of 'Q_s(u)=u u* mod 3^(s+1)' or '= u u* + 3^(s+1)(u u*)^2/2 mod 3^(2s+1)': {bad1}; reference-mismatch: {bad2}")
# show which term of the exponential is responsible for each successive valuation
s = 3; N = 3 * (s + 1) + 1; us = ai.ustar_mod(N); u = 7
Q = (4 ** (3 ** s * u) - 1) // 3 ** (s + 1); uu = u * us % 3 ** N; inv2 = pow(2, -1, 3 ** N)
t1 = uu % 3 ** N
t2 = (t1 + 3 ** (s + 1) * (uu * uu % 3 ** N) * inv2) % 3 ** N                    # + (uu)^2/2 * 3^(s+1)
t3 = (t2 + 3 ** (2 * s + 1) * pow(uu, 3, 3 ** N) * inv2) % 3 ** N               # + (uu)^3/6 * 3^(2(s+1))
print(f"  s=3,u=7: v3(Q-(u u*)) = {v3(Q - t1)}, v3(Q-[+k=2]) = {v3(Q - t2)}, v3(Q-[+k=3]) = {v3(Q - t3)}"
      f"  (predicted (s+1)(k-1)-v3(k!) for the first omitted term k: {s+1}, {2*(s+1)-1}, {3*(s+1)-1})")

# ---------------------------------------------------------------- (R)
print("\n== (R) Q_s(1+3m) = c_s + 3 * 4^(3^s) * Q_(s+1)(m) ==")
bad = cnt = 0
for s in range(0, 7):
    cs = (4 ** (3 ** s) - 1) // 3 ** (s + 1)
    p = pow(4, 3 ** s)
    for m in range(0, 51):
        lhs = (4 ** (3 ** s * (1 + 3 * m)) - 1) // 3 ** (s + 1)
        rhs = cs + 3 * p * ((4 ** (3 ** (s + 1) * m) - 1) // 3 ** (s + 2))
        cnt += 1
        if lhs != rhs: bad += 1
print(f"  s=0..6, m=0..50: {cnt} cases, failures {bad}")
bad = cnt = 0
for s in range(0, 5):
    cs = (4 ** (3 ** s) - 1) // 3 ** (s + 1); p = pow(4, 3 ** s)
    for k in range(1, 4):
        for m in range(0, 21):
            lhs = (4 ** (3 ** s * (1 + 3 ** k * m)) - 1) // 3 ** (s + 1)
            rhs = cs + 3 ** k * p * ((4 ** (3 ** (s + k) * m) - 1) // 3 ** (s + k + 1))
            cnt += 1
            if lhs != rhs: bad += 1
print(f"  generalised Q_s(1+3^k m) = c_s + 3^k 4^(3^s) Q_(s+k)(m): s=0..4,k=1..3,m=0..20 -> {cnt} cases, failures {bad}")
# c_s == u* mod 3^(s+1)
bad = 0
for s in range(1, 7):
    cs = (4 ** (3 ** s) - 1) // 3 ** (s + 1)
    if cs % 3 ** (s + 1) != ai.ustar_mod(s + 1) % 3 ** (s + 1): bad += 1
print(f"  c_s = u* mod 3^(s+1), s=1..6: failures {bad};  c_1..c_4 = {[(4**(3**s)-1)//3**(s+1) for s in range(1,5)]}")

# binary digits of the 2-adic unit d = log(3)/4, LSB first
b = [(L >> i) & 1 for i in range(32)]
print("\n== d = log(3)/4 = log(9)/8 in Z_2 ==")
print("  d mod 2^16 =", L % (1 << 16), "=", format(L % (1 << 16), '016b'), "(MSB first); LSB-first digits 0..15:", b[:16])
print("  LSB-first digits 16..31:", b[16:])
print("  check: sum d_i 2^i mod 2^32 =", sum(b[i] << i for i in range(32)) % (1 << 32), "== d mod 2^32:", L % (1 << 32))
