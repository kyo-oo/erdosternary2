#!/usr/bin/env python3
# KF-08 Task 3 — THE RETREAT-LAW CONNECTION: t(v) = R_v = (4^v-1)/3 vs v*u*.
# DERIVATION (full, in report §3): 4^v = exp_3(v log_3 4) = exp_3(3 v u*) with
# u* = log_3(4)/3 (3-adic unit, u* = 1 mod 3). Hence EXACTLY (exp/log inverse on
# 1+3Z_3 <-> 3Z_3):
#     R_v = (exp_3(3 v u*) - 1)/3 = sum_{k>=1} (3 v u*)^k / (3 k!)
#         = v*u* + (3/2) v^2 u*^2 + (3/2) v^3 u*^3 + (9/8) v^4 u*^4 + ...
# term k has 3-valuation (k-1) + k*v3(v) >= 1 + 2 v3(v) for k >= 2, so
#     *** R_v = v*u*  (mod 3^(1+2 v3(v))) ***    [THE RETREAT CONGRUENCE]
# EXACT DEPTH: m(v) := v3(R_v - v*u*). Analysis of the k=2 vs k=3 terms:
#   s = v3(v) >= 1: only k=2 sits at valuation 1+2s, coefficient (v/3^s)^2 u*^2/2
#     =/= 0 mod 3  => eps := m(v) - 1 - 2s = 0.
#   s = 0: k=2 and k=3 both sit at valuation 1: defect/3 = (v^2 u*^2/2)(1 + v u*)
#     mod 3, and u* = 1 mod 3 => defect/3 = 2 v^2 (1+v) mod 3 => eps > 0 IFF
#     v == 2 (mod 3) — THE DEAD FACE (Theorem 1's face) IS EXACTLY WHERE THE
#     u*-LINEARIZATION IS ONE TRIT STRONGER.
# Verifications: u* by two independent methods + banked cross-check; the
# congruence and exact depths v=1..500; the full series identity R_v = v*u* + S(v)
# mod 3^60 with S(v) = sum_{k>=2}(3vu*)^k/(3k!) (verifies the whole expansion).
from collections import Counter
import sys

N = 60  # working precision in trits

def v3(n):
    v = 0
    while n and n % 3 == 0:
        v += 1; n //= 3
    return v

def s3(k):  # ternary digit sum
    s = 0
    while k:
        s += k % 3; k //= 3
    return s

def v3_factorial(k):
    return (k - s3(k)) // 2

# ---- u* method 1: log series u* = sum_{k>=1} (-1)^(k+1) 3^(k-1)/k (own code) ----
def ustar(N):
    m = 3**N
    s = 0
    for k in range(1, 2 * N + 20):
        a = v3(k)
        e = k - 1 - a                    # v3(3^(k-1)/k)
        if e >= N:
            continue
        odd = k // 3**a
        t = pow(3, e, m) * pow(odd, -1, m) % m
        s = (s + (t if k % 2 == 1 else m - t)) % m
    return s

# ---- u* method 2: exp check exp_3(3u*) == 4 (own code) ----
def exp3_mod(z, M):
    m = 3**M
    assert z % 3 == 0
    s = 1 % m
    for k in range(1, 2 * M + 12):
        vd = v3_factorial(k)             # v3(k!)
        vz = k * v3(z)                   # v3(z^k)
        if vz - vd >= M:                 # term vanishes mod 3^M
            continue
        assert vz >= vd                  # 3-adically integral term
        odd = 1
        f = 1
        for i in range(2, k + 1):
            f *= i
        odd = f // 3**vd                 # odd part of k!
        num = pow(z, k, 3**(M + vd))     # z^k mod 3^(M+vd)
        assert num % 3**vd == 0
        t = (num // 3**vd) * pow(odd, -1, m) % m
        s = (s + t) % m
    return s

u = ustar(N)
assert u % 3 == 1
print(f"[u*-m1] u* mod 3^{N} by own log series; u* mod 3 = 1 (unit): OK")
chk = exp3_mod(3 * u, 40)
assert chk == 4 % 3**40, "exp_3(3u*) != 4"
print("[u*-m2] exp_3(3 u*) = 4 mod 3^40 (own exp series, per-term exact division): OK")
BANKED = 235352482
assert u % 3**20 == BANKED, "banked u* mod 3^20 mismatch"
sys.path.insert(0, "/home/z/erdos-clone/OPERATION-114-BREACH/TOOLS")
from ustar3adic import ustar_int
assert ustar_int(N) == u, "tool ustar mismatch"
print(f"[u*-m3] banked u* mod 3^20 = 235352482 reproduced; TOOLS/ustar3adic.py agrees to 3^{N}: OK")

# ---- S(v) = sum_{k>=2} (3 v u*)^k / (3 k!)  mod 3^N ----
def S_series(v, N):
    m = 3**N
    z = 3 * v * u
    vz = v3(z)                            # = 1 + v3(v)
    total = 0
    f = 1
    for k in range(2, 2 * N + 14):
        f *= k                            # f = k! (accumulate ALWAYS, skips included)
        vd = 1 + v3_factorial(k)          # v3(3*k!)
        if k * vz - vd >= N:              # term valuation >= N: vanishes
            continue
        odd = (3 * f) // 3**vd            # odd part of 3*k!
        num = pow(z, k, 3**(N + vd))
        assert num % 3**vd == 0
        total = (total + (num // 3**vd) * pow(odd, -1, m)) % m
    return total

def Rv_mod(v, N):
    return ((pow(4, v, 3**(N + 1)) - 1) // 3) % 3**N

law_cnt = ser_cnt = 0
eps_dead = eps_live = 0
mvals = {}
for v in range(1, 501):
    s = v3(v)
    law = 1 + 2 * s
    D = (Rv_mod(v, N) - (v * u % 3**N)) % 3**N
    m = v3(D) if D else N
    assert m >= law, f"retreat law FAIL v={v}: m={m} < {law}"
    law_cnt += 1
    mvals[v] = m
    eps = m - law
    if v % 3 == 2:
        assert eps >= 1, f"dead-face deepening FAIL v={v}"
        eps_dead += 1
    else:
        assert eps == 0, f"eps != 0 on live/3-divisible face v={v}: eps={eps}"
        eps_live += 1
    if v <= 200:
        assert (v * u + S_series(v, N)) % 3**N == Rv_mod(v, N), f"series identity fail v={v}"
        ser_cnt += 1
print(f"[L1] retreat congruence R_v = v*u* (mod 3^(1+2 v3(v))): {law_cnt}/500 PASS (v=1..500)")
print(f"[L2] exact depth law: eps(v) = m(v) - 1 - 2v3(v): = 0 for ALL v = 0,1 (mod 3) "
      f"({eps_live} v's); >= 1 for ALL v = 2 (mod 3) ({eps_dead} v's): PASS")
print(f"[L3] full series identity R_v = v*u* + sum_(k>=2)(3vu*)^k/(3k!) mod 3^{N}: "
      f"{ser_cnt}/200 PASS (v <= 200)")
dead = [v for v in range(1, 201) if v % 3 == 2]
print("[L4] eps distribution on dead face v<=200:",
      dict(Counter(mvals[v] - 1 - 2 * v3(v) for v in dead)))
print("[L5] spot (v: m(v), 1+2v3(v)):",
      ", ".join(f"{v}:{mvals[v]},{1+2*v3(v)}" for v in
                (1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 18, 27, 54, 81, 108, 162, 243, 486)))
print("KF08_USTAR: ALL_OK")
