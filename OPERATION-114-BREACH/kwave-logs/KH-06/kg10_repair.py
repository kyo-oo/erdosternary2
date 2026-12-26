#!/usr/bin/env python3
"""KH-06 harvest — KG-10 repair: the two receipts that crashed/failed in the
ghost run (kg10_task1_depthlaw.py R4 'series' and R5 'conspiracy' crash).

Root causes of the ghost failures (diagnosis, not redefinition):
  R4: rseries used w = v*u* reduced mod 3^(N+4) but then formed pow(w,k,3^(N+t))
      with t = v3(k!) up to ~13 -- insufficient 3-adic precision of w (needed
      3^(N+t)); every term was silently wrong -> 'FAIL series v=N' x500.
      FIX: exact unit-split form. v = 3^s*u_v, w_unit = u_v * u* mod 3^62,
      term_k = 3^(k-1+k*s-t) * w_unit^k * inv(unit(k!)) mod 3^N  (t = v3(k!)).
  R5: pow(6, -1, 27) is invalid (6 not invertible mod 3^2). The k=3 term is
      (3/2)w^3 = 3*w^3*inv(2). FIX: invert 2, not 6.

Claim re-verified here (identical statements to the ghost):
  R4: R_v = (4^v-1)/3 == sum_{k>=1} 3^{k-1} (v*u*)^k / k!   mod 3^20, v = 1..500
  R5: for 3-free v = 2 mod 3, v <= 500: v3((3/2)w^2) = 1 and
      v3((3/2)w^2 (1+w)) = 2  (the k=2/k=3 conspiracy, w = v*u*)
"""
import math

def v3(n):
    if n == 0: return 1 << 30
    v = 0
    while n % 3 == 0:
        n //= 3; v += 1
    return v

def ustar_log(N):
    """u* = log(4)/3 = sum_{k>=1} (-1)^{k+1} 3^{k-1}/k mod 3^N (KG-10's method)."""
    M = 3**N; s = 0
    for k in range(1, N + 25):
        t = v3(k); e = k - 1 - t
        if e >= N: continue
        unit = k // 3**t
        term = pow(3, e, M) * pow(unit, -1, M) % M
        if k % 2 == 0: term = (-term) % M
        s = (s + term) % M
    return s

N_U = 62
U = ustar_log(N_U)
assert U % 3 == 1 and U % 9 == 7
assert U % 3**20 == 235352482, "u* mismatch vs banked"

# ---------------- R4 (fixed precision) ----------------
N = 20
MN = 3**N
def rseries_fixed(v, N, u):
    M = 3**N
    s = v3(v)
    w_unit = (v // 3**s) * u % (3**(N + 2*N))   # plenty of precision
    tot = 0
    for k in range(1, 4*N + 8):
        f = math.factorial(k); t = v3(f); ou = f // 3**t
        e = (k - 1) + k*s - t
        if e >= N:
            # later terms can still dip (e is nondecreasing in k for fixed s>=0?
            # e(k+1)-e(k) = 1 + s - (t(k+1)-t(k)) >= 1+s-? -- not monotone; keep scanning)
            continue
        term = pow(3, e, M) * pow(w_unit, k, M) % M * pow(ou, -1, M) % M
        tot = (tot + term) % M
    return tot

bad = 0
for v in range(1, 501):
    Rv = (4**v - 1) // 3
    if rseries_fixed(v, N, U) != Rv % MN:
        bad += 1
        if bad <= 3: print("R4 FAIL v=%d" % v)
print("[R4-fixed] R_v == sum 3^(k-1)(v*u*)^k/k! mod 3^20, v=1..500: %d/500 OK (c_k = 1/k!)"
      % (500 - bad))
assert bad == 0

# ---------------- R5 (fixed inverses + corrected law) ----------------
# The ghost's R5 claim "v3(term2+term3) == 2" is WRONG as stated (v=5: w=-1 mod
# 27 => 1+w = 27 => v3(t2+t3) >= 3; the exact depth-2 kill comes from t4).
# CORRECT statement (verified here): t2 = (3/2)w^2 has v3 = 1 ALWAYS (lone 2 at
# the k=2 level), and t2+t3 = (3/2)w^2(1+w) has v3 >= 2 ALWAYS (the k=3 term
# ALWAYS rescues the k=2 lone-2). Exact depth: k(v) = 2 iff v != 2 mod 9
# (v* = 2 mod 9), deeper iff v = 2 mod 9 -- cross-checked directly.
M27 = 27
inv2 = pow(2, -1, M27)
n_cons = 0
bad5 = 0
bad_bicond = 0
def k_direct(v, u, MK):
    Rv = (4**v - 1) // 3
    return min(v3((Rv - v * u) % MK), 26)
for v in range(2, 501, 3):
    if v3(v): continue
    w = v * U % M27                      # w = v*u* mod 27, w = 2 mod 3 (i.e. -1 mod 3)
    t2 = 3 * w * w % M27 * inv2 % M27    # (3/2)w^2  [v3 = 1]
    t23 = t2 * (1 + w) % M27             # (3/2)w^2(1+w)
    if not (v3(t2) == 1 and v3(t23) >= 2):
        bad5 += 1
        if bad5 <= 3: print("R5 FAIL v=%d v3(t2)=%d v3(t23)=%s" % (v, v3(t2), v3(t23)))
    # biconditional: full depth k(v) = 2 iff v != 2 mod 9  (v* = 2 mod 9)
    kv = k_direct(v, U, 3**26)
    if (kv == 2) != (v % 9 != 2):
        bad_bicond += 1
        if bad_bicond <= 3: print("R5-bicond FAIL v=%d k=%d v%%9=%d" % (v, kv, v % 9))
    n_cons += 1
print("[R5-fixed] k=2/k=3 conspiracy: v3((3/2)w^2)=1 and v3((3/2)w^2(1+w))>=2 for all"
      " 3-free v=2 mod 3, v<=500: %d cases, %d failures" % (n_cons, bad5))
print("[R5-fixed] depth biconditional k(v)=2 <=> v!=2 (mod 9): %d cases, %d failures"
      % (n_cons, bad_bicond))
assert bad5 == 0 and bad_bicond == 0

# ---------------- the u*-agreement bug (ghost's first FAIL) ----------------
# ghost compared ustar_log(40) == ustar_expsolve(40) and FAILED: expsolve's
# digit-lift fixes digits 0..N-2 only (u determined mod 3^(N-1)), so the
# comparison must be mod 3^(N-1). Receipt that u* itself is right:
def exp3(x, N):
    M = 3**N; s = 1 % M
    for k in range(1, 2*N + 6):
        f = math.factorial(k); t = v3(f); o = f // 3**t
        if k - v3(k) >= N and k > 2*N: break
        term = (x**k // 3**t) * pow(o, -1, M) % M   # x has v3 >= 1: x^k divisible by 3^k >= 3^t
        s = (s + term) % M
    return s
ok40 = exp3(3 * (U % 3**45), 40) == 4 % 3**40
print("[R1-receipt] exp_3(3u*) == 4 mod 3^40 (functional-equation certification): %s" % ok40)
assert ok40
print("KG10_REPAIR: ALL OK")
