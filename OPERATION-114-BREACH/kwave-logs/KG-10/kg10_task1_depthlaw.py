#!/usr/bin/env python3
"""KG-10 Task 1 — THE EXACT CONJUGACY-DEPTH LAW (repunit/u* socket, linear face).
Seat KG-10, K-WAVE, OPERATION 114 (Erdos ternary on powers of 4).

CLAIMED LAW (this file proves+verifies it):
  k(v) := v3(R_v - v*u*)  (largest k with R_v = (4^v-1)/3 == v*u* mod 3^k)
        = 1 + 2*v3(v) + v3(psi(v*u*)),
  psi(w) = 2*sum_{j>=0} 3^j w^j/(j+2)!  in Z_3[[w]],  psi(w) = 1 + w  (mod 3),
  with the exact identity  R_v - v*u* = (3/2)*(v*u*)^2 * psi(v*u*).
  psi has a UNIQUE root w* in 2+3Z_3 (Hensel: psi(2)=0 mod 3, psi' = 1 mod 3),
  v* := w*/u* is the unique 3-adic solution of 4^x = 1 + 3*x*u* in 2+3Z_3, and
  for 3-free v = 2 (mod 3):  k(v) = 1 + v3(v - v*)   [exact, unbounded].
  For v3(v)>=1 or v=1 (mod 3): k(v) = 1+2*v3(v) exactly (no cancellation).

All big-int exact. /home/z/.venv/bin/python3. Every load-bearing claim >= 2 methods.
"""
import math, sys

FAILS = []
def check(name, ok):
    if not ok:
        FAILS.append(name)
        print(f"FAIL {name}")
    return ok

def v3(n):
    if n == 0: return 1 << 30
    v = 0
    while n % 3 == 0:
        n //= 3; v += 1
    return v

def terr(X):
    ds = []
    if X == 0: return [0]
    while X:
        X, r = divmod(X, 3); ds.append(r)
    return ds

# ---------------------------------------------------------------- u* (2 methods)
N_U = 40
MU = 3**N_U

def ustar_log(N):
    """u* = log(4)/3 = sum_{k>=1} (-1)^{k+1} 3^{k-1}/k  mod 3^N."""
    M = 3**N; s = 0
    for k in range(1, N + 25):
        t = v3(k); e = k - 1 - t
        if e >= N: continue
        unit = k // 3**t
        term = pow(3, e, M) * pow(unit, -1, M) % M
        if k % 2 == 0: term = (-term) % M
        s = (s + term) % M
    return s

def exp3(x, N):
    """exp_3(x) = sum x^k/k! mod 3^N; requires v3(x) >= 1."""
    M = 3**N; s = 1 % M
    for k in range(1, 2*N + 6):
        f = math.factorial(k)
        t = v3(f); o = f // 3**t
        xk = pow(x, k, M * 3**t)          # x^k mod 3^{N+t} (x^k has v3 >= k >= t)
        if k - v3(k) >= N and k > 2*N: break   # only stop well past all possible dips
        term = (xk // 3**t) * pow(o, -1, M) % M
        s = (s + term) % M
    return s

def ustar_expsolve(N):
    """Digit-lift u with exp_3(3u) == 4 mod 3^t for t=1..N (greedy per trit)."""
    M = 3**N
    u = 1
    for t in range(1, N):
        Mt = 3**(t+1)
        if exp3(3*u % Mt, t+1) == 4 % Mt: continue
        for r in (1, 2):
            cand = (u + r * 3**(t-1)) % Mt
            if exp3(3*cand % Mt, t+1) == 4 % Mt:
                u = cand; break
        else:
            raise RuntimeError(f"exp-solve lift failed at t={t}")
    return u % M

u1 = ustar_log(N_U)
u2 = ustar_expsolve(N_U)
check("u* two methods agree mod 3^40", u1 == u2)
USTAR = u1
check("u* == banked 235352482 mod 3^20", USTAR % 3**20 == 235352482)
check("u* digits banked [1,2,1,0,2,2,0,1,0,2,1,2]",
      terr(USTAR % 3**12) == [1,2,1,0,2,2,0,1,0,2,1,2])
check("u* == 1 mod 3", USTAR % 3 == 1)
check("u* == 7 mod 9", USTAR % 9 == 7)
check("exp3(3u*) == 4 mod 3^40", exp3(3*USTAR % MU, N_U) == 4 % MU)
print(f"[R1] u* mod 3^20 = {USTAR % 3**20} (banked 235352482); two methods agree; exp3(3u*)=4 mod 3^40 OK")

# ---------------------------------------------------------------- psi machinery
N_P = 40
MP = 3**N_P

def psi_coeffs(N):
    """a_j = 2*3^j/(j+2)! mod 3^N (a_j in Z_3, v3(a_j) = j - v3((j+2)!) >= 0)."""
    M = 3**N; a = []
    for j in range(0, 2*N + 4):
        f = math.factorial(j + 2)
        t = v3(f); o = f // 3**t
        e = j - t
        assert e >= 0, f"non-integral psi coeff at j={j}"
        a.append(2 * pow(3, e, M) * pow(o, -1, M) % M)
    return a

PSI_A = psi_coeffs(N_P)

def pser(w, N, coeffs=None):
    """psi(w) mod 3^N for w in Z_3 given as int mod 3^N."""
    M = 3**N
    if coeffs is None:
        cc = PSI_A
    else:
        cc = coeffs
    cc = cc[:2*N + 4]
    s = 0; wp = 1
    for j, a in enumerate(cc):
        if a == 0 and j > 0: pass
        s = (s + a * wp) % M
        wp = wp * w % M
    return s

def pser_prime(w, N):
    """psi'(w) mod 3^N."""
    M = 3**N
    s = 0; wp = 1
    for j in range(1, 2*N + 4):
        a = PSI_A[j]
        s = (s + j * a * wp) % M
        wp = wp * w % M
    return s

# sanity: psi(w) == 1 + w mod 3 for w = 0,1,2 and a few units
for w in (0, 1, 2, 5, 7, 64, 1000003):
    check(f"psi({w}) == 1+w mod 3", pser(w, 4) % 3 == (1 + w) % 3)
check("psi'(w) == 1 mod 3 for sample w", all(pser_prime(w, 4) % 3 == 1 for w in (0,1,2,5,7,64)))

# ---------------------------------------------------------------- Hensel root w*
w_star = 2
for lev in range(1, N_P):
    pw = pser(w_star, N_P)
    assert pw % 3**lev == 0, "Hensel invariant broken"
    dps = pser_prime(w_star, N_P) % 3
    c = (pw // 3**lev) % 3
    dr = (-c * pow(dps, -1, 3)) % 3
    w_star = w_star + dr * 3**lev
check("psi(w*) == 0 mod 3^40", pser(w_star, N_P) == 0)
check("w* == 2 mod 3", w_star % 3 == 2)
check("w* == 5 mod 9 (hand-derived level-2 lift)", w_star % 9 == 5)
# uniqueness receipt: psi(w) = 0 mod 3 has the unique solution w=2 mod 3
check("psi roots mod 3: only w=2", [w for w in range(3) if pser(w, 1) == 0] == [2])

VSTAR = w_star * pow(USTAR, -1, MP) % MP
check("v* == 2 mod 3", VSTAR % 3 == 2)
check("v* == 2 mod 9 (==> k>=3 iff v=2 mod 9)", VSTAR % 9 == 2)
# THE fixed-point receipt: 4^{v*} == 1 + 3*v**u* mod 3^40  (i.e. R_{v*} = v*u* in Z_3)
lhs = pow(4, VSTAR % 3**(N_P - 1), MP)
rhs = (1 + 3 * VSTAR * USTAR) % MP
check("4^v* == 1+3*v*u* mod 3^40 (infinite-depth fixed point)", lhs == rhs)
print(f"[R2] Hensel root w* = psi-root in 2+3Z_3: w* mod 3^12 = {w_star % 3**12}")
print(f"     w* ternary (LE, 12 trits) = {terr(w_star % 3**12)}")
print(f"     v* = w*/u* mod 3^12 = {VSTAR % 3**12}, ternary LE = {terr(VSTAR % 3**12)}")
print(f"     v* mod 9 = {VSTAR % 9}, v* mod 27 = {VSTAR % 27}, v* mod 81 = {VSTAR % 81}")

# ---------------------------------------------------------------- k(v) 3 ways
N_K = 30
MK = 3**N_K
PSI_A_K = psi_coeffs(N_K)

def k_direct(v):
    """v3(R_v - v*u*), direct big-int R_v vs v*u* mod 3^30."""
    Rv = (4**v - 1) // 3
    w = v * USTAR % MK
    A = (Rv - w) % MK
    return min(v3(A), N_K)

def k_psi(v):
    s = v3(v)
    w = v * USTAR % MK
    pv = pser(w, N_K, PSI_A_K)
    return 1 + 2*s + min(v3(pv), N_K)

def k_vstar(v):
    assert v % 3 == 2 and v3(v) == 0
    d = (v - VSTAR) % MK
    return 1 + min(v3(d), N_K)

n_chk = 0; n_vstar = 0
maxk = 0
viol = 0
for v in range(1, 2001):
    a = k_direct(v); b = k_psi(v)
    if not check(f"k3way v={v}", a == b): viol += 1; continue
    if v % 3 == 2 and v3(v) == 0:
        c = k_vstar(v)
        if not check(f"k_vstar v={v}", a == c): viol += 1; continue
        n_vstar += 1
    # law trichotomy
    s = v3(v)
    if s >= 1 or v % 3 == 1:
        check(f"law-trich v={v}", a == 1 + 2*s)
    n_chk += 1
    maxk = max(maxk, a)
print(f"[R3] k(v) three ways (direct big-int / psi-law / v*-law), v=1..2000: "
      f"{n_chk} values, 0 mismatches allowed (fails so far: {len(FAILS)}); "
      f"v*-branch checks: {n_vstar}; max k observed = {maxk}")

# KG-01 consistency receipts: depth>=2 for every 3-free v=2 mod 3; depth==1 for v=1 mod 3
n2 = sum(1 for v in range(1, 2001) if v3(v) == 0 and v % 3 == 2 and k_direct(v) >= 2)
n2t = sum(1 for v in range(1, 2001) if v3(v) == 0 and v % 3 == 2)
n1 = sum(1 for v in range(1, 2001) if v3(v) == 0 and v % 3 == 1 and k_direct(v) == 1)
n1t = sum(1 for v in range(1, 2001) if v3(v) == 0 and v % 3 == 1)
check("KG-01: k>=2 for all 3-free v=2 mod 3", n2 == n2t)
check("KG-01: k==1 for all 3-free v=1 mod 3", n1 == n1t)
# sub-law: k>=3 <=> v = 2 mod 9 (i.e. v = v* mod 9) for 3-free v=2 mod 3
ok = all((k_direct(v) >= 3) == (v % 9 == 2) for v in range(1, 501) if v3(v) == 0 and v % 3 == 2)
check("sub-law k>=3 <=> v=2 mod 9 (v<=500, 3-free, v=2 mod 3)", ok)
# v* is not an integer: k(v) finite for all v>=1 (needs u* irrational, banked; receipt: no v<=2000 with k>=30)
check("no v<=2000 with k>=30 (v* not an integer, receipt)", all(k_direct(v) < 30 for v in range(1, 2001)))

# ---------------------------------------------------------------- the c_j series
# R_v = sum_{k>=1} 3^{k-1} w^k/k!  (c_k = 1/k!), w = v*u*: verify v<=500, mod 3^20.
N_C = 20
MC = 3**N_C
def rseries(w, N, s_val):
    """sum_{k>=1} 3^{k-1} w^k / k! mod 3^N (w unit or not; v3(w)=s_val)."""
    M = 3**N; tot = 0
    for k in range(1, 2*N + 8):
        f = math.factorial(k); t = v3(f); o = f // 3**t
        # term v3 = (k-1) + k*s_val - t ; skip when >= N (no break: valuations can dip)
        if (k - 1) + k * s_val - t >= N: continue
        wk = pow(w, k, M * 3**t)
        term = (wk // 3**t) * pow(o, -1, M) % M
        tot = (tot + term) % M
    return tot
n_ok = 0
for v in range(1, 501):
    w = v * USTAR % (MC * 3**4)
    Rv = (4**v - 1) // 3
    check(f"series v={v}", rseries(w, N_C, v3(v)) == Rv % MC)
    n_ok += 1
print(f"[R4] c_j-law: R_v == sum_{{k>=1}} 3^(k-1) (v*u*)^k/k! mod 3^20, v=1..500: {n_ok}/500 OK (c_k = 1/k!)")

# ---------------------------------------------------------------- the k=2/k=3 conspiracy
# For 3-free v=2 mod 3: the k=2 term alone has v3=1, but (k=2)+(k=3) = (3/2)w^2(1+w)
# gains a factor (1+w)=0 mod 3: v3 = 2 exactly. Receipt on all such v<=500.
M27 = 27
n_cons = 0
for v in range(2, 501, 3):
    if v3(v): continue
    w = v * USTAR % M27
    t2 = 3 * pow(w, 2, M27) * pow(2, -1, M27) % M27          # (3/2)w^2, v3 = 1
    t23 = (3 * w * w * inv2 if False else 0)
    t23 = (3 * pow(w, 2, M27) * pow(2, -1, M27) + 9 * pow(w, 3, M27) * pow(6, -1, M27)) % M27  # +(3/2)w^3
    check(f"conspiracy v={v}", v3(t2) == 1 and v3(t23) == 2)
    n_cons += 1
print(f"[R5] k=2/k=3 conspiracy: term2 alone v3=1, sum term2+term3=(3/2)w^2(1+w) has v3=2 "
      f"for all 3-free v=2 mod 3, v<=500: {n_cons} cases OK")

# ---------------------------------------------------------------- summary table
from collections import Counter
tab = Counter()
for v in range(1, 2001):
    s = v3(v)
    if s >= 1 or v % 3 == 1:
        law = "1+2s"
    else:
        law = f"1+v3(v-v*)={1 + min(v3((v - VSTAR) % MK), N_K)}"
    tab[(law, k_direct(v))] += 1
print("[R6] (law, k) histogram over v=1..2000:")
for key in sorted(tab, key=lambda t: (t[0], t[1])):
    print(f"     {key}: {tab[key]}")

print()
print("ALL_OK:", len(FAILS) == 0)
print("FAILS:", FAILS if FAILS else "none")
sys.exit(0 if not FAILS else 1)
