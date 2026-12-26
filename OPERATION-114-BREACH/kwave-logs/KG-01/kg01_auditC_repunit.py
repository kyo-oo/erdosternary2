#!/usr/bin/env python3
# =============================================================================
# KG-01 ADVERSARIAL AUDIT — Script C: REPUNIT CONJUGACY (KE-04 T4) + u*-LENS under attack.
# (a) v=0..1000 BOTH directions, exact big ints (digit identity, quiet iff quiet,
#     first2 shift); carry analysis re-derived and stress-tested at the span edges;
# (b) u* independently RE-DERIVED (log/exp series, NOT the brief's constant);
#     t(v) = v*u* mod 3^(1+2v3(v)) verified v=1..300 AND sharpened to EXACT valuation;
#     retreat law KA-09-G re-derived (t(4+3^t k) = 85 mod 3^t) + first2 receipt.
# =============================================================================
import sys, time
def log(s): print(s, flush=True)
T0 = time.time()
P3 = [3**k for k in range(80)]
ALL_OK = True
def check(name, ok, detail=""):
    global ALL_OK
    tag = "OK" if ok else "***FAIL***"
    log("  [" + tag + "] " + name + (("   " + str(detail)) if detail else ""))
    if not ok: ALL_OK = False

def tern(x):                      # little-endian digit list
    ds = []
    while x: ds.append(x % 3); x //= 3
    return ds
def first2_int(x):
    i = 0
    while x:
        if x % 3 == 2: return i
        x //= 3; i += 1
    return -1
def quiet_int(x): return first2_int(x) == -1
def v3(n):
    c = 0
    while n and n % 3 == 0: n //= 3; c += 1
    return c

log("="*100)
log("KG-01 AUDIT C — REPUNIT CONJUGACY 4^v = 3R_v + 1  (R_v = (4^v-1)/3) + u*-LENS")
log("="*100)

# ---- [C1] exact conjugacy, v = 0..1000, ALL digits, both directions ----
n1 = 0; ok1 = True; okq = True; okf = True; qexc = []
for v in range(0, 1001):
    X = 4**v; R = (X - 1) // 3
    if 3*R + 1 != X: ok1 = False
    DX = tern(X); DR = tern(R)
    # digit identity d_j(4^v) = d_(j-1)(R_v) for all j>=1 (pad R with zeros)
    for j in range(1, len(DX) + 5):
        lhs = DX[j] if j < len(DX) else 0
        rhs = DR[j-1] if j-1 < len(DR) else 0
        n1 += 1
        if lhs != rhs: ok1 = False; log(f"    digit-identity FAIL v={v} j={j}"); break
    # both directions of quietness
    if quiet_int(X) != quiet_int(R): okq = False
    # first2 shift: first2(4^v) = 1 + first2(R_v) (R=0 -> both "never")
    fx = first2_int(X); fr = first2_int(R)
    if fr == -1:
        if fx != -1: okf = False
    else:
        if fx != fr + 1: okf = False
    if quiet_int(X): qexc.append(v)
check(f"C1: 4^v = 3R_v+1 AND d_j(4^v) = d_(j-1)(R_v) at EVERY digit j>=1 (incl. 4 positions past "
      f"span), v=0..1000 ({n1} digit checks, exact big ints)", ok1)
check("C1b: quiet(4^v) <=> quiet(R_v), BOTH directions, v=0..1000 (1001 pairs)", okq)
check("C1c: first2(4^v) = 1 + first2(R_v) (with the =-1 convention at R_v=0), v=0..1000", okf)
check(f"C1d: quiet(4^v) exactly for v in {qexc} (ladder {0,1,4} extended 30->1000)", qexc == [0, 1, 4])

# ---- [C2] u* RE-DERIVED independently: TWO methods, no brief constant used ----
N = 22
MODN = 3**N
def split3(k):                     # k = 3^a * m, 3 coprime to m
    a = 0
    while k % 3 == 0: k //= 3; a += 1
    return a, k
def log3_of_4():                  # log(1+3) = sum_{k>=1} (-1)^(k+1) 3^k / k  (3-adically)
    L = 0
    for k in range(1, 100):
        a, m = split3(k)
        val = k - a                                # v3(3^k/k) = k - v3(k) >= 1
        if val >= N: continue                       # not monotone in k -> no break
        sgn = 1 if (k % 2 == 1) else -1
        L = (L + sgn * P3[val] * pow(m, -1, MODN)) % MODN
    return L
def exp3(x, Nloc):                 # sum x^k / k!  mod 3^Nloc  (x divisible by 3)
    M = 3**Nloc; E = 0
    s = v3(x)
    y = x // P3[s]
    fact = 1
    for k in range(0, 70):
        if k >= 1: fact *= k
        af = v3(fact) if fact else 0
        mf = fact // P3[af]
        val = k*s - af                     # v3(x^k / k!) ; >= 0 for s>=1
        if val >= Nloc:
            if k >= 2*(Nloc+2): break       # val(k) >= k/2 -> all later terms also 0 mod 3^Nloc
            continue
        term = 1 if k == 0 else (P3[val] * pow(y, k, M) * pow(mf, -1, M)) % M
        E = (E + term) % M
    return E
L = log3_of_4()
log(f"[C2] log_3(4) mod 3^{N} = {L} (method 1: log series)")
check("C2a: log_3(4) from the series is divisible by 3 (log(4) = 3u*)", L % 3 == 0)
ustar = L // 3
# method 2: greedy digit-by-digit solve of exp(3y) == 4 mod 3^(level+2)
u2 = 0
for lev in range(0, 21):
    for d in (0, 1, 2):
        cand = u2 + d*P3[lev]
        if exp3(3*cand, lev+3) % P3[lev+2] == 4 % P3[lev+2]:
            u2 = cand; break
u2 = u2 % P3[21]
log(f"[C2] u* by method 2 (greedy exp solve, mod 3^21) = {u2}")
check("C2c: TWO independent u* derivations agree mod 3^20 (log-series / greedy exp-solve)",
      ustar % P3[20] == u2 % P3[20])
check(f"C2: INDEPENDENT u* = log_3(4)/3 mod 3^20 == 235352482 (brief's banked value)",
      ustar % P3[20] == 235352482, f"computed u* mod 3^20 = {ustar % P3[20]}")
# exp check: sum (3u*)^k/k! == 4 mod 3^20 (log/exp inverse receipt on the FINAL u*)
E = exp3(3*ustar % (3**N), N)
check("C2d: exp_3(3u*) == 4 mod 3^20 (log/exp inverse receipt)", E % P3[20] == 4)
check("C2e: u* is a 3-adic UNIT (u* mod 3 != 0)", ustar % 3 != 0, f"u* mod 3 = {ustar % 3}")

# ---- [C3] the u*-lens: t(v) == v*u* mod 3^(1+2*v3(v)), v=1..300, + depth law ----
MODW = P3[14]
n3 = 0; ok3 = True
for v in range(1, 301):
    t = (4**v - 1) // 3
    s = v3(v)
    mod = P3[1 + 2*s]
    diff = (t - v*ustar) % MODW
    n3 += 1
    if diff % mod != 0: ok3 = False; log(f"    lens FAIL v={v}")
check(f"C3: t(v) == v*u* mod 3^(1+2v3(v)) for ALL v=1..300 ({n3} checks; includes v div by "
      f"3,9,27,81,243)", ok3)
# depth law (corrected after firing the naive 'exact depth 1+2s' at the data):
#  term k of (exp(3vu*)-1)/3 has v3 = (k-1) + k*s - v3(k!): k=2 -> 1+2s, k=3 -> 1+3s.
#  s>=1: unique minimal term k=2 -> depth EXACTLY 1+2s. s=0: k=2 and k=3 BOTH at depth 1;
#  their sum = (3/2)(vu*)^2(1+vu*) cancels mod 3 when v == 2 mod 3 (u* == 1 mod 3).
okd1 = True; okd2 = True; okd3 = True; deep_cases = []
for v in range(1, 301):
    t = (4**v - 1) // 3
    s = v3(v); diff = (t - v*ustar) % MODW
    dv = v3(diff) if diff else 99
    if s >= 1 and dv != 1 + 2*s: okd1 = False
    if s == 0 and v % 3 == 1 and dv != 1: okd2 = False
    if s == 0 and v % 3 == 2:
        if dv < 2: okd3 = False
        pred = 1 + v3((1 + v*ustar) % MODW)
        deep_cases.append((v, dv, pred))
check("C3b-CORRECTED: depth law: v3(t(v)-v*u*) == 1+2s EXACTLY for all v<=300 with s=v3(v)>=1 "
      "(unique minimal term k=2)", okd1)
check("C3c: s=0, v==1 mod 3: depth EXACTLY 1 (no cancellation: 1+vu* == 2 mod 3)", okd2)
okd3b = all(d >= 2 for (_, d, _) in deep_cases)
check("C3d: s=0, v==2 mod 3: depth >= 2 (k=2/k=3 cancellation: 1+vu* == 0 mod 3) — "
      "KE-04's congruence still holds (depth >= 1+2s = 1); the depth is NOT always exact", okd3 and okd3b,
      f"first: {deep_cases[:6]}")
okd3c = all(d == p or d > p for (_, d, p) in deep_cases)
match3 = sum(1 for (_, d, p) in deep_cases if d == p)
log(f"  [info] C3e probe (NOT a KE-04 claim): naive cancellation formula depth == 1 + v3(1+v*u*): "
      f"{match3}/{len(deep_cases)} exact; higher exp-terms interfere both ways "
      f"(mismatches: {[x for x in deep_cases if x[1] != x[2]][:5]})")

# ---- [C4] the retreat law re-derived through the lens: t(4+3^t k) == 85 mod 3^t ----
ok4 = True; n4 = 0
for t in range(1, 9):
    for k in range(0, 41):
        v = 4 + P3[t]*k
        tv = (pow(4, v, P3[t+2]) - 1) // 3    # t(v) mod 3^(t+2)... use exact big int instead
        tv_exact = (4**v - 1) // 3
        n4 += 1
        if (tv_exact - 85) % P3[t] != 0: ok4 = False
check(f"C4: t(4+3^t*k) == 85 mod 3^t for t=1..8, k=0..40 ({n4} checks; exact big ints)", ok4)
# first2 receipt: first2(4^(4+3^t k)) >= t+1
ok4b = True; n4b = 0
for t in range(1, 7):
    for k in range(0, 41):
        v = 4 + P3[t]*k
        y = pow(4, v, P3[70]); i = 0; f = -1
        while i < 70:
            if y % 3 == 2: f = i; break
            y //= 3; i += 1
        n4b += 1
        if f != -1 and f < t+1: ok4b = False   # f==-1: 4^v fully quiet (only v=4) -> vacuous pass
check(f"C4b: first2(4^(4+3^t*k)) >= t+1 for t=1..6, k=0..40 ({n4b} checks) [KA-09-G receipt]", ok4b)

# ---- [C5] span-edge stress of the conjugacy: 4^v vs R_v spans; d_0 receipt ----
ok5 = True
for v in [0, 1, 2, 3, 4, 5, 8, 13, 40, 100, 243, 500, 999, 1000]:
    X = 4**v; R = (X-1)//3
    DX = tern(X); DR = tern(R)
    # span(4^v) = span(3R+1): the top digit of 4^v is d_(len(DX)-1); digits of 4^v beyond
    # R_v's shift are 0; the identity must hold to the very top with zero padding.
    if len(DX) not in (len(DR)+1, len(DR)): ok5 = False   # shift by one trit (or equal at 0)
check("C5: span edge: span(4^v) in {span(R_v), span(R_v)+1} at boundary exponents "
      "(0,1,4,13,243,1000,...): conjugacy never clips at the top", ok5)

log(f"[C] elapsed {time.time()-T0:.1f}s   AUDIT-C ALL_OK: {ALL_OK}")
sys.exit(0 if ALL_OK else 1)
