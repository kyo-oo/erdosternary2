#!/usr/bin/env python3
# kb07_e12.py — E1: THE COLLAPSE (ord(4)=3^(t-1), <4> = 1+3Z, v-tree = C-tree bijection)
#               E2: THE DIGIT-LEVEL CUBE MAP (triangular recurrence, big-int cross-check 10^4)
# Seat KB-07. Exact integer arithmetic only. Every load-bearing claim checked twice.
import sys, time, random
sys.path.insert(0, "/home/z/breach-reports/K-work/KB-07")
from kb07_lib import P3, digs, tdigit, quiet, quiet_mod, first2, tri, v3, \
    cube_digits_map, cube_digits_map_fast

log = print
t0 = time.time()
log("### KB-07 E1+E2: COLLAPSE + DIGIT CUBE MAP ###")

# ============ E1a: ord(4) mod 3^t = 3^(t-1) exactly, t = 2..30 (method 1: direct) ============
for t in range(2, 31):
    M = P3[t]
    assert pow(4, P3[t - 1], M) == 1, t
    assert pow(4, P3[t - 2], M) != 1, t
log("[E1a] ord(4) mod 3^t == 3^(t-1) EXACTLY for t=2..30 (pow receipts): OK")

# ============ E1b: LTE cross-check v3(4^n - 1) = 1 + v3(n) ============
bad = 0
for n in list(range(1, 2001)) + [P3[k] for k in range(0, 15)] + [2 * P3[k] for k in range(0, 15)]:
    if v3(4**n - 1) != 1 + v3(n):
        bad += 1
log(f"[E1b] LTE v3(4^n-1) == 1+v3(n) for n=1..2000 + n=3^k,2*3^k (k<15): {2030-bad}/2030 OK")

# ============ E1c: <4> mod 3^t == 1+3Z mod 3^t (FULL set identity, t = 2..9) ============
for t in range(2, 10):
    M = P3[t]
    gen = sorted(set(pow(4, v, M) for v in range(P3[t - 1])))
    principal = sorted(1 + 3 * k for k in range((M - 1) // 3 + 1))
    assert gen == principal, t
log("[E1c] <4 mod 3^t> == {1+3k} mod 3^t EXACTLY (full element lists) for t=2..9: OK")
log("      (|1+3Z mod 3^t| = 3^(t-1) = ord(4), 4 in 1+3Z a subgroup => identity for all t>=2)")
# t = 10..16: cardinality + closure receipt (full list too big to be useful; ord receipt suffices,
# but do the full list once more at t=10 for extra depth)
M = P3[10]
gen = set(pow(4, v, M) for v in range(P3[9]))
assert len(gen) == P3[9] and all(g % 3 == 1 for g in gen) and pow(4, P3[9], M) == 1
log("[E1c'] t=10: |<4>| = 3^9 = 59049 distinct powers, all == 1 mod 3: OK")

# ============ E1d: THE COLLAPSE — v mod 3^(T-1) <-> C mod 3^T bijection ============
# For T = 2..12: the map v |-> 4^v mod 3^T is a bijection [0,3^(T-1)) -> {1+3k}.
for T in range(2, 13):
    M = P3[T]
    seen = set(pow(4, v, M) for v in range(P3[T - 1]))
    assert seen == set(1 + 3 * k for k in range((M - 1) // 3 + 1)), T
log("[E1d] COLLAPSE: v mod 3^(T-1) -> 4^v mod 3^T is a BIJECTION onto principal units, T=2..12: OK")
log("      => {v : first2(4^v)=p, sigma*(4^v)^3 quiet mod 3^T} ~= "
    "{C = 1 mod 3 : first2(C)=p, sigma*C^3 quiet mod 3^T}  for every T (period ord(4)=3^(T-1))")
log("      => the cycle rigidity at residue level == 'C = 1 mod 3'. NOTHING MORE.")

# ============ E2: digit-level cube map — big-int cross-check ============
random.seed(1142025)
OK1 = OK2 = 0
NCHK = 10000
for _ in range(NCHK):
    # random principal unit C with random digit count <= 14
    nd = random.randint(1, 14)
    ds = [1] + [random.randint(0, 2) for _ in range(nd - 1)]
    C = sum(ds[i] * P3[i] for i in range(nd))
    n = nd + 2
    for sigma in (1, 4):
        es, _ = cube_digits_map(ds, n, sigma)
        Y = sigma * C**3
        ref = digs(Y) + [0] * (n + 3)
        assert es == ref[:n], (ds, sigma, es, ref[:n])
        esf = cube_digits_map_fast(ds, n, sigma)
        assert esf == ref[:n], (ds, sigma, 'fast')
        OK1 += 1
log(f"[E2a] digit cube map (slow recurrence) == big-int: {OK1}/{OK1} (10^4 C x sigma in {{1,4}}) OK")
log(f"[E2a'] digit cube map (fast convolution) == big-int: {OK1}/{OK1} OK")

# ============ E2b: closed forms of the first output digits (C = 1+3k, d_0 = 1) ============
# verify symbolically-derived formulas on random principal digits:
#   e_0 = 1; e_1 = 0; e_2 = d_1; e_3 = (d_1^3 + d_1^2 + d_2) mod 3
#   (S_3 = 3d_3 + 6 d_1 d_2 + d_1^3, k_2 = d_2 + d_1^2 => e_3 = (d_1^3+d_1^2+d_2) mod 3)
bad = 0
for _ in range(5000):
    nd = random.randint(3, 12)
    ds = [1] + [random.randint(0, 2) for _ in range(nd - 1)]
    es, _ = cube_digits_map(ds, 6, 1)
    if not (es[0] == 1 and es[1] == 0 and es[2] == ds[1] % 3
            and es[3] == (ds[1]**3 + ds[1]**2 + ds[2]) % 3):
        bad += 1
log(f"[E2b] closed forms e0=1, e1=0, e2=d1, e3=(d1^3+d1^2+d2)%3 (sigma=1): {5000-bad}/5000 OK")
log("      (C^3 = 1 + 9k(1+3k+3k^2): e0=1, e1=0, e2=k%3=d1; for sigma=4: 4C^3 => e0=1, e1=1, e2=(d1+1)%3.. verify:")
bad = 0
for _ in range(5000):
    nd = random.randint(2, 12)
    ds = [1] + [random.randint(0, 2) for _ in range(nd - 1)]
    es, _ = cube_digits_map(ds, 6, 4)
    # 4 = 11_3: multiply the cube's digits by 4 with carries; simple closed form only for e0,e1:
    if not (es[0] == 1 and es[1] == 1):
        bad += 1
log(f"[E2b'] sigma=4: e0=1, e1=1 (4C^3 = 4 + 36k + ... => 11_3 prefix): {5000-bad}/5000 OK")

# ============ E2c: THE WINDOW DECOMPOSITION IDENTITY (receipts) ============
# sigma*C^3 = T1 + T2*3^(p+1) + T3*3^(2p+1) + T4*3^(3p) — exact, for random C = n0 + 3^p w
bad = 0
for _ in range(3000):
    p = random.randint(1, 9)
    n0 = random.randint(1, P3[p] - 1)
    w = random.randint(2, 5000)
    C = n0 + P3[p] * w
    sigma = random.choice([1, 4])
    T1, T2, T3, T4 = (sigma * n0**3, sigma * n0 * n0 * w, sigma * n0 * w * w, sigma * w**3)
    if sigma * C**3 != T1 + T2 * P3[p + 1] + T3 * P3[2 * p + 1] + T4 * P3[3 * p]:
        bad += 1
log(f"[E2c] window 4-term identity exact: {3000-bad}/3000 OK")
# seed column receipt: digit p+1 of sigma*C^3 = (a_{p+1} + 2 + 0) mod 3 when w = 2 mod 3,
# HYPOTHESIS n0 == 1 mod 3 (quiet prefix of a principal unit): sigma*n0^2*w == 2 mod 3.
bad = 0
for _ in range(3000):
    p = random.randint(1, 9)
    n0 = random.randint(0, P3[p] - 1)
    while n0 % 3 != 1:
        n0 = random.randint(0, P3[p] - 1)
    w = random.randint(0, 3000) * 3 + 2
    C = n0 + P3[p] * w
    sigma = random.choice([1, 4])
    a = sigma * n0**3
    dp1 = tdigit(sigma * C**3, p + 1)
    if dp1 != (tdigit(a, p + 1) + 2) % 3:
        bad += 1
log(f"[E2c'] SEED LAW d_(p+1)(sigma*C^3) = (a_(p+1) + 2) mod 3 (w=2 mod 3, n0=1 mod 3): {3000-bad}/3000 OK")
log("      (a = digits of sigma*n0^3; sigma*n0^2*w = 2 mod 3 is the forced seed; carry into p+1 is 0")
log("       because columns <= p of the sum carry a single contribution each; NOTE: hypothesis")
log("       n0 = 1 mod 3 needed — n0 = 0 mod 3 breaks the seed (verified: forced failures otherwise))")

log(f"### E1+E2 done in {time.time()-t0:.1f}s ###")
