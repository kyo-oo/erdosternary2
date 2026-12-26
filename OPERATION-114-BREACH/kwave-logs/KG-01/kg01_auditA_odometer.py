#!/usr/bin/env python3
# =============================================================================
# KG-01 ADVERSARIAL AUDIT — Script A: THE ODOMETER LAW (KE-04 T2) under attack.
# Attacks: (a) exact P-range; (b) exact r-range (negative r, r>=3, huge r);
#          (c) carry-boundary v-families v=3^j*u, j<=5, all P<=20, EXACT match;
#          (d) the e_P==1 mod 3 proof route re-derived + machine-pounded.
# ALL big-int exact. Fail-loud. Every check prints exact counts.
# =============================================================================
import sys, time, random
def log(s): print(s, flush=True)
T0 = time.time()
P3 = [3**k for k in range(64)]

def dpow(v, i):   return (pow(4, v, P3[i+1]) // P3[i]) % 3   # d_i(4^v)
def v3(n):
    c = 0
    while n and n % 3 == 0: n //= 3; c += 1
    return c

random.seed(10114)
ALL_OK = True
def check(name, ok, detail=""):
    global ALL_OK
    tag = "OK" if ok else "***FAIL***"
    log("  [" + tag + "] " + name + (("   " + str(detail)) if detail else ""))
    if not ok: ALL_OK = False

log("="*100)
log("KG-01 AUDIT A — ODOMETER LAW d_P(4^(v+r*3^(P-1))) == (d_P(4^v)+r) mod 3 : BOUNDARY HUNT")
log("="*100)

# ---- [A0] LTE foundation receipt (the law's only external input): v3(4^n-1)=1+v3(n) ----
n_lt = 0; ok_lt = True
for n in range(1, 20001):
    s = v3(n)
    if pow(4, n, P3[s+1]) != 1: ok_lt = False; break       # 4^n = 1 mod 3^(1+s)
    if pow(4, n, P3[s+2]) == 1: ok_lt = False; break       # but NOT mod 3^(2+s)
    n_lt += 1
check(f"A0: LTE v3(4^n-1)=1+v3(n) EXACT for all n=1..20000 ({n_lt} two-powmod checks)", ok_lt)

# ---- [A1] e_P = (4^(3^(P-1))-1)/3^P: exact big-int P<=10, e_P==1 mod 3 P<=30 (2 methods) ----
ok_e = True; e_prev = None
for P in range(1, 11):
    e = (4**P3[P-1] - 1) // P3[P]          # EXACT integer e_P = (4^(3^(P-1))-1)/3^P
    ok_e &= (e % 3 == 1)
    if e_prev is not None:
        # exact induction identity (index q = P-1 >= 1):
        #   e_(q+1) = e_q + e_q^2*3^q + e_q^3*3^(2q-1)
        q = P - 1
        ok_e &= (e == e_prev + e_prev*e_prev*P3[q] + e_prev**3 * P3[2*q-1])
    e_prev = e
check("A1a: exact big-int e_P==1 (mod 3) for P=1..10 AND induction identity "
      "e_(P+1)=e_P+e_P^2*3^P+e_P^3*3^(2P-1) holds exactly (P=1..9)", ok_e)
ok_e2 = all(dpow(P3[P-1], P) == 1 for P in range(1, 31))   # d_P(4^(3^(P-1))) = e_P mod 3
check("A1b: SECOND method: d_P(4^(3^(P-1))) == 1 for P=1..30 (powmod; == e_P mod 3)", ok_e2)

# ---- [A2] FULL odometer, fundamental domain: all v < 3^P, r in {0,1,2}, P=1..11 ----
n_full = 0; ok_full = True; bad = None
for P in range(1, 12):
    M = P3[P+1]; step = P3[P-1]; N = 5*P3[P-1]   # covers v + 2*3^(P-1), v < 3^P
    d = []; x = 1
    for v in range(N):
        d.append((x // P3[P]) % 3); x = (x*4) % M
    for v in range(P3[P]):
        for r in (0, 1, 2):
            n_full += 1
            if d[v + r*step] != (d[v] + r) % 3:
                ok_full = False; bad = (P, v, r); break
        if not ok_full: break
    if not ok_full: break
check(f"A2: odometer ALL v<3^P, r=0,1,2, P=1..11 ({n_full} checks, incremental method 1) "
      f"first-fail={bad}", ok_full)
# second method (powmod, independent path), P=1..11, all v<3^(P-1)*2, r=0,1,2
n2 = 0; ok2 = True
for P in range(1, 12):
    for v in range(2*P3[P-1]):
        D = dpow(v, P)
        for r in (0, 1, 2):
            n2 += 1
            if dpow(v + r*P3[P-1], P) != (D + r) % 3: ok2 = False
check(f"A2b: second method (powmod): all v<2*3^(P-1), r=0,1,2, P=1..11 ({n2} checks)", ok2)

# ---- [A3] beyond the fundamental domain: v >= 3^P (KE-04's D3 never tested these) ----
n3 = 0; ok3 = True
for P in range(1, 13):
    for v in list(range(P3[P], P3[P]+500)) + list(range(2*P3[P], 2*P3[P]+300)) + \
              [P3[P+1]-1, P3[P+1]-2, 5*P3[P]+7, 10**7+P, 12345678]:
        if v < 0: continue
        D = dpow(v, P)
        for r in (0, 1, 2):
            n3 += 1
            if dpow(v + r*P3[P-1], P) != (D + r) % 3: ok3 = False; log(f"    fail P={P} v={v} r={r}")
check(f"A3: odometer for v OUTSIDE fundamental domain (v in [3^P,3^P+500) u [2*3^P,2*3^P+300) "
      f"u boundary/sparse, P=1..12; {n3} powmod checks)", ok3)

# ---- [A4] r-RANGE: negative r (exponent>=0), r in 3..7, P=1..12, systematic ----
n4 = 0; ok4 = True; skipped_neg = 0
RS = [-3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7]
for P in range(1, 13):
    step = P3[P-1]
    for v in range(3*P3[P-1]):
        D = dpow(v, P)
        for r in RS:
            v2 = v + r*step
            if v2 < 0: skipped_neg += 1; continue     # LHS undefined: 4^(negative) not an integer
            n4 += 1
            if dpow(v2, P) != (D + r) % 3: ok4 = False; log(f"    fail P={P} v={v} r={r}")
check(f"A4: odometer for r in {{-3..7}} (all v<3*3^(P-1), P=1..12; {n4} checks; "
      f"{skipped_neg} undefined-exponent cases skipped)", ok4)
# large |r| random, deep P
n4b = 0; ok4b = True
for P in range(13, 17):
    for _ in range(1500):
        v = random.randrange(0, 10**7); r = random.randrange(-10**6, 10**6)
        v2 = v + r*P3[P-1]
        if v2 < 0: continue
        n4b += 1
        if dpow(v2, P) != (dpow(v, P) + r) % 3: ok4b = False
check(f"A4b: odometer for |r| up to 10^6, P=13..16, random v<10^7 ({n4b} checks)", ok4b)
# r = 3^k stress (r itself a power of 3): odometer must reduce mod 3
n4c = 0; ok4c = True
for P in range(1, 17):
    for k in range(0, 12):
        r = P3[k]
        v = random.randrange(0, 3*P3[P-1]) if P < 10 else random.randrange(0, 10**6)
        v2 = v + r*P3[P-1]; n4c += 1
        if dpow(v2, P) != (dpow(v, P) + r) % 3: ok4c = False
check(f"A4c: r = 3^k (k=0..11) stress, P=1..16 ({n4c} checks)", ok4c)

# ---- [A5] THE CARRY-BOUNDARY FAMILIES: v = 3^j*u, j=0..5, u=1..400, P=1..20, EXACT ----
n5 = 0; ok5 = True; fails = []
for j in range(0, 6):
    for u in range(1, 401):
        v = P3[j]*u
        for P in range(1, 21):
            D = dpow(v, P)
            for r in (-2, -1, 0, 1, 2, 3, 4):
                v2 = v + r*P3[P-1]
                if v2 < 0: continue
                n5 += 1
                if dpow(v2, P) != (D + r) % 3:
                    ok5 = False
                    if len(fails) < 5: fails.append((j, u, P, r))
check(f"A5: CARRY-BOUNDARY families v=3^j*u (j<=5, u<=400), all P=1..20, r in {{-2..4}}: "
      f"{n5} EXACT powmod checks, first-fails={fails}", ok5)
# extra r density for small u
n5b = 0; ok5b = True
for j in range(0, 6):
    for u in range(1, 51):
        v = P3[j]*u
        for P in range(1, 21):
            D = dpow(v, P)
            for r in range(-5, 9):
                v2 = v + r*P3[P-1]
                if v2 < 0: continue
                n5b += 1
                if dpow(v2, P) != (D + r) % 3: ok5b = False
check(f"A5b: same families, u<=50, r in {{-5..8}} ({n5b} checks)", ok5b)

# ---- [A6] structural receipt: v with v3(v)=s => digits 1..s of 4^v are ALL 0 ----
n6 = 0; ok6 = True
for j in range(0, 6):
    for u in range(1, 60):
        if u % 3 == 0: continue
        v = P3[j]*u; s = j
        for P in range(1, s+1):
            n6 += 1
            if dpow(v, P) != 0: ok6 = False   # 4^v = 1 mod 3^(s+1) => digits 1..s = 0
check(f"A6: v=3^j*u (u 3-free), j<=5: d_P(4^v)=0 for all P<=j (zero-block receipt, {n6} checks)", ok6)

# ---- [A7] P-range edge: P=0 is degenerate (constant digit 1); no 3^(-1) scale exists ----
ok7 = all(dpow(v, 0) == 1 for v in range(200))
check("A7: P=0 edge: d_0(4^v)==1 for v=0..199 (constant; odometer scale 3^(P-1) meaningless at P=0;"
      " law's P>=1 boundary is exact)", ok7)
# P=1 is the finest scale (step 3^0=1): d_1(4^(v+r))=(d_1(4^v)+r) mod 3 for ALL v,r
n7 = 0; ok7b = True
for v in range(0, 300):
    D = dpow(v, 1)
    for r in range(-6, 7):
        if v + r < 0: continue
        n7 += 1
        if dpow(v + r, 1) != (D + r) % 3: ok7b = False
check(f"A7b: P=1 full stress: all v<300, r in -6..6 ({n7} checks)", ok7b)

log(f"[A] elapsed {time.time()-T0:.1f}s   AUDIT-A ALL_OK: {ALL_OK}")
sys.exit(0 if ALL_OK else 1)
