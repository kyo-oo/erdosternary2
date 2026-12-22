#!/usr/bin/env python3
# A03 — ADVERSARIAL AUDIT of I29's REDUCTION THEOREM (shadow_iff_ustrean_clean corrected:
# shadow_iff_ustar_stream_clean): 4^m = 4^c * exp3(3^(k+1) * j * u*), u* = log(4)/3.
# Independent code: u* by Mercator series (not the repo's LTE quotient), fresh exp3,
# fresh anchor, exact big-integer binomial ladder, fresh census.
from math import comb, factorial
import random

import time
T0 = time.time()
class _R(list):
    def append(self, x):
        list.append(self, x)
        print(f"[{time.time()-T0:7.1f}s] {x}", flush=True)
R = _R()
def v3(n):
    if n == 0: return 10**9
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v
def d3(x, p): return (x // 3**p) % 3
def digs(x, n): return [d3(x, p) for p in range(n)]
def fd(x, D):
    for p in range(D):
        if d3(x, p) == 2: return p
    return D

DEG = {0: 0, 1: 1, 4: 5}
def anchor(m):
    bc, bk = 0, v3(m)
    for c in (1, 4):
        k = v3(m - c)
        if k >= DEG[c] and k > bk: bc, bk = c, k
    return bc, bk

# ---------- S0: anchors exist, valid, unique ----------
okA = okU = okT = 0
N0 = 30000
for m in range(5, N0 + 1):
    c, k = anchor(m)
    j = (m - c) // 3**k
    okA += (m == c + 3**k * j and j % 3 != 0 and k >= DEG[c] and k == v3(m - c))
    okU += all(v3(m - c2) <= k for c2 in (0, 1, 4))
    valids = [(c2, v3(m - c2)) for c2 in (0, 1, 4) if v3(m - c2) >= DEG[c2]]
    okT += (len([1 for (c2, k2) in valids if k2 == k]) == 1)
R.append(f"S0  anchors over [5,{N0}]: valid (k=v3(m-c)>=deg c, 3|j never): {okA}/{N0-4}; "
         f"no deeper competitor: {okU}/{N0-4}; no tied max valid anchor: {okT}/{N0-4}")

# ---------- S1: u* two independent ways ----------
PREC = 65
def ustar_mercator(N):
    # u* = log(4)/3 = sum_{n>=1} (-1)^(n+1) 3^(n-1)/n  in Z_3
    M = 3**N; s = 0; n = 1
    while n - 1 - v3(n) < N:
        a = v3(n); mm = n // 3**a
        t = 3**(n - 1 - a) * pow(mm, -1, M) % M
        s = (s + t) % M if n % 2 == 1 else (s - t) % M
        n += 1
    return s
def ustar_lte(N):
    L = N - 1
    x = pow(4, 3**L, 3**(N + L + 2))
    return ((x - 1) // 3**(L + 1)) % 3**N
U = ustar_mercator(PREC)
R.append(f"S1  u* by Mercator == LTE-quotient u_64 mod 3^{PREC}: {U == ustar_lte(PREC)}; "
         f"digits[0:12]={digs(U,12)} (I29 claims 121022010212)")

def uk_mod(k, N):
    x = pow(4, 3**k, 3**(N + k + 2))
    return ((x - 1) // 3**(k + 1)) % 3**N

# ---------- S2: stabilization depth of u_k ----------
a = b = 0
for k in range(1, 50):
    w = uk_mod(k, k + 3)
    a += (w % 3**(k + 1) == U % 3**(k + 1))
    b += (d3(w, k + 1) != d3(U, k + 1))
R.append(f"S2  u_k == u* mod 3^(k+1) (k=1..49): {a}/49; digit k+1 DIFFERS: {b}/49 "
         f"(agreement is EXACTLY k+1 powers deep — never 3^(k+2))")

# ---------- S3: THE IDENTITY ----------
def exp3val(s, y, N):
    # sum_{n>=0} (3^s * y)^n / n!  mod 3^N,  y a UNIT given mod 3^(N+2)
    M = 3**N; total = 1 % M
    for n in range(1, 2 * N + 3):
        v = 0; p = 3
        while p <= n: v += n // p; p *= 3
        e = n * s - v
        if e >= N: continue
        Mod = 3**(N - e)
        f = 1
        for i in range(2, n + 1):
            t = i
            while t % 3 == 0: t //= 3
            f = f * t % Mod
        total = (total + pow(y % Mod, n, Mod) * pow(f, -1, Mod) % Mod * 3**e) % M
    return total
def ident(m, N):
    c, k = anchor(m); j = (m - c) // 3**k
    return pow(4, c, 3**N) * exp3val(k + 1, j * U % 3**(N + 2), N) % 3**N

random.seed(406)
ms = [random.randrange(5, 10**6 + 1) for _ in range(200)]
ok = sum(1 for m in ms if ident(m, 50) == pow(4, m, 3**50))
R.append(f"S3a IDENTITY 4^m == 4^c*exp3(3^(k+1)*j*u*) mod 3^50 — 200 RANDOM m in [5,10^6]: {ok}/200")
ok = sum(1 for m in range(5, 3001) if ident(m, 40) == pow(4, m, 3**40))
R.append(f"S3b all m in [5,3000] mod 3^40: {ok}/2996")
ok = sum(1 for m in [random.randrange(5, 10**6 + 1) for _ in range(30)] if ident(m, 60) == pow(4, m, 3**60))
R.append(f"S3c 30 random m mod 3^60: {ok}/30")
# identity is anchor-free: any decomposition m = c + 3^k*j, even 3|j
ok = tot = 0
for c in (0, 1, 4, 7, 13):
    for k in range(0, 8):
        for j in (1, 3, 9, 27, 81, 243):
            m = c + 3**k * j
            if m > 300: continue
            tot += 1
            a = v3(j)
            ok += (pow(4, c, 3**40) * exp3val(k + 1 + a, (j // 3**a) * U % 3**42, 40)
                   % 3**40 == pow(4, m, 3**40))
R.append(f"S3d identity needs NO anchor/validity (any c,k,j, even 3|j): {ok}/{tot}")

# ---------- S4: the carry map at the boundary rows ----------
msb = sorted(set([c + 3**k * j for c in (0, 1, 4) for k in range(DEG[c], 13)
                  for j in (1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20, 22, 23, 25, 26, 28, 29)]
                 + list(range(5, 80))))
head_ok = head_tot = spine_ok = spine_tot = 0
b22A = b22B = b22_tot = 0
fdiv_ok = fdiv_tot = 0
tail_eq = tail_tot = 0
ukA = ukB = uk_tot = 0
conv_ok = conv_tot = feed_ok = feed_tot = 0
for m in msb:
    c, k = anchor(m); j = (m - c) // 3**k
    Np = 3 * (k + 1) + 8
    P = pow(4, m, 3**Np); Pc = pow(4, c, 3**Np)
    jV = j * (Pc * U % 3**Np) % 3**Np
    for p in range(k + 1):
        head_tot += 1; head_ok += (d3(P, p) == d3(Pc, p))
    for i in range(k + 1):
        spine_tot += 1; spine_ok += (d3(P, k + 1 + i) == d3(jV, i))
    b22_tot += 1
    b22A += (d3(P, 2*k + 2) == (d3(jV, k + 1) + 2) % 3)
    uk = uk_mod(k, Np)
    A1 = Pc * j % 3**Np * uk % 3**Np
    T2 = Pc * comb(j, 2) % 3**Np * uk % 3**Np * uk % 3**Np
    b22B += (d3(P, 2*k + 2) == (d3(A1, k + 1) + d3(T2, 0)) % 3)
    div = next((r for r in range(k + 1, Np) if d3(P, r) != d3(jV, r - k - 1)), None)
    fdiv_tot += 1; fdiv_ok += (div == 2*k + 2)
    for i in range(1, k + 1):
        tail_tot += 1; tail_eq += (d3(P, 2*k + 2 + i) == d3(jV, k + 1 + i))
    if k >= 1:
        N2 = 2*k + 4
        lhs = pow(4, c, 3**N2) * exp3val(k + 1, j * uk_mod(k, N2 + 2) % 3**(N2 + 2), N2) % 3**N2
        d = (lhs - pow(4, m, 3**N2)) % 3**N2
        uk_tot += 1; ukA += (d % 3**(2*k + 2) == 0); ukB += (d % 3**(2*k + 3) != 0)
    if k >= 6:
        for L in range(k, 2*k - 4):
            conv_tot += 1
            conv_ok += ((P // 3**(L + 1)) % 729 == (jV // 3**(L - k)) % 729)
        for L in range(k, 2*k - 5):
            feed_tot += 1
            feed_ok += (d3(P, L + 7) == d3(jV, L + 6 - k))
R.append(f"S4a head rows 0..k == 4^c: {head_ok}/{head_tot}; SPINE rows k+1..2k+1 == digits 0..k of j*4^c*u*: {spine_ok}/{spine_tot}")
R.append(f"S4b row 2k+2 == digit_(k+1)(jV_c)+2 (mod 3): {b22A}/{b22_tot}; u_k-binomial form digit_(k+1)(4^c j u_k)+digit_0(4^c C(j,2) u_k^2): {b22B}/{b22_tot}")
R.append(f"S4c first departure row of 4^m from the u*-stream read == 2k+2: {fdiv_ok}/{fdiv_tot}; rows 2k+3..3k+2 still raw u*-digits: {tail_eq}/{tail_tot}")
R.append(f"S4d exp3 with u_k instead of u*: correct mod 3^(2k+2): {ukA}/{uk_tot}, fails at digit 2k+2: {ukB}/{uk_tot}")
R.append(f"S4e (D'') register == sliding window of jV_c, L in [k,2k-5]: {conv_ok}/{conv_tot}; feed == next u*-digit, L<=2k-6: {feed_ok}/{feed_tot}")

# ---------- S5: exp-ladder for W ----------
ok = tot = 0
for c in (0, 1, 4):
    for k in sorted(set([DEG[c], 6, 9, 12])):
        for j in (1, 2, 4, 5, 7, 11, 14, 23):
            m = c + 3**k * j
            if m < 5: continue
            Nb = 4 * (k + 1) + 8
            W = ((pow(4, m, 3**Nb) - pow(4, c, 3**Nb)) % 3**Nb) // 3**(k + 1)
            ju = j * U % 3**(Nb + 2)
            S = 0
            for l in range(1, 16):
                vfl = v3(factorial(l))
                E = (l - 1) * (k + 1) - vfl
                if E >= Nb: break
                Mod = 3**(Nb - E)
                term = pow(ju % Mod, l, Mod) * pow(factorial(l) // 3**vfl, -1, Mod) % Mod
                term = term * pow(4, c, Mod) % Mod * 3**E
                S = (S + term) % 3**Nb
            tot += 1; ok += (S == W)
R.append(f"S5  W == 4^c * Sum_l 3^((l-1)(k+1)) * (j u*)^l / l!  (exp-ladder, rungs = exp3 series terms): {ok}/{tot}")

# ---------- S6: I17 binomial ladder + rungs ----------
def uk_int(k): return (4**(3**k) - 1) // 3**(k + 1)
UKI = {}
ok = tot = 0
for c in (0, 1, 4):
    for k in range(DEG[c], 7):
        if k not in UKI: UKI[k] = uk_int(k)
        for j in (1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 16, 17, 19, 20):
            m = c + 3**k * j
            if m < 5: continue
            W = (4**m - 4**c) // 3**(k + 1)
            S = sum(4**c * comb(j, l) * 3**((l - 1) * (k + 1)) * UKI[k]**l for l in range(1, j + 1))
            tot += 1; ok += (W == S)
R.append(f"S6a I17 LADDER EXACT INTEGERS (no mod): 4^m == 4^c + 3^(k+1)*Sum_l 4^c*C(j,l)*3^((l-1)(k+1))*u_k^l: {ok}/{tot}")

ok = tot = okg2 = totg2 = okp1 = okp2 = totp = okg3 = totg3 = 0
for c in (0, 1, 4):
    for k in range(DEG[c], 13):
        Nb = 4 * (k + 1) + 8
        for j in [t for t in list(range(1, 200, 2)) + [250, 286, 400] if t % 3 != 0]:
            m = c + 3**k * j
            if m < 5: continue
            P = pow(4, m, 3**Nb)
            W = ((P - pow(4, c, 3**Nb)) % 3**Nb) // 3**(k + 1)
            tot += 1
            ok += all(d3(P, l*(k+1) + i) == d3(W, (l-1)*(k+1) + i) for l in (1, 2, 3) for i in range(k + 1))
            uk = uk_mod(k, 3*(k + 1) + 8)
            # gamma2 (I17)
            A1 = pow(4, c, 3**(2*(k+1)+6)) * j % 3**(2*(k+1)+6) * uk % 3**(2*(k+1)+6)
            g2 = (A1 // 3**(k+1) + pow(4, c, 3**(k+1)) * comb(j, 2) % 3**(k+1)
                  * (uk * uk % 3**(k+1))) % 3**(k+1)
            totg2 += 1; okg2 += (g2 == (W // 3**(k+1)) % 3**(k+1))
            # u*-form of rung 2 + predicted l=3 patch
            jV = j * (pow(4, c, 3**Nb) * U % 3**Nb) % 3**Nb
            ju = j * U % 3**(k + 4)
            B2 = pow(4, c, 3**(k+1)) * (ju * ju % 3**(k+3)) % 3**(k+1) * pow(2, -1, 3**(k+1)) % 3**(k+1)
            cand = ((jV // 3**(k+1)) + B2) % 3**(k+1)
            rr2 = (W // 3**(k+1)) % 3**(k+1)
            totp += 1
            okp1 += (rr2 % 3**k == cand % 3**k)
            okp2 += (d3(rr2, k) == (d3(cand, k) + 2*j) % 3)
            # gamma3 (binomial, u_k) — new
            T12 = (pow(4, c, 3**(3*(k+1)+6)) * j % 3**(3*(k+1)+6) * uk % 3**(3*(k+1)+6)
                   + pow(4, c, 3**(2*(k+1)+6)) * comb(j, 2) % 3**(2*(k+1)+6)
                   * (uk * uk % 3**(2*(k+1)+6)) * 3**(k+1)) % 3**(3*(k+1)+6)
            g3 = (T12 // 3**(2*(k+1)) + pow(4, c, 3**(k+1)) * comb(j, 3) % 3**(k+1)
                  * (uk**3 % 3**(k+1))) % 3**(k+1)
            totg3 += 1; okg3 += (g3 == (W // 3**(2*(k+1))) % 3**(k+1))
R.append(f"S6b rung windows rows l(k+1)..l(k+1)+k == digits of W, l=1,2,3: {ok}/{tot}")
R.append(f"S6c I17 gamma2 exact (u_k form): {okg2}/{totg2}; gamma3 binomial form (NEW): {okg3}/{totg3}")
R.append(f"S6d u*-form rung2: digits 0..k-1 == floor(jV/3^(k+1)) + 4^c(ju*)^2/2: {okp1}/{totp}; "
         f"digit k = that + 2j (mod 3) [l=3 head pokes into rung 2's last row]: {okp2}/{totp}")

# ---------- S7: census + BOTH DIRECTIONS ----------
D = 130
b1 = b2 = b3 = 0; maxdr3 = 0; maxdr = 0
surv_cnt = surv_d2 = shadowed_dirty = 0; ex_surv = []
d22_cnt = 0; d22_ok0 = True; d22_maxrho = 0; d22_deep = 0
rungc = {}
best = (0, None)
P4 = {c: pow(4, c, 3**66) for c in (0, 1, 4)}
for m in range(5, 30001):
    c, k = anchor(m); j = (m - c) // 3**k
    P = pow(4, m, 3**D)
    dr = fd(P, D)
    jV = j * (P4[c] * U % 3**66) % 3**66
    rh = fd(jV, 64)
    if m <= 3000:
        if rh <= k + 1: b1 += 1
        elif dr <= 2*k + 3: b2 += 1
        else: b3 += 1
        maxdr3 = max(maxdr3, dr)
        if rh > best[0]: best = (rh, (c, j))
    maxdr = max(maxdr, dr)
    if dr >= 2*k + 3:
        surv_cnt += 1
        if d3(jV, k + 1) == 2:
            surv_d2 += 1
            if len(ex_surv) < 4: ex_surv.append((m, c, k, j, dr, rh))
        if any(d3(jV, p) == 2 for p in range(k + 1, min(dr - k - 1, 64))):
            shadowed_dirty += 1
    elif dr == 2*k + 2:
        d22_cnt += 1
        d22_ok0 &= (d3(jV, k + 1) == 0)
        d22_maxrho = max(d22_maxrho, rh)
        d22_deep += (rh >= 3*k + 3)
    rc = dr // (k + 1)
    rungc[rc] = rungc.get(rc, 0) + 1
R.append(f"S7a census [5,3000]: 1st-order (rho<=k+1) {b1} (I29: 2629); 2nd-order window {b2} (I29: 252); "
         f"deep {b3} (I29: 115); max drop {maxdr3} (I29: 'all dead by row 21')")
R.append(f"S7b [5,30000]: max drop {maxdr}; firing-rung histogram {dict(sorted(rungc.items()))}")
R.append(f"S7c => DIR: m clean through row 2k+2: {surv_cnt}; of these u*-stream DIRTY at digit k+1: {surv_d2}; examples (m,c,k,j,drop,rho): {ex_surv}")
R.append(f"S7d => DIR: clean rows but a dirty stream-digit shadowed by those rows: {shadowed_dirty}/{surv_cnt}")
R.append(f"S7e <= DIR: deaths exactly at 2k+2: {d22_cnt}; all have digit_(k+1)(jV)==0: {d22_ok0}; "
         f"max rho(jV) among them {d22_maxrho}; stream clean past rung-2 window (rho>=3k+3): {d22_deep}")

# ---------- S8: one fixed stream, many exponents ----------
rho_best, (cb, jb) = best
jVb = jb * (P4[cb] * U % 3**66) % 3**66
fam = []
for k in range(DEG[cb], min(rho_best, 30)):
    m = cb + 3**k * jb
    if anchor(m) != (cb, k): continue
    P = pow(4, m, 3**(2*k + 10)); dr = fd(P, 2*k + 10)
    dg = d3(jVb, k + 1)
    fam.append((k, dg, dr, (dr == 2*k + 2) if dg == 0 else (dr >= 2*k + 3)))
R.append(f"S8 FIXED stream (c={cb}, j={jb}, rho(jV)={rho_best}): fate of m_k=c+3^k*j vs digit_(k+1) of the SAME stream:")
R.append("    " + "; ".join(f"k={k}:d={d}->drop={dr}{'' if hit else ' MISMATCH'}" for (k, d, dr, hit) in fam[:16]))

# ---------- S9: cross-checks of claimed records ----------
r1 = fd(822643 * U % 3**50, 50)
r2 = fd(4 * 682309 * U % 3**50, 50)
fam7 = []
for k in range(1, 13):
    m = 7 * 3**k
    P = pow(4, m, 3**(2*k + 8)); dr = fd(P, 2*k + 8)
    fam7.append((k, dr, d3(7 * U % 3**44, k + 1)))
R.append(f"S9  rho(822643*u*) = {r1} (I29 F' record: 29); rho(682309*4*u*) = {r2} (I17 record: 33)")
R.append("    m=7*3^k family: " + "; ".join(f"k={k}:drop={dr},digit_(k+1)(7u*)={d}" for k, dr, d in fam7))

print("\n".join(R))
