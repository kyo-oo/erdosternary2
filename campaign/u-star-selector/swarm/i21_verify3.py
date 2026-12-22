#!/usr/bin/env python3
"""I21 part 3 — THE EXP FORM (the exact stabilized extension identity) + selector coverage.
EXP FORM (exact, k-independent coefficients):
   T = (4^m - 4^c)/3^(k+1),  m = c + 3^k*j  ==>
   T  =  4^c * SUM_{r>=1} 3^{(r-1)(k+1)} * (j*u*)^r / r!        (mod 3^B, any B; finite sum)
Every coefficient is a FIXED 3-adic in (c,j): Theta_r = 4^c (j u*)^r / r!  — the extension table
tower. Selector: first-order (r=1) clean-read on rows 0..k; 2-term approximation predicts drops.
Coverage goal: every m in 5..3000 dies inside the r<=2 approximation (559 no-valid must die).
"""
P = [3**i for i in range(700)]
def d3(x, p): return (x // P[p]) % 3
def first_dirty(x, k):
    for i in range(k):
        if x % 3 == 2: return i
        x //= 3
    return -1
def v3(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v

S = 200
lam = 0
for n in range(1, 500):
    m2, s = n, 0
    while m2 % 3 == 0: m2 //= 3; s += 1
    e = n - 1 - s
    if e >= S: break
    if e < 0: continue
    term = P[e] * pow(m2, -1, P[S]) % P[S]
    lam = (lam + (term if n % 2 == 1 else -term)) % P[S]
u_star = lam
DEG = {0: 0, 1: 1, 4: 5}
V = {c: (pow(4, c, P[S]) * u_star) % P[S] for c in (0, 1, 4)}
def inv(x, s): return pow(x, -1, P[s])
def inva(x, M): return pow(x, -1, M)

# ---------- EXP FORM identity check ----------
ok = bad = 0; bads = []
for c in (0, 1, 4):
    for k in range(max(DEG[c], 1), 30):
        for j in (1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 17, 22, 25, 28, 41):
            B = 4 * k + 12
            m = c + P[k] * j
            Wm = pow(4, m, P[B + k + 2])
            num = (Wm - pow(4, c, P[B + k + 2])) % P[B + k + 2]
            T = (num // P[k + 1]) % P[B]
            # exp sum: 4^c * sum_r 3^{(r-1)(k+1)} (j u*)^r / r!  mod 3^B
            Es = 0
            r = 1
            while (r - 1) * (k + 1) - ((r - v3(r) and 0) or 0) < B + k + 4 and r < 4 * B:
                # term = 3^{(r-1)(k+1)} * 4^c * (j u*)^r / r!   — compute mod 3^{B+k+4}
                M = P[B + k + 4]
                if (r - 1) * (k + 1) >= B + k + 4: break
                numr = pow(j, r, M) * pow(u_star % M, r, M) % M * pow(4, c, M) % M
                den = 1
                for i in range(1, r + 1): den *= i
                # term = 3^{(r-1)(k+1)} * numr / den : den = 3^{v3(den)} * den'; divide exactly
                vd = v3(den); dp = den // P[vd]
                shift = (r - 1) * (k + 1) - vd
                if shift >= B + k + 4: break
                Es = (Es + P[shift] * (numr * inva(dp, M) % M)) % M
                r += 1
            Es %= P[B]
            if T == Es: ok += 1
            else:
                bad += 1
                if len(bads) < 5: bads.append((c, k, j))
print(f"[EXP] exact identity T = 4^c*sum_r 3^(r-1)(k+1) (j u*)^r/r!  mod 3^B: {ok} ok, {bad} bad {bads}")

# ---------- 2-TERM selector: drop prediction + coverage on 5..3000 ----------
def dropm(m):
    W = pow(4, m, P[64])
    d = first_dirty(W, 64)
    if d < 0:
        x = 4 ** m; i = 0; d = -1
        while x > 0:
            if x % 3 == 2: d = i; break
            x //= 3; i += 1
    return d

# prediction: drop(m) = k+1+rho2 where rho2 = first dirty digit of the 2-term approx A2,
# A2 = 4^c*[j u* + 3^(k+1) j^2 u*^2/2]  (clean-read rows 0..k are term1; but the SUM is exact
# mod 3^(2k+2) so first dirty digit of A2 within rows 0..2k+1 IS T's, whenever it is <= 2k+1)
cov1 = cov2 = cov12 = unc = 0; uncl = []
for m in range(5, 3001):
    dm = dropm(m); died = False
    for c in (0, 1, 4):
        k = v3(m - c)
        if k < DEG[c]: continue
        j = (m - c) // P[k]
        # order 1: clean read of j*V_c on rows 0..k
        r1 = first_dirty((j * V[c]) % P[70], 70)
        if r1 == -1: r1 = 70
        if r1 <= k:
            if dm == k + 1 + r1: cov1 += 1; died = True; break
        # order 2: the exact 2-term sum A2 (term1 FULL tail + term2), first dirty <= 2k+1
        s = 2 * k + 2 + 6
        A2 = (pow(4, c, P[s]) * ((j * u_star % P[s]) + P[k + 1] * ((j * j % P[s]) * (u_star * u_star % P[s]) % P[s] * inv(2, s) % P[s])) % P[s]) % P[s]
        # careful: term1 = 4^c * j * u* ; term2 = 3^(k+1) * 4^c * j^2 u*^2/2
        A2 = (pow(4, c, P[s]) * ((j * u_star) % P[s] + P[k+1] * (((j*j % P[s]) * (u_star*u_star % P[s]) % P[s]) * inv(2, s) % P[s])) % P[s]) % P[s]
        r12 = first_dirty(A2, s)
        if 0 <= r12 <= 2 * k + 1:
            if dm == k + 1 + r12: cov2 += 1; died = True; break
    if not died:
        unc += 1
        if len(uncl) < 15: uncl.append((m, dm))
print(f"[COV12] 5..3000: order1={cov1} order2(two-term-sum)={cov2} uncovered={unc} {uncl}")

# how deep does one need to go? max over m of (drop(m) - k) / (k+1) = block index needed
worst = []
for m in range(5, 3001):
    dm = dropm(m)
    for c in (0, 1, 4):
        k = v3(m - c)
        if k >= DEG[c] and dm > 0:
            worst.append(((dm - k - 1) / (k + 1), m, c, k))
worst.sort(reverse=True)
print("top block-indices needed (drop-k-1)/(k+1):", [(round(w,2), m, c, k) for w,m,c,k in worst[:8]])
