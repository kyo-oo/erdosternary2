#!/usr/bin/env python3
"""I21 part 2 — the EXP-BLOCK TAIL LAW (corrected second+ order cores).
CLAIM: T := (4^m - 4^c)/3^(k+1),  m = c + 3^k*j, satisfies
   T = 4^c * SUM_{r>=1} 3^{(r-1)(k+1)} * (j*u*)^r / r!      (3-adically, blockwise)
   block r core: Theta_r(c,j) := 4^c * j^r * (u*)^r / r!   (r=1: V_c*j; r=2: 4^c j^2 u*^2/2)
   block r of T = rows (r-1)(k+1) .. r(k+1)-1-ish of Theta_r, with v3(r!) row shifts.
Verify: B1 rows 0..k; B2 rows k+1..2k+1; B3 rows 2k+2..3k+2 (v3(3!)=1 shift).
Then: r<=2 selector coverage on 5..3000 (the 559 no-valid m must die via block 2).
"""
P = [3**i for i in range(600)]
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

S = 160
lam = 0
for n in range(1, 400):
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

# ---------- delta_k -> u*^2/2 stabilization (the conspiracy) ----------
worst = None; okc = 0; tot = 0
for k in range(2, 60):
    S2 = k + 1 + (k + 2)
    M = P[k + 1 + k + 2]
    uk = ((pow(4, P[k], M) - 1) % M) // P[k+1]   # u_k mod 3^(k+2)... need u_k mod 3^(k+1+s)
    # delta_k = (u_k - u*)/3^(k+1) mod 3^s, s = k-2 (claim: = u*^2/2 mod 3^(k-2))
    s = k - 2
    M2 = P[k + 1 + s + 5]
    uk2 = ((pow(4, P[k], M2) - 1) % M2) // P[k+1]
    dk = ((uk2 - u_star % M2) // P[k+1]) % P[s]
    target = (u_star * u_star % P[s] * inv(2, s)) % P[s]
    tot += 1
    if dk == target: okc += 1
    elif worst is None: worst = (k, [d3(dk,i) for i in range(s)], [d3(target,i) for i in range(s)])
print(f"[C] delta_k == u*^2/2 mod 3^(k-2): {okc}/{tot}", "" if worst is None else worst)

# ---------- B1/B2/B3 block law ----------
b1ok = b1bad = b2ok = b2bad = b3ok = b3bad = 0; s2b = []; s3b = []
for c in (0, 1, 4):
    for k in range(max(DEG[c], 2), 36):
        for j in (1, 2, 4, 5, 7, 8, 10, 11, 13, 14, 17, 22, 25, 28):
            m = c + P[k] * j
            B = 4 * k + 16
            Wm = pow(4, m, P[B])
            num = (Wm - pow(4, c, P[B])) % P[B]
            T = num // P[k+1]              # exact: num divisible by 3^(k+1)
            s = 3 * k + 8                  # modulus for cores
            W1 = (j * V[c]) % P[s]                                  # Theta_1 = j*V_c
            W2 = (pow(4, c, P[s]) * pow(j, 2, P[s]) % P[s] * (u_star*u_star % P[s]) % P[s] * inv(2, s)) % P[s]
            # block1: rows 0..k of T == rows 0..k of W1
            if all(d3(T, i) == d3(W1, i) for i in range(k+1)): b1ok += 1
            else: b1bad += 1
            # block2: rows k+1..2k+1 of T == rows 0..k of Theta_2 ?
            if all(d3(T, k+1+i) == d3(W2, i) for i in range(k+1)): b2ok += 1
            else:
                b2bad += 1
                if len(s2b) < 5: s2b.append((c, k, j))
            # block3: Theta_3 = 4^c j^3 u*^3/6 ; rows 2k+2..3k+2 of T == rows 1..k+1 of Theta_3 (v3(6)=1 shift)
            W3 = (pow(4, c, P[s]) * pow(j, 3, P[s]) % P[s] * pow(u_star, 3, P[s]) % P[s] * inv(6, s)) % P[s]
            if all(d3(T, 2*k+2+i) == d3(W3, i+1) for i in range(k+1)): b3ok += 1
            else:
                b3bad += 1
                if len(s3b) < 5: s3b.append((c, k, j))
print(f"[B1] block1 rows 0..k == j*V_c:      {b1ok} ok, {b1bad} bad")
print(f"[B2] block2 rows k+1..2k+1 == Th2:   {b2ok} ok, {b2bad} bad  {s2b}")
print(f"[B3] block3 rows 2k+2..3k+2 == Th3(shift 1): {b3ok} ok, {b3bad} bad  {s3b}")

# find the sharp block-2 window: which rows of T match Theta_2 rows?
if b2bad:
    c, k, j = s2b[0]
    m = c + P[k]*j
    B = 4*k+16
    Wm = pow(4, m, P[B]); T = ((Wm - pow(4,c,P[B])) % P[B]) // P[k+1]
    s = 3*k+8
    W2 = (pow(4,c,P[s]) * j*j % P[s] * (u_star*u_star % P[s]) % P[s] * inv(2,s)) % P[s]
    print("   B2 sample", (c,k,j), "T rows k+1..2k+3:", [d3(T,k+1+i) for i in range(k+3)],
          " Th2 rows 0..k+2:", [d3(W2,i) for i in range(k+3)])

# ---------- r<=2 SELECTOR COVERAGE on 5..3000 ----------
def dropm(m):
    W = pow(4, m, P[64])
    d = first_dirty(W, 64)
    if d < 0:
        x = 4**m; i = 0; d = -1
        while x > 0:
            if x % 3 == 2: d = i; break
            x //= 3; i += 1
    return d
def rhoW(X, cap):
    r = first_dirty(X % P[cap], cap)
    return cap if r < 0 else r
cov1 = cov2 = unc = 0; uncl = []
for m in range(5, 3001):
    dm = dropm(m); died = False
    for c in (0, 1, 4):
        k = v3(m - c)
        if k < DEG[c]: continue
        j = (m - c) // P[k]
        # block1
        r1 = rhoW(j * V[c], k+1)
        if r1 <= k and dm == k+1+r1: cov1 += 1; died = True; break
        # block2 (only if block1 clean through row k, i.e. r1 > k):
        if r1 > k:
            s = k + 2
            W2 = (pow(4,c,P[s]) * j*j % P[s] * (u_star*u_star % P[s]) % P[s] * inv(2,s)) % P[s]
            r2 = first_dirty(W2, s)
            if 0 <= r2 <= k and dm == k+1+r2: cov2 += 1; died = True; break
    if not died:
        unc += 1
        if len(uncl) < 15: uncl.append((m, dm))
print(f"[COV] 5..3000: block1={cov1} block2={cov2} uncovered={unc} {uncl}")
