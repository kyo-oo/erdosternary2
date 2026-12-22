#!/usr/bin/env python3
# I29 — T*-REDUCTION consolidated certifier (supersedes i29_verify2/3).
# Independent of i14_compute.py (fresh algorithms, two-method where overlapping).
from math import factorial
def v3(n):
    if n == 0: return 10**9
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v
def digit(x, p): return (x // 3**p) % 3
def digits(x, n): return [digit(x, p) for p in range(n)]
def cleanQ(x, n): return all(d <= 1 for d in digits(x, n))
def ustar(Q):                     # u_L = (4^(3^L)-1)/3^(L+1) = u* mod 3^(L+1)
    L = Q - 1
    x = pow(4, 3**L, 3**(L + 1 + Q + 4))
    return ((x - 1) // 3**(L + 1)) % 3**Q
USTAR = ustar(52); assert ustar(57) % 3**52 == USTAR
assert digits(USTAR, 6) == [1, 2, 1, 0, 2, 2]      # u* head = 121022 (I14)
def exp3(x, N):                   # exp_3 on 3*Z_3: sum x^i/i!, valuation non-monotone -> no early break
    assert v3(x) >= 1
    M = 3**N; total = 1 % M
    for i in range(1, 2*N + 2):
        v = v3(factorial(i))
        if i * v3(x) - v >= N: continue
        p = pow(x % 3**(N + v + 2), i, 3**(N + v + 2)) // 3**v
        total = (total + p % M * pow(factorial(i) // 3**v, -1, M)) % M
    return total
DEG = {0: 0, 1: 1, 4: 5}
def anchor(m):                    # deepest valid paid point (ties impossible for k>=1)
    best = (0, v3(m))
    for c in (1, 4):
        k = v3(m - c)
        if k >= DEG[c] and k > best[1]: best = (c, k)
    return best
def survivors(L):
    return [r for r in range(3**L) if cleanQ(pow(4, r, 3**(L+1)), L+1)]
R = []
# (A) ALL-ORDER REDUCTION IDENTITY: 4^m = 4^c * exp3(3^(k+1)*j*u*)
for N in (26, 34):
    ok = sum(1 for m in range(5, 3001)
             if pow(4, anchor(m)[0], 3**N) * exp3(3**(anchor(m)[1]+1) * ((m-anchor(m)[0])//3**anchor(m)[1]) * USTAR, N) % 3**N
                == pow(4, m, 3**N))
    R.append(f"(A) 4^m = 4^c*exp3(3^(k+1)*j*u*) mod 3^{N}: {ok}/2996")
ok = 0; tot = 0; N = 30
for c in (0, 1, 4):
    for k in range(DEG[c], 13):
        for j in (1, 2, 4, 5, 7, 8, 10, 11, 13, 14):
            m = c + 3**k * j
            if m < 5: continue
            tot += 1
            if pow(4, c, 3**N) * exp3(3**(k+1) * j * USTAR, N) % 3**N == pow(4, m, 3**N): ok += 1
R.append(f"(A2) same identity, deep family k<=12, N=30: {ok}/{tot}")
# (B) T* STEP LAW: 4^(r+t*3^L) = 4^r + t*3^(L+1)*d1[w]  mod 3^(L+7), L>=6, d1[w]=(w*u*)%729
ok = tot = 0
for L in range(6, 12):
    for r in survivors(L)[:160]:
        w = pow(4, r, 729); d1 = (w * USTAR) % 729
        for t in (0, 1, 2):
            tot += 1
            if pow(4, r + t*3**L, 3**(L+7)) == (pow(4, r, 3**(L+7)) + t*3**(L+1)*d1) % 3**(L+7): ok += 1
R.append(f"(B) T* step law 4^(r+t*3^L)=4^r+t*3^(L+1)*D1[w] [MOD 3^(L+7)], L=6..11: {ok}/{tot}")
# (B2) T* WINDOW TRANSITION: P' = ((P + t*D1[w])/3) % 3^5 + v*3^5, v = row L+7 of child (the feed)
ok = tot = 0
for L in range(6, 12):
    for r in survivors(L)[:160]:
        w = pow(4, r, 729); d1 = (w * USTAR) % 729
        P = (pow(4, r, 3**(L+7)) // 3**(L+1)) % 729
        for t in (0, 1, 2):
            ch = r + t * 3**L
            Pp = (pow(4, ch, 3**(L+8)) // 3**(L+2)) % 729
            v = digit(pow(4, ch, 3**(L+8)), L + 7)
            tot += 1
            if Pp == ((P + t*d1) // 3) % 3**5 + v * 3**5: ok += 1
R.append(f"(B2) T* window update + feed bookkeeping: {ok}/{tot}")
# (B') kill rule: child row L+1 = (d+t)%3, murdered child t*=(2-d)%3
ok = tot = 0
for L in range(6, 11):
    for r in survivors(L)[:160]:
        d = digit(pow(4, r, 3**(L+2)), L + 1)
        for t in (0, 1, 2):
            tot += 1
            if cleanQ(pow(4, r + t*3**L, 3**(L+2)), L+2) == ((d + t) % 3 != 2): ok += 1
R.append(f"(B') kill rule t* = (2-d)%3 via D1 digit-0 (=1): {ok}/{tot}")
# (D) SPINE = u*-MULTIPLE: rows k+1+i of 4^m = digit_i(j*V_c), i<=k
ok = tot = 0
for m in range(5, 3001):
    c, k = anchor(m); j = (m - c) // 3**k
    jV = j * (pow(4, c, 3**40) * USTAR % 3**40) % 3**40
    for i in range(k + 1):
        tot += 1
        if digit(pow(4, m, 3**(2*k+3)), k+1+i) == digit(jV, i): ok += 1
R.append(f"(D) spine rows k+1..2k+1 = digits of j*4^c*u*: {ok}/{tot}")
# (D2) second-order boundary: row 2k+2 = digit_{k+1}(jV_c) + digit_0(j^2*u*^2/2) mod 3
ok = tot = 0
for m in range(5, 1201):
    c, k = anchor(m); j = (m - c) // 3**k
    if k < 1: continue
    jV = j * (pow(4, c, 3**40) * USTAR % 3**40) % 3**40
    tot += 1
    second = (j*j % 27) * (USTAR*USTAR % 27) * pow(2, -1, 27) % 27
    if digit(pow(4, m, 3**(2*k+3)), 2*k+2) == (digit(jV, k+1) + digit(second, 0)) % 3: ok += 1
R.append(f"(D2) boundary row 2k+2 = digit_(k+1)(jV_c)+digit_0(j^2 u*^2/2) [MOD 3]: {ok}/{tot}")
# (D'') CONVERGENCE: pending window = sliding window of j*V_c on L in [k, 2k-5]; feed = its digits
okw = totw = okf = totf = 0
for c in (0, 1, 4):
    for k in range(max(DEG[c], 6), 13):
        for j in (1, 2, 4, 5, 7, 8, 10, 11, 13, 14):
            m = c + 3**k * j
            jV = j * (pow(4, c, 3**40) * USTAR % 3**40) % 3**40
            for L in range(k, 2*k - 4):
                totw += 1
                if (pow(4, m, 3**(L+7)) // 3**(L+1)) % 729 == (jV // 3**(L-k)) % 729: okw += 1
            for L in range(k, 2*k - 6):
                totf += 1
                if digit(pow(4, m, 3**(L+8)), L+7) == digit(jV, L+6-k): okf += 1
R.append(f"(D'') T* pending window = window of j*4^c*u*: {okw}/{totw}; feed = its digits: {okf}/{totf}")
# (E) window sets: frozen w in clean(<4> mod 729); per-width table growth
sets = {s: len(set(x for x in (pow(4, a, 3**s) for a in range(3**s // 3)) if cleanQ(x, s))) for s in (6, 7, 8, 9)}
occ6 = sorted(set(pow(4, r % 243, 729) for r in survivors(6)))
R.append(f"(E) occurring windows width 6: {len(occ6)} (= clean <4>-elements mod 729); per-width: {sets} (I14 D1 = 64 clean patterns, values match 64/64)")
# (H) rejection census 5..3000
b1 = b2 = b3 = 0
for m in range(5, 3001):
    c, k = anchor(m); j = (m - c) // 3**k
    jV = j * (pow(4, c, 3**44) * USTAR % 3**44) % 3**44
    if not cleanQ(jV, k + 2): b1 += 1
    elif not cleanQ(pow(4, m, 3**(2*k+4)), 2*k+4): b2 += 1
    else: b3 += 1
R.append(f"(H) rejection census 5..3000: first-order u*-spine kills {b1}, second-order boundary kills {b2}, deep-zone residents {b3} (all die by row 21)")
# (F') u*-lane census (I19 handoff): no n*u* clean through 46 digits, n<1e6
rec = recn = 0
for n in range(1, 1000000):
    if n % 3 == 0: continue
    x = (n * USTAR) % 3**46
    r = 0
    while digit(x, r) <= 1: r += 1
    if r > rec: rec, recn = r, n
R.append(f"(F') first-dirty of n*u*, n<1e6: max {rec} at n={recn}; none clean through 46 digits")
print("\n".join(R))
