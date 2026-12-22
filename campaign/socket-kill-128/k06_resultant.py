# K06 — exp-face resultant carrier (LTE-exact). Python: /home/z/.venv/bin/python3
import math, time, random
from itertools import combinations
t0 = time.time()
def v3(x):
    if x == 0: return 10**6
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v
L3 = math.log(3); L4 = 2*math.log(2)/L3   # log_3(4) = 1.26186...

print("="*72); print("PART A — LTE EXACTNESS + CLUSTER VANDERMONDE + OPTIMAL REGIME")
# A1: LTE to depth 20 (v3(a-b)=t, t<=19) via mod 3^22; plus exhaustive exact small pairs
W = 22; M = 3**W; cnt = 0
for t in range(20):
    for u in [1, 2, 4, 5, 7, 8, 10, 13, 14]:
        m = u * 3**t
        assert v3(pow(4, m, M) - 1) == t + 1, (t, u); cnt += 1
nex = 0
for a in range(1, 80):
    for b in range(0, a):
        assert v3(4**a - 4**b) == v3(a - b) + 1; nex += 1
# random deep pairs with b != 0
rng = random.Random(6)
for _ in range(300):
    t = rng.randrange(0, 18); b = rng.randrange(0, 500); a = b + rng.choice([1,2,4,5,7])*3**t
    assert v3(pow(4, a-b, M) - 1) == t + 1; cnt += 1
print("A1 LTE v3(4^a-4^b)=v3(a-b)+1 OK: %d mod-checks (depth<=20, mod 3^22) + %d exact pairs" % (cnt, nex))

# A2: geometric chain law
C2 = lambda n: n*(n-1)//2; C3 = lambda n: n*(n-1)*(n-2)//6
for j in [1, 2, 5, 7, 10, 2037]:
    for n in range(2, 8):
        js = [j*3**s for s in range(n)]
        v = sum(v3(js[l]-js[i])+1 for i in range(n) for l in range(i+1, n))
        assert v == C2(n)*(1+v3(j)) + C3(n), (j, n)
print("A2 chain law v3(Vand(4^{j*3^s})) = C(n,2)(1+v3(j)) + C(n,3)  OK (j in {1,2,5,7,10,2037}, n<=7)")

# A3: f(m) = (4^m-1)/3^(1+v3(m)) — the irreducible 3-free part per unit gap
f = {m: (4**m - 1)//3**(1+v3(m)) for m in range(1, 7*3**5 + 1)}
print("A3 f(m):", {m: f[m] for m in range(1, 10)})

# A4: AP cluster table J = {1 + i*3^d}; exact integer Delta, LTE v3 check, sep = v3 - log3|Delta|
print("A4 AP clusters J={1+i*3^d, i=0..n-1}: (n: v3(D), log3|D|, sep)")
for d in range(6):
    D = 3**d; row = []
    for n in range(2, 9):
        J = [1 + i*D for i in range(n)]
        v = sum(v3(J[l]-J[i])+1 for i in range(n) for l in range(i+1, n))
        P = 1
        for i in range(n):
            for l in range(i+1, n): P *= 4**J[l] - 4**J[i]
        assert v3(P) == v
        # exact factorization identity |Delta| = 3^v * prod 4^{j_i} f(m)
        U = 1
        for i in range(n):
            for l in range(i+1, n): U *= 4**J[i]*f[J[l]-J[i]]
        assert P == 3**v * U, (d, n)
        size = math.log(P)/L3
        row.append((n, v, round(size, 2), round(v-size, 2)))
    print("  d=%d:" % d, row)
print("  (identity |Delta| = 3^v3(Delta) * prod_{i<l} 4^{j_i} f(j_l-j_i) verified exactly on all rows)")

# A5: exhaustive optimal cluster search (min deficit = max sep), n<=5, J subset [1,16]
print("A5 exhaustive max-sep cluster search, J subset [1,16]:")
for n in range(2, 6):
    best = (1e18, None); second = (1e18, None)
    for J in combinations(range(1, 17), n):
        ddef = sum(J[i]*L4 + math.log(f[J[l]-J[i]])/L3 for i in range(n) for l in range(i+1, n))
        if ddef < best[0]: second = best; best = (ddef, J)
        elif ddef < second[0]: second = (ddef, J)
    print("   n=%d: max sep = %.4f at J=%s (runner-up %.4f at %s)" % (n, -best[0], best[1], -second[0], second[1]))

# A6: consecutive price c_n (deficit of the optimal n-cluster {1..n})
print("A6 exact price c_n = max_J(-sep) for consecutive J={1..n}:")
for n in range(2, 9):
    c = L4*sum(i*(n-i) for i in range(1, n+1)) + sum((n-m)*math.log(f[m])/L3 for m in range(1, n))
    print("   c_%d = %.3f  (asymptote ~ (log3(4)/6)n^3 = %.3f)" % (n, c, L4*n**3/6))

print("PART A time: %.1fs" % (time.time()-t0)); print("="*72)
print("PART B — EXP-FACE GRID CARRIER F_w(4^j) (isometry + F-recursion + exact law)")

def exp3mod(z, M):
    """exp_3(z) mod M for z divisible by 3 (batched inverses)."""
    z %= M
    if z == 0: return 1 % M
    z3 = v3(z); zu = (z // 3**z3) % M
    W = v3(M); KMAX = 2*W + 4; B = 512
    s = 1 % M; k = 1; vfac = 0; G = 1 % M   # G = prod_{i<k} i_u (global prefix)
    while k <= KMAX:
        kend = min(k+B-1, KMAX)
        zs = []; P = 1 % M; zuk = pow(zu, k, M)
        for kk in range(k, kend+1):
            vfac += v3(kk); cv = kk*z3 - vfac
            P = P * (kk // 3**v3(kk)) % M
            zs.append(zuk * pow(3, cv, M) % M if 0 <= cv < W else 0)
            zuk = zuk * zu % M
        invP = pow(G * P % M, -1, M)      # inv(prod_{i<=kend} i_u)
        R = 1 % M; blocksum = 0
        for idx in range(kend-k, -1, -1):
            if zs[idx]: blocksum = (blocksum + zs[idx]*R) % M
            if idx > 0:
                kk = k + idx; R = R * (kk // 3**v3(kk)) % M
        s = (s + blocksum*invP) % M
        G = G * P % M; k = kend + 1
    return s

# B0: u* ladder + receipts
PREC = 60; MM = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, MM) * pow(k2, -1, MM) % MM
L4v = 0; k = 1
while k < PREC + 5:
    L4v = (L4v + term3(k, 1 if k % 2 == 1 else -1)) % MM; k += 1
ustar = L4v // 3
assert ustar % 3**20 == 235352482
M40 = 3**40
assert exp3mod(3*ustar % M40, M40) == 4
print("B0 receipts: u* mod 3^20 = 235352482 OK; exp3(3u*) = 4 mod 3^40 OK")

# B1: homomorphism receipt exp3(3*j*u*) = 4^j
for j in range(1, 7):
    assert exp3mod(3*j*ustar % M40, M40) == pow(4, j, M40)
print("B1 log-conjugation receipt: exp3(3*j*u*) = 4^j mod 3^40, j=1..6 OK")

# B2: isometry v3(exp3(3x)-exp3(3y)) = 1 + v3(x-y)
MW = 3**20; okc = 0
for t in range(16):
    for x0 in [0, 1, 2, 7, 13]:
        y = x0 + 3**t
        assert v3(exp3mod(3*x0 % MW, MW) - exp3mod(3*y % MW, MW)) == t + 1, (t, x0)
        okc += 1
print("B2 isometry v3(exp3(3x)-exp3(3y)) = 1 + v3(x-y): %d checks OK (depth<=15, mod 3^20)" % okc)

# B3: digits, death level D(j), eta
Mdig = 3**50
def digits3(x, n):
    d = []
    for i in range(n): d.append(x % 3); x //= 3
    return d
def deathD(j):
    ds = digits3((j*ustar) % Mdig, 50)
    for i, dg in enumerate(ds):
        if dg not in (0, 1): return i
    return 50
def eta_w(j, w):
    ds = digits3((j*ustar) % 3**(w+25), w+25)
    k2 = w
    while k2 < w+25 and ds[k2] == 0: k2 += 1
    return k2 - w
D7 = deathD(7)
print("B3 death levels: D(1)=%d D(2)=%d D(3)=%d D(4)=%d D(5)=%d D(7)=%d D(21)=%d D(63)=%d D(2037)=%d"
      % tuple(deathD(j) for j in [1,2,3,4,5,7,21,63,2037]))
assert deathD(21) == D7+1 and deathD(63) == D7+2
print("   div3-chain law D(3j)=D(j)+1 confirmed (M04 cross-receipt)")

# B4: F_w carrier via multiplicative Riesz recursion
wlev = 12
Wneed = 2**(wlev+1) + 60; MB = 3**Wneed
g1 = exp3mod(3, MB)
g = [None]*(wlev+1); ginv = [None]*(wlev+1); gpow = [None]*(wlev+1)
for w in range(1, wlev+1):
    g[w] = pow(g1, 3**(w-1), MB)          # exp3(3^w) = exp3(3)^{3^(w-1)}
    ginv[w] = pow(g[w], -1, MB)
    gpow[w] = pow(g[w], 2**(w-1), MB)
for w in [1, 2, 5, 8]:
    assert g[w] == exp3mod(3**w, MB)
print("B4 g_w = exp3(3^w) verified (w=1,2,5,8) at precision 3^%d" % Wneed)

memo = {}
def Fval(w, v):
    if w == 0: return (v - 1) % MB
    key = (w, v)
    if key in memo: return memo[key]
    r = Fval(w-1, v) * gpow[w] % MB * Fval(w-1, v*ginv[w] % MB) % MB
    memo[key] = r; return r

def Fdirect(w, j):
    P = 1
    for e in range(3**w):
        if all(d in (0, 1) for d in digits3(e, w)):
            P = P * (pow(4, j, MB) - exp3mod(3*e % MB, MB)) % MB
    return P
for j in [1, 7]:
    for w in [1, 2, 3]:
        assert Fval(w, pow(4, j, MB)) == Fdirect(w, j)
print("B5 F-recursion == direct product over exp3(3E_w), w<=3, j in {1,7} OK")

# B6: THE LAW: w <= D(j): v3 = 2^(w+1) - 1 + eta_w ;  w > D(j): v3 = 2^(w+1) - 2^(w-D)
print("B6 carrier law v3(F_w(4^j)): j, D(j), [w: measured==law]")
for j in [1, 2, 3, 4, 5, 7, 21, 2037]:
    D = deathD(j); out = []
    for w in range(1, wlev+1):
        law = (2**(w+1) - 1 + eta_w(j, w)) if w <= D else (2**(w+1) - 2**(w-D))
        meas = v3(Fval(w, pow(4, j, MB)))
        assert meas == law, (j, w, meas, law)
        out.append((w, meas))
    tag = "pre-death" if D >= wlev else "death law w>D"
    print("   j=%-5d D=%-2d %s  e.g. %s" % (j, D, tag, out[:5]))
print("   LAW EXACT for all measured (j, w): w<=D: 2^(w+1)-1+eta_w ; w>D: 2^(w+1)-2^(w-D)")
print("PART B time: %.1fs" % (time.time()-t0))
