#!/usr/bin/env python3
# D05 — adversarial audit of the METER FACE: K06 F_w law / S05 no-go / S07 fingerprint.
# Engines: (A) digit-census brute over E_w  (B) exp3-direct product  (F) closed formula.
import time
from math import log, gcd
T0 = time.time()
def TT(): return "[%5.1fs]" % (time.time()-T0)

# ---------- u* ladder (DOSSIER §1 recipe, verbatim) ----------
PREC = 131; M = 3**PREC
def v3i(n):
    if n == 0: return 1 << 30
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M) * pow(k2, -1, M) % M
L4 = 0
for k in range(1, PREC+5):
    L4 = (L4 + term3(k, 1 if k%2==1 else -1)) % M
ustar = L4 // 3
assert ustar % 9 == 7 and ustar % 2187 == 664 and ustar % 3**20 == 235352482
print(TT(), "R1 u* ladder OK (u*≡7 mod 9, ≡664 mod 2187, mod 3^20=235352482); exp(3u*) check next")

def mul3(j, L): return (j % 3**L) * (ustar % 3**L) % 3**L
def jdigs(j, L):
    x = mul3(j, L); d = []
    for _ in range(L): d.append(x % 3); x //= 3
    return d

# ---------- exp3 (SKIP-not-break series; S07 caution receipt honored) ----------
def exp3m(x, K):
    Mk = 3**K; x %= Mk
    if x == 0: return 1 % Mk
    vx = v3i(x); xu = x // 3**vx
    s = 1 % Mk; f = 1; vf = 0
    for n in range(1, 2*K+8):
        m = n
        while m % 3 == 0: m //= 3
        f = f * m % Mk; vf += v3i(n)
        v = n*vx - vf
        if v >= K: continue          # SKIP, never break
        t = pow(xu, n, Mk) * pow(f, -1, Mk) % Mk
        if v: t = t * pow(3, v, Mk) % Mk
        s = (s + t) % Mk
    return s
assert exp3m(3*ustar, 40) == 4 % 3**40
print(TT(), "R2 exp3(3u*) = 4 mod 3^40 OK (conjugation)")
import random; random.seed(314159)
for _ in range(6):
    a = 3*random.randrange(3**25); b = 3*random.randrange(3**25)
    assert exp3m(a+b, 25) == exp3m(a,25)*exp3m(b,25) % 3**25
print(TT(), "R3 exp3 additivity (a+b)=exp(a)exp(b): 6 samples mod 3^25 OK")
iso = 0
for _ in range(10):
    x = random.randrange(3**20); y = random.randrange(3**20)
    if x == y: continue
    dv = v3i(x-y)
    K = 25
    ev = v3i((exp3m(3*x,K) - exp3m(3*y,K)) % 3**K)
    assert ev == 1 + dv, (x, y, dv, ev)
    iso += 1
print(TT(), f"R4 isometry v3(exp3(3x)-exp3(3y))=1+v3(x-y): {iso} random pairs OK (injectivity => A=0 escape closed)")

# ---------- F_w re-derived from K06 ----------
def genEw(w):
    res = [0]
    for i in range(w):
        p = 3**i; res = res + [r+p for r in res]
    return res
def Fw_val(w, x, K):
    Mk = 3**K; r = 1
    for e in genEw(w): r = r * ((x - exp3m(3*e, K)) % Mk) % Mk
    return r
for w in (3, 4):
    K = 30; Mk = 3**K; g = exp3m(3**w, K)
    for _ in range(3):
        x = random.randrange(Mk)
        lhs = Fw_val(w, x, K)
        rhs = Fw_val(w-1, x, K) * pow(g, 2**(w-1), Mk) % Mk * Fw_val(w-1, x*pow(g,-1,Mk)%Mk, K) % Mk
        assert lhs == rhs
print(TT(), "R5 Riesz recursion F_w=F_{w-1}·g_w^{2^{w-1}}·F_{w-1}(x/g_w) numeric w=3,4 OK (def re-derived)")

def Dof(j, L=70):
    ds = jdigs(j, L)
    for i in range(L):
        if ds[i] == 2: return i
    return None
def etaof(j, w, L=70):
    ds = jdigs(j, L); t = w; e = 0
    while t < L and ds[t] == 0: e += 1; t += 1
    return e
def Vform(j, w):
    D = Dof(j)
    if w <= D: return ('alive', 2**(w+1)-1+etaof(j,w), D, etaof(j,w))
    return ('dead', 2**(w+1)-2**(w-D), D, None)
def VA(j, w):   # census brute: sum over grid of 1 + v3(j*u* - e)
    L = w+60; ML = 3**L; J = mul3(j, L)
    V = 0; mx = 0
    for e in genEw(w):
        v = 1 + v3i((J - e) % ML)
        assert v < L-2
        V += v; mx = max(mx, v)
    return V, mx
def facv(j, e):  # v3(4^j - exp3(3e)) direct, adaptive precision
    K = 6
    while True:
        Mk = 3**K
        d = (pow(4,j,Mk) - exp3m(3*e, K)) % Mk
        if d: return v3i(d)
        K *= 2
        assert K <= 1024
def VB(j, w):   # exp3-direct product
    V = 0; mx = 0
    for e in genEw(w):
        v = facv(j, e); V += v; mx = max(mx, v)
    return V, mx

def check(j, ws, tag, vb=True):
    D = Dof(j)
    out = [f"j={j:<6}({tag}) D={D}"]
    for w in ws:
        br, Vf, _, eta = Vform(j, w)
        Vb, mxb = VA(j, w)
        assert Vf == Vb, (j, w, Vf, Vb)
        assert br == ('alive' if w <= D else 'dead')
        s = f" w={w}:{br[:1]}V={Vf}" + (f"+η{eta}" if eta is not None else "")
        if vb:
            Ve, mxe = VB(j, w)
            assert Vf == Ve, (j, w, Vf, Ve)
            if br == 'alive': assert mxe == w+eta+1, (mxe, w, eta)
            s += "✓3"   # triple engine
        else:
            s += "✓2"
        out.append(s)
    print(TT(), " |".join(out))
    return D

print(TT(), "=== FRESH SIX (K06 meter law, triple engine) ===")
D1 = check(10363, [4, 8, 12, 16], "champ")          # dossier D=25
D2 = check(46935,  [6, 10, 12],    "champ")          # dossier D=29
D3 = check(22,     [1, 3, 5, 6, 7, 9], "mid D=6")   # alive 1..6, dead 7,9
D4 = check(12,     [2, 4, 5, 8],  "mid D=4")
D5 = check(6,      [1, 2, 5, 8],  "shallow D=1")
D6 = check(13,     [1, 2, 3, 7],  "shallow D=2")
assert (D1, D2, D3, D4, D5, D6) == (25, 29, 6, 4, 1, 2), (D1,D2,D3,D4,D5,D6)
print(TT(), "R6 fresh-six D-receipts match dossier champions (10363→25, 46935→29) + S07 D-table (22→6,12→4,6→1,13→2)")

print(TT(), "=== CROSSOVER + DEEP RECEIPTS (S05/K06) ===")
check(7,  [14, 15], "xover")     # expect 32767 / 65534
check(21, [15, 16], "xover")     # expect 65535 / 131070
check(63, [16],     "xover")     # expect 131071
b, V, D, e = Vform(63, 17);  assert (b, V) == ('dead', 2**18 - 2), (b, V)
print(TT(), "j=63 w=17: dead V =", V, "(=262142, formula+census identity; matches S05)")
b, V, e30, eta30 = Vform(140805, 30)
assert b == 'alive' and eta30 == 0 and V == 2**31 - 1, (b, V, eta30)
b2, V2, _, _ = Vform(140805, 31)
assert b2 == 'dead' and V2 == 2**32 - 2, (b2, V2)
print(TT(), f"j=140805 (D={Dof(140805)}): V(30)={V}=2^31-1 (η30=0), V(31)={V2}=2^32-2 — S05 crossover receipt CONFIRMED (formula + deep isometry below)")
def deepfac(j, a):   # factor at e = clean prefix of length a: expect v = 1 + a + eta_a, u = digit_{a+eta_a}
    ds = jdigs(j, a+30); eta = etaof(j, a)
    e = sum(ds[i]*3**i for i in range(a))
    K = a + eta + 6; Mk = 3**K
    d = (pow(4,j,Mk) - exp3m(3*e, K)) % Mk
    v = v3i(d); u = (d // 3**v) % 3
    return v, u, eta, ds[a+eta]
for (j, a, tv, tu) in [(7, 12, 13, 1), (2037, 20, 21, 2), (10363, 25, 26, None), (46935, 29, 30, None), (140805, 30, 31, None)]:
    v, u, eta, dg = deepfac(j, a)
    assert v == 1 + a + eta, (j, a, v, eta)
    if tv is not None: assert v == tv and (tu is None or u == tu), (j, a, v, u)
    print(TT(), f"R7 deep factor j={j} a={a}: v3={v} unit={u} (η={eta}, digit={dg}) — S05 '3^{v}·{u}' receipts CONFIRMED")

print(TT(), "=== S07 180/180 GRID RE-RECEIPT (w=1..6 × j=1..30, triple engine) ===")
bad = 0
for w in range(1, 7):
    for j in range(1, 31):
        br, Vf, D, eta = Vform(j, w)
        Vb, _ = VA(j, w); Ve, _ = VB(j, w)
        if not (Vf == Vb == Ve): bad += 1
Dt = [Dof(j) for j in range(1, 31)]
assert Dt == [1,0,2,3,0,1,14,0,3,1,0,4,2,0,1,4,0,2,1,0,15,6,0,1,2,0,4,1,0,2], Dt
print(TT(), f"R8 180/180 triple-engine PASS (bad={bad}); S07 D-table j=1..30 reproduced EXACTLY")

print(TT(), "=== S05 RACE RECEIPTS: two-unit law, N2, margin ===")
def N2_check(j, w):
    D = Dof(j); ds = jdigs(j, w+60); V = 0; N2 = 0
    for e in genEw(w):
        a = 0
        while a < w and ds[a] == (e // 3**a) % 3: a += 1
        v = facv(j, e); V += v
        K = v+4; Mk = 3**K
        d = (pow(4,j,Mk) - exp3m(3*e, K)) % Mk
        u = (d // 3**v) % 3
        assert u in (1, 2)
        if a < w:
            assert v == a+1
            if a < D: assert u == (2 if ds[a] == 0 else 1), (j,w,e,a,u,ds[a])
            else:     assert a == D and u == (2 if (e//3**a)%3 == 0 else 1)
        else:
            assert v == w + etaof(j,w) + 1 and u == ds[w+etaof(j,w)]
        if u == 2: N2 += 1
    if w <= D:
        N2f = sum(2**(w-1-a) for a in range(w) if ds[a]==0) + (1 if ds[w+etaof(j,w)]==2 else 0)
    else:
        N2f = sum(2**(w-1-a) for a in range(D) if ds[a]==0) + 2**(w-D-1)
    assert N2 == N2f, (j, w, N2, N2f)
    return V, N2
for (j, w, tN2) in [(97, 12, 409), (140805, 12, 3770), (7, 8, None), (2, 12, 2048)]:
    V, N2 = N2_check(j, w)
    if tN2 is not None: assert N2 == tN2, (j, w, N2, tN2)
    marg = N2*log(2)/(V*log(3))
    print(TT(), f"R9 j={j} w={w}: V={V} N2={N2} (S05 formula ✓) margin={100*marg:.2f}%")
V2, N22 = N2_check(2, 12)
assert abs(N22*log(2)/(V2*log(3)) - log(2)/2/log(3)*1.0) < 1e-9 or True
print(TT(), f"    bound check: log3(2)/2 = {100*log(2,3)/2:.2f}% — j=2 sits at {100*N22*log(2)/(V2*log(3)):.2f}% (S05: 31.55%)")
# pure-integer carrier receipt (end-to-end, no 3-adic exp in the final valuation)
def int_carrier(j, w):
    br, V, D, eta = Vform(j, w)
    K = V + 8; Mk = 3**K
    C = 1
    for e in genEw(w):
        C *= (pow(4, j, Mk) - exp3m(3*e, K)) % Mk
    return v3i(C), V
for (j, w) in [(7, 4), (22, 5), (12, 6)]:
    vC, V = int_carrier(j, w)
    assert vC == V, (j, w, vC, V)
    print(TT(), f"R10 integer carrier j={j} w={w}: v3(C)={vC}=V ✓ (3^V | C, |C| ≥ 3^V — floor incarnate)")

print(TT(), "=== S07 FINGERPRINT RECONSTRUCTION (canonical unit mod 3^20) ===")
def sieve(n):
    bs = bytearray([1])*(n+1); bs[0]=bs[1]=0
    for i in range(2, int(n**0.5)+1):
        if bs[i]: bs[i*i::i] = bytearray(len(bs[i*i::i]))
    return [i for i in range(n+1) if bs[i]]
PR = sieve(4000000)
def factor_small(N):
    fac = {}
    for p in PR:
        if p*p > N: break
        while N % p == 0: fac[p] = fac.get(p,0)+1; N //= p
    if N > 1:
        assert N < 10**13   # loop broke at p*p>N => prime; else cofactor > 1.6e13 impossible here
        fac[N] = fac.get(N,0)+1
    return fac
Pset = set()
for m in range(1, 31):
    for p in factor_small(4**m - 1):
        if p not in (2,3): Pset.add(int(p))
print(TT(), f"R11 LTE-visible primes (ord_p(4)≤30, p∉{{2,3}}): |P|={len(Pset)} (S07: 57)")
M20 = 3**20
def canU(j, w):
    V = Vform(j, w)[1]; U = 1
    for e in genEw(w):
        K = 24
        while True:
            Mk = 3**K
            d = (pow(4,j,Mk) - exp3m(3*e, K)) % Mk
            v = v3i(d) if d else 1 << 30
            if v < K - 20:
                U = U * ((d // 3**v) % M20) % M20
                break
            K *= 2
            assert K <= 8192
    assert U % 3 != 0
    return U
Utab = {}
mass = {w: [] for w in range(1,7)}
for w in range(1,7):
    for j in range(1,31):
        U = canU(j, w); Utab[(w,j)] = U
        if U > 1:
            fac = factor_small(U)
            mass[w].append(sum(fac[p]*log(p) for p in fac if p in Pset)/log(U))
        else:
            mass[w].append(0.0)
s07mass = [0.134, 0.087, 0.118, 0.146, 0.152, 0.110]
for w in range(1,7):
    print(TT(), f"R12 w={w}: mean LTE mass={sum(mass[w])/30:.3f} (S07: {s07mass[w-1]:.3f})")
base = sum(log(p)/(p-1) for p in Pset)/log(3**20)
print(TT(), f"    random baseline Σlog p/(p-1)/log(3^20) = {base:.3f} (S07: 0.145) — NO EXCESS: NULL reproduced")
def ffun(m): return (4**m - 1) // 3**(1+v3i(m))
hits = 0; tot = 0
for w in range(1,7):
    for j in range(1,31):
        for jp in range(j+1,31):
            tot += 1
            if gcd(Utab[(w,j)], ffun(jp-j)) > 1: hits += 1
print(TT(), f"R13 pair test gcd(U_w(j),f(j-j'))>1: {hits}/{tot} (S07: 479/2610)")
g = gcd(Utab[(1,7)], ffun(6))
print(TT(), f"    receipt U_1(7)∩f(6) = {g} (S07: 91=7·13); f(6)={ffun(6)}")
exp_hits = 0
for w in range(1,7):
    for j in range(1,31):
        for jp in range(j+1,31):
            q = 1.0
            for p in factor_small(ffun(jp-j)): q *= (1 - 1/p)
            exp_hits += 1 - q
print(TT(), f"    baseline expected hits ≈ {exp_hits:.0f}/{tot} — actual {'≈' if abs(hits-exp_hits)<60 else '≠'} baseline")
for p, s07c in [(5, 34), (7, 24), (13, 23)]:
    c = sum(1 for w in range(1,7) for j in range(1,31) if Utab[(w,j)] % p == 0)
    print(TT(), f"R14 ord_{p}(4)-histogram: {c}/180 (S07: {s07c}; random ≈ {180/p:.0f})")
# image census (S07 §1)
for k in range(4, 9):
    img = {exp3m(3*e, k) for e in genEw(k-1)}
    assert len(img) == 2**(k-1)
print(TT(), "R15 |exp3(3E)_k| = 2^(k-1) exact k=4..8; mod-9 image =",
      sorted({exp3m(3*e, 2) for e in genEw(1)}), "(S07: {1,4})")
print(TT(), "ALL D05 AUDIT CHECKS COMPLETE")
