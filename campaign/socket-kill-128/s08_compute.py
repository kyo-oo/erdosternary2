#!/usr/bin/env python3
# S08 — x4-invariant set rigidity in Z_3. Orbits, doubly-invariant lattice, overlap tables.
from fractions import Fraction

def v3(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v

# ---- u* ladder (DOSSIER recipe), PREC 21 ----
PREC = 21; MF = 3**PREC
def inv(a, m): return pow(a, -1, m)
L4 = 0
for k in range(1, PREC + 6):
    s = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; s += 1
    L4 = (L4 + (1 if k % 2 == 1 else -1) * pow(3, k - s, MF) * inv(k2, MF)) % MF
ustar = L4 // 3
print("u* mod 3^20 =", ustar % 3**20, "OK" if ustar % 3**20 == 235352482 else "MISMATCH")
print("exp check: exp(3u*) mod 3^20 ==", pow(ustar * 3, 1, MF), "-> use exp series? (banked: 4 mod 3^40, skip)")

# ---- A. order of 4 mod 3^k, LTE receipt ----
def order4(k):
    m = 3**k; x = 4 % m; o = 1
    while x != 1: x = x * 4 % m; o += 1
    return o
print("ord(4 mod 3^k) k=1..10:", [order4(k) for k in range(1, 11)], "== 3^{k-1}:", all(order4(k) == 3**(k-1) for k in range(1, 11)))
print("LTE v3(4^n-1)=1+v3(n), n<60:", all(v3(4**n - 1) == 1 + v3(n) for n in range(1, 60)))

# ---- B. x4-orbit decomposition on Z/3^k, k=1..8 ----
def orbits_x4(k):
    m = 3**k; seen = [False]*m; orbs = []
    for x in range(m):
        if not seen[x]:
            o = []; y = x
            while not seen[y]:
                seen[y] = True; o.append(y); y = y * 4 % m
            orbs.append(frozenset(o))
    return orbs

print("\nk : #orbits (2k+1) : sizes=={0,2*3^{k-1}}+{3^v eps}profile : |units=mu2 x <4>| : <4>=1+3Z : 2^{2k+1}")
for k in range(1, 9):
    m = 3**k; orbs = orbits_x4(k)
    sizes = sorted(len(o) for o in orbs)
    exp = sorted([1, 1, 1] + [3**(k-1-v) for v in range(0, k-1) for _ in range(2)])
    g = set(); x = 1
    for a in range(3**(k-1)): g.add(x); x = x * 4 % m
    units = {u for u in range(1, m) if u % 3 != 0}
    okU = units == (g | {(-y) % m for y in g}) and len(g) == 3**(k-1) and g == {u for u in units if u % 3 == 1}
    print(f"{k} : {len(orbs)} ({2*k+1}) : sizes-ok={sizes==exp} : units=mu2x<4>={okU} : |lattice| 2^(2k+1)={2**(2*k+1)}")

# class map: 3*orbit -> orbit or {0}
print("\ndoubly-invariant (x3 AND x4) subset counts:")
for k in range(1, 9):
    m = 3**k; orbs = orbits_x4(k); n = len(orbs)
    idx = {o: i for i, o in enumerate(orbs)}
    zidx = next(i for i, o in enumerate(orbs) if o == frozenset({0}))
    img = {}
    okmap = True
    for i, o in enumerate(orbs):
        t = frozenset(3*x % m for x in o)
        if t == frozenset({0}): img[i] = zidx if False else 'ZERO'
        elif t in idx: img[i] = idx[t]
        else: okmap = False
    cnt = None
    if n <= 13:
        cnt = 0
        for mask in range(1 << n):
            S = set()
            for i in range(n):
                if mask >> i & 1: S |= orbs[i]
            if all((3*x) % m in S for x in S): cnt += 1
    f = 2*k*k + 2*k + 1
    print(f"k={k}: class-map OK={okmap}, brute={cnt}, formula 2k^2+2k+1={f}, match={cnt==f if cnt is not None else 'formula-only'}")

# ---- D. orbit closure = ball receipt ----
okball = True
for x0 in [ustar % 3**8, pow(ustar, -1, 3**8), 7, 5, 100]:
    v = v3(x0) if x0 else 8
    for m_ in range(2, 9):
        mm = 3**m_; x = x0 % mm
        orb = set(); y = x
        for a in range(3**(m_-1)): orb.add(y); y = y * 4 % mm
        ball = {y2 for y2 in range(mm) if (y2 - x) % 3**(v+1) == 0}
        if orb != ball: okball = False
print("\nball receipt {4^a x} = x+3^{v+1}Z/3^m (m=2..8; x in {u*,u*^-1,7,5,100}):", okball)

# ---- E_d, M_d ----
E = [set() for _ in range(17)]; E[0] = {0}
for d in range(1, 17): E[d] = E[d-1] | {e + 3**(d-1) for e in E[d-1]}
MM = [set() for _ in range(17)]; MM[1] = {0, 1}
for d in range(1, 16):
    m1 = 3**(d+1); uinv = pow(ustar, -1, m1)
    MM[d+1] = {3*x % m1 for x in MM[d]} | {(uinv + 3*x) % m1 for x in MM[d]}
okM = all(len(MM[d]) == 2**d for d in range(1, 17))
for d in range(1, 11):
    m = 3**d; Ed = E[d]
    assert {j for j in range(m) if (j*ustar) % m in Ed} == MM[d], d
print("M_d: IFS==sieve d=1..10, |M_d|=2^d:", okM, "; M_12 head:", sorted(MM[12])[:8], "(DOSSIER 0,7,21,63,97,189,265,291)")

# ---- E. overlap tables ----
print("\nd : |4E_d n E_d| ((4/3)^d) : |(u*+E_d) n E_d| : |4M_d n M_d| ((4/3)^d) : rate vs (2/3)^d")
for d in range(1, 17):
    m = 3**d; Ed = E[d]; Md = MM[d]
    oe = len({(4*e) % m for e in Ed} & Ed)
    ot = len({((ustar % m) + e) % m for e in Ed} & Ed)
    om = len({(4*j) % m for j in Md} & Md)
    b = float(Fraction(4, 3)**d)
    print(f"{d:2d} : {oe:6d} ({b:8.2f}) : {ot:6d} : {om:6d} ({b:8.2f}) : {om/2**d:.5f} vs {float(Fraction(2,3)**d):.5f}")

# x4-walk equidistribution on M_12
d = 12; m = 3**d; Md = MM[d]
print("\nd=12 walk |4^a M_d n M_d| a=1..5:", [len({(pow(4, a, m)*j) % m for j in Md} & Md) for a in range(1, 6)],
      "random:", round(float(Fraction(4, 3)**d), 2))

# x4-stable residues: j with 4^b j clean for all b <= A
S = set(Md)
for a in range(1, 9):
    S = {j for j in S if (pow(4, a, m)*j) % m in Md}
    if a in (1, 2, 3, 5, 8): print(f"d=12: |{{j: 4^b j clean, b<= {a}}}| = {len(S)}", sorted(S)[:5])

# no-ball saturation receipt
for d in (12, 16):
    m = 3**d; Md = MM[d]; worst = 0.0; wc = None
    for v in range(d):
        for eps in (1, 2):
            cls = 3**v * eps; size = 3**(d-v-1)
            c = sum(1 for j in Md if j % 3**(v+1) == cls)
            if c / size > worst: worst = c/size; wc = (v, eps, c, size)
    print(f"d={d}: max ball-class saturation in M_d = {worst:.4f} at (v,eps,cnt,size)={wc}")

# E cylinders exact vs M
d = 8; Ed = E[d]; exactE = True; exactM = 0
for v in range(d):
    for eps in (1, 2):
        cls = 3**v * eps; size = 3**(d-v-1)
        cE = sum(1 for e in Ed if e % 3**(v+1) == cls)
        cM = sum(1 for j in MM[d] if j % 3**(v+1) == cls)
        if cE not in (0, 2**(d-v-1)): exactE = False
        if cM in (0, 2**(d-v-1)): exactM += 1
print(f"E_8 ball-hits in {{0, 2^(d-v-1)}} exactly (Cantor cylinders): {exactE}; M_8 exact-cylinder hits: {exactM}/32 (random regime)")

# overlap element peek
d = 6; m = 3**d
print("d=6: 4M_d n M_d =", sorted({(4*j) % m for j in MM[d]} & MM[d]))

# ---- fixes & extensions ----
print("\n--- corrections/extension run ---")
# exp receipt: exp(3u*) mod 3^20 via exp series (valuation-aware)
def exp3(x, m):  # x in 3Z_3 (x = 3*unit)
    s = 1 % m; term = 1 % m; k = 1
    while True:
        # term_k = term_{k-1} * x / k ; stop when v3(x^k/k!) >= log3(m)
        num = x; den = k; e = 0
        # compute x^k/k! mod m by canceling 3s
        v = 0; a = x % m; 
        # v3(x^k/k!) = k*v3(x) - v3(k!)
        import math
        def v3f(n):
            c=0
            while n%3==0: n//=3; c+=1
            return c
        if k*v3(x) - v3f(math.factorial(k)) >= 20: break
        t = 1 % m; kk = k
        aa = x % m
        # x^k / k! : cancel 3s from k! against x^k
        f = math.factorial(k); fv = v3f(f); f2 = f // 3**fv
        xk = pow(x, k, m * 3**0)  # need extra precision: x^k loses fv powers of 3
        # do it properly: t = x^k / k! mod 3^20 = (x^k // 3^fv) * inv(f2) * inv(3^... no: x^k has v3 = k*v3(x) >= fv
        xk = pow(x, k, m * 3**30)  # enough 3-headroom? safer: compute x^k mod 3^50 then divide
        xk = pow(x, k, 3**50)
        t = (xk // 3**fv) % m
        t = t * pow(f2, -1, m) % m
        s = (s + t) % m
        k += 1
        if k > 200: break
    return s
print("exp_3(3u*) mod 3^20 =", exp3(3*ustar % 3**20, 3**20), "(banked: 4; receipt)")

# doubly-invariant formula fix: N_k = (k+1)^2 + 1
from math import comb
print("N_k check: brute k<=6:", end=" ")
okk = True
for k in range(1, 7):
    m = 3**k; orbs = orbits_x4(k); n = len(orbs)
    cnt = 0
    for mask in range(1 << n):
        S = set()
        for i in range(n):
            if mask >> i & 1: S |= orbs[i]
        if all((3*x) % m in S for x in S): cnt += 1
    if cnt != (k+1)**2 + 1: okk = False
print("N_k=(k+1)^2+1 holds k=1..6:", okk, "; N_8 =", 81+1)

# proper saturation: exclude trivial top class; eps=1 vs eps=2
for d in (12, 16):
    m = 3**d; Md = MM[d]
    prof = []
    for v in range(0, d-1):
        for eps in (1, 2):
            cls = 3**v * eps; size = 3**(d-v-1)
            c = sum(1 for j in Md if j % 3**(v+1) == cls)
            if eps == 2: assert c == 0
            else: prof.append((v, round(c/size, 4)))
    print(f"d={d}: saturation |M_d∩B_v,1|/|B_v,1|, v=0..{d-2}:", prof[:6], "...", prof[-3:])
    print(f"      eps=2 classes all empty (structural digit_2=2 kill): OK")

# E walk: |4^a E_d ∩ E_d| a=1..5 (is Fibonacci only a=1?)
d = 12; m = 3**d; Ed = E[d]
print("d=12 walk |4^a·E_d∩E_d| a=1..5:", [len({(pow(4, a, m)*e) % m for e in Ed} & Ed) for a in range(1, 6)], "F_14 =", 377)
# multipliers in E (digits 0/1) acting on E: 4, 10(=101_3), 13(=111_3)
for mult in (4, 10, 13):
    print(f"d=12: |{mult}·E_d∩E_d| =", len({(mult*e) % m for e in Ed} & Ed), f"({mult} in E:", all((mult//3**i)%3 in (0,1) for i in range(5)), ")")
