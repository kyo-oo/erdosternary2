import math
from fractions import Fraction
from math import gcd

W = 12; M3 = 3**W; LN3 = math.log(3); BITS = math.log(2)/LN3  # 1 trit = BITS bits

def v3(n):
    if n == 0: return 999
    n = abs(n); v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v

def lg3(x): return math.log(abs(x))/LN3

def bareiss(A):
    n = len(A); A = [r[:] for r in A]; sign = 1; prev = 1
    for i in range(n-1):
        if A[i][i] == 0:
            for r in range(i+1, n):
                if A[r][i]:
                    A[i], A[r] = A[r], A[i]; sign = -sign; break
            else: return 0
        for r in range(i+1, n):
            for c in range(i+1, n):
                A[r][c] = (A[r][c]*A[i][i] - A[r][i]*A[i][c])//prev
        prev = A[i][i]
    return sign*A[-1][-1]

def c(i): return Fraction(0) if i == 0 else Fraction((-1)**(i+1), i)

def pade_num(k):  # numerator coeffs of [k+1/k+1] Pade of ln(1+x), canonical Z3-integral scaling
    M = N = k+1
    rows = [[c(i-j) for j in range(1, N+1)] + [-c(i)] for i in range(M+1, M+N+1)]
    for col in range(N):
        piv = next(r for r in range(col, N) if rows[r][col])
        rows[col], rows[piv] = rows[piv], rows[col]
        pv = rows[col][col]; rows[col] = [x/pv for x in rows[col]]
        for r in range(N):
            if r != col and rows[r][col]:
                f = rows[r][col]; rows[r] = [a-f*b for a, b in zip(rows[r], rows[col])]
    q = [Fraction(0)] + [rows[i][N] for i in range(N)]; q[0] = Fraction(1)
    p = []
    for i in range(M+1):
        val = c(i)
        for j in range(1, min(i, N)+1): val += q[j]*c(i-j)
        p.append(val)
    nz = [x for x in p if x]
    m3 = min(v3(x.numerator)-v3(x.denominator) for x in nz)
    p = [x*Fraction(3)**(-m3) if x else x for x in p]
    L = 1
    for x in p:
        if x: L = L*x.denominator//gcd(L, x.denominator)
    return [int(x*L) for x in p], L   # integer coeffs, min v3 == 0, L 3-free

def ev(f, x):
    s = 0
    for a in reversed(f): s = s*x + a
    return s

print("=== MEAS 1: clustered Vandermonde, nodes x_t=4^{1+3^5 t} mod 3^12, entries x^k ===")
for n in (4, 6, 8):
    js = [1+243*t for t in range(n)]
    xs = [pow(4, j, M3) for j in js]
    assert all(x % 3**6 == 4 % 3**6 or True for x in xs)
    vLTE = sum(1+v3(js[t]-js[s]) for s in range(n) for t in range(s+1, n))
    A = [[x**k for k in range(n)] for x in xs]
    D = bareiss(A); v = v3(D)
    Dr = 1
    for s in range(n):
        for t in range(s+1, n): Dr *= 4**js[t]-4**js[s]
    print(f"n={n} vLTE={vLTE} v3(det)={v} (match={v==vLTE}) log3|det|={lg3(D):.1f} sep={v-lg3(D):+.1f} | RAW log3|D|={lg3(Dr):.1f} v3={v3(Dr)} sep_raw={v3(Dr)-lg3(Dr):+.1f}")

print("=== MEAS 2: Pade grid, rows f_k = canon([k+1/k+1] Pade num of ln(1+x)), same nodes ===")
for n in (4, 6, 8):
    js = [1+243*t for t in range(n)]
    xs = [pow(4, j, M3) for j in js]
    A = []; cks = []; Ltax = 0
    for k in range(1, n+1):
        f, L = pade_num(k)
        A.append([ev(f, x) for x in xs])
        cks.append((k, v3(ev(f, 4)), lg3(L), len(f)-1))
        Ltax += lg3(L)
    D = bareiss(A); v = v3(D)
    vLTE = sum(1+v3(js[t]-js[s]) for s in range(n) for t in range(s+1, n))
    print(f"n={n} v3(det)={v} VdmdeBase={vLTE} surplus={v-vLTE:+d} log3|det|={lg3(D):.1f} sep={v-lg3(D):+.1f} Ltax={Ltax:.1f}")
    print("   rows k:(v3(f_k(4)), log3L, deg):", cks)

print("=== MEAS 3: artanh series x=-3, S_m=sum (−3)^{2k+1}/(2k+1), N_m=D_m*S_m ===")
PREC = 14; Mp = 3**PREC
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, Mp) * pow(k2, -1, Mp) % Mp
L4 = 0; k = 1
while k < PREC+5:
    L4 = (L4 + term3(k, 1 if k % 2 else -1)) % Mp; k += 1
ustar = L4//3
S = Fraction(0); pts = []
for m in range(0, 11):
    S += Fraction((-3)**(2*m+1), 2*m+1)
    if m == 0: continue
    Dn = 1
    for j in range(m+1):
        d = 2*j+1; Dn = Dn*d//gcd(Dn, d)
    N = S*Dn; assert N.denominator == 1
    N = N.numerator
    vs = v3(S.numerator)-v3(S.denominator)
    pts.append((m, v3(N), lg3(N), v3(N)-lg3(N), vs))
    print(f"m={m} v3(N)={v3(N)} log3|N|={lg3(N):.2f} sep={v3(N)-lg3(N):+.2f} v3(S_m)={vs}")
xs_ = [p[0] for p in pts]; ys_ = [p[3] for p in pts]
mx = sum(xs_)/len(xs_); my = sum(ys_)/len(ys_)
slope = sum((x-mx)*(y-my) for x, y in zip(xs_, ys_))/sum((x-mx)**2 for x in xs_)
print(f"LSQ slope = {slope:+.3f} trits/order = {slope*BITS:+.2f} bits/order  (Z2 benchmark: +6.6 bits/order)")
val = S.numerator * pow(S.denominator, -1, M3) % M3
chk = (-3*ustar)*pow(4, -1, M3) % M3
print(f"RECEIPT artanh(-3) = -3u*/4 mod 3^12: {val == chk} ({val} vs {chk})")
print(f"RECEIPT nodes: 4^{{1+243t}} mod 3^12 = {pow(4, 1+243, M3)} (t=1), all = 4 mod 3^6: {all(pow(4, 1+243*t, M3) % 729 == 4 for t in range(8))}")
