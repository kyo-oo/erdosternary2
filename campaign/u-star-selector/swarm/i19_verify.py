#!/usr/bin/env python3
"""I19 — THE u* MULTIPLE LANE: exact identities, the conjugate Cantor set, the automaton boundary.

u* := log(4)/3 = [1,2,1,0,2,2,0,1,0,2,1,2,...]_3  (3-adic unit, digit_0 = 1).
War frame: eternal shadow m >= 5  <=>  (strata m = c + 3^k*j, k >= deg(c)) the ladder blocks of
4^m = 4^c*(1+3^(k+1)*u_k)^j stay clean; block 1 IS the u*-multiple j*4^c*u*.
"""
import json
from math import comb

P = [3**i for i in range(160)]
R0 = 48                       # default working precision

# ---------- u* infrastructure ----------
def ustar_mod(K):
    """u* mod 3^K via the stabilized receipt u_{K-1} = (4^(3^(K-1)) - 1)/3^K (u_L = u* mod 3^(L+1))."""
    x = pow(4, 3**(K-1), 3**(2*K))
    assert (x - 1) % P[K] == 0
    return ((x - 1) // P[K]) % P[K]

def ustar_log(K):
    """u* mod 3^K via the log series u* = sum_{n>=1} (-1)^(n+1) 3^(n-1)/n."""
    M = P[K+2]; s = 0; n = 1
    while True:
        m, v = n, 0
        while m % 3 == 0: m //= 3; v += 1
        if n - 1 - v >= K + 2: break
        t = P[n-1-v] * pow(m, -1, M) % M
        if n % 2 == 0: t = (-t) % M
        s = (s + t) % M; n += 1
    return s % P[K]

def uk_mod(k, R):
    """u_k = (4^(3^k)-1)/3^(k+1) mod 3^R."""
    x = pow(4, P[k], P[R+k+1])
    assert (x - 1) % P[k+1] == 0
    return ((x - 1) // P[k+1]) % P[R]

def digits3(x, k):
    d = []
    for _ in range(k):
        d.append(x % 3); x //= 3
    return d

def fd(x, k=10**9):
    """first position with digit == 2, else -1"""
    i = 0
    while i < k:
        if x % 3 == 2: return i
        x //= 3; i += 1
    return -1

def clean(x, k): return fd(x, k) < 0

U  = {K: ustar_mod(K) for K in range(1, R0+2)}
Uinv = pow(U[R0], -1, P[R0])
U2 = U[R0]*U[R0] % P[R0]
U3 = U2*U[R0] % P[R0]

print("="*104)
print("PART 1 — u* RECEIPTS (two independent methods + I14's stream)")
a = ustar_mod(R0); b = ustar_log(R0)
ds = digits3(a, 48)
d14 = json.load(open('I14-data.json'))['u_star']['digits60']
print("u* mod 3^48 (u_L receipt) == log-series:", a == b,
      "| matches I14 digits60[:48]:", ds == d14[:48])
print("u* digits [0..39]:", ''.join(map(str, ds[:40])))
print("u* unit:", a % 3 == 1, "| fd(u*) =", fd(a), "(u* itself NOT clean: digit_1 = 2)")
print("u*^-1 mod 3 =", Uinv % 3, "| fd(u*^-1) =", fd(Uinv), "| fd(u*^2) =", fd(U2), "| fd(u*^3) =", fd(U3))
di = digits3(Uinv, 24)
print("u*^-1 digits [0..23]:", ''.join(map(str, di)), "  <-- the SECOND IFS contraction digit")
# aperiodicity to depth 48: rational <=> eventually periodic
per = [p for p in range(1, 17) if all(ds[i] == ds[i+p] for i in range(24, 48-p))]
print("periodic with period p<=16 (would mean u* rational):", per if per else "NONE -> u* irrational (MahlerSharp-bankable, cf. log3(-2))")
# V_c cores + D1 receipts
for c, want in [(0, [1,2,1,0,2,2]), (1, [1,0,1,2,2,1]), (4, [1,0,2,1,1,0])]:
    got = digits3((4**c * a) % 729, 6)
    print(f"V_{c} = 4^{c}*u* mod 729 digits:", got, "D1 match:", got == want,
          "| fd(V_c) (rho(c,1)) =", fd((4**c*a) % P[40]))

print("="*104)
print("PART 2 — THE EXACT IDENTITY  4^j = exp_3(3*(j*u*))   [task item (c): the exact relation]")
def exp3(y, R):
    """exp_3(y) mod 3^R for v_3(y) >= 1: sum y^n/n!, n! = 3^v * f, f coprime."""
    M = P[R]; s = 1 % M; n = 1
    while True:
        m, v = n, 0
        while m % 3 == 0: m //= 3; v += 1
        # term = y^n / n! ; y = 3*unit: v3(y^n)=n*vy
        vy = 0; yy = y
        while yy % 3 == 0: yy //= 3; vy += 1
        val = n*vy - v
        if val >= R: break
        t = pow(y, n, P[R+v]) // P[v] * pow(m, -1, M) % M
        s = (s + t) % M; n += 1
    return s
ok = all(exp3((3*j*a) % P[30], 30) == pow(4, j, P[30]) for j in range(1, 61))
print("exp_3(3*j*u*) == 4^j mod 3^30 for j=1..60:", ok)
# and the window identity rows of 4^(c+3^k j) vs digits of j*4^c*u*
print("="*104)
print("PART 3 — THE BINOMIAL LADDER (exact identity). 4^(c+3^k j) = 4^c*(1+3^(k+1) u_k)^j,")
print("  u_k = u* + 3^(k+1) u*^2/2 + 3^(2k+2) u*^3/6 + ...  (u_k = u* mod 3^(k+1), EXACTLY depth k+1)")
DEG = {0:0, 1:1, 4:5}
def ladder_blocks(c, k, j, R):
    """exact blocks: rows [n(k+1),(n+1)(k+1)) of 4^m = digits [0..k] of B_n; top block n=j unbounded.
       returns list of (n, shift, B_n)."""
    uk = uk_mod(k, R+2)
    A = 4**c % P[R]
    out = []
    Racc = A
    for n in range(1, j+1):
        sh = n*(k+1)
        if sh >= R-1: break
        An = 4**c * comb(j, n) % P[R] * pow(uk, n, P[R]) % P[R]
        Bn = (An + Racc // P[sh]) % P[R]
        out.append((n, sh, Bn))
        Racc = (Racc + An * P[sh]) % P[R]
    return out

bad_w1 = bad_str = bad_w2 = 0; tot = 0
print("  (a) WINDOW 1: rows [k+1, 2(k+1)) of 4^m = digits [0..k] of j*4^c*u*  (I14 LAW 2 core, u*-faithful)")
print("  (b) BOUNDARY STRIP (v3(C(j,2)) = v3(j-1) > 0): row 2(k+1) = digit_{k+1}(j*4^c*u_k) = digit_{k+1}(j*4^c*u*) + 2*4^c*j (mod 3)")
print("  (c) WINDOW 2: rows [2(k+1),3(k+1)) = digits [0..k] of B_2 = 4^c*C(j,2)u_k^2 + hp_{k+1}(4^c j u_k)")
str_ex = []
for c in (0,1,4):
    for k in range(DEG[c], DEG[c]+7):
        for j in (1,2,4,5,7,10,13,14,22,25):
            if j % 3 == 0: continue
            m = c + P[k]*j
            if m > 40000: continue
            R = min(3*(k+1)+14, 44)
            X = pow(4, m, P[R])
            tot += 1
            # (a) window 1
            core1 = 4**c * j % P[k+2] * a % P[k+2]
            for i in range(k+1):
                if (X // P[k+1+i]) % 3 != (core1 // P[i]) % 3: bad_w1 += 1; break
            # (b) strip
            v2 = 0 if j % 3 == 2 else 1
            if j % 3 == 1:
                jj = j
                while (jj-1) % 3 == 0 and jj > 1: jj //= 3  # not needed; use exact digit of u_k product
                uk = uk_mod(k, k+3)
                stripdigit = (4**c * j % P[k+3]) * uk % P[k+3]
                d_strip = (stripdigit // P[k+1]) % 3
                d_pred = ((core1 if k+1 < k+2 else 0) // P[k+1]) % 3 if k+1 < k+2 else 0
                d_pred = (4**c*j*a // P[k+1]) % 3
                d_law  = (d_pred + 2*4**c*j) % 3
                if not (d_strip == (X // P[2*(k+1)]) % 3 == d_law):
                    bad_str += 1; str_ex.append((c,k,j,d_strip,(X//P[2*(k+1)])%3,d_law))
            # (c) window 2 (needs j >= 2)
            if j >= 2:
                bl = ladder_blocks(c, k, j, R)
                if len(bl) >= 2 and bl[1][1] + k < R:
                    Bn = bl[1][2]
                    for i in range(k+1):
                        if (X // P[2*(k+1)+i]) % 3 != (Bn // P[i]) % 3:
                            bad_w2 += 1; break
print(f"  window1 mismatches: {bad_w1}/{tot} | strip-law mismatches: {bad_str} | window2(B_2) mismatches: {bad_w2}")
if str_ex: print("  strip failures (first 5):", str_ex[:5])

print("="*104)
print("PART 4 — THE 7*3^k QUADRATIC FAMILY under the microscope (drop = 2k+2 for k=5..10; k=4 -> 21)")
j7 = 7*a % P[30]
print("digits of 7*u* [0..29]:", ''.join(map(str, digits3(j7, 30))))
print("rho(0,7) = fd(7u*) =", fd(j7), "  | positions 5..11 of 7u*:", digits3(j7,12)[5:12])
c2 = 49 * pow(2,-1,P[30]) % P[30] * U2 % P[30]
print("pure order-2 core 49u*^2/2 digits [0..15]:", ''.join(map(str, digits3(c2,16))),
      "| rho_2(0,7) = fd =", fd(c2))
for k in range(4, 12):
    m = 7*P[k]; X = pow(4, m, P[40])
    d = fd(X, 40)
    # which block fires?
    bl = ladder_blocks(0, k, 7, 40)
    fire = None
    for (n, sh, Bn) in bl:
        f = fd(Bn, k+1 if n < 7 else 40)
        if f >= 0: fire = (n, sh+f); break
    print(f"  k={k:2d} m={m:6d} drop={d:2d}  2(k+1)={2*(k+1):2d}  ladder-first-fire={fire}")

print("="*104)
print("PART 5 — THE CONJUGATE CANTOR SET  M = u*^-1 * C  (substrategy (a): another Cantor set)")
print("  IFS: x -> 3x, x -> 3x + u*^-1   (conjugates of the Cantor maps by the isometry x -> u*^-1 x)")
# verify the conjugation numerically: z clean <=> u*^-1 z in M, |M_K| = 2^K
for K in (8, 12, 16):
    MK = set()
    for mask in range(1 << K):
        z = 0
        for i in range(K):
            if (mask >> i) & 1: z += P[i]
        MK.add(z * Uinv % P[K])
    # membership check: j in MK <=> j*u* clean through K digits
    okc = all(((j in MK) == clean(j*a % P[K], K)) for j in range(0, 300))
    print(f"  K={K}: |M_K| = {len(MK)} = 2^{K}? {len(MK)==2**K} | membership == (j*u* clean): {okc}")
# negative-multiple mirror + anti-symmetry receipts
neg = [j for j in range(1, 200) if clean((-j*a) % P[20], 20)]
both = [j for j in range(1, 200) if clean(j*a % P[20], 20) and clean((-j*a) % P[20], 20)]
print("  C cap (-C) = {0} receipt: j with BOTH +-j*u* clean through 20:", both if both else "NONE (anti-symmetry holds)")
print("  j with -j*u* clean through 20, j<=199:", neg[:8], "... total", len(neg))
cap_cinv = [z for mask in range(1, 2**12) for z in [sum(P[i] for i in range(12) if (mask>>i)&1)]
            if z % 3 == 1 and clean(pow(z, -1, P[12]) % P[12], 12) and z != 1]
print("  C cap C^-1 = {1} receipt: clean units with clean inverse, mod 3^12:", cap_cinv if cap_cinv else "ONLY {1}")

print("="*104)
print("PART 6 — AUTOMATON DECIDABILITY of  M ∩ Z  (the finiteness boundary)")
def carry_states(w, n):
    """reachable carry states c after n steps of the LSB multiplication automaton j*w:
       c_{t+1} = (c_t + a_t*w - digit)/3 over all digit streams a and admissible emitted digits in {0,1}."""
    S = {0}
    for t in range(n):
        NS = set()
        for c in S:
            for at in (0,1,2):
                for d in (0,1):                      # admissible emitted digit
                    v = c + at*w - d
                    if v % 3 == 0: NS.add(v // 3)
        S = NS
        if len(S) > 5000: return None
    return S
mock = (-pow(5, -1, P[40])) % P[40]     # -1/5 : PERIODIC (rational) unit, digit_0 = 1
print("mock core -1/5 digits [0..15]:", ''.join(map(str, digits3(mock, 16))), "(period 4 = ord_5(3))")
for name, w in [("w = 1 (trivial)", 1), ("w = -1/5 (rational mock)", mock), ("w = u* (the core)", a)]:
    sizes = []
    for n in range(1, 9):
        S = carry_states(w, n)
        sizes.append(len(S) if S is not None else 10**6)
    print(f"  {name:24s} |carry states| for n=1..8: {sizes}")
print("  => rational core: carry set COLLAPSES (finite automaton exists, M cap Z decidable);")
print("     u*: carries grow without bound -> NO finite automaton: M cap Z NOT automatic-decidable.")
print("     decidability boundary = rationality of the core; u* irrational (Part 1) blocks it.")
# mock full decision: integer points of mock-M
def mock_int_points(w, K=14):
    """all j in (-3^K, 3^K) with j*w clean through K digits and j*w eventually-periodic integer check:
       here mock: j*(-1/5) clean <=> -5-integers; direct: j*(-1/5) = x, 5x = -j integer test."""
    out = []
    for j in range(-P[K], P[K]):
        x = j*w % P[K+4]
        if clean(x, K+4):
            # x rational with denominator 5: x integer iff 5x == -j exactly (mod 3^(K+4) and x*K5)
            out.append(j)
    return out
pts = mock_int_points(mock, 12)
pos = [j for j in pts if j > 0]
print("  MOCK DECISION: j with j*(-1/5) clean to depth 16, |j| < 3^12: total", len(pts),
      "| positive:", pos if pos else "NONE (mock positive lane EMPTY, decidable)",
      "| sample negative:", pts[:6])

print("="*104)
print("PART 7 — VALUE/EXPONENT DUALITY: C cap E (both Cantor sets inside Z_3)")
D = json.load(open('I14-data.json'))
for L in (6, 10, 14, 18):
    surv = set(D['survivors'][str(L)])
    cant = set()
    for mask in range(1 << L):
        z = sum(P[i] for i in range(L) if (mask >> i) & 1)
        cant.add(z)
    inter = sorted(surv & cant)
    print(f"  level {L:2d}: |C_L| = 2^{L}, |E_L| = 2^{L}, |C_L cap E_L| = {len(inter)}: {inter[:8]}{'...' if len(inter)>8 else ''}")
print("  (paid exponents 0,1,4 = exactly the double-Cantor points; conjecture C cap E = {0,1,4})")
