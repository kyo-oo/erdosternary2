#!/usr/bin/env python3
# A17 — SECOND METHOD (2-adic lane + log-lattice census).
# (A) exactness of the firing-row laws: R_2 exact (certified); test R_3 with tail term;
# (B) second-order stream records rho_2(j) = first dirty digit of j^2*u*^2/2;
# (C) GENERALIZED SOCKET census: N <= 1e6, N ≡ 1 mod 3: depth of log(N)/3 (class cascade);
#     records, nu2-profile, is 4^j special?
# (D) 4^j vs generic: their depths = rho(j); near-power companions in the dust.
D = 64; M3 = 3**D
U = 1
for r in range(D-1): U = (U + 3**(r+1)*U*U + 3**(2*r+1)*U*U*U) % M3
V = pow(U, -1, M3)
U2 = U*U % M3
W2 = U2 * pow(2, -1, M3) % M3
def dgs(x, n): return [(x // 3**p) % 3 for p in range(n)]
def rho_of_t(x, maxd=D):
    r = 0
    for dd in range(maxd):
        if x % 3 == 2: return dd
        x //= 3
    return maxd
def rho(j): return rho_of_t(j*U)
def rho2(j): return rho_of_t(j*j % M3 * W2 % M3) if (j % 3 != 0) else None

# ---------- (A) R_3 firing row: two-term vs three-term predictor ----------
print("== (A) firing rows beyond R_2: is row 3k+2 = digit_{2k+1}(ju*) + q_3 + digit_k(j^2u*^2/2)? ==")
ok3 = tot = 0; ok2 = tot2 = 0
for j in [1, 5, 7, 97, 5215, 822643, 3495775]:
    if j % 3 == 0: continue
    for k in [7, 10, 13]:
        E = 3**k*j
        # R_2 = 2k+2
        DD = 2*k+3
        row2 = (pow(4, E, 3**DD) // 3**(2*k+2)) % 3
        tot2 += 1; ok2 += (row2 == (((j*U)//3**(k+1) % 3) + 2) % 3)
        # R_3 = 3k+2: predictors
        DD = 3*k+3
        P = pow(4, E, 3**DD)
        row3 = (P // 3**(3*k+2)) % 3
        pred2 = (((j*U)//3**(2*k+1) % 3) + 2) % 3                      # spine + q_3
        pred3 = (pred2 + (j*j*W2//3**k) % 3) % 3                       # + tail of corr-2
        tot += 1; ok3 += (row3 == pred3)
        if tot <= 6:
            print(f"   j={j} k={k}: row(3k+2)={row3} pred(spine+q3)={pred2} pred(+tail)={pred3}")
print(f"   R_2 law: {ok2}/{tot2};  R_3 with tail term: {ok3}/{tot}")

# ---------- (B) second-order stream records ----------
print("== (B) rho_2(j) = clean depth of j^2*u*^2/2, top j's of the first-order census ==")
for j in [3495775, 7184974, 8627272, 5215, 822643, 97, 7]:
    print(f"   j={j}: rho={rho(j)}, rho_2={rho2(j)}")

# ---------- (C) generalized socket census: log(N)/3 clean, N<=1e6, N≡1 mod 3 ----------
print("== (C) generalized socket: depth of log(N)/3 for integer N≡1 mod 3, N<=1e6 ==")
def exp3(y, N):
    Mod = 3**N
    u = (y//3) % Mod
    total = 1 % Mod; a = 0; unit = 1 % Mod; pu = 1 % Mod
    for i in range(1, 3*N+2):
        jj = i
        while jj % 3 == 0: jj //= 3; a += 1
        unit = unit*jj % Mod
        pu = pu*u % Mod
        e = i-a
        if e >= N: continue
        total = (total + pow(3, e, Mod)*pu % Mod * pow(unit, -1, Mod)) % Mod
    return total
def log3div(Nx, Prec):   # x = log(Nx)/3 mod 3^Prec via Newton on exp3(3x) = Nx
    x = 0; n = 2
    # seed: solve mod 9 first: exp3(3x) ≡ 1+3x ≡ Nx mod 9
    x = ((Nx-1)//3) % 3
    n = 2
    while n < Prec:
        n2 = min(2*n, Prec+4)
        E = exp3(3*x % 3**(n2+4), n2+4)
        F = (E - Nx) % 3**(n2+4)
        assert F % 3 == 0
        x = (x - (F//3)*pow(E % 3**(n2+3), -1, 3**(n2+3))) % 3**(n2+2)
        n = n2+2
    return x % 3**Prec
# sanity: log(4)/3 == u*
assert log3div(4, 40) == U % 3**40, "log(4)/3 != u*"
# class seed: B = {exp3(3x) mod 3^13 : x clean through 11 with any digit 11}
d0 = 11; Md0 = 3**13
C = [0]
for dd in range(d0): C = C + [c + 3**dd for c in C]
B = set()
for c in C:                       # c clean through 11 (2^11)
    for e2 in range(3):           # digit 11 free (only <12 matters? no: need x clean to 11: digit 11 irrelevant for depth 11; but N mod 3^13 needs x mod 3^12)
        x = c + e2*3**d0
        B.add(exp3(3*x % 3**(Md0 and 14), 14) % Md0)
B = sorted(B)
print(f"   seed classes B (mod 3^13): {len(B)} (expect 3*2^11 = 6144)")
cands = [b for b in B if 4 <= b <= 10**6]
print(f"   candidates N<=1e6: {len(cands)}")
# cascade: for each candidate compute x_N to depth 40, extend depth
recN = (0, None)
rows = []
for Nn in cands:
    x = log3div(Nn, 44)
    dep = rho_of_t(x)   # depth through which log(N)/3 is clean
    rows.append((dep, Nn))
    if dep > recN[0]: recN = (dep, Nn)
rows.sort(reverse=True)
print("   top-12 generalized records (depth of log(N)/3, N<=1e6):")
for dep, Nn in rows[:12]:
    n2 = (Nn & -Nn).bit_length()-1
    # is N a power of 4?
    p4 = 0; t = Nn
    while t % 4 == 0: t //= 4; p4 += 1
    tag = f"4^{p4}" if t == 1 and p4 > 0 else (f"nu2={n2}" if Nn % 2 == 0 else "odd")
    print(f"      N={Nn:8d} depth={dep}  {tag}")
# 4^j placement: depths of log(4^j)/3 = rho(j) for j<=9
print("   cross-check: depth(log(4^j)/3) = rho(j):",
      all(rho_of_t(log3div(4**j, 44)) == rho(j) for j in range(0, 10)))
# nu2 profile: average depth by nu2 class
import statistics
ev = [d for d, n in rows if n % 2 == 0]; od = [d for d, n in rows if n % 2 == 1]
print(f"   mean depth: even N: {statistics.mean(ev):.2f} (n={len(ev)}), odd N: {statistics.mean(od):.2f} (n={len(od)})")
hi = [(d, n) for d, n in rows if d >= 15]
print(f"   survivors depth>=15: {len(hi)}; of which even: {sum(1 for d,n in hi if n%2==0)}; max nu2 among them: {max([(n & -n).bit_length()-1 for d,n in hi], default=0)}")
