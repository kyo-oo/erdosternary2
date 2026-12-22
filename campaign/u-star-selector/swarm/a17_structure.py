#!/usr/bin/env python3
# A17 — STRUCTURE HUNT: the allowed-j set A_d = u*^-1 * Cantor_d (mod 3^d).
# (1) IFS verification: A_d = (3*A_{d-1} + {0, v}) mod 3^d, v = u*^-1 (EXPLICIT maps);
# (2) translate test: A_d == b + C_d for any b? (mod-9 proof + exhaustive d<=12);
# (3) thirds-profile of A_d vs C_d (equidistribution structure);
# (4) overlap: survivor tree classes (r: 4^r clean rows 0..L) vs A_{L-1}-lifts;
# (5) nu2-profile of the Cantor dust (2-adic second-method data);
# (6) correction ladder: q_i digits, boundary row 2k+2 firing law.
D = 64; M3 = 3**D
U = 1
for r in range(D-1): U = (U + 3**(r+1)*U*U + 3**(2*r+1)*U*U*U) % M3
V = pow(U, -1, M3)
def dgs(x, n): return [(x // 3**p) % 3 for p in range(n)]
def v3(n):
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v

# ---------- (1) IFS ----------
print("== (1) IFS: A_d = v*C_d = (3*A_{d-1} + {0,v}) mod 3^d ==")
prev = {0}
ifs_ok = True
sizes_ok = True
for d in range(1, 17):
    Cr = [0]
    for dd in range(d): Cr = Cr + [c + 3**dd for c in Cr]
    Ad = sorted({(c*V) % 3**d for c in Cr})
    vd = V % 3**d
    Alift = sorted({(3*a + e*vd) % 3**d for a in prev for e in (0, 1)})
    if Ad != Alift: ifs_ok = False; print(f"   d={d}: IFS MISMATCH")
    if len(Ad) != 2**d: sizes_ok = False
    prev = set(Ad)
print(f"   IFS verified d=1..16: {ifs_ok}; |A_d| == 2^d throughout: {sizes_ok}")
print(f"   v = u*^-1 digits: {dgs(V % 3**20, 20)};  v mod 243 = {V % 243}, v mod 729 = {V % 729}")
print(f"   IFS maps: f0(x) = 3x, f1(x) = 3x + v  (offset v = u*^-1; e.g. 3x + {V % 3**6} at depth 6)")

# ---------- (2) translate test ----------
print("== (2) A_d vs translates b + C_d ==")
A2 = [0, 3, 4, 7]; C2 = [0, 1, 3, 4]
none9 = all(sorted({(b+c) % 9 for c in C2}) != A2 for b in range(9))
print(f"   d=2: A_2 = {A2}, C_2 = {C2}; no translate mod 9: {none9} (=> none at ANY d, since translate commutes with mod-9 reduction)")
ok = True
for d in range(2, 13):
    Cr = [0]
    for dd in range(d): Cr = Cr + [c + 3**dd for c in Cr]
    Cd = set(Cr); Ad = set((c*V) % 3**d for c in Cr)
    found = False
    for c in Cr:                        # b must satisfy -b in C_d (0 in b+C_d)
        b = (3**d - c) % 3**d
        if sorted({(a - b) % 3**d for a in Ad}) == sorted(Cd): found = True; break
    if found: ok = False; print(f"   d={d}: translate FOUND b={b}")
print(f"   exhaustive no-translate d=2..12: {ok}")

# ---------- (3) thirds profile ----------
print("== (3) thirds profile |A_d cap third_i| vs C_d's (2^(d-1),0,2^(d-1)) ==")
for d in (6, 9, 12, 15, 16):
    Cr = [0]
    for dd in range(d): Cr = Cr + [c + 3**dd for c in Cr]
    Ad = [(c*V) % 3**d for c in Cr]
    t = 3**(d-1)
    prof = [sum(1 for a in Ad if i*t <= a < (i+1)*t) for i in range(3)]
    profC = [sum(1 for a in Cr if i*t <= a < (i+1)*t) for i in range(3)]
    print(f"   d={d}: A thirds {prof}   C thirds {profC}")

# ---------- (4) tree classes vs A-lifts ----------
print("== (4) survivor tree (r: 4^r clean rows 0..L) vs A_{L-1}-lifts ==")
for L in range(1, 13):
    Mod = 3**(L+1)
    tree = []
    cur = 1 % Mod
    for r in range(3**L):
        if cur < 3**(L+1) and all((cur // 3**p) % 3 <= 1 for p in range(L+1)): tree.append(r)
        cur = (cur*4) % Mod
    Cr = [0]
    for dd in range(L-1): Cr = Cr + [c + 3**dd for c in Cr]
    Alifts = set()
    for a in {(c*V) % 3**(L-1) for c in Cr}:
        Alifts.add(a); Alifts.add(a + 3**(L-1))
    inter = len(Alifts & set(tree))
    print(f"   L={L}: |tree|={len(tree)} |A-lifts|={len(Alifts)} overlap={inter} ({inter/2**L:.3f})")

# ---------- (5) nu2 profile of the Cantor dust ----------
print("== (5) max nu2 over clean D-digit integers (the 2-adic second-method data) ==")
import itertools
print("   D : max_nu2 @ argmax : shadow-line 2m with 4^m<3^D (m=floor(D/1.262)) : ratio")
best_list = []
for Dd in range(1, 23):
    best, barg = 0, 0
    Cr = [0]
    for dd in range(Dd): Cr = Cr + [c + 3**dd for c in Cr]
    for c in Cr:
        n2 = (c & -c).bit_length()-1
        if n2 > best: best, barg = n2, c
    m = int(Dd/1.262)
    print(f"   {Dd:2d} : {best:2d} @ {barg:12d} : 2m={2*m} : {best/(2*m) if m else 0:.2f}")
    if best >= 8: best_list.append((best, barg, Dd))
print(f"   clean integers with nu2>=8, D<=22: {best_list}")

# ---------- (6) correction ladder ----------
print("== (6) correction ladder ==")
# q_i = digit_0((j*u*)^i * 3^a_i / i!) for i>=2, a_i = v3(i!)  (t = j mod 3 in {1,2})
def q_i(j, i):
    # value mod 3: (j*u*)^i has digit_0 = (j%3)^i (u* digit_0 = 1); divide by i!/3^a
    m = 1
    for x in range(2, i+1):
        while x % 3 == 0: x //= 3
        m = (m*x) % 3
    return ((j % 3)**i * pow(m, -1, 3)) % 3
print("   i, v3(i!), row R_i = i(k+1)-v3(i!), q_i(t=1): ")
for i in range(2, 13):
    fa = 1
    for x in range(2, i+1): fa *= x
    print(f"     i={i:2d}: v3(i!)={v3(fa)}, R_i=k*{i}+{i-v3(fa)}, q_i(t=1)={q_i(1,i)}")
# boundary row 2k+2 firing law: digit = digit_{k+1}(j*u*) + 2 (mod 3), verified on samples
okc = 0; tot = 0
for j in [1, 5, 7, 97, 5215, 822643, 3495775, 7184974]:
    for k in [6, 8, 11, 14]:
        if j % 3 == 0: continue
        E = 3**k*j; DD = 2*k+3
        row = (pow(4, E, 3**DD) // 3**(2*k+2)) % 3
        spine = ((j*U) // 3**(k+1)) % 3
        tot += 1; okc += (row == (spine + 2) % 3)
print(f"   boundary law row 2k+2 = digit_(k+1)(j*u*) + 2 mod 3: {okc}/{tot}")
# digit_0(j^2 u*^2 / 2) == 2 for all 3∤j (direct 3-adic product check, 10^4)
W2 = (U*U % M3) * pow(2, -1, M3) % M3      # u*^2 / 2 in Z_3
okq = sum(1 for j in range(1, 10**4+1) if j % 3 != 0 and (j*j*W2) % 3 == 2)
cnt3 = sum(1 for j in range(1, 10**4+1) if j % 3 != 0)
print(f"   digit_0(j^2*u*^2/2) == 2 for all 3∤j<=1e4: {okq == cnt3}  ({okq}/{cnt3})")
