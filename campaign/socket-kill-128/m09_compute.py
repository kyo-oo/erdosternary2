#!/usr/bin/env python3
# M09 — SK-128 seat D5a: ratio-set anatomy of u* vs the 3-adic Cantor set E. COMPUTE ONLY.
# Every number printed here is the receipt for M09.md.
from collections import Counter

# ---- u* by the DOSSIER §1 ladder (verified recipe) ----
PREC = 65
M = 3 ** PREC
inv = lambda a, m: pow(a, -1, m)

def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * inv(k2, M) % M

L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M; k += 1
ustar = L4 // 3

r20 = ustar % 3**20
print("RECEIPT u* mod 3^20 =", r20, "matches DOSSIER 235352482:", r20 == 235352482)
D60 = "121022010212101121000120012010002120112102000111102110102201"
s60 = ''.join(str((ustar // 3**i) % 3) for i in range(60))
print("RECEIPT u* digits[0..59] match DOSSIER:", s60 == D60)

_EC = {}
def Elist(k):
    if k not in _EC:
        p3 = [3**i for i in range(k)]
        _EC[k] = [sum(((mask >> i) & 1) * p3[i] for i in range(k)) for mask in range(1 << k)]
    return _EC[k]

def cleanrun(x, kmax):
    d = 0
    for i in range(kmax):
        if (x // 3**i) % 3 in (0, 1): d += 1
        else: break
    return d

# ================= P1: E_k + E_k, E_k - E_k mod 3^k =================
print("\n### P1  E_k+E_k and E_k-E_k mod 3^k  (mandate k=2..8; bonus 1,9,10)")
for k in range(1, 11):
    Ek = Elist(k); m = 3**k
    S = Counter(); D = Counter()
    for a in Ek:
        for b in Ek:
            S[(a + b) % m] += 1; D[(a - b) % m] += 1
    print(f"k={k:2d} pairs={len(Ek)**2:8d} |E+E|={len(S):6d}/{m:<7d} full={len(S)==m} "
          f"|E-E|={len(D):6d} full={len(D)==m} rep+=[{min(S.values())},{max(S.values())}] "
          f"rep-=[{min(D.values())},{max(D.values())}]")

# ================= P2: E_k^x . E_k^x mod 3^k =================
print("\n### P2  E_k^x * E_k^x mod 3^k  (mandate k=4..8; bonus 9,10)")
P8 = None
for k in range(4, 11):
    U = [x for x in Elist(k) if x % 3 == 1]
    m = 3**k; P = set()
    for a in U:
        for b in U:
            P.add(a * b % m)
    if k == 8: P8 = P
    print(f"k={k:2d} |U|={len(U):4d} pairs={len(U)**2:6d} |P|={len(P):5d} "
          f"phi(3^k)={2*3**(k-1):5d} principal_units=3^(k-1)={3**(k-1):5d} "
          f"|P|==8*3^(k-3)={8*3**(k-3):5d}: {len(P)==8*3**(k-3)}")
print("P_8 reduced mod 27 (= surviving unit classes):", sorted(x % 27 for x in P8))
print("principal units mod 27 are {1,4,7,10,13,16,19,22,25}; missing:", sorted(set(range(1,27,3)) - {x % 27 for x in P8}))

# ================= P3: ratio table d(n) = clean-depth of n*u*, n<=300 =================
print("\n### P3  ratio table: d(n)=clean-depth of n*u*; k=6..12 + deep run to 60")
DEEP = 60
deep = {n: cleanrun(n * ustar % 3**DEEP, DEEP) for n in range(1, 301)}
for k in range(6, 13):
    full = sorted(n for n in range(1, 301) if min(deep[n], k) == k)
    mx = max(min(deep[n], k) for n in range(1, 301))
    print(f"k={k:2d}: max_n d(n)={mx:2d}  #n fully clean (d(n)=k): {len(full):3d}  n's: {full[:14]}")
def v3f(n):
    s = 0
    while n % 3 == 0: n //= 3; s += 1
    return s
top = sorted(range(1, 301), key=lambda n: (-min(deep[n], 12), -deep[n], n))[:10]
print("TOP-10 at k=12  (d12 | deep run to 60 | v3(n) | ratio-depth r(n)=d-v3(n)):")
for n in top:
    print(f"   n={n:3d}  d12={min(deep[n],12):2d}  deep={deep[n]:2d}  v3={v3f(n)}  r={deep[n]-v3f(n)}")
mx = max(deep.values()); champs = sorted(n for n in deep if deep[n] == mx)
print("OVERALL MAX clean-depth over n<=300:", mx, "at n =", champs)
nb = champs[0]; e = (nb * ustar) % 3**mx
print(f"best e (= n*u* mod 3^{mx}) for n={nb}: {e}  ternary:",
      ''.join(str((e // 3**i) % 3) for i in range(mx - 1, -1, -1)))
nz = [n for n in range(1, 301) if n % 3 != 0]
mz = max(deep[n] for n in nz)
print("max depth restricted to 3-unsigned n (v3=0):", mz, "at n =", [n for n in nz if deep[n] == mz])

# ================= P4: E_k/n mod 3^k, n=2,5,7 =================
print("\n### P4  E_k/n mod 3^k  (k=4..8): census + tree structure")
for n in (2, 5, 7):
    out = []
    for k in range(4, 9):
        m = 3**k; i = inv(n, m)
        S = sorted({e * i % m for e in Elist(k)})
        m0 = 3**(k-1); S0 = {e * inv(n, m0) % m0 for e in Elist(k-1)}
        byred = {}
        for x in S: byred.setdefault(x % m0, []).append(x)
        two2 = all(len(v) == 2 for v in byred.values()) and set(byred) == S0
        difs = {(v[1] - v[0]) % m for v in byred.values()}
        dexp = 3**(k-1) * (i % 3) % m
        ifsok = sorted({3 * e * i % m for e in Elist(k-1)} |
                       {(1 + 3 * e) * i % m for e in Elist(k-1)}) == S
        out.append((k, len(S), len(S) == 2**k, two2, difs == {dexp}, ifsok))
    print(f"n={n}: (k,|E_k/n|,census=2^k,2-to-1 tree,branch=3^(k-1)*(n^-1 mod 3),IFS E/n=3(E/n)|u|(1/n+3(E/n))):")
    for row in out: print("   ", row)
    i9 = inv(n, 9)
    print(f"   E_2/{n} mod 9 = {sorted(e * i9 % 9 for e in Elist(2))}  (E_2 = {Elist(2)}, n^-1 mod 3 = {i9 % 3})")

# ================= VERDICT: u*^-1 in E_k/E_k ? =================
print("\n### VERDICT  u*^-1 mod 3^k in E_k/E_k ?  (k=6..12)")
for k in range(6, 13):
    m = 3**k; ui = inv(ustar % m, m)
    Eset = set(Elist(k))
    hits = [b for b in Elist(k) if b % 3 == 1 and (ui * b) % m in Eset]
    Mres = {0}
    for d in range(1, k + 1):
        md = 3**d; ud = inv(ustar % md, md)
        Mres = {3 * x % md for x in Mres} | {(ud + 3 * x) % md for x in Mres}
    Mk = {ui * e % m for e in Elist(k)}
    inter = Mk & Eset
    units_inter = sum(1 for x in inter if x % 3 == 1)
    print(f"k={k:2d}: |M_k|={len(Mres)} IFS==u*^-1*E_k:{Mres == Mk} |M_k^cap_E_k|={len(inter)} "
          f"(units {units_inter})  u*^-1 in E_k/E_k: {'YES' if hits else 'NO'}  witnesses b: {len(hits)}")
    if k == 12 and hits:
        b = hits[0]; a = ui * b % m
        print(f"    witness pair: a={a}, b={b} (both in E_12), u*^-1 = a/b mod 3^12")
M12 = sorted({inv(ustar % 3**12, 3**12) * e % 3**12 for e in Elist(12)})
print("M_12 (IFS) starts:", M12[:10], " DOSSIER says [0, 7, 21, 63, 97, 189, 265, 291, ...]:",
      M12[:8] == [0, 7, 21, 63, 97, 189, 265, 291])
ui = inv(ustar % 3**20, 3**20)
print("u*^-1 ternary digits[0..11]:", ''.join(str((ui // 3**i) % 3) for i in range(12)),
      " own clean-depth:", cleanrun(ui % 3**12, 12))
