#!/usr/bin/env python3
# M13 (D7a model theory) receipts — dual-engine, self-contained.
# Every number cited in M13.md is produced here.
import random
random.seed(12345)

PREC = 131
M131 = 3 ** PREC

def term3(k, sign):           # sign*3^k/k with 3s factored out of k
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M131) * pow(k2, -1, M131) % M131

L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M131; k += 1
USTAR = L4 // 3               # u* = log(1+3)/3, exact mod 3^130

def digits3_ls(n, L):         # LSB-first digits
    d = []
    for _ in range(L):
        d.append(n % 3); n //= 3
    return d

print("== [1] u* head receipts ==")
print("u* mod 3^20 =", USTAR % 3**20, "(dossier: 221734132)")
print("u* mod 9 =", USTAR % 9, "(=7);  u* mod 2187 =", USTAR % 2187, "(=664)")
d60 = digits3_ls(USTAR % 3**60, 60)
print("digits[0..59] =", "".join(map(str, d60)))

def udigit(j, w):             # digit w of j*u*, level-local: needs u* mod 3^(w+1)
    m = 3 ** (w + 1)
    return ((USTAR % m) * j % m // 3 ** w) % 3

def clean(j, w):              # digits 0..w of j*u* all in {0,1}
    return all(udigit(j, v) <= 1 for v in range(w + 1))

print("\n== [2] LEVEL-LOCALITY: udigit(j,w) depends only on j mod 3^(w+1) ==")
ok = True
for _ in range(3000):
    j = random.randrange(1, 10**9); w = random.randrange(0, 30)
    r = j % 3 ** (w + 1)
    j2 = r + random.randrange(0, 2000) * 3 ** (w + 1)
    if udigit(j, w) != udigit(j2, w): ok = False; print("VIOLATION", j, w)
print("level-locality: 3000/3000 =", ok)

print("\n== [3] MODULARITY: clean(j,w) <=> j mod 3^(w+1) in Mset(w+1) ==")
def cantor_d(d):              # residues mod 3^d with digits<=1
    return sorted(reduce_c(c, d) for c in range(3**d))if False else None
def reduce_c(c, d): return c
# Mset(d) = u*^{-1} * Cantor_d mod 3^d (banked def, GSTUSTARSocket.Mset)
def Mset(d):
    m = 3 ** d
    uinv = pow(USTAR % m, -1, m)
    C = [x for x in range(m) if all(t <= 1 for t in digits3_ls(x, d))]
    return sorted(uinv * c % m for c in C)

ok = True
for w in range(0, 11):
    d = w + 1; m = 3 ** d
    uinv = pow(USTAR % m, -1, m)
    S = set(uinv * c % m for c in range(m)
            if all(t <= 1 for t in digits3_ls(c, d)))
    assert len(S) == 2 ** d, (d, len(S))
    for j in list(range(0, 3000)) + [random.randrange(1, 10**8) for _ in range(200)]:
        if clean(j, w) != ((j % m) in S): ok = False; print("VIOLATION", j, w)
print("clean_modular (j<3000 + 200 rand x 11 levels): ", ok)
print("census |M_d| = 2^d verified d=1..11;  M_12 head:", Mset(12)[:8])

print("\n== [4] champion spot-checks (dossier/banked) ==")
def death(j):
    w = 0
    while udigit(j, w) != 2: w += 1
    return w
for j, D in [(7, 14), (679, 19), (2037, 20), (12333, 23)]:
    print(f"D({j}) = {death(j)} (banked {D})", "OK" if death(j) == D else "MISMATCH")

print("\n== [5] clean(1,w): the u*-stream itself is dirty from w=1 ==")
print("digit_1(u*) =", udigit(1, 1), " -> clean(1,w) false for all w>=1:",
      all(not clean(1, w) for w in range(1, 40)))
print("first dirty digit of u*:", death(1))

print("\n== [6] PER-LEVEL MINIMAL DFA SIZES (padded MSB-first, alphabet {0,1,2}) ==")
print("language L_S,d = {sigma : val(sigma) mod 3^d in S}; DFA = residue tracker; minimize.")

def minimal_dfa(S, d):
    # states 0..3^d-1 = residue r; delta(r,c) = (3r+c) mod 3^d; accept iff r in S
    m = 3 ** d
    Sset = set(S)
    # partition refinement (Hopcroft-style simple): start classes = acc / non-acc
    cls = [0 if r in Sset else 1 for r in range(m)]
    ncls = 2
    while True:
        # signature of state = (cls[r], cls[delta(r,0)], cls[delta(r,1)], cls[delta(r,2)])
        sig = {}
        new = []
        for r in range(m):
            s = (cls[r], cls[(3*r) % m], cls[(3*r+1) % m], cls[(3*r+2) % m])
            if s not in sig: sig[s] = len(new); new.append(0)
            new.append(0)
            new[sig[s]] = 0
        # rebuild properly
        sig = {}
        cls2 = [0]*m
        for r in range(m):
            s = (cls[r], cls[(3*r) % m], cls[(3*r+1) % m], cls[(3*r+2) % m])
            if s not in sig: sig[s] = len(sig)
            cls2[r] = sig[s]
        if len(set(cls2)) == len(set(cls)):
            return len(set(cls2))
        cls = cls2

def Eset(d):
    m = 3 ** d
    return [x for x in range(m) if all(t <= 1 for t in digits3_ls(x, d))]

def mult3(d):                # the "multiples of 3^d" language: control
    return [0]

rows = []
for d in range(1, 12):
    sE = minimal_dfa(Eset(d), d)
    sM = minimal_dfa(Mset(d), d) if d <= 10 else None
    sZ = minimal_dfa(mult3(d), d)
    rows.append((d, 3**d, sE, sM, sZ))
    print(f"d={d:2d}  3^d={3**d:7d}  minDFA(E_d)={sE:5d}  minDFA(M_d)={str(sM):>8s}  minDFA(3^d Z)={sZ}")

print("\n(if M_d sizes track 3^d => no sub-exponential per-level presentation;)")
print("(E_d linear = sliding window; 3^d Z linear = trailing-zero counter)")
