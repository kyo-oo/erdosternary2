#!/usr/bin/env python3
# M15 fix: extinction-champion definition (DOSSIER) + digit string check
import time
def v2i(x): return (x & -x).bit_length() - 1
def v3i(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v

PREC = 41; M3 = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M3) * inv(k2, M3) % M3
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3; k += 1
ustar = L4 // 3
ds = []; t = ustar
for _ in range(41): ds.append(t % 3); t //= 3
mine = "".join(map(str, ds))
dossier = "121022010212101121000120012010002120112102000111102110102201"
print("mine   :", mine)
print("dossier:", dossier)
print("len mine", len(mine), "len dossier", len(dossier))
# find first mismatch
for i, (a, b) in enumerate(zip(mine, dossier)):
    if a != b:
        print("first mismatch at digit", i, ":", a, b); break
else:
    print("agree on overlap", min(len(mine), len(dossier)))

LEVEL = 32; MC = 3**LEVEL; uc = ustar % MC
def clean3(j):
    t = (j * uc) % MC; l = 0
    while t:
        if t % 3 > 1: return l
        t //= 3; l += 1
    return l
# extinction champions: min j with level(j) == w exactly
t0 = time.time()
lev = {}
for j in range(1, 500001):
    lev[j] = clean3(j)
print("scan %.1fs" % (time.time()-t0))
ext = {}
for j in range(1, 500001):
    w = lev[j]
    if w not in ext: ext[w] = j   # ascending j: first j with extinction at w
dossier_ext = {20:2037,21:6111,22:4111,23:12333,24:36999,25:10363,26:31089,
               27:5215,28:15645,29:46935,30:140805}
print("extinction champions match DOSSIER w=20..30:",
      all(ext.get(w) == dossier_ext[w] for w in dossier_ext))
print("  w     j  v2(j) v2(j(4^j-1)) pop bitlen  j/1.5^w  =3*ext(w-1) v3 mod16 odd")
prim = []
for w in sorted(ext):
    j = ext[w]
    prev = w-1 in ext and j == 3*ext[w-1]
    if v3i(j) == 0: prim.append((w, j))
    print("%3d %7d %5d %12d %4d %5d %9.3f %7s %4d %5d %4s" %
          (w, j, v2i(j), v2i(j*(4**j-1)), bin(j).count('1'), j.bit_length(),
           j/1.5**w, prev, v3i(j), j % 16, j % 2 == 1))
print("all extinction champions w>=5 odd:",
      all(ext[w] % 2 == 1 for w in ext if w >= 5))
print("even extinction champions:", [(w, ext[w]) for w in ext if ext[w] % 2 == 0])
print("primitive extinction champs (v3=0), w>=15:", [(w,j) for w,j in prim if w >= 15])
