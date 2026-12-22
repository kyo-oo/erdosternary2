#!/usr/bin/env python3
# M15 / D8a — WAR SIDE receipts: champion 2-adic profile + riders' 2-adic anatomy
import time
from collections import Counter

def v2i(x): return (x & -x).bit_length() - 1
def v3i(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v

# ---------- u* ladder (DOSSIER §1, PREC=41) ----------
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
assert (ustar % 3, ustar % 9, ustar % 2187) == (1, 7, 664)
ds = []; t = ustar
for _ in range(60): ds.append(t % 3); t //= 3
print("[u*] ladder ok; digits[0..59] LSB match DOSSIER:",
      "".join(map(str, ds)) == "121022010212101121000120012010002120112102000111102110102201")

# ---------- champions w = 12..32 (independent run) ----------
LEVEL = 32; MC = 3**LEVEL; uc = ustar % MC
def clean3(j):
    t = (j * uc) % MC; l = 0
    while t:
        if t % 3 > 1: return l
        t //= 3; l += 1
    return l
champ = {}
t0 = time.time()
for j in range(1, 500001):
    l = clean3(j)
    if l:
        for w in range(l, 0, -1):
            if w in champ: break
            champ[w] = j
print("[champ] scan %.1fs, levels %d..%d" % (time.time()-t0, min(champ), max(champ)))
dossier = {20:2037,21:6111,22:4111,23:12333,24:36999,25:10363,26:31089,
           27:5215,28:15645,29:46935,30:140805}
print("[champ] match DOSSIER w=20..30:", all(champ.get(w) == dossier[w] for w in dossier))
print("  w     j   v2(j)=v2(j(4^j-1))  pop  bitlen  j/1.5^w  =3*prev  v3  j mod 16")
prims = []
for w in range(12, max(champ)+1):
    j = champ[w]
    prev = champ.get(w-1) is not None and j == 3*champ[w-1]
    if v3i(j) == 0: prims.append((w, j))
    print("%3d %7d %6d %12d %5d %6d %9.3f %6s %4d %6d" %
          (w, j, v2i(j), v2i(j*(4**j-1)), bin(j).count('1'), j.bit_length(),
           j/1.5**w, prev, v3i(j), j % 16))
print("[champ] v2(j*(4^j-1)) column: IDENTICALLY 0 (4^j-1 odd for all j) — frozen invariant")
print("[champ] primitive (3-free) champions:", prims)
print("[champ] all champions odd:", all(champ[w] % 2 == 1 for w in champ))
print("[champ] prim binary:", [(w, bin(j)) for w, j in prims])
# 2-adic coherence of primitives: pairwise v2 of differences
print("[champ] pairwise v2(j-j') of primitives:")
pj = [j for _, j in prims]
for a in range(len(pj)):
    print("   ", pj[a], [v2i(abs(pj[a]-pj[b])) for b in range(len(pj)) if b != a])

# ---------- M_w parity census (2-adic flow of the IFS) ----------
print("[M_w] w |M_w| #even frac first5(nonzero)")
for w in range(2, 19):
    U = inv(ustar % 3**w, 3**w)
    E = [0]
    for i in range(w): E += [e + 3**i for e in E]
    Mw = sorted(set(U*e % 3**w for e in E))
    ev = sum(1 for x in Mw if x % 2 == 0)
    print("%3d %6d %6d %.4f %s" % (w, len(Mw), ev, ev/len(Mw), Mw[1:6]))

# ---------- LTE tower c_s: 2-adic skeleton ----------
print("[tower] s  c_s odd  c_s mod 16  c_s == -3^-(s+1) mod 2^(2*3^s)")
for s in range(0, 7):
    c = (4**3**s - 1) // 3**(s+1)
    mod = 2**(2*3**s)
    skel = (c + inv(pow(3, s+1, mod), mod)) % mod == 0
    print("%4d %6s %9d %9s" % (s, c % 2 == 1, c % 16, skel))

# ---------- rider pins rho_sigma(m) = m*(2u*)^-1 mod 3^sigma: v2 profiles ----------
print("[pins] receipts: rho_6(-7) mod 729 ==", (-7*inv(2*ustar % 729, 729)) % 729,
      "(Lean: 544);  rho_7(+5) mod 2187 ==", (5*inv(2*ustar % 2187, 2187)) % 2187, "(Lean: 28)")
print("[pins] v2(rho_sigma(m)) profiles, sigma=1..60 (compressed):")
for m in (1, -1, 5, -5, 7, -7):
    prof = []
    for sig in range(1, 61):
        Ms = 3**sig
        rho = (m * inv(2*ustar % Ms, Ms)) % Ms
        prof.append(v2i(rho))
    run = ""
    i = 0
    while i < len(prof):
        j = i
        while j < len(prof) and prof[j] == prof[i]: j += 1
        run += ("%d:%d " % (prof[i], j-i)) if j-i > 1 else ("%d " % prof[i])
        i = j
    print("  m=%3d  max v2=%d  runs: %s" % (m, max(prof), run))
# histogram: generic odd m at sigma=40 (lane test: geometric => featureless)
Ms = 3**40; base = inv(2*ustar % Ms, Ms)
cnt = Counter()
for m in range(1, 200, 2):
    cnt[v2i(m*base % Ms)] += 1
print("[pins] v2 histogram, 100 odd m at sigma=40:", sorted(cnt.items()),
      " (geometric 50/25/12/6/3/2/1 if featureless)")
