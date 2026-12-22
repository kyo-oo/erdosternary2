#!/usr/bin/env python3
# M09 / D5a stage 1: fractal arithmetic census of E in Z_3.
import sys, time
from collections import Counter

def log(*a):
    print(*a, flush=True)

PREC = 210
M = 3 ** PREC

def inv(a, m): return pow(a, -1, m)

# ---- u* ladder (dossier recipe, exact) ----
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0:
        k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * inv(k2, M) % M

L4 = 0
for k in range(1, PREC + 5):
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M
ustar = L4 // 3
assert L4 % 3 == 0
assert ustar % 9 == 7 and ustar % 27 == 16 and ustar % 2187 == 664

def digs(x, k):
    d = []
    for _ in range(k):
        d.append(x % 3); x //= 3
    return d

ds60 = ''.join(map(str, digs(ustar, 60)))
assert ds60 == "121022010212101121000120012010002120112102000111102110102201", ds60
log("[u*] OK: 7 mod 9, 16 mod 27, 664 mod 2187; 60 digits match dossier")

def clean(x, k):
    for _ in range(k):
        if x % 3 == 2: return False
        x //= 3
    return True

def Elist(k):
    out = [0]
    for i in range(k):
        p = 3 ** i
        out = [x + d * p for x in out for d in (0, 1)]
    return out

uinv = inv(ustar, M)

t0 = time.time()
# ---- membership distances of u*, u*^-1 to E ----
def depth_in_E(x):
    a = 0
    while a < 60 and clean(x % 3 ** (a + 1), a + 1):
        a += 1
    return a
du  = depth_in_E(ustar)
dui = depth_in_E(uinv)
log("[dist] max a with u* mod 3^a in E_a =", du, "(u* mod 27 =", ustar % 27, digs(ustar % 27, 3), ")")
log("[dist] max a with u*^-1 mod 3^a in E_a =", dui, "(u*^-1 mod 27 =", uinv % 27, digs(uinv % 27, 3),
    "; mod 9 =", uinv % 9, digs(uinv % 9, 2), ")")

# ---- E+E, E-E, E*E, E/E censuses ----
log("[sum]  k  |E_k+E_k|==3^k  |E_k-E_k|==3^k")
for k in range(3, 9):
    Ek = Elist(k); m = 3 ** k
    S = set((a + b) % m for a in Ek for b in Ek)
    D = set((a - b) % m for a in Ek for b in Ek)
    log("      %d   %s            %s" % (k, len(S) == m, len(D) == m))

k = 6; Ek = Elist(k); m = 3 ** k
cnt = Counter((a + b) % m for a in Ek for b in Ek)
law = all(cnt[z] == 2 ** digs(z, k).count(1) for z in cnt) and len(cnt) == m
log("[sum]  rep-count law r(z)=2^{s_1(z)} at k=6:", law)

log("[prod] k  |E_k*E_k|  formula (3^k+1)/2  set=={0}u{unit-part=1}")
for k in range(3, 11):
    Ek = Elist(k); m = 3 ** k
    P = set(a * b % m for a in Ek for b in Ek)
    tgt = {0}
    for x in range(1, m):
        y = x
        while y % 3 == 0: y //= 3
        if y % 3 == 1: tgt.add(x)
    log("      %d   %6d      %-6d            %s" % (k, len(P), (m + 1) // 2, P == tgt))
log("      [prod] t=%.1fs" % (time.time() - t0))

log("[ratio] k |U_k|=|E_k^x/E_k^x|  == 1+3Z/3^k (principal units)?  [never all units]")
for k in range(2, 11):
    Ek = Elist(k); m = 3 ** k
    Eku = [x for x in Ek if x % 3 == 1]
    assert len(Eku) == 2 ** (k - 1)
    iv = {b: inv(b, m) for b in Eku}
    U = set(a * iv[b] % m for a in Eku for b in Eku)
    tgt = set(range(1, m, 3))
    log("        %d   %-7d        %s   (phi(3^k)=%d, phi/2=%d)" %
        (k, len(U), U == tgt, 2 * m // 3, m // 3))

k = 8; Ek = Elist(k); m = 3 ** k
Eku = [x for x in Ek if x % 3 == 1]
iv = {b: inv(b, m) for b in Eku}
R = set(a * iv[b] % m for a in Ek for b in Eku)
P = set(a * b % m for a in Ek for b in Ek)
log("[ratio] k=8: E_k/(E_k^x) == E_k*E_k :", R == P)
Ek8 = set(Ek)
inU = any((2 * b) % m in Ek8 for b in Eku)
log("[ratio] 2*a in E_8 for some unit a in E_8 :", inU, "(False => 2 notin E/E)")

# ---- M_k census + intersection tree M_k cap E_k ----
log("[tree] k |M_k|==2^k |M_k cap E_k|  ratio to (4/3)^k")
for k in range(4, 19):
    m = 3 ** k
    ui = inv(ustar % m, m)
    Eks = set(Elist(k))
    Mk = [ui * e % m for e in Eks]
    assert len(set(Mk)) == 2 ** k
    inter = Eks.intersection(Mk)
    log("      %d  True       %-7d      %.3f" % (k, len(inter), len(inter) / (4 / 3) ** k))
log("      [tree] t=%.1fs" % (time.time() - t0))

# ---- u*^-1 in E_k/E_k for k=4..14, direct pair search + minimal witness ----
log("[ratio-u*] k  u*^-1 in E_k/E_k?  witness (e1,e2) minimal e1  ratio-check")
for k in range(4, 15):
    m = 3 ** k
    ui = inv(ustar % m, m)
    Eks = set(Elist(k))
    wit = None
    for e1 in sorted(Eks):
        e2 = ui * e1 % m
        if e1 % 3 == 1 and e2 in Eks and e2 != 0:
            wit = (e1, e2); break
    ok = wit is not None
    chk = ok and (wit[0] * inv(wit[1], m)) % m == uinv % m
    log("           %d   %s        e1=%d e2=%d  ratio-check=%s" %
        (k, ok, wit[0] if ok else 0, wit[1] if ok else 0, chk))

# ---- infinite branch of M_inf cap E to depth 45 (Konig tree) ----
W = 45
mW = 3 ** W
uW = ustar % mW
S = {0}
sizes = {}
for kk in range(0, W):
    m1 = 3 ** (kk + 1); pk = 3 ** kk
    S2 = set()
    for x in S:
        for d in (0, 1):
            y = x + d * pk
            if ((y * uW) % m1) // pk <= 1:
                S2.add(y)
    S = S2
    sizes[kk + 1] = len(S)
log("[branch] |M_k cap E_k| tree:", {k: sizes[k] for k in (4, 8, 12, 16, 18, 20, 30, 40, 44, 45)})
log("      [branch] t=%.1fs" % (time.time() - t0))
m18 = 3 ** 18
ui18 = inv(ustar % m18, m18)
Eks18 = set(Elist(18))
direct = Eks18.intersection(ui18 * e % m18 for e in Eks18)
log("[branch] dual check k=18 tree==direct:", sizes[18] == len(direct))

cand = sorted(x for x in S if x % 3 == 1 and (x // 3 ** 44) == 1)
x = cand[0]
e2 = x * uW % mW
log("[witness] x in M_inf cap E (45 digits, LSD first):", ''.join(map(str, digs(x, 45))))
log("[witness] x*u* ({0,1}-only):", ''.join(map(str, digs(e2, 45))))
log("[witness] clean(x,45)=%s clean(x*u*,45)=%s x%%9=%d e2%%9=%d  => u* = (x*u*)/x in E/E" %
    (clean(x, 45), clean(e2, 45), x % 9, e2 % 9))

# ---- gap tree: maximal complement balls ----
ok_all = True
for d in range(1, 13):
    lhs = 3 ** d - 2 ** d
    rhs = sum(2 ** (j - 1) * 3 ** (d - j) for j in range(1, d + 1))
    ok_all = ok_all and (lhs == rhs)
log("[gaps] count identity 3^d-2^d = sum 2^(j-1)3^(d-j), d=1..12:", ok_all)
okh = True
for d in range(1, 10):
    Eks = set(Elist(d))
    hist = Counter()
    for r in range(3 ** d):
        if r in Eks: continue
        pos = 0; y = r
        while y % 3 != 2: y //= 3; pos += 1
        hist[pos] += 1
    okh = okh and all(hist[j - 1] == 2 ** (j - 1) * 3 ** (d - j) for j in range(1, d + 1))
log("[gaps] first-2-position histogram (2^(j-1) balls diam 3^-j per level j), d=1..9:", okh)

log("[coset] E cap (u*^-1 + 3^a Z_3) nonempty iff a <= %d ; E cap (u* + 3^a Z_3) iff a <= %d" % (dui, du))
log("[done] stage1 t=%.1fs" % (time.time() - t0))
