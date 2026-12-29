"""I-01 attack on C-AMP: Theorem Q (all v3(j)), Theorems S/S' (quantifiers), T, E, count law."""
import random, sys, time
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-2/I-01")
from lib import *
random.seed(202)
NM = 140
U = ustar_log(NM)
M3 = P3[NM]

def Dfun(n):
    """first position of digit 2 in n u*, or None (below NM digits)."""
    x = n * U % M3
    p = 0
    while x:
        if x % 3 == 2:
            return p
        x //= 3; p += 1
    return None

def quiet_int(x, limit):
    for _ in range(limit):
        if x % 3 == 2:
            return False
        x //= 3
    return True

print("=== (B1) Theorem Q with v = v3(j), oracle ===")
tot = ok = naive_ok = naive_tot = 0
okz = totz = 0
for s in range(1, 7):
    for a in range(0, amax(s) + 1):
        for v in range(0, 7):
            for j0 in (1, 2, 5, 7, 14, 40, 101):
                j = j0 * P3[v]
                K = a + P3[s] * j
                pos = 2 * (s + v) + 2
                digK = oracle_dig(K, pos)
                # c = 4^a j u* ; L_{s+2v+1}
                mm = P3[s + 2 * v + 2]
                c = pow(4, a, mm) * j % mm * (U % mm) % mm
                L = dig(c, s + 2 * v + 1)
                tot += 1; ok += (digK == (L + 2) % 3)
                if v >= 1:
                    naive_tot += 1
                    naive_ok += (oracle_dig(K, 2 * s + 2) == (dig(c, s + 1) + 2) % 3)
                # v = 0: digits at 2s+2+i (i<=s-1) are digits i of floor(c/3^(s+1)) + w,  w = 4^a (j u*)^2 / 2
                if v == 0:
                    mm2 = P3[2 * s + 3]
                    c2 = pow(4, a, mm2) * j % mm2 * (U % mm2) % mm2
                    w = pow(4, a, mm2) * pow(j * (U % mm2), 2, mm2) % mm2 * pow(2, -1, mm2) % mm2
                    x = (c2 // P3[s + 1]) + w
                    D = oracle_digs(K, 3 * s + 2)
                    for i in range(0, s):
                        totz += 1
                        okz += (D[2 * s + 2 + i] == dig(x % P3[s], i))
print("Theorem Q edge digit d_(2(s+v)+2) = (L_(s+2v+1)+2) mod 3: %d / %d" % (ok, tot))
print("   naive formula with L_(s+1) when 3|j: %d / %d  (report says it fails)" % (naive_ok, naive_tot))
print("   v=0 zone digits = digits of floor(c/3^(s+1)) + w (i<=s-1): %d / %d" % (okz, totz))

print("=== (B2) Theorems S, S', T, E on K = 3..200000 ===")
def decomps_formula(K):
    out = []
    kk = K; s = 0
    while kk:
        d = kk % 3
        if s >= 1 and d != 0:
            a = K % P3[s]
            if a <= amax(s):
                out.append((s, a, (K - a) // P3[s]))
        kk //= 3; s += 1
    return out

def decomps_brute(K):
    out = []
    for s in range(1, 20):
        if P3[s] > K: break
        for a in range(0, min(P3[s], K + 1)):
            if (K - a) % P3[s] == 0:
                j = (K - a) // P3[s]
                if j >= 1 and j % 3 != 0 and 4 ** a < P3[s + 1]:
                    out.append((s, a, j))
    return out

t0 = time.time()
okT = 0
for K in range(1, 3001):
    f = sorted(decomps_formula(K)); b = sorted(decomps_brute(K))
    if f != b:
        print("  T VIOLATION", K, f, b)
    else:
        okT += 1
print("Theorem T formula == brute-force decompositions, K=1..3000: %d / 3000" % okT)

cnt = dict(S=0, Sok=0, Sfirst=0, Sfirstok=0, Sp=0, Spok=0, E_bad=0, E9_bad=0, ND_not2mod3=0, nd=0, killed=0, margin_neg=0)
firstS = None
for K in range(3, 200001):
    dec = decomps_formula(K)
    K3 = K % 3
    if K >= 3 and K3 != 2 and not dec: cnt["E_bad"] += 1
    if K % 9 == 2 and K != 2 and not dec: cnt["E9_bad"] += 1
    if not dec:
        cnt["nd"] += 1
        if K3 != 2: cnt["ND_not2mod3"] += 1
        continue
    Dk = oracle_digs(K, 60)
    f2 = Dk.index(2) if 2 in Dk else None
    margin = min(s - (Dfun(pow(4, a, M3) * j % M3) if Dfun(pow(4, a, M3) * j % M3) is not None else 10 ** 9) for (s, a, j) in dec)
    if margin >= 0: cnt["killed"] += 1
    else: cnt["margin_neg"] += 1
    for (s, a, j) in dec:
        d = Dfun(pow(4, a, M3) * j % M3)
        qa = quiet_int(4 ** a, s + 1)
        if d is not None and d <= s:
            cnt["S"] += 1
            cnt["Sok"] += (oracle_dig(K, s + 1 + d) == 2)
            if qa:
                cnt["Sfirst"] += 1
                cnt["Sfirstok"] += (f2 == s + 1 + d)
        else:
            cnt["Sp"] += 1
            cnt["Spok"] += all(Dk[s + 1:2 * s + 2][i] <= 1 for i in range(s + 1))
print("Theorem S: decompositions with D(4^a j) <= s: %d, digit 2 at s+1+D: %d" % (cnt["S"], cnt["Sok"]))
print("Theorem S (first-2 clause), 4^a quiet: %d, first2 == s+1+D: %d" % (cnt["Sfirst"], cnt["Sfirstok"]))
print("Theorem S': decompositions with D(4^a j) > s: %d, no 2 in positions s+1..2s+1: %d" % (cnt["Sp"], cnt["Spok"]))
print("Theorem E: K>=3, K!=2 mod 3, no decomposition: %d ; K=2 mod 9 (K!=2) no decomposition: %d ; ND not = 2 mod 3: %d" % (cnt["E_bad"], cnt["E9_bad"], cnt["ND_not2mod3"]))
print("K=3..2e5: no decomposition %d, killed %d, margin<0 %d  (%.0fs)" % (cnt["nd"], cnt["killed"], cnt["margin_neg"], time.time() - t0))

print("=== (B3) count law #{1<=n<3^t : D(n)>=t} = 2^t - 1, t=1..12 ===")
for t in range(1, 13):
    m = P3[t]
    mark = bytearray(m)
    # E_t by recurrence
    Et = [0]
    base = 1
    for lvl in range(t):
        Et = Et + [e + base for e in Et]
        base *= 3
    for e in Et: mark[e] = 1
    Ut = U % m
    c = 0
    for n in range(1, m):
        if mark[n * Ut % m]:
            c += 1
    print("t=%2d: count %8d, 2^t-1 = %8d, %s" % (t, c, 2 ** t - 1, c == 2 ** t - 1))
# bijection sanity for small t
for t in (5, 8):
    m = P3[t]; Ut = U % m
    print("t=%d: n -> n u* mod 3^t is a bijection: %s" % (t, len({n * Ut % m for n in range(m)}) == m))
