# S18 — p-adic thickness of E: gap census, tau, failed gap lemma, honest criterion
# All numbers machine-checked per DOSSIER rules. Python: /home/z/.venv/bin/python3
import time
t0 = time.time()
K = 14
POW = [3**i for i in range(K + 3)]

def log(*a):
    print(*a, flush=True)

# ---------- u* ladder (DOSSIER recipe) ----------
def ustar(prec):
    M = 3**prec; L4 = 0
    for k in range(1, prec + 6):
        v = 0; k2 = k
        while k2 % 3 == 0: k2 //= 3; v += 1
        t = pow(3, k - v, M) * pow(k2, -1, M) % M
        L4 = (L4 + (t if k % 2 else -t)) % M
    return L4 // 3
U = ustar(16)                      # u* mod 3^15
assert (U % 3, U % 9, U % 2187) == (1, 7, 664)
log("u*: mod3=1, mod9=7, mod2187=664 OK (DOSSIER ladder)")

# ---------- clean sets E_k ----------
ES = [None] * (K + 1)
E = {0}
ES[0] = frozenset(E)
for k in range(1, K + 1):
    E = E | {x + POW[k-1] for x in E}
    ES[k] = frozenset(E)
assert all(len(ES[k]) == 2**k for k in range(1, K + 1))

# ---------- gap census: maximal complement balls in Z/3^k ----------
def brute_census(A, k):
    As = [None] * (k + 1)
    for d in range(1, k + 1):
        As[d] = frozenset(y % POW[d] for y in A)
    cnt = {}; seen = set()
    for y in range(POW[k]):
        if y in A: continue
        s = 1
        while y % POW[s] in As[s]: s += 1   # first uncovered scale = maximal gap ball
        c = y % POW[s]
        if (s, c) not in seen:
            seen.add((s, c)); cnt[s] = cnt.get(s, 0) + 1
    return cnt

log("\n=== PART 1: GAP CENSUS OF E ===")
for k in (10,):
    c = brute_census(ES[k], k)
    assert c == {s: 2**(s-1) for s in range(1, k + 1)}
c14 = brute_census(ES[14], 14)
assert c14 == {s: 2**(s-1) for s in range(1, 15)}
log("k=10 brute: OK; k=14 brute: OK")
log("census k=14: size 3^s -> mult:", [c14[s] for s in range(1, 15)])
log("total gaps %d = 2^14-1; complement %d = 3^14-2^14" %
    (sum(c14.values()), POW[14] - 2**14))
assert sum(v * POW[14-s] for s, v in c14.items()) == POW[14] - 2**14

# real-order mirror: consecutive-point diffs of E_14 in [0,3^14)
srt = sorted(ES[K]); diffs = {}
for a, b in zip(srt, srt[1:]):
    d = b - a; diffs[d] = diffs.get(d, 0) + 1
exp_mirror = {1: 2**(K-1)}
for j in range(1, K):
    exp_mirror[(POW[j] + 1) // 2] = 2**(K-1-j)
assert diffs == exp_mirror, diffs
log("real-order mirror k=14: diff d_j=(3^j+1)/2 mult 2^(13-j):", {d: diffs[d] for d in sorted(diffs)})

# thickness per-side: EVERY gap ball of E (all 4095 at k=12) flanked by 2 E-full sibling balls
for k in (12,):
    tot = 0; ok = True
    for s in range(1, k + 1):
        for p in ES[s-1]:                     # clean prefix, gap ball c=p+2*3^(s-1) (size 3^s)
            c0 = p; c1 = p + POW[s-1]         # the two flanks (digit s-1 = 0 / 1)
            for ci in (c0, c1):
                if ci not in ES[k]: ok = False
                if s < k and (ci + POW[s]) not in ES[k]: ok = False   # hull(E^flank)=flank
            tot += 1
    assert ok and tot == 2**k - 1
log("tau(E): all 4095 gaps k=12: both flanks E-full at gap scale -> per-side tau = 1 EXACTLY at every gap")

# ---------- PART 2: E/n isometric copies: same census ----------
log("\n=== PART 2: tau(E/n) = 1 (isometry), M_oo receipts ===")
def census_of_unit_image(n, k):
    a = pow(n, -1, POW[k])
    A = frozenset(a * e % POW[k] for e in ES[k])
    assert len(A) == 2**k
    return brute_census(A, k), A
for n in (2, 7, 16):
    c, _ = census_of_unit_image(n, 12)
    assert c == {s: 2**(s-1) for s in range(1, 13)}
    log("gap census of E/%d at k=12: identical (size 3^s -> 2^(s-1)) OK" % n)
aU = pow(U % POW[12], -1, POW[12])
M12 = frozenset(aU * e % POW[12] for e in ES[12])
assert sorted(M12)[:8] == [0, 7, 21, 63, 97, 189, 265, 291]
log("M_12 = u*^-1*E_12 starts [0,7,21,63,97,189,265,291] OK (DOSSIER IFS)")
cM = brute_census(M12, 12)
assert cM == {s: 2**(s-1) for s in range(1, 13)}
log("gap census of M_oo at k=12: identical -> tau(M_oo) = 1 (receipt)")
Md = {0}
for d in range(1, 13):
    ad = aU % POW[d]
    Md = {3*m % POW[d] for m in Md} | {(ad + 3*m) % POW[d] for m in Md}
    assert len(Md) == 2**d
assert Md == M12
log("IFS M=3M |^ (u*^-1+3M): census 2^d exact d=1..12, closes on M_12 OK")

# ---------- PART 3: the FAILED gap lemma ----------
log("\n=== PART 3: COUNTEREXAMPLES ===")
# (a) wholly disjoint thick pair: B = 2 + 3E
for d in range(1, 13):
    Bd = {(2 + 3*f) % POW[d] for f in ES[d-1]}
    assert ES[d] & Bd == set() and len(Bd) == 2**(d-1)
log("E cap (2+3E) = EMPTY at every level d<=12; B confined to ball 2+3Z_3 (tau_merged(B)=1, tau_merged(E)=3: product 3>1, still disjoint) -> naive merged gap lemma FALSE")

# (b) ratio family: E cap E/n = {0} exactly for n = 2 mod 3
for n in (2, 5, 8, 11, 14, 17, 20):
    for d in range(1, 15):
        S = [x for x in ES[d] if (n * x) % POW[d] in ES[d]]
        assert S == [0], (n, d, S)
log("E cap E/n = {0} EXACTLY (all common residues = 0) for n in {2,5,8,11,14,17,20}, d<=14: unit census u_d = 0 at EVERY depth (descent proof: x=3y reduces, v3(x)=infty)")

# (c) crossing multiplier census K_d = {n unit : exists unit x, x and nx in E_d}
log("\n=== PART 4: WHEN DOES DIGIT-CROSSING HOLD? ===")
for d in range(1, 10):
    Kd = set()
    for x in ES[d]:
        if x % 3 != 1: continue
        xi = pow(x, -1, POW[d])
        for e in ES[d]:
            if e % 3 == 1:
                Kd.add(e * xi % POW[d])
    assert Kd == set(range(1, POW[d], 3)), d
log("K_d = {n mod 3^d : E cap E/n has a UNIT witness} = 1+3Z mod 3^d EXACTLY, d=1..9")
log("   -> digit-crossing for (E,E/n) <=> n = 1 mod 3 : ONE ternary digit decides (Koenig lifts level-witnesses to Z_3 points)")

# D(n) survival depth census, n<=121
alive1 = dead2 = 0
for n in range(1, 122):
    if n % 3 == 0: continue
    D = 0
    for d in range(1, 13):
        if any(x % 3 == 1 and (n * x) % POW[d] in ES[d] for x in ES[d]):
            D = d
        else:
            break
    if n % 3 == 1:
        assert D == 12; alive1 += 1
    else:
        assert D == 0; dead2 += 1
log("survival census n<=121 (81 units): all 41 n=1 mod 3 alive at d=12/12; all 40 n=2 mod 3 dead at d=1 (u_1=0)")

# ---------- PART 5: honest gap lemma + pair-IFS = S17's object ----------
log("\n=== PART 5: HONEST LEMMA + PAIR-IFS (socket pair n=u*) ===")
cd, ud = [], []
for d in range(1, K + 1):
    nd = U % POW[d]
    S = [x for x in ES[d] if (nd * x) % POW[d] in ES[d]]
    cd.append(len(S)); ud.append(sum(1 for x in S if x % 3 == 1))
log("c_d = |E_d cap M_d|, d=1..14:", cd)
log("u_d (unit witnesses):       ", ud)
beta = [round(cd[i+1] / cd[i], 3) for i in range(len(cd)-1)]
log("branching beta_d = c_{d+1}/c_d:", beta, " (independent-copy pred 4/3 = 1.333)")
# pair-IFS tree-lift identity: S_{d+1} = children of S_d
for d in range(1, K):
    nd1 = U % POW[d+1]
    Sn = [x for x in ES[d] if (U % POW[d] * x) % POW[d] in ES[d]]
    kids = set()
    for x in Sn:
        for t in (0, 1):
            y = x + t * POW[d]
            if y in ES[d+1] and (nd1 * y) % POW[d+1] in ES[d+1]:
                kids.add(y)
    assert kids == set(x for x in ES[d+1] if (nd1 * x) % POW[d+1] in ES[d+1])
log("pair-IFS tree-lift identity S_{d+1} = lift(S_d): verified d=1..13 (S17's survival object = the common-residue tree)")
for n in (7, 16):
    for d in range(1, 11):
        assert any(x % 3 == 1 and (n * x) % POW[d] in ES[d] for x in ES[d])
log("spot: n=7 (witness x=4: 28=1001_3 clean), n=16: unit witnesses alive d<=10 (crossing)")

log("\nTOTAL TIME %.1fs" % (time.time() - t0))
