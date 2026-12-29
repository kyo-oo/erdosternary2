# KE-02 Task 1 — THE PATH CLASSIFICATION: the dictionary theorem member-tree <-> exponent-tree,
# the tree-size reconciliation, and the classification of the exponent trees' paths.
# Seat KE-02, Operation 114. Every load-bearing claim: two methods, exact counts, big-int exact.
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KE-02")
from ke02_lib import *

T0 = time.time()
def stamp(): return "  [t+%.1fs]" % (time.time() - T0)

# ============================================================================================
banner("[T1a] THE EXPONENT TREE T_sigma: N_t = #{m mod 3^t : 4^(3m+sigma) quiet mod 3^(t+2)} = 2^t, t<=18, both faces (method 1: children-linear growth)")
for sigma in (0, 1):
    lv, jh, ch = grow_T(sigma, 18)
    for t in range(0, 19):
        assert len(lv[t]) == 2 ** t, (sigma, t, len(lv[t]))
    print("  sigma=%d: N_t = 2^t VERIFIED for all t = 0..18 (growth engine: children-linear law, one modpow per node)%s" % (sigma, stamp()))

banner("[T1a-2] N_t second method (independent brute enumeration of all classes mod 3^t), t <= 11")
for sigma in (0, 1):
    tot = 0
    for t in range(0, 12):
        M = 3 ** (t + 2)
        cnt = 0
        for m in range(3 ** t):
            v = pow(4, 3 * m + sigma, M)
            q = True
            while v:
                if v % 3 == 2: q = False; break
                v //= 3
            if q: cnt += 1
            tot += 1
        assert cnt == 2 ** t, (sigma, t, cnt)
    print("  sigma=%d: brute N_t = 2^t for all t = 0..11 (%d class checks per face)%s" % (sigma, tot, stamp()))

banner("[T1a-3] j* = 2-forced ladder: the first levels are the Cantor tree; deviation census per level")
for sigma in (0, 1):
    lv, jh, ch = grow_T(sigma, 18)
    dev = [(t, jh[t]) for t in range(19) if jh[t][2] != 2 ** t]
    line = " ".join("t%d:[%d,%d,%d]" % (t, jh[t][0], jh[t][1], jh[t][2]) for t in range(0, 13))
    print("  sigma=%d: j*-histogram over survivors (j*=0,1,2) by level:" % sigma)
    print("    " + line)
    print("    first level with j* != 2 somewhere: t=%d ; cumulative non-2 forbidden trits to t=18: %d of %d nodes"
          % (dev[0][0] if dev else -1, sum(jh[t][0] + jh[t][1] for t in range(19)), sum(2 ** t for t in range(19))))

# ============================================================================================
banner("[T1b] THE MEMBER BINARY TREE M_sigma: |M_s| = #{r mod 3^s : 4^sigma r^3 quiet mod 3^(s+1)} = 2^(s-1), s <= 18 (Theorem A tree)")
for sigma in (0, 1):
    lvM = grow_M(sigma, 17)                 # lvM[0] = M_1, lvM[k] = M_{k+1}
    for s in range(1, 19):
        assert len(lvM[s - 1]) == 2 ** (s - 1), (sigma, s, len(lvM[s - 1]))
    print("  sigma=%d: |M_s| = 2^(s-1) VERIFIED for all s = 1..18 (one child of every node dies: Theorem A)%s" % (sigma, stamp()))
banner("[T1b-2] |M_s| second method (brute enumeration), s <= 9")
for sigma in (0, 1):
    for s in range(1, 10):
        M = 3 ** (s + 1); cnt = 0
        for r in range(1, 3 ** s):
            if r % 3 == 0: continue
            v = (4 ** sigma) * (r ** 3) % M
            q = True
            while v:
                if v % 3 == 2: q = False; break
                v //= 3
            if q: cnt += 1
        assert cnt == 2 ** (s - 1), (sigma, s, cnt)
    print("  sigma=%d: brute |M_s| = 2^(s-1) for all s = 1..9%s" % (sigma, stamp()))

# ============================================================================================
banner("[T1c] THE DICTIONARY (THE TREE IDENTITY): m mod 3^t  ->  r = 4^m mod 3^(t+1) is a bijection onto principal units, and T_sigma level t == M_sigma level t+1 EXACTLY")
for sigma in (0, 1):
    lvT, _, _ = grow_T(sigma, 16)
    lvM = grow_M(sigma, 17)
    for t in range(0, 17):
        img = sorted(pow(4, m, 3 ** (t + 1)) for m in lvT[t])
        assert img == lvM[t], (sigma, t)          # SET EQUALITY: exp(T-level t) = M-level t+1
        assert len(set(img)) == len(img)          # injective (ord_{3^(t+1)}(4) = 3^t)
    # also: the image is exactly the principal units at surviving nodes: every M-node is 1 mod 3
    for s in range(1, 18):
        assert all(r % 3 == 1 for r in lvM[s - 1])
    print("  sigma=%d: exp4: T_sigma level t -> M_sigma level t+1 is an EXACT SET EQUALITY for all t = 0..16 (2x17 bijections)%s" % (sigma, stamp()))

# ============================================================================================
banner("[T1d] THE S-TREE (brief's S1_t/S0_t): S_t = 3*mu_3-lifts of M_(t-1); |S_t| = 3*2^(t-2); RECONCILIATION |S_(t+2)| = 3*N_t")
for sigma in (0, 1):
    lvM = grow_M(sigma, 17)                       # M_1..M_18
    # identity construction: S_t = {r + c*3^(t-1) : r in M_(t-1), c in {0,1,2}}
    Slev = {}
    for t in range(2, 19):
        P = 3 ** (t - 1)
        Slev[t] = sorted(r + c * P for r in lvM[t - 2] for c in range(3))
        assert len(Slev[t]) == 3 * 2 ** (t - 2) == 3 * len(lvM[t - 2])
    # mu_3 kernel receipt: the 3 lifts of one class share the cube mod 3^t (all 3 survive or none)
    kchecks = 0
    for t in range(2, 13):
        M = 3 ** t
        for r in lvM[t - 2]:
            c0 = (4 ** sigma * r ** 3) % M
            for c in (1, 2):
                assert (4 ** sigma * (r + c * 3 ** (t - 1)) ** 3) % M == c0
                kchecks += 1
    print("  sigma=%d: S_t = 3-lifts of M_(t-1): mu_3 kernel of the cube map verified on %d lift triples (t<=12)" % (sigma, kchecks))
    # second method: brute enumeration of S_t, t <= 12 (brief definition, 3-!r)
    for t in range(2, 13):
        M = 3 ** t
        cnt = 0
        for r in range(1, 3 ** t):
            if r % 3 == 0: continue
            v = ((4 ** sigma) * (r ** 3)) % M
            q = True
            while v:
                if v % 3 == 2: q = False; break
                v //= 3
            if q: cnt += 1
        assert cnt == len(Slev[t]) == 3 * 2 ** (t - 2), (sigma, t, cnt)
    print("  sigma=%d: brute S_t = 3*2^(t-2) AND = identity construction, all t = 2..12%s" % (sigma, stamp()))
    # THE RECONCILIATION: |S_(t+2)| = 3 * N_t
    lvT, _, _ = grow_T(sigma, 15)
    for t in range(0, 16):
        assert len(Slev[t + 2]) == 3 * len(lvT[t]) == 3 * 2 ** t
    print("  sigma=%d: |S_(t+2)| = 3*N_t EXACTLY for all t = 0..15  (the charter's S_(t+1) vs N_t pairing was off by one level: it mixes the mu_3 factor 3 with a level lag 2)" % sigma)

# ============================================================================================
banner("[T1e] PRINCIPAL FORCING: every F-member (both faces) is 1 mod 3; the four cores' ternary strings")
for sigma in (0, 1):
    m9 = []
    for r in range(9):
        if r % 3 == 0: continue          # 3-divisible classes give cube = 0 mod 27 (trivially quiet): the 3^a lift family
        v = (4 ** sigma) * (r ** 3)
        q = (v % 3 != 2) and ((v // 3) % 3 != 2)     # cube quiet mod 9
        if q: m9.append(r)
    assert m9 == [1, 4, 7], m9
    print("  sigma=%d: 3-free classes mod 9 with cube quiet mod 9: %s  -- all = 1 mod 3 (exhaustive mod 9)" % (sigma, m9))
# level-3 classes (mod 27) with cube quiet mod 27: all 1 mod 3
for sigma in (0, 1):
    lvM = grow_M(sigma, 3)
    assert all(r % 3 == 1 for r in lvM[2])
    print("  sigma=%d: all level-3 member classes (mod 27) are 1 mod 3" % sigma)
# the cores (charter's mid-stream self-correction confirmed: 562 = 202211_3 IS principal)
for c in (562, 7489, 61933, 871070230939):
    assert c % 3 == 1
print("  cores: 562 = %s_3 (charter's 202211 confirmed, = 1 mod 3 PRINCIPAL); 7489 = %s_3; 61933 = %s_3; 871070230939 = %s_3 -- all 1 mod 3"
      % (str3(562), str3(7489), str3(61933), str3(871070230939)))

# ============================================================================================
banner("[T1f] PATH DICTIONARY ON THE KNOWN MEMBERS: nu = log_4(z) determines tree membership; dual membership of the F0 cores")
T = 60
def classify_path(z, T=60):
    nu = log4_class(z, T)
    assert pow(4, nu, 3 ** (T + 1)) == z % 3 ** (T + 1)
    res = {}
    for sigma in (0, 1):
        Y = pow(4, 3 * nu + sigma, 3 ** (T + 2))
        assert Y == ((4 ** sigma) * z ** 3) % 3 ** (T + 2)      # exp homomorphism (exact identity)
        res[sigma] = (quietA(Y) and quietB(Y))                  # path survives through level T+1
    return nu, res

members = []
members.append(("1", 1))
members.append(("4", 4))
for t in range(1, 11): members.append(("repunit r_%d=(3^t-1)/2" % t, (3 ** t - 1) // 2))
for j in range(2, 15): members.append(("3^j+1 (j=%d)" % j, 3 ** j + 1))
members += [("core 562", 562), ("core 7489", 7489), ("core 61933", 61933),
            ("core 871070230939", 871070230939),
            ("562*(3^19+1)", 562 * (3 ** 19 + 1)), ("562*(3^20+1)", 562 * (3 ** 20 + 1))]
print("  %-24s %11s %-6s %-6s | direct F0 direct F1 | path in T_0 path in T_1" % ("member z", "z", "z%3", "z%9"))
for (name, z) in members:
    nu, res = classify_path(z, T)
    d0 = quietA(z ** 3) and quietB(z ** 3)      # FULL integer membership where it fits
    d1 = quietA(4 * z ** 3) and quietB(4 * z ** 3)
    # dictionary consistency: full membership => path membership; and EQUALITY when the cube fits below 3^62
    if d0: assert res[0]
    if d1: assert res[1]
    if z ** 3 < 3 ** 62: assert res[0] == d0, (name, 0)
    if 4 * z ** 3 < 3 ** 62: assert res[1] == d1, (name, 1)
    print("  %-24s %11d %-6d %-6d | %-11s %-11s | %-11s %-11s" %
          (name, z, z % 3, z % 9, d0, d1, res[0], res[1]))
# the shift-cores 3^j+1 are F0 members by the four-block identity (assert the direct receipts)
for j in range(2, 15):
    assert quietA((3 ** j + 1) ** 3) and quietB((3 ** j + 1) ** 3)
print("  [all 3^j+1 (j = 2..14) are F0 members: four-block identity re-verified directly]")
print("  [dictionary receipt: pow(4, 3*nu+sigma, 3^(T+2)) == 4^sigma * z^3 mod 3^(T+2) asserted for every row; the path IS in T_sigma iff the member is in F_sigma (mod 3^62 verified; full membership banked)]")

banner("[T1f-2] the big clean descendants: membership direct (big-int) + path membership through the full span")
for (name, z, sigma, TL) in [("871070230939*(3^78+1)", 871070230939 * (3 ** 78 + 1), 1, 318)]:
    Y = 4 * z ** 3
    assert quietA(Y) and quietB(Y)
    nu = log4_class(z, TL)                             # lift deep enough to cover the cube's span (311)
    assert pow(4, nu, 3 ** (TL + 1)) == z % 3 ** (TL + 1)
    Yc = pow(4, 3 * nu + sigma, 3 ** (TL + 2))        # the face through level TL+1 (span 311)
    assert Yc == (4 * z ** 3) % 3 ** (TL + 2)
    assert quietA(Yc) and quietB(Yc)
    print("  %s: 4*z^3 quiet (two checkers, 311 trits); nu = log_4(z) mod 3^%d; 4^(3*nu+1) quiet through the FULL span: INFINITE PATH of T_1%s" % (name, TL + 1, stamp()))

# ============================================================================================
banner("[T1g] THE CORRIDOR ADDITION LAW: log_4(z1 z2) = nu_1 + nu_2; v_3(log_4(3^j+1)) = j-1 (first trit at position j-1)")
for j in range(2, 15):
    z = 3 ** j + 1
    nu = log4_class(z, 60)
    assert nu % 3 ** (j - 1) == 0 and nu % 3 ** j != 0, (j, nu)
print("  v_3(log_4(3^j+1)) = j-1 VERIFIED for j = 2..14 (a shift-product in member space = trit-shifted addition in exponent space)")
pairs = [("562", 562, 3, 12), ("562", 562, 19, 22), ("562", 562, 20, 23), ("7489", 7489, 5, 10), ("1", 1, 8, 12)]
for (nm, c, j, Tl) in pairs:
    z = c * (3 ** j + 1)
    assert z % 3 == 1
    nu1 = log4_class(c, Tl); nu2 = log4_class(3 ** j + 1, Tl)
    assert pow(4, nu1 + nu2, 3 ** (Tl + 1)) == z % 3 ** (Tl + 1)
    # the descendant path agrees with the core path through trit j-2 (first possible deviation at j-1)
    nu12 = log4_class(z % 3 ** (Tl + 1), Tl)
    assert (nu12 - nu1) % 3 ** (j - 1) == 0 and (nu12 - nu1) % 3 ** j != 0
    print("  %s*(3^%d+1): log_4 = nu_core + nu_(3^j+1); deviation from the core path starts at trit %d (= j-1)" % (nm, j, j - 1))
big = [("562*(3^19+1)", 562, 19, 21), ("562*(3^20+1)", 562, 20, 22), ("871070230939*(3^78+1)", 871070230939, 78, 80)]
for (nm, c, j, Tl) in big:
    z = c * (3 ** j + 1)
    nu1 = log4_class(c, Tl); nu2 = log4_class((3 ** j + 1) % 3 ** (Tl + 1), Tl)
    assert pow(4, nu1 + nu2, 3 ** (Tl + 1)) == z % 3 ** (Tl + 1)
    nu12 = log4_class(z % 3 ** (Tl + 1), Tl)
    assert (nu12 - nu1) % 3 ** (j - 1) == 0 and (nu12 - nu1) % 3 ** j != 0
    print("  %s: descendant path deviates from nu_562-family core only from trit %d up (corridor j-1 = %d)" % (nm, j - 1, j - 1))

# ============================================================================================
banner("[T1h] THE QUIET PATHS: nu = -1/2 (all-ones) is a QUIET INFINITE PATH OF BOTH TREES (KD-01's -1/8 data note CORRECTED); the repunit member families")
# (i) the all-ones path survives every level on the sigma=1 face: the face of the level-t all-ones
#     class is 4^(repunit(t+1)) (since 3*repunit(t)+1 = repunit(t+1)); its digits 0..t+1 must be quiet.
# (i-bis) same on the sigma=0 face: the face is 4^((3^(t+1)-3)/2) = 4^(-3/2 + 3^(t+1)k) = -1/8 in its low digits.
for Tt in range(1, 41):
    e = (3 ** (Tt + 1) - 1) // 2                  # repunit(Tt+1)
    assert quietA(pow(4, e, 3 ** (Tt + 2)))        # digits 0..Tt+1 all quiet (sigma=1 face)
    e0 = (3 ** (Tt + 1) - 3) // 2                 # 3*repunit(Tt): the sigma=0 face exponent
    assert quietA(pow(4, e0, 3 ** (Tt + 2)))       # digits 0..Tt+1 all quiet (sigma=0 face)
print("  the ALL-ONES exponent path (nu = -1/2): faces 4^(repunit(t+1)) and 4^((3^(t+1)-3)/2) quiet in their first t+2 digits, all t = 1..40 => an INFINITE QUIET PATH of BOTH T_0 and T_1")
# (ii) fixed-point receipt (KD-01 form): 4^(-1/2) = -1/2 = 4*(-1/2)^3
for Tt in range(1, 41):
    half = (3 ** Tt - 1) // 2
    assert pow(4, half, 3 ** (Tt + 1)) == (3 ** (Tt + 1) - 1) // 2
print("  4^(-1/2) = -1/2 = 4*(-1/2)^3 (fixed point of x -> 4x^3), verified mod 3^T for T = 1..40")
# (iii) CORRECTED (KD-01 data-note artifact refuted): the sigma=0 face of the all-ones path is
#      -1/8 = sum(9^i) (1s at EVEN columns only) -> 3-adically QUIET. So nu = -1/2 is a QUIET
#      INFINITE PATH OF BOTH TREES, and -1/2 is a 3-adic member of BOTH faces.
for N in (20, 40):
    S = sum(9 ** i for i in range(N))
    assert 8 * S + 1 == 9 ** N                      # exact: 8*sum + 1 = 9^N
    assert all(d <= 1 for d in tern(S))              # digits 1 at even columns, 0 at odd: QUIET
z61 = (3 ** 61 - 1) // 2
y0 = (z61 ** 3) % 3 ** 62                            # (-1/2)^3 = -1/8 mod 3^62
assert all((y0 // 3 ** k) % 3 <= 1 for k in range(62))
e = (-3 * pow(2, -1, 3 ** 61)) % 3 ** 61             # the CORRECT 3-adic exponent -3/2
assert pow(4, e, 3 ** 62) == y0                      # 4^(-3/2) = -1/8 (independent route)
for t in range(0, 61):
    mu = (3 ** t - 1) // 2 if t >= 1 else 0
    assert jstar(0, t, mu) != 1, t                   # the all-ones walk NEVER exits T_0 (60 levels)
xkd = pow(4, 3 * ((3 ** 12 - 1) // 2), 3 ** 40)      # KD-01's truncated-exponent computation
firstdiff = next(k for k in range(40) if (xkd // 3 ** k) % 3 != (y0 // 3 ** k) % 3)
print("  CORRECTION TO KD-01 (data note '-1/8 non-quiet'): -1/8 = sum(9^i) is QUIET (1s at even columns);")
print("  4^(-3/2) = -1/8 quiet mod 3^62 (two routes: cube of -1/2, and modular exponent -3/2).")
print("  KD-01's artifact: their exponent 3*repunit(12) is NOT -3/2 mod 3^39 (needed for modulus 3^40); it diverges from -1/8 at column %d." % firstdiff)
print("  => nu = -1/2 (all-ones) is a QUIET INFINITE PATH OF BOTH T_0 AND T_1; -1/2 is a 3-adic member of both faces.")
# (iv) the repunit member families: 4 r_t^3 quiet for ALL t; r_t^3 quiet iff t ODD, and even t dies
#      EXACTLY at cube column t+1 (proved: r_t^3 = -1/8 + 3^(t+1) A_t, A_t = (3^(2t-1)-3^t+1)/8 = 2 mod 3,
#      -1/8's digit at column t+1 is 0 for t even / 1 for t odd -> digit 2 for t even, carry for t odd)
for t in range(1, 14):
    r = (3 ** t - 1) // 2
    ds = tern(r ** 3); ds4 = tern(4 * r ** 3)
    q0 = all(d <= 1 for d in ds); q1 = all(d <= 1 for d in ds4)
    assert q1                                          # 4 r_t^3 quiet for ALL t (F1)
    if t % 2 == 0:
        assert not q0 and ds.index(2) == t + 1         # even t: first 2 exactly at column t+1
    else:
        assert q0                                       # odd t: fully quiet (F0 too)
print("  repunit members r_t: 4 r_t^3 quiet for ALL t = 1..13 (F1); r_t^3 quiet iff t ODD (F0),")
print("  even t dying at cube column t+1 EXACTLY (proved: A_t = 2 mod 3 vs -1/8's digit at t+1) -- the dual members are the ODD repunits, converging to -1/2.")
# (v) repunit member paths converge to the fixed-point path at the predicted rate
for t in range(2, 11):
    rt = (3 ** t - 1) // 2
    nu = log4_class(rt, t + 8)
    d = (nu + (3 ** (t + 8) + 1) // 2) % 3 ** (t + 8)   # nu - (-1/2) mod 3^(t+8)  [-1/2 = repunit, so subtract = add (3^k+1)/2]
    assert d % 3 ** (t - 1) == 0 and d % 3 ** t != 0      # v_3 = t-1 exactly
print("  repunit members r_t = (3^t-1)/2 in F1: their paths nu_(r_t) satisfy v_3(nu_(r_t) + 1/2) = t-1 exactly (t = 2..10): they CONVERGE to the fixed-point path -1/2")

# ============================================================================================
banner("[T1i] INTEGER POINTS of the trees: T_1 and Z = {0,1}, T_0 and Z = {0} (walk method, m <= 3000, full-span exact); m=4 off both; 4^m quiet iff m in {0,1,4} (m<=400)")
def death_level(sigma, m, verbose=False):
    """first level t with trit_t(m) == j*_sigma(t, m mod 3^t); None = cube fully quiet.
       cap = 3*(3m+sigma)-1 >= span(4^(3m+sigma))-2 (since 4^K < 3^(3K+1))."""
    cap = 3 * (3 * m + sigma) - 1
    for t in range(0, cap + 1):
        mu = m % 3 ** t
        if trit(m, t) == jstar(sigma, t, mu):
            return t
    return None

def span_trits(K):          # exact trit count of 4^K
    B = 2 * K
    L = int(B * 0.6309297535714575) + 1
    while 3 ** L > 2 ** B: L -= 1
    while 3 ** (L + 1) <= 2 ** B: L += 1
    return L + 1

quiet_pts = {0: [], 1: []}
for sigma in (0, 1):
    for m in range(0, 3001):
        t = death_level(sigma, m)
        if t is None:
            # full exact fallback: scan the entire span
            S = span_trits(3 * m + sigma)
            dead = False
            for i in range(0, S):
                if powdig(4, 3 * m + sigma, i) == 2: dead = True; break
            assert not dead, ("QUIET CUBE FOUND", sigma, m)
            quiet_pts[sigma].append(m)
    print("  sigma=%d: fully quiet cubes 4^(3m+sigma) for m = 0..3000 exactly at m in %s (walk + exact full-span fallback)%s" % (sigma, quiet_pts[sigma], stamp()))
assert quiet_pts[1] == [0, 1] and quiet_pts[0] == [0]
# walk vs direct modular first2, m = 0..400, both faces
n = 0
for sigma in (0, 1):
    for m in range(0, 401):
        t = death_level(sigma, m)
        S = span_trits(3 * m + sigma)
        q = first2_pow(4, 3 * m + sigma, max(60, S + 2))
        if t is None:
            assert q is None
        else:
            assert q == t + 2, (sigma, m, t, q)
        n += 1
print("  walk death level t* vs modular first2 (t*+2 == first2): %d/402x2 agreements (m = 0..400 both faces)" % n)
# m = 4 off both trees; the ladder receipts
for K in (12, 13):
    assert not quietA(4 ** K) and not quietB(4 ** K)
    assert first2_pow(4, K, 40) == 10
assert death_level(1, 4) == 8 and death_level(0, 4) == 8   # first2 = 10 = t*+2 on both faces
qp = [m for m in range(0, 401) if quietA(4 ** m) and quietB(4 ** m)]
assert qp == [0, 1, 4]
print("  4^m quiet iff m in {0,1,4} (m <= 400, two checkers); m=4: first2(4^12)=first2(4^13)=10, death level 8 on BOTH trees: m=4 on NEITHER")

# ============================================================================================
banner("[T1-THM] RECEIPTS COMPLETE — SUMMARY OF TASK 1 (all checks passed)")
print("  1. exp4: m mod 3^t -> 4^m mod 3^(t+1) is a bijection onto principal units; T_sigma level t == M_sigma level t+1 (SET EQUALITY, t<=16).")
print("  2. |S_(t+2)| = 3*N_t exactly: the member S-tree is the exponent tree with a free mu_3 top trit and a 2-level offset (face digits 0,1 constant).")
print("  3. Paths of T_sigma = log_4(3-free F_sigma members); integer points = {m : 4^m in F_sigma}; quiet paths = log_4(quiet members); non-quiet paths = the 4 falsifier forests (additive monoid in exponent space).")
print("ALL CHECKS: PASS  %s" % stamp())
