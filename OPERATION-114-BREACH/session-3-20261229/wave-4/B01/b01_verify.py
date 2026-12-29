#!/usr/bin/env python3
"""Seat B01 (Operation 114, wave 4) -- the core chart, its conservation law, anchor replacement,
and two transformations on cores.  Run:  python3 -I b01_verify.py [all|1|2|3|4|5]

Conventions (SEAT-COMMON): d_p(x) = (x // 3^p) % 3 (LSB indexed); oracle d_p(4^K) = pow(4,K,3^(p+1))//3^p%3.
u* = log(4)/3 in Z_3 (PINNED implementation imported from scripts/audit_intelligence.py).

Decomposition of K:  K = a + 3^s j, 4^a < 3^(s+1), j >= 1;  admissible <=> 3 !| j and a = K mod 3^s.
Core chart:          c = 4^a j u*  (in Z_3);  inverse j = c (4^a u*)^{-1}.
Physical projection: pi_{a,s}(c) = sum_{k>=1} 3^((k-1)(s+1)) c^k / (k! 4^(a(k-1)))  in Z_3;
                     4^K = 4^a + 3^(s+1) pi(c),  so d_{s+1+i}(4^K) = d_i(pi(c)) for all i >= 0.
"""
import sys
import random

sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/scripts')
from audit_intelligence import ustar_mod  # noqa: E402  (the pinned implementation)

random.seed(114)


def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v


def v3fact(n):
    v, p = 0, 3
    while p <= n:
        v += n // p
        p *= 3
    return v


def dl(x, n):
    """low n ternary digits, LSB first, of a non-negative integer x"""
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out


def d(x, p):
    return (x // 3 ** p) % 3


_UC = {}


def U(N):
    """u* mod 3^N"""
    if N not in _UC:
        _UC[N] = ustar_mod(N) % 3 ** N
    return _UC[N]


def ustar_ref(N):
    """independent reference: u* mod 3^N = lim_t (4^(3^t)-1)/3^(t+1); u_t == u* mod 3^(t+1)."""
    t = N
    M = 3 ** (N + t + 1)
    return ((pow(4, 3 ** t, M) - 1) // 3 ** (t + 1)) % 3 ** N


def core(a, j, N):
    return 4 ** a % 3 ** N * (j % 3 ** N) % 3 ** N * U(N) % 3 ** N


def pi(c, a, s, N, r=None):
    """pi_{a,s}(c) mod 3^N, truncated after order r (None = full)."""
    M = 3 ** N
    tot = 0
    k = 1
    while True:
        if (k - 1) * (s + 0.5) >= N + 1:      # every term from here on has valuation >= N
            break
        if r is not None and k > r:
            break
        v = (k - 1) * (s + 1) - v3fact(k)
        if v < N:
            uk = 1
            for m in range(2, k + 1):
                uk *= m // (3 ** v3(m))
            unit = uk * pow(4, a * (k - 1), M)          # k!/3^v3(k!) * 4^(a(k-1)), a unit mod 3
            term = pow(3, v, M) * pow(c % M, k, M) % M * pow(unit % M, -1, M) % M
            tot = (tot + term) % M
        k += 1
    return tot


def dpi(c, a, s, N):
    """dpi/dc = exp(3^(s+1) c / 4^a) mod 3^N = sum_m 3^(m(s+1) - v_3(m!)) (c/4^a)^m (m!/3^v_3(m!))^{-1}."""
    M = 3 ** N
    W0 = (c % M) * pow(pow(4, a, M), -1, M) % M      # c / 4^a, a unit part only
    tot, m = 0, 0
    while m * (s + 0.5) < N + 1:
        v = m * (s + 1) - v3fact(m)
        if v < N:
            um = 1
            for q in range(2, m + 1):
                um *= q // (3 ** v3(q))
            tot = (tot + pow(3, v, M) * pow(W0, m, M) % M * pow(um % M, -1, M)) % M
        m += 1
    return tot


def phys(K, N):
    return pow(4, K, 3 ** N)


def A_of(s):
    """A(s) = max{a : 4^a < 3^(s+1)}"""
    a = 0
    while 4 ** (a + 1) < 3 ** (s + 1):
        a += 1
    return a


def admissible(K):
    out = []
    s = 1
    while 3 ** s <= K:
        a = K % 3 ** s
        j = K // 3 ** s
        if j % 3 != 0 and 4 ** a < 3 ** (s + 1):
            out.append((s, a, j))
        s += 1
    return out


GRID = [(0, 1), (1, 1), (2, 2), (3, 3), (3, 4), (4, 5), (5, 6), (6, 8), (7, 9), (8, 10)]


def hdr(t):
    print("\n" + "=" * 100 + "\n" + t + "\n" + "=" * 100)


# ----------------------------------------------------------------------------------------------
def sec1():
    hdr("SECTION 1  chart bijection and inverse chart")
    bad = 0
    for N in range(3, 61):
        if U(N) != ustar_ref(N):
            bad += 1
            print("  u* mismatch at N =", N)
    print(f"u* mod 3^N: pinned ustar_mod == limit reference for N = 3..60 : {58 - bad}/58  (mismatches {bad})")
    print("u* mod 3 =", U(1), " u* mod 9 =", U(2), "  (unit: u* = 1 mod 3)")
    tot = ok = 0
    for a in (0, 1, 2, 3, 5):
        for N in (5, 10, 20, 40):
            M = 3 ** N
            inv = pow(pow(4, a, M) * U(N) % M, -1, M)
            for j in list(range(1, 151)) + [3 ** 20 + 7, 10 ** 12 + 123456789]:
                tot += 1
                c = core(a, j, N)
                if c * inv % M != j % M:
                    ok += 1
    print(f"inverse chart j = c*(4^a u*)^{-1} mod 3^N : {tot - ok}/{tot} correct  (a in {{0,1,2,3,5}}, N in {{5,10,20,40}}, 152 j's)")
    N = 7
    M = 3 ** N
    for a in (0, 2):
        img = {core(a, j, N) for j in range(M)}
        print(f"  j -> c mod 3^{N} for a={a}: image size {len(img)} of {M}  -> bijection of Z/3^{N}: {len(img) == M}")
    # forward chart on genuine exponents: K = a + 3^s j, recover K from c
    ok = tot = 0
    N = 30
    M = 3 ** N
    for K in range(1, 3000):
        for (s, a, j) in admissible(K):
            tot += 1
            inv = pow(pow(4, a, M) * U(N) % M, -1, M)
            jrec = core(a, j, N) * inv % M
            if jrec == j % M and a + 3 ** s * jrec % M == K % M:
                ok += 1
    print(f"round trip (K,s) -> c -> (j mod 3^{N}) -> K mod 3^{N} on admissible decompositions, K < 3000 : {ok}/{tot}")


# ----------------------------------------------------------------------------------------------
def sec2():
    hdr("SECTION 2  physical projection, triangular (kappa) lemma, conservation law")
    N = 36
    M = 3 ** N
    tri_tot = tri_ok = 0
    cons_tot = cons_ok = 0
    proj_tot = proj_ok = 0
    for (a, s) in GRID:
        samples = [random.randrange(M) for _ in range(30)] + [core(a, j, N) for j in range(1, 31)]
        for c in samples:
            P = dl(pi(c, a, s, N), N)
            C = dl(c, N)
            for i in range(N - 10):
                vals = []
                for t in (0, 1, 2):
                    Pt = dl(pi((c + t * 3 ** i) % M, a, s, N), N)
                    vals.append(Pt[i])
                    tri_tot += 1
                    if Pt[:i] == P[:i] and Pt[i] == (P[i] + t) % 3:
                        tri_ok += 1
                cons_tot += 1
                if sum(1 for v in vals if v in (0, 1)) == 2 and 2 in vals:
                    cons_ok += 1
    print(f"triangular law  d_i(pi(c+t3^i)) = d_i(pi(c))+t (mod 3), rows < i unchanged : {tri_ok}/{tri_tot}")
    print(f"           (10 (a,s) grids, 60 cores each incl. 30 genuine integer cores, rows i < {N - 10}, t in 0,1,2)")
    print(f"conservation    exactly two of the three digit_i(c) give physical digit in {{0,1}} (other gives 2) : {cons_ok}/{cons_tot}")
    # integer cores against the oracle
    for (a, s) in GRID:
        for j in range(1, 61):
            K = a + 3 ** s * j
            c = core(a, j, N)
            P = dl(pi(c, a, s, N), N)
            X = dl(phys(K, N), N)
            for i in range(N - s - 1):
                proj_tot += 1
                if X[s + 1 + i] == P[i]:
                    proj_ok += 1
    print(f"physical projection  d_(s+1+i)(4^K) = d_i(pi(c)) : {proj_ok}/{proj_tot}   (grid x j=1..60, positions < {N})")
    # kappa_i depends only on lower digits; and where it starts to depend on s
    Nk = 24
    print("\nkappa field: kappa_i(c) = (d_i(pi(c)) - d_i(c)) mod 3")
    c = 5  # arbitrary core value
    a = 0
    rows = {}
    for s in (1, 2, 3):
        P = dl(pi(c, a, s, Nk), Nk)
        rows[s] = [(P[i] - d(c, i)) % 3 for i in range(Nk)]
    for s in (1, 2, 3):
        print(f"  a={a} c={c} s={s}: kappa_0..{Nk - 1} =", rows[s], f"  zeros on rows 0..{s}: {all(x == 0 for x in rows[s][:s + 1])}")
    lo = 2 * 2 + 1
    first = next((i for i in range(lo, Nk) if rows[1][i] != rows[2][i]), None)
    print(f"  same a, same c, s=1 vs s=2: first differing row >= {lo} (past both two-term zones) = {first}")
    print("  entry row of exponential term k in the projection: (k-1)(s+1) - v_3(k!), k = 2..7:",
          {s: [(k - 1) * (s + 1) - v3fact(k) for k in range(2, 8)] for s in (1, 2)})
    print("  -> kappa_i is a function of (a, s, c mod 3^i): it vanishes on rows <= s, and beyond the two-term zone it")
    print("     depends on s through the entry rows of the higher exponential terms (the task's wording omits s).")
    # truncated orders
    print("\ntruncated exponential orders r: validity v_r = r(s+1) - v_3((r+1)!) rows")
    tot = ok = sharp = sharp_ok = 0
    for (a, s) in GRID:
        samples = [random.randrange(M) for _ in range(10)] + [core(a, j, N) for j in range(1, 11)]
        for c in samples:
            P = dl(pi(c, a, s, N), N)
            for r in range(1, 7):
                vr = r * (s + 1) - v3fact(r + 1)
                if vr >= N:
                    continue
                Pr = dl(pi(c, a, s, N, r), N)
                tot += 1
                if Pr[:vr] == P[:vr]:
                    ok += 1
                sharp += 1
                if Pr[vr] != P[vr]:
                    sharp_ok += 1
    print(f"  order-r truncation exact on rows < v_r : {ok}/{tot}   (r=1..6, grid, 20 cores each)")
    print(f"  sharpness: digit at row v_r differs : {sharp_ok}/{sharp}  (ties between entering terms can cancel; not asserted)")
    # conservation law for every truncated order (as functions in their own right)
    tot = ok = 0
    for (a, s) in GRID[:5]:
        for _ in range(10):
            c = random.randrange(M)
            for r in range(1, 6):
                for i in range(N - 10):
                    vals = [dl(pi((c + t * 3 ** i) % M, a, s, N, r), N)[i] for t in (0, 1, 2)]
                    tot += 1
                    if sorted(vals) == [0, 1, 2] and sum(1 for v in vals if v in (0, 1)) == 2:
                        ok += 1
    print(f"  conservation for every truncated order r=1..5, every row: {ok}/{tot}")


# ----------------------------------------------------------------------------------------------
def sec3():
    hdr("SECTION 3  anchor replacement, K <= 10^5")
    N = 40
    M = 3 ** N
    u = U(N)
    KMAX = 100000
    n_dec = n_two = 0
    pairs = rel_ok = rel_tot = 0
    low_ok = low_tot = 0
    hi_ok = hi_tot = 0
    dig_ok = dig_tot = 0
    dec_ok = dec_tot = 0
    n_ov = n_frz = 0
    thI_ok = thI_tot = 0
    hist_gap = {}
    for K in range(1, KMAX + 1):
        adm = admissible(K)
        if not adm:
            continue
        n_dec += 1
        X = dl(phys(K, N), N)
        cs = {s: core(a, j, N) for (s, a, j) in adm}
        for (s, a, j) in adm:
            C = dl(cs[s], N)
            for i in range(s + 1):
                thI_tot += 1
                if X[s + 1 + i] == C[i]:
                    thI_ok += 1
        if len(adm) < 2:
            continue
        n_two += 1
        for ia in range(len(adm)):
            for ib in range(ia + 1, len(adm)):
                s, a, j = adm[ia]
                s2, a2, j2 = adm[ib]
                pairs += 1
                hist_gap[s2 - s] = hist_gap.get(s2 - s, 0) + 1
                r = j % 3 ** (s2 - s)
                dec_tot += 1
                if a2 == a + 3 ** s * r and j2 == j // 3 ** (s2 - s) and j2 * 3 ** (s2 - s) + r == j:
                    dec_ok += 1
                rel_tot += 1
                lhs = pow(3, s2 - s, M) * cs[s2] % M
                rhs = (pow(4, a2 - a, M) * cs[s] - pow(4, a2, M) * r % M * u) % M
                if lhs == rhs:
                    rel_ok += 1
                low_tot += 1
                if cs[s] % 3 ** (s2 - s) == pow(4, a, M) * r % M * u % 3 ** (s2 - s):
                    low_ok += 1
                if s2 <= 2 * s:
                    n_ov += 1
                    hi_tot += 1
                    if cs[s2] % 3 ** (s - s2 + 1) == pow(4, a, M) * j2 % M * u % 3 ** (s - s2 + 1):
                        hi_ok += 1
                    for i in range(s - s2 + 1):
                        dig_tot += 1
                        if X[s2 + 1 + i] == dl(cs[s2], N)[i] == dl(cs[s], N)[s2 - s + i]:
                            dig_ok += 1
                if s2 >= 2 * s + 1:
                    n_frz += 1
                    # whole linear window of the s-chart is frozen by a2: equals digits of 4^a2 at positions s+1..2s+1
                    A2 = dl(4 ** a2, N)
                    for i in range(s + 1):
                        dig_tot += 1
                        if dl(cs[s], N)[i] == A2[s + 1 + i]:
                            dig_ok += 1
    print(f"K <= {KMAX}: K with >=1 admissible s : {n_dec};  with >=2 : {n_two}")
    print(f"Theorem I re-check on every admissible (K,s): {thI_ok}/{thI_tot} digit assertions")
    print(f"decomposition formula  a_s' = a_s + 3^s (j_s mod 3^(s'-s)),  j_s' = j_s / 3^(s'-s) : {dec_ok}/{dec_tot} pairs")
    print(f"core relation  3^(s'-s) c_s' = 4^(a_s'-a_s) c_s - 4^a_s' r u*  (mod 3^{N}) : {rel_ok}/{rel_tot} pairs")
    print(f"low digits frozen  c_s = 4^a_s r u* (mod 3^(s'-s)) : {low_ok}/{low_tot} pairs")
    print(f"overlap s' <= 2s : {n_ov} pairs;  c_s' = 4^a_s j_s' u* (mod 3^(s-s'+1)) : {hi_ok}/{hi_tot};"
          f" physical digits s'+1..2s+1 = rows 0..s-s' of c_s' = rows s'-s..s of c_s : {dig_ok}/{dig_tot}")
    print(f"frozen s' >= 2s+1 : {n_frz} pairs; rows 0..s of c_s = digits of 4^a_s' at positions s+1..2s+1 : {dig_ok}/{dig_tot} (cumulative)")
    print("gap histogram (s'-s : pairs):", dict(sorted(hist_gap.items())))
    # separation law: both admissible => 4^(3^s) < 3^(s'+1)  (i.e. a_s' >= 3^s and 4^a_s' < 3^(s'+1)), hence s' >= 2s+1
    sep_tot = sep_ok = 0
    multi = {}
    cross_tot = cross_ok = 0
    for K in range(1, KMAX + 1):
        adm = admissible(K)
        multi[len(adm)] = multi.get(len(adm), 0) + 1
        for ia in range(len(adm)):
            for ib in range(ia + 1, len(adm)):
                s, a, j = adm[ia]
                s2, a2, j2 = adm[ib]
                sep_tot += 1
                if 4 ** (3 ** s) < 3 ** (s2 + 1) and s2 >= 2 * s + 1 and a2 >= 3 ** s:
                    sep_ok += 1
                # cross-chart consistency: order-r zone of the s-chart meeting the linear window of the s'-chart
                X = dl(phys(K, N), N)
                c = core(a, j, N)
                C2 = dl(core(a2, j2, N), N)
                for r in (2, 3, 4):
                    vr = r * (s + 1) - v3fact(r + 1)
                    Pr = dl(pi(c, a, s, N, r), N)
                    for p in range(s2 + 1, min(s + 1 + vr, 2 * s2 + 2)):
                        cross_tot += 1
                        if Pr[p - s - 1] == C2[p - s2 - 1]:
                            cross_ok += 1
    print(f"separation law  4^(3^s) < 3^(s'+1) and s' >= 2s+1 and a_s' >= 3^s, for all admissible pairs : {sep_ok}/{sep_tot}")
    print("number of admissible scales per K (count -> K's):", dict(sorted(multi.items())))
    print(f"cross-chart: order-r zone (r=2,3,4) of scale s agrees with linear rows of scale s' where they overlap : {cross_ok}/{cross_tot}")


# ----------------------------------------------------------------------------------------------
def sec4():
    hdr("SECTION 4  re-derivations: two-term zone, Theorem II, validity ranges, dominance")
    N = 40
    M = 3 ** N
    tt_ok = tt_tot = t2_ok = t2_tot = 0
    sharp = {}
    for (a, s) in GRID:
        for j in range(1, 61):
            c = core(a, j, N)
            P = dl(pi(c, a, s, N), N)
            C = dl(c, N)
            Q = c * c % M * pow(2 * pow(4, a, M), -1, M) % M
            two = dl((c + pow(3, s + 1, M) * Q) % M, N)
            for i in range(2 * s + 1):
                tt_tot += 1
                if P[i] == two[i]:
                    tt_ok += 1
            val = next((i for i in range(N) if P[i] != two[i]), None)
            key = (j % 3 == 0, val == 2 * s + 1)
            sharp[key] = sharp.get(key, 0) + 1
            t2_tot += 1
            exp = (C[s + 1] + (2 if j % 3 else 0)) % 3
            if P[s + 1] == exp:
                t2_ok += 1
    print(f"two-term zone: rows 0..2s of pi(c) = digits of c + 3^(s+1) Q, Q = c^2 (2 4^a)^-1 : {tt_ok}/{tt_tot}")
    print("first row where two-term prediction fails == 2s+1 ?  {(3|j, sharp)}:", sharp)
    print(f"Theorem II row s+1: (L_(s+1)+2) mod 3 if 3 !| j, L_(s+1) if 3 | j : {t2_ok}/{t2_tot}")
    # validity ranges and dominance on genuine exponents with >= 2 admissible s
    tot = ok = 0
    dom_tot = dom_ok = 0
    kill_tot = kill_ok = 0
    nK = 0
    for K in range(1, 100001):
        adm = admissible(K)
        if len(adm) < 2:
            continue
        nK += 1
        X = dl(phys(K, N), N)
        smax = adm[-1][0]
        for (s, a, j) in adm:
            c = core(a, j, N)
            for r in range(1, 5):
                vr = r * (s + 1) - v3fact(r + 1)        # exact rows < v_r  <=> positions < s+1+v_r
                Nr = s + 1 + vr
                if Nr > N:                             # beyond the computed digit window: skip
                    continue
                Pr = dl(pi(c, a, s, N, r), N)
                tot += 1
                if X[s + 1:s + 1 + vr] == Pr[:vr] and all(X[p] == d(4 ** a, p) for p in range(min(s + 1, Nr))):
                    ok += 1
                Nr_max = smax + 1 + r * (smax + 1) - v3fact(r + 1)
                dom_tot += 1
                if Nr_max >= Nr:
                    dom_ok += 1
            # socket via s: D(c_s) <= s  ->  visible via s_max (anchor or socket)
            D = next((i for i in range(N) if d(c, i) == 2), None)
            if D is not None and D <= s:
                kill_tot += 1
                pos = s + 1 + D
                hit = X[pos] == 2 and pos < 2 * smax + 2
                kill_ok += 1 if hit else 0
    print(f"validity range N_r(s) = (r+1)(s+1) - v_3((r+1)!): order-r prediction exact at all positions < N_r(s) : {ok}/{tot}  (r=1..4, all admissible s, {nK} K's)")
    print(f"dominance N_r(s_max) >= N_r(s) for every admissible s and r=1..4 : {dom_ok}/{dom_tot}")
    print(f"socket kill at scale s (D(c_s) <= s) lands at a position < 2 s_max + 2, i.e. inside anchor+linear window of s_max : {kill_ok}/{kill_tot}")


# ----------------------------------------------------------------------------------------------
def sec5():
    hdr("SECTION 5  transformations on cores")
    N = 50
    M = 3 ** N
    # T1: chart-internal translation c -> c + t 3^i on arbitrary 3-adic integers
    tot = ok = sh_tot = sh_ok = 0
    for (a, s) in GRID:
        for _ in range(8):
            c = random.randrange(M)
            P = pi(c, a, s, N)
            Dp = dpi(c, a, s, N)
            for i in (0, 3, 7, 12):
                for t in (1, 2):
                    P2 = pi((c + t * 3 ** i) % M, a, s, N)
                    mod = 3 ** (s + 1 + 2 * i)
                    tot += 1
                    if (P2 - P - t * 3 ** i * Dp) % M % mod == 0:
                        ok += 1
                    sh_tot += 1
                    if d(P2, s + 1 + 2 * i) != d((P + t * 3 ** i * Dp) % M, s + 1 + 2 * i):
                        sh_ok += 1
    print(f"T1  pi(c + t3^i) = pi(c) + t 3^i pi'(c)   (mod 3^(s+1+2i)),  pi' = exp(3^(s+1) c/4^a) : {ok}/{tot}")
    print(f"    sharpness: row s+2i+1 differs : {sh_ok}/{sh_tot}")
    # T2: lattice translation j -> j + t 3^i  (K -> K + t 3^(s+i))
    tot = ok = row_ok = row_tot = cons_tot = cons_ok = 0
    for (a, s) in GRID:
        for j in range(1, 31):
            K = a + 3 ** s * j
            c = core(a, j, N)
            P = pi(c, a, s, N)
            X = phys(K, N)
            Dp = dpi(c, a, s, N)
            cons_tot += 1
            if Dp * pow(4, a, M) % M * U(N) % M == X % M * U(N) % M:
                cons_ok += 1
            for i in (0, 2, 5, 9):
                for t in (1, 2, 5):
                    K2 = K + t * 3 ** (s + i)
                    X2 = phys(K2, N)
                    pred = (P + t * 3 ** i * (X % M * U(N) % M)) % 3 ** (s + 2 * i + 1)
                    tot += 1
                    if dl(X2, N)[s + 1:s + 1 + s + 2 * i + 1] == dl(pred, s + 2 * i + 1):
                        ok += 1
                    row_tot += 1
                    if dl(X2, N)[:s + 1 + i] == dl(X, N)[:s + 1 + i] and dl(X2, N)[s + 1 + i] == (dl(X, N)[s + 1 + i] + t) % 3:
                        row_ok += 1
    print(f"consistency  pi'(c) * 4^a u* = 4^K u* (mod 3^{N}) : {cons_ok}/{cons_tot}")
    print(f"T2  K -> K + t 3^(s+i): physical digits at positions s+1 .. s+1+s+2i = digits of (pi(c) + t 3^i 4^K u*) mod 3^(s+2i+1) : {ok}/{tot}")
    print(f"    rows < i unchanged and row i advanced by exactly t : {row_ok}/{row_tot}")
    # lattice non-preservation of T1
    N = 60
    M = 3 ** N
    for a in (0, 1, 2, 3):
        v = pow(pow(4, a, M) * U(N) % M, -1, M)
        print(f"    a={a}: (4^a u*)^-1 mod 3^60 : min(v, 3^60-v) = {min(v, M - v)}  (> 10^30; not a small integer -- EVIDENCE only)")


def log1p(x, N, xprec=None):
    """log(1+x) mod 3^N for x = 3^vx * x0 in 3Z_3.  x is given modulo 3^xprec (default N); to avoid losing
    v_3(m) digits when dividing x^m by m one needs xprec >= N + max_m v_3(m)."""
    if xprec is None:
        xprec = N
    if x % 3 ** N == 0:
        return 0
    vx = v3(x)
    x0 = x // 3 ** vx                    # unit part, known mod 3^(xprec - vx)
    Mp = 3 ** xprec
    M = 3 ** N
    tot, m = 0, 1
    while m * (vx - 0.5) < N + 1:
        v = m * vx - v3(m)
        if v < N:
            um = m // 3 ** v3(m)           # the denominator is m (not m!): x^m/m = 3^(m vx - v_3(m)) * x0^m / (m/3^v_3(m))
            term = pow(3, v, M) * pow(x0 % Mp, m, Mp) % Mp % M * pow(um % M, -1, M) % M
            tot = (tot + term) % M if m % 2 else (tot - term) % M
        m += 1
    return tot % M


def pi_inv(T, a, s, N):
    """inverse physical projection: c = 4^a log(1 + 3^(s+1) T / 4^a) / 3^(s+1) mod 3^N
    (T known mod 3^N suffices: term m of the log needs T^m only mod 3^(N+s+1-m(s+1)+v_3(m)))."""
    N2 = N + s + 1
    M2 = 3 ** N2
    x0 = (T % 3 ** N) * pow(pow(4, a, M2), -1, M2) % M2       # T/4^a; digits >= N are irrelevant (carries go up only)
    x = pow(3, s + 1, M2) * x0 % M2
    L = log1p(x, N2, xprec=N2)
    assert L % 3 ** (s + 1) == 0
    return pow(4, a, 3 ** N) * (L // 3 ** (s + 1)) % 3 ** N


def sec6():
    hdr("SECTION 6  exact inverse of the physical projection; chart transition on projections")
    N = 30
    M = 3 ** N
    tot = ok = 0
    for (a, s) in GRID[:6]:
        for _ in range(20):
            T = random.randrange(M)
            tot += 1
            if pi(pi_inv(T, a, s, N), a, s, N) == T:
                ok += 1
    print(f"pi(pi^{-1}(T)) = T on random T in Z_3 (mod 3^{N}) : {ok}/{tot}")
    tot = ok = 0
    for K in range(1, 4000):
        for (s, a, j) in admissible(K):
            T = (4 ** K - 4 ** a) // 3 ** (s + 1)           # physical projection as a genuine integer
            c = pi_inv(T % M, a, s, N)
            jrec = c * pow(pow(4, a, M) * U(N) % M, -1, M) % M
            tot += 1
            if jrec == j % M:
                ok += 1
    print(f"physical digits -> core -> exponent: j = (4^a u*)^{-1} pi^{-1}(T) mod 3^{N} recovered from T = (4^K-4^a)/3^(s+1) : {ok}/{tot}  (K < 4000, all admissible)")
    # chart transition: pi_{s'}(c_{s'}) = (pi_s(c_s) - B)/3^(s'-s),  B = (4^a_{s'} - 4^a_s)/3^(s+1)
    N = 40
    M = 3 ** N
    tot = ok = 0
    for K in range(1, 100001):
        adm = admissible(K)
        for ia in range(len(adm)):
            for ib in range(ia + 1, len(adm)):
                s, a, j = adm[ia]
                s2, a2, j2 = adm[ib]
                Np = N + s2 - s                                   # need pi_s to s2-s extra digits before dividing
                Ps = pi(core(a, j, Np), a, s, Np)
                Ps2 = pi(core(a2, j2, N), a2, s2, N)
                B = (4 ** a2 - 4 ** a) // 3 ** (s + 1)
                D = (Ps - B) % 3 ** Np
                tot += 1
                if D % 3 ** (s2 - s) == 0 and D // 3 ** (s2 - s) % M == Ps2:
                    ok += 1
    print("chart transition  pi_s'(c_s') = (pi_s(c_s) - B)/3^(s'-s),  B = (4^a_s' - 4^a_s)/3^(s+1) : "
          f"{ok}/{tot} admissible pairs, K <= 10^5")


if __name__ == "__main__":
    secs = sys.argv[1] if len(sys.argv) > 1 else "all"
    for n, f in (("1", sec1), ("2", sec2), ("3", sec3), ("4", sec4), ("5", sec5), ("6", sec6)):
        if secs in ("all", n):
            f()
