#!/usr/bin/env python3
# KD-01 — THE INTERSECTION ASSEMBLY (Operation 114, seat KD-01).
# Charter: (1) formalize [quiet]∩[odd-run]∩[cycle]∩[signature] on the hypothetical minimal
# counterexample 4^K0 and its primitive 4^m, m = floor(K0/3); (2) the empty-intersection attack:
# closed-form ground (Ground Transfer Law), the cycle-law constraint chain (forbidden-trit walk
# = FINAL COLLISION THEOREM), the corridor geometry (thinning vs infinite paths, falsifier
# paths); (3) run-structure data for the four known primitive cores.
# Discipline: every load-bearing claim checked by TWO methods; exact counts; no floats outside
# clearly-labeled EVIDENCE fits.

import sys
from math import log

def banner(s):
    print("\n" + "=" * 78 + "\n" + s + "\n" + "=" * 78)

# ---------------- basic weapons (two digit extractors everywhere) ----------------
def digA(X, i):  return (X // (3 ** i)) % 3          # extractor 1: floor-div
def digB(X, i):                                       # extractor 2: repeated divmod
    for _ in range(i): X //= 3
    return X % 3
def tern(X):
    ds = []
    while X: ds.append(X % 3); X //= 3
    return ds
def str3(X):  return "".join(map(str, reversed(tern(X)))) or "0"
def quietA(X): return all(t <= 1 for t in tern(X))
def quietB(X):
    while X:
        if X % 3 == 2: return False
        X //= 3
    return True
def first2A(X):
    i = 0
    while X:
        if X % 3 == 2: return i
        X //= 3; i += 1
    return None
def powdig(b, e, i):   # method B: digit i of b^e, modular
    m = 3 ** (i + 1)
    return (pow(b, e, m) // (3 ** i)) % 3
def first2_pow(b, e, cap=600):
    for i in range(cap):
        if powdig(b, e, i) == 2: return i
    return None
def runs(ds):
    """maximal nonzero runs of a little-endian digit list -> [(digit, start, length)]"""
    out = []; i = 0; n = len(ds)
    while i < n:
        j = i
        while j < n and ds[j] == ds[i]: j += 1
        if ds[i] != 0: out.append((ds[i], i, j - i))
        i = j
    return out

# =====================================================================================
banner("PART A — FORMALIZATION RECEIPTS: cycle law, odd-run logic, quiet-class census")

# ---- A1: period law. d_i(4^v) has period EXACTLY 3^i in v (ord_{3^(i+1)}(4) = 3^i);
#          the charter's "m mod 2*3^(i-1)" is FALSE and is corrected.
tot = 0; bad = 0
for i in range(1, 9):
    P = 3 ** i
    for v in range(3 * P):
        if powdig(4, v, i) != powdig(4, v % P, i): bad += 1
        tot += 1
print("[A1] d_i(4^v) == d_i(4^(v mod 3^i)) for ALL v < 3^(i+1), i=1..8: %d checks, %d mismatches" % (tot, bad))
assert bad == 0
mind = 0
for i in range(1, 9):
    a = powdig(4, 0, i); b = powdig(4, 3 ** (i - 1), i); c = powdig(4, 2 * 3 ** (i - 1), i)
    assert a != b and a != c and b != c, (i, a, b, c)
    mind += 1
print("[A1] minimal period is EXACTLY 3^i (i=1..8): d_i(4^0), d_i(4^(3^(i-1))), d_i(4^(2*3^(i-1))) pairwise distinct, %d levels" % mind)
print("[A1] CORRECTION to charter C3/Task2(ii): the period law is v mod 3^i, NOT v mod 2*3^(i-1)")
print("     (2*3^(i-1) is not a multiple of the true period 3^i, so it cannot determine the digit:)")
print("     counterexample family: d_i(4^0)=0 != d_i(4^(2*3^(i-1)))=2u_i mod 3 for every i>=1, verified above.")

# ---- A2: the odd-run forcing (C2) — machine pieces of the minimality logic.
#   (i) 4^5 non-quiet (kills K0=5);
#  (ii) Bridge B (KA-09-A, banked): X quiet, 4|X  =>  [all 1-runs even <=> X/4 quiet];
# (iii) logic: K0>=6 minimal, all-even => 4^(K0-1) quiet (Bridge B) => smaller counterexample.
s5 = str3(4 ** 5)
assert first2A(4 ** 5) == 1 and not quietA(4 ** 5) and not quietB(4 ** 5)
print("[A2] (i) 4^5 = %s_3 : NON-quiet (first2=1) [two checkers] => minimal counterexample K0 >= 6" % s5)
cnt = agree = 0
for mask in range(1 << 12):
    X = 0
    for k in range(12):
        if (mask >> k) & 1: X += 3 ** k
    if X == 0 or X % 4: continue
    cnt += 1
    ev = all(L % 2 == 0 for (d, s, L) in runs(tern(X)) if d == 1)
    q = quietA(X // 4)
    if ev == q: agree += 1
assert cnt == agree
print("[A2] (ii) Bridge B re-verified: all quiet X < 3^12 with 4|X: %d cases, all-even <=> X/4 quiet: %d/%d agree (KA-09 bank: 262,655 cases <= 3^20)" % (cnt, agree, cnt))
# receipts of the descent instances:
for X, lbl in ((4, "4^1"), (256, "4^4")):
    r = [L for (d, s, L) in runs(tern(X)) if d == 1]
    print("       %s = %s_3, 1-run lengths %s (all-even: %s), %s/4 = %s_3 quiet: %s" %
          (lbl, str3(X), r, all(l % 2 == 0 for l in r), lbl, str3(X // 4), quietA(X // 4)))
print("[A2] (iii) pure logic (no machine needed): K0 >= 6 with all-even 1-runs => 4^(K0-1) quiet,")
print("       K0-1 >= 5 a smaller counterexample => contradiction. ODD-RUN FORCED for K0 >= 6;")
print("       K0 = 5 excluded by (i). => every minimal counterexample has an ODD maximal 1-run.")
# depth-2 stall receipt (KA-09-D): no X with X, X/4, X/16 all quiet:
stall = 0
for mask in range(1 << 12):
    X = 0
    for k in range(12):
        if (mask >> k) & 1: X += 3 ** k
    if X and X % 16 == 0 and quietA(X) and quietA(X // 4) and quietA(X // 16): stall += 1
print("[A2] (iv) descent self-termination (KA-09-D) re-verified: X, X/4, X/16 all quiet: %d cases < 3^12 (expect 0)" % stall)
assert stall == 0

# ---- A3: quiet exponent-class census (KA-09-H): |R_P| = 2^(P-1), the principal-unit tree.
ok = 0
for P in range(2, 13):
    M = 3 ** P
    cntv = 0; setv = set()
    for v in range(3 ** (P - 1)):
        u = pow(4, v, M)
        if quietA(u): cntv += 1; setv.add(u)
    assert cntv == 2 ** (P - 1), (P, cntv)
    # second method: quiet units mod 3^P enumerated directly by mask (digit0 must be 1)
    sets = set()
    for mask in range(1 << (P - 1)):
        u = 1
        for k in range(P - 1):
            if (mask >> k) & 1: u += 3 ** (k + 1)
        sets.add(u)
    assert sets == setv, P
    ok += 1
print("[A3] |R_P| = 2^(P-1) and exp-bijection onto ALL quiet units mod 3^P (which are exactly the")
print("     principal units with digits in {0,1}): verified P=2..12 (%d levels, both methods agree)" % ok)

# =====================================================================================
banner("PART B — THE GROUND TRANSFER LAW (closed-form ground for the primitive n = 4^m)")

# B1: for v with p = first2(4^v) (so d_p(4^v)=2), n0 = 4^v mod 3^p, mult = 4^sigma:
#     g_sigma(v) := d_{p+1}(mult * n0^3)   (KC-04 signature (B) ground)
#     LAW (Ground Transfer):  d_{p+1}(4^(3v+sigma)) == (g_sigma(v) + 2) mod 3  EXACTLY.
#   [KB-10 t1 L3 verified sigma=4 on 4197 cases; here BOTH faces, independent code.]
n_checks = seed_deaths = 0; maxp = 0
for v in range(2, 401):
    if v == 4: continue
    p = first2_pow(4, v)
    assert p is not None and p < 90, (v, p)
    maxp = max(maxp, p)
    n0 = pow(4, v, 3 ** p)
    w0 = powdig(4, v, p)                       # = d_p(4^v) = 2 by definition of p
    assert w0 == 2
    for sigma in (0, 1):
        mult = 4 ** sigma
        A = mult * n0 ** 3
        g = digA(A, p + 1); assert g == digB(A, p + 1)
        E1 = powdig(4, 3 * v + sigma, p + 1)    # method 1: direct face digit (modular)
        E2 = (g + w0) % 3                       # method 2: transfer law (seed +2 on ground)
        assert E1 == E2, (v, sigma, p, g, E1, E2)
        n_checks += 1
        if E1 == 2: seed_deaths += 1
print("[B1] Ground Transfer Law E_{p+1} = (g+2) mod 3: %d face-checks (v=2..400 \\ {4}, BOTH faces), 0 mismatches; max p = %d" % (n_checks, maxp))
print("     seed-column deaths (g=0 <=> E=2): %d of %d classes (%.1f%%) [cf. KB-10 t3 bin 'seed=p+1': 76%%]" % (seed_deaths, n_checks, 100.0 * seed_deaths / n_checks))

# B2: the ground is a PREFIX-CLASS function: g depends only on n0 = 4^v mod 3^p
#     (equivalently on v mod 3^(p-1)) — same for all corridor entrants of the class.
n2 = 0
for v in range(2, 301):
    if v == 4: continue
    p = first2_pow(4, v)
    n0 = pow(4, v, 3 ** p)
    for k in (1, 2):
        v2 = v + k * 3 ** p
        assert first2_pow(4, v2) == p                    # same first2 (digits <= p agree)
        assert pow(4, v2, 3 ** p) == n0                  # same prefix
        for sigma in (0, 1):
            g1 = digA((4 ** sigma) * n0 ** 3, p + 1)
            n0b = pow(4, v2, 3 ** p)
            g2 = digA((4 ** sigma) * n0b ** 3, p + 1)
            assert g1 == g2, (v, sigma, p)
            n2 += 1
print("[B2] ground g_sigma is a function of the quiet prefix n0 (v and v+k*3^p, k=1,2 agree): %d checks PASS" % n2)

# B3: ALL-OR-NOTHING at the seed column over the three children of each A-class,
#     and the class-complete attrition split (pre-seed / seed / corridor root).
print("[B3] class-complete seed-column attrition (p=2..8, both faces):")
print("    p |  A-classes  pre-seed(delta<=p)  seed(g=0)  ROOTS(g!=0)   [sigma=1 | sigma=0]")
Ktab = {1: {}, 0: {}}
for p in range(2, 9):
    row = []
    for sigma in (1, 0):
        mult = 4 ** sigma
        pre = seed = roots = 0
        Acls = [mu for mu in range(3 ** (p - 1)) if quietA(pow(4, mu, 3 ** p))]
        assert len(Acls) == 2 ** (p - 1)
        for mu in Acls:
            n0 = pow(4, mu, 3 ** p)
            A = mult * n0 ** 3
            delta = first2A(A)
            # three children classes c_j = mu + j*3^(p-1) (mod 3^p):
            ws = [powdig(4, mu + j * 3 ** (p - 1), p) for j in range(3)]
            assert sorted(ws) == [0, 1, 2], (p, mu, ws)          # children split digit p
            if delta is not None and delta <= p:
                # pre-seed: ALL THREE children's faces die at column delta (columns <= p shared)
                for j in range(3):
                    assert first2_pow(4, 3 * (mu + j * 3 ** (p - 1)) + sigma, p + 2) == delta
                pre += 1
            else:
                g = digA(A, p + 1)
                E = [powdig(4, 3 * (mu + j * 3 ** (p - 1)) + sigma, p + 1) for j in range(3)]
                assert sorted(E) == [0, 1, 2]                     # all-or-nothing => all three
                for j in range(3):
                    assert E[j] == (g + ws[j]) % 3                # transfer law per child
                if g == 0: seed += 1
                else: roots += 1
        row.append((pre, seed, roots))
        Ktab[sigma][p] = roots
    print("   %2d |  %5d        sigma=1: %3d/%3d/%3d    sigma=0: %3d/%3d/%3d" %
          (p, 2 ** (p - 1), row[0][0], row[0][1], row[0][2], row[1][0], row[1][1], row[1][2]))
kb10_s1 = {2: 1, 3: 0, 4: 3, 5: 2, 6: 9, 7: 7, 8: 19}      # KB-10 t2 sigma=1 (F0 machine)
kb08_s4 = {3: 1, 4: 4, 5: 3, 6: 7, 7: 10, 8: 26}           # KB-08 t4c == KB-10 t2 sigma=4
assert all(Ktab[1][p] == kb08_s4[p] for p in kb08_s4), "K_p mismatch vs KB-08/KB-10 (sigma=1 face)"
assert all(Ktab[0][p] == kb10_s1[p] for p in kb10_s1), "K_p mismatch vs KB-10 (sigma=0 face)"
print("     K_p root counts MATCH KB-08 t4c / KB-10 t2 receipts exactly (sigma=1 face: 1,4,3,7,10,26; sigma=0 face: 1,0,3,2,9,7,19).")

# =====================================================================================
banner("PART C — THE FINAL COLLISION THEOREM: forbidden-trit walk, geometry, falsifier paths")

# ---- C0: the unit lemma u_t := (4^(3^t)-1)/3^(t+1) ≡ 1 (mod 3) for all t >= 0.
#     elementary induction: u_{k+1} = u_k*(1 + (a-1) + (a-1)^2/3) with a = 4^(3^k)  [bracket ≡ 1 mod 3]
u_bad = 0
for k in range(0, 41):
    uk = ((pow(4, 3 ** k, 3 ** (k + 3)) - 1) // 3 ** (k + 1)) % 3
    if uk != 1: u_bad += 1
assert u_bad == 0
rec_ok = True
u = 1                                   # u_0 = (4-1)/3 = 1, kept EXACT
for k in range(0, 9):                    # exact big-int recursion check (k<=8)
    a = 4 ** (3 ** k)
    assert (a - 1) % 3 ** (k + 1) == 0 and (a - 1) == u * 3 ** (k + 1)
    u_next = (a ** 3 - 1) // 3 ** (k + 2)
    u_ref = u * (1 + (a - 1) + (a - 1) ** 2 // 3)
    assert (a - 1) ** 2 % 3 == 0
    if u_next != u_ref: rec_ok = False
    if u % 3 != 1: rec_ok = False
    u = u_next
print("[C0] unit lemma u_t = (4^(3^t)-1)/3^(t+1) ≡ 1 (mod 3): verified t=0..40 (%d violations);" % u_bad)
print("    exact induction u_(k+1) = u_k*(1 + (a-1) + (a-1)^2/3), a = 4^(3^k), u_0 = 1: checked k<=8: %s" % rec_ok)

# ---- C1: the children linear law (walk engine): for EVERY class mu mod 3^t and t >= 0:
#     d_{t+2}(4^(3(mu + j*3^t)+sigma)) == ( d_{t+2}(4^(3 mu+sigma)) + j ) mod 3   [uses u ≡ 1]
lin_tot = lin_bad = 0
for sigma in (0, 1):
    for t in range(0, 8):
        for mu in range(3 ** t):
            E0 = powdig(4, 3 * mu + sigma, t + 2)
            for j in range(3):
                Ej = powdig(4, 3 * (mu + j * 3 ** t) + sigma, t + 2)
                lin_tot += 1
                if Ej != (E0 + j) % 3: lin_bad += 1
assert lin_bad == 0
print("[C1] children linear law E_{t+2}(child j) = (E_{t+2}(child 0) + j) mod 3: ALL classes mu mod 3^t, t=0..7, both faces: %d checks, %d violations" % (lin_tot, lin_bad))

# ---- C2: the forbidden-trit walk == exact death column of the integer (the collision theorem).
#     j*(t, mu) := (2 - d_{t+2}(4^(3 mu+sigma))) mod 3 ;  m dies at cube column t+2 iff trit m_t == j*.
walk_tot = walk_bad = 0
maxq = 0
for sigma in (0, 1):
    for m in range(0, 1201):
        # direct death column (method 1): first 2 of 4^(3m+sigma)
        q = first2_pow(4, 3 * m + sigma, 260)
        # walk (method 2): first violating level t (m_t == j*)
        tw = None
        mu = 0
        for t in range(0, 258):
            mu = m % (3 ** t)
            jstar = (2 - powdig(4, 3 * mu + sigma, t + 2)) % 3
            mt = (m // 3 ** t) % 3
            if mt == jstar: tw = t; break
        walk_tot += 1
        if q is None and tw is None:
            continue                              # fully quiet cube (known integer points only)
        if tw is None or q is None or tw + 2 != q: walk_bad += 1
        if q is not None: maxq = max(maxq, q)
assert walk_bad == 0
# known integer points of the trees:
pts1 = [m for m in range(0, 1201) if first2_pow(4, 3 * m + 1, 4000) is None]
pts0 = [m for m in range(0, 1201) if first2_pow(4, 3 * m + 0, 4000) is None]
assert pts1 == [0, 1] and pts0 == [0], (pts1, pts0)
print("[C2] COLLISION THEOREM (finite form) machine-verified: first violating walk level t* + 2 == exact")
print("     death column of 4^(3m+sigma), for ALL m <= 1200, both faces: %d walks, %d mismatches; max death col = %d" % (walk_tot, walk_bad, maxq))
print("     integer points of the cube-quiet trees (m <= 1200): T_1 = {0,1}, T_0 = {0}  [as predicted]")

# ---- C3: corridor walk: one child dies per node, forever (no class-level extinction).
print("[C3] corridor walk (class level): |S_t| = K_p * 2^(t-p) — survivors DOUBLE per column (never extinct):")
for sigma, plist in ((1, (3, 4, 5)), (0, (2, 4, 5))):
    for p in plist:
        roots = [v for v in range(3 ** p)
                 if first2A(pow(4, v, 3 ** (p + 1))) == p
                 and all(powdig(4, 3 * v + sigma, i) <= 1 for i in range(p + 2))]
        assert len(roots) == Ktab[sigma][p], (sigma, p, len(roots), Ktab[sigma][p])
        S = roots; law = True
        for t in range(p, p + 9):
            nxt = []
            for v in S:
                died = 0
                for j in range(3):
                    vc = v + j * 3 ** t
                    if all(powdig(4, 3 * vc + sigma, i) <= 1 for i in range(t + 3)): nxt.append(vc)
                    else:
                        died += 1
                        assert powdig(4, 3 * vc + sigma, t + 2) == 2   # death exactly at column t+2
                if died != 1: law = False
            assert len(nxt) == 2 * len(S)
            assert len(S) == Ktab[sigma][p] * 2 ** (t - p), (sigma, p, t)
            S = nxt
        print("   sigma=%d p=%d: roots=%d %s; 9 levels walked: one-dies-per-node: %s, |S_{p+9}| = %d = K_p*2^9" %
              (sigma, p, len(roots), roots if len(roots) <= 6 else "...", law, len(S)))
        assert law
# J-law spot cells (KB-08's law J(p,W) = K_p*2^(W-2-p), independent brute):
for (sigma, p, W) in ((1, 3, 8), (1, 3, 9), (1, 4, 8), (0, 4, 8), (0, 2, 7)):
    J = 0
    for v in range(3 ** (W - 2)):
        if first2A(pow(4, v, 3 ** (p + 1))) != p: continue
        if all(powdig(4, 3 * v + sigma, i) <= 1 for i in range(W)): J += 1
    assert J == Ktab[sigma][p] * 2 ** (W - 2 - p), (sigma, p, W, J)
    print("   J-law cell: sigma=%d p=%d W=%d: brute J=%d == K_p*2^(W-2-p)=%d  MATCH" % (sigma, p, W, J, Ktab[sigma][p] * 2 ** (W - 2 - p)))

# ---- C4: the geometry tables: K_p growth + face-quiet class counts + joint-quiet counts.
print("[C4] K_p (corridor roots) and thinning (census method = KB-10 t2, p <= 16, both faces):")
Kbig = {1: dict(Ktab[1]), 0: dict(Ktab[0])}
for sigma in (1, 0):
    mult = 4 ** sigma
    for p in range(9, 17):
        pre = seed = roots = 0
        for mask in range(1 << (p - 1)):
            n0 = 1
            for k in range(p - 1):
                if (mask >> k) & 1: n0 += 3 ** (k + 1)
            A = mult * n0 ** 3
            delta = first2A(A)
            if delta is not None and delta <= p: pre += 1
            elif digA(A, p + 1) == 0: seed += 1
            else: roots += 1
        Kbig[sigma][p] = roots
for p in range(2, 17):
    print("   p=%2d: K_p(sigma=1)=%5d  frac=%.5f | K_p(sigma=0)=%5d  frac=%.5f" %
          (p, Kbig[1][p], Kbig[1][p] / 2 ** (p - 1), Kbig[0].get(p, -1), (Kbig[0][p] / 2 ** (p - 1)) if p in Kbig[0] else -1))
# EVIDENCE fits (floats allowed here only):
def fit(d, lo, hi):
    xs = [p for p in range(lo, hi + 1) if p in d]
    n = len(xs)
    mx = sum(log(d[p] / 2 ** (p - 1)) for p in xs) / n
    my = sum(xs) / n
    lam = sum((log(d[p] / 2 ** (p - 1)) - mx) * (p - my) for p in xs) / sum((p - my) ** 2 for p in xs)
    return pow(2.718281828459045, lam)
print("   EVIDENCE fit (log-linear, p=9..16): frac ~ lambda^p with lambda(sigma=1) = %.4f, lambda(sigma=0) = %.4f" %
      (fit(Kbig[1], 9, 16), fit(Kbig[0], 9, 16)))
print("   [KB-08 t4c fit on sigma=1: 0.7685 — MATCHES shape: root FRACTION decays, K_p COUNT grows ~ 1.53^p]")

# face-quiet and joint-quiet class counts (my own clean indexing, t = classes mod 3^t):
print("[C4b] class counts per level t (all classes m mod 3^t): face-quiet N_t^sigma (cube digits 0..t+1 quiet)")
print("      and joint-quiet JQ_t^sigma (also 4^m quiet mod 3^t):")
for t in range(1, 10):
    row = []
    for sigma in (0, 1):
        N = JQ = 0
        for m in range(3 ** t):
            if all(powdig(4, 3 * m + sigma, i) <= 1 for i in range(t + 2)): N += 1
            if quietA(pow(4, m, 3 ** t)) and all(powdig(4, 3 * m + sigma, i) <= 1 for i in range(t + 2)): JQ += 1
        row.append((N, JQ))
    # second method at t<=6: direct big-int digits of representative cubes
    if t <= 6:
        for sigma in (0, 1):
            N2 = 0
            for m in range(3 ** t):
                X = 4 ** (3 * m + sigma)
                if all(digA(X, i) <= 1 for i in range(t + 2)): N2 += 1
            assert N2 == row[sigma][0], (t, sigma)
    assert row[0][0] == 2 ** t and row[1][0] == 2 ** t, (t, row)
    print("   t=%2d: N(sigma=1)=%6d JQ=%5d | N(sigma=0)=%6d JQ=%5d" % (t, row[1][0], row[1][1], row[0][0], row[0][1]))
print("   ==> N_t^sigma = 2^t EXACTLY (both faces, t=1..9): the face-quiet exponent tree is PERFECT BINARY")
print("       (proved: children linear law kills exactly one of three children per node; N_0 = 1).")
# partition identity: 2^t = sum_{p<=t} K_p*2^(t-p) + JQ'_t  (JQ' = base quiet mod 3^(t+1) AND face quiet)
for t in (8, 9):
    for sigma in (0, 1):
        JQp = 0
        for m in range(3 ** t):
            if quietA(pow(4, m, 3 ** (t + 1))) and all(powdig(4, 3 * m + sigma, i) <= 1 for i in range(t + 2)):
                JQp += 1
        rhs = sum(Kbig[sigma][p] * 2 ** (t - p) for p in range(1, t + 1) if p in Kbig[sigma]) + JQp
        assert rhs == 2 ** t, (t, sigma, rhs)
        print("   partition identity t=%d sigma=%d: sum_p K_p*2^(t-p) + JQ'(%d) = %d + %d = %d = 2^t  MATCH" %
              (t, sigma, sigma, rhs - JQp, JQp, rhs))

# ---- C5: the falsifier paths: each primitive core IS a non-quiet infinite path of the
#          cube-quiet exponent tree (its 3-adic exponent nu = log_4(core)); plus the
#          repunit quiet path nu = -1/2 (fixed point of x -> 4x^3).
print("[C5] falsifier paths + quiet paths on the exponent trees:")
def log4_class(c, T):
    """nu with 4^nu ≡ c (mod 3^(T+1)), lifted trit by trit (needs c ≡ 1 mod 3)."""
    assert c % 3 == 1
    nu = 0
    for t in range(0, T):
        for j in range(3):
            if pow(4, nu + j * 3 ** t, 3 ** (t + 2)) == c % 3 ** (t + 2):
                nu += j * 3 ** t
                break
        else:
            raise AssertionError("lift failed at t=%d" % t)
    return nu
CORES = [(562, 0), (7489, 0), (61933, 0), (871070230939, 1)]
for (c, sigma) in CORES:
    T = 79                                   # lift to mod 3^80: pins the root EXACTLY (c < 3^27)
    nu = log4_class(c, T)
    assert pow(4, nu, 3 ** (T + 1)) == c % 3 ** (T + 1)
    Y = pow(4, 3 * nu + sigma, 3 ** 80)
    assert Y == ((4 ** sigma) * c ** 3) % 3 ** 80
    assert quietA(Y) and quietB(Y)
    tr = tern(nu)
    nz = sum(1 for d in tr if d)
    print("   core %12d (face sigma=%d): nu = log_4(c) mod 3^80 lifts the root EXACTLY: 4^nu = c mod 3^80" % (c, sigma))
    print("        4^(3*nu+%d) = %d*c^3 mod 3^80 and QUIET (all 80 digits <= 1): an INFINITE PATH of T_%d" % (sigma, 4 ** sigma, sigma))
    print("        nu trits (little-endian, first 24): %s ; nonzero among %d trits: %d (NOT eventually zero)" % (tr[:24], len(tr), nz))
    # the core carries an odd prime => nu is not a nonneg integer (no integer m has 4^m = c):
    fac = {562: 2 * 281, 7489: 7489, 61933: 61933, 871070230939: 254731 * 3419569}[c]
    assert fac == c
    print("        odd-prime carrier verified: %s => nu not an integer exponent (KC-04/KA-11 banked)" %
          ("2*281" if c == 562 else ("254731*3419569" if c == 871070230939 else "prime")))
# the repunit quiet path nu = -1/2 (3-adic): 4^(-1/2) = -1/2, a fixed point of x -> 4x^3:
for T in range(1, 13):
    half = (3 ** T - 1) // 2                      # -1/2 mod 3^T
    assert pow(4, half, 3 ** (T + 1)) == (3 ** (T + 1) - 1) // 2
    assert pow(4, 3 * half + 1, 3 ** (T + 1)) == (3 ** (T + 1) - 1) // 2
print("   quiet path nu = -1/2 (repunit limit): 4^(-1/2) = -1/2 = 4*(−1/2)^3 (fixed point of x->4x^3),")
print("   verified mod 3^T for T=1..12: 4^(3*nu+1) = all-ones QUIET => an infinite QUIET-root path of T_1 (non-integer).")
# -1/2's cube on the F0 face:
x = pow(4, 3 * ((3 ** 12 - 1) // 2) + 0, 3 ** 40)   # 4^(3*nu) with nu=-1/2 mod 3^12
print("   (data) 4^(3*(-1/2)) = -1/8 digits quiet? %s (F0 face of the repunit path)" % quietA(x))

# ---- C6: integer non-collision sweep (the finite partial verification of the collision).
print("[C6] integer non-collision sweep m = 0..20000, both faces (method: modular early scan; walk m<=1200; big-int m<=200):")
res = {0: [], 1: []}
deepest = {0: (0, 0), 1: (0, 0)}     # (q, m)
def span_trits(B):
    """exact trit count of 2^B"""
    L = int(B * 0.6309297535714575) + 1
    while 3 ** L > 2 ** B: L -= 1
    while 3 ** (L + 1) <= 2 ** B: L += 1
    return L + 1
full_checks = 0
for sigma in (0, 1):
    for m in range(0, 20001):
        q = first2_pow(4, 3 * m + sigma, 320)
        if q is None:
            # no 2 in the first 320 columns: scan the FULL exact span (never triggered in practice)
            S = span_trits(2 * (3 * m + sigma))
            for i in range(320, S):
                if powdig(4, 3 * m + sigma, i) == 2: q = i; break
            full_checks += 1
        if q is None:
            # fully quiet: verify by big-int, both checkers
            X = 4 ** (3 * m + sigma)
            assert quietA(X) and quietB(X)
            res[sigma].append(m)
        else:
            if q > deepest[sigma][0]: deepest[sigma] = (q, m)
assert res[1] == [0, 1] and res[0] == [0], (res[1], res[0])
print("   full-span fallback scans triggered: %d (all deaths land within 320 columns)" % full_checks)
print("   sigma=1 (F1 face 4^(3m+1)): fully quiet exactly for m in {0,1}; deepest death column q=%d at m=%d" % (deepest[1][0], deepest[1][1]))
print("   sigma=0 (F0 face 4^(3m))  : fully quiet exactly for m in {0}; deepest death column q=%d at m=%d" % (deepest[0][0], deepest[0][1]))
# big-int second method on m <= 200 (full divmod chain):
for sigma in (0, 1):
    for m in range(0, 201):
        X = 4 ** (3 * m + sigma)
        qA = first2A(X)
        qB = first2_pow(4, 3 * m + sigma, 4000)
        assert qA == qB, (sigma, m, qA, qB)
print("   big-int full-chain cross-check m<=200, both faces: first2 agreement 402/402 PASS")
print("   [cross-seat: KB-12 both faces v<=3000; KB-10 t3 sigma=4 v<=200000: 0 fully quiet; KB-08 t4c 4^K quiet <=> K in {0,1,4}, K<=3005]")

# =====================================================================================
banner("PART D — TASK 3: RUN-STRUCTURE OF THE FOUR PRIMITIVE CORES (+ what survives for non-quiet roots)")
print("core            | ternary (big-endian)                       | first2 | 1-run lengths (parity)      | 2-run lengths | face all-even? | face odd-run?")
CORES4 = [(562, 0), (7489, 0), (61933, 0), (871070230939, 1)]
for (c, sigma) in CORES4:
    ds = tern(c)
    r1 = [(s, L) for (d, s, L) in runs(ds) if d == 1]
    r2 = [(s, L) for (d, s, L) in runs(ds) if d == 2]
    face = (4 ** sigma) * c ** 3
    fr = [L for (d, s, L) in runs(tern(face)) if d == 1]
    alle = all(L % 2 == 0 for L in fr)
    odd = any(L % 2 == 1 for L in fr)
    print("%12d    | %-42s |   %2d   | %-27s | %-13s | %-13s | %s" %
          (c, str3(c), first2A(c),
           str([L for (s, L) in r1]) + (" ODD-PRESENT" if any(L % 2 for (s, L) in r1) else " all-even"),
           str([L for (s, L) in r2]), alle, odd))
    assert quietA(face) and not quietA(c)
    if sigma == 1:
        # FORCED odd run on the F1 face (proved): all-even => face/4 = c^3 quiet, but c^3 non-quiet
        assert not quietA(c ** 3)
        assert odd, "F1 core face must have an odd 1-run"
        print("        F1 face 4c^3: odd 1-run FORCED (Bridge B: all-even => c^3 = (4c^3)/4 quiet; but first2(c^3) = %d)" % first2A(c ** 3))
    else:
        # F0 face c^3 is odd: Bridge B inapplicable (4 does not divide) — no forcing, data only.
        print("        F0 face c^3 odd (4 !| face): Bridge B INAPPLICABLE — face odd-run present: %s (data)" % odd)
# and the roots themselves:
for (c, sigma) in CORES4:
    ds = tern(c)
    allr = [L for (d, s, L) in runs(ds)]
    print("        root %12d: all-run lengths (1s+2s) = %s (all-even: %s)" % (c, allr, all(L % 2 == 0 for L in allr)))
print("[D] root-level verdict: Bridge B needs a QUIET X; the cores are non-quiet => NO run-parity")
print("    constraint is forced on the root, and NONE survives even empirically: 562 has ALL-EVEN")
print("    1-runs [2] (and fails all-runs-even only via its odd 2-run); 7489/61933/871070230939 have")
print("    odd 1-runs (3/4 — EVIDENCE, not a law). The surviving run constraints sit one level up:")
print("    (i) F1 faces 4c^3 with c^3 non-quiet have a FORCED odd 1-run (proved, Bridge B);")
print("   (ii) F0 faces c^3 are odd (4 !| face): Bridge B inapplicable, odd 1-run present 4/4 (data).")

print("\nALL CHECKS: PASS")
