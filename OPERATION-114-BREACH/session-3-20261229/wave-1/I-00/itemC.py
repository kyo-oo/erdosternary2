# I-00 audit, item C: odometer law, string bijection, tree sizes.
# Definitions used here (stated explicitly, LSB-indexed digits, quiet(x) = all digits in {0,1}):
#  (C1) Odometer: d_P(4^(v + r*3^(P-1))) = (d_P(4^v) + r) mod 3 for v < 3^(P-1), r in {0,1,2}.
#  (C2) String bijection: v mod 3^M -> (d_1(4^v),...,d_M(4^v)) is a bijection onto {0,1,2}^M.
#  (C3) Cube trees (K-WAVE-BRIEF s1, frozen definitions): S_eps,t := {r mod 3^t : 3∤r, 4^eps * r^3 quiet mod 3^t}.
#       Corpus claim |S_eps,t| = 3*2^(t-2) for t >= 2.
#  (C4) Exponent-class trees N_t^sigma := #{m mod 3^t : 4^(3m+sigma) quiet mod 3^(t+2)} = 2^t (KG-02 convention as
#       literally stated) and the variant with quiet mod 3^(t+1).
#  (C5) "quiet classes" R_P -- the corpus text is ambiguous/inconsistent (2^(P-1) in the briefs, 3*2^(P-1) in V61).
#       Candidates computed:
#       RA_P = {K mod 3^P     : 4^K quiet mod 3^P}
#       RB_P = {K mod 3^P     : 4^K quiet mod 3^(P+1)}
#       RC_P = {K mod 3^(P-1) : 4^K quiet mod 3^P}      (split by K mod 3)
#       RD_P = {K mod 3^P     : 4^K quiet mod 3^(P+2)}
#       Corpus: |R_P| = 2^(P-1) with split (2^(P-2),2^(P-2),0) over K mod 3; live classes mod 9 = {0,1,3,4}.
import time, sys

T0 = 10
TAB_N = 3**T0
quiet_tab = bytearray(TAB_N)
quiet_tab[0] = 1
for c in range(1, TAB_N):
    quiet_tab[c] = 1 if (quiet_tab[c // 3] and c % 3 != 2) else 0
assert sum(quiet_tab) == 2**T0

def quiet_mod(x, t):
    """all digits 0..t-1 of x in {0,1}"""
    x %= 3**t
    while t > T0:
        x, lo = divmod(x, 3**T0)
        if not quiet_tab[lo]:
            return False
        t -= T0
    return quiet_tab[x] == 1

t0 = time.time()
# ---------------- (C1) odometer law, P = 1..12, exhaustive ----------------
PMAX = 12
tot_bad = 0
tot_chk = 0
for P in range(1, PMAX + 1):
    mod = 3**(P + 1)
    step = 3**(P - 1)
    x = 1
    dP = []
    for v in range(3 * step):
        dP.append((x // 3**P) % 3)
        x = x * 4 % mod
    bad = sum(1 for v in range(step) for r in range(3) if dP[v + r * step] != (dP[v] + r) % 3)
    tot_bad += bad
    tot_chk += 3 * step
    if bad or P in (1, PMAX):
        print("(C1) odometer P=%d : mismatches %d (assertions %d)" % (P, bad, 3 * step))
print("(C1) odometer law P=1..%d exhaustive: assertions %d, mismatches %d -> %s  t=%.1fs"
      % (PMAX, tot_chk, tot_bad, "MATCH" if tot_bad == 0 else "MISMATCH", time.time() - t0))

# ---------------- (C2) string bijection, M = 1..12 ----------------
t0 = time.time()
bad = 0
for M in range(1, 13):
    mod = 3**(M + 1)
    x = 1
    seen = set()
    for v in range(3**M):
        y = x // 3
        s = 0
        for i in range(M):
            s = s * 3 + y % 3
            y //= 3
        seen.add(s)
        x = x * 4 % mod
    ok = len(seen) == 3**M
    bad += (not ok)
    if M <= 8 or M == 12:
        print("(C2) M=%2d : distinct strings %8d of %8d  %s" % (M, len(seen), 3**M, "MATCH" if ok else "MISMATCH"))
print("(C2) string bijection M=1..12: mismatches %d -> %s  t=%.1fs" % (bad, "MATCH" if bad == 0 else "MISMATCH", time.time() - t0))

# ---------------- (C3) S_eps,t: direct to t = 12, exact lift (every child re-checked) to t = 18 ----------------
t0 = time.time()
for eps in (0, 1):
    S = []
    for t in range(1, 19):
        pred = 1 if t == 1 else 3 * 2**(t - 2)
        if t <= 12:
            mod = 3**t
            S = [r for r in range(1, mod) if r % 3 and quiet_mod(4**eps * pow(r, 3, mod) % mod, t)]
            kind = "direct    "
        else:
            mod = 3**(t)
            newS = []
            for r in S:
                for j in range(3):
                    rr = r + j * 3**(t - 1)
                    if quiet_mod(4**eps * pow(rr, 3, mod) % mod, t):
                        newS.append(rr)
            S = newS
            kind = "exact lift"
        if t <= 14 or t == 18:
            print("(C3) eps=%d t=%2d %s: |S_eps,t|=%8d  corpus 3*2^(t-2)=%8d  %s" % (eps, t, kind, len(S), pred, "MATCH" if len(S) == pred else "MISMATCH"))
    print("      t=%.1fs" % (time.time() - t0))

# Theorem A (branching law) bonus: children of r in S_eps,t: exactly one dies, killed j* = (2 - D) mod 3, D = d_t(4^eps r^3)
t0 = time.time()
for eps in (0, 1):
    for t in range(1, 11):
        mod = 3**(t + 1)
        n_par = 0
        viol = 0
        for r in range(1, 3**t):
            if r % 3 == 0:
                continue
            q0 = 4**eps * pow(r, 3, mod) % mod
            if not quiet_mod(q0 % 3**t, t):
                continue
            n_par += 1
            D = q0 // 3**(t + 1) % 3      # D = d_{t+1}(4^eps r^3) mod 3
            alive = [j for j in range(3) if quiet_mod(4**eps * pow(r + j * 3**t, 3, mod) % mod, t + 1)]
            digits = [((4**eps * pow(r + j * 3**t, 3, mod)) // 3**(t + 1)) % 3 for j in range(3)]
            if len(alive) != 2 or (2 - D) % 3 in alive or digits != [(D + j) % 3 for j in range(3)]:
                viol += 1
        print("      Theorem A eps=%d t=%2d: parents %7d, violations %d" % (eps, t, n_par, viol))
print("      t=%.1fs" % (time.time() - t0))

# ---------------- (C5) exponent-class trees, direct to P = 14 ----------------
t0 = time.time()
PDIR = 14
for P in range(1, PDIR + 1):
    mod = 3**(P + 2)
    x = 1
    ra = rb = rc = rd = 0
    split = [0, 0, 0]
    live9 = []
    for K in range(3**P):
        qP = quiet_mod(x % 3**P, P)
        if qP:
            ra += 1
        if quiet_mod(x % 3**(P + 1), P + 1):
            rb += 1
        if quiet_mod(x, P + 2):
            rd += 1
        if P >= 2 and K < 3**(P - 1) and qP:
            rc += 1
            split[K % 3] += 1
            if P == 3:
                live9.append(K)
        x = x * 4 % mod
    print("(C5) P=%2d : |RA|=%7d (3*2^(P-1)=%7d) |RB|=%7d (2^P=%7d) |RC|=%7d (2^(P-1)=%7d) split(K mod 3)=%s (corpus (2^(P-2),2^(P-2),0)=%s) |RD|=%6d"
          % (P, ra, 3 * 2**(P - 1), rb, 2**P, rc, 2**(P - 1), split, [2**(P - 2) if P >= 2 else None] * 2 + [0], rd))
    if P == 3:
        print("      RC_3 = classes K mod 9 with 4^K quiet mod 27 : %s  (corpus: live classes mod 9 = {0,1,3,4})" % sorted(live9))
print("      t=%.1fs" % (time.time() - t0))

# exact lift of RC_P to P = 18: each lifted class checked by direct pow
t0 = time.time()
P = PDIR
mod = 3**(P + 1)
S = [K for K in range(3**(P - 1)) if quiet_mod(pow(4, K, mod) % 3**P, P)]
assert len(S) == 2**(P - 1)
while P < 18:
    P += 1
    mod = 3**(P + 1)
    S = [K + r * 3**(P - 2) for K in S for r in range(3) if quiet_mod(pow(4, K + r * 3**(P - 2), mod) % 3**P, P)]
    split = [sum(1 for K in S if K % 3 == i) for i in range(3)]
    print("(C5) lift RC_P exact P=%2d : |RC|=%8d  2^(P-1)=%8d  %s  split=%s" % (P, len(S), 2**(P - 1), "MATCH" if len(S) == 2**(P - 1) else "MISMATCH", split))
print("      t=%.1fs" % (time.time() - t0))

# ---------------- (C4) N_t^sigma ----------------
t0 = time.time()
for t in range(0, 13):
    mod = 3**(t + 3)
    n_lit = [0, 0]
    n_alt = [0, 0]
    for sig in (0, 1):
        x = pow(4, sig, mod)
        for m in range(3**t):
            if quiet_mod(x % 3**(t + 2), t + 2):
                n_lit[sig] += 1
            if quiet_mod(x % 3**(t + 1), t + 1):
                n_alt[sig] += 1
            x = x * 64 % mod
    print("(C4) t=%2d : N_t (quiet mod 3^(t+2), literal) = %s ; (quiet mod 3^(t+1)) = %s ; corpus 2^t = %d"
          % (t, n_lit, n_alt, 2**t))
print("      t=%.1fs" % (time.time() - t0))
