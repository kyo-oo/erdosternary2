#!/usr/bin/env python3
# KG-02 (Operation 114, adversarial audit of KD-01 + KE-07 C1).
# ATTACK 1: the perfect-binary law N_t^sigma = 2^t — exact-definition stress test.
# KD-01 section 3.4 / KE-07 C1a definition under audit:
#   N_t^sigma := #{m in [0,3^t) : 4^(3m+sigma) quiet mod 3^(t+2)}   (i.e. digits 0..t+1 all <= 1)
# Methods here (all independent of KD-01/KE-07 code):
#   M1: per-t full enumeration, incremental x <- 64x mod 3^(t+2), t = 0..12, both faces
#   M2: exact big-int powers (no modular arithmetic), t = 0..7, both faces
#   M3: tree descent to t = 20 (mod 3^23), per-node digit-share + children-linear asserts,
#       counting children digits by direct computation (not by the linear law)
#   M4: naive-convention table  Nconv(t,sigma,c) = #{m mod 3^t : quiet mod 3^(t+c)}, c in {0,1,3}
#       -> resolves the charter's "N_1 = 3 ??" / level-shift question.
import time
LOG = open('/home/z/breach-reports/K-work/KG-02/kg02_t1_tree.log', 'w', buffering=1)
def P(*a):
    s = ' '.join(str(x) for x in a)
    print(s); LOG.write(s + '\n')

def quiet_upto(x, k):
    # first k ternary digits of x (positions 0..k-1) all <= 1?  early exit
    for _ in range(k):
        if x % 3 == 2: return False
        x //= 3
    return True

def digits3(x, k):
    ds = []
    for _ in range(k):
        ds.append(x % 3); x //= 3
    return ds

def dcol_big(X, p):   # digit p of exact integer X
    return (X // 3**p) % 3

t0 = time.time()
P("=== KG-02 ATTACK 1: perfect-binary law, exact definition under stress ===")

# ---------------- S0: forced prefix / first split (the charter's level-shift worry) ---------
P("\n--- S0: forced prefix and the first binary split ---")
for sigma in (0, 1):
    xs = set()
    for m in range(81):
        xs.add(pow(4, 3*m+sigma, 9))
    P(f"sigma={sigma}: 4^(3m+sigma) mod 9 over m=0..80 is the SINGLETON {sorted(xs)}"
      f"  -> digits 0,1 constant; quiet mod 9 ALWAYS (the +2 forced prefix)")
    # charter's "{4,7}" claim check: 4*64^m mod 9:
    P(f"   charter said '{{4,7}}': actually 64 = 1 mod 9 so 4*64^m mod 9 == 4 always; "
      f"sigma=0: 1 (=01_3), sigma=1: 4 (=11_3). d_0=1, d_1=sigma. FORCED, never 2.")
P("E_0 check: 4^K mod 3 == 1 for all K (4 = 1 mod 3):", all(pow(4, K, 3) == 1 for K in range(200)))
# mod 27 first split table
for sigma in (0, 1):
    P(f"sigma={sigma}: 4^(3m+sigma) mod 27, m=0,1,2 (ternary digits low->high):")
    for m in range(3):
        v = pow(4, 3*m+sigma, 27)
        P(f"   m={m}: {v:2d} = {digits3(v,3)}  quiet_mod27={quiet_upto(v,3)}")
    P("   -> exactly one of the three level-0 children dies (m=2, digit 2 = 2): N_1 = 2 = 2^1."
      "  The naive 'quiet mod 3^t' reading would give N_1 = 3 (all classes): discrepancy RESOLVED by the +2.")

# ---------------- S1: naive-convention table -----------------------------------------------
P("\n--- S1: naive conventions Nconv(t,sigma,c) = #{m in [0,3^t): 4^(3m+s) quiet mod 3^(t+c)} ---")
def Nconv(t, sigma, c):
    M = 3**(t+c)
    x = pow(4, sigma, M)
    N = 0
    for m in range(3**t):
        if quiet_upto(x, t+c): N += 1
        x = x*64 % M
    return N
for sigma in (0, 1):
    P(f"sigma={sigma}:")
    for c in (0, 1, 2, 3):
        row = [Nconv(t, sigma, c) for t in range(0, 9)]
        P(f"  c={c} (quiet mod 3^(t+{c})): t=0..8 -> {row}")
    P("  laws: c=0: N=1 (t=0), 3 (t=1), 9*2^(t-2) (t>=2); c=1: 3*2^(t-1) (t>=1); "
      "c=2: 2^t; c=3: no clean power law (j*-dependent).")
    # assert the derived formulas
    assert Nconv(1, sigma, 0) == 3
    for t in range(2, 9):
        assert Nconv(t, sigma, 0) == 9 * 2**(t-2), (sigma, t)
    for t in range(1, 9):
        assert Nconv(t, sigma, 1) == 3 * 2**(t-1), (sigma, t)
P("=> The ONLY modulus convention giving N_t = 2^t is exactly 3^(t+2). The +2 is the length of the"
  " forced 2-digit prefix (digits 0,1 constant). Under 'quiet mod 3^t' the count is 9*2^(t-2) (t>=2),"
  " 3 at t=1 — i.e. the charter's feared N_1=3 is REAL but belongs to the WRONG convention; the"
  " constant in '2^(t-c)' is not a power of 2: it is 3^2 * 2^(-2), i.e. two extra free trits.")

# ---------------- S2: M1 per-t full enumeration, t = 0..12 ----------------------------------
P("\n--- S2 (M1): per-t full enumeration (assumption-free), t=0..12, both faces ---")
for sigma in (0, 1):
    res = []
    for t in range(0, 13):
        M = 3**(t+2)
        x = pow(4, sigma, M)
        N = 0
        for m in range(3**t):
            if quiet_upto(x, t+2): N += 1
            x = x*64 % M
        res.append(N)
        assert N == 2**t, (sigma, t, N)
    P(f"sigma={sigma}: N_t, t=0..12 = {res}  == 2^t for every t  [classes counted: {sum(3**t for t in range(13))}]")

# ---------------- S3: M2 exact big-int, t = 0..7 -------------------------------------------
P("\n--- S3 (M2): exact big-int powers (no modular arith), t=0..7, both faces ---")
for sigma in (0, 1):
    res = []
    for t in range(0, 8):
        N = 0
        X = 4**sigma
        for m in range(3**t):
            if quiet_upto(X % 3**(t+2), t+2): N += 1
            X = X * 64        # exact 4^(3(m+1)+sigma)
        res.append(N)
        assert N == 2**t, (sigma, t, N)
    P(f"sigma={sigma}: N_t (big-int exact) t=0..7 = {res} == 2^t")

# ---------------- S4: M3 tree descent to t = 20 --------------------------------------------
P("\n--- S4 (M3): tree descent to t=20, per-node digit-share + children-linear + exactly-2-of-3 asserts ---")
def tree_descent(T, sigma, census_levels=8):
    MOD = 3**(T+3)
    x0 = pow(4, sigma, MOD)
    assert quiet_upto(x0, 2), "N_0 != 1: root class not quiet mod 9"
    surv = [x0]
    P(f"  sigma={sigma}: N_0 = 1 (4^{sigma} = {digits3(x0 % 9, 2)} quiet mod 9) OK")
    counts = [1]
    jcensus = {}   # level -> [count j*==0, j*==1, j*==2] over survivor nodes
    first2surv = None   # first (t, child, jstar) with surviving trit 2 at a node
    for t in range(0, T):
        w = pow(4, 3**(t+1), MOD)
        wj = [1, w, w*w % MOD]
        p3 = 3**(t+2)
        if t < census_levels:
            jcensus[t] = [0, 0, 0]
        new = []
        for x in surv:
            D = (x // p3) % 3
            if t < census_levels:
                jcensus[t][(2 - D) % 3] += 1
            ds = []
            for j in range(3):
                xj = x * wj[j] % MOD
                assert (xj - x) % p3 == 0, "digit-share failed"       # 4^(3^{t+1}) = 1 mod 3^(t+2)
                d = (xj // p3) % 3
                assert d == (D + j) % 3, "children-linear failed"      # verified, not assumed
                ds.append(d)
                if ds[j] != 2:
                    new.append(xj)
                    if first2surv is None and j == 2:
                        first2surv = (t, j, (2 - D) % 3)
            assert sum(1 for d in ds if d == 2) == 1, "not exactly one dead child"
            assert [j for j in range(3) if ds[j] == 2] == [(2 - D) % 3], "dead child != j*"
        surv = new
        counts.append(len(surv))
        assert len(surv) == 2**(t+1), (sigma, t+1, len(surv))
        if (t+1) % 4 == 0 or t+1 == T:
            assert len(set(surv)) == len(surv), "survivor x-values collide"
    P(f"  sigma={sigma}: N_t = 2^t for t = 0..{T}: {counts[:6]}...{counts[-4:]}  "
      f"(N_{T} = {counts[-1]} = 2^{T} = {2**T})  survivor-nodes total {sum(counts)}")
    P(f"  sigma={sigma}: j*-census over survivor nodes, levels 0..{census_levels-1} [j*=0, j*=1, j*=2]:")
    for t in range(census_levels):
        P(f"    level {t}: nodes={2**t:6d}  j*0={jcensus[t][0]:6d}  j*1={jcensus[t][1]:6d}  j*2={jcensus[t][2]:6d}")
    P(f"  sigma={sigma}: first node whose surviving children include TRIT 2 (j* != 2): {first2surv}"
      f"  -> literal reading 'tree = {{0,1}}^inf' in raw trit labels is FALSE;"
      f"  perfect-binary structure is the true claim.")
    return counts

c20_0 = tree_descent(20, 0)
c20_1 = tree_descent(20, 1)
assert c20_0 == c20_1 == [2**t for t in range(21)]

# exhibit an explicit survivor class whose trit path contains a 2 (sigma=1, from S4 census):
# rebuild small descent with class labels:
def tree_with_labels(T, sigma):
    MOD = 3**(T+3)
    surv = [(0, pow(4, sigma, MOD))]     # (class label mu, x)
    witness = None
    for t in range(T):
        w = pow(4, 3**(t+1), MOD); wj = [1, w, w*w % MOD]; p3 = 3**(t+2)
        new = []
        for mu, x in surv:
            D = (x // p3) % 3
            for j in range(3):
                xj = x * wj[j] % MOD
                if (xj // p3) % 3 != 2:
                    new.append((mu + j * 3**t, xj))
                    if witness is None and j == 2:
                        witness = (t, mu + j*3**t)
                        # verify this class is a genuine survivor to level t+1:
                        M = 3**(t+3)
                        xv = pow(4, 3*(mu + j*3**t) + sigma, M)
                        assert quiet_upto(xv, t+3), "witness class not actually quiet"
        surv = new
    return witness
w1 = tree_with_labels(6, 1)
w0 = tree_with_labels(6, 0)
P(f"explicit survivor-with-trit-2 class: sigma=1 level-6 descent witness (t, class) = {w1}; sigma=0 = {w0}"
  f" (class verified quiet mod 3^(t+3) by independent modpow)")
if w1:
    t, mu = w1
    P(f"  sigma=1: class m = {mu} mod 3^{t+1} survives to level {t+1}; its trits: {digits3(mu, t+2)}"
      f" (contains 2) => survivor paths are NOT literally in {{0,1}}^inf.")

# ---------------- S5: unit lemma + order law (the proofs' engines) ---------------------------
P("\n--- S5: unit lemma u_t = (4^(3^t)-1)/3^(t+1) == 1 mod 3, and ord law ---")
for t in range(0, 41):
    M = 3**(t+3)
    u = (pow(4, 3**t, M) - 1) // 3**(t+1)
    assert u % 3 == 1, t
for t in range(0, 13):
    u = (4**(3**t) - 1) // 3**(t+1)   # exact big-int
    assert u % 3 == 1, t
P("u_t == 1 mod 3 verified t=0..40 (modular) and t=0..12 (exact big-int).")
for p in range(2, 26):
    assert pow(4, 3**(p-1), 3**p) == 1
    assert pow(4, 3**(p-2), 3**p) != 1
P("ord_{3^p}(4) = 3^(p-1) exactly, p=2..25 (=> period law d_p(4^K) <- K mod 3^p).")
# period law spot check incl. minimality witnesses
import random
random.seed(114002)
chk = 0
for p in range(1, 13):
    for _ in range(50):
        K = random.randrange(0, 3**p * 7)
        assert dcol_big(4**K % 3**(p+2), p) == (pow(4, K, 3**(p+1)) // 3**p) % 3
        chk += 1
P(f"d_p extraction cross-check (big-int vs modular weapon): {chk} checks, 0 mismatches.")

P(f"\nALL ATTACK-1 CHECKS PASS. total {time.time()-t0:.1f}s")
