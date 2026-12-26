# KG-12 Task 3a: TREE LAWS part 1 (third independent engine).
# (a) |S1_t| = 3*2^(t-2) and |S0_t| = 3*2^(t-2), t = 2..18.
#     Method A: brute enumeration of ALL r in [0,3^t), 3-free, quiet check (t <= 10).
#     Method B: tree descent t -> t+1 with DIRECT quiet check per child (no theorem
#                assumed; completeness is the trivial congruence r' mod 3^t in S_t).
# (b) N_t^sigma = 2^t (KG-02 convention: quiet mod 3^(t+2)), t = 0..14, both faces.
#     Method A: per-t full enumeration (t <= 10, assumption-free).
#     Method B: single-pass quiet-depth histogram at T = 14 + exact division
#               (uses the period law; separately verified in Task 3b).
#     Method C: tree descent with per-child direct digit computation (t <= 14).
#     Plus KG-02's convention stress table (c in {0,1,2,3}, t <= 6, both faces).
import sys, time
sys.path.insert(0, '/home/z/breach-reports/K-work/KG-12')
from kg12_lib import Logger

log = Logger('/home/z/breach-reports/K-work/KG-12/kg12_t3a_trees.log')
log("# KG-12 TASK 3a — S1/S0 TREES + EXPONENT-CLASS TREES (engine 3)")

def quiet_mod_digits(x, t):
    """digits 0..t-1 of x all <= 1 (x assumed already reduced mod 3^t)."""
    for _ in range(t):
        x, r = divmod(x, 3)
        if r == 2:
            return False
    return True

# ---------------- (a) S1_t / S0_t ----------------
def brute_S(mult, t):
    """S_{mult}_t = {r in [0,3^t): 3∤r, mult*r^3 quiet mod 3^t}, by full enumeration."""
    M = 3 ** t
    S = []
    for r in range(M):
        if r % 3 == 0:
            continue
        if quiet_mod_digits((mult * r * r * r) % M, t):
            S.append(r)
    return S

def tree_S(mult, t_max, S2):
    """Level-by-level: children r + j*3^t of level-t members, direct quiet check."""
    S = list(S2)
    t = 2
    counts = {2: len(S)}
    while t < t_max:
        M = 3 ** (t + 1)
        step = 3 ** t
        newS = []
        for r in S:
            base = mult * r * r * r
            for j in (0, 1, 2):
                c = r + j * step
                # direct computation, no inheritance shortcut:
                if quiet_mod_digits((mult * c * c * c) % M, t + 1):
                    newS.append(c)
        S = sorted(newS)
        t += 1
        counts[t] = len(S)
    return counts

for mult, name in ((4, "S1"), (1, "S0")):
    t0 = time.time()
    # Method A: brute t <= 10
    for t in range(2, 11):
        S = brute_S(mult, t)
        assert len(S) == 3 * 2 ** (t - 2), (name, t, len(S))
    log(f"[3a-{name}] Method A (brute, all r < 3^t): |{name}_t| = 3*2^(t-2) for t = 2..10 — PASS")
    # Method B: tree descent to t = 18
    S2 = brute_S(mult, 2)
    counts = tree_S(mult, 18, S2)
    for t in range(2, 19):
        assert counts[t] == 3 * 2 ** (t - 2), (name, t, counts[t])
    log(f"[3a-{name}] Method B (tree, direct child checks): |{name}_t| = 3*2^(t-2) for t = 2..18 — "
        f"PASS (|{name}_18| = {counts[18]} = 3*2^16)")
    # set-level agreement of the two methods where they overlap (t = 10)
    S10_tree = None  # recompute via tree to t=10 and compare SETS with brute
    counts10 = tree_S(mult, 10, S2)
    # tree_S returns counts; recompute sets for t=10:
    S = list(S2); t = 2
    while t < 10:
        M = 3 ** (t + 1); step = 3 ** t
        S = sorted(r + j * step for r in S for j in (0, 1, 2)
                   if quiet_mod_digits((mult * (r + j * step) ** 3) % M, t + 1))
        t += 1
    assert S == brute_S(mult, 10)
    log(f"[3a-{name}] Set-level agreement brute == tree at t = 10 ({len(S)} members) — PASS "
        f"[{time.time()-t0:.1f}s]")
# divergence receipt (KA-01: S1_4 \\ S0_4 = {4,31,58}, S0_4 \\ S1_4 = {22,49,76})
S1_4 = brute_S(4, 4); S0_4 = brute_S(1, 4)
assert sorted(set(S1_4) - set(S0_4)) == [4, 31, 58]
assert sorted(set(S0_4) - set(S1_4)) == [22, 49, 76]
log("[3a] receipt: S1_4 \\ S0_4 = {4,31,58}, S0_4 \\ S1_4 = {22,49,76} (KA-01 divergence receipt EXACT)")

# ---------------- (b) N_t^sigma = 2^t ----------------
def enum_N(sigma, t):
    """Method A: enumerate ALL m in [0,3^t), count 4^(3m+sigma) quiet mod 3^(t+2)."""
    M = 3 ** (t + 2)
    x = pow(4, sigma, M)   # m = 0
    cnt = 0
    for m in range(3 ** t):
        if quiet_mod_digits(x, t + 2):
            cnt += 1
        x = (x * 64) % M
    return cnt

def pass_N(sigma, T):
    """Method B: single pass at T (3^T classes), quiet-depth histogram, exact division."""
    M = 3 ** (T + 2)
    x = pow(4, sigma, M)
    hist = [0] * (T + 3)  # first-2 column c in [0..T+1] -> hist[c]; quiet -> T+2
    for m in range(3 ** T):
        y = x
        qd = T + 2
        for p in range(T + 2):
            y, r = divmod(y, 3)
            if r == 2:
                qd = p
                break
        hist[qd] += 1
        x = (x * 64) % M
    # N_t = #{m : quiet through digit t+1} / 3^(T-t)  (period law)
    counts = {}
    for t in range(0, T + 1):
        num = sum(hist[c] for c in range(t + 2, T + 3))
        den = 3 ** (T - t)
        assert num % den == 0, (sigma, t, num, den)
        counts[t] = num // den
    return counts

def tree_N(sigma, T):
    """Method C: survivors at level t are m with face quiet mod 3^(t+2); children
    m + j*3^t checked DIRECTLY (fresh pow, no inheritance)."""
    S = [0]
    counts = {0: 1}
    for t in range(0, T):
        M = 3 ** (t + 3)
        step = 3 ** t
        newS = []
        for mu in S:
            for j in (0, 1, 2):
                m = mu + j * step
                if quiet_mod_digits(pow(4, 3 * m + sigma, M), t + 3):
                    newS.append(m)
        S = sorted(newS)
        counts[t + 1] = len(S)
    return counts

t0 = time.time()
for sigma in (0, 1):
    # Method A: t <= 10
    for t in range(0, 11):
        assert enum_N(sigma, t) == 2 ** t, (sigma, t)
    log(f"[3b] Method A (per-t full enumeration, all m < 3^t): N_t^{sigma} = 2^t for t = 0..10 — PASS")
    # Method B: single pass at T = 14
    cB = pass_N(sigma, 14)
    for t in range(0, 15):
        assert cB[t] == 2 ** t, (sigma, t, cB[t])
    log(f"[3b] Method B (single 3^14 pass + histogram, exact division): N_t^{sigma} = 2^t for t = 0..14 — PASS")
    # Method C: tree to t = 14
    cC = tree_N(sigma, 14)
    for t in range(0, 15):
        assert cC[t] == 2 ** t, (sigma, t)
    log(f"[3b] Method C (tree descent, fresh pow per child): N_t^{sigma} = 2^t for t = 0..14 — PASS "
        f"[N_14 = {cC[14]} = 2^14]")
log(f"[3b] all three methods agree: N_t = 1,2,4,...,16384 both faces, t = 0..14 [{time.time()-t0:.1f}s]")

# KG-02 convention stress table (t <= 6, c in {0,1,2,3}, both faces)
log("[3b] KG-02 convention table (counts by modulus convention 3^(t+c)):")
for c in (0, 1, 2, 3):
    row = []
    for sigma in (0, 1):
        vals = []
        for t in range(1, 7):
            M = 3 ** (t + c)
            x = pow(4, sigma, M)
            cnt = 0
            for m in range(3 ** t):
                if quiet_mod_digits(x, t + c):
                    cnt += 1
                x = (x * 64) % M
            vals.append(cnt)
        row.append(vals)
    log(f"[3b]   c={c}: sigma=0 {row[0]} | sigma=1 {row[1]}")
# verify the KG-02 claims
for sigma in (0, 1):
    for t in range(2, 7):
        M = 3 ** t
        x = pow(4, sigma, M); c0 = 0
        for m in range(3 ** t):
            if quiet_mod_digits(x, t): c0 += 1
            x = (x * 64) % M
        assert c0 == 9 * 2 ** (t - 2), (sigma, t, c0)
    for t in range(1, 7):
        M = 3 ** (t + 1)
        x = pow(4, sigma, M); c1 = 0
        for m in range(3 ** t):
            if quiet_mod_digits(x, t + 1): c1 += 1
            x = (x * 64) % M
        assert c1 == 3 * 2 ** (t - 1), (sigma, t, c1)
log("[3b] convention receipts CONFIRMED: c=0 -> 9*2^(t-2) (t>=2; N~_1 = 3); "
    "c=1 -> 3*2^(t-1); c=2 -> 2^t exactly (the unique clean law); "
    "the +2 is load-bearing (KG-02's adjudication reproduced)")

log("")
log("TASK 3a VERDICT: |S1_t| = |S0_t| = 3*2^(t-2) for t = 2..18 (two methods + set "
    "agreement) and N_t = 2^t for t = 0..14 both faces (three methods) — CERTIFIED.")
log.close()
print("T3a DONE")
