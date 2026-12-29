# kb12_r2.py — KB-12 TASK 1, RUNG R2: THEOREM 1 (K ≡ 2 mod 3) COMPLETE DERIVATION CHECK.
# Theorem 1: for all m >= 0, 4^(3m+2) = 16*(4^m)^3 has d_1 = 2 (ternary ...21).
# Derivation to machine-certify:
#   u = 4^m ≡ 1 (mod 3)  [4 ≡ 1 mod 3]
#   u ≡ 1 (mod 3) ⟹ u³ ≡ 1 (mod 9)   [binomial (1+3a)³ = 1 + 9a + 27a² + 27a³]
#   16u³ ≡ 16 ≡ 7 (mod 9)  and 7 = (21)_3 ⟹ d_0 = 1, d_1 = 2.
# SECOND (stronger unit-form): for EVERY 3-free u, 16u³ mod 9 ∈ {2, 7}:
#   u ≡ 1 (mod 3) ⟹ 7 = 21₃ ;  u ≡ 2 (mod 3) ⟹ 2 = 2₃ — a 2 either way.
# SELF-COUNTEREXAMPLE fired: "u³ ≡ 1 mod 9 for all 3-free u" is FALSE
#   (u = 2 ⟹ 8); the lemma genuinely needs u ≡ 1 (mod 3). Documented below.
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KB-12")
from kb12_lib import digits3, tstr, quiet, first2, digit_mod, first2_mod, log

W = "/home/z/breach-reports/K-work/KB-12"
LOG = open(f"{W}/kb12_r2.log", "w")
def out(*a):
    log(*a); print(*a, file=LOG, flush=True)

# ---- Part 1: the algebraic lemma, exhaustive small + sampled large ----
# (1+3a)^3 ≡ 1 (mod 9) for all a >= 0  (binomial).
bad = 0
for a in range(200_000):
    u = 1 + 3 * a
    if (u ** 3) % 9 != 1:
        bad += 1
assert bad == 0
out("[R2.1] binomial lemma (1+3a)^3 ≡ 1 mod 9: 200,000/200,000 PASS")

# the TRAP: u ≡ 2 mod 3 gives u³ ≡ 8 mod 9 (so 'u³≡1 for all 3-free u' is FALSE).
for u in (2, 5, 8, 14):
    assert u % 3 == 2 and (u ** 3) % 9 == 8
out("[R2.1-TRAP] u ≡ 2 mod 3 ⟹ u³ ≡ 8 mod 9 (u=2,5,8,14) — lemma NEEDS u ≡ 1 mod 3: CONFIRMED")

# stronger unit-form: 16u³ mod 9 ∈ {2,7} for ALL 3-free u (digit 2 in either case).
cnt = {2: 0, 7: 0}
for u in range(1, 300_001):
    if u % 3 == 0:
        continue
    r = (16 * u ** 3) % 9
    assert r in (2, 7)
    cnt[r] += 1
out(f"[R2.2] unit-form 16u³ mod 9 ∈ {{2,7}} for all 3-free u ≤ 300000: PASS "
    f"(≡7: {cnt[7]}, ≡2: {cnt[2]}) — the 16-face is UNIVERSALLY non-quiet")

# ---- Part 2: u = 4^m specifically, m = 0..200 (charter range) ----
# checks per m: u mod 3 == 1; u mod 9 ∈ {1,4,7}; u³ ≡ 1 mod 9;
# 16u³ ≡ 7 mod 9; d_0(4^(3m+2)) = 1, d_1 = 2 (methods A and B); ¬quiet(4^(3m+2)).
nA = nB = nfull = 0
for m in range(201):
    u = 4 ** m
    assert u % 3 == 1
    assert u % 9 in (1, 4, 7)                       # period-3 cycle 4 -> 7 -> 1
    assert (u % 9) in (1, 4, 7) and (u ** 3) % 9 == 1
    assert (16 * (u ** 3)) % 9 == 7
    X = 4 ** (3 * m + 2)
    assert X == 16 * u ** 3                          # face arithmetic
    # method A: divmod chain
    dA = digits3(X)
    assert dA[0] == 1 and dA[1] == 2, (m, dA[:3])
    assert not quiet(X)
    assert first2(X) == 1
    nA += 1
    # method B: modular formula, independent
    assert digit_mod(3 * m + 2, 0) == 1 and digit_mod(3 * m + 2, 1) == 2
    assert first2_mod(3 * m + 2, 40) == 1
    nB += 1
    nfull += 1
out(f"[R2.3] m = 0..200: 4^m ≡ 1 mod 3; u mod 9 ∈ {{1,4,7}}; u³ ≡ 1 mod 9; "
    f"16u³ ≡ 7 mod 9; d_0 = 1, d_1 = 2; ¬quiet(4^(3m+2)): {nfull}/201 PASS (methods A and B)")

# residue-class split of u mod 9 (m mod 3) with the cube-collapse per class:
for m in range(9):
    u = pow(4, m, 9)
    assert u == (1, 4, 7)[m % 3]
    assert pow(u, 3, 9) == 1
out("[R2.4] residue route: 4^m mod 9 = (1,4,7)[m mod 3]; 1³=1, 4³=64≡1, 7³=343≡1 mod 9: PASS")

# ---- Part 3: full R2 face sweep with both methods to m = 2000 (beyond charter) ----
n = 0
for m in range(2001):
    K = 3 * m + 2
    assert digit_mod(K, 0) == 1 and digit_mod(K, 1) == 2   # method B
    if m <= 400:                                           # method A full check
        assert first2(4 ** K) == 1 and not quiet(4 ** K)
    n += 1
out(f"[R2.5] extended: d_0=1, d_1=2 for all 4^(3m+2), m = 0..2000: {n}/2001 PASS (method B; "
    f"method A full-quiet sweep m ≤ 400)")

# receipts: exact strings for the first few R2 exponents
for m in (0, 1, 2, 3):
    K = 3 * m + 2
    out(f"      receipt 4^{K} = {4**K} = {tstr(4**K)}₃  (d_0={digits3(4**K)[0]}, d_1={digits3(4**K)[1]})")
out("[R2] THEOREM 1 / RUNG R2: BANKED (unconditional, all m ≥ 0). K ≡ 2 mod 3 is DEAD.")
LOG.close()
