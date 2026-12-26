# kb12_ladder.py — KB-12: BASE BLOCK + LADDER KILLS + THE STALL (Task 1 R1/R0 leaves).
# Verifies exactly:
#   LadderSmall: 4^2 = 121₃, 4^3 = 2101₃ (non-quiet)   [R1/R0 rung leaves m ∈ {2,3}]
#   The STALL:  4^4 = 100111₃ is QUIET (the descent bottoms here — no contradiction
#               from ¬quiet; K = 12, 13 must be killed DIRECTLY)
#   LadderKills: 4^12 = 1011120101000101₃, 4^13 = 11200021111001111₃ (both non-quiet)
#   BaseCases: every K = 5..13 non-quiet (both methods; exact strings + 2-positions)
#   Ladder: 4^m quiet ⟺ m ∈ {0,1,4} for m ≤ 60 (banked) — re-verified, both methods.
#   The quiet trio's F-membership (the stall's exact content):
#     1 ∈ F0 ∩ F1;  4 ∈ F1 \ F0;  256 ∉ F0 ∪ F1  (= kills 12,13 restated).
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KB-12")
from kb12_lib import digits3, tstr, quiet, first2, digit_mod, log

W = "/home/z/breach-reports/K-work/KB-12"
LOG = open(f"{W}/kb12_ladder.log", "w")
def out(*a):
    log(*a); print(*a, file=LOG, flush=True)

# ---- LadderSmall + stall + kills, exact strings vs banked ----
banked = {
    2:  "121",
    3:  "2101",
    4:  "100111",
    12: "1011120101000101",
    13: "11200021111001111",
}
for K, s in banked.items():
    X = 4 ** K
    assert tstr(X) == s, (K, tstr(X), s)
    out(f"[LADDER] 4^{K} = {s}₃ — MATCHES banked string exactly; "
        f"quiet={quiet(X)}; first2={first2(X)}")
assert not quiet(4**2) and not quiet(4**3)
assert quiet(4**4)
assert not quiet(4**12) and not quiet(4**13)
out("[LadderSmall] ¬quiet(4^2) ∧ ¬quiet(4^3)  PASS (banked, exact strings above)")
out("[STALL] quiet(4^4) = TRUE — 4^4 = 100111₃: the descent CANNOT kill K=12,13 "
    "from below; they are mandatory direct inputs")

# 2-positions (little-endian) of the kills:
for K in (12, 13):
    d = digits3(4 ** K)
    twos = [p for p, t in enumerate(d) if t == 2]
    out(f"[KILL-{K}] 2-positions of 4^{K} (little-endian): {twos}")

# ---- BaseCases: K = 5..13, both methods ----
out("[BaseCases] K = 5..13 (the complete leaf block of the induction):")
for K in range(5, 14):
    X = 4 ** K
    d = digits3(X)
    f = first2(X)
    # method B cross-receipt on the first 2 column and d_0
    assert digit_mod(K, f) == 2 and digit_mod(K, 0) == d[0]
    assert not quiet(X)
    out(f"   4^{K}: span={len(d)}, first2={f}, ¬quiet PASS (A+B agree at first2)")

# ---- Ladder m ≤ 60 (banked range), both methods ----
qs = [m for m in range(61) if quiet(4 ** m)]
assert qs == [0, 1, 4], qs
# method B on the quiet trio + non-quiet spot checks (full span by modular digits):
def quiet_mod(K, cap):
    for p in range(cap):
        if digit_mod(K, p) == 2:
            return False
    return True  # all digits 0/1 up to cap; cap > span ensures completeness
import math
for m in (0, 1, 4):
    cap = int(m * math.log(4, 3)) + 3
    assert quiet_mod(m, cap), m
for m in (2, 3, 5, 6, 12, 13, 60):
    cap = int(m * math.log(4, 3)) + 3
    assert not quiet_mod(m, cap), m
out("[LADDER-60] 4^m quiet ⟺ m ∈ {0,1,4} for m = 0..60 (method A full sweep); "
    "method B (modular, full-span) agrees on {0,1,4} + spot non-quiet {2,3,5,6,12,13,60}: PASS")

# ---- the stall's exact content: F-membership of the quiet trio ----
# 4^v ∈ F1 ⟺ quiet(4^(3v+1)); 4^v ∈ F0 ⟺ quiet(4^(3v)).
for v, name in ((0, "1"), (1, "4"), (4, "256")):
    X = 4 ** v
    f1 = quiet(4 * X ** 3)
    f0 = quiet(X ** 3)
    out(f"[STALL-FACE] 4^{v} = {name}: in F0 = {f0}, in F1 = {f1}")
assert quiet(4 * 1 ** 3) and quiet(1 ** 3)            # 1 ∈ F0 ∩ F1
assert quiet(4 * 4 ** 3) and not quiet(4 ** 3)        # 4 ∈ F1 \ F0
assert not quiet(4 ** 12) and not quiet(4 ** 13)      # 256 ∉ F0 ∪ F1
out("[STALL-FACE] F0 ∩ pow2 ⊇ {1}, F1 ∩ pow2 ⊇ {1,4}; 256 = 4^4 in NEITHER "
    "(= the kills 4^12, 4^13 restated as non-membership of the stall point)")

# ---- 2·4^a chain dead (ODD-2 receipts; both faces) ----
for a in range(9):
    n = 2 * 4 ** a
    assert not quiet(n ** 3) and not quiet(4 * n ** 3)
out("[ODD2-CHAIN] 2·4^a (a = 0..8): dead on BOTH faces (2^{6a+3}, 2^{6a+5} odd exponents): PASS")

out("[LADDER] ALL PASS. Leaves of the induction: {2,3} (LadderSmall), {12,13} (kills), "
    "rest of 5..13 = R2 instances (Thm1).")
LOG.close()
