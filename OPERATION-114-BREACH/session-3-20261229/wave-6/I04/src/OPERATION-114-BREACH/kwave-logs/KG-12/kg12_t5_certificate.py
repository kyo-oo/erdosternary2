# KG-12 Task 5: THE CERTIFICATE'S NUMERALS (third independent engine).
# (i) The nine kills K = 5..13: witness table p = 1,2,2,1,4,7,1,10,10; d_p(4^K) = 2
#     AND p = first2(4^K) (minimal witness); ternary strings byte-exact.
# (ii) L1/L0-EXCL hypothesis shapes: KF-04's frozen Lean statements vs the paper
#     (KB-09 H1/H0, KA-11 H-KB) — the v-ranges verified by direct computation:
#     guard necessity at v in {0,1}, banked instances at v in {2,3,4}, stall at v = 4.
# (iii) Executor census (KB-12/KE-07 traversal semantics, K = 5..600) + KF-04's
#     dispatch census (K = 5..3000) + every PROP edge premise re-derived.
# (iv) pow2 membership receipts: F1 cap pow2 = {1,4}, F0 cap pow2 = {1} (w <= 41).
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KG-12')
from kg12_lib import *

log = Logger('/home/z/breach-reports/K-work/KG-12/kg12_t5_certificate.log')
log("# KG-12 TASK 5 — THE CERTIFICATE'S NUMERALS (engine 3)")

# ---------- (i) the nine kills ----------
WIT = {5: 1, 6: 2, 7: 2, 8: 1, 9: 4, 10: 7, 11: 1, 12: 10, 13: 10}
STR = {
    5: "1101221", 6: "12121201", 7: "211110211", 8: "10022220021",
    9: "111022121001", 10: "1222021101011", 11: "21220002111121",
    12: "1011120101000101", 13: "11200021111001111",
}
for K in range(5, 14):
    x = 4 ** K
    p = WIT[K]
    # method 1: exact digit
    d_direct = (x // (3 ** p)) % 3
    # method 2: modular weapon
    d_mod = pow_digit(K, p)
    assert d_direct == d_mod == 2, (K, p, d_direct, d_mod)
    # minimality: witness = first2
    f2 = first2_by_chain(x)
    assert f2 == p, (K, f2, p)
    # string byte-exact
    s = ''.join(str(d) for d in reversed(digits_full(x)))
    assert s == STR[K], (K, s)
log("[5i] NINE KILLS: K = 5..13, witnesses p = 1,2,2,1,4,7,1,10,10: d_p(4^K) = 2 "
    "(exact + modular methods), witness == first2 (MINIMAL), all nine ternary "
    "strings byte-exact vs KF-04/KF-05/KB-12 — PASS")
# 2-position receipts (KB-12/KF-05/KE-07): 4^12 single 2 at col 10; 4^13 at {10,14}
tw12 = [i for i, d in enumerate(digits_full(4 ** 12)) if d == 2]
tw13 = [i for i, d in enumerate(digits_full(4 ** 13)) if d == 2]
assert tw12 == [10] and tw13 == [10, 14]
log(f"[5i] receipt: supp2(4^12) = {tw12} (single 2 at col 10); supp2(4^13) = {tw13} — "
    "KE-07/KF-05 zero-mismatch claims reproduced")
# small ladder quiet receipts
assert quiet_by_chunk(4**0) and quiet_by_chunk(4**1) and quiet_by_chunk(4**4)
assert not (quiet_by_chunk(4**2) or quiet_by_chunk(4**3))
assert digits_full(4**2) == [1, 2, 1] and ''.join(str(d) for d in reversed(digits_full(4**3))) == "2101"
assert ''.join(str(d) for d in reversed(digits_full(4**4))) == "100111"
log("[5i] ladder receipts: quiet(4^0), quiet(4^1), quiet(4^4) (1, 11_3, 100111_3); "
    "4^2 = 121_3, 4^3 = 2101_3 non-quiet — byte-exact vs brief §2")

# ---------- (ii) L1/L0-EXCL hypothesis shapes ----------
# L1_EXCL (KF-04 frozen): forall v, 2 <= v -> v != 4 -> ~quiet(4^(3v+1))
# L0_EXCL (KF-04 frozen): forall v, 1 <= v -> ~quiet(4^(3v))
# Guard necessity (the v-ranges are load-bearing):
assert quiet_by_chunk(4 ** 1) is True          # v = 0: 4^(3*0+1) = 4 quiet -> guard 2<=v NECESSARY
assert quiet_by_chunk(4 ** 4) is True          # v = 1: 4^(3*1+1) = 256 quiet -> guard NECESSARY
assert quiet_by_chunk(4 ** 0) is True          # L0: v = 0: 4^0 = 1 quiet -> guard 1<=v NECESSARY
# Banked instances (the EXCL statements hold at these v):
for v in (2, 3, 4):
    assert not quiet_by_chunk(4 ** (3 * v + 1))   # K = 7, 10, 13 non-quiet
for v in (1, 2, 3, 4):
    assert not quiet_by_chunk(4 ** (3 * v))       # K = 3, 6, 9, 12 non-quiet
log("[5ii] SHAPE VERIFICATION: L1-EXCL guards v>=2 and v != 4; L0-EXCL guard v>=1. "
    "v = 0: quiet(4^1) = T; v = 1: quiet(4^4) = T -> the 2<=v guard is NECESSARY "
    "(KF-04's L1 invocation range m >= 2 exactly excludes them). L0: v = 0: "
    "quiet(4^0) = T -> the 1<=v guard NECESSARY. Banked instances: v in {2,3,4} -> "
    "K in {7,10,13} all NON-quiet (v = 4 = the stall: TRUE but intercepted by "
    "kill_13 in the certificate, keeping L1-EXCL coextensive with KA-11's H-KB "
    "scope v !in {0,1,4}); L0 instances v in {1,2,3,4} -> K in {3,6,9,12} all "
    "NON-quiet. KF-04's instance accounting CONFIRMED by direct computation.")
# the dispatch audit (KF-04 §4.4 skeleton semantics: K <= 13 -> base block;
# K >= 14 -> rungs with m >= 5):
h1_calls = h0_calls = thm1_calls = base = 0
for K in range(5, 3001):
    if K <= 13:
        base += 1
        assert first2_pow4(K, 70) is not None
        continue
    r = K % 3
    if r == 2:
        thm1_calls += 1
        assert pow(4, K, 9) == 7            # Theorem 1 receipt at every R2 dispatch
    elif r == 1:
        m = (K - 1) // 3
        h1_calls += 1
        assert m >= 5 and m != 4             # stall unreachable in the descent region
        assert not quiet_by_chunk(4 ** (3 * m + 1))   # premise of the pending L1-POWER
    else:
        m = K // 3
        h0_calls += 1
        assert m >= 5
        assert not quiet_by_chunk(4 ** (3 * m))       # premise of the pending L0r-POWER
log(f"[5ii] skeleton dispatch over K = 5..3000: thm1 {thm1_calls}, h1 {h1_calls} "
    f"(all at m >= 5), h0 {h0_calls} (all at m >= 5), base {base} — matches KF-04 §4.4 "
    "census {R2: 996, BASE: 9, R0-PROP: 996, R1-PROP: 995}")
assert (thm1_calls, h1_calls, h0_calls, base) == (996, 995, 996, 9)
# Certificate A residue-form sub-audit (finer): the stall and the small instances
h1a = kill13a = 0
for K in range(5, 3001):
    if K % 3 == 1:
        m = (K - 1) // 3
        assert m >= 2                        # K >= 7 forces m >= 2 (KF-04's omega fact)
        if m == 4:
            kill13a += 1                     # K = 13 stall -> kill_13
        else:
            h1a += 1                         # h1 invoked at m >= 2, m != 4 exactly
assert kill13a == 1 and h1a == 997
log("[5ii] Certificate A residue audit: K = 13 (m = 4) -> kill_13 exactly once; "
    "h1 invoked at 997 values of K (m in {2,3} U [5,1000)) — always m >= 2, m != 4: "
    "KF-04's frozen invocation shape EXACT")

# ---------- (iii) executor census (KB-12 traversal semantics) ----------
def executor(Kmax):
    census = {'R2': 0, 'BASE': 0, 'R1-PROP': 0, 'R0-PROP': 0}
    nodes = set()
    maxdepth = 0
    edges = 0
    for K0 in range(5, Kmax + 1):
        K = K0
        d = 0
        while True:
            nodes.add(K)
            if K % 3 == 2:
                census['R2'] += 1
                assert pow(4, K, 9) == 7 and (4 ** K // 3) % 3 == 2  # 21_3 signature
                break
            if K <= 13:
                census['BASE'] += 1
                assert K in (5, 6, 7, 8, 9, 10, 11, 12, 13)
                break
            m = (K - 1) // 3 if K % 3 == 1 else K // 3
            assert 5 <= m < K, (K, m)      # stall unreachable from descent region
            if K % 3 == 1:
                census['R1-PROP'] += 1
            else:
                census['R0-PROP'] += 1
            edges += 1
            K = m
            d += 1
        maxdepth = max(maxdepth, d)
    return census, len(nodes), edges, maxdepth

for Kmax, expect in ((600, {'R2': 478, 'BASE': 118, 'R1-PROP': 407, 'R0-PROP': 416}),
                     (3000, {'R2': 2663, 'BASE': 333, 'R1-PROP': 2447, 'R0-PROP': 2468})):
    census, nn, edges, maxd = executor(Kmax)
    assert census == expect, (Kmax, census)
    exp_edges = 823 if Kmax == 600 else 4915
    exp_nodes = 596 if Kmax == 600 else 2996
    exp_depth = 4 if Kmax == 600 else 5
    assert edges == exp_edges and nn == exp_nodes and maxd == exp_depth
    log(f"[5iii] executor K = 5..{Kmax}: census {census}; PROP edges = {edges}; "
        f"distinct nodes = {nn}; max depth = {maxd} — EXACT MATCH with KB-12/KE-07")
# every visited node's non-quietness re-derived (nodes are K in [5, Kmax]):
for K in range(5, 3001):
    assert first2_pow4(K, 70) is not None, K
log("[5iii] every executor node K in [5,3000] re-verified non-quiet by the modular "
    "weapon (the IH premise the PROP edges consume) — 2,996/2,996")

# ---------- (iv) pow2 membership receipts ----------
f1p = [w for w in range(0, 42) if quiet_by_chunk(2 ** (3 * w + 2))]
f0p = [w for w in range(0, 42) if quiet_by_chunk(2 ** (3 * w))]
assert f1p == [0, 2] and f0p == [0]
log(f"[5iv] pow2 receipts: F1 cap 2^w (w <= 41) = {{1, 4}} (w-exponents {f1p}); "
    f"F0 cap pow2 = {{1}} (w-exponent {f0p}); quiet pow2 overall = 2^{{0,2,4}} = "
    "{1,4,256} — KA-11 A6/KC-07/KE-07/KG-03 reproduced (odd w dead by ODD-2, "
    "verified: no odd w in either list)")

log("")
log("TASK 5 VERDICT: the certificate's numerals CERTIFIED — nine kills (minimal "
    "witnesses, byte-exact strings), L1/L0-EXCL shapes with necessary guards and "
    "exact instance accounting, executor census exact at both ranges, pow2 "
    "membership receipts.")
log.close()
print("T5 DONE")
