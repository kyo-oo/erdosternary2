"""KF-06 TASK 3 — THE TREE COUNT LAW via THE ODOMETER LAW (KE-04 route).
Seat KF-06, K-WAVE, OPERATION 114.

T2 (odometer law): for all P >= 1, v >= 0, integers r:
    d_P(4^(v + r*3^(P-1))) = (d_P(4^v) + r) mod 3.
Proof engine certified here: the e-sequence lemma
    e_P := (4^(3^(P-1)) - 1) / 3^P  is an integer with e_P = 1 (mod 3),
proved by the CUBING induction e_{P+1} = e_P + 3^P e_P^2 + 3^(2P-1) e_P^3
(no LTE anywhere) — verified both directly (big-int) and via the recursion.

T5 (tree count): R_P := {v in [0, 3^(P-1)) : 4^v quiet mod 3^P} has
    |R_P| = 2^(P-1) exactly, with each node having EXACTLY 2 of 3 children live
    (children v + r*3^(P-1), r in {0,1,2}; child digit-P = (D + r) mod 3).
Verified by (M1) odometer tree build and (M2) direct class scan, P <= 12.
"""
import random
import sys

sys.path.insert(0, "/home/z/breach-reports/K-work/KF-06")
from kf06_lib import d, quiet_mod


def eP_direct(P):
    return (4 ** (3 ** (P - 1)) - 1) // 3 ** P


def eP_recursion():
    """Yield e_1, e_2, ... by the cubing recursion; assert integrality."""
    e = 1  # e_1
    P = 1
    while True:
        yield P, e
        # 4^(3^P) = (1 + e*3^P)^3 = 1 + e*3^(P+1) + e^2*3^(2P+1) + e^3*3^(3P)
        e = e + (3 ** P) * e * e + (3 ** (2 * P - 1)) * e ** 3
        P += 1


def odometer(P, v, r):
    M = 3 ** (P + 1)
    return (pow(4, v + r * 3 ** (P - 1), M) // 3 ** P) % 3


def main():
    print("=== A. e-sequence lemma (two methods) ===")
    rec = {}
    for P, e in eP_recursion():
        if P > 16:
            break
        rec[P] = e
    for P in range(1, 17):
        ed = eP_direct(P)
        assert ed == rec[P], f"e_{P} mismatch: direct {ed} vs recursion {rec[P]}"
        assert ed % 3 == 1, f"e_{P} = {ed} not 1 mod 3"
        assert (4 ** (3 ** (P - 1)) - 1) % (3 ** P) == 0  # integrality
    print("e_P integer and e_P = 1 (mod 3) for P = 1..16, direct == recursion "
          "(cubing induction confirmed)")

    print("=== B. odometer law, complete ranges + random deep ===")
    # complete: all v < 3^P, r in {0,1,2}, P <= 8 (second method: big-int digits)
    checks = 0
    for P in range(1, 9):
        for v in range(3 ** P):
            D = odometer(P, v, 0)
            for r in (0, 1, 2):
                got = odometer(P, v, r)
                assert got == (D + r) % 3, \
                    f"odometer FAIL P={P} v={v} r={r}: {got} != {(D + r) % 3}"
                # digit-share: digits < P unchanged
                M = 3 ** P
                A = pow(4, v, M)
                B = pow(4, v + r * 3 ** (P - 1), M)
                assert A == B, f"digit-share FAIL P={P} v={v} r={r}"
                checks += 1
    print(f"complete P<=8: {checks} odometer + digit-share checks, 0 fails")
    rng = random.Random(114114)
    deep = 0
    for _ in range(40000):
        P = rng.randint(9, 24)
        v = rng.randint(0, 3 ** min(P, 12))
        r = rng.randint(0, 2)
        D = odometer(P, v, 0)
        assert odometer(P, v, r) == (D + r) % 3
        deep += 1
    print(f"random deep P in [9,24]: {deep} checks, 0 fails")
    # negative r (the law holds for ALL integers r): test r = -1 via v >= 3^(P-1)
    neg = 0
    for _ in range(5000):
        P = rng.randint(2, 12)
        v0 = rng.randint(1, 3 ** (P - 1) - 1)
        r = rng.randint(1, 5)
        v = v0 + r * 3 ** (P - 1)          # v - r*3^(P-1) = v0 >= 0
        Dm = odometer(P, v, -r)            # d_P(4^(v0))
        assert Dm == (odometer(P, v, 0) - r) % 3, f"negative-r FAIL {P} {v} {r}"
        neg += 1
    print(f"negative r: {neg} checks, 0 fails")

    print("=== C. tree count |R_P| = 2^(P-1): odometer tree vs direct scan ===")
    # M1: odometer tree. R_1 = {0}. Children of v (level P -> P+1):
    # v + r*3^(P-1); child live iff digits 0..P of 4^child all <= 1.
    # By odometer+digit-share: child digit-P = (D_P(v) + r) mod 3, lower digits
    # shared; so exactly one r dies, two live.
    tree = {0}          # R_1 (as classes mod 3^0: the single class 0)
    level_P = 1
    history = {1: {0}}
    node_child_checks = 0
    for level_P in range(1, 14):     # build R_2 .. R_14
        nxt = set()
        for v in sorted(tree):
            # D = digit P of 4^v (P = level of children = level_P)
            D = (pow(4, v, 3 ** (level_P + 1)) // 3 ** level_P) % 3
            live_rs = []
            for r in (0, 1, 2):
                child = v + r * 3 ** (level_P - 1)
                pred = (D + r) % 3    # odometer prediction of digit level_P
                assert pred != 2 or True
                # direct verification of prediction:
                got = (pow(4, child, 3 ** (level_P + 1)) // 3 ** level_P) % 3
                assert got == pred, \
                    f"child-digit FAIL P={level_P} v={v} r={r}"
                # lower digits shared:
                assert pow(4, child, 3 ** level_P) == pow(4, v, 3 ** level_P)
                if pred <= 1:
                    live_rs.append(r)
                node_child_checks += 1
            assert len(live_rs) == 2, \
                f"not exactly 2 live children at v={v}, level {level_P}"
            for r in live_rs:
                nxt.add(v + r * 3 ** (level_P - 1))
        tree = nxt
        history[level_P + 1] = tree
        # M2: direct scan of all classes mod 3^(P) [i.e. R_{level_P+1} domain]
        Pn = level_P + 1
        direct = set()
        Mp = 3 ** Pn
        pw = 1
        for v in range(3 ** (Pn - 1)):
            if quiet_mod(pw, Pn):
                direct.add(v)
            pw = pw * 4 % Mp
        assert direct == tree, \
            f"|R_{Pn}| tree {len(tree)} vs direct {len(direct)}"
        assert len(tree) == 2 ** (Pn - 1), \
            f"|R_{Pn}| = {len(tree)} != 2^{Pn - 1}"
    print(f"tree vs direct scan agree, P = 2..14; |R_P| = 2^(P-1) confirmed; "
          f"{node_child_checks} child-digit checks (exactly-2-live asserted "
          f"at every node)")

    print("=== D. live-class lists (KE-04 receipts) ===")
    assert sorted(history[3]) == [0, 1, 3, 4], sorted(history[3])
    assert sorted(history[4]) == [0, 1, 4, 9, 10, 12, 13, 21], sorted(history[4])
    assert sorted(history[5]) == [0, 1, 4, 10, 12, 13, 27, 28, 31, 36, 37, 39,
                                 40, 48, 63, 75]
    print("R_3 mod 9 = {0,1,3,4}; R_4 mod 27 = {0,1,4,9,10,12,13,21}; "
          "R_5 mod 81 = 16 classes — all match KE-04/D8 receipts")

    print("=== E. Theorem 1 as the P=1 odometer + the empty third branch ===")
    # d_1(4^(3m+sigma)) = sigma: r = m steps of size 3^0 at level P=1
    for m in range(81):
        for sigma in (0, 1, 2):
            assert d(1, 4 ** (3 * m + sigma)) == sigma, "T1 face check"
    # face split of the tree: (2^(P-2), 2^(P-2), 0)
    for Pn in range(3, 15):
        split = [0, 0, 0]
        for v in history[Pn]:
            split[v % 3] += 1
        assert split == [2 ** (Pn - 2), 2 ** (Pn - 2), 0], (Pn, split)
    print("d_1(4^(3m+sigma)) = sigma for all m < 81 (Theorem 1 inside the "
          "odometer); face split (2^(P-2), 2^(P-2), 0) for P = 3..14")

    print("ALL ODOMETER + TREE-COUNT CHECKS PASSED (two methods, 0 violations)")


if __name__ == "__main__":
    main()
