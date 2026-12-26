#!/usr/bin/env python3
# =============================================================================
# KC-08 CLAIM 1 — Threshold law on all four non-quiet cores: DIRECT sweep.
#   T(562) = 19, T(7489) = 26, T(61933) = 32, T(871070230939) = 78,
# where for a 3-free core c the shift-product c*(3^j+1) is an F-member
# exactly for j >= T, with T = M+1, M = span(c^3) (F0) / span(4c^3) (F1),
# and at j = T-1 = M the product's cube (F0) / 4*cube (F1) has EXACTLY ONE
# ternary digit 2, at column 3M.
# Independent implementation: full big-int expansion of the product's cube,
# quietness decided by two structurally different digit-extraction algorithms.
# Sweep per charter: j = T-3 .. T+2, plus bonus anchors at T-4 and T+3.
# =============================================================================
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-08")
from kc08_lib import (trits_le, trits_str, quiet_A, quiet_B, count2s_A,
                      count2s_B, first2, span, selftest)

CORES = [
    (562,          19, "F0"),
    (7489,         26, "F0"),
    (61933,        32, "F0"),
    (871070230939, 78, "F1"),
]

def X_of(c, j, fam):
    """n = c*(3^j+1); X = n^3 (F0 family) or 4*n^3 (F1 family)."""
    n = c * (3**j + 1)
    return n, (n**3 if fam == "F0" else 4 * n**3)

def main():
    t0 = time.time()
    selftest()
    print("\nKC-08 CLAIM 1: threshold law, direct sweep j = T-3 .. T+2")
    print("quietness by TWO independent algorithms (base-3 loop / base-9 chunks);")
    print("agreement asserted on every evaluation\n")
    n_evals = 0
    mism = []
    # precondition: the shift-product block identity, big-int, j = 0..85
    for j in range(0, 86):
        assert (3**j + 1)**3 == 3**(3*j) + 3**(2*j + 1) + 3**(j + 1) + 1
    print("precondition: (3^j+1)^3 = 3^(3j) + 3^(2j+1) + 3^(j+1) + 1 "
          "verified big-int for j = 0..85: OK\n")

    for c, T, fam in CORES:
        blk = c**3 if fam == "F0" else 4 * c**3
        M = span(blk)
        print("=" * 78)
        print(f"core c = {c}  [{fam}]  claimed T = {T}")
        print(f"  span(block) = M = {M};  law T = M+1 gives T = {M+1}  ->  "
              f"{'OK' if M == T - 1 else 'MISMATCH with claimed T'}")
        if M != T - 1:
            mism.append(f"core {c}: span={M} but claimed T-1={T-1}")
        qa, qb = quiet_A(blk), quiet_B(blk)
        n_evals += 2
        print(f"  quiet(block) = {qa} (A) / {qb} (B)  "
              f"[{'quiet' if qa else 'NOT quiet'}]")
        # single-2 check at j = M = T-1
        n, X = X_of(c, M, fam)
        d = trits_le(X)
        cA, cB = count2s_A(X), count2s_B(X)
        pos = [i for i, dd in enumerate(d) if dd == 2]
        ok = (cA == cB == 1 and pos == [3 * M])
        print(f"  j = T-1 = {M}: count2s = {cA} (A) / {cB} (B); positions of 2s = "
              f"{pos}; expected [ {3*M} ]  ->  {'OK' if ok else 'MISMATCH'}")
        if not ok:
            mism.append(f"single-2: core {c} at j={M}: count2={cA}, pos={pos}")
        # charter sweep j = T-3 .. T+2
        print(f"  charter sweep j = {T-3} .. {T+2}:")
        for j in range(T - 3, T + 3):
            n, X = X_of(c, j, fam)
            qa, qb = quiet_A(X), quiet_B(X)
            n_evals += 2
            assert qa == qb, f"method A/B disagreement at c={c}, j={j}"
            exp = (j >= T)
            tag = ("quiet" if qa else
                   f"NOT quiet (first2={first2(X)}, count2s={count2s_A(X)})")
            ok = (qa == exp)
            print(f"    j = {j:3d}: {tag:<44s} expected {'quiet' if exp else 'NOT quiet':9s}"
                  f"-> {'OK' if ok else 'MISMATCH'}")
            if not ok:
                mism.append(f"threshold: core {c}, j={j}: quiet={qa}, expected {exp}")

    print("=" * 78)
    print("BONUS anchors beyond the charter window (threshold sharpness):")
    for c, T, fam in CORES:
        for j in (T - 4, T + 3):
            n, X = X_of(c, j, fam)
            qa, qb = quiet_A(X), quiet_B(X)
            n_evals += 2
            assert qa == qb
            exp = (j >= T)
            ok = (qa == exp)
            print(f"  c = {c:>13d}, j = {j:3d}: quiet = {str(qa):5s} expected "
                  f"{str(exp):5s} -> {'OK' if ok else 'MISMATCH'}")
            if not ok:
                mism.append(f"anchor: core {c}, j={j}")
    c, T, fam = CORES[3]
    for j in (73, 83):  # extra F1 anchors around the falsifier threshold
        n, X = X_of(c, j, fam)
        qa, qb = quiet_A(X), quiet_B(X)
        n_evals += 2
        assert qa == qb
        exp = (j >= T)
        print(f"  F1 core, j = {j}: quiet = {str(qa):5s} expected {str(exp):5s} "
              f"-> {'OK' if qa == exp else 'MISMATCH'}")
        if qa != exp:
            mism.append(f"F1 anchor j={j}")

    print("=" * 78)
    print(f"total product-cube quietness evaluations: {n_evals//2} numbers "
          f"x 2 algorithms = {n_evals}")
    print(f"CLAIM 1 VERDICT: "
          f"{'ALL CHECKS PASS' if not mism else 'MISMATCHES: ' + '; '.join(mism)}")
    print(f"wall: {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
