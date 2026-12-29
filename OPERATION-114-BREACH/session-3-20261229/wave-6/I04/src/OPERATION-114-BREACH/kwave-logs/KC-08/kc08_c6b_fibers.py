#!/usr/bin/env python3
# =============================================================================
# KC-08 CLAIM 6b — Follow-up: precise fiber anatomy of the PLAIN S1 tree and a
# direct independent check of the Theorem A mechanism on it.
#
# Structure (from the exact expansion
#     4*(r + j*3^t)^3 = 4*r^3 + 4*j*r^2*3^(t+1) + 4*j^2*r*3^(2t+1) + 4*j^3*3^(3t)):
#   (i) all three children share the parent's digits 0..t ("all-or-nothing"
#       fiber at the membership digit t): a parent's fiber is 0 or 3 children;
#   (ii) one digit BEYOND the membership modulus, at position t+1,
#       d_{t+1}(child_j) = (D + 4*r^2*j) mod 3 with 4*r^2 = 1 (mod 3) for units,
#       so EXACTLY ONE of the 3 children carries digit 2 at t+1
#       (killed child j* = 2 - D mod 3; the corrected KA-01 form).
# This script verifies, level by level on the plain tree:
#   - fiber distribution is supported on {0, 3} only;
#   - #sterile parents = |S1_t|/3 exactly (hence |S1_{t+1}| = 2|S1_t|);
#   - the Theorem A digit formula for every parent and every child, t = 2..14;
#   - exactly one child with digit-2 at t+1 per parent, for every parent.
# =============================================================================
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-08")

def quiet_scan(X):
    while X:
        X, d = divmod(X, 3)
        if d == 2:
            return False
    return True

def digit_at(X, p):
    """Ternary digit at position p of X >= 0."""
    return (X // 3**p) % 3

def main():
    t0 = time.time()
    S = [r for r in range(1, 9) if r % 3 and quiet_scan(4 * r**3 % 9)]
    counts = {2: len(S)}
    print("KC-08 CLAIM 6b: plain S1-tree fiber census, t = 2 -> 22")
    print("law under test: fibers supported on {0,3}; #sterile = |S1_t|/3;\n"
          "hence |S1_{t+1}| = 2*|S1_t| (the 3*2^(t-2) law)\n")
    ok = True
    for lev in range(2, 22):
        mod = 3 ** (lev + 1)
        step = 3 ** lev
        dist = {0: 0, 1: 0, 2: 0, 3: 0}
        nxt = []
        for r in S:
            surv = 0
            for a in (0, 1, 2):
                rc = r + a * step
                if quiet_scan(4 * rc**3 % mod):
                    nxt.append(rc)
                    surv += 1
            dist[surv] += 1
        S = nxt
        counts[lev + 1] = len(S)
        nparents = counts[lev]
        exp_sterile = nparents // 3
        exp_fertile = nparents - exp_sterile
        row_ok = (dist[1] == 0 and dist[2] == 0
                  and dist[0] == exp_sterile and dist[3] == exp_fertile
                  and len(S) == 3 * dist[3] == 2 * nparents)
        ok &= row_ok
        print(f"  t={lev:2d}: parents={nparents:>9,d}  sterile(0 children)="
              f"{dist[0]:>8,d} [= |S1_t|/3]  fertile(3 children)={dist[3]:>8,d} "
              f"[= 2|S1_t|/3]  fibers of size 1 or 2: {dist[1]+dist[2]}  "
              f"{'OK' if row_ok else 'MISMATCH'}")
    print(f"\nfiber census law: {'PASS (all-or-nothing everywhere, exact 1/3 sterile)' if ok else 'MISMATCH'}")

    # Theorem A mechanism on the plain tree: digit-(t+1) formula, t = 2..14
    print("\nTheorem A mechanism check on the plain tree (t = 2..14):")
    print("  for every parent r in S1_t and every child j in {0,1,2}:")
    print("    d_(t+1)(4*(r + j*3^t)^3) == (D + 4*r^2*j) mod 3,  D = d_(t+1)(4*r^3)")
    S = [r for r in range(1, 9) if r % 3 and quiet_scan(4 * r**3 % 9)]
    n_parents = 0
    n_child_tests = 0
    n_one_death = 0
    n_death_ok = True
    formula_ok = True
    for lev in range(2, 15):
        mod2 = 3 ** (lev + 2)  # need digit lev+1
        step = 3 ** lev
        nxt = []
        for r in S:
            D = digit_at(4 * r**3, lev + 1)
            assert 4 * r * r % 3 == 1  # 4r^2 = 1 mod 3 for units
            deaths = 0
            for j in (0, 1, 2):
                rc = r + j * step
                Xc = 4 * rc**3
                got = digit_at(Xc, lev + 1)
                pred = (D + 4 * r * r * j) % 3
                if got != pred:
                    formula_ok = False
                    print(f"  !! formula failure: t={lev} r={r} j={j}: got {got}, pred {pred}")
                if got == 2:
                    deaths += 1
                n_child_tests += 1
            if deaths != 1:
                n_death_ok = False
                print(f"  !! death-count failure: t={lev} r={r}: {deaths} children with digit 2 at t+1")
            # membership for next level
            n_parents += 1
            for j in (0, 1, 2):
                rc = r + j * step
                if quiet_scan(4 * rc**3 % 3**(lev + 1)):
                    nxt.append(rc)
            n_one_death += 1
        S = nxt
    print(f"  parents examined: {n_parents:,} (levels t=2..14); "
          f"child digit tests: {n_child_tests:,}")
    print(f"  digit formula (corrected KA-01 form, D + 4r^2*j): "
          f"{'PASS on all tests' if formula_ok else 'FAIL'}")
    print(f"  'exactly one child has digit 2 at t+1' per parent: "
          f"{'PASS on all parents' if n_death_ok else 'FAIL'}")
    print(f"\nCLAIM 6b VERDICT: "
          f"{'PASS — plain-tree fibers all-or-nothing, 1/3 sterile exactly; Theorem A mechanism confirmed at the lookahead digit' if (ok and formula_ok and n_death_ok) else 'MISMATCH'}")
    print(f"wall: {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
