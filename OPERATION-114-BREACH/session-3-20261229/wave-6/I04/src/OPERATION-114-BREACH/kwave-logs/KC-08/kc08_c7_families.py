#!/usr/bin/env python3
# =============================================================================
# KC-08 CLAIM 7 — Family membership (independent verification).
#   [A] ALL-ONES: r_t = (3^t-1)/2 = '1'*t (ternary). Claim: 4*r_t^3 quiet, t=2..24.
#   [B] 10^t1:    n_t = 3^(t+1)+1 = '1'+'0'*t+'1'. Claim: 4*n_t^3 quiet, t=2..15.
# Three independent methods per t:
#   (1) direct big-int digit scan (two algorithms, A and B, asserted equal);
#   (2) algebraic identity, big-int equality:
#         [A] 4*r_t^3 = r_t + 3^t + (r_t-1)*3^(2t)               (Theorem D)
#         [B] 4*n_t^3 = 4*(3^(3t+3) + 3^(2t+3) + 3^(t+2) + 1)
#   (3) exact digit-POSITION set equality with the structural prediction:
#         [A] ones exactly at {0..t} U {2t+1..3t-1}
#         [B] ones exactly at {0,1} U {t+2,t+3} U {2t+3,2t+4} U {3t+3,3t+4}
# Negative controls: [B] at t=1 must NOT be quiet (boundary is real);
# [A] and [B] at t=0,1 are probed and reported.
# =============================================================================
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-08")
from kc08_lib import trits_str, quiet_A, quiet_B, span, v2, selftest

def ones_positions(X):
    """Positions of ternary digit 1 (X assumed quiet when used)."""
    s, p = set(), 0
    while X:
        X, d = divmod(X, 3)
        if d == 1:
            s.add(p)
        p += 1
    return s

def main():
    t0 = time.time()
    selftest()
    print("\nKC-08 CLAIM 7: family membership — three methods per t\n")
    okA = True
    print("[A] all-ones r_t = (3^t-1)/2 ('1'*t in ternary), 4*r_t^3 quiet, t = 2..24")
    for t in range(2, 25):
        r = (3**t - 1) // 2
        assert trits_str(r) == "1" * t
        X = 4 * r**3
        qA, qB = quiet_A(X), quiet_B(X)
        assert qA == qB
        rhs = r + 3**t + (r - 1) * 3 ** (2 * t)
        ident = (X == rhs)
        pred = set(range(0, t + 1)) | set(range(2 * t + 1, 3 * t))
        struct = (ones_positions(X) == pred)
        sp = span(X)
        ok = qA and qB and ident and struct and (sp == 3 * t)
        okA &= ok
        print(f"  t={t:2d}: quiet A/B: {qA}/{qB}; identity: {ident}; "
              f"position-set: {struct}; span={sp} (law 3t={3*t}); "
              f"member itself quiet: {quiet_A(r)}  -> {'OK' if ok else 'MISMATCH'}")
    print(f"CLAIM 7[A] VERDICT: {'PASS' if okA else 'MISMATCH'}")

    okB = True
    print("\n[B] 10^t1 family n_t = 3^(t+1)+1 ('1'+'0'*t+'1'), 4*n_t^3 quiet, t = 2..15")
    for t in range(2, 16):
        n = 3 ** (t + 1) + 1
        assert trits_str(n) == "1" + "0" * t + "1"
        X = 4 * n**3
        qA, qB = quiet_A(X), quiet_B(X)
        assert qA == qB
        rhs = 4 * (3 ** (3 * t + 3) + 3 ** (2 * t + 3) + 3 ** (t + 2) + 1)
        ident = (X == rhs)
        pred = ({0, 1} | {t + 2, t + 3} | {2 * t + 3, 2 * t + 4}
                | {3 * t + 3, 3 * t + 4})
        struct = (ones_positions(X) == pred)
        sp = span(X)
        ok = qA and qB and ident and struct and (sp == 3 * t + 5)
        okB &= ok
        print(f"  t={t:2d}: quiet A/B: {qA}/{qB}; identity: {ident}; "
              f"position-set: {struct}; span={sp} (law 3t+5={3*t+5}); "
              f"member itself quiet: {quiet_A(n)}  -> {'OK' if ok else 'MISMATCH'}")
    print(f"CLAIM 7[B] VERDICT: {'PASS' if okB else 'MISMATCH'}")

    print("\nnegative controls / boundary probes (self-attack):")
    # [B] t=1: blocks [0,1],[3,4],[5,6],[6,7] overlap at column 6 -> must NOT be quiet
    n1 = 3**2 + 1
    X1 = 4 * n1**3
    print(f"  [B] t=1: n = {n1} = '{trits_str(n1)}', 4n^3 = {X1}, "
          f"quiet = {quiet_A(X1)} (expected False), count2s = "
          f"{sum(1 for d in __import__('kc08_lib').trits_le(X1) if d == 2)}")
    # [B] t=0: carries absorb (curiosity probe)
    n0 = 3**1 + 1
    X0 = 4 * n0**3
    print(f"  [B] t=0: n = {n0} = '{trits_str(n0)}', 4n^3 = {X0} = "
          f"'{trits_str(X0)}', quiet = {quiet_A(X0)} (carry absorption; not part "
          "of the claimed family range)")
    # [A] t=1
    r1 = (3 - 1) // 2
    print(f"  [A] t=1: r = {r1}, 4r^3 = {4*r1**3} = '{trits_str(4*r1**3)}', "
          f"quiet = {quiet_A(4*r1**3)} (family law extends below t=2; claim range "
          "starts at t=2)")
    # membership sanity: v3 checks (members must be 3-free)
    v3a = all(((3**t - 1) // 2) % 3 == 1 for t in range(2, 25))
    v3b = all((3 ** (t + 1) + 1) % 3 == 1 for t in range(2, 16))
    print(f"  all family members are 3-free (== 1 mod 3): A: {v3a}, B: {v3b}")
    print(f"\nCLAIM 7 VERDICT: {'PASS' if (okA and okB) else 'MISMATCH'}")
    print(f"wall: {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
