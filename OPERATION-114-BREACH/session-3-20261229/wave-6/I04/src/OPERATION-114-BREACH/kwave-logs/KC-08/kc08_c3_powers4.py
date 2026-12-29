#!/usr/bin/env python3
# =============================================================================
# KC-08 CLAIM 3 — 4^m quiet  <=>  m in {0,1,4}, for m = 0..40 (charter),
# extended to m = 0..60 as a self-attack bonus.
# Method A: full big-int expansion of 4^m, base-3 divmod digit scan.
# Method B: full big-int expansion, base-9 chunk scan.
# Method C: digit-by-digit via modular arithmetic, NO big expansion:
#     d_p(4^m) = (pow(4, m, 3^(p+1)) // 3^p) % 3.
# All three must agree digit-for-digit for every m.
# =============================================================================
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-08")
from kc08_lib import trits_le, trits_str, quiet_A, quiet_B, count2s_A, count2s_B, span, selftest

M_MAX = 60  # charter 0..40; 41..60 = bonus self-attack extension

def digits_modular(m, n_digits):
    """Ternary digits of 4^m (little-endian, exactly n_digits of them),
    computed one at a time from residues mod 3^(p+1)."""
    ds = []
    p3 = 3
    for _ in range(n_digits):
        ds.append((pow(4, m, p3) // (p3 // 3)) % 3)
        p3 *= 3
    return ds

def main():
    t0 = time.time()
    selftest()
    print(f"\nKC-08 CLAIM 3: 4^m quiet iff m in {{0,1,4}}, m = 0..{M_MAX} "
          "(charter range 0..40)\n")
    quiet_set = set()
    agree = 0
    for m in range(0, M_MAX + 1):
        X = 4**m
        dA = trits_le(X)
        qA = quiet_A(X)
        qB = quiet_B(X)
        assert qA == qB, f"A/B disagree at m={m}"
        dC = digits_modular(m, len(dA))
        assert dA == dC, f"full-expansion vs modular digits disagree at m={m}"
        agree += 1
        if qA:
            quiet_set.add(m)
        flag = "QUIET" if qA else ""
        print(f"  m={m:3d}: span={len(dA):3d}  count2s={count2s_A(X):3d}  {flag}")
    print()
    for m in (0, 1, 4, 40, 60):
        X = 4**m
        print(f"  receipt m={m:3d}: 4^m = {X}, trits '{trits_str(X)}', "
              f"quiet={quiet_A(X)}, span={span(X)}")
    qs40 = {m for m in quiet_set if m <= 40}
    qs_all = sorted(quiet_set)
    print()
    print(f"quiet set over m = 0..40 (charter): {sorted(qs40)} -> "
          f"{'OK (exactly {0,1,4})' if qs40 == {0, 1, 4} else 'MISMATCH'}")
    print(f"quiet set over m = 0..{M_MAX} (bonus): {qs_all} -> "
          f"{'OK (still exactly {0,1,4})' if quiet_set == {0, 1, 4} else 'MISMATCH'}")
    print(f"digit-for-digit three-way agreement (A full, B full, C modular): "
          f"{agree}/{M_MAX+1} values of m")
    print(f"every non-quiet m in 0..{M_MAX} has >= 1 ternary 2: "
          f"{'OK' if all(count2s_A(4**m) >= 1 for m in range(M_MAX+1) if m not in quiet_set) else 'MISMATCH'}")
    print(f"CLAIM 3 VERDICT: "
          f"{'PASS' if quiet_set == {0, 1, 4} else 'MISMATCH'}")
    print(f"wall: {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
