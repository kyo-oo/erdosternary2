#!/usr/bin/env python3
# =============================================================================
# KC-08 CLAIM 2 — Falsifier identities and core anatomy (independent re-derivation).
#   (a) 871070230939 = 254731 * 3419569 (multiply out; both factors odd primes)
#   (b) 4 * 871070230939^3 quiet (full big-int digit check, two algorithms)
#   (c) 653190945016 = 562*(3^19+1); 1959572833924 = 562*(3^20+1) (multiply)
#   (d) 562^3, 7489^3, 61933^3 quiet; spans M = 18, 25, 31
#   (e) each F0 cube: single 2 at column 3M at j = M  (covered in claim 1; the
#       span/quietness receipts are re-printed here as part of the ledger)
# =============================================================================
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-08")
from kc08_lib import (trits_le, trits_str, quiet_A, quiet_B, count2s_A,
                      count2s_B, first2, span, v2, selftest)
from sympy import isprime

CHECKS = []

def ck(name, got, exp):
    ok = (got == exp)
    CHECKS.append((name, ok))
    print(f"[{'OK  ' if ok else 'FAIL'}] {name}: got {got!r}, expected {exp!r}")
    return ok

def main():
    t0 = time.time()
    selftest()
    print("\nKC-08 CLAIM 2: falsifier identities — exact big-int arithmetic\n")

    # (a) the F1 falsifier's factorization
    ck("254731 * 3419569 == 871070230939", 254731 * 3419569, 871070230939)
    ck("isprime(254731)", bool(isprime(254731)), True)
    ck("isprime(3419569)", bool(isprime(3419569)), True)
    ck("254731 odd", 254731 % 2, 1)
    ck("3419569 odd", 3419569 % 2, 1)

    # (b) 4*n^3 quiet, full digit check
    n = 871070230939
    X = 4 * n**3
    print()
    ck("quiet_A(4*871070230939^3)", quiet_A(X), True)
    ck("quiet_B(4*871070230939^3)", quiet_B(X), True)
    ck("span(4*871070230939^3) == 77", span(X), 77)
    ck("span(871070230939) == 26 trits", span(n), 26)
    ck("ternary string of 871070230939", trits_str(n),
       "10002021101101022112201011")
    ck("first2(871070230939) == 5", first2(n), 5)
    ck("871070230939 is NOT quiet (falsifier)", not quiet_A(n), True)
    ck("871070230939 mod 3 == 1 (3-free)", n % 3, 1)
    ck("3^24 < 871070230939 < 3^26", bool(3**24 < n < 3**26), True)
    print(f"  [info] count2s(871070230939) = {count2s_A(n)} (A) / {count2s_B(n)} (B); "
          f"v2 = {v2(n)}")

    # (c) 562's clean descendants (census-corrected "cores")
    print()
    ck("562*(3^19+1) == 653190945016", 562 * (3**19 + 1), 653190945016)
    ck("562*(3^20+1) == 1959572833924", 562 * (3**20 + 1), 1959572833924)
    for v in (653190945016, 1959572833924):
        ck(f"quiet({v}^3) (A and B)", quiet_A(v**3) and quiet_B(v**3), True)
        ck(f"{v} itself NOT quiet", not quiet_A(v), True)
    ck("v2(653190945016) == 3", v2(653190945016), 3)
    ck("v2(1959572833924) == 2", v2(1959572833924), 2)

    # (d) F0 cores: cubes quiet + spans
    print()
    for c, M in [(562, 18), (7489, 25), (61933, 31)]:
        ck(f"quiet_A({c}^3)", quiet_A(c**3), True)
        ck(f"quiet_B({c}^3)", quiet_B(c**3), True)
        ck(f"span({c}^3) == {M}", span(c**3), M)
        ck(f"{c} mod 3 == 1 (3-free)", c % 3, 1)
        ck(f"first2({c}) != -1 ({c} not quiet)", first2(c) != -1, True)

    nok = sum(1 for _, ok in CHECKS if ok)
    print("=" * 78)
    print(f"CLAIM 2 VERDICT: {nok}/{len(CHECKS)} checks pass"
          f"{'' if nok == len(CHECKS) else '  <-- MISMATCH'}")
    if nok != len(CHECKS):
        for name, ok in CHECKS:
            if not ok:
                print(f"  FAILED: {name}")
    print(f"wall: {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
