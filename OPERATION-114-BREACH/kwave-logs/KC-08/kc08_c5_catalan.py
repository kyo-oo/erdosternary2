#!/usr/bin/env python3
# =============================================================================
# KC-08 CLAIM 5 — Catalan check: 3^j + 1 = 2^e ONLY for j in {0,1}, j <= 60.
# PRIMARY (complete) method: X is a power of 2  <=>  X == 2^v2(X)
# (equivalently: odd part X/2^v2(X) == 1). This is an exact big-int certificate
# that needs no factoring.
# RECEIPTS: for each j >= 2 with odd part > 1, an odd prime WITNESS (a divisor)
# is produced by trial division over all primes <= 10^6 (sieve); if none is found
# the case is logged for the follow-up full-factorization script (kc08_c5b).
# =============================================================================
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-08")
from kc08_lib import v2, selftest

def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(n**0.5) + 1):
        if s[i]:
            s[i*i::i] = bytearray(len(range(i*i, n + 1, i)))
    return [i for i in range(2, n + 1) if s[i]]

def main():
    t0 = time.time()
    selftest()
    P = primes_upto(10**6)
    print(f"\nKC-08 CLAIM 5: 3^j + 1 = 2^e only for j in {{0,1}}; j = 0..60")
    print(f"sieve: {len(P)} primes <= 10^6 loaded for witness search\n")
    pow2_js = []
    unresolved = []
    for j in range(0, 61):
        X = 3**j + 1
        e = v2(X)
        odd = X >> e
        if odd == 1:
            pow2_js.append(j)
            print(f"  j={j:3d}: 3^j+1 = 2^{e} = {X}   *** POWER OF 2 ***")
            continue
        # find an odd prime witness
        w = None
        for p in P:
            if p * p > odd:
                w = odd  # no factor <= sqrt(odd) -> odd itself is prime
                break
            if odd % p == 0:
                w = p
                break
        if w is None:
            unresolved.append((j, odd))
            print(f"  j={j:3d}: v2 = {e}, odd part = {odd} ({odd.bit_length()} bits) "
                  f"— no witness <= 1e6 [deferred to kc08_c5b]")
        else:
            print(f"  j={j:3d}: v2 = {e}, odd part = {odd}, witness odd prime = {w} "
                  f"-> NOT a power of 2")
    print()
    print(f"j with 3^j+1 a power of 2: {pow2_js}  -> "
          f"{'OK (exactly {0,1})' if pow2_js == [0, 1] else 'MISMATCH'}")
    print(f"witness primes found by trial division: {61 - len(pow2_js) - len(unresolved)}"
          f"/{61 - len(pow2_js)} non-power cases")
    print(f"deferred to full factorization: {len(unresolved)} case(s): "
          f"{[j for j, _ in unresolved]}")
    print(f"CLAIM 5 VERDICT (primary method): "
          f"{'PASS' if pow2_js == [0, 1] else 'MISMATCH'}")
    with open("/home/z/breach-reports/K-work/KC-08/c5_unresolved.txt", "w") as f:
        for j, odd in unresolved:
            f.write(f"{j} {odd}\n")
    print(f"wall: {time.time()-t0:.1f}s")

if __name__ == "__main__":
    main()
