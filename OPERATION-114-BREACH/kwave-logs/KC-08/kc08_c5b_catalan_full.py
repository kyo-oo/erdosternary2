#!/usr/bin/env python3
# =============================================================================
# KC-08 CLAIM 5b — Full factorization receipts for the deferred Catalan cases
# (odd parts of 3^j+1 with no prime factor <= 10^6). Best-effort: each
# factorization gets a 45 s wall clock cap; the v2-certificate in kc08_c5 is
# complete on its own, these are receipts only.
# =============================================================================
import sys, time, signal
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-08")
from sympy import factorint

class TO(Exception):
    pass

def _h(signum, frame):
    raise TO()

def main():
    signal.signal(signal.SIGALRM, _h)
    cases = []
    with open("/home/z/breach-reports/K-work/KC-08/c5_unresolved.txt") as f:
        for line in f:
            j, odd = line.split()
            cases.append((int(j), int(odd)))
    if not cases:
        print("kc08_c5b: no deferred cases — all witnesses found by trial division.")
        return
    print(f"kc08_c5b: full factorization of {len(cases)} deferred odd part(s), "
          "45 s cap each")
    done, skipped = 0, 0
    for j, odd in cases:
        t0 = time.time()
        signal.setitimer(signal.ITIMER_REAL, 45)
        try:
            fac = factorint(odd)
            signal.setitimer(signal.ITIMER_REAL, 0)
            prod = 1
            for p, k in fac.items():
                prod *= p**k
            assert prod == odd
            fs = " * ".join(f"{p}^{k}" if k > 1 else str(p)
                            for p, k in sorted(fac.items()))
            print(f"  j={j}: odd part = {odd}")
            print(f"        = {fs}   [all factors odd -> 3^{j}+1 NOT a power of 2] "
                  f"({time.time()-t0:.1f}s)")
            done += 1
        except TO:
            signal.setitimer(signal.ITIMER_REAL, 0)
            print(f"  j={j}: factorization exceeded 45 s cap — SKIPPED "
                  "(v2 certificate already complete for this j)")
            skipped += 1
    print(f"kc08_c5b: {done} full factorizations, {skipped} skipped")

if __name__ == "__main__":
    main()
