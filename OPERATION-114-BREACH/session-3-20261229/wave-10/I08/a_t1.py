# I08 adversarial re-check of B03 T1 (carry formula) against the oracle.
# python3 -I a_t1.py    exact integers only
from math import comb
import sys

P = 80
MOD = 3 ** (P + 1)
K1, K2 = 5, 4000
cmp_total = 0; cmp_bad = 0
inv_bad = 0; inv_tests = 0      # T1(i): c_p == T_{p-1}(K) // 3^p
zero_bad = 0; zero_tests = 0    # T1(ii): c_p == 0 for p > K*alpha+1 (checked for K <= 56 so that p <= 80 suffices)
first_bad_K = None
for K in range(K1, K2 + 1):
    N = pow(4, K, MOD)
    c = 0
    Tprev = 0            # T_{p-1}(K)
    b = comb(K, 0)
    for p in range(P + 1):
        if p <= K:
            b = comb(K, p) if p == 0 else (b * (K - p + 1)) // p
        else:
            b = 0
        d = (b + c) % 3
        c_new = (b + c) // 3
        orc = (N // 3 ** p) % 3
        cmp_total += 1
        if d != orc:
            cmp_bad += 1
            if first_bad_K is None:
                first_bad_K = (K, p, d, orc)
        # invariant: T_{p-1} = sum_{i<p} d_i 3^i + c_p 3^p  =>  c_p == T_{p-1} // 3^p (given digits < 3)
        inv_tests += 1
        if c != Tprev // 3 ** p:
            inv_bad += 1
        if K <= 56 and 3 ** (p - 1) > 4 ** K:      # exact form of p > K*alpha + 1
            zero_tests += 1
            if c != 0:
                zero_bad += 1
        c = c_new
        Tprev += b * 3 ** p
print("T1 carry digits vs oracle: K=%d..%d, p<=%d: %d comparisons, %d mismatches" % (K1, K2, P, cmp_total, cmp_bad))
print("   first mismatch (K,p,d,oracle):", first_bad_K)
print("T1(i) c_p == floor(T_{p-1}/3^p): %d tests, %d failures" % (inv_tests, inv_bad))
print("T1(ii) c_p == 0 for p > K*alpha+1 (K<=56, p<=80): %d tests, %d failures" % (zero_tests, zero_bad))

# extra: K = 0..4 edge (outside the claimed range, for information only)
for K in range(0, 5):
    N = pow(4, K, 3 ** 12); c = 0; ok = True
    for p in range(12):
        b = comb(K, p) if p <= K else 0
        d = (b + c) % 3; c = (b + c) // 3
        ok &= (d == (N // 3 ** p) % 3)
    print("   K=%d carry==oracle: %s" % (K, ok))
