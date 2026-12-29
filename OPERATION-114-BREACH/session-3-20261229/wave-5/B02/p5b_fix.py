"""B02 part 5b: corrected negaternary sibling and reversal-discontinuity test."""
import sys
KM = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
def digs(x):
    out = []
    while x:
        out.append(x % 3); x //= 3
    return out
def negadigs(x):
    out = []
    while x != 0:
        r = x % 3                     # 0 <= r < 3
        x = (x - r) // (-3)
        out.append(r)
    return out
assert all(sum(v * (-3) ** i for i, v in enumerate(negadigs(n))) == n for n in range(1, 2000))
print("64 in base -3 (LSB first):", negadigs(64))
neg = [K for K in range(KM + 1) if all(d in (0, 1) for d in negadigs(4 ** K))]
print("K<=%d with 4^K negaternary-quiet (base -3 digits in {0,1}):" % KM, neg, "count", len(neg))

def rev(x):
    d = digs(x)
    return sum(d[i] * 3 ** (len(d) - 1 - i) for i in range(len(d)))
# reversal is not 3-adically continuous: K' = K + 3^8 gives 4^K = 4^K' mod 3^8, compare rev mod 9 and mod 27
diff9 = diff27 = 0
for K in range(1, 301):
    K2 = K + 3 ** 8
    assert pow(4, K, 3 ** 8) == pow(4, K2, 3 ** 8)
    r1, r2 = rev(4 ** K), rev(4 ** K2)
    diff9 += (r1 % 9 != r2 % 9)
    diff27 += (r1 % 27 != r2 % 27)
print("of 300 pairs (K, K+3^8): rev differs mod 9 in", diff9, "; mod 27 in", diff27)
# rev(4^K) is never a power of 4 for 3<=K<=200 (exhaustive over nearby exponents)
notpow = all(all(rev(4 ** K) != 4 ** j for j in range(K - 1, K + 3)) for K in range(3, 201))
print("rev(4^K) is a power of 4 for no 3<=K<=200:", notpow)
