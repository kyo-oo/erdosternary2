"""B02 part 5: shared branch of the two trees, base(-3) sibling, reversal discontinuity."""
import sys
KM = int(sys.argv[1]) if len(sys.argv) > 1 else 2000

def digs(x):
    out = []
    while x:
        out.append(x % 3); x //= 3
    return out

def low_digits_pow4(K, P):
    """digits 0..P-1 of 4^K via the exact oracle"""
    return [pow(4, K, 3 ** (p + 1)) // 3 ** p % 3 for p in range(P)]

# 1. shared branch: K_P = (3^P-1)/2  ->  4^(K_P) has P+1 initial digits 1, then 0 at position P+1
bad = 0
for P in range(1, 12):
    K = (3 ** P - 1) // 2
    d = low_digits_pow4(K, P + 3)
    if d[:P + 1] != [1] * (P + 1) or d[P + 1] != 0:
        bad += 1
    # the three lifts of the class K_{P-1} mod 3^P: digits at position P-1... check the lift t=2 gives P+2 ones
    K2 = (3 ** (P + 1) - 1) // 2      # = K_{P-1} + 2*3^(P-1)
    d2 = low_digits_pow4(K2, P + 3)
    if d2[:P + 2] != [1] * (P + 2):
        bad += 1
print("shared-branch pattern violations (P<=11):", bad)
print("4^13 low digits (K_3=13):", low_digits_pow4(13, 16))

# 2. for all K<=KM: 4^K in T' (digits {1,2})  <=>  K in {0,1,2}
inTp = [K for K in range(KM + 1) if all(d in (1, 2) for d in digs(4 ** K))]
print("K<=%d with 4^K in T' (no digit 0):" % KM, inTp)

# 3. base -3 sibling: digits of 4^K in base -3 ; quiet-nega = digits subset {0,1}
def negadigs(x):
    out = []
    while x != 0:
        r = x % (-3)                 # python: 0 <= r < 3
        x = (x - r) // (-3)
        out.append(r)
    return out
assert sum(v * (-3) ** i for i, v in enumerate(negadigs(64))) == 64
neg = [K for K in range(KM + 1) if all(d in (0, 1) for d in negadigs(4 ** K))]
print("K<=%d with 4^K negaternary-quiet (base -3 digits in {0,1}):" % KM, neg[:30], "count", len(neg))

# 4. reversal is not 3-adically continuous in K: K and K' = K + 3^6 agree on low digits of 4^K, but rev differs low
def rev(x):
    d = digs(x)
    return sum(d[i] * 3 ** (len(d) - 1 - i) for i in range(len(d)))
pairs = 0
for K in (1, 2, 5, 7):
    K2 = K + 3 ** 6
    same = pow(4, K, 3 ** 8) == pow(4, K2, 3 ** 8)
    r1, r2 = rev(4 ** K) % 3 ** 3, rev(4 ** K2) % 3 ** 3
    if same and r1 != r2:
        pairs += 1
print("K, K+3^6: 4^K = 4^K' mod 3^8 but rev differs mod 27:", pairs, "of 4")
# rev does not commute with x4:  rev(4x) != 4 rev(x)
print("K in 2..40 with rev(4^(K+1)) == 4*rev(4^K):", [K for K in range(2, 40) if rev(4 ** (K + 1)) == 4 * rev(4 ** K)])

# 5. T not ultimately periodic (density 0, infinite) -- count T below 3^L
print("|T < 3^L| / 3^L for L=6,12:", 2 ** 6 / 3 ** 6, 2 ** 12 / 3 ** 12)

# 6. the Phi-coordinates forbidden set Q* = Phi^{-1}(Q) mod 9 is not Q mod 9
# Phi^{-1}(w) = log(1+3w)/3 ; compute mod 9 for w in {0,1,3,4} (Q mod 9) using 20-digit precision
def log1p3w(w, N):
    M = 3 ** (N + 2)
    x = 3 * w % M
    s = 0; term = 1; k = 0
    # term_k = x^k / k, with v3 handled:  x^k/k = 3^(k - v3(k)) w^k / (k/3^v3(k))
    for k in range(1, 2 * N + 4):
        kk = k; v = 0
        while kk % 3 == 0:
            kk //= 3; v += 1
        t = pow(3, k - v, M) * pow(w, k, M) % M * pow(kk, -1, M) % M
        s = (s + t) if k % 2 == 1 else (s - t)
        s %= M
    return s // 3 % 3 ** N
Q9 = [0, 1, 3, 4]
img = sorted(set(log1p3w(w, 2) for w in Q9))
print("Q* mod 9 = {Phi^{-1}(w) mod 9 : w in Q mod 9} =", [tuple(digs(v) + [0] * (2 - len(digs(v)))) for v in img], " Q mod 9 =", Q9)
