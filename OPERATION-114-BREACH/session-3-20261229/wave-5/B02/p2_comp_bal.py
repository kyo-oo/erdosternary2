"""B02 part 2: complement world, balanced ternary, reversal. K <= 2000 (and K=0)."""
import sys

def digs(x):
    out = []
    while x:
        out.append(x % 3)
        x //= 3
    return out

def quiet(x):
    return all(d != 2 for d in digs(x))

def has0(x):
    return 0 in digs(x)

def comp(x):
    """digitwise d -> 2-d over the digit length of x  (= 3^L - 1 - x)"""
    return 3 ** len(digs(x)) - 1 - x

KM = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
P = [4 ** k for k in range(KM + 1)]

# 1. complement: comp(x) quiet <=> x has all digits in {1,2} (x in T')
bad = 0
for k in range(KM + 1):
    x = P[k]
    if (quiet(comp(x))) != all(d in (1, 2) for d in digs(x)):
        bad += 1
print("[comp] mismatches of [comp(x) quiet <=> digits(x) subset {1,2}]:", bad)
print("[comp] K with comp(4^K) quiet:", [k for k in range(KM + 1) if quiet(comp(P[k]))])
print("[comp] K with 4^K having NO digit 0:", [k for k in range(KM + 1) if not has0(P[k])])
print("[comp] K with 4^K quiet:", [k for k in range(KM + 1) if quiet(P[k])])
print("[comp] K>=1 with 4^K neither in T nor T':", [k for k in range(1, KM + 1) if not quiet(P[k]) and has0(P[k])][:10], "...")
print("[comp] count K in [5,KM] with (digit 2) and (digit 0):", sum(1 for k in range(5, KM + 1) if not quiet(P[k]) and has0(P[k])), "of", KM - 4)
# K = 3m: 4^K = 1 mod 9 -> digit 1 = 0 : verify
print("[comp] K=3m with 4^K mod 9 == 1 for all m<=%d:" % (KM // 3), all(P[3 * m] % 9 == 1 for m in range(KM // 3 + 1)))

# 2. archimedean half: quiet L-digit numbers are <= R_L = (3^L-1)/2 ; T' numbers are >= R_L
bad = 0
for k in range(1, KM + 1):
    x = P[k]
    L = len(digs(x))
    R = (3 ** L - 1) // 2
    if quiet(x) and x > R: bad += 1
    if all(d in (1, 2) for d in digs(x)) and x < R: bad += 1
print("[arch] violations of [x quiet => x <= R_L] or [x in T' => x >= R_L]:", bad)
# fraction of K<=KM with frac(K*alpha) > log_3(3/2) (automatically killed by size)
import math
alpha = math.log(4) / math.log(3)
thr = math.log(1.5) / math.log(3)
killed = sum(1 for k in range(5, KM + 1) if (k * alpha) % 1 > thr)
print("[arch] K in [5,KM] with frac(K alpha) > log_3(3/2):", killed, "of", KM - 4)

# 3. balanced ternary: x quiet <=> balanced digits of x contain no -1
def bal(x):
    out = []
    c = 0
    while x or c:
        s = x % 3 + c
        out.append(-1 if s == 2 else (0 if s == 3 else s))  # s in 0,1 -> e=s; s=2 -> -1,c=1; s=3 -> 0,c=1
        c = 1 if s >= 2 else 0
        x //= 3
    return out
bad = 0
for k in range(KM + 1):
    x = P[k]
    if (-1 in bal(x)) == quiet(x):
        bad += 1
print("[bal] mismatches of [x has -1 in balanced form <=> not quiet(x)]:", bad)
print("[bal] check bal(x) reconstructs x:", all(sum(e * 3 ** i for i, e in enumerate(bal(P[k]))) == P[k] for k in range(KM + 1)))
print("[bal] balanced forms of 4^K, K=0..6:", [bal(P[k]) for k in range(7)])

# 4. reversal: rev(4^K) not a power of 4 ; no recursion
def rev(x):
    d = digs(x)
    return sum(d[i] * 3 ** (len(d) - 1 - i) for i in range(len(d)))
is4 = [k for k in range(1, KM + 1) if any(4 ** j == rev(P[k]) for j in range(max(0, k - 1), k + 3))]
print("[rev] K with rev(4^K) a power of 4 (K<=200 only):", [k for k in is4 if k <= 200])
print("[rev] rev(4^K) for K=1..6:", [rev(P[k]) for k in range(1, 7)])
print("[rev] quiet(rev(4^K)) == quiet(4^K):", all(quiet(rev(P[k])) == quiet(P[k]) for k in range(1, min(KM, 300) + 1)))
