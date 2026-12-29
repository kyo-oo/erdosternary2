# J01 spot re-computation of load-bearing numbers quoted in the synthesis.
# python3 -I, exact integers only. Output kept short.
import sys
from math import log

def ustar_ref(N):
    # independent reference: u* mod 3^N = lim_t (4^(3^t) - 1) / 3^(t+1); stable from t = N-1
    t = N - 1
    return ((pow(4, 3 ** t, 3 ** (N + t + 1)) - 1) // 3 ** (t + 1)) % 3 ** N

N = 60
u = ustar_ref(N)
M = 3 ** N
digits = []
x = u
for _ in range(12):
    digits.append(x % 3); x //= 3
print("u* digits 0..11:", digits)

def dig(v, p):
    return (v // 3 ** p) % 3

def quiet_int(y, L):
    for p in range(L):
        if dig(y, p) == 2: return False
    return True

# 1. quiet_classes_count: #{r mod 3^n : 4^r quiet below column n+1} = 2^n, oracle only
cnt = []
for n in range(0, 9):
    c = 0
    for r in range(3 ** n):
        v = pow(4, r, 3 ** (n + 2))
        if quiet_int(v, n + 1): c += 1
    cnt.append(c)
print("quiet_classes_count n=0..8:", cnt, "expected 2^n:", [2 ** n for n in range(9)])

# 2. odometer: d(n+1)(4^(r+t*3^n)) = (d(n+1)(4^r) + t) mod 3
bad = 0; tot = 0
for n in range(0, 7):
    for r in (0, 1, 2, 5, 4, 7, 3 ** n - 1 if n > 0 else 0):
        for t in (1, 2, 4):
            lhs = dig(pow(4, r + t * 3 ** n, 3 ** (n + 3)), n + 1)
            rhs = (dig(pow(4, r, 3 ** (n + 3)), n + 1) + t) % 3
            tot += 1; bad += (lhs != rhs)
print("odometer: %d checks, %d mismatches" % (tot, bad))

# 3. quiet squares: all quiet Y < 3^14
lim = 3 ** 14
sol = []; q4 = 0; viol4 = 0; nq = 0
for y in range(lim):
    if not quiet_int(y, 14): continue
    nq += 1
    if quiet_int(y * y, 28):
        sol.append(y)
    # 4Y quiet iff word of Y has no factor 11
    w = [(y // 3 ** i) % 3 for i in range(14)]
    no11 = all(not (w[i] == 1 and w[i + 1] == 1) for i in range(13))
    if quiet_int(4 * y, 16): q4 += 1
    if quiet_int(4 * y, 16) != no11: viol4 += 1
print("quiet Y < 3^14:", nq, "| quiet squares:", len(sol), "all 0 or 3^a:", all(y == 0 or (y > 0 and 3 ** round(log(y, 3)) == y) for y in sol))
print("4Y quiet count (expect F(16)=987):", q4, "| no-11 criterion mismatches:", viol4)

# 4. D(n) for n <= 10^7 by incremental addition of u* mod 3^60
x = 0; champs = []; best = -1; maxD = 0; argmax = 0
for n in range(1, 10 ** 7 + 1):
    x = (x + u) % M
    y = x; D = N
    for i in range(N):
        d = y % 3; y //= 3
        if d == 2: D = i; break
    if D > best:
        best = D; champs.append((n, D))
    if D > maxD: maxD, argmax = D, n
print("champions (n, D(n)) for n <= 10^7:", len(champs))
print(champs)
print("D(7)=%d (expect 14)" % champs[3][1] if champs[3][0] == 7 else "champion[3] not 7")

# 5. separation: admissible scales of K <= 10^5 satisfy s' >= 2s+1
def A(s): return max(a for a in range(0, 40) if 4 ** a < 3 ** (s + 1))
two = 0; viol = 0; one = 0
for K in range(1, 10 ** 5 + 1):
    sc = []
    for s in range(1, 12):
        if 3 ** s > K: break
        a = K % 3 ** s; j = (K - a) // 3 ** s
        if j >= 1 and j % 3 != 0 and 4 ** a < 3 ** (s + 1): sc.append(s)
    if len(sc) >= 1: one += 1
    if len(sc) == 2:
        two += 1
        if sc[1] < 2 * sc[0] + 1: viol += 1
print("K<=1e5 with >=1 scale: %d, exactly 2: %d, violations of s'>=2s+1: %d" % (one, two, viol))
