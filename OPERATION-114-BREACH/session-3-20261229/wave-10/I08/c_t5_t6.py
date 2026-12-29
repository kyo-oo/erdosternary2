# I08 adversarial re-check of B03 T5 (truncation law) and T6 (leading-term law).
# python3 -I c_t5_t6.py    exact integers only
K1, K2 = 5, 2000
NLIST = list(range(0, 16)) + [26, 80, 242, 728]
NMAX = max(NLIST)

def v3(x):
    v = 0
    while x % 3 == 0:
        x //= 3; v += 1
    return v

def carries(a, b):
    c = 0; carry = 0
    while a or b or carry:
        s = a % 3 + b % 3 + carry
        carry = 1 if s >= 3 else 0
        c += carry
        a //= 3; b //= 3
    return c

stats = {n: dict(K=0, t5_bad=0, eq=0, later=0, earlier=0, div_bad=0, kum_bad=0) for n in NLIST}
ex = []
for K in range(K1, K2 + 1):
    N = 4 ** K
    C = [1] * (min(K, NMAX + 1) + 1)
    for i in range(1, len(C)):
        C[i] = (C[i - 1] * (K - i + 1)) // i
    T = 0
    for n in range(0, len(C)):
        if n > NMAX or n >= K:               # hypothesis of T5: n >= 0, K > n
            break
        T += C[n] * 3 ** n                    # T_n
        if n not in stats:
            continue
        st = stats[n]; st["K"] += 1
        diff = N - T
        if diff <= 0 or diff % 3 ** (n + 1) != 0:
            st["div_bad"] += 1
        R = diff // 3 ** (n + 1)
        x = T; y = N; p = 0                   # W_n by direct digit comparison of the exact integers
        while x % 3 == y % 3:
            x //= 3; y //= 3; p += 1
        W = p
        vR = v3(R)
        if W != n + 1 + vR:
            st["t5_bad"] += 1
            if len(ex) < 5: ex.append(("T5", K, n, W, n + 1 + vR))
        if n + 1 <= K:
            vC = v3(C[n + 1])
            if vC != carries(n + 1, K - n - 1):
                st["kum_bad"] += 1
            if W == n + 1 + vC: st["eq"] += 1
            elif W > n + 1 + vC: st["later"] += 1
            else:
                st["earlier"] += 1
                if len(ex) < 10: ex.append(("earlier", K, n, W, n + 1 + vC))
print("K range %d..%d" % (K1, K2))
for n in NLIST:
    st = stats[n]
    tag = "n+1=3^L" if (n + 1) in (3, 9, 27, 81, 243, 729) else ("n=3" if n == 3 else "")
    print("n=%3d %-7s K=%4d | T5 failures %d (non-divisible/nonpositive %d, Kummer %d) | leading-term: eq %4d later %4d earlier %4d"
          % (n, tag, st["K"], st["t5_bad"], st["div_bad"], st["kum_bad"], st["eq"], st["later"], st["earlier"]))
print("examples:", ex)

# definition R_n = sum_{j>=1} C(K,n+j) 3^(j-1), full rows, on a smaller range (identity check)
bad = 0
from math import comb
for K in range(5, 201):
    N = 4 ** K
    for n in range(0, min(40, K)):              # K > n (hypothesis); the earlier 630 "failures" were n >= K cases
        T = sum(comb(K, i) * 3 ** i for i in range(n + 1))
        Rdef = sum(comb(K, n + j) * 3 ** (j - 1) for j in range(1, K - n + 1))
        bad += (N - T != 3 ** (n + 1) * Rdef) or (Rdef <= 0)
print("R_n sum-definition identity, K=5..200, n=0..39: %d failures" % bad)
