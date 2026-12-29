# I-00 audit, item A: u* = log(4)/3 in Z_3, its inverse, digits, and exp_3(3u*) = 4.
# Independent implementation (series + limit method + exp series). Exact integers only.
import sys

def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v

def digits_lsb(x, n):
    return [(x // 3**p) % 3 for p in range(n)]

def ustar_series(N):
    """u* = sum_{k>=1} (-1)^(k+1) 3^(k-1)/k mod 3^N ; 1/k = 3^-v3(k) * inv(k/3^v3(k))."""
    M = 3**N
    acc = 0
    k = 1
    while True:
        v = v3(k)
        e = k - 1 - v
        if e >= N:
            break
        m = k // 3**v
        term = (3**e) * pow(m, -1, M) % M
        if k % 2 == 0:
            term = (-term) % M
        acc = (acc + term) % M
        k += 1
    return acc

def ustar_limit(N, t):
    """A_t = (4^(3^t) - 1)/3^(t+1) mod 3^N ; A_t = u* + O(3^(t+1))."""
    mod = 3**(N + t + 1)
    x = pow(4, 3**t, mod)
    assert (x - 1) % 3**(t + 1) == 0
    return ((x - 1) // 3**(t + 1)) % 3**N

def ustar_log16(N):
    """Third method: log(16) = 2 log(4) => u* = log(1+15)/6 = (1/6) sum_k (-1)^(k+1) 15^k / k."""
    M = 3**N
    acc = 0
    k = 1
    while True:
        v = v3(k)
        e = k - 1 - v            # v_3(15^k/k) - 1 (one power of 3 absorbed by the 1/6 -> 1/2)
        if e >= N:
            break
        m = k // 3**v
        # 15^k / (3^v m) = 5^k * 3^(k-v) / m ; then the 1/6 leaves valuation k-v-1 = e
        term = pow(5, k, M) * pow(3, e, M) % M * pow(m, -1, M) % M * pow(2, -1, M) % M
        if k % 2 == 0:
            term = (-term) % M
        acc = (acc + term) % M
        k += 1
    return acc

def exp3(x, N):
    """3-adic exponential of x (v_3(x) >= 1) mod 3^N via sum x^n/n!."""
    M = 3**N
    e = v3(x)
    u = (x // 3**e) % M
    acc = 0
    n = 0
    f = 1
    while n <= 2 * N + 2:
        v = v3(f)
        val = n * e - v
        if val < N:
            m = f // 3**v
            acc = (acc + pow(3, val, M) * pow(u, n, M) % M * pow(m, -1, M)) % M
        n += 1
        f *= n
    return acc

def log3(x, N):
    """3-adic logarithm of x = 1 + 3y mod 3^N (for the inverse check exp->log)."""
    y = ((x - 1) // 3) % (3**(N - 1))
    M = 3**N
    acc = 0
    k = 1
    while True:
        v = v3(k)
        if k - v >= N:          # valuation of (3y)^k / k is k - v3(k)
            break
        m = k // 3**v
        term = pow(y, k, M) * pow(3, k - v, M) % M * pow(m, -1, M) % M
        if k % 2 == 0:
            term = (-term) % M
        acc = (acc + term) % M
        k += 1
    return acc

N = 62
u_series = ustar_series(N)
u_limit_t61 = ustar_limit(N, 61)
u_limit_t63 = ustar_limit(N, 63)
u_log16 = ustar_log16(N)
print("u* series  mod 3^62 :", u_series)
print("u* limit61 mod 3^62 :", u_limit_t61)
print("u* limit63 mod 3^62 :", u_limit_t63)
print("u* log16  mod 3^62  :", u_log16)
# series vs limit: agreement is guaranteed only through mod 3^(t+1); check mod 3^60
M60 = 3**60
u60_series = u_series % M60
u60_limit = u_limit_t63 % M60
u60_log16 = u_log16 % M60
print("series == limit mod 3^60 :", u60_series == u60_limit)
print("series == log16 mod 3^60 :", u60_series == u60_log16)
print("limit61 == limit63 mod 3^60:", u_limit_t61 % M60 == u_limit_t63 % M60)

# corpus values
CU20 = 235352482
CUINV = 41029954769460897429924006832
CDIG = "121022010212101121000120012010002120112102000111102110102201"

my20 = u60_series % 3**20
print("u* mod 3^20 : mine", my20, "corpus", CU20, "MATCH" if my20 == CU20 else "MISMATCH")
inv = pow(u60_series, -1, M60)
print("u*^-1 mod 3^60: mine", inv, "corpus", CUINV, "MATCH" if inv == CUINV else "MISMATCH")
print("corpus_inv * my_u* mod 3^60 == 1 :", CUINV * u60_series % M60 == 1)
mydig = "".join(str(d) for d in digits_lsb(u60_series, 60))
print("my 60 digits  :", mydig)
print("corpus digits :", CDIG)
print("digits MATCH" if mydig == CDIG else "digits MISMATCH", "; len", len(mydig), len(CDIG))
print("low 6 digits  :", mydig[:6], "(corpus says 1,2,1,0,2,2)")

# exp_3(3u*) = 4 mod 3^60
x = (3 * u_series) % M60
e = exp3(x, 60)
print("exp_3(3u*) mod 3^60 :", e, "; == 4 :", e == 4, "MATCH" if e == 4 else "MISMATCH")
# independent: exp of the limit-method value
e2 = exp3((3 * u_limit_t63) % M60, 60)
print("exp_3(3u*_limit) == 4 :", e2 == 4)
# round trip: log_3(exp_3(3u*)) == 3u* mod 3^60
l = log3(e, 60)
print("log_3(4) == 3u* mod 3^60 :", l == x)
# sanity: exp_3(3u*) for a wrong input (3u*+3^59) should not be 4 mod 3^60
e3 = exp3((x + 3**59) % M60, 60)
print("control exp_3(3u*+3^59) == 4 :", e3 == 4, "(expect False)")
