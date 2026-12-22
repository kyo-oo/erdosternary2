# M06 / D3b — Riesz/spectral engine. Receipts for M06.md (socketwar).
import numpy as np

PREC = 70                     # compute u* mod 3^PREC
M = 3 ** PREC

def inv(a, m): return pow(a, -1, m)

def term3(k, sign, m):       # sign*3^k/k with 3s factored out of k, mod m
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, m) * inv(k2, m) % m

def log_1p3(m, plus=True):    # log(1+3) or log(1-3), mod m
    p = 0; mm = 1
    while mm < m: mm *= 3; p += 1
    L = 0; k = 1
    while k < p + 5:
        if plus:  sg = 1 if k % 2 == 1 else -1      # log(1+3) = sum (-1)^(k+1) 3^k/k
        else:    sg = -1                            # log(1-3) = -sum 3^k/k
        L = (L + term3(k, sg, m)) % m
        k += 1
    return L

USTAR = log_1p3(M, plus=True) // 3          # log(4)/3, exact division

def check_ustar():
    assert USTAR % 3 == 1 and USTAR % 9 == 7 and USTAR % 2187 == 664
    # DOSSIER digits[0..59] are LSB-first (position 0 first)
    ds = np.base_repr(USTAR % 3**60, base=3).rjust(60, '0')[::-1]
    want = "121022010212101121000120012010002120112102000111102110102201"
    assert ds == want, (ds, want)
    # dual engine (DOSSIER recipe): 3u* == 2*log(-2) = 2*log(1-3) mod 3^PREC
    l2 = log_1p3(M, plus=False)
    assert (3 * USTAR) % M == (2 * l2) % M
    return True

def E_list(k):
    E = [0]
    for i in range(k):
        E = E + [e + 3**i for e in E]
    return sorted(E)

def clean_depth(x, L):
    """longest prefix of ternary digits of x (mod 3^L) lying in {0,1}"""
    d = 0
    for j in range(L):
        if x % 3 > 1: break
        x //= 3; d += 1
    return d

def v3(x):
    v = 0
    while x % 3 == 0 and x: x //= 3; v += 1
    return v

def random_unit(mod, seed):
    rng = np.random.default_rng(seed)
    while True:
        x = int(rng.integers(1, mod))
        if x % 3: return x
