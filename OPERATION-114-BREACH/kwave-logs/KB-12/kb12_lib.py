# kb12_lib.py — KB-12 (DESCENT-ARCHITECTURE seat) shared library.
# Exact big-int arithmetic only. No floats in any decision.
import sys

def digits3(X):
    """Little-endian ternary digit list of X >= 1, with reconstruction assert."""
    if X < 1:
        return []
    d = []
    x = X
    while x:
        x, r = divmod(x, 3)
        d.append(r)
    # self-check (method-A internal receipt): reconstruction
    s = 0
    p = 1
    for t in d:
        s += t * p
        p *= 3
    assert s == X, "reconstruction failed"
    return d

def tstr(X):
    """Ternary string, most significant first."""
    d = digits3(X)
    return "".join(str(t) for t in reversed(d)) if d else "0"

def quiet(X):
    return all(t <= 1 for t in digits3(X))

def first2(X):
    """Position (little-endian) of first ternary digit 2; -1 if quiet."""
    for p, t in enumerate(digits3(X)):
        if t == 2:
            return p
    return -1

def digit_mod(K, p):
    """d_p(4^K) by pure modular arithmetic (method B): (4^K // 3^p) % 3.
    O(p^2 log K) — independent of the divmod chain."""
    M = 3 ** (p + 1)
    return (pow(4, K, M) // (3 ** p)) % 3

def first2_mod(K, cap):
    """First 2-column of 4^K by method B, None if none within cap columns."""
    for p in range(cap + 1):
        if digit_mod(K, p) == 2:
            return p
    return None

def pow2(n):
    return n >= 1 and (n & (n - 1)) == 0

def log(msg="", *a):
    print(msg, *a, flush=True)
