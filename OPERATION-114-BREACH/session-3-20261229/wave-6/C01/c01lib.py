"""C01 helper library: exact ternary arithmetic (python3 -I)."""
import sys


def digs(n):
    """LSB-first ternary digits of a non-negative integer."""
    out = []
    while n:
        out.append(n % 3)
        n //= 3
    return out


def quiet(n):
    while n:
        if n % 3 == 2:
            return False
        n //= 3
    return True


def no11(n):
    """True if n is quiet and has no two adjacent 1-digits."""
    prev = 0
    while n:
        d = n % 3
        if d == 2:
            return False
        if d == 1 and prev == 1:
            return False
        prev = d
        n //= 3
    return True


def quiet_mod(n, p):
    """quietness of n mod 3^p (digits 0..p-1)."""
    return quiet(n % (3 ** p))


def support(n):
    return [i for i, d in enumerate(digs(n)) if d == 1]


def quiet_numbers(P):
    """All quiet numbers < 3^P (generator), as sum of bits over positions 0..P-1."""
    for m in range(1 << P):
        y = 0
        mm = m
        i = 0
        while mm:
            if mm & 1:
                y += 3 ** i
            mm >>= 1
            i += 1
        yield y


def pow4(K, P):
    """4^K mod 3^P for integer K >= 0 (or a residue representative)."""
    return pow(4, K, 3 ** P)
