#!/usr/bin/env python3
"""PH exact-integer exploration (Operation 114, seat PH).  Repository vocabulary only:
digit3 R p = R / 3^p % 3 ; carry4 R p = (4 * (R % 3^p)) / 3^p ;
mass C d = C + 4*d ; out C d = (C + 4*d) % 3 ; next carry = (C + 4*d) / 3 ;
event: d = 2 -> SURVIVE if out = 2 else DESTROY ; d <> 2 -> CREATE if out = 2 else neither.
det(u, v) = u0*v1 - u1*v0 for integer vectors u = (carry, digit).
"""
import sys


def d(R, p):
    return (R // 3 ** p) % 3


def c(R, p):
    return (4 * (R % 3 ** p)) // 3 ** p


def mass(C, D):
    return C + 4 * D


def out(C, D):
    return (C + 4 * D) % 3


def nc(C, D):
    return (C + 4 * D) // 3


def ev(C, D):
    e = out(C, D)
    if D == 2:
        return 'S' if e == 2 else 'D'
    return 'C' if e == 2 else 'N'


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def cells(R, P):
    """cells (carry4 R p, digit3 R p) for p = 0..P"""
    return [(c(R, p), d(R, p)) for p in range(P + 1)]


def first2(R):
    p = 0
    while R // 3 ** p > 0:
        if d(R, p) == 2:
            return p
        p += 1
    return None


def quiet_len(K):
    """number of quiet rows below the first digit 2 of 4^K (all rows if none)"""
    R = 4 ** K
    f = first2(R)
    nd = 0
    while R // 3 ** nd > 0:
        nd += 1
    return (f if f is not None else nd), nd


if __name__ == '__main__':
    step = sys.argv[1] if len(sys.argv) > 1 else 'cells'
    if step == 'cells':
        print('cell  mass out next event  (target 2: det with PB mirror cell ((3-C%3)%3, out))')
        for C in range(4):
            for D in range(3):
                m = ((3 - C % 3) % 3, out(C, D))
                print((C, D), mass(C, D), out(C, D), nc(C, D), ev(C, D), '  PBmirror', m, 'det', det((C, D), m))
