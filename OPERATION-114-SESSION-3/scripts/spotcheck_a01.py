#!/usr/bin/env python3
"""Command's independent check of seat A01's two load-bearing claims.

(1) Two-term zone: for 2s+2 <= position <= 3s+1 the digits of 4^K (K = a + 3^s j) are the digits of
    c + 3^(s+1) * Q,  c = 4^a * j * u*,  Q = c^2 * (2 * 4^a)^{-1}   (all in Z_3).
(2) Free choice: the digits of c can be chosen one by one so that the physical digits of 4^K avoid 2
    at every row while c has a digit 2 at position s+1 — i.e. the linear hit is cancelled as far as we like.
"""
import sys


def ustar_mod(N):
    M = 3 ** (N + 1)
    log4, k = 0, 1
    while True:
        e, kp = 0, k
        while kp % 3 == 0:
            e, kp = e + 1, kp // 3
        if k - e >= N + 1:
            break
        t = pow(3, k - e, M) * pow(kp, -1, M) % M
        log4 = (log4 + t) if k % 2 else (log4 - t)
        k += 1
    return log4 % M // 3


def digs(x, n):
    out = []
    for _ in range(n):
        out.append(x % 3)
        x //= 3
    return out


def two_term_zone(s_max=5, j_max=900):
    N = 2 * s_max + 6
    U = ustar_mod(N + 4)
    ok = tot = 0
    for s in range(1, s_max + 1):
        for a in range(0, 12):
            if 4 ** a >= 3 ** (s + 1):
                break
            inv2 = pow(2 * 4 ** a, -1, 3 ** (N + 4))
            for j in range(1, j_max + 1):
                if j % 3 == 0:
                    continue
                c = 4 ** a * j * U % 3 ** (N + 4)
                Q = c * c % 3 ** (N + 4) * inv2 % 3 ** (N + 4)
                model = digs((c + 3 ** (s + 1) * Q) % 3 ** (N + 4), 2 * s + 2)   # rows i < 2s+2
                K = a + 3 ** s * j
                phys = digs(pow(4, K, 3 ** (3 * s + 2)), 3 * s + 2)
                # row i <-> position s+1+i ; two-term zone rows s+1 <= i <= 2s  (positions 2s+2 .. 3s+1)
                good = all(phys[s + 1 + i] == model[i] for i in range(s + 1, 2 * s + 1))
                # and Theorem II as row s+1
                good &= phys[2 * s + 2] == (digs(c, 2 * s + 4)[s + 1] + 2) % 3
                tot += 1
                ok += good
    return ok, tot


def free_choice(a, s, rows):
    """Choose digits L_i of c greedily so the physical digits at rows 0..rows-1 avoid 2; force L_{s+1} = 2."""
    N = rows + s + 4
    M = 3 ** N
    U = ustar_mod(N)
    c = 0
    inv_u = pow(U, -1, M)
    inv4a = pow(pow(4, a, M), -1, M)
    forced_ok = True
    for i in range(rows):
        placed = None
        # row 0: the physical digit is always 1, so choose L_0 = 1 so that j = c*(u* 4^a)^{-1} is not divisible by 3
        choices = [1] if i == 0 else ([2] if i == s + 1 else [0, 1, 2])
        for L in choices:
            cand = c + L * 3 ** i
            j = cand * inv_u % M * inv4a % M
            j %= 3 ** (N - s - 1)                      # keep j in range; low digits of c decide low digits of 4^K
            K = a + 3 ** s * j
            digit = pow(4, K, 3 ** (s + 2 + i)) // 3 ** (s + 1 + i) % 3
            if digit != 2:
                placed = (L, digit)
                break
        if placed is None:
            if i == s + 1:
                forced_ok = False
                break
            raise RuntimeError(f"stuck at row {i}")
        L, _ = placed
        c += L * 3 ** i
    j = c * inv_u % M * inv4a % M
    j %= 3 ** (N - s - 1)
    assert j % 3 != 0
    return a + 3 ** s * j, c


if __name__ == "__main__":
    ok, tot = two_term_zone()
    print(f"(1) two-term-zone formula: {ok}/{tot} hold")
    rows = int(sys.argv[1]) if len(sys.argv) > 1 else 170
    for (a, s) in [(0, 1), (1, 1), (0, 3), (4, 5)]:
        K, c = free_choice(a, s, rows)
        phys = digs(pow(4, K, 3 ** (rows + s + 2)), rows + s + 2)
        first2 = phys.index(2) if 2 in phys else None
        cd = digs(c, s + 2)
        print(f"(2) a={a} s={s}: K has {len(str(K))} digits; c has digit {cd[s + 1]} at position {s + 1}; "
              f"first physical 2 of 4^K at position {first2} (None = none below {rows + s + 2})")
