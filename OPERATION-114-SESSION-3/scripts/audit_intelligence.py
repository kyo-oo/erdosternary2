#!/usr/bin/env python3
"""Independent numeric audit of the 'new intelligence' in the Operation 114 brief.

Checks, by exact integer arithmetic (and high-precision real arithmetic where needed):
  * Theorem III witness: K = 398808318, j = 132936106 (s = 1, a = 0).
        claimed: linear prediction fires at physical row 4; first genuine 2 at row 24.
  * Theorem I  (exact spine):    d_{s+1+i}(4^K) = L_i = d_i(4^a * j * u*)  for 0 <= i <= s
  * Theorem II (nonlinear edge): d_{2s+2}(4^K)  = (L_{s+1} + 2) mod 3
  * 'arbitrary delay' census: for small s, how far the first genuine 2 can sit.

Digit convention (repo convention `digit3`): d_p(x) = (x // 3^p) % 3, LSB-indexed.
For a real y: d_i(y) = floor(3^i * y) % 3.
"""
import sys
from mpmath import mp

mp.prec = 400  # bits; plenty for the depths used here
U_STAR = mp.log(4) / mp.log(3) / 3  # u* = log_3(4) / 3


def digit_int(x, p):
    return (x // 3**p) % 3


def digits_low(x, n):
    """Low n ternary digits of a non-negative integer, LSB first."""
    out = []
    for p in range(n):
        out.append(x % 3)
        x //= 3
    return out


def real_digit(y, i):
    """Digit i of y as a REAL number (the literal reading of the brief)."""
    return int(mp.floor(3**i * y)) % 3


def ustar_mod(N):
    """u* = log(4)/3 in Z_3, reduced mod 3^N  (the campaign's PINNED convention).

    log(1+3) = sum_{k>=1} (-1)^(k+1) 3^k / k.  Writing k = 3^e * k' (3 !| k'), the k-th term is
    (-1)^(k+1) * 3^(k-e) * inv(k'), so it vanishes mod 3^(N+1) exactly when k - e >= N+1.

    CORRECTION 2026-12-29 (found by seat A-SOCK): k - v_3(k) is NOT monotone in k (e.g. 24 -> 22 but
    25 -> 25, 27 -> 24), so stopping at the first vanishing term drops later non-vanishing terms for
    N in {7, 16, 24, 25, 34, 43, 51, 52, ...}.  The loop now scans k up to 2(N+1): for k > 2(N+1),
    k - v_3(k) >= k - log_3(k) > N+1.  Validated against u* = lim_t (4^(3^t)-1)/3^(t+1) for N = 3..80.
    """
    M = 3 ** (N + 1)
    log4 = 0
    T = N + 1
    for k in range(1, 2 * T + 1):
        e, kp = 0, k
        while kp % 3 == 0:
            e += 1
            kp //= 3
        if k - e < T:
            term = pow(3, k - e, M) * pow(kp, -1, M) % M
            log4 = (log4 + term) if k % 2 == 1 else (log4 - term)
    return (log4 % M) // 3


def lin_digits(a, j, n):
    """L_i = i-th 3-adic digit of 4^a * j * u*, for i < n."""
    c = 4**a * j * ustar_mod(n + 3) % 3 ** (n + 3)
    return digits_low(c, n)


def first_two_low(K, limit):
    """Lowest position p < limit with d_p(4^K) = 2, else None."""
    x = pow(4, K, 3**limit)
    for p, dgt in enumerate(digits_low(x, limit)):
        if dgt == 2:
            return p
    return None


def check_witness():
    K, j = 398808318, 132936106
    print("== Theorem III witness ==")
    print(f"K = {K}, j = {j}")
    # K = a + 3^s * j with 3 !| j, s >= 1, 4^a < 3^(s+1)
    s = 0
    while K % 3 == 0 and (K // 3**s) % 3 == 0 and False:
        pass
    found = None
    for s_cand in range(1, 40):
        if K % 3**s_cand == 0:
            a = 0
            jj = K // 3**s_cand
            if jj % 3 != 0:
                found = (a, s_cand, jj)
                break
    a, s, jj = found
    print(f"decomposition: a={a}, s={s}, j={jj}  (matches brief: {jj == j}); j mod 3 = {jj % 3}")
    u = ustar_mod(12)
    print("u* mod 3^12 (3-adic log(4)/3) digits LSB-first:", digits_low(u, 12), " [SHARED-BRIEF pins 1,2,1,0,2,2,...]")
    L = lin_digits(a, jj, 12)
    print("L_i (i=0..11) =", L)
    lim = 64
    x = pow(4, K, 3**lim)
    dig = digits_low(x, lim)
    print("d_p(4^K), p=0..%d =" % (lim - 1), dig)
    first = dig.index(2) if 2 in dig else None
    print(f"first genuine 2 at LSB position p = {first}   (brief claims row 24)")
    print(f"L_0..L_{s} != 2 : {all(L[i] != 2 for i in range(s + 1))}   L_{s+1} == 2 : {L[s + 1] == 2}")
    print(f"Theorem I  holds on witness : {all(dig[s + 1 + i] == L[i] for i in range(s + 1))}")
    print(f"Theorem II holds on witness : d_{2*s+2} = {dig[2*s+2]}, (L_{s+1}+2) mod 3 = {(L[s+1] + 2) % 3}")
    print(f"physical digits at rows 0..29 free of 2 up to row {first - 1 if first is not None else '>=30'}")


def check_theorems(s_max=6, per_class=40):
    print("\n== Theorem I / II sweep ==")
    t1_fail = t1_total = t2_fail = t2_total = 0
    examples = []
    max_delay = {}
    for s in range(1, s_max + 1):
        for a in range(0, 12):
            if 4**a >= 3 ** (s + 1):
                break
            # j with 3 !| j; take j in several residue classes mod 3^k to vary the picture
            js = [j for j in range(1, 3 * per_class + 1) if j % 3 != 0][:per_class]
            for j in js:
                L = lin_digits(a, j, 2 * s + 4)
                K = a + 3**s * j
                lim = 2 * s + 3
                dig = digits_low(pow(4, K, 3**lim), lim)
                t1_total += 1
                if not all(dig[s + 1 + i] == L[i] for i in range(s + 1)):
                    t1_fail += 1
                    if len(examples) < 6:
                        examples.append((s, a, j, dig[s + 1:2 * s + 2], L[:s + 1]))
                # Pinned Theorem II: d_{2(s+v)+2} = (L_{s+2v+1} + 2) mod 3, v = 0 here
                if all(dig[s + 1 + i] == L[i] for i in range(s + 1)):
                    t2_total += 1
                    if dig[2 * s + 2] != (L[s + 1] + 2) % 3:
                        t2_fail += 1
    print(f"Theorem I : {t1_total - t1_fail}/{t1_total} hold   (failures {t1_fail})")
    print(f"Theorem II: {t2_total - t2_fail}/{t2_total} hold   (failures {t2_fail})")
    for ex in examples:
        print("   I-failure example (s,a,j, physical d_{{s+1..2s+1}}, L_{{0..s}}):", ex)


def delay_census(s_list=(1, 2, 3), a_list=(0,), j_max=400, lim=60):
    print("\n== Delay census: first genuine 2 position, j == 1 mod 3, spine clean, L_{s+1} = 2 ==")
    for s in s_list:
        recs = []
        for a in a_list:
            if 4**a >= 3 ** (s + 1):
                continue
            for j in range(1, j_max + 1):
                if j % 3 != 1:
                    continue
                L = lin_digits(a, j, s + 2)
                if any(L[i] == 2 for i in range(s + 1)) or L[s + 1] != 2:
                    continue
                first = first_two_low(a + 3**s * j, lim)
                recs.append((j, first))
        if recs:
            delays = [f for _, f in recs if f is not None]
            print(f"s={s}: {len(recs)} candidates; first-2 positions observed: "
                  f"min={min(delays) if delays else None}, max={max(delays) if delays else None}, "
                  f"no-2-below-{lim}: {sum(1 for _, f in recs if f is None)}")
            hist = {}
            for _, f in recs:
                hist[f] = hist.get(f, 0) + 1
            print("     histogram (position:count):", dict(sorted(hist.items(), key=lambda kv: (kv[0] is None, kv[0]))))


if __name__ == "__main__":
    try:
        import mpmath  # noqa: F401
    except ImportError:
        sys.exit("mpmath is required (pip install mpmath)")
    check_witness()
    check_theorems()
    delay_census()
