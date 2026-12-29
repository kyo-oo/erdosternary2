"""Constructive checks (all verified with the exact oracle pow(4,K,3^(p+1))//3**p%3):
 (1) FREE CHOICE: for given a,s and target length P, choose digits of c = 4^a j u* so that
     L_0..L_{n-1} quiet (L_0=1), L_n = 2 (a linear hit at the first cancellable row), and then
     greedily L_i in {0,1} so that digit_i(H) <= 1 for i = n+1..P.  Realise c by an integer j.
 (2) FULL TWO-TERM ZONE: c^2 = 4^(a+1) mod 3^(n-1), L_i = 2 for all i in [n, 2n-2]  -> all s hits cancelled.
 (3) DFS for the longest run of consecutive cancelled hits L_i=2 starting at row n.
Usage: python3 -I construct.py
"""
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/A01')
from core import ustar_mod, digits_low, v3

P = 160
N = P + 12
U = ustar_mod(N)
M3 = 3 ** N
P3 = [3 ** i for i in range(N + 2)]


def Q_of(c, n, a, prec):
    """Q = sum_{k>=2} 3^((k-2)n - v3(k!)) c^k (u_k 4^((k-1)a))^{-1} mod 3^prec, from c mod 3^prec."""
    Mb = P3[prec + 2] if prec + 2 < len(P3) else 3 ** (prec + 2)
    c = c % Mb
    Q = 0
    k = 2
    while (k - 2) * n - k // 2 < prec:
        kf = 1
        for t in range(2, k + 1):
            kf *= t
        v = v3(kf)
        w = (k - 2) * n - v
        if w < prec:
            unit = kf // 3 ** v * pow(4, (k - 1) * a, Mb)
            Q = (Q + pow(3, w, Mb) * pow(c, k, Mb) % Mb * pow(unit % Mb, -1, Mb)) % Mb
        k += 1
    return Q % P3[prec]


def digit_row(c_digits, n, a, i):
    """digit_i(H) given L_0..L_i, computed from the formula with carries (recompute Q each row)."""
    c = sum(d * P3[t] for t, d in enumerate(c_digits[:i + 1]))
    Q = Q_of(c, n, a, i - n + 1)
    Qd = digits_low(Q, i - n + 1)
    g = 0
    for r in range(n, i + 1):
        tot = c_digits[r] + Qd[r - n] + g
        dig = tot % 3
        g = 1 if tot >= 3 else 0
    return dig, g


def oracle_digits(K, m):
    return [pow(4, K, 3 ** (p + 1)) // 3 ** p % 3 for p in range(m)]


def realise(a, s, L, length):
    n = s + 1
    c = sum(L[i] * P3[i] for i in range(length))
    inv = pow(pow(4, a, P3[length]) * U % P3[length], -1, P3[length])
    j = c * inv % P3[length]
    assert j % 3 != 0
    return j, a + 3 ** s * j


print('=== (1) FREE CHOICE construction ===')
tot_ok = 0
tot = 0
for s in range(1, 7):
    n = s + 1
    for a in range(0, 12):
        if 4 ** a >= 3 ** n:
            break
        if a not in (0, 1, 4):
            continue
        # target: also place extra hits: L_i = 2 at every row i in [n, P] with i % 7 == n % 7 when cancellable
        for variant in ('plain', 'hits'):
            L = [0] * (P + 1)
            L[0] = 1
            for i in range(1, n):
                L[i] = (i * 2) % 2           # quiet pattern 1,0,1,0,...
            L[n] = 2
            ok = True
            for i in range(n + 1, P + 1):
                if variant == 'hits' and (i - n) % 5 == 0:
                    dig, g = digit_row(L, n, a, i)   # with L_i = 0 ; digit would be L_i + kappa
                    kappa = dig                       # since L_i = 0
                    if kappa != 0:
                        L[i] = 2
                        continue
                choices = []
                for d in (0, 1, 2):
                    L[i] = d
                    dig, g = digit_row(L, n, a, i)
                    if dig <= 1:
                        choices.append((d, dig))
                if not choices:
                    ok = False
                    break
                # prefer quiet digit 1, else 0, else 2
                pick = [x for x in choices if x[0] <= 1]
                L[i] = (pick or choices)[0][0]
            if not ok:
                print('STUCK', a, s, variant)
                continue
            j, K = realise(a, s, L, P + 1)
            D = oracle_digits(K, P + n + 3)
            c = pow(4, a, M3) * j % M3 * U % M3
            Lc = digits_low(c, P + 1)
            quiet_rows = all(D[n + i] <= 1 for i in range(n, P + 1))
            lin_rows = all(D[n + i] == Lc[i] for i in range(n))
            base_quiet = all(D[p] <= 1 for p in range(n))
            has2 = (Lc[n] == 2)
            tot += 1
            tot_ok += (quiet_rows and lin_rows and base_quiet and has2 and Lc[:P + 1] == L[:P + 1])
            if variant == 'plain':
                print('a=%d s=%d %s: K has %d digits; c has 2 at position n=%d; 4^K quiet at ALL positions 0..%d: %s ; #linear hits (L_i=2, i in [n,P]) = %d'
                      % (a, s, variant, len(str(K)), n, n + P, quiet_rows and lin_rows and base_quiet, sum(1 for i in range(n, P + 1) if L[i] == 2)))
print('free-choice constructions verified:', tot_ok, '/', tot)

print('=== (2) FULL TWO-TERM ZONE construction: c = 2^(a+1) mod 3^(n-1), L_i = 2 on [n, 2n-2] ===')
okc = 0; totc = 0
for s in range(1, 16):
    n = s + 1
    for a in range(0, 24):
        if 4 ** a >= 3 ** n:
            break
        totc += 1
        L = digits_low(pow(2, a + 1, P3[n - 1]), n - 1) + [0] + [2] * s + [0] * 50   # hits at rows n..2n-2
        j, K = realise(a, s, L, 2 * n + 40)
        D = oracle_digits(K, 2 * n + 42)
        cc = pow(4, a, M3) * j % M3 * U % M3
        Lc = digits_low(cc, 2 * n + 40)
        good = all(Lc[i] == 2 and D[n + i] != 2 for i in range(n, 2 * n - 1))
        okc += good
        if not good:
            print('FAIL full-zone', a, s, Lc[n:2 * n - 1], D[n:2 * n])
print('full two-term-zone cancellation constructions verified: %d / %d  (s=1..15, all admissible a)' % (okc, totc))

print('=== (3) longest run of consecutive cancelled hits starting at row n; digits L_0..L_{n-1} free (exhaustive) ===')
import itertools, random
random.seed(7)
for s in range(1, 13):
    n = s + 1
    a = 0
    best = 0; bestlow = None
    patterns = itertools.product([0, 1, 2], repeat=n - 1) if n <= 8 else [tuple(random.choice([0, 1, 2]) for _ in range(n - 1)) for _ in range(3000)]
    for low in patterns:
        for L0 in (1, 2):
            L = [L0] + list(low) + [2] * 60
            run = 0
            for i in range(n, n + 60):
                dig, g = digit_row(L, n, a, i)
                if dig != 2:
                    run += 1
                else:
                    break
            if run > best:
                best = run; bestlow = (L0,) + low
    mode = 'exhaustive' if n <= 8 else '3000 random patterns'
    # verify best with the oracle
    L = list(bestlow) + [2] * (best + 6)
    j, K = realise(a, s, L, n + best + 6)
    D = oracle_digits(K, n + best + 8)
    cc = pow(4, a, M3) * j % M3 * U % M3
    Lc = digits_low(cc, n + best + 6)
    ver = all(Lc[i] == 2 and D[n + i] != 2 for i in range(n, n + best))
    print('s=%d a=0: longest run of consecutive cancelled hits = %d (%s); oracle-verified: %s; low digits=%s' % (s, best, mode, ver, bestlow))
