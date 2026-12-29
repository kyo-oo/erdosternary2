"""Longest runs of consecutive cancelled hits L_i = 2, by exhaustive search over free digits.
A run starting at row i0 needs: L_i = 2 for i in [i0, i0+r-1], all cancelled.  Digits below i0 are free
(L_0 in {1,2}); digits at/after i0 are forced to 2.  For fixed (a,s,i0) the maximal r is a function of the
free prefix only, so exhaustive search over 3^(i0) prefixes (i0 small) gives the exact maximum.
Usage: python3 -I runs.py
"""
import sys, itertools, time
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/A01')
from core import ustar_mod, digits_low, v3

CAP = 120
N = CAP + 40
U = ustar_mod(N)
P3 = [3 ** i for i in range(N + 4)]


COEF = {}


def Q_of(c, n, a, prec):
    Mb = P3[prec + 2]
    key = (n, a, prec)
    if key not in COEF:
        coefs = []
        k = 2
        while (k - 2) * n - k // 2 < prec:
            kf = 1
            for t in range(2, k + 1):
                kf *= t
            v = v3(kf)
            w = (k - 2) * n - v
            if w < prec:
                unit = kf // 3 ** v * pow(4, (k - 1) * a, Mb)
                coefs.append((w, pow(3, w, Mb) * pow(unit % Mb, -1, Mb) % Mb))
            k += 1
        COEF[key] = coefs
    c %= Mb
    Q = 0
    ck = c * c % Mb
    for w, cf in COEF[key]:
        Q = (Q + ck * cf) % Mb
        ck = ck * c % Mb
    return Q % P3[prec]


def run_len(prefix, n, a, i0):
    """r = number of consecutive cancelled hits starting at row i0, digits below i0 = prefix."""
    L = list(prefix) + [2] * (CAP + 2)
    c = sum(L[i] * P3[i] for i in range(i0 + CAP + 2))
    Q = Q_of(c, n, a, CAP + 2)
    Qd = digits_low(Q, CAP + 2)
    g = 0
    for i in range(n, i0):
        tot = L[i] + Qd[i - n] + g
        g = 1 if tot >= 3 else 0
    r = 0
    for i in range(i0, i0 + CAP):
        tot = L[i] + Qd[i - n] + g
        if tot % 3 == 2:
            break
        g = 1 if tot >= 3 else 0
        r += 1
    return r


print('CAP =', CAP, '(a run of length CAP means ">= CAP": the construction c = prefix - 3^i0 gives an infinite all-2 tail)')
for a in (0, 1):
    for s in range(1, 5):
        n = s + 1
        t0 = time.time()
        out = []
        for i0 in range(n, 13):                 # exhaustive over all 3^i0 prefixes  (L0 free too)
            best = 0
            for pre in itertools.product((0, 1, 2), repeat=i0):
                if pre[0] == 0:
                    continue
                r = run_len(pre, n, a, i0)
                if r > best:
                    best = r
                    bp = pre
            out.append((i0, best))
        print('a=%d s=%d: max run by start row i0 (exhaustive over all prefixes): %s   [%.0fs]' % (a, s, out, time.time() - t0))
        sys.stdout.flush()
