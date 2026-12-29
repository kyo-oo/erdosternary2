import sys, time, random
from collections import Counter
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-9/I07")
from i07lib import *

SEAT = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-9/I07"
out = open(SEAT + "/task4.txt", "w")
def P(*a):
    print(*a); print(*a, file=out)

R = int(sys.argv[1]) if len(sys.argv) > 1 else 12
M = 3 ** R
random.seed(114)


def coeffs(s, a, R, M=None):
    """Coefficients of Y(c) = sum_k coef_k c^k mod 3^R: coef_k = 3^(r_k) / (4^(a(k-1)) k'_k), r_k = (k-1)(s+1) - v_3(k!)."""
    if M is None:
        M = 3 ** R
    co = []
    v = 0
    kp = 1
    k = 1
    while True:
        e = v3(k); v += e; kp = kp * (k // 3 ** e)
        rk = (k - 1) * (s + 1) - v
        if rk >= R and k > 2 * R:   # r_k >= (k-1)(s+1/2) > R beyond this point for all larger k
            break
        if rk < R:
            co.append(pow(3, rk, M) * pow(pow(4, a * (k - 1), M) * kp % M, -1, M) % M)
        else:
            co.append(0)
        k += 1
    return co


def Ymap(co):
    """Y(c) mod 3^R for all c mod 3^R (Horner)."""
    Y = [0] * M
    for c in range(M):
        y = 0
        for ck in reversed([0] + co):   # constant term 0: co[k-1] multiplies c^k
            y = (y * c + ck) % M
        Y[c] = y
    return Y


def quiet(x, R):
    for _ in range(R):
        if x % 3 == 2:
            return False
        x //= 3
    return True


P("TASK 4 (Theorem D): Y(c) = sum_k 3^(r_k) c^k/(4^(a(k-1)) k'_k) mod 3^R, R = %d" % R)
cases = [(1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 2), (5, 3), (9, 7)]
for (s, a) in cases:
    t0 = time.time()
    co = coeffs(s, a, R)
    Y = Ymap(co)
    nimg = len(set(Y))
    nquiet = sum(1 for y in Y if quiet(y, R))
    nquiet_unit = sum(1 for c, y in enumerate(Y) if quiet(y, R) and c % 3 != 0)
    # Y(c) - c divisible by 3^(s+1) ?
    lin = all((Y[c] - c) % 3 ** (s + 1) == 0 for c in range(0, M, 7))
    # isometry on random pairs
    bad = 0; npairs = 3000
    for _ in range(npairs):
        c = random.randrange(M); c2 = random.randrange(M)
        if random.random() < 0.5:
            t = random.randrange(R); unit = random.choice((1, 2)) + 3 * random.randrange(3 ** (R - t - 1))
            c2 = (c + unit * 3 ** t) % M   # v3(c-c2) = t exactly
        d = (c - c2) % M; dy = (Y[c] - Y[c2]) % M
        vd = R if d == 0 else v3(d); vdy = R if dy == 0 else v3(dy)
        bad += (vd != vdy)
    P("s=%d a=%d: terms=%d  image size %d (bijection: %s)  quiet Y(c): %d (2^R=%d)  of which c unit: %d (2^(R-1)=%d)"
      % (s, a, len(co), nimg, nimg == M, nquiet, 2 ** R, nquiet_unit, 2 ** (R - 1)))
    P("        Y(c)-c = 0 mod 3^(s+1): %s   isometry mismatches on %d random/structured pairs: %d   (%.1fs)" % (lin, npairs, bad, time.time() - t0))

# cross-check with real charts: (4^K - 4^a)/3^(s+1) == Y(c) mod 3^(P-s-1), c = 4^a j u*
t0 = time.time(); ok = 0; n = 0
ch = charts(5000)
for (K, s, a, j) in ch[::9]:
    Pp = 40; Q = Pp - s - 1; MQ = 3 ** Q
    co = coeffs(s, a, Q, MQ)
    c = pow(4, a, MQ) * j % MQ * ustar(Q) % MQ
    y = 0
    for ck in reversed([0] + co):
        y = (y * c + ck) % MQ
    yk = ((pow(4, K, 3 ** Pp) - pow(4, a, 3 ** Pp)) // 3 ** (s + 1)) % MQ
    ok += (y == yk); n += 1
P("charts (every 9th of K<=5000): Y(c) == (4^K - 4^a)/3^(s+1) mod 3^(P-s-1): %d/%d  (%.1fs)" % (ok, n, time.time() - t0))
out.close()
