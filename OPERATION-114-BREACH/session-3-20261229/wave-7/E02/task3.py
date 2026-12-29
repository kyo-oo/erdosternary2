"""E02 Task 3: the honest alternative.  Class F_s(u) = P(u)(4^(3^s)-1) + 3^s Q(u).
Theorem 1: v_3(F_s(u)) - s = v_3(3P(u)c(s) + Q(u)), and 3P(u)c(s) + Q(u) = Y(u) + 3P(u)(c(s) - u*),  Y = 3P u* + Q,
           v_3(3P(u)(c(s)-u*)) = 1 + v_3(P(u)) + (s+1) = s+2+v_3(P(u)).   Hence bounded unless Y(u) = 0."""
import sys, random
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/E02")
from e02_engine import *

N, SMAX = 20, 12
U = ustar_mod(N)
random.seed(114)
Ks = list(range(5, 305)) + sorted(random.sample(range(5, 10 ** 5 + 1), 300))
cores = [three_free(K)[1] for K in Ks]
M3 = 3 ** N

def ev(coeffs, u):                      # polynomial value mod 3^N
    r = 0
    for a in reversed(coeffs):
        r = (r * u + a) % M3
    return r

def pattern(P, Q, u, smax=SMAX):        # exact v_3(F_s(u)) - s for s = 1..smax, via c(s) mod 3^N (capped at N)
    pu, qu = ev(P, u), ev(Q, u)
    out = []
    for s in range(1, smax + 1):
        val = (3 * pu * c_mod(s, N) + qu) % M3
        v = v3(val)
        out.append(v if v is not None else N)
    return out

def predicted(P, Q, u, smax=SMAX):
    pu, qu = ev(P, u), ev(Q, u)
    Y = (3 * pu * U + qu) % M3
    vY = v3(Y); vY = N if vY is None else vY
    if v3(pu) is None:                  # P(u) = 0
        v = v3(qu); return ["=%d" % (v if v is not None else N)] * smax
    out = []
    for s in range(1, smax + 1):
        t = s + 2 + v3(pu)               # v_3(3 P(u) (c(s) - u*)) = 1 + v_3 P + (s+1)
        out.append((">=" if vY == t else "=") + str(min(vY, t)))
    return out

def agree(p, q):
    return all((x.startswith(">=") and p[i] >= int(x[2:])) or (x.startswith("=") and p[i] == int(x[1:])) for i, x in enumerate(q))

# --- 1. random polynomial pairs, deg <= 3, coefficients in [-9, 9] ---
tot = ok = tie = unbounded = 0
for trial in range(40):
    P = [random.randint(-9, 9) for _ in range(random.randint(1, 4))]
    Q = [random.randint(-9, 9) for _ in range(random.randint(1, 4))]
    for u in [0, 1, 4] + cores:
        p, q = pattern(P, Q, u), predicted(P, Q, u)
        tot += 1; ok += agree(p, q); tie += any(x.startswith(">=") for x in q)
        unbounded += (len(set(p[5:])) > 1)      # any change after s = 5 would signal growth
print("Theorem 1(a,b) on 40 random (P,Q), 603 cores each: pattern == predicted %d / %d; ties encountered %d; any growth after s=5: %d" % (ok, tot, tie, unbounded))

# --- 2. rigged separation: P = (u-1)(u-4), Q = 0  and  P = (u-5)(u-6), Q = 0 ---
Pq = [4, -5, 1]; Pl = [30, -11, 1]
print("rigged F_s = (u-1)(u-4)(4^(3^s)-1): u=1 %s ... ; u=4 %s ... ; loud u=82 %s" % (
    pattern(Pq, [0], 1)[:3], pattern(Pq, [0], 4)[:3], pattern(Pq, [0], 82)[:3]))
print("rigged F_s = (u-5)(u-6)(4^(3^s)-1): loud u=5 %s ... ; loud u=6 %s ... ; quiet u=1 %s" % (
    pattern(Pl, [0], 5)[:3], pattern(Pl, [0], 6)[:3], pattern(Pl, [0], 1)[:3]))
print("F_s(1) == 0 and F_s(4) == 0 identically for the first: %s" % all(ev(Pq, u) == 0 for u in (1, 4)))

# --- 3. (iii) second-order correction R (deg <= 3) tuned on the quiet cores: does it lock loud cores? ---
X1 = (2 * U - 2 * A(1) + 9) % M3; X4 = (8 * U - 2 * A(4) + 9) % M3
print("X(1) = 2u*-5, v3 = %d ; X(4) = 8u*+7, v3 = %d" % (v3(X1), v3(X4)))
for Nn in (5, 7, 9):
    m = 3 ** (Nn - 1)
    alpha = (X1 // 3) % m; gamma = (-(X4 // 3)) % m          # R(u) = alpha (u-4) + gamma (u-1), deg <= 1
    def val(u):                                              # v_3(X(u) + R(u)) capped at Nn-1 (uses u* mod 3^20)
        Xu = (2 * u * U - 2 * A(u) + 9) % M3
        R = (alpha * (u - 4) + gamma * (u - 1)) % m
        v = v3((Xu % m + R) % m)
        return Nn - 1 if v is None else v
    locked = [K for K in range(5, 10 ** 5 + 1) if val(three_free(K)[1]) >= Nn - 1]
    classes = [K for K in range(5, 10 ** 5 + 1) if three_free(K)[1] % 3 ** (Nn - 1) in (1, 4)]
    print("depth %d: quiet cores locked (val>=%d): %s ; loud K in [5,1e5] locked: %d ; of them in class u==1,4 mod 3^%d: %d (class size %d)" % (
        Nn - 1, Nn - 1, [val(u) >= Nn - 1 for u in (1, 4)], len(locked), Nn - 1, sum(three_free(K)[1] % 3 ** (Nn - 1) in (1, 4) for K in locked), len(classes)))

# --- 4. Theorem 1(d) density for W_s: pattern shared by u == u0 mod 3^M ---
pat = lambda u: pattern([0, 2], [27 - 6 * A(u)], u)
p1, p4 = pat(1), pat(4)
for Mm in (4, 5, 6, 7):
    c1 = [u for u in set(cores) if u % 3 ** Mm == 1]; c4 = [u for u in set(cores) if u % 3 ** Mm == 4]
    e1 = sum(pat(u) == p1 for u in c1); e4 = sum(pat(u) == p4 for u in c4)
    cap1 = sum([min(x, Mm) for x in pat(u)] == [min(x, Mm) for x in p1] for u in c1)
    cap4 = sum([min(x, Mm) for x in pat(u)] == [min(x, Mm) for x in p4] for u in c4)
    print("M=%d: u==1 mod 3^M: %d loud cores, exact pattern == K=1: %d, capped-at-M == : %d | u==4 mod 3^M: %d, exact == K=4: %d, capped == : %d" % (
        Mm, len(c1), e1, cap1, len(c4), e4, cap4))
