"""G02 part 3: simultaneous congruences at independently chosen cuts (charter item 8; task item 4).
Two admissible scales s < s' of one exponent K: do the two charts ever disagree on a shared position?
Exact integers.  Run: python3 -I g02_part3.py
"""
import sys
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/scripts")
from audit_intelligence import ustar_mod

def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3; v += 1
    return v

def fact(k):
    r = 1
    for i in range(2, k + 1):
        r *= i
    return r

def pi_mod(a, s, c, N):
    """pi_{a,s}(c) mod 3^N  (B01 Theorem B series), c given modulo 3^N already reduced here."""
    M = 3 ** N
    x = c % M
    inv4 = pow(4 ** a, -1, M)
    tot, k = 0, 1
    while (k - 1) * (2 * s + 1) < 2 * N:           # (k-1)(s+1/2) < N  guarantees the term may survive
        e = v3(fact(k))
        val = (k - 1) * (s + 1) - e
        if val < N:
            term = pow(3, val, M) * pow(x, k, M) % M
            term = term * pow(fact(k) // 3 ** e, -1, M) % M
            term = term * pow(inv4, k - 1, M) % M
            tot = (tot + term) % M
        k += 1
    return tot

def digit(x, p):
    return (x // 3 ** p) % 3

def oracle(K, p):
    return pow(4, K, 3 ** (p + 1)) // 3 ** p % 3

def scales(K, smax=14):
    """admissible scales s >= 1 (B01): a = K mod 3^s, j = (K-a)/3^s >= 1, 3 !| j, 4^a < 3^(s+1)."""
    out = []
    for s in range(1, smax + 1):
        if 3 ** s > K:
            break
        a = K % 3 ** s
        j = (K - a) // 3 ** s
        if j >= 1 and j % 3 != 0 and 4 ** a < 3 ** (s + 1):
            out.append(s)
    return out

# ---- 0. sanity: single chart reproduces the oracle on positions s+1 .. s+N
N = 14
ok = tot = 0
for K in range(2, 400):
    for s in scales(K):
        a = K % 3 ** s
        j = (K - a) // 3 ** s
        c = 4 ** a * j % 3 ** N * ustar_mod(N) % 3 ** N
        T = pi_mod(a, s, c, N)
        for i in range(N):
            ok += (digit(T, i) == oracle(K, s + 1 + i)); tot += 1
print("single chart: d_i(pi_{a,s}(c)) = d_{s+1+i}(4^K), K=2..399, all admissible s, N=14: %d/%d" % (ok, tot))

# ---- 1. pairs of admissible scales
KMAX = 60000
pairs = [(K, S) for K in range(2, KMAX + 1) if len(S := scales(K)) >= 2]
print("K <= %d with >= 2 admissible scales: %d ; with >= 3: %d ; max #scales: %d"
      % (KMAX, len(pairs), sum(1 for K, S in pairs if len(S) >= 3), max(len(S) for _, S in pairs)))
ok_sep = ok_window = ok_ar2 = ok_shared = tot_shared = 0
npairs = 0
neg_tot = neg_mis = 0
examples = []
for K, S in pairs:
    for ia in range(len(S)):
        for ib in range(ia + 1, len(S)):
            s, s2 = S[ia], S[ib]
            npairs += 1
            a, a2 = K % 3 ** s, K % 3 ** s2
            j, j2 = (K - a) // 3 ** s, (K - a2) // 3 ** s2
            ok_sep += (s2 >= 2 * s + 1)                                  # Theorem S (iii)
            # linear windows disjoint
            ok_window += (2 * s + 1 < s2 + 1)
            r = j % 3 ** (s2 - s)
            # AR(ii): positions s+1..2s+1 are digits of the anchor 4^a2 and of c_s
            for i in range(0, s + 1):
                ok_ar2 += (oracle(K, s + 1 + i) == oracle(a2, s + 1 + i) == digit(4 ** a * r % 3 ** (s + 2) * ustar_mod(s + 2) % 3 ** (s + 2), i))
            # shared positions p >= s2+1 : both charts, both compared to the oracle
            P = s2 + 1 + N
            c = 4 ** a * j % 3 ** (P - s) * ustar_mod(P - s) % 3 ** (P - s)
            c2 = 4 ** a2 * j2 % 3 ** N * ustar_mod(N) % 3 ** N
            T = pi_mod(a, s, c, P - s)
            T2 = pi_mod(a2, s2, c2, N)
            for p in range(s2 + 1, P):
                ds, ds2, dor = digit(T, p - s - 1), digit(T2, p - s2 - 1), oracle(K, p)
                ok_shared += (ds == ds2 == dor); tot_shared += 1
            # negative control: chart (s2, a2, j2) of K against chart (s, a', j') of a DIFFERENT exponent K' = a' + 3^s j' with j' = j+1 (if still admissible)
            if 4 ** a < 3 ** (s + 1) and (j + 1) % 3 != 0:
                Kp = a + 3 ** s * (j + 1)
                cp = 4 ** a * (j + 1) % 3 ** (P - s) * ustar_mod(P - s) % 3 ** (P - s)
                Tp = pi_mod(a, s, cp, P - s)
                mis = sum(1 for p in range(s2 + 1, P) if digit(Tp, p - s - 1) != digit(T2, p - s2 - 1))
                neg_tot += 1; neg_mis += (mis > 0)
print("pairs checked: %d ; s' >= 2s+1: %d ; windows disjoint: %d" % (npairs, ok_sep, ok_window))
tot_ar2 = sum(1 for K, S in pairs for i in range(len(S)) for k in range(i + 1, len(S)) for _ in range(S[i] + 1))
print("AR(ii) anchor digits = linear-window digits: %d/%d positions" % (ok_ar2, tot_ar2))
print("shared positions (both charts and oracle agree): %d/%d" % (ok_shared, tot_shared))
print("negative control (small chart of a neighbouring exponent K+3^s against the big chart of K): %d pairs, disagreeing on >=1 shared position: %d"
      % (neg_tot, neg_mis))

# ---- 2. distribution of pairs (s, s') and the stronger separation s' >= floor(alpha 3^s)  (from Theorem S(ii): 4^(3^s) < 3^(s'+1))
from collections import Counter
cnt = Counter()
for K, S in pairs:
    for i in range(len(S)):
        for k in range(i + 1, len(S)):
            cnt[(S[i], S[k])] += 1
print("pairs (s, s') with K <= %d: %s" % (KMAX, sorted(cnt.items())))
alpha = 1.2618595071429143
ok = 0
for (s, s2) in cnt:
    ok += (s2 >= int(alpha * 3 ** s))
print("s' >= floor(alpha 3^s) for all observed pairs: %d/%d  (s=1 -> 3, s=2 -> 11, s=3 -> 34)" % (ok, len(cnt)))
