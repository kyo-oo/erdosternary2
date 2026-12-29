"""E02 Task 2: corrected-witness search.  Every candidate is evaluated exactly (integers mod 3^N / exact big ints)."""
import sys, csv, random
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/E02")
from e02_engine import *

SEAT = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/E02"
N, SMAX = 20, 12
U = ustar_mod(N)
random.seed(20261229)
Ks = list(range(5, 305)) + sorted(random.sample(range(5, 10 ** 5 + 1), 300))
quietK = [0, 1, 4]
out = []

def flat(v, s):
    return v3(v) if v3(v) is not None else N   # v_3(F_s)/... capped at N

# ---------- (0) flatness of W_s on the quiet cores to s = 40 ----------
print("== (0) W_s on quiet cores, s = 1..40 via c(s) mod 3^20 ==")
for K in quietK:
    sig, u = three_free(K)
    p = [W_val_mod(u, s, N) for s in range(1, 41)]
    print("K=%d u=%d: s=1..12 %s | s=13..40 all equal to %s: %s" % (K, u, p[:12], p[11], len(set(p[11:])) == 1))
    out.append(["W_flat", K] + p)

# ---------- (i-literal) replace (6A(u)-27) by the exact head value 6*(7u) - 27 ----------
print("\n== (i-literal) W'_s(u) = 2u(4^(3^s)-1) - (42u-27) 3^s   [A(u) := exact 7u] ==")
def pat_lit(u):   # v_3(W'_s)-s = v_3(6u c(s) - 42u + 27)
    return [flat((6 * u * c_mod(s, N) - 42 * u + 27) % 3 ** N, s) for s in range(1, SMAX + 1)]
pq = {K: pat_lit(three_free(K)[1]) for K in quietK}
for K in quietK: print("K=%d: %s" % (K, pq[K]))
hl = [pat_lit(three_free(K)[1]) for K in Ks]
print("loud cores: histogram of value at s=12:", dict(sorted({v: sum(h[-1] == v for h in hl) for v in set(h[-1] for h in hl)}.items())))
print("loud cores whose full pattern equals K=1's: %d / %d ; equals K=4's: %d / %d" % (
    sum(h == pq[1] for h in hl), len(Ks), sum(h == pq[4] for h in hl), len(Ks)))

# ---------- (i-depth-N) exact head of the core stream: W^(N)_s(u) = 3^(s+1)(2u c(s) - 2 A_N(u) - 3^N) ----------
print("\n== (i-depth-N) W^(N)_s(u) = 3^(s+1)(2u c(s) - 2(u u* mod 3^N) - 3^N); eventual v_3 - s = 1 + rho_N(u) ==")
for Nn in (2, 3, 4, 5, 6):
    def patN(u):
        head = (u * U) % 3 ** Nn
        return [flat((2 * u * c_mod(s, N) - 2 * head - 3 ** Nn) % 3 ** N, s) + 1 for s in range(1, SMAX + 1)]
    q = {K: patN(three_free(K)[1]) for K in quietK}
    loud = [patN(three_free(K)[1])[-1] for K in Ks]
    hist = dict(sorted({v: sum(l == v for l in loud) for v in set(loud)}.items()))
    print("N=%d: K=0 %s | K=1 %s | K=4 %s | loud s=12 histogram %s | automatic floor N+1=%d for all: %s" % (
        Nn, q[0][-3:], q[1][-3:], q[4][-3:], hist, Nn + 1, min(loud) >= Nn + 1 and min(q[0][-1], q[1][-1], q[4][-1]) >= Nn + 1))

# ---------- (ii) W_s at u = j*u* for the chart core j ----------
print("\n== (ii) W_s(j u*) for the chart core j of K (largest admissible scale) ==")
def pat_j(j):
    u = (j * U) % 3 ** N
    Aj = (7 * u) % 9
    return [flat((6 * u * c_mod(s, N) + 27 - 6 * Aj) % 3 ** N, s) for s in range(1, SMAX + 1)]
cj = {K: chart(K) for K in quietK + Ks}
for K in quietK:
    a, s, j = cj[K]
    print("K=%d chart (a,s,j)=(%d,%d,%d): %s" % (K, a, s, j, pat_j(j)))
same = [K for K in Ks if cj[K][2] == 1]
print("loud K in sample with chart core j = 1 (same value as K=1,4): %d, e.g. %s" % (len(same), same[:6]))
vals = [pat_j(cj[K][2])[-1] for K in Ks]
print("loud cores, value at s=12 histogram:", dict(sorted({v: sum(x == v for x in vals) for v in set(vals)}.items())))
print("2 j^2 u*^2 - 2A(ju*) + 9 == 0 mod 3^20 for some sampled j: %s" % any(
    (2 * ((j * U) % 3 ** N) * U - 2 * ((7 * ((j * U) % 3 ** N)) % 9) + 9) % 3 ** N == 0 for j in set(cj[K][2] for K in Ks)))

# ---------- (iv) exponential series: what quietness forces on 4^a (4^(3^s j)-1)/3^(s+1) ----------
print("\n== (iv) T_K := 4^a (4^(3^s j) - 1)/3^(s+1) mod 3^(s+1), chart (a,s,j); Cantor-below-(s+1) <=> 4^K quiet below 2s+2 ==")
def T_of(K):
    """T_K = 4^a (4^(3^s j)-1)/3^(s+1) mod 3^(s+1) for the chart of K, and the raw quotient (4^(3^s j)-1)/3^(s+1) mod 3^(s+1)."""
    a, s, j = cj[K]
    m = 3 ** (2 * s + 2)
    q = ((pow(4, 3 ** s * j, m) - 1) % m) // 3 ** (s + 1)
    return (4 ** a * q) % 3 ** (s + 1), q % 3 ** (s + 1), s + 1

def isCantor(x, n):
    return all(d in (0, 1) for d in digits_low(x, n))

agree = cantor = head_loud = sock_kill = pass_all = 0
for K in quietK + Ks:
    T, q, n = T_of(K)
    isC = isCantor(T, n)
    rows = digits_low(pow(4, K, 3 ** (2 * n)), 2 * n)[n:2 * n]      # positions s+1..2s+1
    agree += (isC == all(d in (0, 1) for d in rows))
    if K >= 5:
        hq = first2(cj[K][0], n) is None
        head_loud += (not hq); sock_kill += (hq and not isC); pass_all += (hq and isC); cantor += isC
print("equivalence Cantor(T_K) <=> positions s+1..2s+1 of 4^K in {0,1} (Theorem I): %d / %d" % (agree, len(quietK + Ks)))
print("T_K Cantor for K = 0, 1, 4: %s ; loud sample: head 4^a loud below s+1: %d, head quiet but socket kills: %d, head quiet and socket passes: %d" % (
    [isCantor(T_of(K)[0], T_of(K)[2]) for K in quietK], head_loud, sock_kill, pass_all))
print("quiet cores' charts and T_K:", [(K, cj[K], digits_low(T_of(K)[0], T_of(K)[2])) for K in quietK])
print("sample loud charts: s values histogram:", dict(sorted({cj[K][1]: sum(cj[L][1] == cj[K][1] for L in Ks) for K in Ks}.items())))
print("raw quotient (4^(3^s j)-1)/3^(s+1) == j u* mod 3^(s+1) on all charts: %s" % all(
    (T_of(K)[1] - cj[K][2] * U) % 3 ** T_of(K)[2] == 0 for K in quietK + Ks))
