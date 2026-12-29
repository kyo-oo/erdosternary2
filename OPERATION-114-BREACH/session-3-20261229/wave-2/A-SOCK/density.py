#!/usr/bin/env python3
"""Task 4: exact natural densities of the order-r killed sets (brackets), via the structure theorem
   silent_r = {K : first2(K) >= N_r(s_max(K)), s_max(K) >= 1}.
For fixed N: {K : first2(K) >= N} = {K mod 3^(N-1) in Q_N}, Q_N := {L : 4^L has no digit 2 below N}, |Q_N| = 2^(N-1)
(K -> 4^K mod 3^N is a bijection of Z/3^(N-1) onto the residues = 1 mod 3).
Conditioning on L = K mod 3^(N-1), N = N_r(S):  admissibility of s <= N-2 depends on L only;
for s >= N-1 it needs the high digits eps_{N-1}..eps_{s-1} = 0, eps_s != 0 and L <= A(s), i.e.
s = t (position of the first nonzero high digit) with L <= A(t).  Hence
   dens(s_max = S, first2 >= N_r(S)) = 3^-(N-1) * sum_{L in Q_N} [s_low(L) = S] * (1 - beta(L, N)),
   beta(L, N) = sum_{t >= N-1, A(t) >= L} 2*3^-(t-N+2) = 3^-(t0-N+1),  t0 = min{t >= N-1 : A(t) >= L}.
Terms with S > S* are bounded by dens(first2 >= N_r(S*+1)) = (2/3)^(N_r(S*+1)-1).
Usage: python3 -I density.py NQ   (NQ = 22: Q_N generated up to position NQ, 2^(NQ-1) = 2M elements)"""
import sys, os, time
from fractions import Fraction
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core as c

NQ = int(sys.argv[1]) if len(sys.argv) > 1 else 22
t0 = time.time()
# ---- generate Q_NQ recursively.  L < 3^m quiet (4^L has no digit 2 below m+1); children L + eps 3^m are quiet
#      iff digit m+1 of 4^L * 4^(eps 3^m) mod 3^(m+2) is not 2, which needs 4^L mod 3^(m+2) (one pow per state).
states = [0]
for m in range(0, NQ - 1):
    g = pow(4, 3 ** m, 3 ** (m + 3))
    M3 = 3 ** (m + 3)
    new = []
    p3m = 3 ** m
    for L in states:
        yy = pow(4, L, M3)
        for eps in range(3):
            if eps > 0:
                yy = yy * g % M3
            if (yy // 3 ** (m + 1)) % 3 != 2:
                new.append(L + eps * p3m)
    states = new
    assert len(states) == 2 ** (m + 1), (m, len(states))
print(f'Q_{NQ} generated: {len(states)} elements (2^{NQ - 1} = {2 ** (NQ - 1)}), {time.time() - t0:.1f}s', flush=True)
# spot check against the oracle (all elements)
for L in states:
    assert 2 not in c.oracle_digits(L, NQ)
print(f'spot check all {len(states)} elements against oracle: OK  {time.time() - t0:.1f}s', flush=True)

# ---- beta: for L >= 60, A(t) >= L needs t > L >= 60 (A(t) < t for t >= 2), so beta <= 3^-(61-NQ) ~ 0
def t0min(L, N):
    t = N - 1
    while c.AMAX[t] < L:
        t += 1
    return t

# ---- per-L data: adm[s] for s <= NQ-2
A = c.AMAX
hist = {}       # (N, S) -> Fraction sum of (1-beta)
adm_all = {}
nd_low = 0
for L in states:
    adm = []
    for s in range(1, NQ - 1):
        a = L % 3 ** s
        adm.append(a <= A[s] and (L // 3 ** s) % 3 != 0)
    for N in range(4, NQ + 1):
        # s_low(L mod 3^(N-1)) = max{ s <= N-2 : adm[s-1] }
        S = 0
        for s in range(N - 2, 0, -1):
            if adm[s - 1]:
                S = s
                break
        if S == 0:
            continue
        Lm = L % 3 ** (N - 1)
        b = Fraction(0) if Lm >= 60 else Fraction(1, 3 ** (t0min(Lm, N) - N + 1))
        key = (N, S)
        hist[key] = hist.get(key, Fraction(0)) + (1 - b)
print(f'per-L pass done {time.time() - t0:.1f}s', flush=True)

# ---- ND density: K mod 3^13 with no admissible s <= 12
Sbig = 12
cnt = 0
for K in range(3 ** (Sbig + 1)):
    if not any((K % 3 ** s <= A[s]) and ((K // 3 ** s) % 3 != 0) for s in range(1, Sbig + 1)):
        cnt += 1
nd_hi = Fraction(cnt, 3 ** (Sbig + 1))          # K mod 3^13 with no admissible s <= 12: a SUPERSET of ND
tail_nd = sum(Fraction(2 * (A[s] + 1), 3 ** (s + 1)) for s in range(Sbig + 1, 30))
print(f'ND density in [{float(nd_hi - tail_nd):.7f}, {float(nd_hi):.7f}]  (count {cnt} / 3^{Sbig + 1})')

print('\norder-r killed-set density delta_r = 1 - ND - dens(silent_r);  silent_r bracketed, tail = (2/3)^(N_r(S*+1)-1)')
res = {}
for r in (1, 2, 3, 4, 5, 6, 10):
    tot = Fraction(0)
    Sstar = 0
    while True:
        S = Sstar + 1
        N = c.Nval(r, S)
        if N > NQ:
            break
        if (N, S) in hist:
            # each L' in Q_N has 2^(NQ-N) lifts in Q_NQ, so sum_{L' in Q_N} f = hist / 2^(NQ-N)
            tot += hist[(N, S)] / Fraction(2 ** (NQ - N) * 3 ** (N - 1))
        Sstar = S
    tail = Fraction(2, 3) ** (c.Nval(r, Sstar + 1) - 1)
    sil_lo = tot
    sil_hi = tot + tail
    d_lo = 1 - nd_hi - sil_hi                 # ND <= nd_hi, silent <= sil_hi
    d_hi = 1 - (nd_hi - tail_nd) - sil_lo     # ND >= nd_hi - tail_nd, silent >= sil_lo
    res[r] = (float(d_lo), float(d_hi))
    print(f'  r={r:>2}: S*={Sstar:>2}  dens(silent_r) in [{float(sil_lo):.6f}, {float(sil_hi):.6f}]   delta_r in [{float(d_lo):.6f}, {float(d_hi):.6f}]   simple upper bound on silent: (2/3)^(N_r(1)-1) = {float(Fraction(2, 3) ** (c.Nval(r, 1) - 1)):.6f}')
print(f'total {time.time() - t0:.1f}s')
