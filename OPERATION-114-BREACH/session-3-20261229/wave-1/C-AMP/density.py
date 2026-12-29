#!/usr/bin/env python3
"""Rigorous density of the socket-killed set.
For each S, the indicator  KS(K) := exists admissible s<=S with D(4^a j) <= s
is periodic in K with period 3^(2S+1) (it depends on K mod 3^(2s+1) for s<=S).
delta_S := density of {K : KS(K)} (exact average over one period).
delta_S <= delta <= delta_S + sum_{s>S} (a_max(s)+1)/3^s   (union bound on admissibility of s>S).
So the socket-killed set has a natural density delta, bracketed by these."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
import core

S = int(sys.argv[1]) if len(sys.argv) > 1 else 6
PER = 3 ** (2 * S + 1)
killed = np.zeros(PER, dtype=bool)
nadm = np.zeros(S + 1, dtype=np.int64)
for s in range(1, S + 1):
    m = 3 ** (2 * s + 1)
    k = np.arange(m, dtype=np.int64)
    p3 = 3 ** s
    a = k % p3
    j = k // p3
    dig = (k // p3) % 3                      # digit_s(K) = (j) mod 3
    amax = core.amax_of_s(s)
    adm = (dig != 0) & (a <= amax)
    nadm[s] = adm.sum()
    # c = 4^a * j * u* mod 3^(s+1): use small modulus
    mod = 3 ** (s + 1)
    c = (np.int64(4) ** a.astype(np.int64) % mod) * (j % mod) % mod * np.int64(core.U % mod) % mod
    q = np.array([core.TAB[v] == core.LIMB for v in range(mod)], dtype=bool)  # digits in {0,1} mod 3^(s+1)
    ks = adm & ~q[c]
    # expand to period PER
    reps = PER // m
    big = np.tile(ks, reps)
    killed |= big
    print(f"s={s}: admissible residue fraction {adm.sum()/m:.5f}  killed-via-s fraction {ks.sum()/m:.5f}", flush=True)
delta_S = killed.sum() / PER
tail = sum((core.amax_of_s(s) + 1) / 3 ** s for s in range(S + 1, 60))
print(f"S={S}: delta_S = {killed.sum()}/{PER} = {delta_S:.6f}")
print(f"tail bound sum_(s>{S}) (a_max(s)+1)/3^s = {tail:.6f}")
print(f"PROVED: density of socket-killed exponents lies in [{delta_S:.6f}, {delta_S+tail:.6f}]")
# no-decomposition density (exact): K = 2 mod 3, K mod 9 in {5,8}, and K not = 5 mod 3^s (s>=6), 8 mod 3^s (s>=10), 11 mod 3^s(s>=14),...
# verified by brute force on residues mod 3^15 as a check
nod = 0
m15 = 3 ** 15
k = np.arange(m15, dtype=np.int64)
nd = (k % 3 == 2) & np.isin(k % 9, [5, 8])
for a0 in range(2, 40, 3):
    smin = next(s for s in range(1, 40) if core.amax_of_s(s) >= a0)
    if smin + 1 > 15:
        break
    for s in range(smin, 15):
        nd &= ~((k % 3 ** s == a0) & ((k // 3 ** s) % 3 != 0))
print(f"no-decomposition density (residues mod 3^15): {nd.sum()/m15:.6f}   formula 2/9-1/3^6-1/3^10-1/3^14 = {2/9-1/3**6-1/3**10-1/3**14:.6f}")
