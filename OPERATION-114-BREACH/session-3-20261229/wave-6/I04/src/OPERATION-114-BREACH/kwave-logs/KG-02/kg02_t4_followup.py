#!/usr/bin/env python3
# KG-02 follow-up: (a) exact geometric first2 law from N_t=2^t (closed form), (b) per-face
# window maxima, (c) face-face correlation => effective sample size for the extreme-value model.
import time
LOG = open('/home/z/breach-reports/K-work/KG-02/kg02_t4_followup.log', 'w', buffering=1)
def P(*a):
    s = ' '.join(str(x) for x in a)
    print(s); LOG.write(s + '\n')
t0 = time.time()

P("=== KG-02 follow-ups ===")
# (a) exact first2 distribution over uniform face classes: derived from N_t = 2^t.
#    over m in [0,3^T): #{qd >= j} = 3^(T-j+2)*2^(j-2); hist[j] = 3^(T-j+1)*2^(j-2) (2<=j<=T+1);
#    i.e. P(first2 = j | face class) = (1/3)(2/3)^(j-2) EXACTLY (geometric), and
#    P(first2 >= j) = (2/3)^(j-2).
T = 13
for sigma in (0, 1):
    MOD = 3**(T+2); K = T+2
    x = pow(4, sigma, MOD)
    hist = [0]*(K+2)
    for m in range(3**T):
        y = x; p = 0
        while p < K:
            y, d = divmod(y, 3)
            if d == 2: break
            p += 1
        hist[p] += 1
        x = x*64 % MOD
    for j in range(2, T+2):
        assert hist[j] == 3**(T-j+1)*2**(j-2), (sigma, j, hist[j])
    assert hist[T+2] == 2**T
    P(f"sigma={sigma}: EXACT geometric law verified by full enumeration (T={T}, {3**T} classes): "
      f"hist[j] = 3^(T-j+1)*2^(j-2), j=2..{T+1}; quiet count = 2^T. "
      f"=> P(first2=j|face class) = (1/3)(2/3)^(j-2) EXACTLY (not a heuristic).")

# (b)+(c) window scan with per-face + joint bookkeeping
MOD = 3**71; CAP = 70
def scan(mlo, mhi):
    out = {}
    for sigma in (0, 1):
        x = pow(4, 3*mlo + sigma, MOD)
        for m in range(mlo, mhi):
            y = x; p = 0
            while p <= CAP:
                y, d = divmod(y, 3)
                if d == 2: break
                p += 1
            out[(m, sigma)] = p if p <= CAP else None
            x = x*64 % MOD
    return out
qs = scan(100000, 150000)
P(f"\nwindow [100000,150000): {len(qs)} faces")
for sigma in (0, 1):
    vals = [qs[(m,sigma)] for m in range(100000,150000) if qs[(m,sigma)] is not None]
    P(f"  sigma={sigma}: window max first2 = {max(vals)} at m = "
      f"{[m for m in range(100000,150000) if qs[(m,sigma)]==max(vals)]}")
# joint survival: both faces of the SAME m deep
for j in (12, 16, 20):
    both = sum(1 for m in range(100000,150000)
               if qs[(m,0)] is not None and qs[(m,1)] is not None
               and qs[(m,0)] >= j and qs[(m,1)] >= j)
    s0 = sum(1 for m in range(100000,150000) if qs[(m,0)] is not None and qs[(m,0)] >= j)
    s1 = sum(1 for m in range(100000,150000) if qs[(m,1)] is not None and qs[(m,1)] >= j)
    indep = s0*s1/50000
    P(f"  j={j}: #both faces >= j = {both}  (independence prediction {indep:.1f}; "
      f"sigma0 {s0}, sigma1 {s1})")
P("  => if both-faces counts >> independence, the two face streams are positively correlated and the")
P("     effective sample size M_eff < 2*50000; the extreme-value model must use M_eff accordingly.")

# effective-M likelihood for the observed window max 29 (pool 1e5 faces):
from math import exp, log
def pmax_le(M, j):   # P(max <= j-1) over M faces
    p = (2.0/3.0)**(j-1-2)   # P(q >= j)... careful: P(max<=j-1) = (1-P(q>=j))^M
    return (1-p)**M if p < 1 else 0.0
for M in (5*10**4, 10**5, 2*10**5):
    P(f"  P(window max <= 29 | M_eff={M}) = {pmax_le(M,30)*100:.1f}%   "
      f"P(max >= 36 | M_eff={M}) = {(1-pmax_le(M,36))*100:.1f}%")
P(f"total {time.time()-t0:.1f}s")
