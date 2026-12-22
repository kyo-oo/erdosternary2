# K13 extension: w=13,14 with memory care
import numpy as np, gc
from math import log

PREC = 18; M3 = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M3) * inv(k2, M3) % M3
L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3; k += 1
ustar = L4 // 3
assert ustar % 2187 == 664

def clean_mask(w):
    m = 3**w; u = ustar % m
    a = np.arange(m, dtype=np.int64)
    t = (a * u) % m
    clean = np.ones(m, dtype=bool)
    for _ in range(w):
        clean &= (t % 3) <= 1
        t //= 3
    assert clean.sum() == 2**w
    del a, t; gc.collect()
    return clean

masks = {w: clean_mask(w) for w in range(1, 15)}

for w in (13, 14):
    A = masks[w]; T = []
    for i in range(w):
        L = 3**(w-i)
        rows = np.ascontiguousarray(A.reshape(3**(w-i), 3**i).T)
        uniq = np.unique(rows, axis=0)
        del rows; gc.collect()
        Mi = np.nonzero(masks[w-i])[0]
        Mset = set(Mi.tolist()); Msorted = np.sort(Mi)
        taus = set()
        for r in uniq:
            if not r.any(): continue
            rset = np.nonzero(r)[0]; rs = set(rset.tolist())
            tau = -1
            for x in Mset:
                cand = (int(rset[0]) - int(x)) % L
                if cand in taus: continue
                if ((Msorted + cand) % L).tolist() == sorted(rs) if False else \
                   set(((Msorted + cand) % L).tolist()) == rs:
                    tau = cand; break
            assert tau >= 0, ("translate FAIL", w, i)
            taus.add(tau)
        T.append(len(taus))
        print(f"  w={w} i={i}: T={T[-1]} (alive={2**i}, L={L})", flush=True)
    N = 2 + sum(T)
    cap = sum(min(2**i, 3**(w-i)) for i in range(w))
    print(f"w={w}: minDFA={N} T={T} cap={cap} lnN/w={log(N)/w:.4f} ratio_est={N/(2+sum(min(2**i,3**(w-1-i)) for i in range(w-1))):.4f}", flush=True)
