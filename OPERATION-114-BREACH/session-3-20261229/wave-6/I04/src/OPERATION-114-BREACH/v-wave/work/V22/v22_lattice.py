# v22_lattice.py — Seat V22: pinned-lattice structure, joint census, anchor correlation.
import sys, time
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V21')
from v21_core import *
from collections import Counter

t0 = time.time()

print("=== L1. NESTED PINNING (perturbation tests) ===")
# Claim: for v with first2(4^v)=p, the anchor digits of the face 4^(3v+eps) satisfy:
#  d_(p+1)(A)   (anchor-1 ground)  is a function of v mod 3^(p-1)   [q-level]
#  column 2p+1 landscape           is a function of v mod 3^(2p+1)
#  columns 3p, 3p+1 landscape      is a function of v mod 3^(3p+1)
# Test: perturb v by k*3^s; digit must be unchanged whenever s >= claimed pinning depth.
def anchor_digits(v, eps):
    X = 4 ** v
    s = m2_split(X, eps, check=False)
    p = s['p']
    dA = digits3(s['A']); dB = digits3(s['B']); dC = digits3(s['C']); dD = digits3(s['D'])
    return p, (dA[p+1] if p+1 < len(dA) else 0), \
           (dA[2*p+1] if 2*p+1 < len(dA) else 0) + (dB[p] if p < len(dB) else 0) + 1, \
           (dB[2*p-1] if 2*p-1 < len(dB) else 0) + (dC[p-1] if p-1 < len(dC) else 0) + 2, \
           (dB[2*p] if 2*p < len(dB) else 0) + (dC[p] if p < len(dC) else 0) + dD[0] + dD[1]

bad = 0; tested = 0
for eps in (0, 1):
    for v0 in range(5, 120):
        p0 = first2(4 ** v0)
        if p0 < 2: continue
        base = anchor_digits(v0, eps)
        for s in range(0, 3 * p0 + 2):
            for k in (1, 2):
                v1 = v0 + k * 3 ** s
                if first2(4 ** v1) != p0: continue
                a1 = anchor_digits(v1, eps)
                tested += 1
                # anchor-1 ground pinned by v mod 3^(p-1):
                if s >= p0 - 1 and a1[1] != base[1]: bad += 1; print("A1 pin fail", v0, s, eps)
                # full anchor tuple pinned by v mod 3^(3p+1):
                if s >= 3 * p0 + 1 and a1 != base: bad += 1; print("full pin fail", v0, s, eps)
print(f"pinning perturbation tests={tested} violations={bad} (expect 0)")

print("=== L2. JOINT CENSUS: exhaustive over v mod 3^(3p+2), first2(4^v)=p, p<=4 ===")
# For each p: all classes with first2=p; face death column (or survive past 3p+2) per eps.
for p in (1, 2, 3, 4):
    T = 3 * p + 2
    M = 3 ** (T + 1)   # need face digit T
    for eps in (0, 1):
        # seed classes: v in [0,3^p) with first2(4^v)=p
        seeds = [v for v in range(3 ** p) if first2(pow(4, v, 3 ** (p + 2)) if v else 1) == p
                 or (lambda X: X >= 3**(p+1) and first2(X) == p)(4 ** v)]
        # simpler + exact: first2(4^v) computed on full residue mod 3^(p+1) is not enough; use exact for seeds
        seeds = [v for v in range(3 ** p) if first2(4 ** v) == p]
        deaths = Counter(); surv = 0; total = 0
        # iterate all lifts: v = s + r*3^p, r in [0, 3^(T-p))
        R = 3 ** (T - p)
        m3 = 3 ** (T + 1)
        for sv in seeds:
            base = pow(4, 3 * sv + eps, m3)          # 4^(3v+eps) mod 3^(T+1) for v = sv mod 3^T... need per-lift
            step = pow(4, 3 * 3 ** p, m3)             # 4^(3*3^p) mod 3^(T+1)
            cur = base
            for r in range(R):
                # digits of cur give face digits 0..T
                x = cur; ok_depth = 0
                for j in range(T + 1):
                    if x % 3 == 2:
                        break
                    x //= 3
                    ok_depth += 1
                total += 1
                if ok_depth >= T + 1:
                    surv += 1
                    deaths['surv'] += 1
                else:
                    deaths[ok_depth] += 1
                cur = cur * step % m3
        prof = [deaths[j] for j in range(T + 1)]
        pred_surv = len(seeds) * R
        print(f"p={p} eps={eps}: seeds={len(seeds)} lifts={R} total={total} survivors@depth{T}={surv} "
              f"({surv/total:.5f})")
        print(f"   death-column profile 0..{T}: {prof}")
        # tree prediction if independent: survivors ~ total * prod over digit levels... report raw.
print(f"[{time.time()-t0:.1f}s]")

print("=== L3. KB-05 survivor certificate check: witness a=1063003 ===")
a = 1063003
for eps in (0, 1):
    m38 = 3 ** 39
    val = pow(4, 3 * a + eps, m38)
    depth = 0
    x = val
    while x % 3 != 2 and depth < 38:
        x //= 3; depth += 1
    print(f"eps={eps}: v={a}: face quiet to depth {depth} (needs >= 37 for KB-05 cert)")
    # survivor multiplicity from this seed: count lifts mod 3^t staying quiet, t up to 14
    for t in (10, 12, 14):
        m = 3 ** (t + 2)
        cnt = 0
        # v = a + r*3^? -- count classes v mod 3^t with v = a mod 3^s for the seed scale... direct: lifts of a mod 3^t
        # KB-05: G(12)=128 from witness; count quiet-to-depth-t+1 lifts of a at scale mod 3^t:
        step = pow(4, 3 * 3 ** 7, 3 ** (t + 2))  # lifts of a mod 3^7 -> mod 3^t? use direct enumeration below
        # direct: enumerate v in a + r*3^7, r < 3^(t-7)
        if t <= 12:
            R = 3 ** (t - 7)
            m = 3 ** (t + 2)
            b = pow(4, 3 * a + eps, m)
            st = pow(4, 3 * 3 ** 7, m)
            cur = b; c2 = 0
            for r in range(R):
                x = cur; dd = 0
                while x % 3 != 2 and dd < t + 1:
                    x //= 3; dd += 1
                if dd >= t + 1: c2 += 1
                cur = cur * st % m
            print(f"   lifts of a mod 3^7 -> mod 3^{t}: quiet-to-depth-{t+1} count = {c2} (G({t-7}) in KB-05 scale?)")
print(f"[{time.time()-t0:.1f}s]")
