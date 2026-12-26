# KD-08 probe: reconcile F0-face death columns with KB-02 t4b (12/20/27/42)
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KD-08')
from kd08_lib import digits3, dpow, quiet

def death_col(v, e, cap):
    for p in range(cap + 1):
        if dpow(p, 3 * v + e) == 2: return p
    return None

def f2(v, cap):
    for p in range(cap):
        if dpow(p, v) == 2: return p
    return None

for e, ps in ((0, (2, 3, 4, 5)),):
    for p in ps:
        M = 3 ** (2 * p + 1)
        cols = []
        for v in range(M):
            if f2(v, p + 3) == p:            # true first2 = p (search cap p+3: returns None if quiet deeper)
                c = death_col(v, e, 90)
                cols.append(c)
        surv = [c for c in cols if c is None]
        mx = max((c for c in cols if c is not None), default=None)
        hist = {}
        for c in cols: hist[c] = hist.get(c, 0) + 1
        print('F0 face, first2(4^v)=%d: %d classes, max death col %s, unresolved %d, hist %s'
              % (p, len(cols), mx, len(surv), dict(sorted(hist.items()))))

# second method on a few sample classes (big-int direct)
import random
random.seed(7)
for p in (3, 4, 5):
    M = 3 ** (2 * p + 1)
    samples = [v for v in range(M) if f2(v, p + 3) == p][:400]
    mism = 0
    for v in samples:
        X = 4 ** (3 * v)                     # full integer
        ds = digits3(X)
        f = next((i for i, d in enumerate(ds) if d == 2), None)
        g = death_col(v, 0, 90)
        if f != g: mism += 1
    print('p=%d big-int vs modular death-col agreement on %d classes: mismatches %d' % (p, len(samples), mism))
