"""KB-02 TASK 4c: survivor lists + full per-column death histograms (F1 powers),
exceptional-v receipts, and the exact restrictiveness table for the report."""
from wm import digits3, first2, quiet

def deathcol_4pow(v, Tcap):
    T = 2
    while T <= Tcap:
        M = 3 ** (T + 1)
        y = pow(4, 3 * v + 1, M)
        dy = []
        for _ in range(T + 1):
            dy.append(y % 3)
            y //= 3
        d = next((i for i, x in enumerate(dy) if x == 2), None)
        if d is not None:
            return d
        T += 1
    return None

RES = {}
for p in range(1, 7):
    per = 3 ** (2 * p + 1)
    P1, Pp1, Pw = 3 ** p, 3 ** (p + 1), 3 ** (p + 2)
    f2tab = [first2(r) for r in range(Pp1)]
    Adig, Bbase = {}, {}
    for n0 in range(P1):
        if n0 % 3 == 1:
            Adig[n0] = digits3(4 * n0 ** 3)
            Bbase[n0] = 4 * n0 * n0 % Pw
    x = 1
    colhist = {}
    survivors = []
    nfirst = 0
    for v in range(per):
        if f2tab[x % Pp1] == p:
            nfirst += 1
            n0 = x % P1
            w = (x % 3 ** (2 * p + 2) - n0) // P1
            da, db = Adig[n0], digits3(Bbase[n0] * w % Pw)
            Cv = 4 * n0 * (w * w) % 9
            dc = [Cv % 3, Cv // 3 % 3]
            nd = max(0, 2 - p + 1)
            dd = digits3(4 * w ** 3 % 3 ** (nd + 1)) if nd else []
            outs, k = [], 0
            for i in range(2 * p + 3):
                t = da[i] if i < len(da) else 0
                if i >= p + 1:
                    j = i - (p + 1)
                    t += db[j] if j < len(db) else 0
                if i >= 2 * p + 1:
                    t += dc[i - (2 * p + 1)]
                if i >= 3 * p:
                    j = i - 3 * p
                    t += dd[j] if j < len(dd) else 0
                t += k
                outs.append(t % 3)
                k = t // 3
            d = next((i for i, x2 in enumerate(outs) if x2 == 2), None)
            if d is None:
                survivors.append(v)
            else:
                colhist[d] = colhist.get(d, 0) + 1
        x = x * 4 % Mex if (Mex := 3 ** (2 * p + 3)) else 1
    RES[p] = (per, nfirst, colhist, survivors)

print('[T4c] F1-power system, full per-column death histogram (class level, cols <= 2p+2):')
for p in range(1, 7):
    per, nfirst, colhist, survivors = RES[p]
    print('  p=%d: %d classes, %d with first2(4^v)=p:' % (p, per, nfirst))
    print('     deaths by column: %s' % dict(sorted(colhist.items())))
    if survivors:
        ext = [deathcol_4pow(v, max(3 * p + 40, 90)) for v in survivors]
        print('     %d window-survivors; extended death cols: %s (max %s)'
              % (len(survivors), sorted(set(ext)), max(e for e in ext if e is not None)))
        if p <= 4:
            print('     survivor list (v mod 3^(2p+1)): %s' % sorted(survivors))
    print('     cumulative killed by col 2p+1: %d/%d = %.2f%%'
          % (nfirst - len(survivors) - colhist.get(2 * p + 2, 0), nfirst,
             100.0 * (nfirst - len(survivors) - colhist.get(2 * p + 2, 0)) / nfirst))

with open('survivors_p123456.txt', 'w') as fh:
    for p in range(1, 7):
        per, nfirst, colhist, survivors = RES[p]
        fh.write('p=%d per=%d first2=%d deaths=%s survivors=%s\n'
                 % (p, per, nfirst, dict(sorted(colhist.items())), sorted(survivors)))
print('[T4c] survivor lists written to survivors_p123456.txt')

print('[T4c] exceptional v receipts:')
for v in (0, 1, 4):
    n = 4 ** v
    print('   v=%d: 4^v = %d quiet=%s ; 4^(3v+1) = 4^%d quiet=%s'
          % (v, n, quiet(n), 3 * v + 1, quiet(4 ** (3 * v + 1))))
assert quiet(4 ** 4) and not quiet(4 ** 13) and quiet(4 ** 1) and quiet(4 ** 0)
print('   => the only v with 4^(3v+1) quiet are v in {0,1} (3v+1 in {1,4}); v=4 dies by the ladder (4^13).')
