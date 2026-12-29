"""KB-02 TASK 4b: survivor extension (ALL survivors, p<=6), F0-power system (L0r case),
independent cross-checks, detailed power traces, and the charter-correction receipt
(a-digits of A are NOT the digits of 4^(3v+1) beyond column p)."""
from wm import digits3, first2, quiet, simulate, window_rows, death_column

def class_death_f(v, T0, Tcap, f):
    """smallest col with digit 2 in f*4^(3v) mod 3^(T+1); returns (deathcol, T)"""
    T = T0
    while T <= Tcap:
        M = 3 ** (T + 1)
        y = pow(4, 3 * v, M) * f % M
        dy = []
        for _ in range(T + 1):
            dy.append(y % 3)
            y //= 3
        dc = next((i for i, d in enumerate(dy) if d == 2), None)
        if dc is not None:
            return dc, T
        T += 1
    return None, Tcap

class_death = lambda v, T0, Tcap: class_death_f(v, T0, Tcap, 4)

# ---------- (1) re-derive Part B survivors + extend ALL of them ----------
print('[T4b.1] ALL survivors of the window system (through col 2p+2), extended to true death:')
MAXT = {}
for p in range(1, 7):
    per = 3 ** (2 * p + 1)
    Mex = 3 ** (2 * p + 3)
    P1, Pp1, Pw = 3 ** p, 3 ** (p + 1), 3 ** (p + 2)
    f2tab = [first2(r) for r in range(Pp1)]
    Adig, Bbase = {}, {}
    for n0 in range(P1):
        if n0 % 3 == 1:
            Adig[n0] = digits3(4 * n0 ** 3)
            Bbase[n0] = 4 * n0 * n0 % Pw
    x = 1
    survivors = []
    for v in range(per):
        if f2tab[x % Pp1] == p:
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
            assert outs == [ (4 * x * x * x % Mex) // 3 ** i % 3 for i in range(2 * p + 3)]
            if all(d != 2 for d in outs):
                survivors.append(v)
        x = x * 4 % Mex
    ext = [class_death(v, 2 * p + 3, max(3 * p + 40, 90)) for v in survivors]
    unresolved = [v for v, (d, T) in zip(survivors, ext) if d is None]
    ds = sorted(set(d for d, T in ext if d is not None))
    rel = sorted(set(d - 3 * p for d, T in ext if d is not None))
    print('   p=%d: %d window-survivor classes; ALL die by col %s (rel. to 3p: %s); unresolved: %d'
          % (p, len(survivors), ds[-1] if ds else None, rel, len(unresolved)))
    if unresolved:
        print('      UNRESOLVED v:', unresolved[:10])
    MAXT[p] = (len(survivors), ds[-1] if ds else None)

# ---------- (2) F0-power system (L0r-POWER primitive): f=1 machine on n = 4^v ----------
print('[T4b.2] F0-power system: n = 4^v, n^3 = 4^(3v); same machine with f=1:')
for p in range(1, 7):
    per = 3 ** (2 * p + 1)
    Mex = 3 ** (2 * p + 3)
    P1, Pp1, Pw = 3 ** p, 3 ** (p + 1), 3 ** (p + 2)
    f2tab = [first2(r) for r in range(Pp1)]
    Adig, Bbase = {}, {}
    for n0 in range(P1):
        if n0 % 3 == 1:
            Adig[n0] = digits3(n0 ** 3)
            Bbase[n0] = n0 * n0 % Pw
    x = 1
    nfirst = 0
    hist = {}
    survivors = []
    for v in range(per):
        if f2tab[x % Pp1] == p:
            nfirst += 1
            n0 = x % P1
            w = (x % 3 ** (2 * p + 2) - n0) // P1
            da, db = Adig[n0], digits3(Bbase[n0] * w % Pw)
            Cv = n0 * (w * w) % 9
            dc = [Cv % 3, Cv // 3 % 3]
            nd = max(0, 2 - p + 1)
            dd = digits3(w ** 3 % 3 ** (nd + 1)) if nd else []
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
            # direct: n^3 = 4^(3v) = x^3 mod Mex
            assert outs == [(x * x * x % Mex) // 3 ** i % 3 for i in range(2 * p + 3)]
            dc_ = next((i for i, d in enumerate(outs) if d == 2), None)
            if dc_ is None:
                hist['SURVIVE_2p+2'] = hist.get('SURVIVE_2p+2', 0) + 1
                survivors.append(v)
            else:
                key = ('prefix<=p' if dc_ <= p else 'seed=p+1' if dc_ == p + 1 else
                       'window[p+2,2p]' if dc_ <= 2 * p else 'boundary=2p+1' if dc_ == 2 * p + 1 else 'col 2p+2')
                hist[key] = hist.get(key, 0) + 1
        x = x * 4 % Mex
    if survivors:
        ext = [class_death_f(v, 2 * p + 3, max(3 * p + 40, 90), 1) for v in survivors]
        ds = sorted(set(d for d, T in ext if d is not None))
        print('      F0 survivors extended: all die by col %s' % (ds[-1] if ds else 'UNRESOLVED'))
    print('   p=%d: classes=%d with first2: %d ; deaths: %s ; window-survivors: %d'
          % (p, per, nfirst, dict(hist), len(survivors)))

# ---------- (3) detailed power traces ----------
print('[T4b.3] power traces (the machine on n = 4^v, f=4):')
for v in (2, 3, 5, 13):
    n = 4 ** v
    p = first2(n)
    sim = simulate(n, 4)
    dcol = death_column(sim)
    print('--- v=%d: p=first2(4^v)=%d, 4n^3 = 4^%d : %s'
          % (v, p, 3 * v + 1, 'QUIET (exceptional)' if dcol is None else 'dies at col %d' % dcol))
    da, db, dc_, dd = (digits3(sim[k]) for k in ('A', 'B', 'C', 'D'))
    top = min(3 * p + 2, dcol if dcol is not None else 3 * p + 2)
    for i in range(min(top + 1, len(sim['recs']))):
        r = sim['recs'][i]
        lab = {}
        lab['a'] = da[i] if i < len(da) else 0
        if i >= p + 1:
            j = i - (p + 1)
            lab['b%d' % j] = db[j] if j < len(db) else 0
        if i >= 2 * p + 1:
            j = i - (2 * p + 1)
            lab['c%d' % j] = dc_[j] if j < len(dc_) else 0
        if i >= 3 * p:
            j = i - 3 * p
            lab['d%d' % j] = dd[j] if j < len(dd) else 0
        mark = ('' if i < p + 1 else '  <== SEED' if i == p + 1 else '  <== window' if p + 2 <= i <= 2 * p else
                '  <== boundary' if i == 2 * p + 1 else '  <== D-seed' if i == 3 * p else '  <== beyond')
        dead = '  **DEATH**' if r['d'] == 2 else ''
        print('    col %2d: %s + k=%d = %2d -> d=%d k_out=%d%s%s'
              % (i, ' '.join('%s=%d' % kv for kv in lab.items()), r['kin'], r['t'], r['d'], r['kout'], mark, dead))
        if r['d'] == 2:
            break

# ---------- (4) charter-correction receipt ----------
print('[T4b.4] CORRECTION RECEIPT: digits of A = 4*n0^3 vs digits of 4^(3v+1), beyond col p:')
n = 4 ** 3
p = first2(n)
sim = simulate(n, 4)
da = digits3(sim['A'])
dout = digits3(sim['N'])
print('   v=3, p=%d: A-digits cols p+1..2p+1 = %s ; 4^(3v+1) digits same cols = %s  (DIFFER - the B-term intervenes)'
      % (p, da[p + 1:2 * p + 2], dout[p + 1:2 * p + 2]))
print('   digits cols 0..p: A %s == output %s (identical below the seed)' % (da[:p + 1], dout[:p + 1]))

# ---------- (5) independent cross-check: Part B (class level) vs Part C (direct v) ----------
print('[T4b.5] cross-check: window death of 4^(3v+1) for all v<=1e5 with p<=6, computed two ways:')
X, M40 = 4, 3 ** 40
agree = disagree = 0
for v in range(2, 100001):
    X = X * 4 % M40
    if v == 4:
        continue
    xx = X
    p = None
    for i in range(40):
        if xx % 3 == 2:
            p = i
            break
        xx //= 3
    if p is None or p > 6:
        continue
    # method 1: direct pow
    T = 2 * p + 2
    y = pow(4, 3 * v + 1, 3 ** (T + 1))
    d1 = None
    for i in range(T + 1):
        if y % 3 == 2:
            d1 = i
            break
        y //= 3
    # method 2: stream machine from residues of 4^v
    x = pow(4, v, 3 ** (2 * p + 3))
    n0 = x % 3 ** p
    w = (x % 3 ** (2 * p + 2) - n0) // 3 ** p
    da = digits3(4 * n0 ** 3)
    db = digits3(4 * n0 * n0 * w % 3 ** (p + 2))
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
    d2 = next((i for i, d in enumerate(outs) if d == 2), None)
    if d1 == d2:
        agree += 1
    else:
        disagree += 1
        print('    DISAGREE v=%d p=%d: direct=%s machine=%s' % (v, p, d1, d2))
print('   %d agree, %d disagree: %s' % (agree, disagree, 'PASS' if disagree == 0 else 'FAIL'))
