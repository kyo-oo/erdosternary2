"""KB-02 TASK 4: PRIMITIVE-EXCLUSION WEAPON — the window system on n = 4^v.

For n = 4^v with first2(4^v) = p, the window machine becomes a constraint system
on the cycle class of 4^v (periodic in v: ord(4 mod 3^t) = 3^(t-1)):
  (P0) first2(4^v) = p            [v mod 3^p]
  (P1) 4^(3v+1) quiet in cols 0..p [v mod 3^p]      (n0 = 4^v mod 3^p: 4n0^3 prefix-quiet)
  (P2) seed col p+1: a_{p+1} in {1,2}, carry 1 into p+2
  (P3) window [p+2, 2p]: two-stream automaton on u = a_i + b_{i-p-1}
  (P4) boundary 2p+1: +1 (C-seed) joins
  (P5) col 2p+2: +b_{p+1}, +c_1 (and +d for p<=2)
Everything through col 2p+2 depends only on v mod 3^(2p+1) (full period).
Enumerate ALL v mod 3^(2p+1) for p <= 6: is the survivor set EMPTY?
"""
import sys
from wm import digits3, first2, quiet, simulate, death_column, window_rows, v3

# ---------- Part A: cycle law ----------
okA = ordok = 0
for t in range(2, 17):
    M = 3 ** t
    for v in (0, 1, 2, 3, 5, 7, 11, 100, 1234, 3 ** (t - 1) - 1):
        assert pow(4, v + 3 ** (t - 1), M) == pow(4, v, M)
        okA += 1
    assert pow(4, 3 ** (t - 1), M) == 1
    ordok += 1
    if t >= 3:
        assert pow(4, 3 ** (t - 2), M) != 1
print('[T4.A] cycle law: pow(4, v + 3^(t-1), 3^t) == pow(4, v, 3^t), %d checks; '
      'ord(4 mod 3^t) = 3^(t-1) exactly (%d moduli, t=2..16): PASS' % (okA, ordok))

# ---------- Part B: full enumeration, p = 1..6 ----------
print('[T4.B] enumeration of ALL v mod 3^(2p+1) with first2(4^v) = p; death column of 4^(3v+1):')
SUMMARY = {}
for p in range(1, 7):
    per = 3 ** (2 * p + 1)
    Mex = 3 ** (2 * p + 3)          # digits of 4^v available up to col 2p+2
    P1, Pp1 = 3 ** p, 3 ** (p + 1)
    Pw = 3 ** (p + 2)              # w modulus (w = (x - n0)/3^p mod 3^(p+2))
    f2tab = [first2(r) for r in range(Pp1)]
    # precompute per-n0 tables
    Adig, Bbase = {}, {}
    for n0 in range(P1):          # n0 = 1 mod 3 (4^v = 1 mod 3)
        if n0 % 3 != 1:
            continue
        Adig[n0] = digits3(4 * n0 ** 3)
        Bbase[n0] = 4 * n0 * n0 % Pw
    x = 1
    nfirst = 0
    hist = {}
    awin_allzero = uwin_allzero = 0
    survivors = []
    pat_samples = []
    for v in range(per):
        if f2tab[x % Pp1] == p:      # x = 4^v mod Mex
            nfirst += 1
            n0 = x % P1
            w = (x % (3 ** (2 * p + 2)) - n0) // P1   # w mod 3^(p+2)
            da = Adig[n0]
            db = digits3(Bbase[n0] * w % Pw)
            Cv = 4 * n0 * (w * w) % 9                  # C mod 9 (c0, c1)
            dc = [Cv % 3, Cv // 3 % 3]
            nd = max(0, 2 - p + 1)                     # D digits needed (p<=2 only)
            dd = digits3(4 * w ** 3 % 3 ** (nd + 1)) if nd else []
            # simulate cols 0..2p+2
            outs = []
            k = 0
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
            # direct second method
            y = 4 * x * x * x % Mex
            dy = []
            yy = y
            for _ in range(2 * p + 3):
                dy.append(yy % 3)
                yy //= 3
            assert dy == outs, ('MISMATCH', p, v)
            dc_ = next((i for i, d in enumerate(outs) if d == 2), None)
            if dc_ is None:
                hist['SURVIVE_2p+2'] = hist.get('SURVIVE_2p+2', 0) + 1
                survivors.append(v)
            else:
                key = ('prefix<=p' if dc_ <= p else 'seed=p+1' if dc_ == p + 1 else
                       'window[p+2,2p]' if dc_ <= 2 * p else 'boundary=2p+1' if dc_ == 2 * p + 1 else 'col 2p+2')
                hist[key] = hist.get(key, 0) + 1
            awin = [da[i] if i < len(da) else 0 for i in range(p + 2, 2 * p + 1)]
            bwin = [db[j] if j < len(db) else 0 for j in range(1, p)]
            uwin = [a + b for a, b in zip(awin, bwin)]
            if all(a == 0 for a in awin):
                awin_allzero += 1
            if all(u == 0 for u in uwin):
                uwin_allzero += 1
            if len(pat_samples) < 3:
                pat_samples.append((v, awin, bwin, uwin, dc_))
        x = x * 4 % Mex
    print('  p=%d: v-classes=%d, first2(4^v)=p: %d  deaths: %s' %
          (p, per, nfirst, dict(hist)))
    print('       A-window all-zero: %d/%d ; input u-window all-zero: %d/%d' %
          (awin_allzero, nfirst, uwin_allzero, nfirst))
    for (v, aw, bw, uw, dc_) in pat_samples:
        print('       sample v=%d: a-win=%s b-win=%s u=%s deathcol=%s' % (v, aw, bw, uw, dc_))
    SUMMARY[p] = (per, nfirst, hist, survivors)

# survivors: extend to find their true death column
print('  survivor extension (true death column beyond 2p+2):')
for p in range(1, 7):
    per, nfirst, hist, survivors = SUMMARY[p]
    if not survivors:
        print('   p=%d: NO survivors through col 2p+2 — window system EMPTY' % p)
        continue
    ext = []
    for v in survivors[:200]:
        T = 2 * p + 3
        dc_ = None
        while T <= max(3 * p + 30, 60):
            M = 3 ** (T + 1)
            y = pow(4, 3 * v + 1, M)
            dy = []
            for _ in range(T + 1):
                dy.append(y % 3)
                y //= 3
            dc_ = next((i for i, d in enumerate(dy) if d == 2), None)
            if dc_ is not None:
                break
            T += 1
        ext.append((v, dc_, T))
    nolimit = [e for e in ext if e[1] is None]
    print('   p=%d: %d survivors listed; %d extended, death columns: %s ; unresolved beyond T=%d: %d'
          % (p, len(survivors), len(ext), sorted(set(e[1] for e in ext if e[1] is not None)),
             max((e[2] for e in ext), default=0), len(nolimit)))

# ---------- Part C: every single v in [2, 1e5], v != 4 ----------
print('[T4.C] all v in [2, 1e5], v != 4: p = first2(4^v), death column of 4^(3v+1):')
X = 4  # 4^v mod 3^40
M40 = 3 ** 40
lawviol = []
maxdelay = (0, None)
hdelay = {}
nv = 0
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
    assert p is not None, ('no digit 2 in first 40 cols of 4^v', v)
    # death column search
    T = 2 * p + 2
    dc_ = None
    while True:
        M = 3 ** (T + 1)
        y = pow(4, 3 * v + 1, M)
        dy = []
        for _ in range(T + 1):
            dy.append(y % 3)
            y //= 3
        dc_ = next((i for i, d in enumerate(dy) if d == 2), None)
        if dc_ is not None or T > 400:
            break
        T += 10
    if dc_ is None:
        # full exact quiet check (would falsify the theorem!)
        big = 4 ** (3 * v + 1)
        assert not quiet(big), ('FULLY QUIET 4^(3v+1) — THEOREM FALSIFIER', v)
        dc_ = 'ALIVE>400(but not quiet)'
    nv += 1
    if isinstance(dc_, int):
        hdelay[dc_ - p] = hdelay.get(dc_ - p, 0) + 1
        if dc_ - p > maxdelay[0]:
            maxdelay = (dc_ - p, v)
        if not (p + 1 <= dc_ <= 2 * p + 1):
            lawviol.append((v, p, dc_))
print('   %d values v checked; deaths: min(delay)=%d max(delay)=%d (at v=%s); '
      'delay=deathcol-p histogram: %s' % (nv, min(hdelay), maxdelay[0], maxdelay[1], dict(sorted(hdelay.items()))))
print('   LAW "death column in [p+1, 2p+1]": violations: %d' % len(lawviol))
if lawviol:
    print('   violations (v, p, deathcol):', lawviol[:20])
