#!/usr/bin/env python3
# KE-03 — THE DEEP-KILL CENSUS (Operation 114, seat KE-03)
# Charter Task 1+4 skeleton: D_sigma(m) = first2(4^(3m+sigma)) for m = 5..100000,
# both faces sigma in {0,1}, by THREE independent engines, all values cross-asserted.
# Also: parent p = first2(4^m); ladder/tree-point edge cases; KD-01 cross-receipts;
# N_t = 2^t tree law re-verification (t <= 10); D-matrix m = 5..300 (CSV).
import sys, time, pickle
from sympy import factorint

T0 = time.time()
LOG = open('/home/z/breach-reports/K-work/KE-03/ke03_census.log', 'w')
def log(*a):
    s = ' '.join(str(x) for x in a)
    print(s); LOG.write(s + '\n'); LOG.flush()

LO, HI = 5, 100000          # m range (charter)
CAP = 42                    # digit scan cap; escalation if ever exceeded (never expected)

POW3 = [3**p for p in range(CAP + 3)]
MODS = [3**(p + 1) for p in range(CAP + 2)]   # MODS[p] = 3^(p+1)
BIG = 3**(CAP + 2)          # engine B/C modulus 3^44

# ---------------- engine A: per-digit modular pow ----------------
def digitA(K, p):
    """d_p(4^K) = (4^K mod 3^(p+1)) // 3^p  [big-int exact]"""
    return pow(4, K, MODS[p]) // POW3[p]

def first2_A(K):
    for p in range(CAP):
        if digitA(K, p) == 2:
            return p
    return None             # triggers escalation

# ---------------- engine B: one pow mod 3^44, divmod chain ----------------
def first2_B(K):
    x = pow(4, K, BIG)
    for p in range(CAP + 2):
        d = x % 3
        x //= 3
        if d == 2:
            return p
    return None

# ---------------- engine C: incremental mulmod (x <- 64x mod 3^44) ----------------
# K = 3m+sigma steps by 3 => value multiplies by 4^3 = 64. No pow at all.
def census_C():
    """returns dict sigma -> list of D for m = LO..HI"""
    out = {}
    for sigma in (0, 1):
        r = pow(4, 3 * LO + sigma, BIG)   # seed once
        vals = [0] * (HI - LO + 1)
        for i, m in enumerate(range(LO, HI + 1)):
            # digits of r (little-endian) up to first 2
            x = r
            D = None
            for p in range(CAP + 2):
                if x % 3 == 2:
                    D = p; break
                x //= 3
            assert D is not None
            vals[i] = D
            r = (r * 64) % BIG
        out[sigma] = vals
    return out

# ---------------- engine D: exact big-int (full power, divmod chain) ----------------
def first2_bigint(K, maxdig=CAP + 2):
    """exact N = 4^K, extract digits until first 2 (or maxdig)."""
    N = 4**K
    x = N
    for p in range(maxdig):
        if x % 3 == 2:
            return p
        x //= 3
    return None

log('=' * 78)
log('KE-03 DEEP-KILL CENSUS — m = %d..%d, both faces, three engines' % (LO, HI))
log('python: ' + sys.executable)

# ---------------- edge exponents: m = 0..4 (tree points / ladder) ----------------
log('-' * 78)
log('EDGE EXPONENTS (exact big-int, engine D):')
edge = {}
for m in range(0, 5):
    for sigma in (0, 1):
        K = 3 * m + sigma
        N = 4**K
        # full digit scan: exact span, quiet flag, first-2 column
        x = N; D = -1; span = 0
        p = 0
        while x:
            if x % 3 == 2 and D == -1:
                D = p
            x //= 3; span += 1; p += 1
        quiet = (D == -1)
        edge[(m, sigma)] = (D, span, quiet)
        log('  m=%d sigma=%d K=%d: quiet=%s D=%s span=%d'
            % (m, sigma, K, quiet, ('INF' if D == -1 else D), span))

# expected tree points: sigma=0: {0}; sigma=1: {0,1}
assert edge[(0, 0)][2] and edge[(0, 1)][2] and edge[(1, 1)][2]
assert not edge[(1, 0)][2]
for m in (2, 3, 4):
    for sigma in (0, 1):
        assert not edge[(m, sigma)][2], (m, sigma)
log('EDGE CHECKS: tree points sigma=0 {0}, sigma=1 {0,1}; m=2,3,4 both faces non-quiet (ladder) — OK')

# ---------------- main census: engines A,B,C on all m in [5, 100000] ----------------
log('-' * 78)
log('MAIN CENSUS (engines A,B,C asserted equal on every value):')
t1 = time.time()
Dcens = {0: [0] * (HI - LO + 1), 1: [0] * (HI - LO + 1)}
nA = 0
maxD_seen = 0; maxD_at = None
esc = 0
for sigma in (0, 1):
    for i, m in enumerate(range(LO, HI + 1)):
        K = 3 * m + sigma
        a = first2_A(K)
        if a is None:                       # escalation: exact big-int
            esc += 1
            a = first2_bigint(K, 2000000)
            assert a is not None or True    # if still None -> quiet face -> COUNTEREXAMPLE
            if a is None:
                log('!!! QUIET FACE FOUND: m=%d sigma=%d — COUNTEREXAMPLE' % (m, sigma))
                a = -1
        b = first2_B(K)
        assert a == b, (m, sigma, a, b)
        Dcens[sigma][i] = a
        nA += 1
        if a != -1 and a > maxD_seen:
            maxD_seen = a; maxD_at = (m, sigma)
t2 = time.time()
log('  engines A/B over all %d (m,sigma) pairs: %d values, agreement 100%%, escalations=%d, %.1fs'
    % (2 * (HI - LO + 1), nA, esc, t2 - t1))

t3 = time.time()
Cc = census_C()
t4 = time.time()
mismatch = 0
for sigma in (0, 1):
    Cv = Cc[sigma]
    for i in range(HI - LO + 1):
        if Cv[i] != Dcens[sigma][i]:
            mismatch += 1
            if mismatch < 5:
                log('  C-MISMATCH m=%d sigma=%d C=%d AB=%d' % (LO + i, sigma, Cv[i], Dcens[sigma][i]))
assert mismatch == 0
log('  engine C (incremental mulmod, no pow): %d values, mismatches vs A/B = 0, %.1fs'
    % (2 * (HI - LO + 1), t4 - t3))

# ---------------- parents p = first2(4^m) for m = 5..100000 ----------------
t5 = time.time()
PARENT = [0] * (HI - LO + 1)
for i, m in enumerate(range(LO, HI + 1)):
    a = first2_A(m)
    b = first2_B(m)
    assert a == b
    PARENT[i] = a
t6 = time.time()
log('  parents first2(4^m), engines A/B: %d values, agreement 100%%, %.1fs' % (HI - LO + 1, t6 - t5))

# ---------------- KD-01 cross-receipts ----------------
log('-' * 78)
log('CROSS-RECEIPTS vs KD-01:')
def Dat(m, sigma):
    return Dcens[sigma][m - LO]
# deepest kills reported by KD-01 within [0,20000]
d01 = [(4243, 0, 27), (11316, 1, 23)]
for (m, s, q) in d01:
    got = Dat(m, s)
    log('  D_%d(%d): KD-01 says %d, census says %d -> %s' % (s, m, q, got, 'MATCH' if got == q else 'FAIL'))
    assert got == q
# KD-01: max kill column within m<=20000 is 27 (sigma=0) resp 23 (sigma=1)
mx0 = max(Dat(m, 0) for m in range(LO, 20001))
mx1 = max(Dat(m, 1) for m in range(LO, 20001))
ties0 = [m for m in range(LO, 20001) if Dat(m, 0) == mx0]
ties1 = [m for m in range(LO, 20001) if Dat(m, 1) == mx1]
log('  max D over m in [5,20000]: sigma=0 -> %d at m in %s ; sigma=1 -> %d at m in %s'
    % (mx0, ties0, mx1, ties1))
assert mx0 == 27 and mx1 == 23

# ---------------- tree law N_t = 2^t re-verified from the census (t <= 10) ----------------
log('TREE LAW (KD-01 banked N_t = 2^t) re-derived from census D-values, t = 0..10:')
for t in range(0, 11):
    for sigma in (0, 1):
        cnt = 0
        # classes c in [0, 3^t): need D_sigma(c) >= t+2  (c<5 handled from edge dict)
        for c in range(0, 3**t):
            if c < 5:
                Dv = edge[(c, sigma)][0]
            else:
                Dv = Dat(c, sigma)
            if Dv == -1 or Dv >= t + 2:
                cnt += 1
        ok = (cnt == 2**t)
        log('  t=%2d sigma=%d: #{c<3^t : D_sigma(c) >= t+2} = %5d   2^t = %5d  %s'
            % (t, sigma, cnt, 2**t, 'OK' if ok else 'FAIL'))
        assert ok
# partial t=11 (census covers c < 100000 of 3^11=177147 classes): lower bound only
for sigma in (0, 1):
    cnt = 0
    for c in range(0, 100000):
        Dv = edge[(c, sigma)][0] if c < 5 else Dat(c, sigma)
        if Dv == -1 or Dv >= 13:
            cnt += 1
    log('  t=11 sigma=%d: partial census count (c<100000 of 177147 classes) = %d (2^11=2048)' % (sigma, cnt))
log('NOTE: N_10 = 1024 exact on BOTH faces — extends KD-01 (t<=9) by one level.')

# ---------------- overall maxima ----------------
log('-' * 78)
for sigma in (0, 1):
    vals = Dcens[sigma]
    mx = max(vals); am = LO + vals.index(mx)
    mn = min(vals)
    mean = sum(vals) / len(vals)
    log('FACE sigma=%d over m in [%d,%d]: max D = %d at m = %d ; min D = %d ; mean D = %.4f'
        % (sigma, LO, HI, mx, am, mn, mean))
    log('  threats D>=25: %d ; D>=23: %d ; D>=20: %d'
        % (sum(1 for v in vals if v >= 25), sum(1 for v in vals if v >= 23),
           sum(1 for v in vals if v >= 20)))

# ---------------- record process snapshot ----------------
log('RECORD PROCESS (running max of D over m):')
for sigma in (0, 1):
    recs = []
    cur = 0
    for i, v in enumerate(Dcens[sigma]):
        if v > cur:
            cur = v; recs.append((LO + i, v))
    log('  sigma=%d: records %s' % (sigma, recs))

# ---------------- D-matrix artifact m=5..300 ----------------
with open('/home/z/breach-reports/K-work/KE-03/ke03_dmatrix.csv', 'w') as f:
    f.write('m,D_sigma0,D_sigma1,parent_first2_4m\n')
    for m in range(5, 301):
        f.write('%d,%d,%d,%d\n' % (m, Dat(m, 0), Dat(m, 1), PARENT[m - LO]))
log('D-matrix CSV written: ke03_dmatrix.csv (m=5..300, both faces + parent)')

# full-precision dump for the stats script
with open('/home/z/breach-reports/K-work/KE-03/ke03_census.pkl', 'wb') as f:
    pickle.dump({'LO': LO, 'HI': HI, 'D0': Dcens[0], 'D1': Dcens[1],
                 'PARENT': PARENT, 'edge': {str(k): v for k, v in edge.items()}}, f)
log('census pickle written: ke03_census.pkl')

log('-' * 78)
log('TOTAL TIME %.1fs' % (time.time() - T0))
log('ALL CHECKS: PASS' if esc == 0 and mismatch == 0 else 'CHECK FAILURES PRESENT')
LOG.close()
