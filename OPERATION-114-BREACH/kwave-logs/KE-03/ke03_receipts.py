#!/usr/bin/env python3
# KE-03 — RECEIPTS: (h) Anchor Descent Lemma machine verification (full census);
# (i) walk theorem D = t*+2 on all m <= 5000 both faces (extends KD-01's 1200);
# (j) zero-corridor exact lemmas D_0(3^t)=t+3, D_0(2*3^t)=t+2, D_1(3^t)=t+5 (t>=2)
#     + unit-lemma digits u_t = 7 mod 9, 16 mod 81 receipts;
# (k) cross-face coupling: |S^0_t cap S^1_t| vs independent model; forbidden-trit
#     coincidence rate; (l) D-matrix markdown for the report.
import sys, time, pickle, math

T0 = time.time()
LOG = open('/home/z/breach-reports/K-work/KE-03/ke03_receipts.log', 'w')
def log(*a):
    s = ' '.join(str(x) for x in a)
    print(s); LOG.write(s + '\n'); LOG.flush()

with open('/home/z/breach-reports/K-work/KE-03/ke03_census.pkl', 'rb') as f:
    C = pickle.load(f)
LO, HI, D0, D1, PARENT = C['LO'], C['HI'], C['D0'], C['D1'], C['PARENT']
N = HI - LO + 1
edge = C['edge']  # keys '(m, sigma)' -> (D, span, quiet); D=-1 => INF

POW3 = [3**p for p in range(0, 70)]
MODS = [3**(p + 1) for p in range(68)]

def dgt(K, p):
    return pow(4, K, MODS[p]) // POW3[p]

def first2(K, cap=64):
    for p in range(cap):
        if dgt(K, p) == 2:
            return p
    return None

def Dat(m, sigma):
    if m < 5:
        v = edge['(%d, %d)' % (m, sigma)][0]
        return v
    return (D0 if sigma == 0 else D1)[m - LO]

# ---------------- (h) Anchor Descent Lemma ----------------
log('=' * 100)
log('(h) ANCHOR DESCENT LEMMA: if D_sigma(m)=d and m >= 3^(d-2) then c=m mod 3^(d-2)')
log('    satisfies c < 3^(d-2) and D_sigma(c) >= d.  [proof: c in S_{d-2} => quiet through col d-1]')
bad = 0; lifts = 0; checked = 0
for sigma in (0, 1):
    Arr = D0 if sigma == 0 else D1
    for i in range(N):
        d = Arr[i]
        if d < 3:   # d-2 <= 0: class mod 3^0 trivial; skip (no content)
            continue
        t = d - 2
        if POW3[t] <= 1:
            continue
        m = LO + i
        if m >= POW3[t]:
            lifts += 1
            c = m % POW3[t]
            dc = Dat(c, sigma)
            checked += 1
            if not (dc == -1 or dc >= d):
                bad += 1
                if bad < 5:
                    log('  VIOLATION m=%d sigma=%d d=%d root c=%d D(c)=%d' % (m, sigma, d, c, dc))
log('  lift cases (m >= 3^(D-2)) checked: %d ; violations: %d' % (checked, bad))
assert bad == 0
log('  ANCHOR LEMMA: VERIFIED on all %d lift cases in census (both faces)' % checked)
# records with D>=4 are attained at anchors (m < 3^(D-2)); smaller records lift trivial anchors
for sigma, Arr in ((0, D0), (1, D1)):
    cur = 0
    for i in range(N):
        if Arr[i] > cur:
            cur = Arr[i]; m = LO + i
            if cur >= 4:
                assert m < POW3[cur - 2], (m, cur)
log('  all record-holders with D>=4 satisfy m < 3^(D-2) (own anchors, tail deaths) — VERIFIED')
log('  (records with D<=3 lift the trivial anchors 0/1: e.g. m=6 sigma=0 D=3 anchors to c=0)')

# ---------------- (i) walk theorem on all m <= 5000 ----------------
log('-' * 100)
log('(i) WALK THEOREM D_sigma(m) = t*+2, t* = first t with m_t = j*_sigma(t, m mod 3^t):')
def jstar(sigma, t, mu):
    return (2 - dgt(3 * mu + sigma, t + 2)) % 3
nwalk = 0
for sigma in (0, 1):
    Arr = D0 if sigma == 0 else D1
    for i in range(N):
        m = LO + i
        if m > 5000:
            break
        d = Arr[i]
        tstar_hit = None
        for t in range(0, d - 1):
            mu = m % POW3[t]
            mt = (m // POW3[t]) % 3
            js = jstar(sigma, t, mu)
            if mt == js:
                tstar_hit = t
                break
        assert tstar_hit == d - 2, (m, sigma, d, tstar_hit)
        nwalk += 1
log('  walks verified (m in [5,5000], both faces): %d, all first-hit levels t* = D-2 — PASS' % nwalk)
log('  [extends KD-01 C2 (m<=1200, 2402 walks) to 9992 walks]')

# ---------------- (j) zero-corridor exact lemmas ----------------
log('-' * 100)
log('(j) ZERO-CORRIDOR EXACT LAWS (machine t<=15; proofs via unit lemma below):')
ok1 = ok2 = ok3 = True
for t in range(0, 16):
    v0 = first2(3 * POW3[t])          # sigma=0, m=3^t
    v1 = first2(3 * POW3[t] + 1)     # sigma=1, m=3^t
    v2 = first2(3 * 2 * POW3[t])     # sigma=0, m=2*3^t
    log('  t=%2d: D_0(3^t)=%s D_1(3^t)=%s D_0(2*3^t)=%s  [laws: t+3 / t+5 (t>=2) / t+2]'
        % (t, v0, v1, v2))
    ok1 &= (v0 == t + 3)
    ok2 &= (t < 2 or v1 == t + 5) and (t >= 2 or v1 in (7, None))
    ok3 &= (v2 == t + 2)
log('  D_0(3^t) = t+3 for all t in [0,15]: %s' % ok1)
log('  D_1(3^t) = t+5 for all t in [2,15]: %s  (t=1: 7; t=0: INF since 4^4=256 quiet)' % ok2)
log('  D_0(2*3^t) = t+2 for all t in [0,15]: %s (EXACT floor)' % ok3)
assert ok1 and ok2 and ok3
# unit-lemma receipts: u_t = (4^(3^t)-1)/3^(t+1)
log('  unit lemma receipts: u_t = (4^(3^t)-1)/3^(t+1):')
for t in range(0, 12):
    u = (4**POW3[t] - 1) // POW3[t + 1]
    log('    u_%d mod 9 = %d (law: 7 for t>=1), mod 81 = %d (law: 16 for t>=3; u_2=9709=70)'
        % (t, u % 9, u % 81))
    if t >= 1: assert u % 9 == 7
    if t >= 3: assert u % 81 == 16
assert ((4**9 - 1) // 27) % 81 == 70
log('  PROOF RECEIPTS: u_t=7 mod 9 (t>=1) gives d_{t+3}(4^(3^(t+1)))=2 => D_0(3^t)=t+3 (t>=0);')
log('  u_t=16 mod 81 (t>=3) gives d_{t+5}(4^(3^(t+1)+1))=2 => D_1(3^t)=t+5 (t>=2; t=1 is u_2=70 mod 81 -> D=7=t+6);')
log('  (1+3^(t+2)u)^2 digit 2u=2 mod 3 at column t+2 => D_0(2*3^t)=t+2 exactly.')
log('  chain: u_{k+1} = u_k(1+3^(k+1)u_k+3^(2k+1)u_k^2) => u_{k+1} = u_k mod 3^(k+1) (unit-lemma proof, KD-01).')

# ---------------- (k) cross-face coupling ----------------
log('-' * 100)
log('(k) CROSS-FACE COUPLING: |S^0_t cap S^1_t| = #{c<3^t: D_0(c)>=t+2 and D_1(c)>=t+2}:')
log('  %4s %10s %12s %12s' % ('t', 'joint', '2^t (obs?)', 'indep model 2^t(2/3)^t'))
for t in range(1, 11):
    joint = 0
    for c in range(0, POW3[t]):
        d0c = Dat(c, 0); d1c = Dat(c, 1)
        if (d0c == -1 or d0c >= t + 2) and (d1c == -1 or d1c >= t + 2):
            joint += 1
    log('  %4d %10d %12d %12.2f' % (t, joint, 2**t, 2**t * (2.0 / 3.0) ** t))
# forbidden-trit coincidence rate among jointly-surviving classes
log('  forbidden-trit coincidence j*_0(t,mu) = j*_1(t,mu) among jointly surviving m<=10^5:')
for t in (0, 1, 2, 3, 4):
    num = den = 0
    for i in range(N):
        m = LO + i
        d0m = D0[i]; d1m = D1[i]
        if d0m >= t + 3 and d1m >= t + 3:   # both survive through level t
            mu = m % POW3[t]
            den += 1
            if jstar(0, t, mu) == jstar(1, t, mu):
                num += 1
    log('    level %d: among %d jointly-surviving m: coincidence rate %.4f (indep would give ~1/3 of the dodging structure)'
        % (t, den, num / max(den, 1)))

# ---------------- (l) D-matrix markdown ----------------
with open('/home/z/breach-reports/K-work/KE-03/ke03_dmatrix.md', 'w') as f:
    f.write('### D-matrix: D_0(m), D_1(m) for m = 5..300 (both faces)\n\n')
    f.write('| m | D_0 | D_1 | m | D_0 | D_1 | m | D_0 | D_1 | m | D_0 | D_1 |\n')
    f.write('|---|----|----|---|----|----|---|----|----|---|----|----|\n')
    rows = []
    for m in range(5, 301):
        rows.append((m, D0[m - LO], D1[m - LO]))
    for k in range(0, len(rows), 4):
        chunk = rows[k:k + 4]
        f.write('| ' + ' | '.join('%d | %d | %d' % r for r in chunk) + ' |\n')
log('D-matrix markdown written: ke03_dmatrix.md')

log('-' * 100)
log('TOTAL TIME %.1fs' % (time.time() - T0))
log('ALL RECEIPTS: PASS')
LOG.close()
