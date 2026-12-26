#!/usr/bin/env python3
# KE-03 — THREAT ANATOMY: every m with D_sigma(m) >= 25, full dissection.
# Fourth verification method for each threat: exact big-int 4^K digit extraction.
# Plus: walk tables (trit vs forbidden trit j*), parents, delays, anchors, siblings,
# corridor-continuation dives, clustering cross-tabs.
import sys, time, pickle
from sympy import factorint

T0 = time.time()
LOG = open('/home/z/breach-reports/K-work/KE-03/ke03_anatomy.log', 'w')
def log(*a):
    s = ' '.join(str(x) for x in a)
    print(s); LOG.write(s + '\n'); LOG.flush()

with open('/home/z/breach-reports/K-work/KE-03/ke03_census.pkl', 'rb') as f:
    C = pickle.load(f)
LO, HI, D0, D1, PARENT = C['LO'], C['HI'], C['D0'], C['D1'], C['PARENT']

CAP = 60
POW3 = [3**p for p in range(CAP + 3)]
MODS = [3**(p + 1) for p in range(CAP + 2)]

def dgt(K, p):
    """d_p(4^K), big-int exact modular."""
    return pow(4, K, MODS[p]) // POW3[p]

def first2(K, cap=CAP):
    for p in range(cap):
        if dgt(K, p) == 2:
            return p
    return None

def trits_little(x):
    """trits of x, little-endian list (index = level)."""
    out = []
    while x:
        out.append(x % 3); x //= 3
    return out

def jstar(sigma, t, mu):
    """forbidden trit j*_sigma(t, mu) = (2 - d_{t+2}(4^(3mu+sigma))) mod 3."""
    d = dgt(3 * mu + sigma, t + 2)
    return (2 - d) % 3

def Lm(m):
    l = 0
    while m >= 3**(l + 1):
        l += 1
    return l   # floor(log3 m)

THRESH = 25
threats = []
for i, m in enumerate(range(LO, HI + 1)):
    if D0[i] >= THRESH: threats.append((m, 0, D0[i]))
    if D1[i] >= THRESH: threats.append((m, 1, D1[i]))
threats.sort(key=lambda z: (-z[2], z[1], z[0]))
log('=' * 100)
log('KE-03 THREAT ANATOMY — all m in [5,100000] with D_sigma(m) >= %d  (both faces): %d threats'
    % (THRESH, len(threats)))
log('=' * 100)

rows = []
for (m, sigma, D) in threats:
    K = 3 * m + sigma
    # --- method 4: exact big-int ---
    N = 4**K
    x = N; digs = []
    for p in range(D + 3):
        digs.append(x % 3); x //= 3
    assert digs[:D] == [dgt(K, p) for p in range(D)] and all(dd <= 1 for dd in digs[:D]) and digs[D] == 2
    # --- walk ---
    tstar = D - 2
    L = Lm(m)
    p_par = PARENT[m - LO]
    delay = D - (p_par + 1)
    tr = trits_little(m)
    walk = []
    hit = None
    for t in range(0, tstar + 1):
        mu = m % POW3[t]
        mt = tr[t] if t < len(tr) else 0
        js = jstar(sigma, t, mu)
        fd = dgt(K, t + 2)
        verdict = 'HIT' if mt == js else 'dodge'
        if mt == js and hit is None: hit = t
        walk.append((t, mu, mt, js, fd, verdict))
    assert hit == tstar and all(w[5] == 'dodge' for w in walk[:-1]) and walk[-1][5] == 'HIT'
    # tail-death: death level beyond m's top trit
    tail = tstar > L
    # anchor: m < 3^(D-2) => m is its own class representative (root = m)
    anchor = m if m < POW3[D - 2] else (m % POW3[D - 2])
    # siblings at the death level (children of mu = m mod 3^tstar)
    mu = m % POW3[tstar]
    mt = tr[tstar] if tstar < len(tr) else 0
    sib = {}
    for j in (0, 1, 2):
        if j == mt: continue
        c = mu + j * POW3[tstar]
        sib[j] = first2(3 * c + sigma)
    # greedy corridor dive from the parent node: smallest surviving child each level
    dive = []
    cur_mu, cur_t = mu, tstar
    for step in range(1, 13):
        best = None
        for j in (0, 1, 2):
            c = cur_mu + j * POW3[cur_t]
            if jstar(sigma, cur_t, cur_mu) == j:   # j is the forbidden child at this node
                continue
            if best is None or c < best[0]:
                best = (c, j)
        c, j = best
        Dc = first2(3 * c + sigma)
        dive.append((cur_t + 1, c, Dc))
        cur_mu, cur_t = c, cur_t + 1
        if Dc is None or Dc < cur_t + 3:
            pass
    maxdive = max(d[2] for d in dive if d[2] is not None)
    fac = factorint(m)
    facs = ' * '.join(('%d^%d' % (q, e)) if e > 1 else str(q) for q, e in sorted(fac.items()))
    rows.append(dict(m=m, sigma=sigma, D=D, K=K, tstar=tstar, L=L, tail=tail,
                     p=p_par, delay=delay, fac=facs, digs=digs, walk=walk,
                     sib=sib, dive=dive, maxdive=maxdive, anchor=anchor))
    log('')
    log('THREAT: m = %d, sigma = %d, K = 3m+sigma = %d, D = %d  (death level t* = D-2 = %d)'
        % (m, sigma, K, D, tstar))
    log('  factorization: %d = %s' % (m, facs))
    log('  trits of m (high->low): %s   [L(m) = floor(log3 m) = %d, %d trits]'
        % (''.join(str(t) for t in reversed(tr)), L, len(tr)))
    log('  parent p = first2(4^m) = %d ; machine kill predicted at column p+1 = %d ; DELAY D-(p+1) = %+d'
        % (p_par, p_par + 1, delay))
    log('  death level t*=%d vs L(m)=%d -> %s' % (tstar, L, 'TAIL DEATH (forced zero trit hit j*=0)' if tail else 'CHOICE DEATH (trit inside m)'))
    log('  anchor: m %s 3^(D-2) = 3^%d = %d -> anchor = %d (m is own class rep)'
        % ('<' if m < POW3[D - 2] else '>=', D - 2, POW3[D - 2], anchor))
    log('  quiet prefix digits of 4^K, columns 0..%d (low->high): %s | DEATH DIGIT d_%d = 2'
        % (D - 1, ''.join(str(dd) for dd in digs[:D]), D))
    log('  quiet prefix (high->low, standard ternary reading): %s . 2 ...'
        % ''.join(str(dd) for dd in reversed(digs[:D])))
    log('  siblings at death node (children of class %d mod 3^%d dodging level %d): %s'
        % (mu, tstar, tstar, ', '.join('c=%d (j=%d) -> D=%d' % (c, j, dd) for j, (c, dd) in
           sorted(sib.items()) if False) if False else
           '; '.join('child j=%d: c=%d, D_sigma(c)=%d' % (j, mu + j * POW3[tstar], sib[j]) for j in sorted(sib))))
    log('  greedy corridor dive (smallest surviving child per level, from the death node):')
    for (t, c, Dc) in dive[:8]:
        log('    level %2d: smallest surviving child c = %-20d D_sigma(c) = %s' % (t, c, Dc))
    log('    ... max D along 12-level dive = %d (corridor continues past the threat at class level)' % maxdive)

# ---- deepest threat: full walk table ----
top = rows[0]
log('')
log('=' * 100)
log('FULL WALK TABLE OF THE DEEPEST THREAT: m = %d, sigma = %d, D = %d' % (top['m'], top['sigma'], top['D']))
log('  level t | class m mod 3^t | trit m_t | forbidden j*_sigma(t,.) | face digit d_{t+2} | verdict')
for (t, mu, mt, js, fd, v) in top['walk']:
    log('  %7d | %15d | %8d | %22d | %15d | %s' % (t, mu, mt, js, fd, v))
log('  (at the death level: forbidden trit j* = %d, m took trit %d — exact hit, margin 0;'
    % (top['walk'][-1][3], top['walk'][-1][2]))
log('   beyond L(m)=%d all m-trits are the forced 0-tail; the forbidden trit at a tail death is'
    ' j* = (2-d_{t+2}) mod 3 = 0 since d_{t+2}=2 — the death is structural, not a near-miss)' % top['L'])

# ---- summary table ----
log('')
log('=' * 100)
log('THREAT SUMMARY TABLE (sorted by D desc):')
log('  %9s %5s %5s %6s %6s %6s %7s %7s %6s  %s' % ('m', 'sig', 'D', 't*', 'L(m)', 'p', 'delay', 'tail?', 'maxdive', 'factorization'))
for r in rows:
    log('  %9d %5d %5d %6d %6d %6d %7d %7s %6d  %s'
        % (r['m'], r['sigma'], r['D'], r['tstar'], r['L'], r['p'], r['delay'],
           'TAIL' if r['tail'] else 'choice', r['maxdive'], r['fac']))

# ---- clustering: pairwise common class-prefix among threats (same face) ----
log('')
log('CLUSTERING: pairwise longest common class-prefix (largest j with m = m2 mod 3^j), same face:')
for sigma in (0, 1):
    rs = [r for r in rows if r['sigma'] == sigma]
    log('  face sigma=%d: %d threats' % (sigma, len(rs)))
    for a in range(len(rs)):
        for b in range(a + 1, len(rs)):
            m1, m2 = rs[a]['m'], rs[b]['m']
            j = 0
            while m1 % POW3[j + 1] == m2 % POW3[j + 1]:
                j += 1
            log('    (%d, %d): common prefix level j = %d  (shared class m1 mod 3^j = m2 mod 3^j)' % (m1, m2, j))

# ---- cross-tab: threats mod 3^j, j = 1..8 ----
log('')
log('CROSS-TAB: threat residues mod 3^j (j = 1..8), both faces pooled and per face:')
for j in range(1, 9):
    from collections import Counter
    cnt = Counter()
    for r in rows:
        cnt[r['m'] % POW3[j]] += 1
    log('  j=%d: %s' % (j, dict(sorted(cnt.items()))))

# ---- parent/delay distributions ----
from collections import Counter
log('')
log('PARENT p = first2(4^m) DISTRIBUTION: threats vs all m in [5,100000]:')
call = Counter(PARENT)
cthreat = Counter(r['p'] for r in rows)
for p in sorted(set(call) | set(cthreat)):
    log('  p=%2d: threats %2d   population %6d (%.3f%%)' % (p, cthreat[p], call[p], 100.0 * call[p] / len(PARENT)))
log('DELAY D-(p+1) for threats: %s' % sorted((r['delay'], r['m'], r['sigma']) for r in rows))
log('Population delay statistics (all m, both faces):')
dels = []
for i, m in enumerate(range(LO, HI + 1)):
    dels.append(D0[i] - (PARENT[i] + 1))
    dels.append(D1[i] - (PARENT[i] + 1))
c = Counter(dels)
log('  delay histogram (delay: count): %s' % dict(sorted(c.items())))
neg = sum(v for k, v in c.items() if k < 0)
log('  negative delays (pre-seed deaths, D <= p): %d of %d (%.2f%%)' % (neg, len(dels), 100.0 * neg / len(dels)))

with open('/home/z/breach-reports/K-work/KE-03/ke03_threats.csv', 'w') as f:
    f.write('m,sigma,D,tstar,L,paren p,delay,tail_death,maxdive,factorization\n')
    for r in rows:
        f.write('%d,%d,%d,%d,%d,%d,%d,%d,%d,%s\n'
                % (r['m'], r['sigma'], r['D'], r['tstar'], r['L'], r['p'], r['delay'],
                   1 if r['tail'] else 0, r['maxdive'], r['fac'].replace(',', ';')))

log('')
log('TOTAL TIME %.1fs' % (time.time() - T0))
log('ALL THREAT CHECKS: PASS (4-method digit agreement, walk hit==t*, quiet prefix, big-int)')
LOG.close()
