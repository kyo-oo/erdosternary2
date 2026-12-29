"""KB-02 TASK 2: the CARRY-TREE automaton, exact derivation + machine checks.

Window columns [p+2, 2p] (unit case, p >= 2) receive exactly two digit streams:
a_i (digit of A = f n0^3) and b_{i-p-1} (digit of B = f n0^2 w) plus the running
carry k.  Column sum t = u + k with u = a + b in [0,4], k in {0,1}:
  digit d = t mod 3 must be in {0,1}; carry k' = t // 3.
  DEATH  <=> t in {2,5};  ABSORB (k'=0) <=> t in {0,1};  SUSTAIN (k'=1) <=> t in {3,4}.
NOTE (corrections to the A-18 sketch, derived here and machine-checked):
  * k=0 does NOT allow any a: u=2 (e.g. a=2,b=0) is DEATH.
  * k=1 with a=0 gives k'=0 (ABSORB, output 1), NOT k'=1.
  * k=1 is SUSTAINED only by u=2 (e.g. a=2,b=0 -> output 0) or u=3.
Beyond 2p+1 the C-stream joins (three-stream) and at 3p the D-stream (four-stream).
"""
import random
from wm import *

# ---- (1) exact tables ----
print('[T2.1] WINDOW automaton (two streams a,b; u=a+b; t=u+k):')
for k in (0, 1):
    row = []
    for u in range(5):
        t = u + k
        row.append('u=%d:%s' % (u, 'DEATH' if t % 3 == 2 else 'd=%d,k\'=%d' % (t % 3, t // 3)))
    print('   k=%d -> %s' % (k, '  '.join(row)))
nd = sum(1 for a in range(3) for b in range(3) for k in (0, 1) if (a + b + k) % 3 == 2)
nk1 = sum(1 for a in range(3) for b in range(3) if (a + b + 1) % 3 != 2 and (a + b + 1) // 3 == 1)
print('   full table (a,b) in {0,1,2}^2 x k in {0,1}: %d/18 DEATH transitions; '
      'with k=1: %d/9 input pairs sustain the carry' % (nd, nk1))
print('   THREE-stream (cols 2p+2..3p-1): u=a+b+c in [0,6], k in {0,1,2}: DEATH iff (u+k)%%3==2')
print('   FOUR-stream  (cols >= 3p):      u in [0,8], k in {0..3}: DEATH iff (u+k)%%3==2; k\'=(u+k)//3<=3')

# ---- (2) simulator consistency on random n ----
rng = random.Random(777)
trans = win_deaths = 0
for _ in range(100000):
    n = rng.randrange(2, 10 ** 30)
    if quiet(n):
        continue
    for f in (1, 4):
        sim = simulate(n, f)
        p = sim['p']
        for i in range(p + 2, 2 * p + 1):          # window columns, 2-stream
            if i >= len(sim['recs']):
                break
            r = sim['recs'][i]
            assert len(r['parts']) == 2, 'window columns receive exactly a and b digits'
            t = sum(r['parts']) + r['kin']
            assert r['t'] == t and r['d'] == t % 3 and r['kout'] == t // 3
            assert (r['d'] == 2) == (t % 3 == 2)
            if t % 3 == 2:
                win_deaths += 1
            trans += 1
print('[T2.2] %d window transitions on 100000 random n (f in {1,4}) match the table exactly; '
      '%d window deaths observed: PASS' % (trans, win_deaths))

# ---- (3) the pure-a sub-model (b=0), as sketched in the charter: corrected ----
print('[T2.3] pure-a sub-model (b=0) with INCOMING k=1:')
for a in (0, 1, 2):
    t = a + 1
    print('   a=%d: t=%d -> %s' % (a, t, 'DEATH' if t % 3 == 2 else 'd=%d,k\'=%d' % (t % 3, t // 3)))
print('   => a=1 (the sketch\'s only survivor) is DEATH; a=0 ABSORBS (k\'=0); a=2 SUSTAINS (k\'=1).')

# ---- (4) locality lemma: window outcome depends only on n mod 3^(2p+1) ----
nloc = 0
for _ in range(10000):
    n = rng.randrange(2, 10 ** 40)
    if quiet(n):
        continue
    p = first2(n)
    if p > 8:
        continue
    m = 3 ** (2 * p + 1)
    n2 = n % m
    assert first2(n2) == p
    for f in (1, 4):
        d1 = death_column(simulate(n, f), cap=2 * p + 1)
        d2 = death_column(simulate(n2, f), cap=2 * p + 1)
        assert d1 == d2, (n, p, f, d1, d2)
    nloc += 1
print('[T2.4] locality: for %d random n (p <= 8), f in {1,4}: window death column (cap 2p+1) '
      'identical for n and n mod 3^(2p+1): PASS' % nloc)

# ---- (5) survivor pattern census: how do real members absorb the forced carry? ----
memF0 = [n for n in range(1, 2000001) if quiet(n ** 3) and not quiet(n)]
F1_BIG = [871070230939, 871070230939 * (3 ** 78 + 1)]
memF1 = [n for n in F1_BIG]
print('[T2.5] member window traces:')
for f, mem in ((1, memF0), (4, memF1)):
    for n in mem:
        if v3(n) != 0:
            continue
        sim = simulate(n, f)
        p = sim['p']
        absorb = None
        for i in range(p + 2, 2 * p + 1):
            if sim['recs'][i]['kout'] == 0:
                absorb = i
                break
        da = digits3(sim['A'])
        awin = [da[i] if i < len(da) else 0 for i in range(p + 2, 2 * p + 1)]
        db = digits3(sim['B'])
        bwin = [db[j] for j in range(1, p)]
        print('   f=%d n=%d p=%d: A-window a[p+2..2p]=%s  B-window b[1..p-1]=%s  carry absorbed at col %s'
              % (f, n, p, awin, bwin, absorb))
