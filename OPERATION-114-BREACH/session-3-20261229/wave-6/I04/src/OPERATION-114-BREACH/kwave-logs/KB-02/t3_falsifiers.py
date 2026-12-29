"""KB-02 TASK 3: the machine on the known falsifiers (F1 and F0) + families.

F1 falsifier: 871070230939 (first2 = 5).  F0 falsifiers: 562, 7489, 61933.
The F0 window machine is derived from scratch: with n = n0 + 3^p w,
  n^3 = n0^3 + (n0^2 w) 3^(p+1) + (n0 w^2) 3^(2p+1) + w^3 3^(3p)
(the binomial factor 3 is ABSORBED into 3^(p+1); the F0 seed is n0^2 w mod 3 = 2,
NOT weaker: same forced seed triple (2,1,2) at (p+1, 2p+1, 3p) as F1).
Also: family members n*(3^j+1), j >= 2p+1, share the window inputs exactly
(window outcome depends only on n mod 3^(2p+1)).
"""
from wm import *

F1_FALS = 871070230939
F0_FALS = [562, 7489, 61933]


def trace(n, f, label, hi=None):
    assert not quiet(n), label
    assert quiet(f * n ** 3), label + ': must be an F-member (f*n^3 quiet)'
    sim, rows = window_rows(n, f, lo=0, hi=hi)
    p, n0, w, A, B, C, D = (sim[k] for k in ('p', 'n0', 'w', 'A', 'B', 'C', 'D'))
    a = v3(n)
    print('=== %s : n=%d  f=%d  v3(n)=%d  p=%d  n0=%d  w=%d' % (label, n, f, a, p, n0, w))
    print('    expansion: %d*%d^3 = %d = A + B*3^%d + C*3^%d + D*3^%d  with A=%d B=%d C=%d D=%d'
          % (f, n, f * n ** 3, p + 1, 2 * p + 1, 3 * p, A, B, C, D))
    print('    FORCED SEEDS: b0 = B mod 3 = %d at col %d ; c0 = C mod 3 = %d at col %d ; d0 = D mod 3 = %d at col %d'
          % (B % 3, p + 1, C % 3, 2 * p + 1, D % 3, 3 * p))
    assert a == 0  # all four falsifiers are units
    assert (B % 3, C % 3, D % 3) == (2, 1, 2)
    print('    columns (i: inputs + k_in = t -> d, k_out):')
    for (i, lab, kin, t, d, kout) in rows:
        if i < p + 1:
            continue
        mark = ''
        if i == p + 1:
            mark = '  <== SEED column'
        if p + 2 <= i <= 2 * p:
            mark = '  <== window'
        if i == 2 * p + 1:
            mark = '  <== boundary (C-seed +1 enters)'
        if i == 3 * p:
            mark = '  <== D-seed +2 enters'
        print('      col %2d: %s + k=%d = %2d -> d=%d, k_out=%d%s'
              % (i, ' '.join('%s=%d' % (k, v) for k, v in lab.items()), kin, t, d, kout, mark))
    # the charter's forced-zero claim, checked honestly:
    da, db = digits3(A), digits3(B)
    awin = [da[i] if i < len(da) else 0 for i in range(p + 2, 2 * p + 1)]
    bwin = [db[j] if j < len(db) else 0 for j in range(1, p)]
    uwin = [x + y for x, y in zip(awin, bwin)]
    print('    A-window digits a[p+2..2p] = %s   (charter claimed all 0)' % awin)
    print('    B-window digits b[1..p-1]  = %s' % bwin)
    print('    window inputs u = a + b      = %s' % uwin)
    return sim, rows


# ---------- F1 falsifier ----------
simF1, rowsF1 = trace(F1_FALS, 4, 'F1 falsifier')
p = simF1['p']
print('    output digits of 4n^3, cols %d..%d: %s' % (p, 2 * p + 2, simF1['digits'][p:2 * p + 3]))

# ---------- F0 falsifiers (F0 machine derived from scratch) ----------
for n in F0_FALS:
    trace(n, 1, 'F0 falsifier')

# ---------- families share the window ----------
print('=== family sharing: n*(3^j+1), j >= 2p+2, satisfies m = n mod 3^(2p+2)')
n = 562
p = first2(n)
assert quiet(n ** 3) and not quiet(n)
for j in (2 * p + 2, 19, 20, 40):
    m = n * (3 ** j + 1)
    assert first2(m) == p and m % 3 ** (2 * p + 2) == n % 3 ** (2 * p + 2)
    if j >= 18:  # clean threshold for 562 (brief: j >= span+2, span(562^3) = 17)
        assert quiet(m ** 3) and not quiet(m), ('member expected', j)
    s1, s2 = simulate(n, 1), simulate(m, 1)
    assert s2['p'] == p and s2['n0'] == s1['n0']
    assert s2['w'] % 3 ** (p + 1) == s1['w'] % 3 ** (p + 1)
    assert s2['digits'][:2 * p + 2] == s1['digits'][:2 * p + 2]
    tag = 'F0 member' if j >= 18 else '(below clean threshold - membership not claimed)'
    print('   562*(3^%d+1): %s, same p=%d, same window inputs, identical output cols 0..%d: PASS'
          % (j, tag, p, 2 * p + 1))

n = F1_FALS
p = first2(n)
for j in (2 * p + 2, 78, 100):
    m = n * (3 ** j + 1)
    assert first2(m) == p and m % 3 ** (2 * p + 2) == n % 3 ** (2 * p + 2)
    if j >= 78:
        assert quiet(4 * m ** 3) and not quiet(m)
    s2 = simulate(m, 4)
    assert s2['p'] == p and s2['n0'] == n % 3 ** p
    tag = 'F1 member' if j >= 78 else '(below clean threshold)'
    print('   871070230939*(3^%d+1): %s, same p=%d, same window: PASS' % (j, tag, p))

# ---------- 3-divisible members: the delayed-seed window (shift isomorphism) ----------
print('=== divisible member n = 3*562 = 1686: the seed is DELAYED to column p+1+2a')
n = 1686
sim = simulate(n, 1)
p, n0, w, A, B, C, D = (sim[k] for k in ('p', 'n0', 'w', 'A', 'B', 'C', 'D'))
a = v3(n)
print('   n=1686: v3=%d, p=%d, seed column = p+1+2a = %d; digits of 1686^3 = digits of 562^3 shifted by %d'
      % (a, p, p + 1 + 2 * a, 3 * a))
assert v3(B) == 2 * a and (B // 3 ** (2 * a)) % 3 == 2
dd = digits3(562 ** 3)
assert digits3(n ** 3)[:3 * a] == [0] * (3 * a) and digits3(n ** 3)[3 * a:] == dd
print('   verified: quiet(1686^3), digit shift exact, seed digit 2 at column %d: PASS' % (p + 1 + 2 * a))

# ---------- second method: falsifier windows recomputed from residues only ----------
print('=== second method: window inputs recomputed from n mod 3^(2p+1) only')
for n, f in [(F1_FALS, 4)] + [(x, 1) for x in F0_FALS]:
    p = first2(n)
    m = 3 ** (2 * p + 1)
    r = n % m
    n0r = r % 3 ** p
    wr = (r - n0r) // 3 ** p
    Ar = f * n0r ** 3
    Br = (f * n0r * n0r * wr) % 3 ** (p + 1)
    sim = simulate(n, f)
    assert Ar % 3 ** (2 * p + 1) == sim['A'] % 3 ** (2 * p + 1)
    assert Br == sim['B'] % 3 ** (p + 1)
    # re-run the window automaton from residues; compare to full simulation
    da, db = digits3(Ar), digits3(Br)
    k = 0
    outs = []
    for i in range(0, 2 * p + 2):
        t = (da[i] if i < len(da) else 0)
        if i >= p + 1:
            t += db[i - (p + 1)] if i - (p + 1) < len(db) else 0
        if i == 2 * p + 1:
            t += 1            # C-seed
        if i == 3 * p:
            t += 2            # D-seed
        t += k
        outs.append(t % 3)
        k = t // 3
    assert outs == sim['digits'][:2 * p + 2], (n, outs, sim['digits'][:2 * p + 2])
    print('   n=%d f=%d: residue-only reconstruction of cols 0..%d matches full simulation: PASS' % (n, f, 2 * p + 1))
