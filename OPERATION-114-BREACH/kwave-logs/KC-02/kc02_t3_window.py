"""KC-02 TASK 3 — THE QUIET-DETECTION PARADOX: window machine on 562.
562 is NOT quiet (first2 = 2) but 562^3 IS quiet. We derive the full
seed/absorption structure of the four-stream window machine on n = 562
(F0 version, f = 1), locate the forced-zero window [p+2, 2p] = [4, 4],
and validate the machine on this NON-power core (cross-check for the KB
division): independent simulator + cross-check against KB-02's wm.py +
the mod-81 survivor law for the p = 2 unit class.
"""
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-02')
sys.path.insert(0, '/home/z/breach-reports/K-work/KB-02')
from kc02_lib import digits3, from_digits3, to_str3, quiet, first2, twos, span, supp
import wm as kb02_wm   # cross-seat second method (KB-02's simulator)

n = 562
print('=== TASK 3: window machine on 562 (F0, f = 1) ===')
print('562 = %s _3 : NOT quiet; first2(562) = p = %d; 562^3 quiet = %s'
      % (to_str3(n), first2(n), quiet(n ** 3)))

# ---- 3.1 the p-decomposition (my own, first principles) ----
p = first2(n)
n0 = n % 3 ** p
w = (n - n0) // 3 ** p
print('\nn = n0 + 3^p*w with p = %d: n0 = %d (=%s_3), w = %d (w mod 3 = %d, w mod 9 = %d)'
      % (p, n0, to_str3(n0), w, w % 3, w % 9))
assert n0 == n % 3 ** p and n == n0 + 3 ** p * w
assert quiet(n0) and w % 3 == 2 and n % 3 == 1
print('n0 is quiet, n == 1 mod 3 (3-free unit core), w == 2 mod 3: OK')
print('n0 forced for p = 2 unit members: n0 in {1, 4} (quiet and == 1 mod 3, n0 < 9);',
      '562 has n0 = 4')

# ---- 3.2 the four streams ----
A = n0 ** 3; B = n0 ** 2 * w; Cc = n0 * w ** 2; D = w ** 3
print('\nfour streams of n^3 = A + B*3^(p+1) + C*3^(2p+1) + D*3^(3p):')
print('  A = n0^3 = %d = %s _3 (span %d)' % (A, to_str3(A), span(A)))
print('  B = n0^2*w = %d = %s _3' % (B, to_str3(B)))
print('  C = n0*w^2 = %d' % Cc)
print('  D = w^3 = %d' % D)
print('  stream entry columns: A at 0, B at %d, C at %d, D at %d' % (p + 1, 2 * p + 1, 3 * p))
print('FORCED SEEDS (n0 == 1, w == 2 mod 3 => any 3-free unit F0 member):')
print('  b0 = B mod 3 = %d at column p+1 = %d' % (B % 3, p + 1))
print('  c0 = C mod 3 = %d at column 2p+1 = %d' % (Cc % 3, 2 * p + 1))
print('  d0 = D mod 3 = %d at column 3p = %d' % (D % 3, 3 * p))
assert (B % 3, Cc % 3, D % 3) == (2, 1, 2)
print('  forced seed triple (2, 1, 2) at columns (3, 5, 6): VERIFIED')

# ---- 3.3 column-by-column machine (my simulator) ----
da, db, dc, dd = (digits3(x) for x in (A, B, Cc, D))
N = n ** 3
dN = digits3(N)
out, carries, recs = [], [], []
g = 0
for i in range(len(dN) + 2):
    parts = []
    if i < len(da):
        parts.append(('a%d' % i, da[i]))
    if i >= p + 1 and i - (p + 1) < len(db):
        parts.append(('b%d' % (i - (p + 1)), db[i - (p + 1)]))
    if i >= 2 * p + 1 and i - (2 * p + 1) < len(dc):
        parts.append(('c%d' % (i - (2 * p + 1)), dc[i - (2 * p + 1)]))
    if i >= 3 * p and i - 3 * p < len(dd):
        parts.append(('d%d' % (i - 3 * p), dd[i - 3 * p]))
    t = sum(v for _, v in parts) + g
    recs.append((i, parts, g, t, t % 3, t // 3))
    out.append(t % 3)
    g = t // 3
assert from_digits3(out) == N and out[:len(dN)] == dN and all(x == 0 for x in out[len(dN):])
print('\ncolumn machine reconstructed 562^3 exactly (assert passed)')
print('columns 0..%d of 562^3:' % (3 * p + 4))
for (i, parts, kin, t, dval, kout) in recs[:3 * p + 5]:
    tag = ''
    if i == p + 1:
        tag = '<== SEED column (forced +2 enters)'
    if p + 2 <= i <= 2 * p:
        tag = '<== WINDOW [p+2, 2p] = [4, 4]'
    if i == 2 * p + 1:
        tag = '<== C-seed +1 enters'
    if i == 3 * p:
        tag = '<== D-seed +2 enters'
    print('  col %2d: %s + k_in=%d = %2d -> digit %d, k_out=%d %s'
          % (i, ' '.join('%s=%d' % kv for kv in parts) if parts else '(nothing)', kin, t, dval, kout, tag))

# ---- 3.4 the forced-zero window ----
print('\n--- the forced-zero window [p+2, 2p] = [%d, %d] ---' % (p + 2, 2 * p))
print('A-window digits a[%d..%d] = %s'
      % (p + 2, 2 * p, [da[i] if i < len(da) else 0 for i in range(p + 2, 2 * p + 1)]))
print('B-window digits b[%d..%d] = %s'
      % (1, p - 1, [db[j] if j < len(db) else 0 for j in range(1, p)]))
print('span(A) = span(n0^3) = %d = p+2 exactly => A is FORCED ZERO on the whole window [4,4]' % span(A))
print('  (n0 = 4 is forced for p = 2 unit members that survive the seed column,')
print('   since n0 = 1 gives A = 1 and then the seed column has t = 0+2 = 2 = DEATH)')
print('562 window tally: a4 + b1 + carry = 0 + 0 + 1 = 1 -> output digit 1, carry ABSORBED')
i4 = recs[4]
assert len(da) == 4 and i4[1] == [('b1', 0)] and i4[2] == 1 and i4[3] == 1 and i4[4] == 1 and i4[5] == 0
assert len(da) == p + 2  # span(A) = p+2: A contributes NOTHING on the window
print('=> column 4 of 562^3 (=1) is a PURE-CARRY column: the only input is the +1 carry')
print('   injected at the seed column 3; it is absorbed exactly inside the forced-zero')
print('   window (span(A) = p+2 = 4 forces a[i] = 0 for all i >= 4). VERIFIED.')
print('full low-digit receipt of 562^3, columns 0..8:', dN[:9])
print('  d3 = 1 (seed 2 + a3 2 = 4 -> 1, carry 1), d4 = 1 (window absorbs),')
print('  d5 = 0 (b2 2 + c0 1 = 3 -> 0, carry 1), d6 = 1 (d0 2 + c1 1 + carry 1 = 4 -> 1, carry 1)')

# ---- 3.5 cross-check with KB-02's independent simulator ----
sim = kb02_wm.simulate(n, 1)
assert sim['p'] == p and sim['n0'] == n0 and sim['w'] == w
assert sim['A'] == A and sim['B'] == B and sim['C'] == Cc and sim['D'] == D
assert sim['digits'][:len(dN)] == dN
print('\ncross-check vs KB-02 wm.simulate(562, 1): p, n0, w, A, B, C, D and all digits AGREE')

# ---- 3.6 the window is shared by the whole clean family ----
print('\n--- family sharing: m = 562*(3^j+1) has the SAME window (m == 562 mod 3^(2p+2) = 243) ---')
for j in (19, 20, 21, 24):
    m = n * (3 ** j + 1)
    assert m % 3 ** (2 * p + 2) == n % 3 ** (2 * p + 2)
    sim2 = kb02_wm.simulate(m, 1)
    assert sim2['digits'][:2 * p + 2] == sim['digits'][:2 * p + 2]
    assert first2(m) == p
    print('  j = %2d: m == 562 mod 243, first2(m) = 2, output columns 0..5 identical: OK' % j)

# ---- 3.7 mod-81 survivor law for p = 2 unit members ----
print('\n--- survivor law for the p = 2 unit class (window machine at mod 81) ---')
print('p = 2 unit member n = 4 + 9w, w == 2 mod 3. w mod 9 in {2, 5, 8}:')
print('  B = n0^2*w = 16w; b1 = digit 1 of B: w%9=2 -> B%9=5 -> b1=1 -> window tally 0+1+1=2 DEATH')
print('                                              w%9=5 -> B%9=8 -> b1=2 -> tally 3 SUSTAIN')
print('                                              w%9=8 -> B%9=2 -> b1=0 -> tally 1 ABSORB')
print('  => n mod 81 in {22 (DEATH), 49 (sustain), 76 (absorb)}; survivors must be = 49 or 76 mod 81')
print('  562 mod 81 =', 562 % 81, '(absorb class) ; 61933 mod 81 =', 61933 % 81, '(sustain class)')
print('  seed column also forces n0 = 4 (class 22 mod 27); class 19 mod 27 (n0 = 1) dies at the seed column')

# exhaustive census of ALL p = 2 unit F0 members below 3^11 (covers 562 AND 61933):
LIM = 3 ** 11
surv = []
for x in range(1, LIM):
    if x % 3 == 1 and first2(x) == 2 and quiet(x ** 3):
        surv.append(x)
print('\ncensus: all n < 3^11 = %d with n == 1 mod 3, first2(n) = 2, n^3 quiet: %d values'
      % (LIM, len(surv)))
print('  values:', surv)
cls = {}
for x in surv:
    cls.setdefault(x % 81, []).append(x)
print('  mod-81 classes:', {k: len(v) for k, v in cls.items()})
assert set(cls) <= {49, 76}, 'survivor classes must be subset of {49, 76} mod 81'
print('  all survivors in {49, 76} mod 81: VERIFIED (no 22 mod 81, no other class)')
print('  class 76 (absorb): 562 ; class 49 (sustain): 61933' if set(cls) == {49, 76} else '')
# and every survivor's window is the 562 window (A = 64) with b1 in {0, 2}:
for x in surv:
    ppx = first2(x)
    assert ppx == 2
    xx0 = x % 9
    assert xx0 == 4
print('  every survivor has n0 = 4, hence A = 64 = 2101_3 (forced-zero window): VERIFIED')

# class 19 mod 27 (n0 = 1) dies at the SEED column (t = 0 + 2 + 0 = 2 at column 3):
died = 0
for x in range(1, LIM):
    if x % 27 == 19 and x % 3 == 1 and first2(x) == 2:
        dsx = digits3(x ** 3)
        assert len(dsx) > 3 and dsx[3] == 2, ('class-19 seed death failed', x)
        died += 1
print('  class 19 mod 27 (n0 = 1, A = 1): all %d values below 3^11 have digit 2 at column 3'
      ' of n^3 (seed-column death): VERIFIED' % died)
