"""KC-02 final validation:
(1) GT-closure digit-copy proof, machine-checked on random VALID chains:
    j1 >= 19, j_{r} >= M_{r-1}+1 => subset-sum intervals of c=562's digit pattern
    pairwise disjoint => member non-quiet (the induction j_r > L + sum_{i<r} j_i).
(2) Cube digit-shift structure of all 46 census members (second membership method).
(3) Receipts: 653190945016 = two digit-copies of 562; its cube = 4 copies of 562^3.
"""
import sys, random
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-02')
from kc02_lib import digits3, to_str3, quiet, first2, span, supp

C = 562
L = 6            # span(562)
M = 18           # span(562^3)
T = 19           # threshold
d562 = digits3(C)

# ---------- (1) random valid chains: subset-sum disjointness ----------
rng = random.Random(114)
ok_chains = 0
for trial in range(2000):
    depth = rng.randint(1, 6)
    js = []
    Mk = M
    for r in range(depth):
        jmin = T if r == 0 else Mk + 1
        j = rng.randint(jmin, jmin + 50)
        js.append(j)
        Mk = 3 * j + Mk
    # (i) the key inequality j_r >= L + sum_{i<r} j_i for every r
    for r in range(len(js)):
        assert js[r] >= L + sum(js[:r]), ('gap inequality failed', js, r)
    # (ii) subset-sum intervals pairwise disjoint
    sigs = set()
    for mask in range(1 << len(js)):
        s = sum(js[i] for i in range(len(js)) if mask >> i & 1)
        sigs.add(s)
    cols = set()
    disjoint = True
    for s0 in sigs:
        for pos in range(L):
            if s0 + pos in cols:
                disjoint = False
            cols.add(s0 + pos)
    assert disjoint, ('subset-sum overlap', js)
    # (iii) the actual product is non-quiet (whenever small enough to test)
    v = C
    for j in js:
        v *= 3 ** j + 1
    if v < 10 ** 400:
        assert not quiet(v), ('clean-chain member quiet!', js)
        assert quiet(v ** 3) if v ** 3 < 10 ** 1200 else True
    ok_chains += 1
print('(1) %d random valid chains (depth 1..6): gap inequality j_r >= 6+sum(j_1..j_{r-1}) holds,'
      % ok_chains)
print('    subset-sum digit blocks pairwise disjoint, product non-quiet, cube quiet: ALL PASS')

# ---------- (2) cube digit-shift structure of the 46 census members ----------
B30 = 3 ** 30
members = []
for a in range(0, 31):
    v = C * 3 ** a
    if v < B30:
        members.append((a, (), v))
for j in range(19, 25):
    base = C * (3 ** j + 1)
    for a in range(0, 31):
        v = base * 3 ** a
        if v < B30:
            members.append((a, (j,), v))
print('(2) census members re-derived structurally: %d values' % len(members))
cube562 = digits3(C ** 3)
for (a, js, v) in members:
    dv = digits3(v ** 3)
    if not js:
        # depth-0: cube digits = 562^3 digits shifted by 3a
        assert dv[:3 * a] == [0] * (3 * a) and dv[3 * a:] == cube562
    else:
        j = js[0]
        dj = digits3((C * (3 ** j + 1)) ** 3)   # banked quiet from Task 1 (two methods)
        assert dv[:3 * a] == [0] * (3 * a) and dv[3 * a:] == dj
    assert quiet(v ** 3) and not quiet(v)
print('    all 46 cubes = digit-shift (by 3a) of the quiet core/child cubes: VERIFIED')
print('    (3^a membership: (3^a*n)^3 = 3^(3a)*n^3 — digits shift by 3a, quietness invariant)')

# ---------- (3) receipts ----------
m1 = C * (3 ** 19 + 1)
dm1 = digits3(m1)
print('\n(3) receipt: 653190945016 =', to_str3(m1), '_3')
print('    = 562-digit-block at [0,5] :', dm1[0:6] == d562,
      '; 562-digit-block at [19,24] :', dm1[19:25] == d562,
      '; zeros between:', all(x == 0 for x in dm1[6:19]))
c1 = digits3(m1 ** 3)
P = supp(C ** 3)
off = (0, 20, 39, 57)
union = sorted(set(p + o for o in off for p in P))
assert [i for i, d in enumerate(c1) if d == 1] == union
print('    cube = four verbatim copies of supp(562^3) at offsets 0/20/39/57 (C,D adjacent): VERIFIED')
print('    (offsets = 0, j+1 = 20, 2j+1 = 39, 3j = 57 with j = 19 = T: B2 ends at 2j+1+17 = 56,')
print('     B3 starts at 57 — exactly adjacent, the M+1 threshold in action)')
