"""KC-02 TASK 4 + 5 — THE 562-TREE CENSUS below 3^30 and the POWER-OF-2 CHECK.

Census target: every F0 member n < 3^30 of the form n = 562 * prod(3^{j_i}+1) * 3^a.
Method A (definition-driven): enumerate VALID-GAP shift chains (j1 >= T = 19,
j_{k+1} >= M_k + 1) with value < 3^30 -> expected 46 members, each verified.
Method B (exhaustive, honest): enumerate ALL multisets of shifts j >= 1 with
562*prod(3^{j_i}+1) < 3^30 (which forces sum(j_i) <= 24 since 562 > 3^5) and all
3^a multiples, test cube-quietness directly -> must equal Method A's set.
Method C (doubling scan): 2^b multiples of every base (j = 0 factors), b >= 1,
value < 3^30 -> no additional members.
Power-of-2: 562 = 2*281, 281 prime, so 281 | every 562-descendant -> never a 2-power.
"""
import sys
from collections import Counter
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-02')
from kc02_lib import (digits3, to_str3, quiet, first2, twos, span, supp, v2, v3,
                      gen_multisets)
import sympy

C = 562
B30 = 3 ** 30
M = 18           # span(562^3), Task 1
T = 19           # = M+1 exact threshold, Task 1

# ---------- TASK 5: 281 prime, two methods ----------
def is_prime_trial(x):
    if x < 2:
        return False
    d = 2
    while d * d <= x:
        if x % d == 0:
            return False
        d += 1
    return True

assert is_prime_trial(281) and sympy.isprime(281)
assert C == 2 * 281 and sympy.factorint(C) == {2: 1, 281: 1}
print('=== TASK 5: 562 = 2*281, 281 PRIME (trial division + sympy.isprime) ===')
print('281 | 562 | 3^a*562*prod(3^j+1) for every a and shift list => every')
print('562-descendant is divisible by the odd prime 281 => NEVER a power of 2')
print('(clean or colliding, any depth, with or without extra 2^b factors).')

# ---------- TASK 4A: valid-gap enumeration ----------
print('\n=== TASK 4A: valid-gap (clean-chain) members below 3^30 ===')
members = {}   # value -> (a, shifts tuple)

def add(a, shifts, val):
    assert val < B30
    members[val] = (a, tuple(shifts))

for a in range(0, 31):                     # depth 0: 3^a * 562
    v = C * 3 ** a
    if v < B30:
        add(a, [], v)

def chains(shifts, val, Mk):               # depth >= 1: clean chain law
    j = Mk + 1                             # exact threshold for next shift
    while True:
        base = val * (3 ** j + 1)
        if base >= B30:
            break
        for a in range(0, 31):
            v = base * 3 ** a
            if v >= B30:
                break
            add(a, list(shifts) + [j], v)
        chains(list(shifts) + [j], base, 3 * j + Mk)
        j += 1

chains([], C, M)
print('valid-gap member count below 3^30:', len(members))
d0 = sum(1 for (a, s) in members.values() if len(s) == 0)
d1 = sum(1 for (a, s) in members.values() if len(s) == 1)
print('  depth-0 (3^a*562):', d0, '  depth-1 (3^a*562*(3^j+1), j >= 19):', d1,
      '  depth >= 2: 0 (j2 >= 76 => value >= 3^95)')

# ---------- per-member verification ----------
print('\nper-member verification (all %d):' % len(members))
L = 6   # span(562), Task 1
d562 = digits3(C)
all_ok = True
for v in sorted(members):
    a, shifts = members[v]
    base = C
    for j in shifts:
        base *= 3 ** j + 1
    assert v == base * 3 ** a
    cube = v ** 3
    q = quiet(cube)
    assert q, ('valid-gap member not in F0!', v)
    nq = quiet(v)
    assert not nq, ('member is quiet!', v)
    assert v % 281 == 0
    assert v & (v - 1) != 0, ('power of 2!', v)   # 281 | v anyway
    # digit-copy disjointness: copies of 562's digits at a + sigma_S for all subsets S
    sigs = set()
    for mask in range(1 << len(shifts)):
        s = sum(shifts[i] for i in range(len(shifts)) if mask >> i & 1)
        sigs.add(a + s)
    cols = Counter()
    for s0 in sigs:
        for pos, d in enumerate(d562):
            if d:
                cols[s0 + pos] += 1
    disjoint = max(cols.values()) == 1
    f2 = first2(v)
    # precise check: v's digits on the copy blocks equal 562's digits
    dv = digits3(v)
    match = all(dv[s0 + pos] == d for s0 in sigs for pos, d in enumerate(d562))
    assert f2 == a + 2, ('first2 not at lowest copy lowest 2', v, a, shifts)
    all_ok = all_ok and disjoint and match and q and (not nq)
    print('  a=%2d shifts=%-8s n=%25d  F0:%s non-quiet:%s first2=%d 281|n:%s 2pow:no  copies-disjoint:%s digits-copies-exact:%s'
          % (a, str(list(shifts)), v, q, (not nq), f2, v % 281 == 0, disjoint, match))
assert all_ok
print('ALL %d valid-gap members: in F0, non-quiet, 281 | n, not 2-powers, digit-copy'
      ' structure exact (copies at a+subset-sums, disjoint, digits verbatim): VERIFIED' % len(members))

# ---------- TASK 4B: exhaustive multiset scan ----------
print('\n=== TASK 4B: EXHAUSTIVE scan — all shift multisets with value < 3^30 ===')
ms = gen_multisets(24, 24)
print('multisets of shifts j >= 1 with sum <= 24 (necessary: 562*3^sum <= value < 3^30):',
      len(ms))
found = {}
tested = 0
for shifts in ms:
    base = C
    for j in shifts:
        base *= 3 ** j + 1
    if base >= B30:
        continue
    for a in range(0, 31):
        v = base * 3 ** a
        if v >= B30:
            break
        tested += 1
        if quiet(v ** 3):
            found[v] = (a, shifts)
print('tested (multiset, a) products:', tested, ' F0 members found:', len(found))
same = set(found) == set(members)
print('exhaustive F0 set == valid-gap F0 set:', same)
if not same:
    print('  EXTRA members:', sorted(set(found) - set(members))[:10])
    print('  MISSING:', sorted(set(members) - set(found))[:10])
assert same
# non-quietness of ALL products (even non-members): the forest is entirely non-quiet?
nq_fail = []
for shifts in ms:
    base = C
    for j in shifts:
        base *= 3 ** j + 1
    if base >= B30:
        continue
    for a in range(0, 31):
        v = base * 3 ** a
        if v >= B30:
            break
        if quiet(v):
            nq_fail.append((v, a, shifts))
print('QUIET products (562*X below 3^30, any gaps):', len(nq_fail),
      ' => every 562-product below 3^30 is non-quiet (GT closure on this family):',
      len(nq_fail) == 0)

# ---------- TASK 4C: doubling scan (j = 0 factors) ----------
print('\n=== TASK 4C: doubling scan 2^b * base < 3^30, b >= 1 ===')
dbl_members = 0
dbl_tested = 0
for shifts in ms:
    base = C
    for j in shifts:
        base *= 3 ** j + 1
    if base >= B30:
        continue
    for b in range(1, 40):
        vb = base * 2 ** b
        if vb >= B30:
            break
        for a in range(0, 31):
            v = vb * 3 ** a
            if v >= B30:
                break
            dbl_tested += 1
            if quiet(v ** 3):
                dbl_members += 1
print('tested 2^b*3^a*562*prod(3^j+1) values:', dbl_tested,
      ' F0 members among them:', dbl_members, ' => zero:')

# ---------- summary ----------
print('\n=== CENSUS SUMMARY ===')
print('F0 members < 3^30 descending from 562 (any shift structure, any 3^a, any 2^b):',
      len(found) + dbl_members)
print('  = depth-0: %d values {3^a*562, a=0..24}' % d0)
byj = Counter()
for (a, s) in members.values():
    if s:
        byj[s[0]] += 1
print('  = depth-1 by j:', dict(sorted(byj.items())), ' total', d1)
print('all verified: cube quiet, non-quiet, 281 | n, none a power of 2.')
print('first falsifier of the family (clean): 562*(3^19+1) = 653190945016 ~ 9*c^4 =',
      9 * 562 ** 4, '(why shallow censuses were blind)')
