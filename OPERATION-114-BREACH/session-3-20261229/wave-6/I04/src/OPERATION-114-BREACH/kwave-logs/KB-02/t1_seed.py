"""KB-02 TASK 1: the expansion + the SEED LAW, complete case analysis.

Cases:
 (P0) p = 0  (n = 2 mod 3): d0(f n^3) = n mod 3 = 2  ->  f n^3 NOT quiet. Dead.
 (DIV) 3 | n: n = 3^a m. quiet(f n^3) <=> quiet(f m^3); first2(n) = a + first2(m);
       digits of f n^3 = digits of f m^3 shifted by 3a; in n's own decomposition
       the seed is DELAYED to column p+1+2a (v3(B) = 2a, digit 2a of B = 2).
 (UNIT) v3(n) = 0, p >= 1: n0 = 1 mod 3, w = 2 mod 3, and the seeds are FORCED:
       b0 = f n0^2 w = 2 mod 3, c0 = f n0 w^2 = 1 mod 3, d0 = f w^3 = 2 mod 3
       (both f=1 and f=4: the seed triple (2,1,2) at columns (p+1, 2p+1, 3p)).
Also: mod-9/27 survivor corroboration; the n = 7 mod 9 class dies exactly at the
p=1 seed column (the machine explains the mod-9 survivor structure).
"""
import random
from wm import *

rng = random.Random(20240601)

# ---- (1) expansion identity, bigint, both f ----
cnt = 0
for _ in range(20000):
    n = rng.randrange(2, 10 ** 120)
    if quiet(n):
        continue
    for f in (1, 4):
        p, n0, w, A, B, C, D = streams(n, f)
        assert f * n ** 3 == A + B * 3 ** (p + 1) + C * 3 ** (2 * p + 1) + D * 3 ** (3 * p)
    cnt += 1
print('[T1.1] expansion identity, 20000 random n in [2,10^120] x f in {1,4} (=%d identities): PASS' % (2 * cnt))

# ---- (2) p=0 case dead ----
c2 = 0
for n in range(1, 300001):
    if n % 3 == 2:
        assert (4 * n ** 3) % 3 == 2 and (n ** 3) % 3 == 2
        c2 += 1
print('[T1.2] p=0 dead: all %d n <= 3e5 with n = 2 mod 3 have d0(f n^3) = 2: PASS' % c2)

# ---- (3) members: forced seeds (unit) / delayed seed (divisible) ----
mem4 = [n for n in range(1, 2000001) if quiet(4 * n ** 3)]
mem1 = [n for n in range(1, 2000001) if quiet(n ** 3)]
print('[T1.3] brute-force members <= 2e6: |F1| = %d, |F0| = %d' % (len(mem4), len(mem1)))
# the smallest NON-QUIET F1 member is the falsifier 871070230939 (brief: census to 3^27);
# add it + two clean family members so the f=4 unit case has real witnesses
F1_BIG = [871070230939, 871070230939 * (3 ** 78 + 1), 871070230939 * (3 ** 100 + 1)]
for n in F1_BIG:
    assert not quiet(n) and quiet(4 * n ** 3)
mem4x = mem4 + F1_BIG
for f, mem in ((4, mem4x), (1, mem1)):
    cu = cq = cd = 0
    for n in mem:
        if quiet(n):
            continue                      # no window at all (quiet member)
        p, n0, w, A, B, C, D = streams(n, f)
        a = v3(n)
        if a == 0:
            # unit case: forced seed triple
            assert n0 % 3 == 1 and w % 3 == 2
            assert B % 3 == 2 and C % 3 == 1 and D % 3 == 2
            cu += 1
        else:
            m = n // 3 ** a
            # shift isomorphism
            assert quiet(f * m ** 3)
            assert first2(n) == a + first2(m)
            dm, dn = digits3(f * m ** 3), digits3(f * n ** 3)
            assert dn[:3 * a] == [0] * (3 * a) and dn[3 * a:] == dm
            # delayed seed in n's own decomposition
            assert v3(B) == 2 * a and v3(C) == a and (B // 3 ** (2 * a)) % 3 == 2
            # seed column for n is p+1+2a  (= 3a + (q+1), q = first2(m))
            q = first2(m)
            assert (B // 3 ** (2 * a)) % 3 == (f * (m % 3 ** q) ** 2 * ((m - m % 3 ** q) // 3 ** q)) % 3
            if q is None:
                cq += 1
            else:
                cd += 1
    print('   f=%d: unit members %d with forced seed (2,1,2) at (p+1,2p+1,3p): PASS; '
          '3-divisible members %d (of which %d with quiet core m): shift+delayed-seed law PASS'
          % (f, cu, cd + cq, cq))

# ---- (4) mod 9 / mod 27 survivor structure, machine corroboration ----
surv9 = [u for u in range(9) if u % 3 and quiet((4 * u ** 3) % 9)]
surv27 = [u for u in range(27) if u % 3 and quiet((4 * u ** 3) % 27)]
print('[T1.4] units u with 4u^3 quiet mod 9: %s ; mod 27: %s' % (sorted(surv9), sorted(surv27)))
assert sorted(surv9) == [1, 4, 7] and sorted(surv27) == [1, 4, 10, 13, 19, 22]
# the p=1 window machine: every n = 7 mod 9 (first2 = 1) dies exactly at seed column p+1 = 2
n7 = 0
for n in range(1, 200000):
    if n % 9 == 7:
        assert first2(n) == 1
        sim = simulate(n, 4)
        assert death_column(sim) == 2
        n7 += 1
print('   all %d n = 7 mod 9 (n <= 2e5): first2 = 1 and 4n^3 dies EXACTLY at seed column p+1 = 2: PASS' % n7)

# ---- (5) forced carry at the seed column (unit members) ----
nfc = 0
for f, mem in ((4, mem4x), (1, mem1)):
    for n in mem:
        if quiet(n) or v3(n) != 0:
            continue
        sim = simulate(n, f)
        p = sim['p']
        r = sim['recs'][p + 1]
        assert r['kin'] == 0, 'no carry can enter the seed column'
        assert r['parts'][0] in (1, 2) and r['kout'] == 1 and r['d'] in (0, 1)
        assert sim['carries'][p + 2] == 1
        nfc += 1
print('[T1.5] forced carry: all %d unit members (f in {1,4}): k_{p+1} = 0, a_{p+1} in {1,2}, '
      'carry 1 ALWAYS injected into column p+2: PASS' % nfc)
