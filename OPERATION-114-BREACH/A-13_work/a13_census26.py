# a13_census26.py — extended census to 3^26 (F0 and F1), with fixed count-law check
# and full case-(b) family classification.
# Tree T_t(F) = units u mod 3^t with F*u^3 quiet on digits 0..t-1.
# Gate law (proved): T_{t+1} = {r + j*3^t : r in T_t, digit_t(F*r^3) <= 1};
# |T_t| = 3*2^(t-2) for t >= 2.  (The 'False' in a13_census.log was an off-by-one
# in the CHECK line only; counts [1,3,6,12,24,...] match the law exactly.)
import sys, time
sys.path.insert(0, "/home/z/breach-reports/A-13_work")
from a13_lib import quiet, supp2, adj_ones, tri, span, first2
from array import array

def sieve(F, tmax):
    T = array('q', [1])
    counts = [1]
    for t in range(1, tmax):
        p3 = 3**t
        newT = array('q')
        ap = newT.append
        for r in T:
            v = F*r*r*r
            if (v // p3) % 3 <= 1:
                ap(r); ap(r+p3); ap(r+2*p3)
        T = newT
        counts.append(len(T))
    return T, counts

def census(F, tmax, tag):
    t0 = time.time()
    T, counts = sieve(F, tmax)
    # counts[i] = |T_{i+1}|; law: |T_s| = 3*2^(s-2) for s = 2..tmax
    law = all(counts[s-1] == 3*2**(s-2) for s in range(2, tmax+1))
    print(f"[{tag}] |T_s| = 3*2^(s-2) for s=2..{tmax}: {law}; "
          f"|T_{tmax}| = {len(T)} (= 3*2^{tmax-2} = {3*2**(tmax-2)})")
    assert len(T) == 3*2**(tmax-2)
    p3 = 3**tmax
    cores = []
    for u in T:
        w = (F*u*u*u) // p3
        while w:
            if w % 3 == 2:
                break
            w //= 3
        else:
            cores.append(u)
    print(f"[{tag}] sieve+global check: {time.time()-t0:.1f}s; unit cores < 3^{tmax}: {len(cores)}")
    return cores

def op_shape(m):
    """Factor m (after stripping 3s) into (3^j+1) factors, j>=1, greedy by size."""
    while m % 3 == 0:
        m //= 3
    js = []
    while m > 1:
        j = 1
        found = False
        while 3**j + 1 <= m:
            if m % (3**j + 1) == 0:
                m //= 3**j + 1
                js.append(j)
                found = True
                break
            j += 1
        if not found:
            return False, js
    return True, js

TMAX = 26
B = 3**TMAX
print(f"=== F0 census (F=1) to 3^{TMAX} = {B} ===")
F0c = census(1, TMAX, "F0")
F0nq = [u for u in F0c if not quiet(u)]
print(f"F0 unit cores: {len(F0c)}; NON-QUIET cores: {F0nq}")
for m in F0nq:
    A = adj_ones(m**3)
    print(f"   m = {m} = {tri(m)}_3: m^3 has {len(A)} adjacent-1 pairs (first col {A[0]}); "
          f"4m^3 has 2: {not quiet(4*m**3)}; supp2(4m^3)==adjacent-1 pairs: {supp2(4*m**3)==A}")
ok = all((not quiet(4*m**3)) and adj_ones(m**3) for m in F0nq)
print(f"CASE (a) < 3^{TMAX}: {len(F0nq)} non-quiet F0 cores, ALL with 4m^3 containing a 2 "
      f"via LEMMA Q: {ok}")
tot = sum(len(range(0, 0)) or 0 for _ in [])  # placeholder
tot = 0
for u in F0c:
    v = u
    while v < B:
        tot += 1
        v *= 3
print(f"F0 members < 3^{TMAX}: {tot};  new cores in [3^24, 3^26): "
      f"{len([u for u in F0c if u >= 3**24])} (all quiet: "
      f"{all(quiet(u) for u in F0c if u >= 3**24)})")

print(f"\n=== F1 census (F=4) to 3^{TMAX} ===")
F1c = census(4, TMAX, "F1")
F1nq = [u for u in F1c if not quiet(u)]
print(f"F1 unit cores: {len(F1c)}; NON-QUIET cores (L1 violators): {F1nq if F1nq else 'NONE'}")
cb = [u for u in F1c if not quiet(u**3)]
print(f"CASE (b) family: F1 cores with NON-QUIET cubes: {len(cb)}; "
      f"all quiet: {all(quiet(u) for u in cb)}; all == 0 mod 4: {all(u % 4 == 0 for u in cb)}")
bad = []
for u in cb:
    okshape, js = op_shape(u // 4)
    if not okshape:
        bad.append(u)
    print(f"   n = {u}: n/4 = {tri(u//4)}_3, OP-factorization of n/4: ok={okshape}, "
          f"shifts={sorted(js)}")
print(f"   case-(b) cores NOT of the form 4*prod(3^j+1): {bad if bad else 'NONE'}")
tot1 = 0
for u in F1c:
    v = u
    while v < B:
        tot1 += 1
        v *= 3
print(f"F1 members < 3^{TMAX}: {tot1}")
print(f"\nGT-F0 freeze to 3^{TMAX}: non-quiet F0 cores = {F0nq}")
print(f"GT-F1 empty-freeze to 3^{TMAX}: non-quiet F1 cores = {F1nq if F1nq else 'NONE'}")
