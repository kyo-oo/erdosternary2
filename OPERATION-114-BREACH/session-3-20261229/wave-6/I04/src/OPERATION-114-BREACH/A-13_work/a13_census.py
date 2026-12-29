# a13_census.py — the A-13 census: sieve both survivor trees to 3^24.
# Tree T_t(F) = units u mod 3^t with F*u^3 quiet on digits 0..t-1.
# Gate law (proved, brute-verified): T_{t+1} = {r + j*3^t : r in T_t, digit_t(F*r^3) <= 1},
# |T_t| = 3*2^(t-2) for t >= 2.  Members of F(F) = naturals n with F*n^3 fully quiet;
# unit cores = u in T_tmax with F*u^3 fully quiet; members = core * 3^a.
# F0: case-(a) closure — every NON-QUIET core m must have 4*m^3 with a 2.
# F1: cross-check A-02 (100 quiet cores) + the case-(b) family classification.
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
    law = all(counts[t] == 3*2**(t-2) for t in range(2, tmax))
    print(f"[{tag}] |T_t| = 3*2^(t-2) for t=2..{tmax-1}: {law}; "
          f"|T_{tmax-1}| = {counts[-1]}, |T_{tmax}| = {len(T)}")
    # global check: full quietness of F*u^3
    p3 = 3**tmax
    cores = []
    for u in T:
        v = F*u*u*u
        w = v // p3
        dead = False
        while w:
            if w % 3 == 2:
                dead = True
                break
            w //= 3
        if not dead:
            cores.append(u)
    dt = time.time() - t0
    print(f"[{tag}] sieve+global check: {dt:.1f}s; unit cores < 3^{tmax}: {len(cores)}")
    return cores

print("=== F0 census (F=1) to 3^24 ===")
F0cores = census(1, 24, "F0")
F0nq = [u for u in F0cores if not quiet(u)]
print(f"F0 unit cores: {len(F0cores)}; NON-QUIET cores: {F0nq}")
ok = 0
for m in F0nq:
    m3 = m**3
    A = adj_ones(m3)
    good = (not quiet(4*m3)) and (supp2(4*m3) == A) and A != []
    ok += good
    print(f"   m = {m}: m quiet? {quiet(m)}; m^3 adjacent-1 pairs: {len(A)} "
          f"(first at col {A[0] if A else None}); 4m^3 has 2: {not quiet(4*m3)}; "
          f"supp2(4m^3)==adjacent-1 pairs: {supp2(4*m3) == A}")
print(f"CASE (a) CLOSURE < 3^24: {ok}/{len(F0nq)} non-quiet F0 cores have 4m^3 with a 2 "
      f"(via LEMMA Q: cube has adjacent 1s).  {'ALL PASS' if ok == len(F0nq) else 'FAIL'}")
# member count for the record
tot = 0
for u in F0cores:
    while u < 3**24:
        tot += 1
        u *= 3
print(f"F0 members < 3^24 (cores * 3^a): {tot}")

print("\n=== F1 census (F=4) to 3^24 ===")
F1cores = census(4, 24, "F1")
F1nq = [u for u in F1cores if not quiet(u)]
print(f"F1 unit cores: {len(F1cores)} (A-02 banked: 100); NON-QUIET cores (L1 violators): "
      f"{F1nq if F1nq else 'NONE'}")
cb = [u for u in F1cores if not quiet(u**3)]
print(f"CASE (b) family: F1 cores with NON-QUIET cubes: {len(cb)}")
print(f"   all quiet? {all(quiet(u) for u in cb)};  all divisible by 4? {all(u % 4 == 0 for u in cb)}")
for u in cb[:25]:
    q = u // 4
    v = 0
    w2 = u
    while w2 % 2 == 0:
        v += 1
        w2 //= 2
    print(f"   n = {u} = 4*{q}: n quiet={quiet(u)}, n/4 = {tri(q)}_3, "
          f"first2(n^3) = {first2(u**3)}, v2(n) = {v}")
tot1 = 0
for u in F1cores:
    while u < 3**24:
        tot1 += 1
        u *= 3
print(f"F1 members < 3^24: {tot1}")
print(f"\nSUMMARY: F0 non-quiet cores < 3^24: {F0nq}")
print(f"         F1 non-quiet cores < 3^24: {F1nq if F1nq else 'NONE (L1 holds to 3^24)'}")
