# kc06_t3_ladder.py — KC-06 TASK 3: the trivial 3-ladder law.
#   LAW: n in F0  <=>  3n in F0.  (3n)^3 = 27 n^3 = n^3 * 3^3: ternary digits of 27X are
#   the digits of X shifted left 3 columns (three trailing 0s); quiet(X) <=> quiet(27X).
#   Induction: n in F0 <=> 3^a n in F0 for all a >= 0  ==> WLOG strip all factors of 3.
#   Also: quiet(n) <=> quiet(3^a n) (member's own quietness is a property of the unit part).
# Machine receipts:
#   (i)  digit identity tri(27X) == tri(X) + [0,0,0] for all X < 10^5 + random big X;
#   (ii) exhaustive both-direction membership check for all n < 3^7;
#   (iii) quietness-preservation check for all members of the census at both depths;
#   (iv) ladder bookkeeping: |M| = sum over 3-free u of #{a >= 0 : 3^a u < 3^T}.
import sys, time, random
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-06")
from kc06_lib import tri, quiet

t0 = time.time()
WORK = "/home/z/breach-reports/K-work/KC-06"
LOG = open(f"{WORK}/kc06_t3_ladder.log", "w")
def log(*a):
    print(*a, flush=True)
    print(*a, file=LOG, flush=True)

# (i) exact digit-shift identity 27*X = X << 3 columns  (little-endian: prepend 3 zeros)
assert tri(0) == [0]
for X in range(1, 100000):
    assert tri(27 * X) == [0, 0, 0] + tri(X)
rng = random.Random(6114)
for _ in range(2000):
    X = rng.getrandbits(400)
    assert tri(27 * X) == [0, 0, 0] + tri(X)
log("(i) digit identity tri(27X) = [0,0,0]+tri(X): verified for ALL X < 10^5 and 2000 "
    "random 400-bit X  =>  quiet(X) <=> quiet(27X)  (0-trits are quiet)")

# (ii) exhaustive both-direction check, n < 3^7 = 2187
N = 3 ** 7
for n in range(1, N):
    qn, q3n = quiet(n ** 3), quiet((3 * n) ** 3)
    assert qn == q3n, n
log(f"(ii) exhaustive: for ALL n < 3^7 = {N}: quiet(n^3) <=> quiet((3n)^3): PASS "
    f"({sum(1 for n in range(1, N) if quiet(n**3))} members in range, ladder-consistent)")

# (iii) census receipts
for T, mfile in ((13, "f0_members13.txt"), (15, "f0_members15.txt")):
    P = 3 ** T
    M = [int(x) for x in open(f"{WORK}/{mfile}").read().split()]
    Mset = set(M)
    Ufile = [int(x) for x in open(f"{WORK}/f0_unit{T}.txt").read().split()]
    Uset = set(Ufile)
    # every member's unit part is a 3-free member
    for n in M:
        u = n
        while u % 3 == 0:
            u //= 3
        assert u in Uset and quiet(u ** 3), (T, n)
    # every ladder value of a 3-free member below the bound is in the list
    for u in Ufile:
        v = u
        while v < P:
            assert v in Mset, (T, v)
            v *= 3
    # quietness preservation along ladders
    for n in M:
        u = n
        while u % 3 == 0:
            u //= 3
        assert quiet(n) == quiet(u), (T, n)
    # (iv) bookkeeping
    expect = sum(1 for u in Ufile for a in range(20) if u * 3 ** a < P)
    assert expect == len(M), (T, expect, len(M))
    log(f"(iii/iv) depth 3^{T}: {len(M)} members = ladders of {len(Ufile)} 3-free units; "
        f"unit-part closure, ladder completeness, quietness preservation "
        f"quiet(3^a u) <=> quiet(u), count bookkeeping ({expect}): PASS")

log("\nTRIVIAL-LADDER LAW: n in F0 <=> 3n in F0 (cube digits shift by 3 columns); "
    "quiet(n) <=> quiet(3n). Hence F0 = {3^a * u : u 3-free F0 member}: the census of "
    "3-free units (kc06_t1) IS the complete F0 census.")
log(f"T3 DONE [{time.time()-t0:.0f}s]")
