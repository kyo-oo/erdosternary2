#!/usr/bin/env python3
# ka03_falsifier.py — KA-03 task 3: falsifier family c*(3^j+1), j = 78..85.
# Three independent methods:
#  (1) direct bigint: full ternary scan of 4m^3.
#  (2) digitwise modular: d_p(4m^3) = ((4*(m mod 3^{p+1})^3 mod 3^{p+1}) // 3^p) % 3
#      — never forms 4m^3.
#  (3) structural: 4m^3 = (4c^3)*(3^j+1)^3 and (3^j+1)^3 = 3^{3j}+3^{2j+1}+3^{j+1}+1,
#      so 4m^3 = four copies of 4c^3 at offsets {0, j+1, 2j+1, 3j}; for j >= span(4c^3)+2
#      the copies are digit-disjoint => quiet iff 4c^3 quiet.  m = c*3^j + c has two
#      disjoint digit copies of c (j > span(c)) => m not quiet since c not quiet.
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KA-03")
from ka03_lib import P3, quiet, digs, span, tri, first2

LOG = open("/home/z/breach-reports/K-work/KA-03/falsifier.log", "w")
def log(*a):
    print(*a, flush=True)
    print(*a, file=LOG, flush=True)

t0 = time.time()
c = 871070230939

# --- core facts about c ---
Ec = 4 * c * c * c
assert quiet(Ec), "4c^3 must be quiet"
assert not quiet(c), "c itself must NOT be quiet"
Sc = span(Ec)
log(f"c = {c} = {tri(c)}_3   (span {span(c)} trits, first2 at {first2(c)})")
log(f"4c^3 quiet: True (bigint scan); span(4c^3) = {Sc}")
# method 2 on c itself
ok2 = all(((4 * (c % P3[p+1])**3) % P3[p+1]) // P3[p] % 3 <= 1 for p in range(Sc + 1))
log(f"4c^3 quiet by digitwise-modular method: {ok2}")
log(f"clean threshold: copies disjoint iff j >= span(4c^3)+2 = {Sc+2}")

# verify the shift-cube identity once (exact)
for j in (5, 78, 85):
    assert P3[j]*0 + (P3[j] + 1)**3 == P3[3*j] + P3[2*j+1] + P3[j+1] + 1
log("identity (3^j+1)^3 = 3^{3j} + 3^{2j+1} + 3^{j+1} + 1: verified for j in {5,78,85}")

def digitwise_quiet(m, sp):
    """d_p(4m^3) for p=0..sp via modular extraction; returns (all<=1, first bad p)."""
    for p in range(sp + 1):
        d = ((4 * (m % P3[p+1])**3) % P3[p+1]) // P3[p] % 3
        if d == 2:
            return False, p
    return True, -1

log("\nj\t4m^3 quiet (bigint)\t4m^3 quiet (modular)\tm not quiet\tspan(4m^3)\tstructural applies")
allpass = True
for j in range(78, 86):
    m = c * (P3[j] + 1)
    E = 4 * m * m * m
    q1 = quiet(E)
    sp = span(E)
    q2, bad = digitwise_quiet(m, sp)
    nq = not quiet(m)
    struct = j >= Sc + 2
    # structural cross-receipt: trit support of E must equal union of 4 shifted supports of Ec
    suppE = {p for p, d in enumerate(digs(E)) if d}
    suppEc = {p for p, d in enumerate(digs(Ec)) if d}
    suppExpect = suppEc | {p + j + 1 for p in suppEc} | {p + 2*j + 1 for p in suppEc} | {p + 3*j for p in suppEc}
    disjoint_ok = (suppE == suppExpect)
    log(f"{j}\t{q1}\t{q2}\t{nq}\t{sp}\tj>=Sc+2: {struct}, support-disjoint-copies: {disjoint_ok}")
    allpass &= (q1 and q2 and nq and (not struct or disjoint_ok))
assert allpass
log("\nALL j = 78..85: 4m^3 quiet by BOTH methods; m itself NOT quiet; "
    "trit support of 4m^3 == four disjoint shifted copies of 4c^3 (no carries).")
log(f"total time {time.time()-t0:.0f}s")
