# kb12_excl_ext.py — KB-12: EXTENSION of the EXCL sweep to v = 3000 (exponents ≤ 9001).
# Same two methods as kb12_excl.py; chunk v = 2001..3000 only (the 1..2000 run is
# banked in kb12_excl.log). Receipts appended to kb12_excl_ext.log.
import sys, time, math
sys.path.insert(0, "/home/z/breach-reports/K-work/KB-12")
from kb12_lib import quiet, first2, digit_mod, first2_mod, log

W = "/home/z/breach-reports/K-work/KB-12"
LOG = open(f"{W}/kb12_excl_ext.log", "w")
t0 = time.time()
def out(*a):
    log(*a); print(*a, file=LOG, flush=True)

V0, V1 = 2001, 3000
n0 = n1 = 0
maxf0 = maxf1 = -1
rec0, rec1 = [], []
for v in range(V0, V1 + 1):
    X0 = 4 ** (3 * v)
    X1 = 4 ** (3 * v + 1)
    assert not quiet(X0), f"L0-EXCL VIOLATION at v={v}"
    n0 += 1
    assert not quiet(X1), f"L1-EXCL VIOLATION at v={v}"
    n1 += 1
    assert not quiet(4 ** v)   # ladder: no new quiet bases
    g0, g1 = first2(X0), first2(X1)
    assert g0 >= 0 and g1 >= 0
    if g0 > maxf0: maxf0 = g0; rec0.append((g0, v, 3*v))
    if g1 > maxf1: maxf1 = g1; rec1.append((g1, v, 3*v+1))
    assert first2_mod(3 * v, g0 + 2) == g0, v
    assert first2_mod(3 * v + 1, g1 + 2) == g1, v
out(f"[EXT] L0-EXCL v = {V0}..{V1}: {n0} PASS; L1-EXCL (incl. all v): {n1} PASS "
    f"— cumulative v ≤ {V1}: exponents ≤ {3*V1+1}")
out(f"[EXT] deepest first2 in extension: face 4^(3v): {maxf0} {rec0}; "
    f"face 4^(3v+1): {maxf1} {rec1}")
out(f"[EXT] runtime {time.time()-t0:.1f}s; ZERO violations, ZERO method mismatches")
LOG.close()
