# kg04_t2_fam.py — TASK 2 (family part): (B)-inheritance on the clean FOREST members of the
# four primitive cores (beyond any census bound): c*(3^j+1) for j in {T..T+3} (clean shifts),
# plus depth-2 members.  All are non-quiet F-members with first2 = p (the core's), and the
# window machine must see the SAME n0, hence the SAME ground a_(p+1), as the core.
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KG-04")
from kg04_lib import seed_identity, quiet, first2

CORES = [(562, 1, 19), (7489, 1, 26), (61933, 1, 32), (871070230939, 4, 78)]
ok = 0
for c, mult, T in CORES:
    r0 = seed_identity(c, mult)
    p0, n0_0, g0 = r0["p"], r0["n0"], r0["a_p1"]
    print(f"core {c} (mult {mult}): p={p0}, n0={n0_0}, ground a_(p+1)={g0}, T={T}")
    js = [T, T + 1, T + 2, T + 3]
    if c == 871070230939:
        js += [312]                      # depth-2 clean member (KC-04 T3)
    if c == 562:
        js += [76]                       # depth-2 clean member (KC-02/03 chain)
    for j in js:
        m = c * (3 ** j + 1)
        cube = mult * m ** 3
        assert quiet(cube), (c, j)       # clean-family receipt
        r = seed_identity(m, mult)
        assert r is not None
        assert (r["p"], r["n0"], r["a_p1"]) == (p0, n0_0, g0), (c, j, r)
        assert r["law_ok"] and r["low_ok"] and r["s"] == 2 and r["a_p1"] in (1, 2)
        ok += 1
        print(f"   j={j:>4}: member m={m}: quiet cube OK, p={r['p']}, n0={r['n0']},"
              f" a_(p+1)={r['a_p1']} — inherited, seed law exact, zero-carry-in  OK")
print(f"forest members (B)-checked: {ok} (all inherit the core's ground)")
print("ALL CHECKS: PASS")
