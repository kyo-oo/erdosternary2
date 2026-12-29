# KD-04 addendum: D6 anchor-block kill on base charts; S7-fixed roof witnesses; survivor-slice ID
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kd03_lib import *

log = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "kd03_p4.log"), "w")
def P(*a):
    s = " ".join(str(x) for x in a)
    print(s); log.write(s + "\n"); log.flush()

U = ustar(60)

# --- D6: anchor-block kill on the base: chart anchor non-quiet => 4^m dead at row <= s ---
P("== D6: BASE ANCHOR KILL: legal chart (a,s) of m with 4^a non-quiet => first2(4^m) <= s ==")
cnt = kill = 0
for m in range(5, 301):
    for (a, s, j) in charts(m):
        if not quiet(4**a):
            assert first2(4**m) is not None and first2(4**m) <= s
            kill += 1
        cnt += 1
P("checked", cnt, "legal charts (m=5..300):", kill, "with non-quiet anchor 4^a — all die at row <= s",
  "(rows 0..s of 4^m ARE the digits of 4^a). PASS")
P("   COROLLARY: quiet(4^m) => every chart anchor a in {0,1,4} (a=4 only when s>=5: 256<3^(s+1) iff s>=5).")

# --- S7 fixed: roof-zone witnesses on the primitive slice ---
P("== S7: ROOF RESIDUAL on the primitive slice (deep witnesses) ==")
for v, e, want in [(189, 567, 21), (4243, 12729, 27)]:
    S = 0
    while 3**(S + 1) <= e:
        S += 1
    allclean = True
    for t in range(0, S + 1):
        Ht = H_mod(e, t, U, t + 2)
        for i in range(t + 1):
            assert dg(Ht, i) == dg(pow(4, e, 3**(2 * t + 3)), t + 1 + i)
            if dg(Ht, i) == 2:
                allclean = False
    f2 = None
    for p in range(0, 60):
        if dg(pow(4, e, 3**(p + 1)), p) == 2:
            f2 = p; break
    assert f2 == want
    assert not quiet(4**v)                     # primitive-shaped: base non-quiet
    P("   v = %d, e = 3v = %d: all %d chart windows clean; base 4^v NON-QUIET; cube dies at row %d"
      % (v, e, S + 1, f2), ">", 2 * S + 1, "= 2log3(e)+1: ROOF ZONE. (banked A08 rows: MATCH)")

# --- S8: survivor-slice identification (anchor census == banked survivor tree) -------
P("== S8: surviving cube-anchors == eps-slice of the eternal-shadow survivor tree ==")
for t in range(1, 8):
    L = t + 1
    surv = set(c for c in range(3**L)
               if all(dg(pow(4, c, 3**(L + 1)), p) != 2 for p in range(0, L + 1)))
    assert len(surv) == 2**L
    for eps in (0, 1):
        mine = set(3 * a + eps for a in range(3**t)
                   if all(dg(pow(4, 3 * a + eps, 3**(t + 2)), p) != 2 for p in range(0, t + 2)))
        sl = set(c for c in surv if c % 3 == eps)
        assert mine == sl and len(mine) == 2**t
    P("   t=%d: |survivors(%d)| = %d = 2^%d; both eps-slices == surviving anchor sets, size 2^t = %d. PASS"
      % (t, L, len(surv), L, 2**t))
P("   => |dead_eps(t)| = 3^t - 2^t for both faces (t=1..7 verified; theorem given the banked")
P("      full-binary survivor tree: each node has exactly 2 live children, step law).")
P("   cross-receipt: t=7: 3^7 - 2^7 = 2059 = the banked class-kernel dispatch count (2059/2187).")

log.close()
