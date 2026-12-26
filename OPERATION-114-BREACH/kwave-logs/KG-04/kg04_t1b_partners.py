# kg04_t1b_partners.py — TASK 1 supplement: the ABSORPTION-MECHANISM INVENTORY among genuine
# survivors (tree S_14, both faces).  For every A-2 of a survivor r (first2 = p, p <= t-2),
# in each zone, record what absorbs it: the ripple row (b, c, d, carry_in) at that column.
# This measures whether the "2+2 collision" mechanism (KC-04 signature (D)) is forced
# (necessary) or just the 4/4-observed mechanism among the four primitive cores.
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KG-04")
from kg04_lib import first2, tdig, digs, supp2

T = 14

def grow(mult, tmax):
    S = [1]
    for t in range(1, tmax):
        p3 = 3 ** t
        new = []
        for r in S:
            if (mult * r * r * r // p3) % 3 <= 1:
                new += [r, r + p3, r + 2 * p3]
        S = new
    return S

for mult, name in ((4, "S1 (F1)"), (1, "S0 (F0)")):
    S = grow(mult, T)
    assert len(S) == 3 * 2 ** (T - 2)
    mech_win = {}     # mechanisms absorbing A-2s inside [p+1, 2p+1]
    mech_high = {}    # mechanisms absorbing A-2s above 2p+1
    classes = {"A_quiet": 0, "confined<=[p+1,2p+1]": 0, "A2_above_window": 0}
    nq = 0
    for r in S:
        p = first2(r)
        if p is None or p >= T - 2:
            continue
        nq += 1
        n0 = r % 3 ** p
        w = (r - n0) // 3 ** p
        A = mult * n0 ** 3
        B = mult * n0 * n0 * w
        C = mult * n0 * w * w
        D = mult * w ** 3
        a2 = [x for x in supp2(A) if x <= T - 1]
        if not a2:
            classes["A_quiet"] += 1
            continue
        if all(x <= 2 * p + 1 for x in a2):
            classes["confined<=[p+1,2p+1]"] += 1
        else:
            classes["A2_above_window"] += 1
        # ripple through column T-1 from r's low trits (columns < T exact for the residue)
        carry = 0
        mech_rows = []
        for i in range(0, T):
            a = tdig(A, i)
            b = tdig(B, i - (p + 1)) if i >= p + 1 else 0
            c = tdig(C, i - (2 * p + 1)) if i >= 2 * p + 1 else 0
            d = tdig(D, i - 3 * p) if i >= 3 * p else 0
            s = a + b + c + d + carry
            if a == 2 and i >= p + 1:
                mech_rows.append((i, b, c, d, carry, s % 3))
            carry = s // 3
        for i, b, c, d, cin, dg in mech_rows:
            key = (b, c, d, cin)
            if i <= 2 * p + 1:
                mech_win[key] = mech_win.get(key, 0) + 1
            else:
                mech_high[key] = mech_high.get(key, 0) + 1
    print(f"=== {name}: survivor classes (A = mult*n0^3, nq = {nq}) ===")
    for k, v in classes.items():
        print(f"   {k:<26} {v:>7}  ({100.0*v/nq:.1f}%)")
    print(f"   absorption mechanisms for A-2s INSIDE [p+1, 2p+1]  (b,c,d,carry_in) -> count:")
    for k in sorted(mech_win, key=lambda k: -mech_win[k]):
        tag = "2+2 collision" if (k[0] == 2 and k[3] == 0) else ("b=1+carry" if (k[0] == 1 and k[3] == 1) else "other")
        print(f"      {k}  {mech_win[k]:>6}   {tag}")
    print(f"   absorption mechanisms for A-2s ABOVE 2p+1 (containment violations):")
    for k in sorted(mech_high, key=lambda k: -mech_high[k])[:8]:
        print(f"      {k}  {mech_high[k]:>6}")
print("ALL CHECKS: PASS")
