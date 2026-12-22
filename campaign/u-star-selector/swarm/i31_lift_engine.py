#!/usr/bin/env python3
"""I31 — SEAM RECURSION AUTOMATION (the lift as a computable finite-class composition).

Banked frame (SEAM_DISSECTION Law 5 + R04): every seam instance
  seam(s,n) := Navigation (Q_s (1+3n)),   Q_s(b) = canonicalTail s b = 4^(3^s b)/3^(s+1)
reduces by the descent
  n = 3^k * m (m 3-free):  m=1 -> unit base (lteCoeff(s+1+k));  m=2 mod 3 -> origin base
                           (row 0 of sheet s+1+k);  m=1 mod 3 -> seam(s+1+k, (m-1)/3)
to LIFT(s,k,r) applied to a green base.  Each lift step, in monolith coordinates
(parent sheet s, k = v3(n)+1, r = m % 3, child Q_{s+k}(m)), is classified by the banked
GSTOriginClosed / GSTResidualBoundary decision surface (ET2:5964/5974).

This engine computes the tables LIFT(s,n), s in 1..7, n in 1..500:
  A. witness-row statistics of the parents Q_s(1+3n) (max, per-s, argmax)
  B. s-stabilization (Law 6): p(4,n) = p(5,n) = p(6,n) = p(7,n)?
  C. trace census: chain lengths, green-base types, entry classes (sigma,k,r),
     banked-closed vs residual split
  D. per-entry delays (parent row - child row)  -> the shallow-lift-delay table
  E. the refutation-#4 counterfamily K = 858,1101,3288,7662,33906 (s=1) and the
     growth scan s=1, n <= 5000 (per-entry delay growth inside ONE class)
  F. margin/off verification for the 30-entry compressed table (I02 cross-check)
Exact big-int modular arithmetic only.  Run: python3 i31_lift_engine.py
"""
import sys
from collections import defaultdict

sys.setrecursionlimit(10000)

# ---------------- core machinery (same atoms as seam_dissection*.py) ----------------
_p3 = [3 ** i for i in range(480)]

def digit3(X, p): return (X // _p3[p]) % 3
def carry4(X, p): return 4 * (X % _p3[p]) // _p3[p]
def happy(C, d):  return d == 2 and C in (0, 3)

def tail_mod(s, b, J):
    """canonicalTail s b = 4^(3^s*b)/3^(s+1) reduced mod 3^J (rows 0..J-1 exact)."""
    m = _p3[s + 1 + J]
    v = pow(4, _p3[s] * b, m)
    return ((v - 1) // _p3[s + 1]) % _p3[J]

def first_witness(Xmod, J):
    for p in range(J):
        if happy(carry4(Xmod, p), digit3(Xmod, p)):
            return p
    return None

def v3n(x):
    v = 0
    while x and x % 3 == 0:
        v += 1; x //= 3
    return v

# ---------------- banked decision surface (ET2:5893,5964,5974) ----------------
def large_prefix_closed(s, k):
    return (s == 3 and k >= 8) or (2 <= s and s != 3 and k >= 5)

def origin_closed(s, k, r):
    return (large_prefix_closed(s, k)
            or (2 <= s and k == 2 and r == 1)
            or (s == 1 and k == 2 and r == 2)
            or (s == 1 and k >= 4 and r == 2)
            or (s == 3 and k == 4 and r == 1)
            or (s == 3 and k == 6 and r == 2))

def residual_boundary(s, k, r):
    return ((s == 1 and (r == 1 or (r == 2 and k in (1, 3))))
            or (s == 3 and k <= 7 and not (k == 2 and r == 1)
                and not (k == 4 and r == 1) and not (k == 6 and r == 2))
            or (2 <= s and s != 3 and k <= 4 and not (k == 2 and r == 1)))

def sheet_class(s):  # sigma in {1,2,3,'S'}
    return s if s <= 3 else 'S'

# I02's 30-entry compressed residual table, as (sigma, k, r); ('S',4,1) e.g. is a
# real k=4 entry; the class ('1',4,1) denotes k>=4 (margin compression, c_1=7).
I02_TABLE = {(1,1,1),(1,2,1),(1,3,1),(1,4,1),(1,1,2),(1,3,2),
             (2,1,1),(2,3,1),(2,4,1),(2,1,2),(2,2,2),(2,3,2),(2,4,2),
             (3,1,1),(3,3,1),(3,5,1),(3,6,1),(3,7,1),
             (3,1,2),(3,3,2),(3,4,2),(3,5,2),(3,7,2),
             ('S',1,1),('S',3,1),('S',4,1),('S',1,2),('S',2,2),('S',3,2),('S',4,2)}

def entry_in_i02_table(sig, k, r):
    """Residual entry membership with the k>=4 margin compression at sigma=1."""
    if (sig, k, r) in I02_TABLE:
        return True
    return sig == 1 and r == 1 and k >= 4   # compressed class (1, >=4, 1)

# ---------------- the seam recursion (Law 5, the reduction engine) ----------------
def seam_trace(s, n):
    """Descent trace of seam object Q_s(1+3n).
    levels  = [(s_i, n_i)] seam objects top-first;
    entries = [(s_i, kap_i, mu_i)] lift steps: parent sheet s_i, kap = v3(n_i),
              mu = 3-free core of n_i  (monolith coords: (s_i, k=kap_i+1, r=mu_i%3));
    base    = ('unit', sheet, kap) or ('origin', sheet, kap, mu)."""
    levels, entries = [(s, n)], []
    while True:
        kap = v3n(n)
        mu = n // _p3[kap]
        if mu == 1:
            return levels, entries, ('unit', s + 1 + kap, kap)
        if mu % 3 == 2:
            return levels, entries, ('origin', s + 1 + kap, kap, mu)
        entries.append((s, kap, mu))
        s, n = s + 1 + kap, (mu - 1) // 3
        levels.append((s, n))

def seam_levels_rows(s, n, J):
    """Full automation run: witness rows of every level's parent and child."""
    levels, entries, base = seam_trace(s, n)
    prows, crows = [], []
    for (s2, n2) in levels:
        prows.append(first_witness(tail_mod(s2, 1 + 3 * n2, J), J))
        crows.append(first_witness(tail_mod(s2 + 1, n2, J), J))
    return levels, entries, base, prows, crows

# ---------------- A+B: parent witness rows, s in 1..7, n in 1..500 ----------------
def sweep_main(J=260):
    print("=" * 78)
    print("A  LIFT TABLES s in 1..7, n in 1..500: parent Q_s(1+3n) first witness row")
    P = {}
    fails = 0
    for s in range(1, 8):
        for n in range(1, 501):
            p = first_witness(tail_mod(s, 1 + 3 * n, J), J)
            if p is None:
                fails += 1
            P[(s, n)] = p
    print(f"  failures (no witness in {J} rows): {fails}")
    for s in range(1, 8):
        vals = [P[(s, n)] for n in range(1, 501) if P[(s, n)] is not None]
        am = max(range(1, 501), key=lambda n: P[(s, n)] or -1)
        print(f"  s={s}: max parent row = {max(vals):3d} (at n={am}), "
              f"mean = {sum(vals)/len(vals):.2f}, n<=160 max = "
              f"{max(P[(s,n)] or 0 for n in range(1,161))}")
    gmax = max(v for v in P.values() if v is not None)
    gm = [(s, n) for (s, n), v in P.items() if v == gmax]
    print(f"  GLOBAL max parent row = {gmax} at {gm}")
    # B: Law-6 stabilization across s=4..7
    print("B  s-STABILIZATION (Law 6): p(4,n) == p(5,n) == p(6,n) == p(7,n)?")
    mism = [n for n in range(1, 501)
            if len({P[(s, n)] for s in (4, 5, 6, 7)}) != 1]
    print(f"  mismatches over n in 1..500: {len(mism)}{'' if not mism else ' -> ' + str(mism[:20])}")
    # deeper probe: does the stable class extend past s=7?
    Jp = 120
    deep = {}
    for s in range(4, 13):
        for n in range(1, 101):
            deep[(s, n)] = first_witness(tail_mod(s, 1 + 3 * n, Jp), Jp)
    dmis = [n for n in range(1, 101) if len({deep[(s, n)] for s in range(4, 13)}) != 1]
    print(f"  s in 4..12 probe (n<=100): mismatches = {len(dmis)}"
          f"{'' if not dmis else ' -> ' + str(dmis[:10])}")
    return P

# ---------------- C+D: trace census + per-entry delays ----------------
def sweep_census(J=260):
    print("=" * 78)
    print("C  TRACE CENSUS + D PER-ENTRY DELAYS (all levels of all traces, s in 1..7, n in 1..500)")
    base_census = defaultdict(int)
    chain_len = defaultdict(int)
    entry_stat = defaultdict(lambda: {"n": 0, "maxdelay": -10**9, "maxprow": 0,
                                     "closed": 0, "residual": 0, "crow_max": 0})
    bad_class = set()
    nofire = 0
    for s in range(1, 8):
        for n in range(1, 501):
            levels, entries, base, prows, crows = seam_levels_rows(s, n, J)
            base_census[base[0]] += 1
            chain_len[len(entries)] += 1
            if any(p is None for p in prows):
                nofire += 1
            for i, (sp, kap, mu) in enumerate(entries):
                r = mu % 3            # always 1 for interior steps (mu == 1 mod 3)
                sig = sheet_class(sp)
                key = (sig, kap + 1, r)
                st = entry_stat[key]
                st["n"] += 1
                if prows[i] is not None and crows[i] is not None:
                    st["maxdelay"] = max(st["maxdelay"], prows[i] - crows[i])
                    st["maxprow"] = max(st["maxprow"], prows[i])
                    st["crow_max"] = max(st["crow_max"], crows[i])
                if origin_closed(sp, kap + 1, r):
                    st["closed"] += 1
                else:
                    st["residual"] += 1
                    if not entry_in_i02_table(sig, kap + 1, r):
                        bad_class.add(key)
            # the terminal lift onto the green base (r = mu%3 = 2 or unit r=1,k=0)
            # handled via base census; delays of terminal step:
            # terminal parent row - child row already counted in last entry when
            # base came through an entry; unit/origin terminal handled here:
    print(f"  green-base census: {dict(base_census)}")
    print(f"  chain length (number of lift steps) histogram: {dict(sorted(chain_len.items()))}")
    print(f"  levels with no firing parent: {nofire}")
    print(f"  residual entry classes OUTSIDE the 30-entry table: "
          f"{sorted(bad_class) if bad_class else 'NONE'}")
    print("  per-entry table (sigma, k, r): count | closed/resid | max delay p-c | max p | max c")
    for key in sorted(entry_stat, key=lambda t: (str(t[0]), t[1], t[2])):
        st = entry_stat[key]
        print(f"    {str(key):12s}: n={st['n']:5d}  closed={st['closed']:5d} "
              f"resid={st['residual']:5d}  maxDelay={st['maxdelay']:3d}  "
              f"maxP={st['maxprow']:3d}  maxC={st['crow_max']:3d}")
    return entry_stat

# terminal-step delays: parent row - base child row, per base type / entry class
def sweep_terminal(J=260):
    print("=" * 78)
    print("D2 TERMINAL LIFT DELAYS (last step onto the green base), s in 1..7, n in 1..500")
    tstat = defaultdict(lambda: {"n": 0, "maxdelay": -10**9, "maxprow": 0})
    bstat = defaultdict(lambda: {"n": 0, "maxdelay": -10**9, "maxprow": 0})
    for s in range(1, 8):
        for n in range(1, 501):
            levels, entries, base, prows, crows = seam_levels_rows(s, n, J)
            if prows and prows[-1] is not None and crows[-1] is not None:
                d = prows[-1] - crows[-1]
                sp, npl = levels[-1]
                kap = v3n(npl); mu = npl // _p3[kap]
                key = (sheet_class(sp), kap + 1, mu % 3)
                tstat[key]["n"] += 1
                tstat[key]["maxdelay"] = max(tstat[key]["maxdelay"], d)
                tstat[key]["maxprow"] = max(tstat[key]["maxprow"], prows[-1])
                bstat[base[0]]["n"] += 1
                bstat[base[0]]["maxdelay"] = max(bstat[base[0]]["maxdelay"], d)
                bstat[base[0]]["maxprow"] = max(bstat[base[0]]["maxprow"], prows[-1])
    print("  by entry class (sigma, k=v3(n)+1, r=core%3):")
    for key in sorted(tstat, key=lambda t: (str(t[0]), t[1], t[2])):
        st = tstat[key]
        print(f"    {str(key):12s}: n={st['n']:5d}  maxDelay={st['maxdelay']:3d}  maxP={st['maxprow']:3d}")
    print("  by base type:")
    for key in sorted(bstat):
        st = bstat[key]
        print(f"    {key}: n={st['n']}  maxDelay={st['maxdelay']}  maxP={st['maxprow']}")
    return tstat

# ---------------- E: the counterfamily + growth scan ----------------
def sweep_counter(J=400):
    print("=" * 78)
    print("E  REFUTATION-#4 COUNTERFAMILY at s=1: n = 858, 1101, 3288, 7662, 33906")
    for n in (858, 1101, 3288, 7662, 33906):
        levels, entries, base, prows, crows = seam_levels_rows(1, n, J)
        p = prows[0]; c = crows[0]
        cls = [(sheet_class(sp), kap + 1, mu % 3) for (sp, kap, mu) in entries]
        print(f"  n={n:6d}: parent row p={p}, child row c={c}, delay={None if p is None or c is None else p-c}, "
              f"entries={cls}, base={base[0]}@{base[1]}, prows={prows}")
    print("  growth scan s=1, n<=5000: max parent row per entry class of the TOP lift")
    gstat = defaultdict(lambda: {"maxp": 0, "argmax": 0, "maxd": -10**9})
    gmax, gn = 0, 0
    for n in range(1, 5001):
        p = first_witness(tail_mod(1, 1 + 3 * n, J), J)
        c = first_witness(tail_mod(2, n, J), J)
        kap = v3n(n); mu = n // _p3[kap]
        key = (sheet_class(1), kap + 1, mu % 3)
        st = gstat.setdefault(key, {"maxp": 0, "argmax": 0, "maxd": -10**9})
        if p is not None:
            if p > st["maxp"]:
                st["maxp"], st["argmax"] = p, n
            if c is not None:
                st["maxd"] = max(st["maxd"], p - c)
        if p is not None and p > gmax:
            gmax, gn = p, n
    print(f"  s=1 GLOBAL max parent row over n<=5000: {gmax} at n={gn}")
    for key in sorted(gstat, key=lambda t: (str(t[0]), t[1], t[2])):
        st = gstat[key]
        print(f"    {str(key):12s}: maxP={st['maxp']:3d} at n={st['argmax']:5d}  maxDelay(p-c)={st['maxd']:3d}")
    return gstat

# ---------------- F: margin/off verification of the compressed table ----------------
def sweep_margin():
    print("=" * 78)
    print("F  MARGIN/OFF CHECK for the 30-entry compression (off = floor(4(c_s%3^k)/3^k))")
    def c_mod(sig, k):
        """c_sigma mod 3^k, with the stable class pinned at s=6 (>= max needed)."""
        if sig == 'S':
            return tail_mod(6, 1, max(k, 5)) % _p3[k]
        return tail_mod(sig, 1, max(k, 5)) % _p3[k]
    for sig in (1, 2, 3, 'S'):
        row = []
        for k in range(1, 9):
            c0 = c_mod(sig, k)
            off = (4 * c0) // _p3[k]
            margin = 4 * c0 < _p3[k]
            row.append(f"k={k}:off{off}{'M' if margin else ''}")
        print(f"  sigma={str(sig):2s}: " + "  ".join(row))
    print("  (M = margin 4*(c_s%3^k) < 3^k holds -> prefix-slice iso transports ALL rows)")
    # residual boundary emptiness outside k<=7 / compression classes
    print("  residual k-classes unbounded only at sigma=1,r=1 (compressed k>=4, margin):")
    for k in range(4, 10):
        c0 = c_mod(1, k)
        print(f"    sigma=1 k={k}: c%3^k={c0}, margin={4*c0 < _p3[k]} "
              f"(OriginClosed for r=2: {origin_closed(1, k, 2)})")

def main():
    sweep_main()
    sweep_census()
    sweep_terminal()
    sweep_counter()
    sweep_margin()
    print("=" * 78)
    print("I31 LIFT ENGINE COMPLETE")

if __name__ == "__main__":
    main()
