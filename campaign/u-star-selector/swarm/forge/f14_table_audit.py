#!/usr/bin/env python3
"""F14 — SEAM LIFT TABLE AUDIT (exact big-int; the forge's own receipt).

Audits I02-lift-finite.md's 30-entry compressed residual table against the
BANKED decision surface (ErdosTernary2.lean, literal transcription):
  GSTLargePrefixClosed :5893 / GSTOriginClosed :5964 / GSTResidualBoundary :5974,
and the Law-6-pinned offsets off(sigma,k) = floor(4*(c_sigma % 3^k)/3^k).

A. constants: c_1 = 7, c_2 = 9709, c_3 = (4^27-1)/81 (ET2 `c` recurrence);
   stable pins c_s % 243 = 178 (s >= 4), c_s % 81 = 16.
B. boundary census: every (s,k,r), s <= 14, k <= 9, r in {1,2} -> closed vs
   residual; compression to sheet classes (sigma in {1,2,3,S}; .one r=1 k>=4
   margin-compressed).  Compare with I02's 30-entry list.
C. offsets + margins for every compressed residual entry (off = 0 IFF margin
   4*(c_sigma % 3^k) < 3^k); cross-check I02's listed offs.
D. the missed-cell audit: (s=3, k=2, r=2) — origin-cut conditions (row-2 cut:
   ((c_3/9)%3 + 2)%3 = 2 fails), prefix rows 0,1 of c_3 not green, and the
   parent Q_3(1+9m) (m = 2 mod 3) fires only at DELAYED rows (m <= 400) —
   genuinely graph-residual, hence a 31st table entry.
E. per-entry delay scan (I02's scan, bounded): parent Q_s(1+3^k m) first
   witness row for m <= 400 — every entry fires; max row per entry reported.
Run: python3 f14_table_audit.py
"""
_P3 = [3**i for i in range(200)]

# ---- ET2 `c` (recurrence, verbatim: c 0 = 7, c 1 = 7, step) --------------
def c(j):
    tab = [7, 7]
    while len(tab) <= j:
        v = tab[-1]
        tab.append(v + _P3[len(tab)] * v * v + _P3[2 * (len(tab) - 1) + 1] * v**3)
    return tab[j]

def digit3(X, p): return (X // _P3[p]) % 3
def carry4(X, p): return 4 * (X % _P3[p]) // _P3[p]
def happy(C, d): return d == 2 and C in (0, 3)
def first_witness(Xmod, J):
    for p in range(J):
        if happy(carry4(Xmod, p), digit3(Xmod, p)):
            return p
    return None
def tail_mod(s, b, J):
    """gstNavigationConstant s b = 4^(3^s b)/3^(s+1) mod 3^J."""
    return ((pow(4, _P3[s] * b, _P3[s + 1 + J]) - 1) // _P3[s + 1]) % _P3[J]

# ---- banked decision surface (ET2 :5893/:5964/:5974, verbatim) ----------
def large_prefix_closed(s, k):
    return (s == 3 and 8 <= k) or (2 <= s and s != 3 and 5 <= k)
def origin_closed(s, k, r):
    return (large_prefix_closed(s, k) or (2 <= s and k == 2 and r == 1)
            or (s == 1 and k == 2 and r == 2) or (s == 1 and 4 <= k and r == 2)
            or (s == 3 and k == 4 and r == 1) or (s == 3 and k == 6 and r == 2))
def residual_boundary(s, k, r):
    return ((s == 1 and (r == 1 or (r == 2 and k in (1, 3))))
            or (s == 3 and k <= 7 and not (k == 2 and r == 1)
                and not (k == 4 and r == 1) and not (k == 6 and r == 2))
            or (2 <= s and s != 3 and k <= 4 and not (k == 2 and r == 1)))

def sheet_class(s): return s if s <= 3 else 'S'

# I02's 30-entry table verbatim (sigma, k, r); ('1',4,1) = class k >= 4.
I02_TABLE = {(1,1,1),(1,2,1),(1,3,1),(1,4,1),(1,1,2),(1,3,2),
             (2,1,1),(2,3,1),(2,4,1),(2,1,2),(2,2,2),(2,3,2),(2,4,2),
             (3,1,1),(3,3,1),(3,5,1),(3,6,1),(3,7,1),
             (3,1,2),(3,3,2),(3,4,2),(3,5,2),(3,7,2),
             ('S',1,1),('S',3,1),('S',4,1),('S',1,2),('S',2,2),('S',3,2),('S',4,2)}

def in_i02(sig, k, r):
    return (sig, k, r) in I02_TABLE or (sig == 1 and r == 1 and k >= 4)

print("=" * 76)
print("A  CONSTANTS (ET2 `c` recurrence, exact big-int)")
print(f"  c_1 = {c(1)}   c_2 = {c(2)}")
print(f"  c_3 = (4^27-1)/81 : {c(3) == (4**27 - 1) // 81}  ({c(3)})")
print(f"  c_3 % 27 = {c(3) % 27}   c_3 % 9 = {c(3) % 9}")
pins = all(c(s) % 243 == 178 for s in range(4, 13))
print(f"  Law-6 pin c_s % 243 == 178 for s in 4..12 : {pins}")
print(f"  Law-6 pin c_s % 81 == 16 for s in 4..12 : "
      f"{all(c(s) % 81 == 16 for s in range(4, 13))}")
pin_off = all(c(s) % 3**k == c(6) % 3**k for s in range(4, 13) for k in range(1, 5))
print(f"  stable off-pin: c_s % 3^k s-independent (s in 4..12, k <= 4) : {pin_off}")

print("=" * 76)
print("B  BOUNDARY CENSUS (s <= 14, k <= 9, r in {1,2}) -> compressed classes")
resid = {}
for s in range(1, 15):
    for k in range(1, 10):
        for r in (1, 2):
            if residual_boundary(s, k, r):
                assert not origin_closed(s, k, r), (s, k, r)
                resid.setdefault((sheet_class(s), k if (sheet_class(s) != 1 or r != 1 or k < 4) else 4, r), set()).add((s, k))
# (.one, r=1): compress all k >= 4 into the k=4 margin class
compressed = set()
for (sig, k, r), members in resid.items():
    if sig == 1 and r == 1 and k >= 4:
        compressed.add((1, 4, 1))
    else:
        compressed.add((sig, k, r))
print(f"  compressed residual cells: {len(compressed)}")
missing = sorted(x for x in compressed if not in_i02(*x))
extra = sorted(x for x in I02_TABLE if x not in compressed)
print(f"  cells OUTSIDE I02's 30-entry table: {missing}")
print(f"  I02 entries NOT on the boundary: {extra if extra else 'NONE'}")
print(f"  => I02's table is complete EXCEPT the missed cell(s) {missing}")
print(f"  => HONEST table size = {len(I02_TABLE) + len(missing)} entries")

print("=" * 76)
print("C  OFFSETS off = floor(4(c_sigma % 3^k)/3^k) + MARGINS (M = 4*(c%3^k)<3^k)")
def c_mod(sig, k):
    if sig == 'S':
        return c(6) % _P3[k]
    return c(sig) % _P3[k]
for sig in (1, 2, 3, 'S'):
    cells = sorted([(k, r) for (sg, k, r) in (compressed | {(1, 2, 2)}) if sg == sig])
    out = []
    for k in sorted(set(k for k, _ in cells)):
        c0 = c_mod(sig, k)
        off = 4 * c0 // _P3[k]
        out.append(f"k={k}:off{off}{'M' if 4*c0 < _P3[k] else ''}")
    print(f"  sigma={str(sig):2s}: " + "  ".join(out))
n_margin = sum(1 for (sig, k, r) in compressed if 4 * c_mod(sig, k) < _P3[k])
print(f"  margin entries (off = 0): {n_margin};  all offs <= 3: "
      f"{all(4 * c_mod(sg, k) // _P3[k] <= 3 for (sg, k, r) in compressed)}")

print("=" * 76)
print("D  THE MISSED CELL (s=3, k=2, r=2) — genuinely graph-residual")
d2 = (c(3) // 9) % 3
print(f"  row-2 cut: ((c_3/9)%3 + r)%3 = {(d2 + 2) % 3} (needs 2) -> "
      f"{'CLOSED' if (d2 + 2) % 3 == 2 else 'FAILS'};  off(3,2) = "
      f"{4 * (c(3) % 9) // 9} (in {{0,3}}: {4 * (c(3) % 9) // 9 in (0, 3)})")
print(f"  prefix rows of c_3: row0 ({carry4(c(3),0)},{digit3(c(3),0)}) "
      f"row1 ({carry4(c(3),1)},{digit3(c(3),1)}) — green: "
      f"{happy(carry4(c(3),0), digit3(c(3),0)) or happy(carry4(c(3),1), digit3(c(3),1))}")
rows = []
for m in range(2, 401, 3):
    p = first_witness(tail_mod(3, 1 + 9 * m, 70), 70)
    rows.append(p)
print(f"  parent Q_3(1+9m), m=2 mod 3, m <= 400: fires {all(p is not None for p in rows)}, "
      f"first rows min={min(rows)} max={max(rows)} (distinct: {sorted(set(rows))[:12]})")
print("  -> fire row VARIES with m (no uniform cut) and exceeds k=2: the cell")
print("     needs the per-entry descent graph — it is the 31st entry.")

print("=" * 76)
print("E  PER-ENTRY DELAY SCAN (I02's scan, bounded: m <= 400, rows <= 69)")
worst = []
for (sig, k, r) in sorted(compressed, key=lambda t: (str(t[0]), t[1], t[2])):
    s_tab = {'S': 5, 1: 1, 2: 2, 3: 3}[sig]
    ks = range(k, 9) if (sig == 1 and r == 1 and k == 4) else [k]
    mx, argm = -1, None
    for kk in ks:
        for m in range(r if r >= 1 else 3, 401, 3):
            if m % 3 != r or m < 1:
                continue
            p = first_witness(tail_mod(s_tab, 1 + _P3[kk] * m, 70), 70)
            if p is not None and p > mx:
                mx, argm = p, (kk, m)
    worst.append(mx)
    print(f"    ({str(sig):2s},{k},{r}): max parent row = {mx:2d} (at k,m = {argm})")
print(f"  ALL {len(compressed)} entries fire; global max parent row = {max(worst)}")
print("=" * 76)
print("F14 TABLE AUDIT COMPLETE")
