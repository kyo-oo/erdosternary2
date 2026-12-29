#!/usr/bin/env python3
# KE-08 Task 3: THE PAIRING STRUCTURE THEORY — the complete (Sigma, cin) law.
# Sources at column k of the four-term ripple: a (prefix-cube digit), b (seed
# carrier), t (C-term, from col 2p+1), u (D-term, from col 3p), plus carry-in
# cin.  S = a+b+t+u+cin; digit = S mod 3; cout = S div 3; DEATH iff S == 2 mod 3.
# The law table is derived for Sigma in 0..8, cin in 0..2 (cout <= 3), then
# verified against every certified ripple row: the 30 falsifier tables (ke08_fals)
# and the 590 C3 power death rows + power full anatomy tables (ke08_anatomy).
import sys, json
sys.path.insert(0, '/home/z/breach-reports/K-work/KE-08')
from ke08_lib import law_table, POW3

LT = law_table()
print("=== THE COMPLETE (Sigma, cin) -> (digit, cout) TABLE ===")
print("Sigma = a+b+t+u (source sum), cin = carry-in, S = Sigma + cin.")
print("DEATH iff S % 3 == 2.  Cells marked * are DEATH.")
print("      cin=0        cin=1        cin=2")
for Sig in range(9):
    row = []
    for cin in (0, 1, 2):
        e = LT[(Sig, cin)]
        row.append("DEATH*" if e[0] == 'DEATH' else "(%d,%d)" % (e[1], e[2]))
    print("Sig=%d  %11s %11s %11s" % (Sig, row[0], row[1], row[2]))
print("""
THE PAIRING LAWS (reading of the table):
 L1 LONE-2:   Sigma=2 dies iff cin=0  (a lone 2-source with no incoming carry
              is the unabsorbed death; saved by cin in {1,2} or by a partner).
 L2 PAIR-2:   Sigma=4 (2+2) dies iff cin=1 (S=5): pairing is NOT always safe —
              the carry context decides.  2+2 + cin=0 -> digit 1, cout 1.
 L3 1+1:      Sigma=2, cin=0 includes 1+1 (and 1+1+0...): digit 2 = DEATH.
 L4 CARRY-2:  cin=2 dies iff Sigma == 0 mod 3 (a double carry kills empty or
              'balanced' ground: Sigma in {0,3,6}).
 L5 GENERAL:  death iff Sigma == 2 - cin (mod 3).  The falsifier pattern is a
              walk where NO column lands in a death cell; the carry chain
              produced (cout) feeds the next column's cin.
""")

# ---- verification against all certified rows ----
def check_row(r, where, errs):
    k, a, b, t, u, cin, S, dig, cout = r
    if S != a + b + t + u + cin:
        errs.append((where, k, 'sum'))
    if dig != S % 3 or cout != S // 3:
        errs.append((where, k, 'normalize'))
    if (S % 3 == 2) != (dig == 2):
        errs.append((where, k, 'law'))
    if dig == 2:
        return ('death', (a + b + t + u, cin))
    return ('ok', (a + b + t + u, cin))

errs = []
abs_cells = {}   # (Sigma,cin) -> count of ABSORPTION columns (falsifier tables)
pwr_cells = {}   # (Sigma,cin) -> count of absorption columns (power anatomy)
death_cells = {} # (Sigma,cin) -> count of death columns (powers C3 ONLY)
death_cells_anat = {}  # death columns inside anatomy tables (overlap w/ C3)
nd = 0

F = json.load(open('ke08_fals.json'))
for lab, tab in F['tables'].items():
    for r in tab:
        kind, cell = check_row(tuple(r), lab, errs)
        if kind == 'ok':
            abs_cells[cell] = abs_cells.get(cell, 0) + 1
        else:
            nd += 1
print("falsifier certified zone rows checked: %d, law violations: %d, death cells hit: %d"
      % (sum(len(t) for t in F['tables'].values()), len(errs), nd))

C = json.load(open('ke08_census.json'))
for e in C['entries']:
    if e['channel'] == 'C3-postseed' and e['drow']:
        kind, cell = check_row(tuple(e['drow']), 'pow-v%d-s%d' % (e['v'], e['sigma']), errs)
        death_cells[cell] = death_cells.get(cell, 0) + 1
print("power C3 death rows checked: %d, law violations: %d" % (sum(death_cells.values()), len(errs)))

# power full anatomy tables if present (deaths there are a SUBSET of C3: kept separate)
try:
    A = json.load(open('ke08_anatomy.json'))
    for lab, tab in A['tables'].items():
        for r in tab:
            kind, cell = check_row(tuple(r), lab, errs)
            if kind == 'ok':
                pwr_cells[cell] = pwr_cells.get(cell, 0) + 1
            else:
                death_cells_anat[cell] = death_cells_anat.get(cell, 0) + 1
    print("power anatomy rows checked: %d, law violations: %d" %
          (sum(len(t) for t in A['tables'].values()), len(errs)))
except FileNotFoundError:
    print("(no anatomy tables yet)")

print("\nAbsorption-cell distribution over the FALSIFIER zone rows (the annihilation pattern):")
for c in sorted(abs_cells):
    print("  Sigma=%d cin=%d : %d" % (c[0], c[1], abs_cells[c]))
print("Death-cell distribution over POWER deaths (C3 census only, n=%d):"
      % sum(death_cells.values()))
for c in sorted(death_cells):
    print("  Sigma=%d cin=%d : %d" % (c[0], c[1], death_cells[c]))
print("Death cells seen inside the anatomy tables (subset of C3, shown once more):",
      {str(c): n for c, n in sorted(death_cells_anat.items())})

# specific charter claims, verified as table facts + real instances:
def inst(cells, Sig, cin):
    return cells.get((Sig, cin), 0)
print("\nCHARTER CLAIM CHECKS (table + real instances):")
print(" 2+2 (Sigma=4) with cin=0 -> absorbed (1,1): table %s ; falsifier instances %d"
      % (LT[(4, 0)], inst(abs_cells, 4, 0)))
print(" 2+2 (Sigma=4) with cin=1 -> DEATH: table %s ; real power death instances %d (+%d in anatomy subset)"
      % (LT[(4, 1)], inst(death_cells, 4, 1), inst(death_cells_anat, 4, 1)))
print(" 1+1 (Sigma=2) with cin=0 -> DEATH: table %s ; real power death instances %d (+%d anatomy)"
      % (LT[(2, 0)], inst(death_cells, 2, 0), inst(death_cells_anat, 2, 0)))
print(" sum 3 (Sigma=3, cin=0) -> (0,1): table %s ; falsifier instances %d"
      % (LT[(3, 0)], inst(abs_cells, 3, 0)))
print(" sum 4 (Sigma=4, cin=0) -> (1,1): table %s ; falsifier instances %d"
      % (LT[(4, 0)], inst(abs_cells, 4, 0)))
print(" lone 2 (Sigma=2, cin=0) -> DEATH: real power death instances %d" % inst(death_cells, 2, 0))
print(" carry-2 empty ground (Sigma=0, cin=2) -> DEATH: real power instances %d"
      % inst(death_cells, 0, 2))
print(" lone 2 saved by carry (Sigma=2, cin=1) -> (0,1): falsifier instances %d ; power instances %d"
      % (inst(abs_cells, 2, 1), inst(pwr_cells, 2, 1)))

assert not errs, errs[:5]
print("\nALL CHECKS: PASS (0 law violations in %d certified rows)"
      % (sum(len(t) for t in F['tables'].values()) + sum(death_cells.values())
         + sum(death_cells_anat.values()) + sum(pwr_cells.values())))
