#!/usr/bin/env python3
# KG-03 CORRECT re-parse of the KC-07 master table.
# FINDING: the 'shifts' column embeds the shift multiset as an UNQUOTED
# comma-list ("1,1", "2,2", "1,2,3", ...), so every k>=2 row carries k-1 extra
# commas and a naive csv.DictReader parse is column-shifted on ~1950/2184 rows.
# We re-parse by self-consistent alignment with the ultimate product check
# n == core * prod(3^j+1), then re-verify every row's flags from scratch.
import sys

def digits3(X):
    ds = []; X = int(X)
    while X:
        ds.append(X % 3); X //= 3
    return ds

def quiet(X):
    return all(d <= 1 for d in digits3(X))

def ispow2(n):
    return n > 0 and (n & (n - 1)) == 0

def ispow2B(n):
    n = int(n)
    if n < 1:
        return False
    while n % 2 == 0:
        n //= 2
    return n == 1

path = '/home/z/breach-reports/K-work/KC-07/kc07_master_table.csv'
lines = open(path).read().strip().split('\n')
header = lines[0].split(',')
TAIL = header[4:]  # k, n, v2, ..., in_cen_F0 (19 columns)

rows = []; bad = 0
for ln in lines[1:]:
    f = ln.split(',')
    parsed = None
    for k in range(0, 4):
        need = 23 if k == 0 else 22 + k  # k=0: empty 'shifts' field present
        if len(f) != need:
            continue
        if k == 0:
            if f[3] != '':
                continue
            js = []; tail = f[4:]
        else:
            js = f[3:3 + k]; tail = f[3 + k:]
            if not all(j in ('1', '2', '3', '4', '5') for j in js):
                continue
            if [int(j) for j in js] != sorted(int(j) for j in js):
                continue
        if len(tail) != len(TAIL):
            continue
        d = dict(zip(TAIL, tail))
        if int(d['k']) != k:
            continue
        core = int(f[1]); n = int(d['n'])
        prod = core
        for j in js:
            prod *= (3 ** int(j) + 1)
        if prod != n:
            continue
        parsed = (f[0], core, f[2], tuple(int(j) for j in js), d, n)
        break
    if parsed is None:
        bad += 1
        print("UNPARSEABLE:", ln[:100])
        continue
    rows.append(parsed)
print(f"re-parsed rows: {len(rows)} / {len(lines) - 1}; unparseable: {bad}")

flagbad = 0; pow2rows = []; f0m = set(); f1m = set(); nqmem = []
for (lab, core, fam, js, d, n) in rows:
    f0 = quiet(n ** 3); f1 = quiet(4 * n ** 3)
    q = quiet(n); p2 = ispow2(n) and ispow2B(n)
    if (str(d['F0']) != str(f0) or str(d['F1']) != str(f1)
            or str(d['quiet_n']) != str(q) or str(d['pow2']) != str(p2)):
        flagbad += 1
        if flagbad <= 5:
            print("FLAG MISMATCH:", lab, js, d['n'], d['F0'], f0, d['F1'], f1)
    if f0: f0m.add(n)
    if f1: f1m.add(n)
    if (f0 or f1) and not q: nqmem.append(n)
    if p2: pow2rows.append((lab, core, js, n, f0, f1, q))
print(f"flag mismatches (F0/F1/quiet/pow2 recomputed from n): {flagbad}")
print(f"F0-member rows: {sum(1 for r in rows if r[4]['F0'] == 'True')} distinct {len(f0m)}; "
      f"F1-member rows: {sum(1 for r in rows if r[4]['F1'] == 'True')} distinct {len(f1m)}")
print(f"non-quiet F-member values: {sorted(set(nqmem))}")
print(f"\nPOW2 ROWS ({len(pow2rows)}):")
for (lab, core, js, n, f0, f1, q) in sorted(pow2rows, key=lambda r: r[3]):
    print(f"  lab={lab:<6} core={core:<2} shifts={list(js)!s:<11} n={n:<5} "
          f"F0={f0!s:<5} F1={f1!s:<5} quiet={q}")
p2f0 = sorted({n for (l, c, j, n, f0, f1, q) in pow2rows if f0})
p2f1 = sorted({n for (l, c, j, n, f0, f1, q) in pow2rows if f1})
p2nq = [n for (l, c, j, n, f0, f1, q) in pow2rows if (f0 or f1) and not q]
print(f"\npow2 F-members: F0 side {p2f0}, F1 side {p2f1}")
print(f"non-quiet pow2 F-members in table: {p2nq if p2nq else 'NONE'}")
vals = sorted({r[3] for r in pow2rows})
print(f"distinct pow2 values ({len(vals)}): {vals}")
print("all from cores {1,2,4}, all shifts = 1:",
      all(r[1] in (1, 2, 4) and set(r[2]) == {1} for r in pow2rows if r[2]))
sys.exit(0 if (bad == 0 and flagbad == 0) else 1)
