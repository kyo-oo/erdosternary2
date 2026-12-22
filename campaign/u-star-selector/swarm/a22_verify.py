#!/usr/bin/env python3
# A22 — quick re-audit of I27 §coverage claims (B7, B8, K_J calibration), extended to m <= 400000.
#  (1) CHAIN TERMINATION: every m = 5..400000 descent chain terminates at a banked kill (<= 11 steps
#      claimed at 200k); children never in {0,1,2,4,5}, all divisible by 3, >= 3; census by class.
#      BONUS: at EVERY terminal landing the claimed kill ROW is verified modularly (a literal 2 in
#      the ternary digits of 4^m at the class's row).
#  (2) K_J one-step kill, J = 7..12: K_J = 858 + sum_{j=7..J} 3^j; s=1, u = K_J/3 == 7 (mod 9),
#      r = 1, child m' = K_J - 3 = 3(u-1), unit (u-1)/3 == 5 (mod 9) at scale 2 => omega_L2 kill,
#      row 4 verified modularly.
#  (3) MOD-27 KILL SET: m mod 9 in {2,5,6,7,8} => 4^m mod 27 in {16,25,19,22,7}, a 2 in rows 0..2;
#      compat {0,1,3,4} => {1,4,10,13} all clean; ord(4) mod 27 = 9 exactly.
# Classifier is a faithful re-implementation of i27_verify.py verdict().
import sys
OK = True
def chk(cond, msg):
    global OK
    if not cond:
        OK = False
        print("FAIL:", msg)

def v3(n):
    v = 0
    while n % 3 == 0 and n: v += 1; n //= 3
    return v

def verdict(m):
    """('KILL', class, row) | ('PAID', m) | ('DESCENT', m2, r, s)"""
    if m % 9 in (2,5,6,7,8): return ('KILL', 'mod27', None)
    if m in (0,1,4):         return ('PAID', m, None)
    if m == 2:               return ('KILL', 'mod27', None)   # 16 = 121_3
    s = v3(m); u = m // 3**s
    if u == 1:               return ('KILL', 'pure_scale_1', s+2)
    if u == 2:               return ('KILL', 'pure_scale_2', s+1)
    if s >= 1 and u % 9 == 1: return ('KILL', 'tower_axis_L1', s+2)
    if s >= 1 and u % 9 == 5: return ('KILL', 'omega_L2', s+2)
    r = 1 if u % 3 == 1 else 2
    m2 = m - r * 3**s
    return ('DESCENT', m2, r, s)

def digit3_at(x, row):        # ternary digit of x at given row
    return (x // 3**row) % 3

def killrow_ok(m, cls, row):
    """verify the class's claimed kill row of the sheet 4^m (modular, exact)."""
    if cls == 'mod27':
        x = pow(4, m, 27)
        return 2 in [digit3_at(x, i) for i in range(3)]
    if cls == 'pure_scale_1':     # B2: rows 0..s+1 clean (<=1), row s+2 = 2
        s = v3(m)
        x = pow(4, m, 3**(s+3))
        return digit3_at(x, s+2) == 2 and all(digit3_at(x, i) <= 1 for i in range(s+2))
    if cls == 'pure_scale_2':     # B3: rows 0..s clean, row s+1 = 2
        s = v3(m)
        x = pow(4, m, 3**(s+2))
        return digit3_at(x, s+1) == 2 and all(digit3_at(x, i) <= 1 for i in range(s+1))
    if cls in ('tower_axis_L1', 'omega_L2'):   # 2 at row s+2
        s = v3(m)
        return digit3_at(pow(4, m, 3**(s+3)), s+2) == 2
    return False

# ---------- (3) mod-27 kill set ----------
chk(pow(4, 9, 27) == 1 and pow(4, 3, 27) != 1 and pow(4, 1, 27) != 1, "ord(4) mod 27 = 9")
killmap, compatmap = {}, {}
for a in range(9):
    r = pow(4, a, 27)
    rows = [digit3_at(r, i) for i in range(3)]
    if 2 in rows: killmap[a] = (r, rows)
    else:         compatmap[a] = (r, rows)
chk(sorted(killmap) == [2,5,6,7,8], "kill residues {2,5,6,7,8}")
chk(sorted(compatmap) == [0,1,3,4], "compat residues {0,1,3,4}")
chk([killmap[a][0] for a in (2,5,6,7,8)] == [16,25,19,22,7], "kill values {16,25,19,22,7}")
chk([compatmap[a][0] for a in (0,1,3,4)] == [1,4,10,13], "compat values {1,4,10,13}")
print("(3) mod-27: ord=9; kill m%9={2,5,6,7,8} -> 4^m%27 in {16,25,19,22,7} (each has a 2 in rows 0..2):",
      {a: killmap[a] for a in sorted(killmap)})
print("    compat m%9={0,1,3,4} -> {1,4,10,13}, all clean:", {a: compatmap[a] for a in sorted(compatmap)})

# ---------- (1) chain termination, m = 5..400000 ----------
B8N = 400000
land, lenhist, children = {}, {}, set()
maxlen, argmax = 0, None
for m in range(5, B8N+1):
    mm, path = m, 0
    while True:
        v = verdict(mm)
        if v[0] == 'KILL':
            land[v[1]] = land.get(v[1], 0) + 1
            chk(killrow_ok(mm, v[1], v[2]), f"kill row at landing m={mm} class={v[1]}")
            path += 1; lenhist[path] = lenhist.get(path, 0) + 1
            if path > maxlen: maxlen, argmax = path, m
            break
        if v[0] == 'PAID':
            OK = False; print(f"FAIL: chain from {m} reached PAID {mm}"); break
        mm = v[1]; children.add(mm); path += 1
        chk(mm % 3 == 0 and 3 <= mm < m, f"child bounds m={m} -> {mm}")
chk(not (children & {0,1,2,4,5}), "children never in {0,1,2,4,5}")
tot = sum(land.values())
chk(tot == B8N - 4, f"all {B8N-4} chains terminated at a kill (got {tot})")
# regression: doc census at 200000
chk(land == {'mod27': 111110, 'tower_axis_L1': 40228, 'omega_L2': 38208,
             'pure_scale_1': 4496, 'pure_scale_2': 5954}, f"200k census regression: {land}") if B8N == 200000 else None
print(f"(1) m = 5..{B8N}: all {tot} chains terminate at a banked kill; MAX CHAIN LENGTH = {maxlen} "
      f"(attained at m = {argmax}); length histogram {dict(sorted(lenhist.items()))}")
print(f"    terminal class distribution: {land}")
print(f"    children: {len(children)} distinct, all % 3 == 0, >= 3; none in {{0,1,2,4,5}}: OK")
print("    bonus: claimed kill ROW of 4^m verified modularly at every terminal landing: OK"
      if OK else "    bonus: kill-row verification FAILED")

# ---------- (2) K_J one-step kill, J = 7..12 ----------
print("(2) K_J = 858 + sum_{j=7..J} 3^j, J = 7..12 (one descent step -> banked omega_L2 kill):")
for J in range(7, 13):
    K = 858 + sum(3**j for j in range(7, J+1))
    s, u = v3(K), K // v3(K) and K // 3**v3(K)
    v = verdict(K)
    chk(K % 9 == 3, f"K_{J} % 9 == 3")
    chk(s == 1 and u % 9 == 7, f"K_{J}: s=1, u%9=7 (head)")
    chk(v[0] == 'DESCENT' and v[2] == 1 and v[1] == K - 3, f"K_{J}: r=1, m' = K-3")
    m2 = K - 3
    w = m2 // 9
    chk(v3(m2) == 2 and w % 9 == 5, f"K_{J}: child scale 2, unit%9=5")
    v2 = verdict(m2)
    chk(v2 == ('KILL', 'omega_L2', 4), f"K_{J}: child verdict omega_L2 row 4, got {v2}")
    chk(digit3_at(pow(4, m2, 3**5), 4) == 2, f"K_{J}: literal 2 at row 4 of 4^(child)")
    print(f"    K_{J} = {K}: s=1 u={u} (7 mod 9) --r=1--> m' = {m2} = 9*{w} (unit 5 mod 9, scale 2) "
          f"-> omega_L2 kill, row 4 of 4^m' = 2 verified")

print("\nA22 ALL CHECKS PASSED" if OK else "\nA22 SOME CHECKS FAILED")
sys.exit(0 if OK else 1)
