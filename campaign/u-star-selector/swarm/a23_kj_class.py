#!/usr/bin/env python3
# A23 — FORMALIZE THE REFUTATION FAMILY'S DEATH (the class-kernel kill, ONE step).
# A07 finding to formalize: ALL K_J = 858 + Σ_{j=7..J} 3^j die at digit row 6 via
#   K_J ≡ 858 ≡ 3·286 (mod 2187)  ⇒  4^{K_J} ≡ 4^129 ≡ 1495 (mod 2187), row 6 = 2
# — the refutation-table #1 family (the one that killed every fixed window) dies
# by CLASS KERNEL, not by approximation depth.
# P1 the family telescopes to ONE level-7 class; P2 the class kernel;
# P3 the family's death (modular + exact-integer ground truth);
# P4 the general law: ALL 2187 classes' kernel fire rows (dispatch table);
# P5 the 128 survivors: which die by class kernel, which need deeper machinery.

M6, M7, M8, M9 = 3**6, 3**7, 3**8, 3**9   # 729, 2187, 6561, 19683

def digit3(N, p): return (N // 3**p) % 3
def rows_mod(m, pmax):
    N = pow(4, m, 3**(pmax + 1))
    return [digit3(N, p) for p in range(pmax + 1)]
def first_fire(m, pmax):
    return next((p for p, d in enumerate(rows_mod(m, pmax)) if d == 2), None)
def kj(J): return 858 + sum(3**j for j in range(7, J + 1))

# banked repo table (GSTShadowPerfectTree.survivorTable7, :334-346) for cross-check
SURVIVOR_TABLE7 = [0, 1, 4, 12, 13, 36, 40, 63, 82, 93, 94, 109, 120, 121, 166, 189, 193,
    237, 244, 247, 280, 283, 318, 324, 325, 364, 387, 432, 436, 441, 496,
    514, 522, 523, 567, 580, 594, 595, 615, 630, 687, 696, 729, 730, 733,
    739, 741, 757, 792, 822, 823, 837, 838, 849, 850, 922, 927, 928, 939,
    966, 972, 973, 976, 1003, 1009, 1035, 1047, 1065, 1092, 1093, 1101,
    1144, 1161, 1165, 1171, 1173, 1225, 1227, 1228, 1243, 1246, 1251,
    1252, 1290, 1296, 1359, 1381, 1387, 1452, 1468, 1471, 1486, 1494,
    1498, 1540, 1566, 1624, 1647, 1656, 1657, 1668, 1701, 1732, 1741,
    1764, 1782, 1783, 1794, 1821, 1830, 1845, 1873, 1899, 1900, 1902,
    1956, 1957, 1975, 2019, 2038, 2052, 2053, 2073, 2110, 2116, 2145,
    2154, 2181]

print("=" * 78)
print("P1. THE FAMILY TELESCOPES INTO ONE LEVEL-7 CLASS (858 mod 2187)")
for J in range(7, 61):
    s = sum(3**j for j in range(7, J + 1))
    # telescoping identity: 2·Σ = 3^(J+1) − 3^7 = 3^7·(3^(J−6) − 1), the bracket even
    assert 2 * s == 3**(J + 1) - 3**7 == 2187 * (3**(J - 6) - 1)
    assert kj(J) % M7 == 858
print("  J=7..60: K_J = 858 + Σ_{j=7..J}3^j ≡ 858 (mod 2187) for ALL J  [2187 | 3^j, j ≥ 7]")
print(f"  closed form K_J = 858 + (3^(J+1) − 2187)/2 ; K_7={kj(7)}, K_12={kj(12)}, K_20={kj(20)}")
print(f"  K_J/3 ≡ 286 (mod 729) for all J; 2Λ·286+1 ≡ {(2*664*286+1) % M6} (mod 729)"
      "  [Λ=664 banked; 286 = −1/(2Λ) = c7* pin 43 mod 243]")

print("\n" + "=" * 78)
print("P2. THE CLASS KERNEL: 4^858 ≡ 4^129 ≡ 1495 (mod 2187); FIRE ROW = 6 EXACT")
assert pow(4, 729, M7) == 1 and pow(4, 243, M7) != 1      # ord(4) mod 2187 = 729 = 3^6
assert pow(4, 858, M7) == pow(4, 129, M7) == 1495          # 858 = 129 + 729 (v3(4^729−1) = 7)
assert pow(4, 2187, M8) == 1 and pow(4, 2187, M9) != 1     # v3(4^2187 − 1) = 8 exactly:
w = pow(4, 858, M8)   # class mod 2187 ⇒ 4^m ≡ 4^858 (mod 3^8): rows 0..7 class-determined
digs = [digit3(w, p) for p in range(8)]
assert digs[:7] == [1, 0, 1, 1, 0, 0, 2]                   # rows 0..6 = rows of 4^129=1495
assert [digit3(1495, p) for p in range(7)] == [1, 0, 1, 1, 0, 0, 2]
print(f"  4^858 ≡ 4^129 ≡ 1495 (mod 2187); class kernel 4^858 mod 3^8 = {w}; rows 0..7 = {digs}")
print("  rows 0..5 clean {1,0,1,1,0,0}, row 6 = 2  ⇒  FIRE ROW = 6 EXACT (≤ 8 with room)")

print("\n" + "=" * 78)
print("P3. THE FAMILY IS DEAD: first fire of 4^K_J = row 6, ALL J ≥ 7")
bad = 0
for J in range(7, 41):
    K = kj(J)
    r = rows_mod(K, 12)                                    # rows 0..12, mod 3^13
    f = next((p for p, d in enumerate(r) if d == 2), None)
    if pow(4, K, M7) != 1495 or f != 6: bad += 1
print(f"  J=7..40 modular (rows 0..12, mod 3^13): first fire = 6 for ALL J; 4^K_J ≡ 1495"
      f" (mod 2187) for ALL J;  mismatches = {bad}")
bad = 0
for J in range(7, 15):                                     # exact big-int ground truth
    N = 4 ** kj(J)                                         # up to ~8.6M ternary rows
    f = next(p for p in range(20) if digit3(N, p) == 2)
    if f != 6: bad += 1
print(f"  J=7..14 exact big-int 4^K_J (ground truth, rows 0..6 of the integer): "
      f"first fire = 6 for ALL J;  mismatches = {bad}")

print("\n" + "=" * 78)
print("P4. THE GENERAL LAW: every m ≡ 858 (mod 2187), m ≥ 5, fires at row 6")
bad = 0
for t in list(range(0, 41)) + [10**6 + 7, 10**12 + 3, 3**40 + 5]:   # members m = 858+2187t
    m = 858 + 2187 * t
    r = rows_mod(m, 12)
    if r[:6] != [1, 0, 1, 1, 0, 0] or r[6] != 2 or (m >= 5 and first_fire(m, 12) != 6):
        bad += 1
print(f"  m = 858 + 2187·t, t = 0..40 + 3 huge: rows 0..5 = 101100-clean, row 6 = 2,"
      f" first fire = 6 for every member ≥ 5;  mismatches = {bad}")
print("  (all three level-8 lifts 858, 3045, 5232 share m mod 729 = 129 ⇒ the whole class dies at row 6)")

print("\n" + "=" * 78)
print("P5. THE FULL DISPATCH TABLE: class-kernel fire rows of ALL 2187 classes")
fire = {}
for r in range(M7):
    w = pow(4, r, M8)                                     # class kernel: rows 0..7
    fire[r] = next((p for p in range(8) if digit3(w, p) == 2), None)
surv = [r for r in range(M7) if fire[r] is None]
killed = [r for r in range(M7) if fire[r] is not None]
hist = {}
for r in killed: hist[fire[r]] = hist.get(fire[r], 0) + 1
assert surv == SURVIVOR_TABLE7, "computed survivors != banked survivorTable7!"
print(f"  computed survivor set == repo survivorTable7 EXACTLY (128 classes) ✓")
print(f"  killed classes = {len(killed)} = 2187 − 128;  class 858 fire row = {fire[858]}")
print(f"  fire-row histogram (class-kernel depth profile): "
      f"{ {p: hist[p] for p in sorted(hist)} }  (law: 2^(p−1)·3^(7−p), p=1..7)")
assert all(hist[p] == 2**(p - 1) * 3**(7 - p) for p in range(1, 8))
assert sum(hist.values()) == 2059
print(f"  row-1 kills {hist[1]} = all classes ≡ 2 mod 3; row-7 kills {hist[7]} (deepest kernel kills)")

print("\n" + "=" * 78)
print("P6. THE 128 SURVIVORS: class-kernel fire rows = ∞ (NONE dies by class kernel)")
print("     level-8 lift law (d+t)%3: exactly 1 of 3 lifts dies at row 8 — 2-of-3 forever")
lvl8_doom, lvl8_surv = {}, []
for r in surv:
    d8 = digit3(pow(4, r, M9), 8)                          # parent row-8 digit d
    lifts = [(digit3(pow(4, r + t * 2187, M9), 8), t) for t in range(3)]
    doomed = [t for (dt, t) in lifts if dt == 2]
    alive = [t for (dt, t) in lifts if dt != 2]
    assert len(doomed) == 1 and len(alive) == 2 and all((d8 + t) % 3 == dt for (dt, t) in lifts)
    lvl8_doom[r] = doomed[0]
    lvl8_surv += [r + t * 2187 for t in alive]
s8 = []
for c in range(M8):
    wc = pow(4, c, M9)
    if all(digit3(wc, p) != 2 for p in range(9)): s8.append(c)
assert sorted(lvl8_surv) == s8 and len(s8) == 256          # level-8: 256 = 2^8 survivors
print(f"  every survivor class: exactly 1 of its 3 level-8 lifts fires at row 8, 2 survive")
print(f"  level-8 survivor classes = {len(s8)} = 2^8 (perfect binary tree; banked shadow_two_children)")
ck = sum(1 for r in surv if fire[r] is not None)
print(f"  ⇒ class-kernel fire rows of the 128 survivors: ALL ∞ — {ck} of 128 die by class kernel")
print("  ⇒ no class kernel at ANY level can kill a survivor (2-of-3 at every row, forever)")

print("\n  level-8 dispatch of the 128 (r: doomed lift t*, children r+t·2187 for t ≠ t*):")
line = []
for r in surv:
    line.append(f"{r}:t*={lvl8_doom[r]}")
    if len(line) == 8: print("    " + "  ".join(f"{x:>10s}" for x in line)); line = []
if line: print("    " + "  ".join(f"{x:>10s}" for x in line))

print("\n" + "=" * 78)
print("P7. BONUS RECEIPTS (historically loaded classes + smallest members)")
print(f"  refutation #4 deep-lift family {858, 1101, 3288, 7662, 33906}: classes mod 2187 = "
      f"{sorted(set(k % M7 for k in [858, 1101, 3288, 7662, 33906]))}")
print(f"    → 858 dies by class kernel (row 6); 1101/3288/7662/33906 ALL in survivor class 1101"
      " (deeper machinery)")
for k in (1101, 3288, 7662, 33906):
    print(f"    4^{k}: first fire row = {first_fire(k, 40)} (member-specific, ≥ 8 — not class-determined)")
mm = []
for r in surv:
    m0 = r if r >= 5 else r + 2187
    mm.append((m0, first_fire(m0, 400)))
rows_dist = sorted(f for _, f in mm)
print(f"  smallest member ≥ 5 of each residual class fires (member-specific rows "
      f"{rows_dist[0]}..{rows_dist[-1]}, median {rows_dist[64]}): the deeper machinery's first kills")
print(f"  classes of paid shadows 0,1,4 ∈ table: {all(x in surv for x in (0, 1, 4))}")

print("\nA23 VERIFICATION COMPLETE")
