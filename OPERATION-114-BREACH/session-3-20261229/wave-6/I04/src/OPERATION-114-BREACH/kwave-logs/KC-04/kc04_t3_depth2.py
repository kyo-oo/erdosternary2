# KC-04 TASK 3 — DEPTH-2: n*(3^78+1)*(3^j2+1): span law, threshold, chain law M_k = 4^k*(M+1)-1.
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-04')
from kc04_lib import *

n = N
block = ter_le(4 * n ** 3)            # 77-trit quiet block of 4n^3
assert len(block) == 77

print("=" * 78)
print("TASK 3 — DEPTH-2 CHAIN: m2 = n*(3^78+1)*(3^j2+1)")
print("=" * 78)

# ---- the depth-1 block B1 = 4*(n*(3^78+1))^3 ---------------------------------
m1 = n * (POW3[78] + 1)
B1 = 4 * m1 ** 3
B1_2 = (4 * n ** 3) * (POW3[234] + POW3[157] + POW3[79] + 1)     # second method (4-copy identity)
assert B1 == B1_2
assert quiet1(B1) and quiet2(B1)
assert span1(B1) == span2(B1) == 311 and top(B1) == 310
print("B1 = 4*(n*(3^78+1))^3 : quiet True (both extractors);")
print("  span = %d trits (two methods), top col = %d ; = 3*78+77 = %d and = 4*(77+1)-1 = %d  [chain law k=1]" % (span1(B1), top(B1), 3 * 78 + 77, 4 * 78 - 1))
assert 3 * 78 + 77 == 311 and 4 * 78 - 1 == 311
print("  bottom digit %d, top digit %d (unit-1/unit-1 quiet block, same signature as 4n^3)" % (digit(B1, 0), digit(B1, 310)))
print("  4-copy digit layout: block copies at cols [0..76],[79..155],[157..233],[234..310]; zeros at 77,78,156:",
      all(B1 // POW3[o] % POW3[77] == 4 * n ** 3 for o in (0, 79, 157, 234))
      and all(digit(B1, c) == 0 for c in (77, 78, 156)))
assert all(digit(B1, c) == 0 for c in (77, 78, 156))

# ---- depth-2 j2 scan around the guessed threshold ------------------------------
print()
print("--- j2 scan (dirty below threshold, clean above) ---")
print(" j2 | quiet(4m2^3) (x2) | #2s | supp2(4m2^3)")
res = {}
for j2 in range(305, 316):
    m2 = m1 * (POW3[j2] + 1)
    X = 4 * m2 ** 3
    q = quiet1(X)
    assert q == quiet2(X)
    res[j2] = q
    s2 = supp2(X)
    print(" %3d | %-17s | %3d | %s" % (j2, q, len(s2), s2 if s2 else "[] (clean)"))
thr = min(j for j in res if res[j])
assert thr == 312 and all(res[j] for j in range(312, 316)) and not any(res[j] for j in range(305, 312))
print("=> depth-2 threshold T1 = %d : j2 <= 311 dirty, j2 >= 312 clean" % thr)
print("   [TASK BRIEF GUESSED 'j2 >= 311 pass' — REFUTED: j2 = 311 is dirty, exactly one 2 at 3*311 = 933]")
print("   [STRUCTURE: B1 has 311 trits, so clean iff j2-1 >= 311 iff j2 >= 312 = M1+1 = 4*78 = 4*T0]")

# ---- boundary receipts j2 = 309, 310, 311 (structural explanation) -------------
print()
print("boundary receipts: four super-copies of B1 (311 trits) at 0, j2+1, 2j2+1, 3j2:")
for j2 in (309, 310, 311, 312):
    offs = [0, j2 + 1, 2 * j2 + 1, 3 * j2]
    gaps = [offs[1] - offs[0], offs[2] - offs[1], offs[3] - offs[2]]
    slack = [g - 311 for g in gaps]
    m2 = m1 * (POW3[j2] + 1)
    X = 4 * m2 ** 3
    tiled = tile(ter_le(B1), offs)
    eq = (tiled == ter_le(X))
    print("  j2 = %d: gaps %s ; slack-311 %s ; tile==direct %s ; supp2 = %s" %
          (j2, gaps, slack, eq, supp2(X) if supp2(X) else "[] (clean)"))
    assert eq
X310 = 4 * (m1 * (POW3[310] + 1)) ** 3
X311 = 4 * (m1 * (POW3[311] + 1)) ** 3
print("  j2 = 310: 2s at %s  -> 621 = 2j2+1 (copy1/copy2 boundary 1+1), 930 = 3j2 (B1[309]+B1[0]), 931 (B1[310]+B1[1])" % supp2(X310))
print("     B1[309] = %d, B1[1] = %d, B1[310] = %d, B1[0] = %d" % (digit(B1, 309), digit(B1, 1), digit(B1, 310), digit(B1, 0)))
assert supp2(X310) == [621, 930, 931]
print("  j2 = 311: supp2 = %s ; EXACTLY ONE 2 at column 3*311 = 933 (= B1 top 1 + B1 bottom 1) : %s" %
      (supp2(X311), supp2(X311) == [933]))
assert supp2(X311) == [933]

# ---- depth-2 clean member: M2 and the 16-copy identity -------------------------
m2c = m1 * (POW3[312] + 1)
X2 = 4 * m2c ** 3
assert quiet1(X2) and quiet2(X2)
sp2 = span1(X2)
assert sp2 == span2(X2) == 3 * 312 + 311 == 1247 and top(X2) == 1246
print()
print("clean depth-2 member j2 = 312: 4m2^3 quiet (both extractors); span = %d = 3*312+311 = 4*312-1 [chain law k=2]" % sp2)
offs16 = sorted(a + b for a in (0, 79, 157, 234) for b in (0, 313, 625, 936))
t16 = tile(block, offs16)
t4 = tile(ter_le(B1), [0, 313, 625, 936])
dX = ter_le(X2)
print("16-copy tiling (block 4n^3 at offsets {0,79,157,234}+{0,313,625,936}) == direct digits:", t16 == dX)
print(" 4-super-copy tiling (B1 at 0,313,625,936)                          == direct digits:", t4 == dX)
assert t16 == dX == t4
print("16 offsets distinct:", len(set(offs16)) == 16)

# ---- chain law table -----------------------------------------------------------
print()
print("--- chain law (span convention M = trit count, T = M+1 = threshold) ---")
print("  k |  T_k = 78*4^k |  M_k = 78*4^k - 1 (computed) | verify")
M0, T0 = 77, 78
rows = []
for k in (0, 1, 2):
    Tk = 78 * 4 ** k
    Mk = 78 * 4 ** k - 1
    rows.append((k, Tk, Mk))
print("  0 |  %3d          |  %3d (span 4n^3)      | computed: %d" % (T0, M0, span1(4 * n ** 3)))
print("  1 |  %3d          |  %3d (span B1)       | computed: %d" % (rows[1][1], rows[1][2], span1(B1)))
print("  2 |  %3d         |  %3d (span 4m2c^3)  | computed: %d" % (rows[2][1], rows[2][2], sp2))
assert span1(4 * n ** 3) == 77 and span1(B1) == 311 and sp2 == 1247
print("  => T_(k+1) = 4*T_k ; M_(k+1) = 3*T_k + M_k = 4*T_k - 1 = 4^k*78 - 1  [brief's M_k = 4^k*(M+1)-1 with M = 77]")
print("  => dirty boundary at every depth: j = T_k - 1 gives EXACTLY ONE 2 at column 3*(T_k - 1):")
print("     k=0: j=77 -> col 231 (VERIFIED) ; k=1: j2=311 -> col 933 (VERIFIED)")
print()
print("ALL TASK-3 CHECKS: PASS")
