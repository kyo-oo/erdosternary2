# KC-04 TASK 1 — full anatomy of n = 871070230939 + Theorem-A survivor path + Task-5 factor receipts.
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-04')
from kc04_lib import *
from sympy import factorint, isprime

n = N
print("=" * 78)
print("TASK 1 — FULL ANATOMY OF n = 871070230939 (the only F1 primitive non-quiet core)")
print("=" * 78)

# --- 1.1 digit structure of n -------------------------------------------------
s_n = "10002021101101022112201011"          # banked (A-13 log)
assert be_str(n) == s_n, "n ternary mismatch vs banked"
assert ter_le(n) == ter_le2(n), "two digit extractors disagree (n)"
print("n = %d" % n)
print("n = %s_3   (span = %d trits, top col %d)  [matches A-13 banked string]" % (s_n, span1(n), top(n)))
print("extractor cross-check ter_le == ter_le2: True ;  3^25 < n < 3^26:", POW3[25] < n < POW3[26])
print("little-endian digits with columns (2s marked):")
ds = ter_le(n)
line0 = "col :"; line1 = "dig :"
for c in range(26):
    line0 += " %2d" % c
    line1 += "  %d%s" % (ds[c], "*" if ds[c] == 2 else " ")
print(line0); print(line1)
S = supp2(n)
print("supp2(n) =", S, "  #2s = %d ; first2(n) = %d ; n mod 3 = %d ; n mod 9 = %d ; v3(n) = 0" % (len(S), first2(n), n % 3, n % 9))
assert S == [5, 6, 9, 10, 19, 21] and first2(n) == 5 and n % 3 == 1 and n % 9 == 4
print("2s before col 19: %d  (cols %s)   [brief said 'TWO 2-digits before 19' — actual: four]" % (len([c for c in S if c < 19]), [c for c in S if c < 19]))

# --- 1.2 4n^3: full digit string ---------------------------------------------
X = 4 * n ** 3
X2 = pow(n, 3) * 4
assert X == X2 == 2643744656392198266634664651701704076, "4n^3 value mismatch"
assert ter_le(X) == ter_le2(X)
assert quiet1(X) and quiet2(X) and not quiet1(n ** 3)
print()
print("4n^3 = %d   [two computations agree]" % X)
print("4n^3 quiet: True (BOTH extractors) ;  n^3 quiet: False (first2(n^3) = %d)" % first2(n ** 3))
sx = be_str(X)
print("4n^3 = %s_3" % sx)
print("span(4n^3) = %d trits (TWO methods: digit-len = %d, power-compare = %d); top col = %d" % (span1(X), span1(X), span2(X), top(X)))
assert span1(X) == span2(X) == 77 and top(X) == 76
print("[convention: A-13 log's 'span(4n^3) = 76' = TOP index; KC-02/03's M = 77 = TRIT COUNT; T = 78]")
print("4n^3 digits, columns 76..0 in rows of 10 (big-endian order):")
dx = ter_le(X)
for hi in range(76, -1, -10):
    lo = max(hi - 9, 0)
    print("  cols %2d..%2d : %s" % (hi, lo, ''.join(str(dx[c]) for c in range(hi, lo - 1, -1))))
print("bottom digit d_0 = %d, top digit d_76 = %d  (unit-1 bottom, unit-1 top — quiet block)" % (dx[0], dx[76]))

# --- 1.3 window machine decomposition ----------------------------------------
p = first2(n)
n0 = n % POW3[p]
w = (n - n0) // POW3[p]
assert n == n0 + POW3[p] * w
print()
print("--- window machine: p = first2(n) = %d ---" % p)
print("n0 = n mod 3^5 = %d = %s_3 : quiet %s, n0 mod 3 = %d (3-free unit case)" % (n0, be_str(n0), quiet1(n0), n0 % 3))
print("w  = (n-n0)/3^5 = %d ; w mod 3 = %d (expect 2)" % (w, w % 3))
A = 4 * n0 ** 3; B = 4 * n0 * n0 * w; C = 4 * n0 * w * w; D = 4 * w ** 3
assert X == A + B * POW3[p + 1] + C * POW3[2 * p + 1] + D * POW3[3 * p], "four-term identity FAILS"
print("four-term identity 4n^3 = A + B*3^6 + C*3^11 + D*3^15 : True")
print("  A = 4n0^3   = %-12d = %s_3   (span %d)" % (A, be_str(A), span1(A)))
print("  B = 4n0^2 w = %-12d = %s_3   (enters col 6;  B mod 3 = %d = SEED)" % (B, be_str(B), B % 3))
print("  C = 4n0 w^2 = %-12d = %s_3  (enters col 11 = 2p+1)" % (C, be_str(C)))
print("  D = 4 w^3   = %-12d = %s_3 (enters col 15 = 3p;  D mod 3 = %d)" % (D, be_str(D), D % 3))

# --- 1.4 absorption table (the carry chain), columns 0..25 ---------------------
wm = window_machine(n, 4, 25)
rows = wm['rows']
print()
print("--- absorption table: 4n^3 digit-by-digit (a=A, b=B-term, c=C-term, d=D-term) ---")
print("  col |  a   b   c   d | cin | sum | dig | cout")
for (col, a, b, c3, u, cin, s, dg, cout) in rows:
    mark = ""
    if col == 6: mark = " <- SEED (b=2 forced) lands: 1+2 = 3 -> digit 0, carry 1"
    if col == 7: mark = " <- carry 1 + b=2 : 3 -> digit 0, carry 1"
    if col == 8: mark = " <- chain from seed DIES (carry 0 out)"
    if col == 10: mark = " <- RE-IGNITION: A's own 2 (a=2) meets b=2: 4 -> digit 1, carry 1"
    if col == 11: mark = " <- C-term enters (c=1)"
    if col == 15: mark = " <- D-term enters (d=2 forced)"
    print("  %3d |  %d   %d   %d   %d |  %d  |  %d  |  %d  |  %d%s" % (col, a, b, c3, u, cin, s, dg, cout, mark))
assert [r[7] for r in rows] == dx[:26], "ripple table disagrees with actual 4n^3 digits"
print("table digits == actual 4n^3 digits, cols 0..25: True (26/26)")

# seed prediction check (brief sec.4)
a6, c5 = digit(A, 6), 0
allowed = {(1, 0), (0, 1), (2, 0), (1, 1)}
print()
print("seed check: d_6(4n^3) = (a_6 + 2 + c_5) mod 3 with (a_6,c_5) = (%d,%d) in allowed set %s : %s" % (a6, c5, sorted(allowed), (a6, c5) in allowed))
print("  a_6 + 2 + c_5 = %d -> digit %d, carry c_6 = %d ALWAYS injected into col 7 : True" % (a6 + 2 + c5, (a6 + 2 + c5) % 3, (a6 + 2 + c5) // 3))
assert digit(X, 6) == 0 and rows[6][8] == 1

# window [p+2, 2p] = [7,10]
win = [rows[c] for c in range(7, 11)]
print("window [p+2,2p] = [7,10]: C/D-term contributions all zero:", all(r[3] == 0 and r[4] == 0 for r in win), "(machine: C enters at 11 = 2p+1, D at 15 = 3p) : True")
print("window digits d_7..d_10 = '%s'  (all-zero? %s)  -> 'forced-ZERO window' literal claim FALSE; forced-QUIET holds" % (''.join(str(r[7]) for r in win), all(r[7] == 0 for r in win)))
assert ''.join(str(r[7]) for r in win) == "0101"
print("C first nonzero at col %d (expect 11); D first nonzero at col %d (expect 15)" %
      (next(c for c in range(11, 26) if rows[c][3] != 0), next(c for c in range(15, 26) if rows[c][4] != 0)))

# forced-2 events in the critical zone 6..15 and carry profile
print()
print("forced-2 perturbations in cols 6..15 (any term digit = 2) and their absorption:")
for (col, a, b, c3, u, cin, s, dg, cout) in rows[:16]:
    twos = [nm for nm, v in (("a", a), ("b", b), ("c", c3), ("d", u)) if v == 2]
    if twos and col >= 6:
        print("  col %2d: 2s in %s ; sum = %d -> digit %d (quiet: %s)" % (col, twos, s, dg, dg <= 1))
# full carry profile out to col 76
wmf = window_machine(n, 4, 76)
assert [r[7] for r in wmf['rows']] == dx and wmf['rows'][76][8] == 0, "full ripple mismatch"
carries = [r[0] for r in wmf['rows'] if r[8] == 1]
print("carry-out = 1 at columns:", carries)
print("  seed chain: 6->7->8 then dies at 8; re-ignited at 10 (2+2 collision), burns through 13;")
died = [c for c in range(14, 77) if wmf['rows'][c][8] == 0]
print("  first col >= 14 with carry-out 0: %d ; #cols with carry-out 1 (of 77): %d" % (died[0] if died else -1, len(carries)))

# --- 1.5 Theorem A: n as an infinite survivor path ----------------------------
print()
print("--- Theorem A (KA-01) survivor path: n dodges the killed child at EVERY node ---")
cnt, fail = theoremA_path(n, 80)
print("t = 1..80: parent quiet mod 3^t: %d/80 ; child-digit law (D + 4r^2 j) mod 3: %d/240 ;" % (cnt['quiet'], cnt['childlaw']))
print("exactly-one-child-dies: %d/80 ; n's digit != killed child j*: %d/80 ; failures: %s" % (cnt['onedies'], cnt['dodge'], fail if fail else "NONE"))
assert not fail
r5 = n % POW3[5]
D6 = digit(4 * r5 ** 3, 6)
print("worked example t=5: r = n mod 3^5 = %d, D = d_6(4r^3) = %d, killed child j* = (2-D) mod 3 = %d, n's digit at col 5 = %d -> DODGED" % (r5, D6, (2 - D6) % 3, digit(n, 5)))

# --- Task 5 receipts: factorization & power-of-2 exclusion --------------------
print()
print("=" * 78)
print("TASK 5 — POWER-OF-2 EXCLUSION RECEIPTS")
print("=" * 78)
f = factorint(n)
td = {}
x = n
q = 2
while q * q <= x:
    while x % q == 0:
        td[q] = td.get(q, 0) + 1
        x //= q
    q += 1
if x > 1:
    td[x] = td.get(x, 0) + 1
print("factorint (sympy): %s ; trial division: %s ; agree: %s" % (f, td, f == td))
assert f == {254731: 1, 3419569: 1} == td
for pr in (254731, 3419569):
    ok1 = isprime(pr)
    x2 = pr; ok2 = True; q = 2
    while q * q <= x2:
        if x2 % q == 0:
            ok2 = False; break
        q += 1
    print("  %d prime: sympy %s + trial division %s (two methods)" % (pr, ok1, ok2))
    assert ok1 and ok2
print("254731 | n: %s ; n odd: %s ; n mod 4 = %d => n is NOT a power of 2 (hence not of 4): trivial" % (n % 254731 == 0, n % 2 == 1, n % 4))
print("forest members sampled (j = 78..85, depth-2 j2 = 312) all divisible by 254731:")
ok = all((n * (POW3[j] + 1)) % 254731 == 0 for j in range(78, 86))
ok2 = (n * (POW3[78] + 1) * (POW3[312] + 1)) % 254731 == 0
print("  j=78..85: %s (8/8) ; depth-2: %s" % (ok, ok2))
assert ok and ok2
print()
print("ALL TASK-1 + TASK-5 CHECKS: PASS")
