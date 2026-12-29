#!/usr/bin/env python3 -I
"""Python cross-check for LEAN-T2 (Operation 114, wave 2).

Integer-form statements (no 3-adic numbers):
  d p x   = x / 3^p % 3                      (LSB-indexed ternary digit)
  e s     = (4^(3^s) - 1) / 3^(s+1)
  q j     = j*(j-1)/2 = C(j,2)               (quadratic binomial coefficient)
  M       = 4^a * j * e(s),  R = M / 3^(s+1)  (R = high part of M above column s)

  A(i)   4^(3^s) = 1 + 3^(s+1) e(s)              [divisibility]
  A(ii)  3^(s+2) does not divide 4^(3^s) - 1     [<=> e(s) % 3 != 0; in fact e(s) % 3 == 1]
  Rec    e(s+1) = e(s) * (1 + 3^(s+1) e(s) + 3^(2s+1) e(s)^2)
  I      s>=1, j>=1, 4^a < 3^(s+1):  d_(s+1+i)(4^K) = d_i(M mod 3^(s+1))  for all i<=s, K = a + 3^s j
  Lx     d_(s+1)(4^a j e(s+1)) = (R + 4^a j e(s)^2 + 3^s 4^a j e(s)^3) % 3      (exact, all j)
  Ls     s>=1: d_(s+1)(4^a j e(s+1)) = (R + j) % 3                                (uses e(s)%3=1, 4^a%3=1)
  Ex     4^a < 3^(s+1): d_(2s+2)(4^K) = (R + 4^a q(j) e(s)^2) % 3                 (exact, all j)
  II     s>=1, 3 !| j, 4^a < 3^(s+1): d_(2s+2)(4^K) = (d_(s+1)(4^a j e(s+1)) + 2) % 3
  II'    s>=1, 3 !| j:            d_(2s+2)(4^K) = (R + j + 2) % 3
"""
import random
import sys

def d(p, x):
    return x // 3 ** p % 3

def dpow(p, K):
    """Oracle from the task: digit p of 4^K."""
    return pow(4, K, 3 ** (p + 1)) // 3 ** p % 3

def e(s):
    return (4 ** 3 ** s - 1) // 3 ** (s + 1)

def q(j):
    return j * (j - 1) // 2

def amax(s):
    a = 0
    while 4 ** (a + 1) < 3 ** (s + 1):
        a += 1
    return a

def first_hit(K, lim):
    for p in range(lim):
        if dpow(p, K) == 2:
            return p
    return None

counts = {}
def tally(name, ok):
    ok_n, tot_n = counts.get(name, (0, 0))
    counts[name] = (ok_n + (1 if ok else 0), tot_n + 1)

# ---------------- Goal A ----------------
S = 12
for s in range(S):
    tally("A(i): 4^(3^s) = 1 + 3^(s+1) e(s)", 4 ** 3 ** s == 1 + 3 ** (s + 1) * e(s))
    tally("A(i'): 3^(s+1) | 4^(3^s)-1", (4 ** 3 ** s - 1) % 3 ** (s + 1) == 0)
    tally("A(ii): 3^(s+2) !| 4^(3^s)-1", (4 ** 3 ** s - 1) % 3 ** (s + 2) != 0)
    tally("e(s) % 3 == 1", e(s) % 3 == 1)
    tally("v3(4^(3^s)-1) == s+1 exactly", (4 ** 3 ** s - 1) % 3 ** (s + 1) == 0 and (4 ** 3 ** s - 1) % 3 ** (s + 2) != 0)
for s in range(S - 1):
    tally("Rec: e(s+1) = e(s)(1 + 3^(s+1) e(s) + 3^(2s+1) e(s)^2)",
          e(s + 1) == e(s) * (1 + 3 ** (s + 1) * e(s) + 3 ** (2 * s + 1) * e(s) ** 2))
print("e(s) for s=0..5:", [e(s) for s in range(6)])

# ---------------- Bonus: full LTE with v3 ----------------
def v3(n):
    v = 0
    while n % 3 == 0:
        n //= 3
        v += 1
    return v
for n in range(1, 1500):
    v = v3(n)
    tally("LTE full: 3^(v3+1) | 4^n-1", (4 ** n - 1) % 3 ** (v + 1) == 0)
    tally("LTE full: 3^(v3+2) !| 4^n-1", (4 ** n - 1) % 3 ** (v + 2) != 0)
    tally("LTE full: n = 3^v3 * m, 3 !| m", n == 3 ** v * (n // 3 ** v) and (n // 3 ** v) % 3 != 0)

# ---------------- Goal I / II ----------------
random.seed(114)
SMAX = 7
JMAX = 60
for s in range(1, SMAX + 1):
    A = amax(s)
    for a in range(A + 1):
        for j in list(range(0, JMAX + 1)) + [random.randint(JMAX, 3 ** (s + 3)) for _ in range(40)]:
            K = a + 3 ** s * j
            M = 4 ** a * j * e(s)
            R = M // 3 ** (s + 1)
            Mr = M % 3 ** (s + 1)
            # Goal I
            good = all(dpow(s + 1 + i, K) == d(i, Mr) for i in range(s + 1))
            tally("I: d_(s+1+i)(4^K) = d_i(M mod 3^(s+1)), i<=s (j>=1)", good or j == 0)
            tally("I: same, j=0 too", good)
            good2 = all(dpow(s + 1 + i, K) == d(i, M) for i in range(s + 1))
            tally("I (no mod): d_(s+1+i)(4^K) = d_i(M), i<=s", good2)
            good3 = all(dpow(i, K) == d(i, 4 ** a) for i in range(s + 1))
            tally("I (low part): d_i(4^K) = d_i(4^a), i<=s", good3)
            # Lx, Ls
            Lx = (R + 4 ** a * j * e(s) ** 2 + 3 ** s * 4 ** a * j * e(s) ** 3) % 3
            tally("Lx: d_(s+1)(4^a j e(s+1)) = (R + 4^a j e^2 + 3^s 4^a j e^3) % 3",
                  d(s + 1, 4 ** a * j * e(s + 1)) == Lx)
            tally("Ls: d_(s+1)(4^a j e(s+1)) = (R + j) % 3", d(s + 1, 4 ** a * j * e(s + 1)) == (R + j) % 3)
            # Ex
            Ex = (R + 4 ** a * q(j) * e(s) ** 2) % 3
            tally("Ex: d_(2s+2)(4^K) = (R + 4^a q(j) e(s)^2) % 3", dpow(2 * s + 2, K) == Ex)
            tally("Ex': q(j) == comb(j,2)", q(j) == __import__("math").comb(j, 2))
            # II
            if j % 3 != 0:
                goodII = dpow(2 * s + 2, K) == (d(s + 1, 4 ** a * j * e(s + 1)) + 2) % 3
                tally("II: d_(2s+2)(4^K) = (d_(s+1)(4^a j e(s+1)) + 2) % 3  [3 !| j]", goodII)
                tally("II': d_(2s+2)(4^K) = (R + j + 2) % 3  [3 !| j]", dpow(2 * s + 2, K) == (R + j + 2) % 3)
                tally("q(j) % 3 == (j+2) % 3 [3 !| j]", q(j) % 3 == (j + 2) % 3)
            else:
                goodII = dpow(2 * s + 2, K) == (d(s + 1, 4 ** a * j * e(s + 1)) + 2) % 3
                tally("COUNTER-CHECK, expected 0/1082: II formula holds when 3 | j", goodII)

# hypothesis 4^a < 3^(s+1) is really needed for Goal I
viol = 0
tot = 0
for s in range(1, 6):
    for a in range(amax(s) + 1, amax(s) + 3):
        for j in range(1, 40):
            K = a + 3 ** s * j
            M = 4 ** a * j * e(s)
            tot += 1
            if not all(dpow(s + 1 + i, K) == d(i, M % 3 ** (s + 1)) for i in range(s + 1)):
                viol += 1
print(f"Goal I without hypothesis 4^a < 3^(s+1): violations {viol}/{tot}")
# hypothesis 3 !| j is really needed for II
viol = 0
tot = 0
for s in range(1, 6):
    for a in range(amax(s) + 1):
        for j in range(3, 60, 3):
            K = a + 3 ** s * j
            tot += 1
            if dpow(2 * s + 2, K) != (d(s + 1, 4 ** a * j * e(s + 1)) + 2) % 3:
                viol += 1
print(f"Goal II without hypothesis 3 !| j: violations {viol}/{tot}")

# ---------------- Goal D: concrete instances ----------------
print("--- Goal D concrete instances (a, s, j) ---")
for (a, s, j) in [(0, 1, 1), (0, 1, 2), (1, 1, 1), (0, 2, 1)]:
    K = a + 3 ** s * j
    X = 4 ** K
    digs = [d(p, X) for p in range(2 * s + 4)]
    L = [d(i, 4 ** a * j * e(s + 1)) for i in range(s + 2)]
    print(f"(a,s,j)=({a},{s},{j}) K={K} 4^K={X} digits LSB p=0..{2*s+3}: {digs}")
    print(f"    2s+2={2*s+2}, d_(2s+2)={dpow(2*s+2, K)}, L (from e(s+1)) L_0..L_(s+1)={L}, "
          f"(L_(s+1)+2)%3={(L[s+1]+2)%3}, first 2 at p={first_hit(K, 2*s+8)}, "
          f"oracle-vs-direct agree={all(dpow(p,K)==d(p,X) for p in range(2*s+4))}")

# explicit values behind quadratic_edge_values
vals = [d(4, 4 ** 3), d(2, e(2)), d(4, 4 ** 6), d(2, 2 * e(2)), d(4, 4 ** 4), d(2, 4 * e(2)), d(6, 4 ** 9), d(3, e(3))]
tally("D: quadratic_edge_values == [0,1,2,0,0,1,2,0]", vals == [0, 1, 2, 0, 0, 1, 2, 0])

# first_hit_at_quadratic_edge_general as an implication over a labelled range
print("--- first_hit_at_quadratic_edge_general: implication over s=1..5, a<=A(s), j<=120, 3!|j ---")
n_ant = n_cons = 0
for s in range(1, 6):
    for a in range(amax(s) + 1):
        for j in range(1, 121):
            if j % 3 == 0:
                continue
            K = a + 3 ** s * j
            hlow = all(d(i, 4 ** a) != 2 for i in range(s + 1))
            hlin = all(d(i, 4 ** a * j * e(s)) != 2 for i in range(s + 1))
            hL = d(s + 1, 4 ** a * j * e(s + 1)) == 0
            if hlow and hlin and hL:
                n_ant += 1
                ok = all(dpow(p, K) != 2 for p in range(2 * s + 2)) and dpow(2 * s + 2, K) == 2
                tally("S: (hlow ∧ hlin ∧ hL) ⟹ first digit 2 of 4^K is at 2s+2", ok)
print(f"antecedent true in {n_ant} cases")
# converse-ish sanity: when the first hit IS at 2s+2 the antecedent holds
for s in range(1, 6):
    for a in range(amax(s) + 1):
        for j in range(1, 121):
            if j % 3 == 0:
                continue
            K = a + 3 ** s * j
            if first_hit(K, 2 * s + 3) == 2 * s + 2:
                ok = (all(d(i, 4 ** a) != 2 for i in range(s + 1))
                      and all(d(i, 4 ** a * j * e(s)) != 2 for i in range(s + 1))
                      and d(s + 1, 4 ** a * j * e(s + 1)) == 0)
                tally("S converse: first hit at 2s+2 ⟹ (hlow ∧ hlin ∧ hL)", ok)

print("--- search for small (a,s,j), 3 !| j, with FIRST digit 2 exactly at 2s+2 ---")
found = []
for s in range(1, 5):
    for a in range(amax(s) + 1):
        for j in range(1, 400):
            if j % 3 == 0:
                continue
            K = a + 3 ** s * j
            if first_hit(K, 2 * s + 3) == 2 * s + 2:
                found.append((a, s, j, K))
                break
for row in found[:12]:
    print("   ", row)
# sanity on the chosen ones, full check of first hit below 2s+2 and hit at 2s+2
for (a, s, j, K) in found[:6]:
    ok = all(dpow(p, K) != 2 for p in range(2 * s + 2)) and dpow(2 * s + 2, K) == 2
    tally("D: first hit at 2s+2 (found instances)", ok)
    tally("D: 4^a quiet", all(d(p, 4 ** a) != 2 for p in range(a * 2 + 2)))
    tally("D: L_0..L_s in {0,1}", all(d(i, 4 ** a * j * e(s)) in (0, 1) for i in range(s + 1)))
    tally("D: L_(s+1) = 0", d(s + 1, 4 ** a * j * e(s + 1)) == 0)

print("--- summary of tallies ---")
for k in counts:
    print(f"{k}: {counts[k][0]}/{counts[k][1]}")
bad = [k for k in counts if counts[k][0] != counts[k][1] and not k.startswith("COUNTER-CHECK")]
print("FAILS:", bad if bad else "none")
sys.exit(1 if bad else 0)
