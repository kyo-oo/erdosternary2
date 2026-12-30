"""Seat PF (Division F): exact-integer verification of the carry-geometry laws.
python3 -I verify_pf.py   (exact integers only)
Conventions (repository): digit3 R p = R//3^p % 3 ; carry4 R p = (4*(R % 3^p))//3^p
mass C d = C + 4*d ; out C d = (C+4*d) % 3 ; next C d = (C+4*d)//3
"""
import random

def d3(R, p): return R // 3**p % 3
def c4(R, p): return (4 * (R % 3**p)) // 3**p
def mass(C, d): return C + 4 * d
def out(C, d): return (C + 4 * d) % 3
def nxt(C, d): return (C + 4 * d) // 3

TABLE = {}  # the quiet move table (C,d) -> next carry, d<2
for C in range(4):
    for d in range(2):
        TABLE[(C, d)] = nxt(C, d)

def first2(R):
    p = 0
    while d3(R, p) != 2: p += 1
    return p
def first2_b(R, lim=400):
    p = 0
    while p < lim and d3(R, p) != 2: p += 1
    return p

fails = 0
def chk(cond, name):
    global fails
    if not cond:
        fails += 1
        print("FAIL", name)

# ---------- C1/C2/C4 on random R and all p in range ----------
random.seed(114)
sample = [random.randrange(0, 3**40) for _ in range(3000)] + [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 256]
sample += [4**K for K in range(1, 60)]
cnt_c2 = cnt_c4 = 0
for R in sample:
    for p in range(0, 42):
        C, d = c4(R, p), d3(R, p)
        chk(C < 4 and d < 3, "C1 bounds")
        chk(c4(R, p + 1) == nxt(C, d), "C2 vertical")
        chk(d3(4 * R, p) == out(C, d), "C2 horizontal")
        chk(mass(C, d) == out(C, d) + 3 * nxt(C, d), "C2 conservation")
        chk((c4(R, p + 1) == 3) == (d == 2 and C != 0), "C4 carry-3 entry")
        chk((c4(R, p + 1) <= 2) == (not (d == 2 and C != 0)), "C4 contrapositive")
        cnt_c2 += 1; cnt_c4 += 1
print("C1/C2/C4 checked on", len(sample), "values of R x 42 rows:", cnt_c2, "cells; fails so far", fails)

# ---------- C3 quiet move table ----------
for (C, d), v in TABLE.items():
    chk(v == (0 if d == 0 and C != 3 else 1 if (d == 0 or C <= 1) else 2), "C3 table closed form")
    chk(v <= 2, "C3 never 3 after quiet row")
    chk((v == 2) == ((C, d) in {(2, 1), (3, 1)}), "C3 next=2 iff (2,1),(3,1)")
    chk((v == 0) == ((C, d) in {(0, 0), (1, 0), (2, 0)}), "C3 next=0 iff (*,0),C!=3")
    chk((v == 1) == ((C, d) in {(3, 0), (0, 1), (1, 1)}), "C3 next=1 iff (3,0),(0,1),(1,1)")
    chk((out(C, d) == 2) == (mass(C, d) in (2, 5)), "C3 CREATE read")
print("C3 quiet move table:", {k: v for k, v in sorted(TABLE.items())}, "fails so far", fails)

# ---------- species table (all 12 cells) ----------
sect = {"SURVIVE": set(), "CREATE": set(), "DESTROY": set(), "NEUTRAL": set()}
for C in range(4):
    for d in range(3):
        m = mass(C, d)
        if d == 2 and out(C, d) == 2: sect["SURVIVE"].add(m)
        elif d != 2 and out(C, d) == 2: sect["CREATE"].add(m)
        elif d == 2: sect["DESTROY"].add(m)
        else: sect["NEUTRAL"].add(m)
print("C8 species by mass:", {k: sorted(v) for k, v in sect.items()})
chk(sect["SURVIVE"] == {8, 11} and sect["CREATE"] == {2, 5} and sect["DESTROY"] == {9, 10}, "C8 sectors")
chk(sect["NEUTRAL"] == {0, 1, 3, 4, 6, 7}, "C8 neutral masses")
chk({mass(3, d) for d in range(2)} == {3, 7}, "C8 (3,d<2) mass 3 or 7")
chk(not ({3, 7} & (sect["SURVIVE"] | sect["CREATE"] | sect["DESTROY"])), "C8 fourth species")

# ---------- C5/C6/C7 on random R ----------
cnt5 = cnt6 = cnt7 = 0
for R in sample:
    f = first2(R) if any(d3(R, p) == 2 for p in range(0, 60)) else 60
    for p in range(0, f):
        C, d = c4(R, p), d3(R, p)
        chk(d < 2 and mass(C, d) < 8, "C5 quiet cell mass<8")
        if p >= 1:
            chk(C <= 2 and (C, d) in {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)}, "C5 six-cell band")
        if p + 1 <= f:
            chk(c4(R, p + 1) == TABLE[(C, d)], "C5 move in table")
        cnt5 += 1
    if f < 60:
        Cf = c4(R, f)
        chk(Cf <= 2, "C6 first-two carry <= 2")
        if f >= 1:
            dp, Cp = d3(R, f - 1), c4(R, f - 1)
            chk((Cf == 0) == (dp == 0), "C6 carry0 iff digit0 below")
            chk(Cf != 1 or dp == 1, "C6 carry1 -> digit1 below")
            chk(Cf != 2 or (dp == 1 and Cp == 2), "C6 carry2 -> (2,1) below")
            chk((out(Cf, 2) == 2) == (Cf == 0), "C6 first-two SURVIVE iff carry 0")
        cnt6 += 1
    for p in range(0, 40):
        if d3(R, p) == 2 and d3(R, p + 1) == 2:
            Cp, Cn = c4(R, p), c4(R, p + 1)
            chk((Cn == 2) == (Cp == 0) and (Cn == 3) == (Cp != 0), "C7 22 word next carry")
            chk(Cp in (0, 3) or Cn in (0, 3), "C7 22 word forces Happy cell (repo L9220 shape)")
            chk((out(Cp, 2) == 2) == (Cp in (0, 3)) and (out(Cn, 2) == 2) == (Cn == 3), "C7 22 word outputs")
            chk((Cp == 0) == (d3(R, p - 1) == 0 and c4(R, p - 1) != 3) if p >= 1 else True, "C7 carry0 iff (digit0, carry!=3) below")
            cnt7 += 1
print("C5 cells:", cnt5, " C6 first-two rows:", cnt6, " C7 22-words:", cnt7, " fails so far", fails)

# ---------- powers of 4: visited cells and moves below the first digit 2 ----------
cells, moves, firstcells, rowsK = set(), set(), {}, 0
maxfirst = 0
for K in range(1, 400):
    if K in (1, 4): continue  # the two quiet powers 4 = 11_3 and 256 = 100111_3 have no digit 2
    X = 4**K
    f = first2_b(X)
    maxfirst = max(maxfirst, f)
    for p in range(0, f):
        C, d = c4(X, p), d3(X, p)
        cells.add((C, d)); moves.add(((C, d), c4(X, p + 1))); rowsK += 1
    firstcells[(c4(X, f), 2)] = firstcells.get((c4(X, f), 2), 0) + 1
print("POW4 K=1..399 except K=1,4: rows below first 2:", rowsK, " max first2:", maxfirst)
print("POW4 visited quiet cells:", sorted(cells))
print("POW4 moves (cell -> next carry):", sorted(moves))
print("POW4 first-two cells {(carry,2): count}:", dict(sorted(firstcells.items())))
chk(cells <= {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1), (2, 1)}, "POW4 six-cell band")
chk(set(firstcells) <= {(0, 2), (1, 2), (2, 2)}, "POW4 first-two never carry 3")
chk(c4(4**1, 0) == 0 and d3(4**1, 0) == 1 and all(d3(4**K, 0) == 1 for K in range(1, 400)), "POW4 row 0")

# ---------- C9/C10 strip laws, root names, R = 4^K ----------
cnt9 = 0
for K in range(0, 30):
    R = 4**K
    for N in range(0, 6):
        for p in range(0, 12):
            W = lambda B, X: (B * (X % 3**p)) // 3**p
            lhs = W(4**N, 4 * R) + 4**N * W(4, R)
            rhs = W(4, 4**N * R) + 4 * W(4**N, R)
            chk(lhs == rhs == W(4**(N + 1), R), "C9 commuting square")
            chk(W(4, R) == c4(R, p), "C9 gstWideCarryS 4 = carry4")
            chk(4 * d3(R, p) + c4(R, p) == d3(4 * R, p) + 3 * c4(R, p + 1), "C10 strip conservation N=0")
            W1 = lambda B, X: (B * (X % 3**(p + 1))) // 3**(p + 1)
            chk(4**(N + 1) * d3(R, p) + W(4**(N + 1), R) == d3(4**(N + 1) * R, p) + 3 * W1(4**(N + 1), R), "C10 strip conservation N")
            cnt9 += 1
print("C9/C10 strip checks:", cnt9, " fails so far", fails)

# ---------- C8 instances: failed-relocation shape (needs ¬CommonTwo(K+1), searched) ----------
def common_two(K):
    X, Y = 4**K, 4**(K + 1)
    for p in range(1, 80):
        if d3(X, p) == 2 and d3(Y, p) == 2: return True
    return False
witness_rows = 0; vacuous = 0
for K in range(1, 400):
    X, Y = 4**K, 4**(K + 1)
    for p in range(1, min(first2_b(X) + 1, 60)):   # the smallest common row is at least first2(X)
        if d3(X, p) == 2 and d3(Y, p) == 2:
            witness_rows += 1
            if not common_two(K + 1):
                chk(c4(Y, p + 1) == 3 and d3(Y, p + 1) < 2, "C8 instance")
            else:
                vacuous += 1
print("C8: (K,p) with digit 2 on both sheets:", witness_rows, "; of which CommonTwo(K+1) holds (hypothesis ¬CommonNext vacuous):", vacuous)
print("TOTAL FAILS:", fails)

# ---------- identify the realized failed-relocation instance(s) ----------
def d3s(X, n): return "".join(str(d3(X, i)) for i in range(n-1, -1, -1))
for K in range(1, 400):
    X, Y = 4**K, 4**(K + 1)
    for p in range(1, min(first2_b(X) + 1, 60)):
        if d3(X, p) == 2 and d3(Y, p) == 2 and not common_two(K + 1):
            Z = 4 * Y
            print("REALIZED failed-relocation instance: K =", K, "p =", p,
                  "| sheet 4^(K+1) cell at row p+1 = (carry, digit) = (%d, %d)" % (c4(Y, p+1), d3(Y, p+1)),
                  "| mass", c4(Y, p+1) + 4 * d3(Y, p+1),
                  "| digit of 4^(K+2) there =", d3(Z, p+1),
                  "| next carry =", c4(Y, p+2))
            print("   4^K      =", d3s(X, 14), "  rows<=%d" % 13)
            print("   4^(K+1)  =", d3s(Y, 14))
            print("   4^(K+2)  =", d3s(Z, 14))
