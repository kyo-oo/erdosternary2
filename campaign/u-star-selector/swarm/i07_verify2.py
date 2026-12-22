#!/usr/bin/env python3
"""I07 part 2 — corrected integer spine, 3-adic predecessor of 4,
x-u_infty pumping demo at the stabilized window, laundering census."""
import sys
sys.setrecursionlimit(10000)

def trits(X, n):
    out = []
    for _ in range(n):
        X, r = divmod(X, 3)
        out.append(r)
    return out

def first_dirty_digits(X, rows):
    for p, t in enumerate(trits(X, rows)):
        if t == 2: return p
    return None

def cleanquot(n): return (4**n - 1) // 3
def tailmod(s, b): return (4**(3**s * b) - 1) // 3**(s+1)
def lteCoeff(s): return tailmod(s, 1)

def shadowLog_table(L):
    tab = {}
    for r in range(3**L):
        z = ((4**r - 1) // 3) % 3**L
        if z not in tab: tab[z] = r
    return tab

print("="*76)
print("E5' INTEGER SPINE (correct IFS child eq): 4^x = 3*4^y + 3j - 2, j = x mod 3")
edges = []
for x in range(0, 120):
    for y in range(0, 120):
        for j in (0, 1):
            if 4**x == 3 * 4**y + 3*j - 2: edges.append((x, y, j))
print(f"  integer edges (child x, parent y, digit j): {edges}")
print("  (expect only the root chain: 0->0 via j=0, 1->0 via j=1)")

print("="*76)
print("E5'' the 3-adic predecessor of 4: Psi_1(4) = log4(85); its word = 28 = 1001_3")
ok = True
for L in range(1, 9):
    # find class c < 3^L with 4^c = 85 mod 3^(L+1)
    M = 3**(L+1); c = None
    for r in range(3**L):
        if pow(4, r, M) == 85 % M: c = r; break
    if c is None: ok = False; print(f"  L={L}: no class (FAIL)"); continue
    w = (85 - 1)//3 % 3**L
    if c != shadowLog_table(L).get(w % 3**L, -1): ok = False; print(f"  L={L}: class mismatch")
print(f"  Psi_1(4) = log4(85) exists in Z_3 at all levels L<=8 with word 28: {ok}")
print(f"  word 28 = 1001_3 : address tail of 4 = (1,0,0,1,0,...) -> an INTEGER word, "
      f"non-integer exponent (85 is not a power of 4)")

print("="*76)
print("E9  x-u_inf PUMPING at the stabilized window: clean W dies under W -> u_inf*W mod 3^j")
for j in (3, 4, 5):
    u = lteCoeff(j+2) % 3**j          # stabilized u_inf mod 3^j (s >= j)
    M = 3**j
    words = [0]
    for _ in range(j):
        words = [3*w + d for w in words for d in (0, 1)]
    doomed = cleanorbit = 0; survivors = []
    for W in words:
        seen, cur, dies = set(), W, False
        for _ in range(2 * 3**j):
            if 2 in trits(cur, j): dies = True; break
            if cur in seen: break
            seen.add(cur); cur = (u * cur) % M
        if dies: doomed += 1
        else: cleanorbit += 1; survivors.append(W)
    print(f"  j={j}: u_inf={u}; clean windows: {len(words)}; die under x-u_inf orbit: {doomed}; "
          f"survive: {survivors}")

print("="*76)
print("E10 LAUNDERING CENSUS: all clean canonical tails tail(s,b), s<=4, b<=250, 3^s*b<=4000")
clean_pairs = []
for s in range(0, 5):
    for b in range(1, 251):
        n = 3**s * b
        if n > 4000 or (b % 3 == 0): continue
        if first_dirty_digits(tailmod(s, b), 4*n + 8) is None:
            clean_pairs.append((s, b, n))
print(f"  clean (s,b) pairs -> n = {clean_pairs}")
print("  (expect exactly n in {1, 4}: (s,b) = (0,1) unit-at-zero, (0,4) the laundering)")
print(f"  the laundering: tail(0,4) = 85 = 1 + 12*tail(1,1) = 1 + 12*7  "
      f"(dirty base 7=21_3 laundered by the s=0 seam)")
print("="*76)
print("DONE")
