#!/usr/bin/env python3
"""I07 — 3-ADIC CANTOR SET RECOGNIZABILITY — verification layer (fast)."""
import sys, statistics
sys.setrecursionlimit(10000)

def trits(X, n):
    out = []
    for _ in range(n):
        X, r = divmod(X, 3)
        out.append(r)
    return out

def first_dirty_digits(X, rows):
    d = trits(X, rows)
    for p, t in enumerate(d):
        if t == 2: return p
    return None

def cleanquot(n): return (4**n - 1) // 3
def tailmod(s, b): return (4**(3**s * b) - 1) // 3**(s+1)   # canonicalTail s b (exact)
def lteCoeff(s): return tailmod(s, 1)
def prefixOffset(s): return lteCoeff(s) // 3

def shadowLog_table(L):
    """word z < 3^L -> least class r with 4^r = 1+3z mod 3^(L+1)."""
    tab = {}
    for r in range(3**L):
        z = ((4**r - 1) // 3) % 3**L
        if z not in tab: tab[z] = r
    return tab

def survivor_classes(L):
    M = 3**(L+1); out = []
    for r in range(3**L):
        if 2 not in trits(pow(4, r, M), L+1): out.append(r)
    return out

print("="*76)
print("E1  ADDRESS FORMULA: shadowLog L (cleanQuot n % 3^L) = n % 3^L")
ok = True
for L in range(1, 7):
    tab = shadowLog_table(L)
    for n in range(0, 3**L + 40):
        if tab.get(cleanquot(n) % 3**L) != n % 3**L: ok = False; print(f"  FAIL L={L} n={n}")
print(f"  address formula: {'HOLDS (L=1..6, all n<3^L+40)' if ok else 'FAILS'}")

print("="*76)
print("E2  NESTING: shadowLog(L+1) z' % 3^L = shadowLog L (z' % 3^L)")
tabs = {L: shadowLog_table(L) for L in range(1, 7)}
ok = True
for L in range(1, 6):
    for z in tabs[L+1]:
        if tabs[L+1][z] % 3**L != tabs[L].get(z % 3**L, -1):
            ok = False; print(f"  FAIL L={L} z={z}")
print(f"  nesting: {'HOLDS (L=1..5)' if ok else 'FAILS'}")

print("="*76)
print("E3  SHADOW CENSUS via cleanQuot digits (address side) + kill rows")
N = 1200
shadows, kills = [], {}
for n in range(N+1):
    p = first_dirty_digits(cleanquot(n), 4*n + 8)
    if p is None: shadows.append(n)
    else: kills[n] = p
print(f"  E intersect [0,{N}] = {shadows}")
ks = [kills[n] for n in range(5, 300) if n in kills]
print(f"  kill rows n in [5,300): min={min(ks)} max={max(ks)} "
      f"mean={statistics.mean(ks):.1f}")

print("="*76)
print("E4  ZERO-TAIL NORMALIZATION: cleanQuot(3^s b) = 3^s * canonicalTail(s,b)")
ok = True; tkills = {}
for s in range(0, 5):
    b = 1
    while 3**s * b <= 3000:
        n = 3**s * b
        if cleanquot(n) != 3**s * tailmod(s, b): ok = False; print(f"  FAIL s={s} b={b}")
        tkills[(s,b)] = first_dirty_digits(tailmod(s,b), 4*n + 8)
        b += 1
print(f"  normalization identity: {'HOLDS (n<=3000)' if ok else 'FAILS'}")
surv = sorted(set(3**s*b for (s,b),d in tkills.items() if d is None))
print(f"  clean canonical tails -> surviving n = {surv}")
print(f"  unit family b=1, first dirty row of lteCoeff s, s=0..11: "
      f"{[first_dirty_digits(lteCoeff(s), 3*s+14) for s in range(12)]}")
print(f"  origin family b=2, first dirty row of tail(s,2), s=0..11: "
      f"{[first_dirty_digits(tailmod(s,2), 3*s+14) for s in range(12)]}")
print(f"  b=4 family (paid 4 at s=0), first dirty row of tail(s,4), s=0..8: "
      f"{[first_dirty_digits(tailmod(s,4), 3*s+16) for s in range(9)]}")

print("="*76)
print("E5  INTEGER SPINE of the Cantor IFS: 4^a = 4^c + 3j, j<=1")
edges = []
for c in range(0, 10):
    for j in (0, 1):
        v = 4**c + 3*j
        a = 0
        while 4**a < v: a += 1
        if 4**a == v: edges.append((a, c, j))
print(f"  integer->integer predecessor edges (child a, parent c, digit j): {edges}")
ok2 = True
for n in range(2, 300):
    for j in (0, 1):
        v = 4**n - 3*j; c = 0
        while 4**c < v: c += 1
        if 4**c == v: ok2 = False; print(f"  SPINE FAIL n={n} j={j}")
print(f"  no integer genuine predecessor above n=1: {'HOLDS' if ok2 else 'FAILS'}")

print("="*76)
print("E6  STABILIZATION (Law 6): (z_s, u_s) mod 3^j constant for s >= j")
for j in (2, 3, 4, 5):
    vals = {(prefixOffset(s) % 3**j, lteCoeff(s) % 3**j) for s in range(j, 20)}
    print(f"  mod 3^{j}: distinct (z,u) over s in [{j},20): {len(vals)}"
          + (f"  {vals}" if len(vals) <= 2 else "  <-- NOT STABLE"))

print("="*76)
print("E7  TWO-ZONE LIFT: parent kill row vs child kill row (s=1..5, n=1..100)")
exact = True; offs = []
for s in range(1, 6):
    for n in range(1, 101):
        T = tailmod(s+1, n)
        P = tailmod(s, 1+3*n)
        P2 = 1 + 3*(prefixOffset(s) + T % 3**(s+1)) + 3**(s+2)*(T//3**(s+1) + lteCoeff(s)*T)
        if P2 != P: exact = False; print(f"  two-zone EXACT FAIL s={s} n={n}")
        pc = first_dirty_digits(T, 4*n + 3*(s+1) + 8)
        pp = first_dirty_digits(P, 4*n + 3*s + 8)
        if pc is not None and pp is not None: offs.append((s, n, pc, pp, pp-pc))
print(f"  two-zone identity exact (s=1..5, n=1..100): {'HOLDS' if exact else 'FAILS'}")
if offs:
    d = [o[4] for o in offs]
    print(f"  parent-kill-row minus child-kill-row: min={min(d)} max={max(d)} ({len(offs)} pairs)")
    both = len(offs); childonly = 0
    for s in range(1, 6):
        for n in range(1, 101):
            T = tailmod(s+1, n); P = tailmod(s, 1+3*n)
            pc = first_dirty_digits(T, 4*n + 3*(s+1) + 8)
            pp = first_dirty_digits(P, 4*n + 3*s + 8)
            if pc is None and pp is not None: childonly += 1
    print(f"  child clean but parent dirty: {childonly} cases (kill must propagate BOTH ways?)")

print("="*76)
print("E8  IFS SPLIT: exactly 2 clean lifts per survivor; mod-3 split")
for L in range(0, 7):
    surv = survivor_classes(L); surv2 = set(survivor_classes(L+1))
    two_ok = all(sum(1 for t in range(3) if r + t*3**L in surv2) == 2 for r in surv)
    print(f"  L={L}: |survivors|={len(surv)} (=2^{L}={2**L}); 2-clean-lifts: {two_ok}; "
          f"survivor classes mod 3 = {sorted(set(r % 3 for r in surv))}")

print("="*76)
print("ALL I07 CHECKS DONE")
