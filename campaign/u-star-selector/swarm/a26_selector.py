#!/usr/bin/env python3
# A26 — THE ENDGAME SELECTOR (integration seat): exact case split over
# (stratum k, anchor c, class m mod 2187, j-lane) + the precise residual count.
# All arithmetic exact (big-int python). u* = log(4)/3 = coherent LTE limit of lteCoeff.
import sys
from collections import Counter, defaultdict

D   = 60                 # u* working precision (digits 0..D-1)
MOD = 3**D
BIG = 1 << 30

# ---------- u* (stable LTE tower; lteCoeff s = (4^(3^s)-1)/3^(s+1) -> u*) ----------
sbig = D + 2
LTC  = (pow(4, 3**sbig, 3**(sbig+1+D)) - 1) // 3**(sbig+1)
USTAR = LTC % MOD                     # u* mod 3^D (lteCoeff sbig mod 3^D)

def v3(n):
    if n == 0: return BIG
    v = 0
    while n % 3 == 0: n //= 3; v += 1
    return v

def dg(x, p): return (x // 3**p) % 3

def rho(n, cap=D):                    # first dirty digit of n*u* (cap = search bound)
    x = (n % MOD) * USTAR % MOD
    p = 0
    while p < cap:
        if x % 3 == 2: return p
        x //= 3; p += 1
    return cap

# receipts: u* digits (I23) and drop-formula spot checks (I23/A16)
assert [dg(USTAR,p) for p in range(12)] == [1,2,1,0,2,2,0,1,0,2,1,2]
def drop(m):
    c,k = anchor(m); j=(m-c)//3**k; r=rho(4**c*j)
    return (k+1+r) if r<=k else None
def first_dirty(m, cap=48):
    x = pow(4, m, 3**cap); p=0
    while p < cap:
        if x % 3 == 2: return p
        x //= 3; p += 1
    return cap

# ---------- level-7 survivor classes S7 (rows 0..7 clean; |S7|=128) ----------
S7 = []
for r in range(2187):
    w = pow(4, r, 3**8)
    ok = True
    x = w
    for p in range(8):
        if x % 3 == 2: ok=False; break
        x //= 3
    if ok: S7.append(r)
assert len(S7) == 128, len(S7)

# ---------- anchor rule (I23/A16): m=2 mod 3 dead; 0->c=0; 1->c=1 unless v3(m-4)>=5 ----------
def anchor(m):
    r = m % 3
    if r == 2: return None
    if r == 0: return (0, v3(m))
    if v3(m-4) >= 5: return (4, v3(m-4))
    return (1, v3(m-1))

# ---------- per-class structure: anchor, stratum, pinned lane, pinned-spine cleanliness ----------
info = {}
for r in S7:
    deep = r in (0,1,4)
    c,k = anchor(r)
    if deep: k = None                      # k >= 7 (deep strata)
    info[r] = {'deep':deep,'c':c,'k':k}
anchor_census = Counter((info[r]['c'], info[r]['deep']) for r in S7)

# core census for anchor-0 shallow classes (A16/I23: 31 core-4 + 31 core-7 + 729 + 0)
core_census = Counter()
for r in S7:
    if info[r]['c']==0 and not info[r]['deep']:
        core_census[(r//3**info[r]['k']) % 9] += 1

# pinned-lane spine verification: class pins j mod 3^(7-k), hence digits 0..6-k of j*V_c;
# the SPINE window reads digits 0..k -> pinned overlap i <= min(k, 6-k) MUST be clean (rows <= 7 of
# 4^m are pinned by the class and clean in S7) — the class-level coincidence lemma:
pinned_clean = 0; pinned_total = 0; coinc_ok = True
for r in S7:
    if info[r]['deep']: continue
    c,k = info[r]['c'], info[r]['k']
    j0 = ((r-c)//3**k) % 3**(7-k)
    x = j0 * (4**c % 3**(7-k)) * USTAR % 3**(7-k)   # pinned digits of j*V_c = j*4^c*u*
    w = min(k, 6-k)
    if any(dg(x,p)==2 for p in range(w+1)): coinc_ok = False
    pinned_total += 1
assert coinc_ok, "pinned-spine coincidence fails"

# ---------- locked lanes (SLOT-1 six exclusions): exponent 3^sigma * u_m0, u_m0 = m0/(2 u*) ----------
# value-locked lanes: j*V_c = m0/2  <=>  j = m0 * (2 V_c)^-1.  Cells inside S7:
def inv(a, M): return pow(a % M, -1, M)
locked_cells = {}                          # (m0, sigma) -> class cell of the locked exponent
for m0 in (1,7,-5,5,-1,-7):
    for sig in range(0, 9):
        if sig >= 7: cell = 0
        else:
            M  = 3**(7-sig)
            u  = (m0 % M) * inv(2*USTAR, M) % M      # u_m0 mod 3^(7-sig)
            cell = (3**sig * u) % 2187
        locked_cells[(m0,sig)] = cell
locked_in_S7 = sorted({c for c in locked_cells.values() if c in S7})
rider_cells  = sorted({locked_cells[(m0,sig)] for m0 in (-1,-7) for sig in range(9)
                       if locked_cells[(m0,sig)] in S7})
nonrider_cells = sorted({locked_cells[(m0,sig)] for m0 in (1,7,-5,5) for sig in range(9)
                         if locked_cells[(m0,sig)] in S7})

# ---------- perfect-tree receipt above level 7 (the class kernel's lift rule) ----------
level = {r: 7 for r in S7}
nodes = list(S7)
tree_ok = True; widths = [128]
for L in range(7, 12):
    nxt = []
    for r in nodes:
        surv = 0
        for t in range(3):
            m = r + t*3**L
            if dg(pow(4, m, 3**(L+2)), L+1) != 2:    # survives row L+1
                nxt.append(m); surv += 1
        if surv != 2: tree_ok = False
    nodes = nxt; widths.append(len(nodes))
# every class: exactly 2 surviving children per level = perfect binary (kill rule t*=(2-d)%3)

# ---------- THE SELECTOR CASCADE + CENSUS ----------
S7set = set(S7)
def select(m):
    """A26 selector. Returns (outcome, detail, stack).
    outcomes: gate-row1 / gate-class (case a, proven reads <= row 7);
              spine0 (case a, drop formula at m's own anchor, proven);
              spineD (case a, deeper cascade level — the transport-up lane);
              resident (case d: no in-window spine dirt anywhere; stack hits paid {1,4})."""
    m0, stack = m, []
    if m % 3 == 2: return ('gate-row1', 1, stack)
    if (m % 2187) not in S7set: return ('gate-class', 7, stack)
    lvl = 0
    while True:
        if m in (1, 4): return ('resident', m, stack)
        c, k = anchor(m); j = (m - c) // 3**k
        r = rho(4**c * j)
        if r <= k: return ('spine0' if lvl == 0 else 'spineD', k+1+r, stack + [(c,k,j)])
        stack.append((c,k,j)); m = j; lvl += 1

BOUND = int(sys.argv[1]) if len(sys.argv)>1 else 300000
cnt = Counter(); cell_residents = defaultdict(int)
max_row = 0; worst = None; residents = []
gate1 = gate7 = spineL0 = spineD = paid_n = 0
for m in range(5, BOUND+1):
    out, det, stack = select(m)
    c0 = anchor(m)[0] if anchor(m) else 9
    cell = (m % 2187, c0)
    if out == 'gate-row1': gate1 += 1
    elif out == 'gate-class': gate7 += 1
    elif out == 'spine0': spineL0 += 1
    elif out == 'spineD': spineD += 1
    else:
        paid_n += 1
        p = first_dirty(m)                       # direct all-order kill row
        max_row = max(max_row, p); worst = (m,p) if p >= max_row else worst
        residents.append((m, p, cell, len(stack)))
        cell_residents[cell] += 1

tot = BOUND-4
print("=== A26 SELECTOR CENSUS m in [5,%d] (exact) ===" % BOUND)
print("gate row-1 (m=2%%3)      : %d (%.2f%%)  [case a, pair law]" % (gate1, 100*gate1/tot))
print("gate level-7 class       : %d (%.2f%%)  [case a, class kernel]" % (gate7, 100*gate7/tot))
print("spine fires @ level 0   : %d (%.2f%%)  [case a, drop formula — proven]" % (spineL0, 100*spineL0/tot))
print("spine fires @ deeper lvl: %d (%.2f%%)  [case a, cascade — transport-up lane]" % (spineD, 100*spineD/tot))
print("socket residents (paid) : %d (%.4f%%)  [case d] — killed only by all-order reads" % (paid_n, 100*paid_n/tot))
print("  max direct death row among residents:", max_row, " worst:", worst)
print("  resident stack depths: max", max((r[3] for r in residents), default=0))
print("=== class kernel structure ===")
print("|S7| =", len(S7), " anchor census (c,deep)->count:", dict(anchor_census))
print("anchor-0 shallow core census (core mod 9):", dict(core_census))
print("pinned-spine coincidence (min(k,6-k) window, 125 shallow classes): holds =", coinc_ok)
print("u* ladder receipts: mod 9/27/729/2187:",
      USTAR%9, USTAR%27, USTAR%729, USTAR%2187, "(expect 7 16 664 664)")
for m,exp in ((30,3),(108,7),(162,5),(247,8),(730,10)):
    assert drop(m)==exp and first_dirty(m)==exp, (m, drop(m), first_dirty(m))
for m in (12,13,36,63): assert drop(m) is None
print("drop-formula receipts 30->3 108->7 162->5 247->8 730->10 (and 12/13/36/63 correctly invalid): OK")
print("perfect binary tree above level 7: widths", widths, "two-children-everywhere:", tree_ok)
print("locked-lane cells inside S7 (six exclusions, case b):", locked_in_S7)
print("  rider/pin cells (case c, A07 two-class):", rider_cells)
print("  non-rider locked cells (case b only):", nonrider_cells)
print("=== SOCKET ATTRIBUTION (cells (class,anchor) with residents; case d) ===")
sock_cells = sorted(cell_residents)
print("cells needing the socket (census %d): %d of 128 nonempty / 384 grid" % (BOUND, len(sock_cells)))
for cell in sock_cells:
    r = info[cell[0]]
    print("   class %4d anchor c=%d k=%s deep=%s : %d residents" %
          (cell[0], cell[1], r['k'], r['deep'], cell_residents[cell]))
deep_covered = [c for c in (0,1,4) if (c,c) not in cell_residents]
print("deep cells {0,1,4} w/o census residents (still socket domain structurally):", deep_covered)
res_rows = Counter(p for (_,p,_,_) in residents)
print("resident death-row histogram:", dict(sorted(res_rows.items())))
