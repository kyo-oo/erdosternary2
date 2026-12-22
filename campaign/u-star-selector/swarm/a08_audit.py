#!/usr/bin/env python3
# A08 — ADVERSARIAL AUDIT of I27's hstep cell (the last open cell).
# Part A (exact, fast): (1) chain-termination sim m=5..2e6 [I27 verdict verbatim
# + honest classifier], (2) K_J one-step kill J=7..15, (3) five-of-nine tables
# at hstep cells s=1..5, (4) the 256/64 trap at m=4's cell.
import sys
sys.setrecursionlimit(10000)
OK = True
def chk(c, msg):
    global OK
    if not c:
        OK = False; print("FAIL:", msg)

def v3(n):
    v = 0
    while n % 3 == 0 and n: v += 1; n //= 3
    return v

POW3 = [3**i for i in range(45)]

# ---------- I27's verdict, VERBATIM (i27_verify.py B8) ----------
def verdict(m):
    if m % 9 in (2,5,6,7,8): return ('KILL', 'mod27', None)
    if m in (0,1,4): return ('PAID', m, None)
    if m == 2: return ('KILL', 'mod27', None)
    s = v3(m); u = m // 3**s
    if u == 1: return ('KILL', 'pure_scale_1', (s+2) if s >= 1 else None)
    if u == 2: return ('KILL', 'pure_scale_2', s+1)
    if s >= 1 and u % 9 == 1: return ('KILL', 'tower_axis_L1', s+2)
    if s >= 1 and u % 9 == 5: return ('KILL', 'omega_L2', s+2)
    r = 1 if u % 3 == 1 else 2
    m2 = m - r*3**s
    return ('DESCENT', m2, r, s)

# ---------- honest classifier: what REALLY needs hstep ----------
def honest(m):
    """(verdict, class). Descent ONLY for heads (s>=1,u%9 in {4,7}) + roots
    (s=0, m%9 in {1,4}, m>=10/13). u%9 in {2,5,8}, s>=1 die at row s+1
    (band digit 0 = u mod 3 = 2): banked guard normalization."""
    if m % 9 in (2,5,6,7,8): return ('KILL', 'mod27')
    if m in (0,1,4): return ('PAID', m)
    s = v3(m); u = m // 3**s
    if u == 1: return ('KILL', 'pure_scale_1' if s >= 1 else 'PAID')
    if u == 2: return ('KILL', 'pure_scale_2')
    if s >= 1 and u % 9 == 1: return ('KILL', 'tower_axis_L1')
    if s >= 1 and u % 9 == 5: return ('KILL', 'omega_L2')   # row s+2 (non-sharp: row s+1 also fires)
    if s >= 1 and u % 9 in (2,8): return ('KILL', 'guard_row_s1')  # u = 2 mod 3 -> row s+1 = 2
    if s >= 1 and u % 9 in (4,7): return ('DESCENT_HEAD', (m, s, u))
    if s == 0 and m % 9 == 1 and m >= 10: return ('DESCENT_ROOT', (m, s, m))
    if s == 0 and m % 9 == 4 and m >= 13: return ('DESCENT_ROOT', (m, s, m))
    return ('??', m)

def edgeclass(m):
    """parent-cell class of a DESCENT edge in I27's sim."""
    s = v3(m); u = m // 3**s
    if s == 0: return 'root'          # m%9 in {1,4}
    if u % 9 in (4,7): return 'head'
    return 'u28'                        # u%9 in {2,8}: I27 descends, banked fire exists

# ================= (1) CHAIN TERMINATION m = 5 .. 2,000,000 =================
N = 2_000_000
land, lens = {}, {}
edgecnt = {'head':0, 'root':0, 'u28':0}
chains_head = chains_root = chains_u28 = 0
children = set()
maxlen, argmax, maxrun = 0, None, 0
for m in range(5, N+1):
    mm, path = m, []
    used = {'head':0,'root':0,'u28':0}
    run = 0
    while True:
        v = verdict(mm)
        path.append(mm)
        if v[0] == 'KILL':
            land[v[1]] = land.get(v[1], 0)+1
            L = len(path); lens[L] = lens.get(L, 0)+1
            if L > maxlen: maxlen, argmax = L, m
            chains_head += used['head']>0; chains_root += used['root']>0; chains_u28 += used['u28']>0
            maxrun = max(maxrun, run)
            break
        if v[0] == 'PAID':
            OK = False; print("FAIL B8': paid landing at", mm, "from", m); break
        ec = edgeclass(mm); edgecnt[ec] += 1; used[ec] += 1
        run = run + 1 if ec == 'head' else 0
        mm = v[1]; children.add(mm)
    # honest re-run (no chain: just verify every m gets a verdict and descent cells are only heads/roots)
    hv = honest(m)
    assert hv[0] != '??', (m, hv)
chk(not (children & {0,1,2,4,5}), "children never in {0,1,2,4,5}")
chk(all(c % 3 == 0 and c >= 3 for c in children), "children divisible by 3, >= 3")
tot = sum(land.values())
print(f"[1] I27-verdict sim m=5..{N}: total chains {tot} (expect {N-4})")
print(f"    max chain length {maxlen} (attained at m={argmax}); I27@2e5 claimed 11")
print(f"    length histogram: {dict(sorted(lens.items()))}")
print(f"    terminal census: {dict(sorted(land.items()))}")
print(f"    descent edges used: {edgecnt}   | chains touching >=1 head edge: {chains_head}")
print(f"    chains touching >=1 root edge: {chains_root} | >=1 u28 edge (FREE, banked row s+1 fire): {chains_u28}")
# composition of the longest chain
mm, path = argmax, []
while True:
    v = verdict(mm); path.append((mm, edgeclass(mm) if v[0]=='DESCENT' else v[1]))
    if v[0] != 'DESCENT': break
    mm = v[1]
print(f"    longest chain (m={argmax}, len {maxlen}): {path}")
print(f"    max consecutive head edges in any chain <= 2e6: {maxrun}")

# reproduce I27's 200k census exactly (apples-to-apples receipt)
land2 = {}
for m in range(5, 200001):
    mm = m
    while True:
        v = verdict(mm)
        if v[0] == 'KILL': land2[v[1]] = land2.get(v[1],0)+1; break
        mm = v[1]
print(f"    [receipt vs I27 B8@2e5] census: {dict(sorted(land2.items()))}")
print(f"    I27 claimed: mod27 111110, tower_axis_L1 40228, omega_L2 38208, pure_scale_1 4496, pure_scale_2 5954")
chk(land2.get('mod27')==111110 and land2.get('tower_axis_L1')==40228 and
    land2.get('omega_L2')==38208 and land2.get('pure_scale_1')==4496 and land2.get('pure_scale_2')==5954,
    "B8 census reproduction @2e5")

# honest-class census + head-cell counts at 2e6
hc = {}
nhead = nroot = nu28 = 0
for m in range(5, N+1):
    hv, cls = honest(m)
    hc[cls if hv=='KILL' else hv] = hc.get(cls if hv=='KILL' else hv,0)+1
    if hv=='DESCENT_HEAD': nhead += 1
    if hv=='DESCENT_ROOT': nroot += 1
    if cls=='guard_row_s1': nu28 += 1
print(f"    honest census (direct-kill classes + descent cells): {dict(sorted(hc.items()))}")
print(f"    hstep load: head cells {nhead} ({100*nhead/(N-4):.2f}%), root cells {nroot} ({100*nroot/(N-4):.2f}%), "
      f"free u2/5/8 cells {nu28+hc.get('omega_L2',0)} ({100*(nu28+hc.get('omega_L2',0))/(N-4):.2f}%)")
# verify the banked row-(s+1) fire on ALL u%9 in {2,5,8} s>=1 cells below 200000 (sampled exact)
import random
random.seed(8)
bad = 0
for m in range(6, 200001, 3):
    s = v3(m); u = m // 3**s
    if s >= 1 and u % 3 == 2:
        d = (pow(4, m, POW3[s+2]) // POW3[s+1]) % 3   # row s+1
        if d != 2: bad += 1
chk(bad == 0, f"row s+1 = 2 for all s>=1, u=2 mod 3 (checked m<=2e5): {bad} failures")
print(f"    [banked-guard receipt] row s+1 of 4^(3^s*u) = 2 for ALL m<=2e5 with s>=1, u%3=2 (u%9 in {{2,5,8}}): 0 failures")

# ================= (2) K_J ONE-STEP KILL, J = 7..15 =================
print("\n[2] K_J = 858 + sum_{j=7..J} 3^j  (grave-#1 family) — one-step kill check J=7..15")
for J in range(7, 16):
    K = 858 + sum(3**j for j in range(7, J+1))
    s, u = v3(K), K // 3
    chk(K % 9 == 3 and s == 1, f"K_{J} scale")
    chk(u % 9 == 7 and u % 27 == 16, f"K_{J} head: u%9=7, u%27=16 (got u={u}, u%9={u%9}, u%27={u%27})")
    mp = K - 3                       # r = 1, m' = 3(u-1) = 9n
    n = mp // 9
    chk(mp == 9*n and n % 9 == 5, f"K_{J} child unit n%9=5 (got {n%9})")
    # omega L2 kill at row s'+2 = 4 on the child (I27's stated landing); the sharper
    # truth: unit n = 5 = 2 mod 3 -> band digit 0 = 2 -> the child ALSO fires at row 3.
    x = pow(4, mp, POW3[6]); rows = [(x//POW3[r]) % 3 for r in range(5)]
    chk(rows[4] == 2 and all(d <= 1 for d in rows[:3]), f"K_{J} child omega_L2 row-4 fire: {rows}")
    # one descent step in I27's verdict + landing class
    v1, v2 = verdict(K), verdict(mp)
    chk(v1[0] == 'DESCENT' and v1[1] == mp and v2[0] == 'KILL' and v2[1] == 'omega_L2',
        f"K_{J} chain {v1} -> {v2}")
    # guard-clean receipt: K_J passes its FULL s=1 guard (rows 0..5) and dies at row 6
    y = pow(4, K, POW3[8]); g = [(y//POW3[r]) % 3 for r in range(8)]
    chk(all(d <= 1 for d in g[:6]) and g[6] == 2, f"K_{J} guard-clean rows 0..5, fires row 6: {g}")
    q = g.index(2)
    print(f"    J={J:2d}: K_J={K:>9d}  u%27={u%27}, child={mp} (n%9={n%9}) rows(child)={rows}: "
          f"omega_L2 kill at row 4 (sharper: guard fire row 3); I27-chain len 2; first-2 row of 4^K_J = {q}")
chk(all((pow(4, 858 + sum(3**j for j in range(7, J+1)), 3**7) // 3**6) % 3 == 2 for J in range(7, 16)),
    "K_J all in the c7* lane: 4^K_J = 4^129 mod 3^7 fires at row 6 (I30: 4^129 = 1495 mod 2187)")
print("    -> every K_J is EXACTLY guard-clean (rows 0..5 = full s+3=4 normalized rows at s=1) and")
print("       dies at row 6; one Bridge-B descent edge lands the omega_L2 kill (row 4 / sharper row 3).")

# ================= (3) FIVE-OF-NINE TABLES AT THE HSTEP (HEAD) CELLS =================
print("\n[3] five-of-nine at hstep head cells (s, u%9 in {4,7}): 9 children = u mod 81 refinements;")
print("    cut1 = row s+3 (mod-27 form lteCoeff(s)*u), cut2 = row s+4 (mod-81 form).")
def band_rows(s, u, upto):
    """rows 0..(s+1+upto) of 4^(3^s*u): structural 1,0..,0 then band digits 0..upto."""
    x = pow(4, POW3[s]*u, POW3[s+2+upto])
    return [(x//POW3[r]) % 3 for r in range(s+2+upto)]
for s in range(1, 6):
    for head in (4, 7):
        tables = {}
        for w243 in range(head, 243, 9):        # parent u mod 243 (27 classes per head)
            survivors, cut1, cut2 = [], [], []
            for t in range(3):
                for tp in range(3):
                    uc = w243 + 9*t + 27*tp     # child u (mod 243 representative)
                    rows = band_rows(s, uc, 3)   # rows 0..s+4
                    if 2 in rows[:s+3]: cut1.append(uc % 81); continue   # can't happen: parent guarded
                    if rows[s+3] == 2: cut1.append(uc % 81); continue   # CUT 1: row s+3 (mod-27 form)
                    if rows[s+4] == 2: cut2.append(uc % 81); continue   # CUT 2: row s+4 (mod-81 form)
                    survivors.append(uc % 81)
            tables[w243] = (tuple(sorted(set(cut1))), tuple(sorted(set(cut2))), tuple(sorted(survivors)))
        distinct = set((c1, c2) for c1, c2, sv in tables.values())
        sv_count = set(len(sv) for c1, c2, sv in tables.values())
        chk(sv_count == {4}, f"five-of-nine: exactly 4 survivors of 9 (s={s}, head={head}, got {sv_count})")
        chk(all(len(c1) == 3 and len(c2) == 2 for c1, c2, sv in tables.values()),
            f"3+2 disjoint kills (s={s}, head={head})")
        c1, c2, sv = tables[head]
        print(f"    s={s} head u%9={head}: cut1(mod-27 row s+3) kills u mod 81 in {list(c1)}  [3 of 9]")
        print(f"                cut2(mod-81 row s+4) kills u mod 81 in {list(c2)}  [2 of 9]  "
              f"RESIDUAL {len(sv)}/9 = {list(sv)}")
        if len(distinct) > 1:
            print(f"        !! table depends on parent beyond mod 81 ({len(distinct)} distinct patterns over 27 parents)")
        else:
            print(f"        table = function of (s, head) alone (1 pattern over all 27 parent classes mod 243)")
        # banked-status cross-check (GSTTowerAxis L2 needs s>=2, L3 needs s>=3)
        kids = [u for u in range(head, 81, 9)]
        l2 = [u for u in kids if u % 27 in (13, 25)]
        l3 = [u for u in kids if u % 81 in (4, 34, 49, 70)]
        if s >= 2: chk(set(c1) == set(l2), f"s={s} cut1 == L2 {{13,25}} mod 27: {c1}")
        else: print(f"        [s=1: cut1 = digit 2 of 7*u (lteCoeff 1 = 7) — NOT the L2 residue; new minor calc]")
        if s >= 3: chk(set(c2) == set(l3), f"s={s} cut2 == L3 {{4,34,49,70}} mod 81: {c2}")
        else: print(f"        [s={s}: cut2 is the SHEET digit (binomial-corrected; lteCoeff {s} mod 81 = "
                   f"{(9709 if s==2 else 7) if s<3 else 16}) — NOT the L3 residue; new minor calc]")
print("    banked cross-check: s>=2 cut1 = GSTTowerAxis L2 {13,25} mod 27; s>=3 cut2 = L3 {4,34,49,70} mod 81: OK")

# ================= (4) THE 256/64 TRAP AT m=4's CELL =================
print("\n[4] THE TRAP: m=4's cell (s=0, u=4) must be refused by the descent certification")
def word(n):
    ds = []
    while n: ds.append(n % 3); n //= 3
    return ds
w256, w64 = word(256), word(64)
print(f"    4^4 = 256 = {w256[::-1]}_3 (rows 0..5) — QUIET (paid shadow): {all(d<=1 for d in w256)}")
print(f"    4^3 =  64 = {w64[::-1]}_3 — fires: first 2 at row {w64.index(2)} (64 = 2*27+1*9+0*3+1 = 2101_3)")
chk(256 // 4 == 64 and all(d <= 1 for d in w256) and 2 in w64, "256 quiet, 256/4 = 64 = 2101_3 fires")
# refusal 1: hstep hypothesis requires 1 <= s (I27/I13 statement) — m=4 has s=0
chk(v3(4) == 0, "m=4 has s=0: hstep (1<=s) refuses")
# refusal 2: child unit 1 is not a head ({4,7}) — I13: 'unit 1 fails the head'
m4_child = 4 - 1*(1)  # r = u%3 = 1, m' = m - r*3^0 = 3
chk(m4_child == 3 and v3(3) == 1 and (3//3) % 9 == 1 and 1 not in (4,7), "child 3 has unit 1: not a head — refused")
# refusal 3: Bridge-B even-run law — 256's 1-runs are odd -> division pass not accepted
runs, cur = [], 0
for d in w256:
    if d == 1: cur += 1
    elif cur: runs.append(cur); cur = 0
if cur: runs.append(cur)
def pass_states(wd):
    st = [0]*(len(wd)+1)
    for p in range(len(wd)-1, -1, -1):
        st[p] = (wd[p] + 3*st[p+1]) % 4
    return st
st256 = pass_states(w256)
pstar = max((p for p in range(len(w256)) if st256[p] == 3), default=None)
print(f"    256 word 1-runs: {runs} (both ODD -> 0/11-tiling fails -> Bridge-B refuses: passAccepted = False)")
print(f"    passStates(256): {st256[:-1]} — first exit from {{0,1}} roof-down: state 3 at p*={pstar}; "
      f"d_4=0, d_5=1, run into p*+1 length 1 (odd)")
chk(all(r % 2 == 1 for r in runs) and any(x == 3 for x in st256), "even-run/tiling refuses 256")
chk(pstar == 4 and w256[4] == 0 and w256[5] == 1 and w64[pstar-1] == 2 and all(d <= 1 for d in w64[pstar:]),
    "W8/I24 death structure at m=4: topmost 2 of 4^3 exactly at p*-1 = 3")
# the trap cell inside the classifier: case-3 disjunct DOES fire for m=4, excluded only by 5<=m
r = 1; mp = 4 - r*POW3[0]
chk(mp == 3 and mp % 3 == 0 and 3 <= mp and mp < 4,
    "I27 classifier case 3 emits (m=4 -> m'=3); genealogy_terminal_birth_forcing hm:5<=m excludes it")
# consistency: m=4 unreachable by any chain child (children divisible by 3)
chk(4 % 3 != 0 and 1 % 3 != 0 and 4 not in children, "m=4 (and 1) unreachable as descent child: all children %3==0")
# m >= 5 root/head cells: transport is live (root children clean at rows 0..2; head /4-children fire at row 1)
for mm in (10, 13, 19, 22):
    x = pow(4, mm-1, 27)
    chk(all((x//POW3[i]) % 3 <= 1 for i in range(3)), f"root child 4^{mm-1} clean at rows 0..2 (transport live)")
chk(all((pow(4, m-1, 9) // 3) % 3 == 2 for m in (12, 21, 36, 63)),
    "head cells' /4-child m-1 = 2 mod 3 -> 4^(m-1) = 7 mod 9 fires at row 1 (even-run can never transport heads)")
print("    -> m=4 is refused by all three gates (s>=1 in hstep; child unit 1 not a head; odd runs in 256).")
print("       Paid shadow 4 stays consistent: the ONLY cell where quiet-parent->fired-child occurs.")

print("\n" + ("PART A: ALL CHECKS PASSED" if OK else "PART A: FAILURES PRESENT"))
