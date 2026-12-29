#!/usr/bin/env python3
# =============================================================================
# KG-01 ADVERSARIAL AUDIT — Script B: THE STRING BIJECTION (KE-04 T3) under attack.
# (a) independent re-run M<=8 (two methods); (b) the "triangular with unit diagonal"
#     claim: literal diagonal/sub-diagonal claims tested to destruction (i,j)<=20;
# (c) census corollaries re-derived (content, pairs, faces, first2 law, Markov rows);
# (d) minimal periods brute-forced; charter lattice refuted with explicit witnesses.
# =============================================================================
import sys, time
def log(s): print(s, flush=True)
T0 = time.time()
P3 = [3**k for k in range(64)]
def dpow(v, i):  return (pow(4, v, P3[i+1]) // P3[i]) % 3
ALL_OK = True
def check(name, ok, detail=""):
    global ALL_OK
    tag = "OK" if ok else "***FAIL***"
    log("  [" + tag + "] " + name + (("   " + str(detail)) if detail else ""))
    if not ok: ALL_OK = False

log("="*100)
log("KG-01 AUDIT B — STRING BIJECTION v mod 3^M -> (d_1..d_M)(4^v) : INDEPENDENT RE-RUN + TRIANGULARITY")
log("="*100)

# ---- [B1] bijection M=1..8, method 1 (incremental x=4^v mod 3^(M+1)) ----
for M in range(1, 9):
    MM = P3[M+1]; x = 1; seen = {}
    for v in range(P3[M]):
        s = 0
        for j in range(M, 0, -1): s = s*3 + ((x // P3[j]) % 3)   # integer tag = d_1..d_M
        seen[s] = seen.get(s, 0) + 1
        x = (x*4) % MM
    check(f"B1: M={M}: all {P3[M]} strings hit EXACTLY once (incremental method)",
          len(seen) == P3[M] and all(c == 1 for c in seen.values()))
# method 2 (powmod per class, independent code path + reversed tag order)
for M in range(1, 9):
    seen = set()
    for v in range(P3[M]):
        x = pow(4, v, P3[M+1]); s = 0
        for j in range(1, M+1): s = 3*s + ((x // P3[j]) % 3)
        seen.add(s)
    check(f"B1b: M={M}: bijection, SECOND method (powmod, reversed tag): |strings| == 3^M",
          len(seen) == P3[M])

# ---- [B2] THE TRIANGULARITY CLAIMS, exact matrix d_j(4^(3^i)), 0<=i,j<=20 ----
Mx = 21
T = [[dpow(P3[i], j) for j in range(Mx)] for i in range(Mx)]   # T[i][j] = d_j(4^(3^i))
# literal claim L1: "diagonal d_j(4^(3^j)) = 1"  (task-brief garbled indexing)
l1 = [(j, T[j][j]) for j in range(1, Mx) if T[j][j] != 1]
check("B2-L1: literal claim d_j(4^(3^j)) == 1 for j=1..20 -> REFUTED: ALL values are 0 "
      "(since 3^(j+1) | 4^(3^j)-1); j=0 exempt (d_0 == 1 trivially)", len(l1) == 20,
      f"non-1 entries: {len(l1)} of 20")
# correct diagonal: d_j(4^(3^(j-1))) = e_j mod 3 = 1
ok_d = all(T[j-1][j] == 1 for j in range(1, Mx))
check("B2-D: CORRECT diagonal d_j(4^(3^(j-1))) == 1 for j=1..20 (unit diagonal of the dependency triangle)", ok_d)
# literal claim L2: sub-diagonal d_j(4^(3^i)) == 0 for i < j  -> REFUTED with counterexamples
subs_all = [(i, j, T[i][j]) for i in range(Mx) for j in range(i+1, Mx) if T[i][j] != 0]
n_all = sum(1 for i in range(Mx) for j in range(i+1, Mx))
subs = [(i, j, T[i][j]) for i in range(Mx) for j in range(i+2, Mx) if T[i][j] != 0]
n_sub = sum(1 for i in range(Mx) for j in range(i+2, Mx))
check(f"B2-L2: literal claim d_j(4^(3^i)) == 0 for i<j -> REFUTED: {len(subs_all)} of {n_all} "
      f"entries NONZERO (first: {subs_all[:4]}); even excluding the true unit diagonal (j=i+1): "
      f"{len(subs)} of {n_sub} nonzero", len(subs_all) > 0,
      f"first counterexamples (i,j,d_j(4^3^i)): {subs[:6]}")
# true zero block: d_j(4^(3^i)) == 0 for 1 <= j <= i (4^(3^i) = 1 + e_(i+1) 3^(i+1); d_0 == 1 always)
ok_z = all(T[i][j] == 0 for i in range(Mx) for j in range(1, i+1))
check("B2-Z: TRUE zero block: d_j(4^(3^i)) == 0 for ALL 1<=j<=i, 0<=i<=20 (below unit diagonal)", ok_z)
# the ACTUAL dependency-triangularity content (what T3 needs): d_j(4^v) depends only on v mod 3^j,
# with unit slope on the top trit: for v0 < 3^(j-1): d_j(4^(v0+r*3^(j-1))) = (d_j(4^v0)+r) mod 3
# (proved in audit A; here the triangular SOLVABILITY receipt: bottom-up unique solution)
ok_solve = True
for j in range(1, 16):
    # every target digit delta reachable from every base by unique r: r = (delta - D) mod 3
    for v0 in range(0, min(P3[j-1], 200), 1):
        D = dpow(v0, j)
        for r in range(3):
            if dpow(v0 + r*P3[j-1], j) != (D + r) % 3: ok_solve = False
check("B2-S: dependency triangle SOLVABLE bottom-up (odometer = unit diagonal), j=1..15", ok_solve)

# ---- [B3] minimal periods: brute force from raw sequences i=1..8 ----
for i in range(1, 9):
    M = P3[i+1]; x = 1; seq = []
    for v in range(P3[i]):
        seq.append((x // P3[i]) % 3); x = (x*4) % M
    n = P3[i]; Pmin = None
    for k in range(0, i+1):
        P = P3[k]
        if all(seq[v] == seq[(v+P) % n] for v in range(n)): Pmin = P; break
    check(f"B3: i={i}: brute-force minimal period == 3^{i} == {P3[i]}", Pmin == P3[i])
wit = [dpow(0, i) for i in range(1, 25)]
wit2 = [dpow(P3[i-1], i) for i in range(1, 25)]
wit3 = [dpow(2*P3[i-1], i) for i in range(1, 25)]
check("B3b: witness family digits (0,1,2) for i=1..24 (independent)",
      wit == [0]*24 and wit2 == [1]*24 and wit3 == [2]*24)

# ---- [B4] content census: full cycles i=1..13 (method 1 incremental) ----
B1c = {}
for i in range(1, 14):
    M = P3[i+1]; x = 1; c = [0, 0, 0]
    for v in range(P3[i]):
        c[(x // P3[i]) % 3] += 1; x = (x*4) % M
    B1c[i] = c
check("B4: every full cycle i=1..13 has counts (3^(i-1),3^(i-1),3^(i-1)) — 2-density EXACTLY 1/3",
      all(B1c[i] == [P3[i-1]]*3 for i in range(1, 14)))
# method 2: principal units 1+3t mod 3^(i+1), i=1..12
ok = True
for i in range(1, 13):
    c = [0, 0, 0]
    for u in range(1, P3[i+1], 3):
        c[(u // P3[i]) % 3] += 1
    ok &= (c == [P3[i-1]]*3)
check("B4b: SECOND method (principal-unit enumeration) i=1..12: same exact uniformity", ok)

# ---- [B5] pair tables i=1..12 (method 1) ----
ok = True
for i in range(1, 13):
    M = P3[i+2]; a = P3[i]; b = P3[i+1]; x = 1; TT = [[0]*3 for _ in range(3)]
    for v in range(P3[i+1]):
        TT[(x // a) % 3][(x // b) % 3] += 1; x = (x*4) % M
    ok &= all(TT[r][c] == P3[i-1] for r in range(3) for c in range(3))
check("B5: all 9-cell tables ((d_i,d_i+1))(4^v) over full periods EXACTLY uniform (3^(i-1)/cell), i=1..12", ok)
# method 2: t-enumeration (d_i,d_i+1)(4^v) = (d_(i-1),d_i)(t), t uniform mod 3^(i+1)
ok = True
for i in range(1, 11):
    a = P3[i-1]; b = P3[i]; TT = [[0]*3 for _ in range(3)]
    for t in range(P3[i+1]):
        TT[(t // a) % 3][(t // b) % 3] += 1
    ok &= all(TT[r][c] == P3[i-1] for r in range(3) for c in range(3))
check("B5b: SECOND method (t-enumeration) i=1..10: same exact uniformity (Markov rows 1/3)", ok)

# ---- [B6] faces: i=1 constants; i=2..12 uniform; Theorem-1 receipt ----
okf = True
for i in range(2, 13):
    for sig in range(3):
        M = P3[i+1]; x = pow(4, sig, M); c = [0, 0, 0]
        for m in range(P3[i-1]):
            c[(x // P3[i]) % 3] += 1; x = (x*64) % M
        okf &= (c == [P3[i-2]]*3)
check("B6: face sub-cycles d_i(4^(3m+sig)) EXACTLY uniform (3^(i-2) each), i=2..12, sig=0,1,2", okf)
ok1 = all(dpow(3*m+2, 1) == 2 for m in range(P3[8])) and \
      all(dpow(3*m, 1) == 0 for m in range(P3[8])) and all(dpow(3*m+1, 1) == 1 for m in range(P3[8]))
check("B6b: Theorem-1 receipt: d_1(4^(3m+2))=2, d_1(4^(3m))=0, d_1(4^(3m+1))=1 for ALL m<3^8", ok1)

# ---- [B7] charter lattice: NO divisor of 2*3^(i-1) is a period; explicit witnesses ----
wit_list = []; bad7 = 0; tested = 0; v0_wins = 0
for i in range(1, 13):
    divs = set()
    for a in range(0, i):
        divs.add(P3[a]); divs.add(2*P3[a])
    divs.discard(0)
    for P in sorted(divs):
        tested += 1
        if dpow(P, i) != dpow(0, i):
            wit_list.append((i, P, 0)); v0_wins += 1; continue    # witness v=0 suffices
        found = None
        for v in range(1, P3[i]):        # v=0 failed: search another explicit witness
            if dpow(v+P, i) != dpow(v, i): found = v; break
        if found is None: bad7 += 1
        else: wit_list.append((i, P, found))
check(f"B7: every divisor P of 2*3^(i-1) (i=1..12; {tested} divisors) refuted as a period by an "
      f"EXPLICIT witness v ({v0_wins} by v=0, rest by search; {bad7} unrefuted)", bad7 == 0,
      f"sample witnesses (i,P,v): {wit_list[:6]} + {wit_list[-3:]}")

# ---- [B8] exact class-level laws: first2 geometric; face survival ----
ok = True
for f in range(1, 11):   # P(first2(4^v)=f) over v mod 3^f == 2^(f-1)/3^f
    M = P3[f+1]; x = 1; cnt = 0
    for v in range(P3[f]):
        # first2 = f  <=>  d_1..d_(f-1) <= 1, d_f == 2
        good = True
        for j in range(1, f):
            if (x // P3[j]) % 3 > 1: good = False; break
        if good and (x // P3[f]) % 3 == 2: cnt += 1
        x = (x*4) % M
    ok &= (cnt == 2**(f-1))
check("B8: class-level law #quiet-prefixed classes: #{v mod 3^f: first2(4^v)=f} == 2^(f-1) "
      "(geometric(1/3) exactly), f=1..10", ok)
ok = True
for sig in (0, 1):
    for f in range(2, 11):   # P(first2 >= f | live face) = (2/3)^(f-2): count over m mod 3^(f-1)
        M = P3[f+1]; x = pow(4, sig, M); cnt = 0
        for m in range(P3[f-1]):
            good = all((x // P3[j]) % 3 <= 1 for j in range(2, f))
            if good: cnt += 1
            x = (x*64) % M
        ok &= (cnt == 3*2**(f-2))   # out of 3^(f-1) face classes -> (2/3)^(f-2)
check("B8b: face survival law: #{m mod 3^(f-1): first2(4^(sig+3m)) >= f} == 3*2^(f-2), f=2..10, sig=0,1", ok)

log(f"[B] elapsed {time.time()-T0:.1f}s   AUDIT-B ALL_OK: {ALL_OK}")
sys.exit(0 if ALL_OK else 1)
