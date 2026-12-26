#!/usr/bin/env python3
# =============================================================================
# KE-04 — THE CYCLE-LAW COMPLETE CENSUS (Operation 114, seat KE-04)
# Task 1: exact minimal period P_i of d_i(4^v), i=1..24 (charter: 20)
# Task 2: cycle content (0/1/2 counts), full cycles + sigma-faces, 2-density
# Task 3: pair statistics (9-cell tables), faces, Markov/carry extraction
# Task 4: quiet-class tree structure, balance mod 9/27/81, threat consistency
# All big-int exact. Every load-bearing claim verified by >= 2 methods.
# =============================================================================
import sys, time, random

def log(s): print(s, flush=True)
T0 = time.time()
P3 = [3**k for k in range(600)]

def digit(x, i):  return (x // P3[i]) % 3
def dpow(v, i):   return (pow(4, v, P3[i+1]) // P3[i]) % 3   # d_i(4^v)
def first2_int(x):
    i = 0
    while x:
        if x % 3 == 2: return i
        x //= 3; i += 1
    return -1
def quiet_int(x): return first2_int(x) == -1

random.seed(11404)
ALL_OK = True
def check(name, ok):
    global ALL_OK
    log(f"  [{'OK' if ok else '***FAIL***'}] {name}")
    if not ok: ALL_OK = False

log("="*100)
log("KE-04 CYCLE-LAW COMPLETE CENSUS — part 1: EXACT MINIMAL PERIODS (Task 1)")
log("="*100)

# ---- [A1] e_P receipt: 4^(3^(P-1)) = 1 + e_P*3^P (mod 3^(P+1)), e_P = 1 mod 3 ----
log("[A1] e_P = ((4^(3^(P-1)) - 1)/3^P) mod 3 for P=1..30 (odometer-law constant):")
eps = []
for P in range(1, 31):
    e = (pow(4, P3[P-1], P3[P+1]) - 1) // P3[P]   # exact: v3(4^(3^(P-1))-1) = P
    eps.append(e % 3)
log(f"     e_P mod 3, P=1..30: {eps}")
check("e_P == 1 (mod 3) for all P=1..30 (=> all P by induction e_{P+1}=e_P mod 3)", all(e == 1 for e in eps))

# ---- [A2] witness family + full-periodicity + minimality ----
log("[A2] MINIMAL PERIOD TABLE i=1..24. Witness family W_i = {0, 3^(i-1), 2*3^(i-1)}:")
log("     i : P_i (minimal) : 3^i equal? : witness digits (d_i(4^0), d_i(4^3^(i-1)), d_i(4^(2*3^(i-1))))")
tab = []
for i in range(1, 25):
    w = [dpow(0, i), dpow(P3[i-1], i), dpow(2*P3[i-1], i)]
    # 3^i is a period  <=>  d_i(4^v) = d_i(4^(v mod 3^i)) for all v  (checked below full/sampled)
    # minimality: no proper divisor 3^k (k<i) is a period; it suffices that 3^(i-1) is not:
    notper = (dpow(P3[i-1], i) != dpow(0, i))  # v=0: 4^3^(i-1) vs 4^0
    # brute minimal period from the sequence itself, i<=8:
    Pmin = None
    if i <= 8:
        M = P3[i+1]; x = 1; seq = []
        for v in range(P3[i]):
            seq.append((x // P3[i]) % 3); x = (x * 4) % M
        n = P3[i]
        for k in range(0, i+1):
            P = P3[k]
            if all(seq[v] == seq[(v+P) % n] for v in range(n)): Pmin = P; break
    tab.append((i, w, notper, Pmin))
for (i, w, notper, Pmin) in tab:
    extra = f" brute-seq Pmin={Pmin}" if Pmin is not None else ""
    log(f"     {i:2d} : 3^{i} : witness digits = {w} : 3^(i-1) not a period: {notper}{extra}")
    if Pmin is not None:
        check(f"i={i}: brute-force minimal period == 3^{i} == {P3[i]}", Pmin == P3[i])
    check(f"i={i}: witness digits are (0,1,2) exactly", w == [0,1,2])
    check(f"i={i}: 3^(i-1) is NOT a period (=> no 3^k, k<i is; minimal = 3^i)", notper)

# ---- [A3] full periodicity d_i(4^v) = d_i(4^(v mod 3^i)), complete ranges ----
tot = 0
for i in range(1, 11):   # ALL v < 3^(i+1), complete
    M = P3[i+1]; n = P3[i+1]; x = 1; ok = True
    for v in range(n):
        if ((x // P3[i]) % 3) != dpow(v % P3[i], i): ok = False; break
        x = (x * 4) % M
    tot += n
    if not ok: check(f"A3 full period i={i}", False)
log(f"[A3] full-range periodicity d_i(4^v)==d_i(4^(v mod 3^i)) for ALL v < 3^(i+1), i=1..10: "
    f"{tot} digit checks, ALL PASS" if ALL_OK else "[A3] FAIL")
# sampled deep: i = 11..24
okd = True; cnt = 0
for i in range(11, 25):
    for v in list(range(60)) + [P3[i]+7, 2*P3[i]+13, 10**6+i, 5*10**5+i*3]:
        cnt += 1
        if dpow(v, i) != dpow(v % P3[i], i): okd = False
check(f"A3 sampled periodicity i=11..24 ({cnt} powmod checks)", okd)

# ---- [A4] charter candidate divisors of 2*3^(i-1): none is a period ----
log("[A4] charter's candidate lattice 'P | 2*3^(i-1)' — the true period must divide ord=3^i;")
log("     among divisors of 2*3^(i-1) only the 3^k (k<=i-1) divide 3^i, all refuted above;")
log("     window receipt: no charter candidate is a period on v=0..8, i=1..12:")
bad = 0; tested = 0; suspicious = []
for i in range(1, 13):
    divs = set()
    for a in range(0, i):          # 3^k
        divs.add(P3[a])
    for a in range(0, i):          # 2*3^k
        divs.add(2*P3[a])
    divs.discard(0)
    for P in sorted(divs):
        tested += 1
        if P3[i] % P == 0:
            continue  # P = 3^k (k<=i-1): divides the true period; refuted by witness in [A2]
        if all(dpow(v, i) == dpow(v+P, i) for v in range(9)):
            bad += 1; suspicious.append((i, P))
log(f"     {tested} shift tests; charter candidates acting as periods on the window: {bad} {suspicious}")
check("A4: no divisor of 2*3^(i-1) (i=1..12) is a period (window v=0..8)", bad == 0)

log(f"[A] elapsed {time.time()-T0:.1f}s")

# =============================================================================
log("")
log("="*100)
log("KE-04 part 2: CYCLE CONTENT CENSUS (Task 2) — counts of 0/1/2 per full cycle")
log("="*100)

# ---- [B1] full cycles i=1..15, method 1: incremental 4^v mod 3^(i+1) ----
log("[B1] full cycle (d_i(4^v))_{v mod 3^i}: counts (n0,n1,n2), method 1 (incremental power):")
log("     i : period 3^i : counts (0s,1s,2s) : each == 3^(i-1)?")
B1 = {}
for i in range(1, 16):
    M = P3[i+1]; pi = P3[i]; x = 1; c = [0,0,0]
    for v in range(pi):
        c[(x // pi) % 3] += 1
        x = (x * 4) % M
    B1[i] = c
    log(f"     {i:2d} : {pi:12,d} : {c} : {all(cc == P3[i-1] for cc in c)}")
check("B1: every full cycle i=1..15 has exactly (3^(i-1),3^(i-1),3^(i-1))",
      all(B1[i] == [P3[i-1]]*3 for i in range(1,16)))

# ---- [B2] second method: enumerate principal units u = 1+3t mod 3^(i+1) ----
log("[B2] second method (independent loop): count d_i(u) over u in {1,4,7,...} < 3^(i+1):")
okB2 = True
for i in range(1, 13):
    pi = P3[i]; M = P3[i+1]; c = [0,0,0]
    for u in range(1, M, 3):
        c[(u // pi) % 3] += 1
    if c != B1[i]: okB2 = False
check("B2: unit-enumeration counts == method-1 counts for i=1..12 (each = 3^(i-1))", okB2)

# ---- [B3] sigma-faces: d_i(4^(3m+sigma)) over m mod 3^(i-1) ----
log("[B3] FACE sub-cycles d_i(4^(3m+sigma)), m mod 3^(i-1) (the counterexample's live lattice):")
log("     i : sigma : subperiod 3^(i-1) : counts : exactly uniform (3^(i-2) each)?")
okB3 = True
for i in range(1, 13):
    M = P3[i+1]
    for sig in range(3):
        x = pow(4, sig, M); c = [0,0,0]; n = P3[i-1] if i >= 1 else 1
        if i == 1:
            # subcycle has 1 element (m mod 3^0): constant digit = sigma
            c[(x // 3) % 3] = 1
            log(f"     {i:2d} : {sig} : 1 : {c} : CONSTANT d_1(4^(3m+{sig})) = {(x//3)%3}")
            continue
        pi = P3[i]
        for m in range(P3[i-1]):
            c[(x // pi) % 3] += 1
            x = (x * 64) % M
        uni = (c == [P3[i-2]]*3)
        okB3 &= uni
        log(f"     {i:2d} : {sig} : {P3[i-1]:9,d} : {c} : {uni}")
check("B3: every face sub-cycle i=2..12, sigma=0,1,2 is EXACTLY uniform (3^(i-2),3^(i-2),3^(i-2))", okB3)
# Theorem-1 receipt: d_1(4^(3m+2)) == 2 for ALL m (full block m < 3^8):
okT1 = all(dpow(3*m+2, 1) == 2 for m in range(P3[8]))
check("B3/Theorem-1: d_1(4^(3m+2)) == 2 for ALL m < 3^8 (6561 exponents)", okT1)
okT1b = all(dpow(3*m, 1) == 0 and dpow(3*m+1, 1) == 1 for m in range(P3[8]))
check("B3: d_1(4^(3m)) == 0 and d_1(4^(3m+1)) == 1 for ALL m < 3^8 (face constancy)", okT1b)

# ---- [B4] 2-density table (kill-relevant statistic) ----
log("[B4] 2-density per digit (full cycle): exact value = 1/3 for every i>=1; faces: 1/3 for i>=2,")
log("     degenerate at i=1 (sigma=0:0, sigma=1:1, sigma=2:2). Table (full-cycle density):")
for i in range(1, 16):
    d = B1[i][2] / P3[i]
    log(f"     i={i:2d}: 2-count {B1[i][2]:10,d} / {P3[i]:12,d} = {d:.9f}  (exact 1/3: {B1[i][2]*3 == P3[i]})")

log(f"[B] elapsed {time.time()-T0:.1f}s")

# =============================================================================
log("")
log("="*100)
log("KE-04 part 3: PAIR STATISTICS + MARKOV/CARRY (Task 3)")
log("="*100)

# ---- [C1] 9-cell tables (d_i, d_{i+1}) over v mod 3^(i+1), i=1..12 ----
log("[C1] joint (d_i(4^v), d_{i+1}(4^v)) over the full period v mod 3^(i+1):")
log("     i : total : each of 9 cells == 3^(i-1)? : max |cell - 3^(i-1)|")
okC1 = True
for i in range(1, 13):
    M = P3[i+2]; a = P3[i]; b = P3[i+1]; x = 1; T = [[0]*3 for _ in range(3)]
    for v in range(P3[i+1]):
        T[(x // a) % 3][(x // b) % 3] += 1
        x = (x * 4) % M
    exp = P3[i-1]
    mx = max(abs(T[r][c]-exp) for r in range(3) for c in range(3))
    ok = all(T[r][c] == exp for r in range(3) for c in range(3))
    okC1 &= ok
    log(f"     {i:2d} : {P3[i+1]:9,d} : {ok} : maxdev {mx}")
check("C1: all 9-cell tables EXACTLY uniform (each cell 3^(i-1)) i=1..12", okC1)

# ---- [C2] second method: t-loop over uniform t mod 3^(i+1) ----
log("[C2] second method: (d_i,d_{i+1})(4^v) == (d_{i-1}, d_i)(t), t=(4^v-1)/3; count over t<3^(i+1):")
okC2 = True
for i in range(1, 11):
    a = P3[i-1]; b = P3[i]; T = [[0]*3 for _ in range(3)]
    for t in range(P3[i+1]):
        T[(t // a) % 3][(t // b) % 3] += 1
    okC2 &= all(T[r][c] == P3[i-1] for r in range(3) for c in range(3))
check("C2: t-enumeration pair tables exactly uniform i=1..10 (independent loop)", okC2)

# ---- [C3] THE STRING BIJECTION: v -> (d_1..d_M)(4^v) is a bijection Z/3^M -> {0,1,2}^M ----
log("[C3] STRING BIJECTION: v mod 3^M -> (d_1(4^v),...,d_M(4^v)) is a BIJECTION onto all 3^M strings:")
for M in range(1, 8):
    MM = P3[M+1]; x = 1; seen = {}
    for v in range(P3[M]):
        s = tuple((x // P3[j]) % 3 for j in range(1, M+1))
        seen[s] = seen.get(s, 0) + 1
        x = (x * 4) % MM
    check(f"C3: M={M}: all {P3[M]} strings hit exactly once", len(seen) == P3[M] and all(c == 1 for c in seen.values()))
log("     => the digit vector of 4^v over a full period is EXACTLY iid uniform trits (every pattern")
log("        3^-M, exactly; not just pairs — ALL joint statistics are exactly the fair-die model).")

# ---- [C4] face pair tables i=3..10 ----
log("[C4] face pair tables (d_i,d_{i+1})(4^(3m+sigma)) over m mod 3^i, i=3..10 (expect 3^(i-2)/cell):")
okC4 = True
for i in range(3, 11):
    M = P3[i+2]; a = P3[i]; b = P3[i+1]
    for sig in range(3):
        x = pow(4, sig, M); T = [[0]*3 for _ in range(3)]
        for m in range(P3[i]):
            T[(x // a) % 3][(x // b) % 3] += 1
            x = (x * 64) % M
        okC4 &= all(T[r][c] == P3[i-2] for r in range(3) for c in range(3))
check("C4: all face pair tables (i=3..10, sigma=0,1,2) EXACTLY uniform (3^(i-2) per cell)", okC4)

# ---- [C5] conditional-on-survival fairness: at every live node, the 3 children digits = {0,1,2} ----
log("[C5] (deferred to part 4 tree build — the ODOMETER LAW check [D3] covers it)")
log(f"[C] elapsed {time.time()-T0:.1f}s")

# =============================================================================
log("")
log("="*100)
log("KE-04 part 4: QUIET-CLASS TREE STRUCTURE (Task 4)")
log("="*100)

# ---- [D0] repunit lens: 4^v quiet <=> t=(4^v-1)/3 quiet (exact integer identity) ----
log("[D0] repunit conjugacy: d_j(4^v) = d_{j-1}(t) for ALL j>=1 with t=(4^v-1)/3; hence")
log("     4^v quiet <=> t quiet. Receipt (v=0..30, exact big ints):")
okD0 = True; qv = []
for v in range(31):
    X = 4**v; t = (X-1)//3
    if quiet_int(X) != quiet_int(t): okD0 = False
    # digit identity on all positions
    for j in range(1, 400):
        if digit(X, j) != digit(t, j-1): okD0 = False; break
    if quiet_int(X): qv.append(v)
check(f"D0: digit identity + quietness equivalence for v=0..30 (all positions); quiet(4^v) iff v in {qv}", okD0 and qv == [0,1,4])

# ---- [D1] |R_P| by iterative tree (odometer law) AND direct scan ----
log("[D1] quiet-class counts |R_P| = #{v mod 3^(P-1): 4^v quiet mod 3^P}:")
R = {1: [0, 1, 2]}   # level P=1: v mod 3^0 = {0} -> store classes mod 3^(P-1); seed P=1: [0]
# build: R_2 from R_1 etc. Use: R_P list of classes mod 3^(P-1). Start P=2 (mod 3): direct.
R2 = [v for v in range(3) if all(dpow(v, j) <= 1 for j in range(2))]
Rtree = {2: sorted(R2)}
for P in range(2, 15):
    cur = Rtree[P]              # classes mod 3^(P-1)
    nxt = []
    for v in cur:
        D = dpow(v, P)          # parent digit at level P (any representative: v < 3^(P-1))
        dead = (2 - D) % 3      # odometer law: child digit = (D + r) mod 3; dead iff == 2
        for r in range(3):
            if r != dead: nxt.append(v + r * P3[P-1])
    Rtree[P+1] = sorted(nxt)
log("     P : |R_P| (tree) : 2^(P-1) : |R_P| (direct scan) : live classes (if <= 16)")
okD1 = True
for P in range(2, 16):
    tr = len(Rtree[P])
    if P <= 13:   # direct scan: v < 3^(P-1), check digits 0..P-1 of 4^v mod 3^P
        M = P3[P]; n = P3[P-1]; x = 1; cnt = 0; direct = []
        for v in range(n):
            quiet = True
            y = x
            for j in range(P):
                if y % 3 == 2: quiet = False; break
                y //= 3
            if quiet: cnt += 1; direct.append(v)
            x = (x * 4) % M
        okD1 &= (tr == cnt == 2**(P-1)) and (direct == Rtree[P])
        log(f"     {P:2d} : {tr:6,d} : {2**(P-1):6,d} : {cnt:6,d} : "
            + (f"{Rtree[P]}" if P <= 5 else ("(match tree)" if direct == Rtree[P] else "MISMATCH")))
    else:
        okD1 &= (tr == 2**(P-1))
        log(f"     {P:2d} : {tr:6,d} : {2**(P-1):6,d} : (tree only)")
check("D1: |R_P| = 2^(P-1) exactly, P=2..15, AND direct scan == tree (P<=13, class-by-class)", okD1)

# ---- [D2] t-bijection receipt: v -> t=(4^v-1)/3 mod 3^(P-1) maps R_P onto quiet integers ----
log("[D2] R_P == t^{-1}(quiet ints < 3^(P-1)) (repunit pullback), P=2..12:")
okD2 = True
for P in range(2, 13):
    ts = sorted(((pow(4, v, P3[P]) - 1) // 3) for v in Rtree[P])
    quiet_ts = sorted(t for t in range(P3[P-1]) if quiet_int(t))
    okD2 &= (ts == quiet_ts)
check("D2: sorted t-images == quiet integers for P=2..12 (bijection onto the Cantor level)", okD2)

# ---- [D3] ODOMETER LAW: d_P(4^(v + r*3^(P-1))) == (d_P(4^v) + r) mod 3 ----
log("[D3] ODOMETER LAW d_P(4^(v+r*3^(P-1))) = (d_P(4^v)+r) mod 3 — full check v<3^P, r=0,1,2:")
okD3 = True; n3 = 0
for P in range(1, 11):
    M = P3[P+1]
    for v in range(P3[P]):
        D = dpow(v, P)
        for r in range(3):
            n3 += 1
            if dpow(v + r*P3[P-1], P) != (D + r) % 3: okD3 = False
check(f"D3: odometer law, ALL v < 3^P, all r, P=1..10 ({n3} powmod checks)", okD3)
okD3b = True
for P in range(11, 17):
    for _ in range(200):
        v = random.randrange(0, 10**7); r = random.randrange(3)
        if dpow(v + r*P3[P-1], P) != (dpow(v, P) + r) % 3: okD3b = False
check("D3b: odometer law sampled, P=11..16, 200 random (v,r) each", okD3b)
log("     Corollaries: (i) dead child at node v level P is trit r* = (2-d_P(4^v)) mod 3;")
log("     (ii) each live node's 3 children have digits {0,1,2} — one dies, exactly Theorem-1-per-node;")
log("     (iii) P_i = 3^i minimal; (iv) d_1(4^(3m+sigma)) = sigma (Theorem 1 = sigma=2 constancy).")

# ---- [D4] node-level census: children digits {0,1,2}, dead trit law ----
log("[D4] node census over ALL live nodes, P=2..10: 3 children digits are a permutation of {0,1,2};")
log("     dead trit == (2 - d_P(4^v)) mod 3; live children == tree nodes at level P+1:")
okD4 = True; n4 = 0
for P in range(2, 11):
    kids = set(Rtree[P+1])
    for v in Rtree[P]:
        D = dpow(v, P); ds = {}
        for r in range(3):
            d = dpow(v + r*P3[P-1], P); n4 += 1
            ds[r] = d
        if sorted(ds.values()) != [0,1,2]: okD4 = False
        dead = (2 - D) % 3
        live = {v + r*P3[P-1] for r in range(3) if r != dead}
        if ds[dead] != 2 or any(ds[r] == 2 for r in range(3) if r != dead): okD4 = False
        if live != {k for k in kids if k % P3[P-1] == v}: okD4 = False
check(f"D4: node law verified at ALL 2^(P-1) nodes, P=2..10 ({n4} child digit checks)", okD4)

# ---- [D5] balance of R_P over live residues mod 9/27/81/243 + dead = 0 ----
log("[D5] projection balance: R_P members over residues mod 3^q (q=3..6 => mod 9,27,81,243):")
log("     each LIVE level-(q) residue class carries exactly 2^(P-q-1) members; dead residues 0.")
okD5 = True
for q in range(3, 7):
    live_q = Rtree[q+1]  # classes mod 3^q (level q+1); a live class has 2^(P-q-1) descendants at level P
    for P in range(q+1, 16):
        cnt = {r: 0 for r in range(P3[q])}
        for v in Rtree[P]: cnt[v % P3[q]] += 1
        for r in live_q:
            if cnt[r] != 2**(P-q-1): okD5 = False
        for r in range(P3[q]):
            if r not in live_q and cnt[r] != 0: okD5 = False
    log(f"     mod {P3[q]:4d}: {len(live_q)} live classes; each carries exactly 2^(P-q-1) members at every level P={q+1}..15, dead residues exactly 0: {'OK' if okD5 else 'FAIL'}")
# explicit KD-08 receipt: R_8 mod 9
cnt9 = {r: 0 for r in range(9)}
for v in Rtree[8]: cnt9[v % 9] += 1
log(f"     KD-08 receipt R_8 mod 9: {cnt9} (banked 32/32/32/32 over {{0,1,3,4}})")
check("D5: KD-08's {0:32,1:32,3:32,4:32} reproduced; extension mod 27/81/243 exact, dead=0", okD5 and cnt9 == {0:32,1:32,2:0,3:32,4:32,5:0,6:0,7:0,8:0})

# ---- [D6] distribution mod 2, 5, 7 (non-3 moduli) ----
log("[D6] R_P over NON-3-adic moduli (parity, mod 5, mod 7) — the tree shape off the 3-axis:")
for P in [8, 10, 12, 14, 15]:
    par = [0, 0]
    for v in Rtree[P]: par[v % 2] += 1
    m5 = [0]*5
    for v in Rtree[P]: m5[v % 5] += 1
    m7 = [0]*7
    for v in Rtree[P]: m7[v % 7] += 1
    log(f"     P={P:2d} (|R|={len(Rtree[P]):5,d}): even/odd {par}  mod5 {m5}  mod7 {m7}")

# ---- [D7] face split: |R_P cap (v=sigma mod 3)| = 2^(P-2), 2^(P-2), 0 ----
okD7 = True
for P in range(3, 16):
    fs = [sum(1 for v in Rtree[P] if v % 3 == s) for s in range(3)]
    okD7 &= (fs == [2**(P-2), 2**(P-2), 0])
log(f"[D7] face split |R_P cap (v=sigma mod 3)| = (2^(P-2),2^(P-2),0), P=3..15: "
    f"{'ALL OK (KA-09 residue-split reproduced)' if okD7 else 'FAIL'}")
check("D7: face split (2^(P-2),2^(P-2),0) for P=3..15", okD7)

# ---- [D8] charter convention check: |{v mod 3^P}| vs |R_P| ----
log("[D8] count-convention receipt: {v mod 3^P: 4^v quiet mod 3^P} = 3*|R_P| (each R_P class mod")
log("     3^(P-1) appears 3x mod 3^P with identical digits). P=2..8:")
okD8 = True
for P in range(2, 9):
    M = P3[P]; n = P3[P]; x = 1; cnt = 0
    for v in range(n):
        quiet = True; y = x
        for j in range(P):
            if y % 3 == 2: quiet = False; break
            y //= 3
        if quiet: cnt += 1
        x = (x*4) % M
    okD8 &= (cnt == 3*2**(P-1) and cnt == 3*len(Rtree[P]))
    log(f"     P={P}: |{{v mod 3^P}}| = {cnt} = 3*{len(Rtree[P])}")
check("D8: charter set = 3*2^(P-1) (KD-01/K-A09 convention |R_P| = 2^(P-1) is the right one)", okD8)

# ---- [D9] u*-linearization lens: t(v) = (4^v-1)/3 = v*u* mod 3^(1+2*v3(v)) ----
log("[D9] lens: t(v) ~ v*u* mod 3^(1+2v3(v)) (u* mod 3^20 = 235352482, brief):")
ustar = 235352482
def v3int(n):
    c = 0
    while n % 3 == 0: n //= 3; c += 1
    return c
okD9 = True
for v in range(1, 41):
    t = (4**v - 1)//3
    mod = P3[1 + 2*v3int(v)]
    if (t - v*ustar) % mod != 0: okD9 = False
check("D9: t(v) == v*u* (mod 3^(1+2v3(v))) for v=1..40 (explains KA-09-G retreat first2(4^(4+3^t k))>=t+1)", okD9)

log(f"[D] elapsed {time.time()-T0:.1f}s")
log(f"ALL_OK so far: {ALL_OK}")
