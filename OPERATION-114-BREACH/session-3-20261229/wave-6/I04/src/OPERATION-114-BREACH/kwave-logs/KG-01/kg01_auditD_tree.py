#!/usr/bin/env python3
# =============================================================================
# KG-01 ADVERSARIAL AUDIT — Script D: QUIET-CLASS TREE (KE-04 T5), THREATS (T6),
# and the DOWNSTREAM receipts (KD-08, KB-11, KA-09-G/H) — independent re-derivation.
# =============================================================================
import sys, time
def log(s): print(s, flush=True)
T0 = time.time()
P3 = [3**k for k in range(80)]
def dpow(v, i):  return (pow(4, v, P3[i+1]) // P3[i]) % 3
def first2_pow(v, maxd=70):
    y = pow(4, v, P3[maxd]); i = 0
    while i < maxd:
        if y % 3 == 2: return i
        y //= 3; i += 1
    return -1
ALL_OK = True
def check(name, ok, detail=""):
    global ALL_OK
    tag = "OK" if ok else "***FAIL***"
    log("  [" + tag + "] " + name + (("   " + str(detail)) if detail else ""))
    if not ok: ALL_OK = False

log("="*100)
log("KG-01 AUDIT D — QUIET TREE R_P, THREATS, DOWNSTREAM RECEIPTS (independent rebuild)")
log("="*100)

# ---- [D1] DIRECT SCAN of R_P = {v mod 3^(P-1): 4^v quiet mod 3^P}, P=2..15 ----
Rscan = {}
for P in range(2, 16):
    M = P3[P]; n = P3[P-1]
    quiet = set(); q = 0                    # quiet integers < 3^P (digits 0..P-1 <= 1)
    # generate all quiet ints of P trits
    for bits in range(2**P):
        x = 0
        for b in range(P):
            if (bits >> b) & 1: x += P3[b]
        quiet.add(x)
    lst = []; x = 1
    for v in range(n):
        if x in quiet: lst.append(v)
        x = (x*4) % M
    Rscan[P] = lst
    check(f"D1: |R_{P}| == 2^{P-1} == {2**(P-1)} (DIRECT scan, {n} classes)",
          len(lst) == 2**(P-1), f"count = {len(lst)}")
log("     R_2 (mod 3)  = " + str(Rscan[2]))
log("     R_3 (mod 9)  = " + str(sorted(Rscan[3])))
log("     R_4 (mod 27) = " + str(sorted(Rscan[4])))
log("     R_5 (mod 81) = " + str(sorted(Rscan[5])))
check("D1b: R_3 mod 9  == {0,1,3,4} (KE-04 printed list)", sorted(Rscan[3]) == [0,1,3,4])
check("D1c: R_4 mod 27 == {0,1,4,9,10,12,13,21} (KE-04 printed list)", sorted(Rscan[4]) == [0,1,4,9,10,12,13,21])
check("D1d: R_5 mod 81 == KE-04's 16-class list",
      sorted(Rscan[5]) == [0,1,4,10,12,13,27,28,31,36,37,39,40,48,63,75])

# ---- [D2] ODOMETER TREE build (independent method), P<=17; cross-check vs scan ----
Rtree = {2: sorted(Rscan[2])}
for P in range(2, 17):
    nxt = []
    for v in Rtree[P]:
        D = dpow(v, P)
        dead = (2 - D) % 3
        for r in range(3):
            if r != dead: nxt.append(v + r*P3[P-1])
    Rtree[P+1] = sorted(nxt)
ok2 = all(Rtree[P] == sorted(Rscan[P]) for P in range(2, 16))
check("D2: odometer-tree build == direct scan CLASS-BY-CLASS, P=2..15 "
      "(tree to P=17 has |R_17| == 2^16)", ok2 and len(Rtree[17]) == 2**16)

# ---- [D3] node law at EVERY live node P=2..12: children digits {0,1,2} BY DIRECT POWMOD ----
n3 = 0; ok3 = True
for P in range(2, 13):
    kids = set(Rtree[P+1])
    for v in Rtree[P]:
        ds = [dpow(v + r*P3[P-1], P) for r in range(3)]
        n3 += 3
        if sorted(ds) != [0, 1, 2]: ok3 = False
        dead = (2 - dpow(v, P)) % 3
        if ds[dead] != 2: ok3 = False
        live = {v + r*P3[P-1] for r in range(3) if r != dead}
        if live != {k for k in kids if k % P3[P-1] == v}: ok3 = False
check(f"D3: node law verified by DIRECT digit computation at ALL nodes P=2..12 "
      f"({n3} child digits; children digits = perm of {{0,1,2}}; dead trit = (2-d_P) mod 3; "
      f"live children = tree nodes)", ok3)

# ---- [D4] t-pullback: {t(v) mod 3^(P-1): v in R_P} == quiet ints < 3^(P-1), P<=12 ----
def quiet_int(x):
    while x:
        if x % 3 == 2: return False
        x //= 3
    return True
ok4 = True
for P in range(2, 13):
    ts = sorted(((pow(4, v, P3[P]) - 1) // 3) % P3[P-1] for v in Rtree[P])
    quiet_ts = sorted(t for t in range(P3[P-1]) if quiet_int(t))
    ok4 &= (ts == quiet_ts)
check("D4: repunit pullback sorted-equality, P=2..12 (T4's bijection onto Cantor level)", ok4)

# ---- [D5] projection balance + KD-08 receipt + face split + charter count ----
ok5 = True
for q in range(3, 7):                       # mod 27, 81, 243, 729
    live_q = set(Rtree[q+1])
    for P in range(q+1, 16):
        cnt = {}
        for v in Rscan[P]: cnt[v % P3[q]] = cnt.get(v % P3[q], 0) + 1
        for r in live_q:
            if cnt.get(r, 0) != 2**(P-q-1): ok5 = False
        for r in range(P3[q]):
            if r not in live_q and cnt.get(r, 0) != 0: ok5 = False
check("D5: every live class mod 27/81/243/729 carries EXACTLY 2^(P-q-1) members of R_P "
      "(all P<=15), dead classes exactly 0", ok5)
cnt9 = {}
for v in Rscan[8]: cnt9[v % 9] = cnt9.get(v % 9, 0) + 1
check("D5b: KD-08's banked receipt R_8 mod 9 == {0:32,1:32,3:32,4:32} reproduced",
      cnt9 == {0:32, 1:32, 3:32, 4:32}, f"got {cnt9}")
ok5c = True
for P in range(3, 16):
    fs = [sum(1 for v in Rscan[P] if v % 3 == s) for s in range(3)]
    ok5c &= (fs == [2**(P-2), 2**(P-2), 0])
check("D5c: face split (2^(P-2),2^(P-2),0) for P=3..15 [KA-09 residue split]", ok5c)
ok5d = True
for P in range(2, 9):
    M = P3[P]; x = 1; cnt = 0
    for v in range(M):
        good = True; y = x
        for j in range(P):
            if y % 3 == 2: good = False; break
            y //= 3
        if good: cnt += 1
        x = (x*4) % M
    ok5d &= (cnt == 3*2**(P-1))
check("D5d: charter set {v mod 3^P: 4^v quiet mod 3^P} == 3*2^(P-1), P=2..8", ok5d)

# ---- [D6] off-axis census re-verification at P=15 (EVIDENCE-tier; compare numbers) ----
par = [0, 0]; m5 = [0]*5; m7 = [0]*7
for v in Rscan[15]:
    par[v % 2] += 1; m5[v % 5] += 1; m7[v % 7] += 1
log(f"     P=15: parity {par}  mod5 {m5}  mod7 {m7}")
check("D6: KE-04's off-axis numbers at P=15 reproduced exactly",
      par == [8216, 8168] and m5 == [3275, 3275, 3271, 3244, 3319] and m7 == [2343, 2340, 2392, 2346, 2238, 2334, 2391])

# ---- [D7] THREATS: 18 KB-11 deep seed-survivors, three methods each ----
TH = [  # (m, sigma, F_KB11, p_KB11) transcribed from KB-11 kb11_t3_law.log [P2] top-12/top-6
    (1918,1,19,4),(1353,1,17,3),(55,1,15,4),(874,1,15,4),(1920,1,14,3),(165,1,13,3),
    (1629,1,14,4),(489,1,12,3),(705,1,12,3),(1138,1,15,6),(246,1,11,3),(388,1,12,4),
    (556,0,16,2),(189,0,21,8),(313,0,15,2),(1564,0,15,2),(1339,0,13,2),(1444,0,15,4)]
ok7 = True; deepest = (0, 0)
for (m, sig, FK, pK) in TH:
    K0 = 3*m + sig
    p = first2_pow(m); F = first2_pow(K0)
    if p < 0 or F < 0: ok7 = False; log(f"    QUIET POWER at m={m}?!"); continue
    m1 = all(dpow(K0, j) <= 1 for j in range(F)) and dpow(K0, F) == 2
    t = (pow(4, K0, P3[F+1]) - 1) // 3
    m2 = all((t // P3[j]) % 3 <= 1 for j in range(F-1)) and (t // P3[F-1]) % 3 == 2
    m3 = True
    for P in range(2, F+1):
        node = K0 % P3[P-1]; r = (K0 // P3[P-1]) % 3
        live = ((dpow(node, P) + r) % 3) != 2
        if P < F and not live: m3 = False
        if P == F and live: m3 = False
    mside = all(dpow(m, j) <= 1 for j in range(p)) and dpow(m, p) == 2
    row = (m1 and m2 and m3 and mside and F == FK and p == pK and K0 % 9 in (0, 1, 3, 4))
    ok7 &= row
    if not row: log(f"    THREAT FAIL m={m} sig={sig}: p={p}/{pK} F={F}/{FK} m1={m1} m2={m2} m3={m3} mside={mside}")
    if F > deepest[1]: deepest = (K0, F)
check("D7: ALL 18 threats: 3 independent methods agree; F,p == KB-11's census; "
      "K0 mod 9 in {0,1,3,4} (live classes)", ok7, f"deepest threat K0={deepest[0]} F={deepest[1]}")

# ---- [D8] C7b re-run: quiet faces 4^(3v+sig) for ALL v in [0,2000), sig=0,1 ----
exc = []
for v in range(0, 2000):
    for sig in (0, 1):
        K = 3*v + sig
        if first2_pow(K) == -1:
            ok = False
            # confirm with exact big-int (paranoia: quiet must be exact)
            X = 4**K; qq = True
            while X:
                if X % 3 == 2: qq = False; break
                X //= 3
            if qq: exc.append((v, sig, K))
check(f"D8: quiet faces 4^(3v+sig), v in [0,2000), sig=0,1: exceptions EXACTLY "
      f"{{(0,0),(0,1),(1,1)}} i.e. K in {{0,1,4}}", exc == [(0,0,0), (0,1,1), (1,1,4)],
      f"found {exc}")
q4 = first2_pow(12) >= 0 and first2_pow(13) >= 0
check("D8b: v=4 faces (K=12,13) are NOT quiet — KE-04's '(v != 4)' skip was superfluous "
      "for the face claim (it belongs to the C6 window decomposition, not to C7b)", q4)

# ---- [D9] delay histogram (F-(p+1)) over v<2000 both faces: reproduce KE-04 C6-g ----
hist = {}; n9 = 0
for v in range(2, 2000):
    if v == 4: continue
    p = first2_pow(v)
    if p < 0: continue
    for sig in (0, 1):
        F = first2_pow(3*v + sig)
        if F < 0: continue
        d = F - (p + 1)
        hist[d] = hist.get(d, 0) + 1
        n9 += 1
KE04 = {-15:1,-13:1,-12:1,-11:1,-10:5,-9:13,-8:16,-7:23,-6:27,-5:42,-4:49,-3:86,-2:139,
        -1:196,0:2804,1:202,2:129,3:88,4:55,5:43,6:29,7:19,8:8,9:5,10:6,12:3,13:2,14:1}
check(f"D9: delay histogram over {n9} rows IDENTICAL to KE-04's [C6-g] (28 bins)", hist == KE04,
      f"diff = { {k: (hist.get(k,0), KE04.get(k,0)) for k in set(hist)|set(KE04) if hist.get(k,0)!=KE04.get(k,0)} }")

# ---- [D10] KB-11 rate receipts: 2-density exact 1/3 per level; delay-0 mass; ground split ----
# (content census already in audit B; here the F1/F0 early/surv split over v<2000:)
early1 = surv1 = early0 = surv0 = 0
for v in range(2, 2000):
    if v == 4: continue
    p = first2_pow(v)
    if p < 0: continue
    F1 = first2_pow(3*v+1); F0 = first2_pow(3*v)
    if F1 < p+1: early1 += 1
    else: surv1 += 1
    if F0 < p+1: early0 += 1
    else: surv0 += 1
check(f"D10: KB-11 [P1]/[P2]-style split over v<2000: per-face early F1={early1}, F0={early0} "
      f"(KB-11: 245/355); combined early={early1+early0}, window={surv1+surv0} "
      f"(KE-04 C6-f: 600/3394); per-face totals {early1+surv1}/{early0+surv0} == 1997/1997",
      early1 == 245 and early0 == 355 and early1+early0 == 600 and surv1+surv0 == 3394
      and early1+surv1 == 1997 and early0+surv0 == 1997)

log(f"[D] elapsed {time.time()-T0:.1f}s   AUDIT-D ALL_OK: {ALL_OK}")
sys.exit(0 if ALL_OK else 1)
