#!/usr/bin/env python3
# =============================================================================
# KE-04 part 5: [C6] window-machine CARRY CHAIN (the only genuine Markov structure,
#                   on the cube side 4^(3m+sigma) = 4^sigma (4^m)^3)
#               [C7] THREAT CONSISTENCY: KB-11 deep seed-survivors vs the quiet tree
# All big-int exact; identities verified per-row.
# =============================================================================
import sys, time
def log(s): print(s, flush=True)
T0 = time.time()
P3 = [3**k for k in range(120)]

def digit(x, i):  return (x // P3[i]) % 3
def dpow(v, i):   return (pow(4, v, P3[i+1]) // P3[i]) % 3

def first2_pow(v, maxd=80):
    """first 2 in ternary digits of 4^v (walks maxd digits of 4^v mod 3^maxd); -1 if none."""
    y = pow(4, v, P3[maxd]); i = 0
    while i < maxd:
        if y % 3 == 2: return i
        y //= 3; i += 1
    return -1

ALL_OK = True
def check(name, ok):
    global ALL_OK
    log(f"  [{'OK' if ok else '***FAIL***'}] {name}")
    if not ok: ALL_OK = False

log("="*100)
log("KE-04 [C6] THE WINDOW-MACHINE CARRY CHAIN — 4^(3v+sigma) = G + S*3^(p+1) + T*3^(2p+1) + U*3^(3p)")
log("  n = 4^v = n0 + 3^p w (p = first2(4^v), n0 quiet, w = 2 mod 3); state c in {0,1,2} ;")
log("  column k: total = G_k + S_{k-p-1} + T_{k-2p-1} + U_{k-3p} + c ; digit = total%3 ; c' = total//3")
log("="*100)

# iid-model reference matrix (ground a, seed s uniform iid on {0,1,2}):
Mref = [[0]*3 for _ in range(3)]
for c in range(3):
    for a in range(3):
        for s in range(3):
            Mref[c][(a+s+c)//3] += 1
log(f"  iid-model carry transition M[c][c'] = #(a,s)/9: rows c=0,1,2: {[[Mref[c][d]/9 for d in range(3)] for c in range(3)]}")

# ---------- full sweep v=2..1999 (v=4 skipped: 4^4 quiet, special) ----------
idok = True; rows = 0; early_deaths = 0; window_deaths = 0
Carry_all   = [[0]*3 for _ in range(3)]   # unconditioned: columns p+1..2p (pure ground+seed window)
Carry_surv  = [[0]*3 for _ in range(3)]   # survivor path: columns p+1..F-1
Dg_all      = [[0]*3 for _ in range(3)]   # (carry -> digit) on the pure window
Dg_surv     = [[0]*3 for _ in range(3)]
deaths_at   = {}                          # (carry at death column) -> count
surv_list = []
for v in range(2, 2000):
    if v == 4: continue
    p = first2_pow(v)
    if p < 0: log(f"  NOTE: v={v}: 4^v quiet in 64 digits (excluded, only v=4 expected)"); continue
    for sig in (0, 1):
        F = first2_pow(3*v+sig)
        if F < 0: log(f"  NOTE: v={v} sig={sig}: quiet in 64 digits"); continue
        if F < p+1: early_deaths += 1
        else: window_deaths += 1
        L = F + 2
        n0 = pow(4, v, P3[p])
        wmod = (pow(4, v, P3[L+p]) - n0) // P3[p]        # = w mod 3^L
        Gres = pow(4, sig, P3[L]) * pow(n0, 3, P3[L]) % P3[L]
        Sres = pow(4, sig, P3[L]) * n0 * n0 % P3[L] * wmod % P3[L]
        Tres = pow(4, sig, P3[L]) * n0 % P3[L] * wmod * wmod % P3[L]
        Ures = pow(4, sig, P3[L]) * wmod * wmod % P3[L] * wmod % P3[L]
        Xid = (Gres + Sres*P3[p+1] + Tres*P3[2*p+1] + Ures*P3[3*p]) % P3[L]
        if Xid != pow(4, 3*v+sig, P3[L]): idok = False; log(f"  IDENTITY FAIL v={v} sig={sig}")
        rows += 1
        # carry chain
        c = 0
        k = p+1
        while k <= F:
            tot = digit(Gres, k)
            tot += digit(Sres, k-p-1)
            if k >= 2*p+1: tot += digit(Tres, k-2*p-1)
            if k >= 3*p:   tot += digit(Ures, k-3*p)
            tot += c
            if tot % 3 != digit(Xid, k): idok = False; log(f"  CARRY-CHAIN FAIL v={v} sig={sig} col={k}")
            c2 = tot // 3
            if k <= 2*p:                       # pure ground+seed window (unconditioned)
                Carry_all[c][c2] += 1; Dg_all[c][tot % 3] += 1
            if k < F:                          # survivor path (digits <=1 forced)
                Carry_surv[c][c2] += 1; Dg_surv[c][tot % 3] += 1
            if k == F: deaths_at[c] = deaths_at.get(c, 0) + 1
            c = c2; k += 1
        surv_list.append((v, sig, p, F))
check(f"C6: 4-term identity + carry-chain digit reconstruction EXACT for all {rows} (v,sigma) rows", idok)

def show(M, name):
    tot_r = [sum(M[c]) for c in range(3)]
    log(f"  {name}: (rows carry-in 0,1,2; entries carry-out counts)")
    for c in range(3):
        n = tot_r[c]
        if n: log(f"    c={c}: {M[c]}  (n={n:,}  row probs {[round(x/n,4) for x in M[c]]})")
        else: log(f"    c={c}: {M[c]}  (n=0)")
log("")
show(Carry_all, "C6-a UNCONDITIONED carry chain (columns p+1..2p, ground+seed only), v<2000 both faces")
show(Dg_all,   "C6-b UNCONDITIONED (carry -> digit) on the same window")
show(Carry_surv,"C6-c SURVIVOR-PATH carry chain (columns p+1..F-1, digits<=1 forced)")
show(Dg_surv,  "C6-d SURVIVOR-PATH (carry -> digit)  [digits 0,1 only — the quiet absorption]")
log(f"  C6-e carry-in at the DEATH column (window deaths only): {deaths_at}")
log(f"  C6-f death split over v<2000, both faces: early (F<=p, ground kill): {early_deaths}, window (F>=p+1): {window_deaths}")
# empirical delay histogram (F - (p+1) = how deep the seed survives past its forced column):
hist = {}
for (v, sig, p, F) in surv_list:
    d = F - (p+1)
    hist[d] = hist.get(d, 0) + 1
log(f"  C6-g delay histogram (F-(p+1)) over all {len(surv_list)} rows: {dict(sorted(hist.items()))}")
log(f"  C6: elapsed {time.time()-T0:.1f}s")

log("")
log("="*100)
log("KE-04 [C7] THREAT CONSISTENCY — KB-11 deep seed-survivors vs the quiet tree R")
log("  threat exponent K0 = 3m+sigma (m = KB-11's v); expected: K0 live at every level P <= F,")
log("  dead at P = F+1 (F = first2(4^K0)); THREE independent methods per threat.")
log("="*100)
THREATS = [(1918,1),(1353,1),(55,1),(874,1),(1920,1),(165,1),(1629,1),(489,1),(705,1),(1138,1),(246,1),(388,1),
           (556,0),(189,0),(313,0),(1564,0),(1339,0),(1444,0)]
KB11_F  = {1918:19,1353:17,55:15,874:15,1920:14,165:13,1629:14,489:12,705:12,1138:15,246:11,388:12,
           556:16,189:21,313:15,1564:15,1339:13,1444:15}
KB11_p  = {1918:4,1353:3,55:4,874:4,1920:3,165:3,1629:4,489:3,705:3,1138:6,246:3,388:4,556:2,189:8,313:2,1564:2,1339:2,1444:4}
okC7 = True
for (m, sig) in THREATS:
    K0 = 3*m + sig
    p = first2_pow(m); F = first2_pow(K0)
    if F < 0 or p < 0:
        okC7 = False; log(f"  m={m}: QUIET POWER FOUND?! p={p} F={F}"); continue
    # method 1: direct digits of 4^K0
    m1 = all(dpow(K0, j) <= 1 for j in range(F)) and dpow(K0, F) == 2
    # method 2: repunit t = (4^K0-1)/3 : digits 0..F-2 quiet, digit F-1 = 2 (d_j(4^K0)=d_{j-1}(t))
    t = (pow(4, K0, P3[F+1]) - 1) // 3
    m2 = all(digit(t, j) <= 1 for j in range(F-1)) and digit(t, F-1) == 2
    # method 3: dead-trit walk (odometer law): live at digit levels 2..F-1, first death at level F
    m3 = True
    for P in range(2, F+1):
        node = K0 % P3[P-1]; r = (K0 // P3[P-1]) % 3
        D = dpow(node, P)
        live = ((D + r) % 3) != 2      # = (d_P(4^K0) != 2)
        if P < F and not live: m3 = False
        if P == F and live: m3 = False
    # m-side: primitive n = 4^m lives to level p (its own first2)
    mside = all(dpow(m, j) <= 1 for j in range(p)) and dpow(m, p) == 2
    row = (m1 and m2 and m3 and mside and F == KB11_F[m] and p == KB11_p[m])
    okC7 &= row
    log(f"  m={m:5d} sig={sig} K0={K0:6d}: p={p} (KB-11 {KB11_p[m]}) F={F} (KB-11 {KB11_F[m]})  "
        f"m1={m1} m2={m2} m3={m3} m-side={mside}  K0 mod 9 = {K0%9}  m mod 9 = {m%9}  "
        f"path-walk={'OK' if m3 else 'FAIL'}")
check("C7: all 18 threats: 3 methods agree; F,p match KB-11's independent census; m-side quiet-depth = p", okC7)

# K0's tree path (the live-trit sequence) for the two deepest threats:
for (m, sig) in [(1918,1),(189,0)]:
    K0 = 3*m+sig; F = first2_pow(K0)
    path = [(K0 // P3[P-1]) % 3 for P in range(2, F+1)]
    log(f"  deepest threat K0={K0} (m={m},sig={sig}): level trits r_2..r_F = {path}")
    log(f"    (last trit r_F = {path[-1]} is the DEAD trit at digit level F={F}; all earlier levels live)")

log("")
log("[C7b] full re-derivation of KB-11 P2: NO quiet 4^(3v+sigma) for v<2000 (v!=4), both faces:")
bad = []
for v in range(2, 2000):
    if v == 4: continue
    for sig in (0,1):
        if first2_pow(3*v+sig, maxd=64) < 0: bad.append((v,sig))
check(f"C7b: 0 quiet faces v<2000 (found {len(bad)}: {bad[:5]})", len(bad)==0)

log("")
log(f"ALL_OK: {ALL_OK}")
log(f"total elapsed {time.time()-T0:.1f}s")
