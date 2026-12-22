#!/usr/bin/env python3
"""A04 PARTS 2+3 — gamma2-lane census + rung<=3 claim, extended far beyond I17's
2505-case census (k in 5..9, j<=250). Here: k in 5..16, 3-free j<=3000, all anchors
c in {0,1,4}; plus shallow-basin table k in 1..4 (c in {0,1}).
Per (c,k,j), m = c+3^k*j not in {0,1,4}:
  A rung-1 escapee <=> digits 0..k of 4^c*j*u* clean; then drop lands in rung>=2.
  B rung windows per LEAN: rung l covers rows l(k+1)..l(k+1)+k (i17_verify2.py was +1).
  C gamma2 CLOSED FORM == direct rung-2 read, for ALL cases (identity, no conditions).
  D window exactness l=1,2,3: digit_{l(k+1)+i}(4^m) == digit_i(rungRead l).
  E escapee stats: firing rung; rho_2 = drop-(2k+2) == first dirty digit of gamma2.
  F max drop; I14 drop law drop=k+1+rho on rung-1 fires; rho2 k-uniformity per (c,j).
"""
import time
from collections import Counter, defaultdict

t0 = time.time()
P = [3**i for i in range(200)]
P60 = P[60]
DEG = {0: 0, 1: 1, 4: 5}

lam = 0
for n in range(1, 80):
    s, m2 = 0, n
    while m2 % 3 == 0: m2 //= 3; s += 1
    e = n - 1 - s
    if e >= 60: break
    if e < 0: continue
    term = P[e] * pow(m2, -1, P60) % P60
    lam = (lam + (term if n % 2 == 1 else -term)) % P60
u_star = lam
Vc = {c: (pow(4, c, P60) * u_star) % P60 for c in (0, 1, 4)}

def first_dirty(x, k):
    for i in range(k):
        if x % 3 == 2: return i
        x //= 3
    return -1

def census(c, k, jmax):
    st = Counter(); recs = []; rho2_tab = defaultdict(set)
    maxdrop = (0, None); maxrho2 = -1
    gi = we = dl = [0, 0]
    k1, k2m = P[k+1], P[2*k+2]
    for j in range(1, jmax + 1):
        if j % 3 == 0: continue
        m = c + P[k] * j
        if m in (0, 1, 4): continue
        # ---- drop of 4^m (first dirty row), rows 0..4k+7 then extend ----
        N = 4*k + 8
        Wm = pow(4, m, P[N])
        dr = first_dirty(Wm, N)
        while dr < 0:
            N += 60
            Wm = pow(4, m, P[N])
            dr = first_dirty(Wm, N)
            if N > 4*k + 200: st['NO_DIRTY'] += 1; break
        rung = dr // (k + 1)
        st['rung%d' % rung if rung <= 9 else 'rung10+'] += 1
        if dr > maxdrop[0]: maxdrop = (dr, m)
        # ---- ladder reads (direct) ----
        Wmod = P[3*k + 5]
        Wfull = ((pow(4, m, Wmod) - pow(4, c, Wmod)) % Wmod) // P[k+1]
        rr1 = Wfull % k1
        rr2 = (Wfull // P[k+1]) % k1
        rr3 = (Wfull // P[2*(k+1)]) % k1
        # ---- gamma2 closed form (Lean statement 8) ----
        uk_m = (pow(4, P[k], P[2*k+3]) - 1) // P[k+1]          # u_k mod 3^(k+2)
        floor_term = ((pow(4, c, k2m) * j % k2m) * (uk_m % k2m) % k2m) // P[k+1]
        quad_term = (pow(4, c, k1) * (j*(j-1)//2) % k1) * (uk_m % k1)**2 % k1
        g2 = (floor_term + quad_term) % k1
        gi[1] += 1
        if g2 == rr2: gi[0] += 1
        else: st['GAMMA2_ID_FAIL'] += 1; print("G2ID FAIL", c, k, j, g2, rr2)
        # ---- window exactness l=1,2,3 ----
        okw = True
        for l in (1, 2, 3):
            rr = (rr1, rr2, rr3)[l-1]
            for i in range(k+1):
                if (Wm // P[l*(k+1)+i]) % 3 != (rr // P[i]) % 3: okw = False
        we[1] += 1
        if okw: we[0] += 1
        else: st['WINDOW_FAIL'] += 1
        # ---- rung-1 escapee analysis ----
        read1 = (j * Vc[c]) % P60
        rho1 = first_dirty(read1, k+1)
        if rho1 >= 0:
            dl[1] += 1
            if dr == k + 1 + rho1: dl[0] += 1
            else: st['DROP_LAW_FAIL'] += 1
        else:
            st['escapee'] += 1
            r2 = first_dirty(rr2, k+1); r3 = first_dirty(rr3, k+1)
            recs.append((c, k, j, m, dr, rung, r2, r3))
            if rung == 2:
                if r2 == dr - (2*k+2): st['rho2_exact'] += 1
                else: st['RHO2_FAIL'] += 1
                maxrho2 = max(maxrho2, r2); rho2_tab[(c, j)].add(r2)
            elif rung == 3:
                if r3 == dr - (3*k+3): st['rho3_exact'] += 1
                else: st['RHO3_FAIL'] += 1
    return st, recs, maxdrop, maxrho2, rho2_tab, gi, we, dl

print("=== A04 P2/P3: extended stabilized-zone census (Lean-consistent rung windows) ===")
print("zone           cases  rung1   esc  rung2 rung3 rung>=4 | maxdrop(m)   g2_identity window_exact drop_law")
esc_all = []
sums = Counter(); mds = (0, None)
GI = [0, 0]; WE = [0, 0]; DL = [0, 0]
for (klo, khi, tag) in [(5, 9, "k=5..9"), (10, 12, "k=10..12"), (13, 16, "k=13..16")]:
    agg = Counter(); md = (0, None)
    for c in (0, 1, 4):
        for k in range(klo, khi+1):
            st, recs, maxdrop, maxrho2, rho2_tab, gi, we, dl = census(c, k, 3000)
            agg.update(st); esc_all += recs
            if maxdrop[0] > md[0]: md = maxdrop
            for a in range(2):
                GI[a] += gi[a]; WE[a] += we[a]; DL[a] += dl[a]
    n = sum(v for kk, v in agg.items() if kk.startswith('rung'))
    sums.update(agg)
    if md[0] > mds[0]: mds = md
    print(f"{tag:12s} j<=3000 {n:6d} {agg['rung1']:6d} {agg['escapee']:5d} {agg['rung2']:5d} "
          f"{agg['rung3']:5d} {agg['RUNG4']+agg['rung5']+agg['rung6']+agg['rung7']+agg['rung8']+agg['rung9']+agg['rung10+']:6d} | {md}  {GI[0]}/{GI[1]} {WE[0]}/{WE[1]} {DL[0]}/{DL[1]}")
print(f"\nSTABILIZED ZONE k=5..16, 3-free j<=3000, c in {{0,1,4}}:")
print(f"  escapees(rung-1 clean) = {sums['escapee']}; rung2 fires {sums['rung2']} "
      f"({100*sums['rung2']/max(1,sums['escapee']):.1f}%); rung3 fires {sums['rung3']}; "
      f"rung>=4 {sums['RUNG4']+sums['rung5']+sums['rung6']+sums['rung7']+sums['rung8']+sums['rung9']+sums['rung10+']}")
print(f"  gamma2 identity (rung_two_read_exact): {GI[0]}/{GI[1]};  window exactness: {WE[0]}/{WE[1]};  drop law: {DL[0]}/{DL[1]}")
print(f"  rho2 exact: {sums['rho2_exact']}/{sums['rung2']};  rho3 exact: {sums['rho3_exact']}/{sums['rung3']}")
r4 = [rr for rr in esc_all if rr[5] >= 4]
print(f"  rung>=4 escapee records (c,k,j,m,drop,rung,rho2,rho3): {r4[:12]}")
r3rec = [rr for rr in esc_all if rr[5] == 3]
print(f"  rung-3 fire records (c,k,j,m,drop): {[(x[0],x[1],x[2],x[3],x[4]) for x in r3rec[:12]]}")

print("\n--- shallow basin (k<=4, c in {0,1}) ---")
for k in range(1, 5):
    for c in (0, 1):
        if k < DEG[c]: continue
        st, recs, maxdrop, maxrho2, rho2_tab, gi, we, dl = census(c, k, 2000)
        n = sum(v for kk, v in st.items() if kk.startswith('rung'))
        r4 = [rr for rr in recs if rr[5] >= 4]
        print(f"c={c} k={k} j<=2000: cases={n} rung1={st['rung1']} esc={st['escapee']} rung2={st['rung2']} "
              f"rung3={st['rung3']} rung>=4={st['RUNG4']+sum(st[x] for x in st if x.startswith('rung') and x not in ('rung1','rung2','rung3','rung4','escapee'))}"
              f" maxdrop={maxdrop}" + (f"  ex={r4[:3]}" if r4 else ""))
tab = defaultdict(set)
for (c, k, j, m, dr, rung, r2, r3) in esc_all:
    if rung == 2 and r2 >= 0: tab[(c, j)].add(r2)
uni = sum(1 for v in tab.values() if len(v) == 1)
print(f"\nrho2 k-uniform per fixed (c,j) [k=5..16]: {uni}/{len(tab)}")
print(f"[time {time.time()-t0:.1f}s]")
