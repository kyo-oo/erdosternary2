# A12 AUDIT PART 1 — independent reconstruction of the 30-entry residual table.
# enumerate (sigma,k,r) from the LEAN GSTResidualBoundary, compute off/margin/Z,
# compare with I02's printed table + the 5 cut closures.
import sys; sys.path.insert(0, '/home/z/my-project/swarm/.work')
from a12_lib import *

print("== 0. constant checks ==")
for s in range(1, 7):
    ce = c_exact(s)
    cf = (4**P3[s] - 1) // P3[s + 1]
    print(f"  c_{s}: recurrence==closed-form {ce == cf}  digits={len(str(ce))}")
print(f"  c_1=7:{c_exact(1)==7}  c_2=9709:{c_exact(2)==9709}  c_3=(4^27-1)/81:{c_exact(3)==(4**27-1)//81}")
print("  Law-6 pins: c_s mod 243 for s>=4:", {s: c_mod(s,5) for s in range(4,10)}, "(expect 178)")
for t in (6,7,8):
    vals = {c_mod(s,t) for s in range(t-1, t+6)}
    print(f"  Law-6: c_s mod 3^{t} constant for s>={t-1}: {len(vals)==1} val={list(vals)[0]}")
# c_inf trits (rows 0..25) for the stable-class z-window
cinf = c_mod(40, 30)
print("  c_inf trits rows 0..24:", [digit3(cinf,j) for j in range(25)])

# ---- 1. enumerate the residual set from the Lean boundary, compress sigma=1 k>=4 ----
print("\n== 1. residual enumeration (Lean GSTResidualBoundary) ==")
resid = []
for s in range(1, 9):          # sigma=1,2,3 exact; 4..8 = stable class members
    for k in range(1, 9):
        for r in (1, 2):
            if residual_boundary(s, k, r):
                resid.append((s, k, r))
compressed = {}
for (s,k,r) in resid:
    sig = sheet_class(s)
    if sig == 1 and r == 1 and k >= 4:
        sig, k = 1, 4          # class representative (margin compression)
    key = (sig, k, r)
    compressed.setdefault(key, []).append((s,k,r))
print(f"  raw residual triples (s in 1..8, k in 1..8): {len(resid)}")
print(f"  compressed (sigma,k,r) entries: {len(compressed)}")

# ---- 2. per-entry off / margin / Z (sigma=1,2,3 exact; stable = pinned c mod 243 and exact s=4..8) ----
def off_margin_Z(sig, k, s=None):
    s = {1:1,2:2,3:3}.get(sig, s if s else 4)
    cs = c_mod(s, k+1) if k+1 <= 30 else c_mod(s,30)
    c0 = cs % P3[k]
    off = 4*c0 // P3[k]
    M  = 4*c0 < P3[k]
    Z  = (cs // P3[k]) % 3
    return off, M, Z, c0

print("\n== 2. per-entry table: off / margin / Z  (I02 claims in comments) ==")
stable_sig = {'S'}
rows = []
for (sig,k,r) in sorted(compressed, key=lambda t:(str(t[0]),t[1],t[2])):
    s_list = compressed[(sig,k,r)]
    if sig == 'S':
        # verify s-independence of off/M/Z across s=4..8, and vs c_inf pin
        data = [off_margin_Z('S', k, s=s) for s in range(4,9)]
        data_inf = off_margin_Z('S', k, s=40)   # c_inf pin (s huge)
        same = len({(d[0],d[1],d[2]) for d in data}) == 1
        pin  = (data[0][0],data[0][1],data[0][2]) == (data_inf[0],data_inf[1],data_inf[2])
        off,M,Z,c0 = data[0]
        print(f"  stable k={k} r={r}: off={off} M={int(M)} Z={Z}  s-indep(4..8)={same} pin(c_inf)={pin}")
        rows.append(('S',k,r,off,M,Z))
    else:
        off,M,Z,c0 = off_margin_Z(sig,k)
        print(f"  sigma={sig} k={k} r={r}: off={off} M={int(M)} Z={Z}  (c%3^k={c0})")
        rows.append((sig,k,r,off,M,Z))
    assert off <= 4

# ---- 3. compare with I02's printed table ----
I02 = {(1,1,1):1,(1,2,1):3,(1,3,1):1,(1,4,1):0,
       (1,1,2):1,(1,3,2):1,
       (2,1,1):1,(2,3,1):2,(2,4,1):3,
       (2,1,2):1,(2,2,2):3,(2,3,2):2,(2,4,2):3,
       (3,1,1):1,(3,3,1):2,(3,5,1):1,(3,6,1):0,(3,7,1):0,
       (3,1,2):1,(3,3,2):2,(3,4,2):0,(3,5,2):1,(3,7,2):0,
       ('S',1,1):1,('S',3,1):2,('S',4,1):0,
       ('S',1,2):1,('S',2,2):3,('S',3,2):2,('S',4,2):0}
I02_M = {(1,4,1),(3,6,1),(3,7,1),(3,4,2),(3,7,2),('S',4,1),('S',4,2)}  # margin claims (r=2 too)
print("\n== 3. comparison with I02 printed table ==")
ok = True
for (sig,k,r,off,M,Z) in rows:
    claim = I02.get((sig,k,r))
    if claim is None:
        print(f"  MISMATCH: my entry {(sig,k,r)} not in I02 table"); ok = False
    elif claim != off:
        print(f"  MISMATCH: {(sig,k,r)}: my off={off}, I02 off={claim}"); ok = False
    if ((sig,k,r) in I02_M) != M:
        print(f"  MARGIN MISMATCH: {(sig,k,r)}: mine={M} I02={((sig,k,r) in I02_M)}"); ok = False
extra = set(I02) - {(s,k,r) for (s,k,r,_,_,_) in rows}
if extra: print(f"  I02 entries not reconstructed: {extra}"); ok = False
print(f"  TABLE {'EXACT MATCH (30/30 offsets, margins)' if ok and len(rows)==30 else 'DIFFERS'}; entries={len(rows)}")
# class-level uniformity of (1,k>=4,1)
print("  (1,k>=4) class uniformity: ", [(k,)+off_margin_Z(1,k)[:2] for k in range(4,10)])
# off in {0..4} ever 4?
bad_off = [(s,k) for s in range(1,10) for k in range(1,10) if 4*(c_mod(s if s<=7 else 7,k) % P3[k])// P3[k] == 4]
print("  off==4 occurrences (s,k in 1..9):", bad_off if bad_off else "NONE (off in {0,1,2,3})")
