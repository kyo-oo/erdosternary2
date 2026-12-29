# v11_termination.py — SEAT V11: TERMINATION — the descent as strong induction on v3.
# Mission: integers have finite v3; formalize the descent (each rung divides out a 3 via
# the cube-lift relation; the 3-free base w lands at the portrait); state and prove the
# descent-step theorem (level a => level a-1) — or refute it precisely.
#
# (T1) SOCKET-STRATUM KILL [banked §6, re-proved]: for every 3-free w and every
#      s >= D(w·u*): first2(4^(3^s w)) = s+1+D EXACTLY. Complete: all 3-free w mod 3^7
#      at s in {D, D+1}; all 3-free w <= 300 at s in {D..D+3}.
# (T2) RDI <=> L0-EXCL receipts: the finite ladder 4^m quiet <=> m in {0,1,4} (m <= 2500,
#      fresh engine) + the two base kills 4^3, 4^12 loud. [equivalence proof in report]
# (T3) THE DESCENT-STEP THEOREM IS FALSE AS A KILL STATEMENT: the II-cancel class
#      (D(w·u*) = s+1) witnesses non-monotonicity: rung s+1 is window-killed at row
#      2s+3 while rung s survives the window AND the II-row (kill only in the cake).
#      Systematic witness search w <= 1000.
# (T4) TERMINATION MACHINERY: for v = 3^a·w the rungs s = 1..a+1 expose window rows
#      0..s of w·u* (one new row per rung — the ladder along the integer's own v3 chain);
#      cube-lift receipts T_{s-1}(3w) = 3·T_s(w) + the digit slide.
# (T5) THE 3-FREE BASE PORTRAIT (where the descent lands): rows 0..8 of 4^(3w),
#      3-free w <= 60: [1, 0, 1, L_1, (L_2+2)%3, cake...] with first-2 rows.
import sys, time
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V11')
from v3common import *

T0 = time.time()
def el(): return f"[{time.time()-T0:7.1f}s]"
PASS = [0]; FAIL = [0]
def chk(name, cond, detail=""):
    if cond: PASS[0] += 1
    else: FAIL[0] += 1; print(f"  FAIL {name} {detail}")
    return cond

# ---------------- T1: socket-stratum kill ----------------
n1 = 0
for w in range(1, 301):
    if w % 3 == 0: continue
    D = D_lin(w)
    chk(f"T1 resolved w={w}", D is not None and D <= 40, str(D))
    for s in range(D, D + 4):
        pred = s + 1 + D
        act = first2_pow4(3 ** s * w)
        chk(f"T1 w={w} s={s}", act == pred, f"{act} vs {pred}")
        n1 += 1
for w0 in range(1, 3 ** 7):
    if w0 % 3 == 0: continue
    D = D_lin(w0)
    for s in (D, D + 1):
        pred = s + 1 + D
        act = first2_pow4(3 ** s * w0)
        chk(f"T1 class w={w0} s={s}", act == pred, f"{act} vs {pred}")
        n1 += 1
print(el(), f"T1 socket-stratum kill: {n1} checks, fails={FAIL[0]}")

# ---------------- T2: RDI <=> L0-EXCL receipts ----------------
quiet_ms = [m for m in range(0, 2501) if quiet_int(4 ** m)]
chk("T2 finite ladder m<=2500: quiet 4^m iff m in {0,1,4}", quiet_ms == [0, 1, 4], str(quiet_ms))
chk("T2 base kill v=1: 4^3 = 64 = 2101_3 loud", first2_int(4 ** 3) == 3, str(first2_int(4 ** 3)))
chk("T2 base kill v=4: 4^12 loud", first2_pow4(12) is not None)
chk("T2 v=4 strat (cake case)", strat(4, 0)['case'] in ('K2', 'K4'), str(strat(4, 0)))
chk("T2 v=1 strat K1 row 3", strat(1, 0) == dict(strat(1, 0), case='K1', pred=3) or
    (strat(1, 0)['case'] == 'K1' and strat(1, 0)['pred'] == 3))
print(el(), "T2 receipts done, fails =", FAIL[0])

# ---------------- T3: descent-step FALSE (II-cancel class) ----------------
# rung r := exponent 3^r·w = the F0 face of v = 3^(r-1)·w. Level statement
# LEV(r): "4^(3^r w) is loud within rows <= 2r+2" (window rows + II-row).
# Witness class: D(w·u*) = r: then rung r is window-killed at row 2r+1 <= 2r+2 (LEV(r) holds)
# but rung r-1 has D = (r-1)+1: II-cancel: T-row r is 1, X survives row 2(r-1)+2 = 2r:
# LEV(r-1) FAILS for this w whenever the first 2 of 4^(3^(r-1) w) lies beyond row 2r.
wit_strict = 0; wit_eq = 0; wit_tot = 0
rows_w13 = None
for w in range(2, 1001):
    if w % 3 == 0: continue
    D = D_lin(w)
    if not (2 <= D <= 10): continue
    r = D
    v_deep = 3 ** (r - 1) * w      # rung r   (s = r)
    v_shal = 3 ** (r - 2) * w      # rung r-1 (s = r-1)
    d_deep = first2_pow4(3 * v_deep)
    d_shal = first2_pow4(3 * v_shal)
    chk(f"T3 deep w={w} r={r} window kill at 2r+1", d_deep == 2 * r + 1,
        f"{d_deep} vs {2*r+1}")
    chk(f"T3 shallow w={w} r={r} survives II-row", d_shal is None or d_shal >= 2 * r + 1,
        f"{d_shal}")
    wit_tot += 1
    if d_shal is None or d_shal > 2 * r + 1: wit_strict += 1
    else: wit_eq += 1
    if w == 13: rows_w13 = (d_deep, d_shal, r)
print(el(), f"T3 II-cancel witnesses: total={wit_tot} strict-later={wit_strict} equal={wit_eq},"
            f" fails={FAIL[0]}")
print(f"  canonical witness w=13: D(13·u*)={D_lin(13)}; rung-2 (v=39, 4^117) first2={rows_w13[0]};"
            f" rung-1 (v=13, 4^39) first2={rows_w13[1]}")
chk("T3 w=13 is II-cancel class", D_lin(13) == 2)
chk("T3 w=13 rung-2 window kill at row 5", first2_pow4(117) == 5, str(first2_pow4(117)))
chk("T3 w=13 rung-1 kill beyond row 4 (cake)", (first2_pow4(39) or 10 ** 9) > 4,
    str(first2_pow4(39)))

# ---------------- T4: termination machinery (chain ladder + cube lift) ----------------
# v = 3^a·w: the rungs s = 1..a+1 of the SAME 3-free core w expose window rows 0..s.
n4 = 0
for a in range(1, 5):
    for w in range(2, 31):
        if w % 3 == 0: continue
        for s in range(1, a + 2):
            K = 3 ** s * w
            rows = first2_pow4.__wrapped__ if False else None
            P = 2 * s + 1
            m = 3 ** (P + 1)
            X = pow(4, K, m)
            Xd = [(X // 3 ** p) % 3 for p in range(P + 1)]
            Ld = Ldig(1, w, s + 1)
            okr = (Xd[0] == 1 and all(Xd[p] == 0 for p in range(1, s + 1))
                   and all(Xd[s + 1 + i] == Ld[i] for i in range(s + 1)))
            chk(f"T4 rung rows a={a} w={w} s={s}", okr)
            n4 += 1
        # cube lift: T_{s-1}(3w) = 3·T_s(w) for s = a+1 (exact integer identity + slide)
        s = a + 1
        K = 3 ** s * w
        Tsm = (4 ** K - 1) // 3 ** (s + 1)            # T_s(w)
        Tsm1 = (4 ** K - 1) // 3 ** s                  # T_{s-1}(3w) (chart (0,s-1,3w))
        chk(f"T4 CUB identity a={a} w={w}", Tsm1 == 3 * Tsm)
        chk(f"T4 CUB slide a={a} w={w}",
            digs(Tsm1 % 3 ** (s + 1), s + 1) == [0] + digs(Tsm % 3 ** s, s))
        n4 += 2
print(el(), f"T4 chain ladder + cube lift: {n4} checks, fails={FAIL[0]}")

# ---------------- T5: the 3-free base portrait ----------------
# rows of X = 4^(3w): [1, 0, L_0, L_1, (L_2+2)%3, cake rows 5..8]; L_0 = 1 (w unit).
n5 = 0
print("  w | rows 0..8 of 4^(3w) (base portrait) | first2")
for w in range(1, 61):
    if w % 3 == 0: continue
    X = pow(4, 3 * w, 3 ** 10)
    Xd = [(X // 3 ** p) % 3 for p in range(9)]
    Ld = Ldig(1, w, 4)
    chk(f"T5 portrait w={w}", Xd[0] == 1 and Xd[1] == 0 and Xd[2] == Ld[0]
        and Xd[3] == Ld[1] and Xd[4] == (Ld[2] + 2) % 3, f"{Xd} L={Ld}")
    n5 += 1
    f2 = first2_pow4(3 * w)
    print(f"  {w:3d} | {''.join(map(str, Xd))} | {f2}")
print(el(), f"T5 base portraits: {n5} checks, fails={FAIL[0]}")

print("=" * 60)
print(f"V11 TOTAL: {PASS[0]} pass, {FAIL[0]} fail")
