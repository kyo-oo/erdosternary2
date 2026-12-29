# v08b_addendum.py — F1 census + sigma-descent finite shadow (completes V08's P2).
import sys, time
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V06')
from ladder_engine import v3, ustar_mod, digs

T0 = time.time()
def el(): return f"[{time.time()-T0:7.1f}s]"
PASS = [0]; FAIL = [0]
def chk(name, cond, detail=""):
    if cond: PASS[0] += 1
    else: FAIL[0] += 1; print(f"  FAIL {name} {detail}")
    return cond

def quiet_digs(xd):
    return all(d in (0, 1) for d in xd)

def face_census(eps, tmax):
    lev = [v for v in range(3) if quiet_digs(digs(pow(4, 3*v + eps, 27), 3))]
    cens = {1: sorted(lev)}
    for t in range(1, tmax):
        nxt = []
        M = 3**(t + 3)
        for v in lev:
            for r in range(3):
                v2 = v + r * 3**t
                if quiet_digs(digs(pow(4, 3*v2 + eps, M), t + 3)):
                    nxt.append(v2)
        lev = nxt
        cens[t + 1] = sorted(lev)
    return cens

# ---------- F1 census t<=12 + the banked "F1 excludes v = 2 mod 3" ----------
cens1 = face_census(1, 12)
for t in range(1, 13):
    chk(f"|F1_{t}| = 2^{t}", len(cens1[t]) == 2**t, str(len(cens1[t])))
for t in range(2, 13):
    bad = [v for v in cens1[t] if v % 3 == 2]
    chk(f"F1_{t} excludes v = 2 mod 3", not bad, str(bad[:5]))
# receipt of the depth-3 exclusion: 4^{3v+1} = 22 mod 27 for v = 2 mod 3
for v in (2, 5, 8, 11):
    chk(f"4^(3v+1) = 22 mod 27 (v={v})", pow(4, 3*v + 1, 27) == 22)
print(el(), "F1 census done, fails =", FAIL[0])

# ---------- sigma-descent finite shadow ----------
# THEOREM (P2, from banked tiling iff): v in F1 with all maximal 1-runs of X=4^{3v+1} even
#   => X/4 = 4^{3v} quiet => v in F0. Finite shadow: F1_t members whose COMPLETE runs in the
#   verified word (digits 0..t+1) are all even => 4^{3v} quiet through digit t+1.
def complete_runs_even(xd):
    """all COMPLETE 1-runs of the word xd (a run is complete if a 0 follows within xd) are even"""
    p = 0
    while p < len(xd):
        if xd[p] == 1:
            q = p
            while q + 1 < len(xd) and xd[q + 1] == 1: q += 1
            if q + 1 < len(xd):          # run closed by a 0 -> complete
                if (q - p + 1) % 2 == 1: return False
            p = q + 1
        else:
            p += 1
    return True

t = 12
n_even = n_odd = 0
for v in cens1[t]:
    Xd = digs(pow(4, 3*v + 1, 3**(t + 3)), t + 3)   # digits 0..t+2
    word = Xd[:t + 2]                                # verified quiet digits 0..t+1
    if complete_runs_even(word):
        n_even += 1
        Yd = digs(pow(4, 3*v, 3**(t + 3)), t + 3)
        chk(f"sigma-descent v={v}", quiet_digs(Yd[:t + 2]), str(Yd[:t+2]))
    else:
        n_odd += 1
print(el(), f"sigma-descent shadow at t={t}: all-complete-runs-even members={n_even} "
      f"(each verified 4^(3v) quiet), odd-run carriers={n_odd}; fails={FAIL[0]}")

# and the anchor portrait of F1: X = 4^{3v+1} = 4 mod 9 (anchor run [0,1] EVEN, len 2)
for v in range(0, 300):
    chk(f"F1 anchor 4^(3v+1) = 4 mod 9 (v={v})", pow(4, 3*v + 1, 9) == 4)

print("=" * 60)
print(f"V08b TOTAL: {PASS[0]} pass, {FAIL[0]} fail")
