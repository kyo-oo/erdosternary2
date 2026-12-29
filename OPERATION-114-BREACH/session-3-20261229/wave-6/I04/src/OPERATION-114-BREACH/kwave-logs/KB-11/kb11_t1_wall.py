"""KB-11 TASK 1+2 — THE WALL: first2(4^m) for m = 5..2000; quiet-prefix depth statistics.

Outputs: kb11_t1_wall.log, kb11_wall_table.csv (m, m%3, first2).
Triple method: A (single pow mod 3^T + digit scan), B (per-digit pow formula),
C (exact big-int ternary conversion, spot belt).
Also verifies the PREFIX LAW (exact per-period equidistribution) and its machinery.
"""
import time, random, csv
from collections import Counter
from fractions import Fraction
from kb11_lib import (trits_le, trits_str, quiet, first2_int, first2_pow4,
                      digit_pow4, quiet_prefix_pow4, gen_quiet_units)

LOG = open('kb11_t1_wall.log', 'w')
def log(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True)
    print(s, file=LOG, flush=True)

log("KB-11 TASK 1+2: THE WALL  first2(4^m), m=5..2000")
log("=" * 78)

# ---------------- Method A: census ----------------
t0 = time.time()
first2A = {m: first2_pow4(m) for m in range(0, 2001)}
log(f"[A] census m=0..2000 complete in {time.time()-t0:.2f}s")

quiet_m = sorted(m for m in first2A if first2A[m] is None)
log(f"[A] quiet set Q_2000 = {{m<=2000 : 4^m quiet}} = {quiet_m}   (expect [0,1,4])")
assert quiet_m == [0, 1, 4], "LADDER SET MISMATCH"
for m in quiet_m:
    assert first2_int(4 ** m) is None, m      # full-int cross-check of the quiet claims

wall = [(m, first2A[m]) for m in range(5, 2001)]
assert all(p is not None for _, p in wall)
NW = len(wall)
log(f"[A] WALL: all {NW} m in [5,2000] have a 2 in 4^m  -> primitive-exclusion faces "
    f"m=3v,3v+1 (v<=666) fully covered, plus all other residues. VERIFIED (method A).")

with open('kb11_wall_table.csv', 'w', newline='') as f:
    w = csv.writer(f)
    w.writerow(['m', 'm_mod_3', 'first2_4m'])
    for m, p in wall:
        w.writerow([m, m % 3, p])
log("[A] full table written to kb11_wall_table.csv (1996 rows)")

# ---------------- Method B: per-digit pow formula, every m, every digit up to p ----
t0 = time.time()
nb = 0
for m in range(5, 2001):
    p = first2A[m]
    for j in range(0, p + 1):
        dj = digit_pow4(m, j)
        if j < p:
            assert dj in (0, 1), (m, j, dj)
        else:
            assert dj == 2, (m, j, dj)
        nb += 1
log(f"[B] independent per-digit formula: {nb} digit checks over all {NW} m's agree "
    f"({time.time()-t0:.2f}s). 0 mismatches.")

# ---------------- Method C: exact big-int conversion spot belt ----------------
random.seed(114)
deep = sorted([m for m, p in wall if p >= 10], key=lambda m: -first2A[m])[:40]
spot = sorted(set(list(range(0, 65)) + deep + random.sample(range(5, 2001), 150)))
for m in spot:
    assert first2_int(4 ** m) == first2A[m], m
log(f"[C] exact big-int ternary conversion on {len(spot)} m's "
    f"(all m<=64, all 40 deepest records, 150 random): agree. 0 mismatches.")

# ---------------- ladder receipts ----------------
log("[R] ladder receipts: 4^3  = " + trits_str(4**3) + "_3   (brief: 2101)")
log("[R]                 4^12 = " + trits_str(4**12) + "_3   (brief: 1011120101000101)")
log("[R]                 4^13 = " + trits_str(4**13) + "_3   (brief: 11200021111001111)")
assert trits_str(4**3) == "2101" and trits_str(4**12) == "1011120101000101" \
       and trits_str(4**13) == "11200021111001111"
log("[R] brief's ladder strings reproduced exactly; 4^12, 4^13 both contain 2s; "
    "4^0=1, 4^1=11_3, 4^4=100111_3 quiet.")

# ---------------- Theorem 1' (proved slice): m = 2 mod 3 => first2 = 1 ------------
sl = [m for m in range(5, 2001) if m % 3 == 2]
assert all(first2A[m] == 1 for m in sl)
log(f"[T1'] PROVED SLICE: all {len(sl)} m = 2 (mod 3) in [5,2000] have first2(4^m) = 1 "
    f"(16u^3 = 7 mod 9). This third of the wall is THEOREM, not evidence.")

# ---------------- statistics ----------------
vals = [p for _, p in wall]
n = len(vals)
srt = sorted(vals)
mean = Fraction(sum(vals), n)
med = srt[n // 2]
hist = Counter(vals)
log("")
log("[S] DISTRIBUTION OF first2(4^m), m in [5,2000] (n=1996):")
log(f"[S]   min = {min(vals)}   max = {max(vals)}   mean = {mean} = {float(mean):.6f}   median = {med}")
log("[S]   p : count : exact-law expectation n*2^(p-1)/3^p")
for p in range(1, max(vals) + 2):
    exp = Fraction(n * 2 ** (p - 1), 3 ** p)
    if p in hist or exp > Fraction(1, 50):
        log(f"[S]   {p:3d} : {hist.get(p,0):5d} : {float(exp):9.2f}")
# tail comparison
log("[S]   tail  L : #{first2 >= L} : exact-law expectation n*(2/3)^(L-1)")
for L in range(1, 32):
    obs = sum(1 for p in vals if p >= L)
    exp = Fraction(n * 2 ** (L - 1), 3 ** (L - 1))
    if obs or exp > Fraction(1, 20):
        log(f"[S]   {L:3d} : {obs:5d} : {float(exp):10.3f}")

top = sorted(wall, key=lambda t: (-t[1], t[0]))[:25]
log("[S] TOP-25 quietest powers (largest first2) — the closest calls:")
for m, p in top:
    log(f"[S]   m={m:5d}  first2(4^m) = {p:3d}   m mod 3 = {m % 3}")
obs_max = max(vals)
# expected max under the exact per-period law: n*(2/3)^(L-1) ~ 1
Lst = 1
while Fraction(n * 2 ** Lst, 3 ** Lst) > 1:
    Lst += 1
log(f"[S] observed max = {obs_max}; exact-law expected max = 1 + log_(3/2)(n) with n=1996: "
    f"smallest L with n*(2/3)^(L-1)<1 is L={Lst+1}; "
    f"P(single m has first2>={obs_max}) = (2/3)^{obs_max-1} = "
    f"{float(Fraction(2**(obs_max-1), 3**(obs_max-1))):.3e}")
log("[S] VERDICT (task 2): observed max is compared against the EXACT per-period law "
    "P(first2>=L) = (2/3)^(L-1) (digit 0 forced = 1); see PREFIX LAW below.")

# ---------------- PREFIX LAW: exact per-period equidistribution ----------------
log("")
log("[PL] PREFIX LAW: #{v in [0,3^(t-1)) : 4^v quiet mod 3^t} = 2^(t-1). Direct enumeration:")
t0 = time.time()
for t in range(2, 17):
    M = 3 ** t
    P = 3 ** (t - 1)
    Q = set(gen_quiet_units(t))          # all quiet residues = 1 mod 3, mod 3^t
    X = 1
    cnt = 0
    for v in range(P):
        if X in Q:
            cnt += 1
        X = X * 4 % M
    assert cnt == 2 ** (t - 1), t
    log(f"[PL]   t={t:2d}: count = {cnt:8d} = 2^{t-1} = {2**(t-1):8d}  OK")
log(f"[PL] verified t=2..16 by direct enumeration ({time.time()-t0:.1f}s).")
# second method: bijection {4^v} = {x = 1 mod 3} mod 3^t
for t in range(2, 11):
    M = 3 ** t
    S = set()
    X = 1
    for v in range(3 ** (t - 1)):
        S.add(X)
        X = X * 4 % M
    assert S == set(range(1, M, 3)), t
log("[PL2] second method: {4^v mod 3^t : v < 3^(t-1)} == {x < 3^t : x = 1 mod 3} "
    "verified t=2..10 (the bijection behind the law).")
# order receipt
for t in range(3, 15):
    assert pow(4, 3 ** (t - 1), 3 ** t) == 1 and pow(4, 3 ** (t - 2), 3 ** t) != 1
assert pow(4, 3, 9) == 1 and pow(4, 1, 9) != 1
log("[PL3] ord(4) mod 3^t = 3^(t-1) spot-verified t=2..14 (LTE receipt).")

# ---------------- exact periodic prediction of window tail counts (L<=8) ----------
log("")
log("[EX] window tail counts vs EXACT periodic prediction (period 3^(L-1)):")
for L in range(1, 11):
    P = 3 ** (L - 1)
    rs = [r for r in range(P) if quiet_prefix_pow4(r, L)]   # 4^r quiet mod 3^L
    assert len(rs) == 2 ** (L - 1)
    pred = sum(1 for m in range(5, 2001) if m % P in set(rs))
    obs = sum(1 for p in vals if p >= L)
    assert pred == obs, (L, pred, obs)
    log(f"[EX]   L={L}: observed count (first2 >= L) = {obs:5d}; exact periodic prediction = {pred:5d}; "
        f"law-of-large-numbers value n*(2/3)^{L-1} = {float(Fraction(n*2**(L-1), 3**(L-1))):8.2f}")
log("[EX] exact match for L=1..10 (census consistent with 3^(L-1)-periodicity; "
    "L=9,10 have periods 6561, 19683 > window 1996, so this pins down WHICH partial-period "
    "residues the window catches: deterministic, no anomaly).")

# ---------------- faces: m = 0, 1 mod 3 (the primitive faces) ----------------
log("")
for r in (0, 1):
    sub = [p for m, p in wall if m % 3 == r]
    log(f"[F] face m = {r} (mod 3), {len(sub)} values: min={min(sub)} max={max(sub)} "
        f"mean={float(Fraction(sum(sub), len(sub))):.4f}; all have a 2: {all(p is not None for p in sub)}")
log("[F] Both primitive faces (m=3v and m=3v+1 up to 1999) are non-quiet: the direct "
    "primitive exclusion holds for every v in [2,666] except the ladder exception v=4.")
log("")
log("TASK 1+2 COMPLETE. All asserts passed.")
