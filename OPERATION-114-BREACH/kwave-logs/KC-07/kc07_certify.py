# KC-07 certification: second methods, receipts, ladder, boundary sweeps, lemmas.
import json, random, sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KC-07")
from kc07_lib import *

t0 = time.time()
rows = json.load(open("/home/z/breach-reports/K-work/KC-07/kc07_rows.json"))
print(f"loaded {len(rows)} master rows", flush=True)

# ---------- METHOD B on ALL rows (independent per-digit modular recomputation) ----------
mis = 0
for r in rows:
    n = r["n"]; n3 = n**3
    L3, L4 = r["span_n3"], r["span_4n3"]
    dB0 = digitsB_cube(n, L3, face4=False)
    dB1 = digitsB_cube(n, L4, face4=True)
    qB0 = all(d <= 1 for d in dB0)
    qB1 = all(d <= 1 for d in dB1)
    if qB0 != r["F0"] or qB1 != r["F1"]:
        mis += 1
        print("MISMATCH", r["lab"], r["shifts"], n, qB0, r["F0"], qB1, r["F1"])
print(f"METHOD B (per-digit modular cube) on ALL {len(rows)} rows, both faces: mismatches = {mis}")
assert mis == 0
# quietness of n itself, second method
misq = sum(1 for r in rows if all(d <= 1 for d in digitsB_plain(r["n"], r["span_n3"] if False else span(r["n"]))) != r["quiet_n"])
print(f"quiet(n) second method (per-position mod): mismatches = {misq}"); assert misq == 0
# pow2 second method already inline in master (bitand vs divide); re-assert here
assert all(is_pow2_divide(r["n"]) == r["pow2"] for r in rows)
print("pow2 bitand vs full-division: 2184/2184 agree")

# ---------- 50 seeded random entries: full receipts ----------
rng = random.Random(20070717)
sample = rng.sample(rows, 50)
print("\n===== 50 SEEDED RANDOM CERTIFIED ENTRIES (both methods, full agreement) =====")
ok50 = 0
for r in sample:
    n = r["n"]; n3 = n**3
    dA0, dA1 = digitsA(n3), digitsA(4*n3)
    assert reconstruct(dA0) == n3 and reconstruct(dA1) == 4*n3
    dB0 = digitsB_cube(n, len(dA0), False)
    dB1 = digitsB_cube(n, len(dA1), True)
    assert dA0 == dB0 and dA1 == dB1, ("digit-list mismatch", r)
    F0 = all(d <= 1 for d in dA0); F1 = all(d <= 1 for d in dA1)
    assert F0 == r["F0"] and F1 == r["F1"]
    assert is_pow2_divide(n) == r["pow2"] == is_pow2_bitand(n)
    ok50 += 1
print(f"50/50 random entries: method A digit-lists == method B digit-lists (every digit), "
      f"reconstruction == n^3 / 4n^3, F0/F1/pow2/quiet all agree. ok={ok50}")
for r in sample[:10]:
    print(f"  receipt: {r['lab']}({r['shifts']}) n={r['n']} F0={int(r['F0'])} F1={int(r['F1'])} pow2={int(r['pow2'])} quiet_n={int(r['quiet_n'])}")

# ---------- 4^m ladder, m <= 60, two methods ----------
lad = []
for m in range(0, 61):
    X = 4**m
    dA = digitsA(X)
    assert reconstruct(dA) == X
    dB = digitsB_plain(X, len(dA))
    assert dA == dB
    lad.append((m, all(d <= 1 for d in dA)))
quiet_ms = [m for m, q in lad if q]
print(f"\n4^m quiet for m in {quiet_ms} (m<=60, method A==method B per-digit, {len(lad)} values checked)")
assert quiet_ms == [0, 1, 4]

# receipts against banked brief strings
def tstr(X):
    return "".join(str(d) for d in reversed(digitsA(X)))
assert tstr(4**0) == "1" and tstr(4**1) == "11" and tstr(4**4) == "100111"
assert tstr(4**3) == "2101", tstr(4**3)
assert tstr(4**12) == "1011120101000101", tstr(4**12)
assert tstr(4**13) == "11200021111001111", tstr(4**13)
print("banked ternary strings reproduced: 4^0=1, 4^1=11, 4^3=2101, 4^4=100111, 4^12, 4^13 (exact match)")

# ---------- ODD-2 numerical check ----------
odd2 = all((2**(2*u+1) % 9) in (2, 5, 8) for u in range(0, 3001))
print(f"ODD-2: 2^(2u+1) mod 9 in {{2,5,8}} for u<=3000: {odd2}")
assert odd2
assert all(2 % 9 in (2,5,8) for _ in [0]) and tstr(5) == "12" and tstr(8) == "22" and tstr(2) == "2"
print("  2=2_3, 5=12_3, 8=22_3: each has a digit 2 in the last two trits -> not quiet")

# ---------- elementary lemma: 3^j+1 is a power of 2 iff j in {0,1} ----------
bad = [j for j in range(0, 65) if is_pow2_divide(3**j + 1) != (j in (0, 1))]
print(f"lemma: 3^j+1 pow2 iff j in {{0,1}}, j<=64: violations = {bad}")
assert not bad
# and repunit lemma
badr = [t for t in range(1, 41) if is_pow2_divide((3**t - 1)//2) != (t in (1, 2))]
print(f"lemma: (3^t-1)/2 pow2 iff t in {{1,2}}, t<=40: violations = {badr}")
assert not badr
# pow2 cores among the 39
cores = core_list()
pc = [(l, c) for (l, c, f) in cores if is_pow2_divide(c)]
print(f"pow2 values among the 39 charter cores: {pc}")
assert pc == [("R1", 1), ("R2", 4), ("T2", 2)]

# ---------- KA-05 census lists: pow2 scan (global, beyond charter) ----------
for fn in ("/home/z/breach-reports/K-work/KA-05/unit_cores.txt",
           "/home/z/breach-reports/K-work/KA-05/members.txt"):
    vals = [int(x) for x in open(fn).read().split()]
    p2 = sorted(set(v for v in vals if is_pow2_divide(v)))
    print(f"{fn.split('/')[-1]}: {len(vals)} values; pow2 values found = {p2}")

# ---------- boundary sweeps for the 4 non-quiet cores ----------
print("\n===== boundary receipts (single-shift j-sweeps, non-quiet cores) =====")
BND = [("C562", 562, 19, "F0"), ("C7489", 7489, 26, "F0"), ("C61933", 61933, 32, "F0"),
       ("C871", 871070230939, 78, "F1")]
for lab, c, T, face in BND:
    n_col = 0
    line = []
    for j in range(1, T + 2):
        n = c * (3**j + 1)
        if face == "F0":
            memb = quietA(n**3); c2 = count2(n**3); f2 = first2(n**3)
        else:
            memb = quietA(4 * n**3); c2 = count2(4 * n**3); f2 = first2(4 * n**3)
        if memb: n_col += 1
        if j == T - 1:
            print(f"  {lab}: j=T-1={j}: n=c*(3^{j}+1)={n}: member={memb} #2s={c2} first2@col={f2} (law: exactly one 2 at col 3(T-1)={3*(T-1)})")
            assert (not memb) and c2 == 1 and f2 == 3 * (T - 1)
        if j == T:
            print(f"  {lab}: j=T={j}: member={memb} (clean starts)")
            assert memb
        if j <= 5:
            assert not memb, (lab, j)
        line.append(int(memb))
    # all j<T dead, all j>=T alive
    assert all(v == 0 for v in line[:T-1]) and all(v == 1 for v in line[T-1:])
    print(f"  {lab} face {face}: T={T}: dead for all j in [1,{T-1}], alive for j in [{T},{T+1}]  ({n_col} of {T+1} alive)")
# 562 clean descendants receipt (brief)
assert quietA(653190945016**3) and not quietA(653190945016) and v2(653190945016) == 3
assert quietA(1959572833924**3) and not quietA(1959572833924)
assert 562 * (3**19 + 1) == 653190945016 and 562 * (3**20 + 1) == 1959572833924
print("562 clean descendants reproduced: 562*(3^19+1)=653190945016 (F0, non-quiet, v2=3), 562*(3^20+1)=1959572833924 (F0, non-quiet)")

# ---------- >=4-shift all-ones products (beyond the 3-shift table) ----------
print("\n===== >=4-shift power-of-2 products, direct check (c in {1,2,4}, all shifts j=1) =====")
for c in (1, 2, 4):
    for k in range(0, 9):
        n = c * 4**k
        f0, f1 = quietA(n**3), quietA(4 * n**3)
        if f0 or f1 or k <= 3:
            print(f"  c={c} k={k}: n={n}=2^{v2(n)}: F0={int(f0)} F1={int(f1)} quiet_n={int(quietA(n))}")
# doubling identity receipts (KA-06)
assert (3**4 - 1)//2 * (3**4 + 1) == (3**8 - 1)//2 == 3280
assert (3**3 - 1)//2 * (3**3 + 1) == (3**6 - 1)//2 == 364
print("doubling identity r_t*(3^t+1)=r_2t receipts: r_4: 40*82=3280=r_8, r_3: 13*28=364=r_6")

# ---------- final verdict re-derivation from rows ----------
pow2F = sorted(set(r["n"] for r in rows if r["pow2"] and (r["F0"] or r["F1"])))
nonquiet_pow2F = [r for r in rows if r["pow2"] and (r["F0"] or r["F1"]) and not r["quiet_n"]]
print(f"\nFINAL: pow2 F-members (all 39 cores, <=3 shifts, j<=5) = {pow2F}; non-quiet among them = {len(nonquiet_pow2F)}")
assert pow2F == [1, 4] and not nonquiet_pow2F
fals = [(r["lab"], r["shifts"], r["n"], r["F0"], r["F1"]) for r in rows if r["falsF0"] or r["falsF1"]]
print(f"falsifier rows (F-member & non-quiet n) = {len(fals)}: {fals}")
assert len(fals) == 4 and all(r["k"] == 0 for r in rows if r["falsF0"] or r["falsF1"])
print(f"\nALL CERTIFICATIONS PASSED. total {time.time()-t0:.1f}s")
