#!/usr/bin/env python3
# P09 — WAVE P QUICK SEAT (A14's compact close-out): I13 packet-genealogy receipts on FRESH ground.
#  (R1) mod-27 kill set {2,5,6,7,8}: every m ≡ these (mod 27) with m ≥ 5 FIRES within rows 0..2
#       (a ternary digit of 4^m equal to 2 at some row r ∈ {0,1,2}); plus the sharp period-9 law
#       (fires ⟺ m%9 ∈ {2,5,6,7,8}; full kill set mod 27 = 15 residues; ord(4) mod 27 = 9).
#       Fresh: 100k fresh kill-residue m (m ≤ 10^18, stratified) + 100k fresh compat m (rows 0..2
#       clean) + exhaustive exact-big-int anchor m = 5..276.
#  (R2) descent child = m − r·3^s < m on 10^5 FRESH m ∈ [10^6, 10^12] (every prior chain seat
#       stopped at 5·10^5): I27 genealogy classifier chains; EVERY edge verified: m = 3^s·u,
#       3∤u, r = u%3, u = 3n+r, m' = 3^(s+1)·n < m STRICT, 3|m', 3 ≤ m', m' ∉ {0,1,2,4,5},
#       v3(m') ≥ s+1; heads (s≥1, u%9 ∈ {4,7}) have r = 1; every chain terminates at a banked
#       kill, kill ROW of 4^m verified modularly at every terminal; deep first-2 sub-batch.
#  (R3) pure scales S ≤ 15: 4^(3^S) first 2 at EXACTLY row S+2; 4^(2·3^S) at EXACTLY row S+1;
#       two independent paths (modular pow vs exact 2^(2·3^S) bit-shift + reduce); exact big-int
#       lteCoeff S ≡ 7 (mod 9); second pin row S+5 (u_S ≡ 178 mod 243, S ≥ 4); cube-lift recursion.
# Fresh RNG seed 2027009 (no prior seat uses it). Exact big-int + modular, no floats.
import sys, random
from collections import Counter

SEED = 2027009
LO, HI = 10**6, 10**12           # fresh chain ground
KILL9, COMPAT9 = (2, 5, 6, 7, 8), (0, 1, 3, 4)
OK = True
def chk(cond, msg):
    global OK
    if not cond:
        OK = False
        print("FAIL:", msg)

def v3(n):
    s = 0
    while n and n % 3 == 0:
        n //= 3; s += 1
    return s

def d3(x, r):
    return (x // 3**r) % 3

# ============================ R1: the mod-27 kill set ============================
chk(pow(4, 9, 27) == 1 and all(pow(4, k, 27) != 1 for k in range(1, 9)),
    "R1 ord(4) mod 27 = 9 exactly")
fire27 = {a: (2 in [d3(pow(4, a, 27), r) for r in range(3)]) for a in range(27)}
kill27 = sorted(a for a in range(27) if fire27[a])
chk(kill27 == sorted(a for a in range(27) if a % 9 in KILL9),
    "R1 sharp law: fires in rows 0..2 ⟺ m%9 ∈ {2,5,6,7,8}")
chk(len(kill27) == 15, "R1 kill set mod 27 = 15 residues (5/9 of all m)")
chk({a: pow(4, a, 27) for a in KILL9} == {2: 16, 5: 25, 6: 19, 7: 22, 8: 7},
    "R1 kill values 4^m mod 27 = {16,25,19,22,7}")
chk({a: pow(4, a, 27) for a in COMPAT9} == {0: 1, 1: 4, 3: 10, 4: 13},
    "R1 compat values {1,4,10,13}")
chk(all(not fire27[a] for a in range(27) if a % 9 in COMPAT9), "R1 compat rows 0..2 clean")
chk(set(KILL9) <= set(kill27), "R1 literal claim: {2,5,6,7,8} (mod 27) ⊆ kill set")
print("R1a ord(4) mod 27 = 9; kill mod-9 = {2,5,6,7,8} -> 4^m%27 = 121,221,201,211,021 (rows 0..2);")
print("    compat {0,1,3,4} -> 001,011,101,111 all clean; SHARP: full kill set mod 27 =",
      kill27, "(15 residues)")
# exhaustive exact-big-int anchor, m = 5..276 (10 periods mod 27): exact 4^m vs modular path
anch = 0
for m in range(5, 277):
    x = 4 ** m                                   # exact integer
    de = [d3(x, r) for r in range(3)]
    dm = [d3(pow(4, m, 27), r) for r in range(3)]
    chk(de == dm, f"R1 anchor paths m={m}")
    chk((2 in de) == (m % 27 in set(kill27)) == (m % 9 in KILL9), f"R1 anchor law m={m}")
    anch += 1
print(f"R1b exhaustive anchor m = 5..276: exact big-int 4^m digits == modular path, law holds: "
      f"{anch}/{anch}")
# fresh stratified kill-residue m (20k per residue, m <= 10^18, m >= 5): two paths, must fire
rng = random.Random(SEED)
bad = 0; rowc = Counter(); nfresh = 0
for a in KILL9:
    kmax = (10**18 - a) // 27
    for _ in range(20000):
        m = a + 27 * rng.randrange(kmax + 1)
        if m < 5:
            m += 27
        nfresh += 1
        v1 = pow(4, m, 27)                # path 1: direct modular exponentiation
        v2 = pow(4, m % 9, 27)            # path 2: period-9 reduction (ord verified above)
        if v1 != v2 or 2 not in [d3(v1, r) for r in range(3)]:
            bad += 1; continue
        rowc[(a, next(r for r in range(3) if d3(v1, r) == 2))] += 1
chk(bad == 0, f"R1 fresh kill-residue m: {bad} bad of {nfresh}")
print(f"R1c fresh kill-residue m: {nfresh} (5 residues x 20000, m ≤ 10^18, m ≥ 5), two paths: "
      f"ALL FIRE in rows 0..2; first-2 row census {{(m%27, row): count}} = {dict(sorted(rowc.items()))}")
# fresh compat m (m%9 ∈ {0,1,3,4}): rows 0..2 must be clean (that is ALL the audit claims)
badc = 0
for _ in range(100000):
    c = COMPAT9[rng.randrange(4)]
    m = 9 * rng.randrange(LO // 9, HI // 9) + c
    if 2 in [d3(pow(4, m, 27), r) for r in range(3)]:
        badc += 1
chk(badc == 0, f"R1 fresh compat m: {badc} bad")
print("R1d fresh compat m (m%9 ∈ {0,1,3,4}): 100000 samples, rows 0..2 clean: ALL")
print("    NOTE: row 0 never fires (4^m ≡ 1 mod 3) — the kills live at rows 1,2; the kill set is")
print("    {2,5,6,7,8} (5 residues), NOT I13's receipt-line {2,5,7,8} — A14's hygiene fix confirmed.")

# ================= R2: descent child m' = m − r·3^s < m on 10^5 fresh m =================
def verdict(m):
    """I27 genealogy classifier (faithful to i27_verify.py/a22_verify.py)."""
    if m % 9 in KILL9:        return ('KILL', 'mod27', None)
    if m in (0, 1, 4):        return ('PAID', m, None)
    s = v3(m); u = m // 3**s
    if u == 1:                return ('KILL', 'pure_scale_1', s + 2)
    if u == 2:                return ('KILL', 'pure_scale_2', s + 1)
    if s >= 1 and u % 9 == 1: return ('KILL', 'tower_axis_L1', s + 2)
    if s >= 1 and u % 9 == 5: return ('KILL', 'omega_L2', s + 2)
    r = 1 if u % 3 == 1 else 2
    return ('DESCENT', m - r * 3**s, r, s)

def killrow_ok(m, cls):
    """the class's claimed kill row of the sheet 4^m (modular, exact)."""
    s = v3(m)
    if cls == 'mod27':
        return 2 in [d3(pow(4, m, 27), r) for r in range(3)]
    if cls == 'pure_scale_1':
        x = pow(4, m, 3**(s + 3))
        return d3(x, s + 2) == 2 and all(d3(x, i) <= 1 for i in range(s + 2))
    if cls == 'pure_scale_2':
        x = pow(4, m, 3**(s + 2))
        return d3(x, s + 1) == 2 and all(d3(x, i) <= 1 for i in range(s + 1))
    return d3(pow(4, m, 3**(s + 3)), s + 2) == 2     # tower_axis_L1 / omega_L2: 2 at row s+2

def first2(m, W):
    x = pow(4, m, 3**W)
    for r in range(W):
        if d3(x, r) == 2:
            return r
    return None

NF = 100000
edges = 0; edge_bad = 0; head_bad = 0
edge_c = Counter(); term = Counter(); lenhist = Counter()
maxlen, argmax = 0, None
deep = Counter(); deep_n = 0
for i in range(NF):
    m0 = rng.randrange(LO, HI)
    m, L = m0, 0
    while True:
        L += 1
        v = verdict(m)
        if v[0] == 'KILL':
            chk(killrow_ok(m, v[1]), f"R2 kill row at terminal m={m} class={v[1]}")
            term[v[1]] += 1; lenhist[L] += 1
            if L > maxlen:
                maxlen, argmax = L, m0
            if i % 20 == 0:                     # deep sub-batch: literal first-2 of terminal sheet
                s = v3(m); p = first2(m, min(s + 10, 60))
                deep_n += 1
                if v[1] == 'mod27':
                    chk(p is not None and p <= 2, f"R2 deep mod27 m={m} p={p}")
                elif v[1] == 'pure_scale_1':
                    chk(p == s + 2, f"R2 deep ps1 m={m} p={p} s={s}")
                elif v[1] == 'pure_scale_2':
                    chk(p == s + 1, f"R2 deep ps2 m={m} p={p} s={s}")
                else:
                    chk(p is not None and p <= s + 2, f"R2 deep {v[1]} m={m} p={p} s={s}")
                deep[(v[1], p if p is None else ('<=2' if p <= 2 else 'first2=' + str(p)))] += 1
            break
        if v[0] == 'PAID':
            OK = False; print(f"FAIL R2: chain from {m0} hit PAID {m}"); break
        _, m2, r, s = v
        u = m // 3**s
        n = (u - r) // 3
        good = (m == 3**s * u and v3(m) == s and u % 3 != 0 and r == u % 3 and r in (1, 2)
                and u == 3 * n + r and n >= 1
                and m2 == m - r * 3**s == 3**(s + 1) * n
                and m2 < m and m2 % 3 == 0 and 3 <= m2 and m2 not in (0, 1, 2, 4, 5)
                and v3(m2) >= s + 1)
        if not good:
            edge_bad += 1; chk(False, f"R2 edge structure m={m} -> m'={m2}")
        if s >= 1 and u % 9 in (4, 7) and r != 1:
            head_bad += 1; chk(False, f"R2 head r=1 m={m}")
        edge_c[('s0' if s == 0 else 'head' if u % 9 in (4, 7) else 'ext', r)] += 1
        m = m2; edges += 1
        if L > 200:
            OK = False; print(f"FAIL R2: runaway chain from {m0}"); break
chk(edge_bad == 0 and head_bad == 0, "R2 edge/head totals")
print(f"R2a 100000 fresh m ∈ [10^6, 10^12] (seed {SEED}): every chain terminates at a banked kill;")
print(f"    total descent edges = {edges}, structure m' = m − r·3^s = 3^(s+1)·n < m STRICT, "
      f"3|m', 3 ≤ m', ∉ {{0,1,2,4,5}}, v3(m') ≥ s+1: BAD = {edge_bad}; "
      f"I13 heads (s≥1, u%9 ∈ {{4,7}}) all r=1: BAD = {head_bad}")
print(f"    edge census (class, r): {dict(sorted(edge_c.items()))}  [s0 = root descent m ≡ 1,4 mod 9]")
print(f"R2b terminals: {dict(sorted(term.items()))}; max chain length {maxlen} (at m = {argmax}); "
      f"length hist {dict(sorted(lenhist.items()))}")
print(f"R2c kill ROW of 4^m verified modularly at ALL {sum(term.values())} terminals; "
      f"deep first-2 sub-batch ({deep_n} terminals): {dict(sorted(deep.items(), key=str))}")

# ================= R3: pure-scale firing rows, S ≤ 15 (two paths) =================
SMAX = 15
def u_mod(S, c):
    """u_S = lteCoeff S = (4^(3^S)−1)/3^(S+1), mod 3^c (modular path)."""
    r = pow(4, 3**S, 3**(S + 1 + c))
    return ((r - 1) // 3**(S + 1)) % 3**c

print("R3a firing rows, two independent paths (modular pow vs exact 2^(2·3^S) bit-shift + reduce):")
for S in range(0, SMAX + 1):
    KA = 3**(S + 8)
    xa = pow(4, 3**S, KA)                    # path A: modular exponentiation
    xb = (1 << (2 * 3**S)) % KA              # path B: exact power of two, reduced
    chk(xa == xb, f"R3 paths cube S={S}")
    ya = pow(4, 2 * 3**S, 3**(S + 3))
    yb = (1 << (4 * 3**S)) % 3**(S + 3)
    chk(ya == yb, f"R3 paths square S={S}")
    dc = [d3(xa, r) for r in range(S + 8)]
    ds = [d3(ya, r) for r in range(S + 3)]
    # square sheet: S = 0..15: rows 0..S clean (row0=1, rows1..S=0), FIRST 2 at exactly S+1
    chk(ds[0] == 1 and all(t == 0 for t in ds[1:S + 1]) and ds[S + 1] == 2
        and all(t <= 1 for t in ds[:S + 1]), f"R3 square first2 = S+1, S={S}")
    if S >= 1:
        # cube sheet: row0=1, rows1..S=0, row S+1 = 1, FIRST 2 at exactly S+2
        chk(dc[0] == 1 and all(t == 0 for t in dc[1:S + 1]) and dc[S + 1] == 1 and dc[S + 2] == 2
            and all(t <= 1 for t in dc[:S + 2]), f"R3 cube first2 = S+2, S={S}")
        full = 1 << (2 * 3**S)                # exact 4^(3^S)
        uS, rem = divmod(full - 1, 3**(S + 1))
        chk(rem == 0 and uS % 9 == 7, f"R3 exact lteCoeff S={S} ≡ 7 mod 9")
        chk(u_mod(S, 7) == uS % 3**7, f"R3 lteCoeff paths S={S}")
        if S >= 4:                            # second pinned 2 (u_S ≡ 178 mod 243 → rows S+1..S+5)
            chk(uS % 243 == 178 and dc[S + 3] == 1 and dc[S + 4] == 0 and dc[S + 5] == 2,
                f"R3 second pin S={S}")
        print(f"    S={S:2d}: cube first2 = row S+2 = {S+2:2d} ✓, square first2 = row S+1 = {S+1:2d} ✓, "
              f"lteCoeff S ≡ 7 (mod 9) ✓ (exact big-int; 4^(3^{S}) = 2^{2*3**S})")
    else:
        chk(dc[0] == 1 and dc[1] == 1 and all(t == 0 for t in dc[2:8]),
            "R3 S=0 cube 4^1 = 11_3 — the lone CLEAN pure scale (m = 1, a paid shadow)")
        print(f"    S= 0: cube 4^1 = 11_3 CLEAN (m = 1 — the only clean pure scale); "
              f"square 4^2 = 121_3 first2 = row 1 = S+1 ✓ (fires even at S = 0)")
# cube-lift recursion (the base lemma's induction engine), S = 1..14, mod 3^8
for S in range(1, SMAX):
    a, b = u_mod(S, 8), u_mod(S + 1, 8)
    rhs = (a + 3**(S + 1) * a * a + 3**(2 * S + 1) * a * a * a) % 3**8
    chk(b == rhs, f"R3 cube-lift recursion S={S}")
print("R3b cube-lift recursion u_{S+1} = u_S + 3^(S+1)u_S² + 3^(2S+1)u_S³ verified (mod 3^8, S = 1..14);")
print("    second pinned 2 at row S+5 for S = 4..15 (u_S ≡ 178 mod 243, exact big-int): OK")

print("\nP09 ALL CHECKS PASSED" if OK else "\nP09 SOME CHECKS FAILED")
sys.exit(0 if OK else 1)
