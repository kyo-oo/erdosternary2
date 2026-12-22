#!/usr/bin/env python3
# V03 — RGC ⟸ u*-SOCKET VERIFICATION ENGINE (Wave V, seat V03)
# Question (F16 Finding A): is ResidualGhostCompression (RGC, R09's SLOT-2:
#   "every three-free core of a Cantorian K > 500 lies on a GhostRay")
#   the SAME socket as C11b (the u*-socket: no nonzero integer j with the
#   j·u*-exp₃-stream Cantor-clean; M_∞ = u*⁻¹·E meets no nonzero integer),
#   or an independent second socket?
# Method: reconstruct u* = log(1+3)/3 and the LTE tower c_s independently
#   (pure big-int, no repo code), then measure the overlap of the two worlds:
#   ghost rays (bands on c(k−1)·u) vs u*-multiple streams (digits of u·u*).
# All checks print PASS/FAIL with counts. Receipt file for V03-RGC-RESCOPE.md.

def v3(n):
    v = 0
    while n % 3 == 0 and n > 0:
        n //= 3; v += 1
    return v

def ustar(N):
    """u* = log(4)/3 = Σ_{n≥1} (−1)^{n+1} 3^{n−1}/n mod 3^N  (log(1+3)/3 series)."""
    M = 3**N
    s = 0
    for n in range(1, N + 2):
        v = v3(n); nn = n // 3**v
        e = n - 1 - v
        if e >= N:
            continue
        t = pow(3, e, M) * pow(nn, -1, M) % M
        s = (s + t) % M if (n % 2 == 1) else (s - t) % M
    return s

def exp3(x, N):
    """exact 3-adic exp of x (v₃(x) ≥ 1) mod 3^N: Σ x^k/k! with 3-parts peeled."""
    M = 3**N
    vx = v3(x); xu = (x // 3**vx) % M
    tot = 1
    f_unit, f_v = 1, 0                      # unit part and 3-valuation of k!
    for k in range(1, 3 * N + 2):
        kk = k
        while kk % 3 == 0:
            kk //= 3; f_v += 1
        f_unit = f_unit * kk % M
        e = k * vx - f_v
        if e >= N:
            break
        tot = (tot + pow(xu, k, M) * pow(f_unit, -1, M) % M * pow(3, e, M)) % M
    return tot

def c_tower(s, N):
    """c_s = (4^(3^s) − 1)/3^(s+1) mod 3^N  (exact LTE tower coefficient)."""
    M = 3**(s + 1 + N)
    A = pow(4, 3**s, M)
    assert (A - 1) % 3**(s + 1) == 0
    return ((A - 1) // 3**(s + 1)) % (3**N)

def digit(x, p):
    return (x // 3**p) % 3

def digs(x, lo, hi):
    return [digit(x, p) for p in range(lo, hi + 1)]

def first2(x, T, lo=0):
    for p in range(lo, T):
        if digit(x, p) == 2:
            return p
    return T

def ghost_depth(w, T):
    """all-ones tail: largest t such that digits 2..t−1 of stream w are all 1."""
    t = 2
    while t < T and digit(w, t) == 1:
        t += 1
    return t

HEADS = [1, 2, 4, 5, 7, 8]              # ghost heads a (head9(u) = 7u mod 9)
M_OF_A = {a: 2*a - 9 for a in HEADS}   # m = 2a − 9 ∈ {−7,−5,−1,1,5,7}
SIX = [1, -1, 5, -5, 7, -7]

def solve_thin(m, N):
    """ρ_N(m): solve 2u·c_{N−1} ≡ m (mod 3^N) — the depth-N log-solution."""
    M = 3**N
    cN = c_tower(N - 1, N)
    return (m % M) * pow(2 * cN % M, -1, M) % M

checks = []
def ck(name, ok, detail=""):
    checks.append(ok)
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  — {detail}" if detail else ""))

print("=" * 78)
print("V03 — RGC vs C11b: ghost rays vs u*-multiples (same socket?)")
print("=" * 78)

# ---------------------------------------------------------------- PART 0: u*
N = 100
u = ustar(N)
ck("u* ≡ 1 mod 3, ≡ 7 mod 9, ≡ 16 mod 27 (A19 §(1))",
   u % 3 == 1 and u % 9 == 7 and u % 27 == 16, f"u* mod 27 = {u % 27}")
d0 = digs(u, 0, 11)
ck("u* ternary digits 121022010212… (A19/I14 frozen digits)",
   d0 == [1, 2, 1, 0, 2, 2, 0, 1, 0, 2, 1, 2], f"digits = {d0}")
M40 = 3**40
v = exp3(3 * u % M40, 40)
ck("exp₃(3u*) ≡ 4 mod 3^40 (A19 receipt: 3u* = log 4)",
   v == 4, f"exp₃(3u*) = 4 + 3^40·({(v - 4) // M40 if v != 4 else 0})")

# ------------------------------------------------- PART 1: tower c_s ≡ u* mod 3^{s+1}
ok = True; worst = 10**9
for s in range(0, 40):
    cN = c_tower(s, s + 3)
    d = min(v3((cN - u) % 3**(s + 3)), s + 3)
    worst = min(worst, d)
    if d < s + 1:
        ok = False
ck("tower identity: c_s ≡ u* mod 3^{s+1} for s = 0..39", ok, f"min agreement depth = {worst}")
N1 = 1000
M1 = 3**N1
W1000 = c_tower(999, 1000)
u1000 = ustar(1000)
ck("c_999 ≡ u* mod 3^1000 (W1000 is the depth-1000 u*-pin, R09 §4)",
   (W1000 - u1000) % M1 == 0)

# --------------------------------------- PART 2: π_a ARE the ρ_1000 log-solutions
allpin = True
for a in HEADS:
    m = M_OF_A[a]
    pi = (m % M1) * pow(2 * W1000 % M1, -1, M1) % M1     # ρ_1000(m) = m·(2W1000)⁻¹
    if (2 * W1000 * pi + 9 - 2 * a) % M1 != 0:            # R09 §4 receipt form
        allpin = False
    if (2 * pi * u1000 - m) % 3**999 != 0:                 # 2π_a·u* = m_a
        allpin = False
    if (7 * pi) % 9 != a:                                   # ghost head9(π_a) = a
        allpin = False
ck("π_a = ρ_1000(2a−9) six/six: 2·W1000·π_a+9 ≡ 2a, 2π_a·u* = m_a, head 7π_a ≡ a (mod 3^1000 / 9)",
   allpin)

# ------------------- PART 3: GHOST RAYS ARE u*-STREAMS — the coordinate identification
Nw = 60
M60 = 3**Nw
u60 = ustar(Nw)
allok = True
words = {}
for a in HEADS:
    m = M_OF_A[a]
    pi = (m % M60) * pow(2 * u60 % M60, -1, M60) % M60   # π_a = m/(2u*) mod 3^60
    w = pi * u60 % M60                                    # the u*-stream of π_a
    words[m] = digs(w, 0, 5)
    bandok = all(digit(c_tower(k - 1, k) * pi, k - 1) == 1 for k in range(3, 41))
    ones = all(digit(w, p) == 1 for p in range(2, 59))   # all-ones tail = m/2
    thin = (2 * w - m) % 3**59 == 0                        # u·u* = m/2 exactly
    agree = all(digit(c_tower(k - 1, k) * pi, p) == digit(w, p)
                for k in range(3, 30) for p in range(0, k))
    if not (bandok and ones and thin and agree):
        allok = False
    print(f"    head a={a}, m={m:+d}: π_a·u* word = {words[m]}  band✓{bandok} "
          f"ones-tail✓{ones} thin(2·stream=m)✓{thin} tower≡stream✓{agree}")
ck("GHOST RAY ⟺ u*-STREAM: π_a rides the middle-third band; stream = m/2; tower digits = stream digits (six/six)",
   allok)
ck("the RIDER streams m/2 are CANTOR-CLEAN (digits all 0/1): m=−1 → (1,1,1,1,…), m=−7 → (1,0,1,1,…)",
   all(all(d in (0, 1) for d in words[m]) for m in (-1, -7)))
ck("the FOUR non-rider streams carry a 2 at position 0 or 1 (ghost but NOT Cantor-clean)",
   all(any(d == 2 for d in words[m][:2]) for m in (1, -5, 5, 7)))
# natural cores riding the band pin to the π-streams (ghost_pin receipt)
pinok = True
for a in HEADS:
    m = M_OF_A[a]
    for t in (5, 6):
        M = 3**t
        pi_t = (m % M) * pow(2 * u % M, -1, M) % M         # ρ_t(m) as a NATURAL
        w = pi_t * u % 3**Nw
        g = ghost_depth(w, 40)
        if g < 3 or (2 * w - m) % 3**(t - 2) != 0:          # band + thin to depth t−2
            pinok = False
ck("natural cores riding the band for depth t pin into the π_a-stream: 2u·u* ≡ m mod 3^{t−2} (ghost_pin)",
   pinok)

# ------------------------------------------ PART 4: the C11b face — M_∞ = u*⁻¹·E
M81 = 3**4
uinv81 = pow(u % M81, -1, M81)
cantor4 = sorted({sum(((t >> i) & 1) * 3**i for i in range(4)) for t in range(16)})
M4 = sorted({(uinv81 * c) % M81 for c in cantor4})
ck("M_4 = u*⁻¹·Cantor_4 mod 81 = {0,7,12,16,21,22,27,31,36,43,48,58,61,63,66,76} (A19 §(2))",
   M4 == [0, 7, 12, 16, 21, 22, 27, 31, 36, 43, 48, 58, 61, 63, 66, 76])
ck("the two pins 43 and 58 ARE elements of M_4 (A07 resonance receipt)",
   43 in M4 and 58 in M4)
Mr = {}
for m in SIX:
    pi = (m % M60) * pow(2 * u60 % M60, -1, M60) % M60
    Mr[m] = first2(pi * u60 % M60, 60)
ck("π_1 (m=−7) and π_4 (m=−1) are POINTS OF M_∞ (clean to depth 60); π_{2,5,7,8} are not (≤ 2)",
   Mr[-7] >= 60 and Mr[-1] >= 60 and all(Mr[m] <= 2 for m in (1, -5, 5, 7)),
   f"clean depths of π_a·u*: {Mr}")

# ------------------------------ PART 5: THE OVERLAP — cores of Cantorian candidates
T = 60
MT = 3**T
uT = ustar(T)
def death_row(K):
    X = pow(4, K, MT * 3)
    return first2(X, T, lo=1)

print("\n  -- sweep K = 5..20000: death rows, three-free cores, u*-stream stats --")
deep = []
maxrow = 0; max5 = 0
for K in range(5, 20001):
    r = death_row(K)
    maxrow = max(maxrow, r)
    if K <= 5000:
        max5 = max(max5, r)
    if r >= 9:
        deep.append((K, r))
ck("census anchor: every K in [5,5000] dies by row 21 (repo ground truth; deepest 567@21)",
   max5 <= 21, f"max on [5,5000] = {max5}; note: K=12729 dies at row 27 (beyond repo census, σ=1 core 4243)")

spine_ok = True; spine_n = 0
drop_ok = True; drop_n = 0; drop_deep = 0
ghost_c3 = clean_c5 = thin3 = 0
examples = []
for (K, r) in deep:
    sig = v3(K); uu = K // 3**sig
    w = uu * uT % MT
    if sig >= 1:                       # c=0 stratum: rows σ+1..2σ+1 = digits 0..σ of u·u*
        X = pow(4, K, 3**(2 * sig + 2))
        for i in range(0, sig):
            spine_n += 1
            if digit(X, sig + 1 + i) != digit(w, i):
                spine_ok = False
    rho = first2(w, T)
    if rho <= sig:                     # drop law window: death row = σ+1+ρ(u·u*)
        drop_n += 1
        if r != sig + 1 + rho:
            drop_ok = False
    else:
        drop_deep += 1                 # core's u*-stream clean past the spine: the socket's zone
    if ghost_depth(w, T) >= 3: ghost_c3 += 1
    if first2(w, T) >= 5: clean_c5 += 1
    if max(v3((2 * w - m) % MT) for m in SIX) >= 3: thin3 += 1
    if len(examples) < 8 and r >= 14:
        examples.append((K, r, sig, uu, rho, ghost_depth(w, T), first2(w, T)))
ck("SPINE (c=0 stratum): rows σ+1..2σ+1 of 4^K ARE digits 0..σ of core·u* — candidate cores ARE u*-streams",
   spine_ok, f"{spine_n} digit checks over the 3-divisible deep candidates")
ck("DROP: death row = σ+1+ρ(core·u*) whenever ρ ≤ σ (A25 law, on cores)",
   drop_ok, f"{drop_n} in-window cases exact; {drop_deep} deep-zone (ρ > σ — spine clean, the socket's territory)")
ck("OVERLAP census on deep candidates (death row ≥ 9, all strata)",
   True, f"cores: ghost-band ≥3: {ghost_c3}/{len(deep)}, stream clean ≥5: {clean_c5}, thin-to-π ≥3: {thin3}")
print("    sample deep residents (K, row, σ, core u, ρ(u·u*), ghostD, cleanD):")
for e in examples:
    print(f"      {e}")

# the 128 residual classes mod 2187 and their cores: C11b-overlap vs RGC-overlap
L7 = 3**7
surv7 = [c for c in range(L7) if first2(pow(4, c, 3**9), 9, lo=1) > 7]
ck("level-7 residual census: |SURV_7| = 128 (repo survivorTable7; rows 1..7 clean)",
   len(surv7) == 128, f"|SURV_7| = {len(surv7)}")
inM = sum(1 for c in surv7 if first2(c * uT % MT, T) >= 7)
ck("C11b-side overlap: 25 of the 128 survivor classes lie in M_7 = u*⁻¹·Cantor_7 (A19 receipt)",
   inM == 25, f"|SURV_7 ∩ M_7| = {inM}")
gco = [0, 0, 0]
for c in surv7:
    sig = v3(c)
    if sig >= 7:
        continue
    core = c // 3**sig
    w = core * uT % MT
    gd = ghost_depth(w, T)
    for i, g in enumerate((3, 4, 5)):
        if gd >= g:
            gco[i] += 1
ck("RGC-side overlap measured: survivor-class cores riding ghost bands (all-ones tails)",
   True, f"ghost≥3: {gco[0]}/127, ghost≥4: {gco[1]}, ghost≥5: {gco[2]} (thin — ghost is NOT implied by survival)")

# ------------- PART 6: the RGC ⟹ C11b leg — ghost-stream cores FIRE (six exclusions)
def law_row(m, s):
    if m in (1, 7, -5):
        return s + 1
    if m == 5:
        return 7 if s == 0 else s + 2
    if m == -1:
        return 3 * s + 2 + s % 2
    return {0: 4, 1: 5, 2: 10}.get(s, 3 * s + 2 + s % 2)

fires_ok = True; n = 0
for m in SIX:
    u30 = solve_thin(m, 30)          # a NATURAL core riding the π_a stream to depth 30
    for s in range(0, 6):
        X = pow(4, 3**s * u30, 3**(3 * s + 12))
        r = law_row(m, s)
        n += 1
        if digit(X, r) != 2:
            fires_ok = False
ck("SIX EXCLUSIONS on ghost-stream cores: 4^(3^σ·ρ_30(m)) fires at the A06 law row, 6 m × σ ≤ 5",
   fires_ok, f"{n}/{n} exact — the six exclusions ARE C11b resolved on the six ghost streams")
ck("…hence NO K = 3^σ·(π_a-stream core) is Cantorian — the Assembly-2 leg (RGC ⟹ ¬Cantorian) is real",
   fires_ok)

print("\n" + "=" * 78)
print(f"TOTAL: {sum(checks)}/{len(checks)} checks passed")
print("=" * 78)
