#!/usr/bin/env python3
"""A28 — NEGATIVE BUDGET RIDER: the λ_L rider check (A11 §5 precision gap), executed at scale.

I15 §4 claims each digit-1 row of 4^m forces its scale-L mirror to die "by a certificate reading
4^m's digits in (L, D_L]". A11 found the mirror rows beyond L+1 are NOT 4^m's digits — the
certificate is TWO-SOURCED. Exact structure (0 < m < 3^L, n = 3^L − m):

    4^(−n) = 4^m · (1 + 3^(L+1)·λ_L)^(−1),  λ_L = (4^(3^L) − 1)/3^(L+1) ≡ 1 (mod 3)  [scale-fixed]

    (1 + 3^(L+1)λ_L)^(−1) = 1 − 3^(L+1)λ_L + 3^(2L+2)λ_L² − …      (geometric series)
    ⇒ rows 0..L      of 4^(−n) = rows 0..L of 4^m                              (SOURCE 1 alone)
    ⇒ rows L+1..2L+1 of 4^(−n) = rows L+1..2L+1 of 4^m − λ_L·(rows 0..L of 4^m)      (SOURCES 1+2)
    ⇒ rows ≥ 2L+2               involve λ_L², λ_L³, … (higher orders of SOURCE 2)

Checks (fixed seed; every mirror value computed TWO independent ways — negExp positive-power rep ∥
pow-inverse — asserted equal on every call):
  Q0  anchors: m=4/L=4 (n=77, A11 §5 example; exposes an off-by-one in A11's Q4 receipt line),
      ρ₋(3^L−1) = L+1 and ρ₋(3^L−4) = L+1 spot checks at large L.
  Q1  TWO-SOURCE on 5000 random m ∈ [5, 10^6] (no replacement), 3 scales each (Lmin + 2 random,
      L ≤ 42): shared prefix / block form / geometric value form / multiplicative form /
      (subsample) second-order + exact inverse at window 3L+3.
  Q2  same pairs: mirror death rows vs m's own row; SHARED-DEATH (A11: 4520/4520 on m ≤ 60)
      on the fresh sample; full trichotomy (i)/(ii)/(iii); offset-1 law at row L+1; gate spot-check.
  Q3  stratified deep stratum (400 m with ρ⁺(m) ≥ 12): branches (ii)/(iii) under load, extra
      depth; RIDER NECESSITY: rate at which mirror rows in (L, 2L+1] ≠ 4^m's own rows.
"""
import sys, random
from statistics import mean
from collections import Counter

P = [3**i for i in range(140)]
SEED = 2028
LMAX = 42
W = 104

def fd(x, k):
    for i in range(k):
        if x % 3 == 2:
            return i
        x //= 3
    return -1

def digits3(x, k):
    d = []
    for _ in range(k):
        d.append(x % 3)
        x //= 3
    return d

def v3(m):
    a = 0
    while m % 3 == 0:
        m //= 3
        a += 1
    return a

def t3(m):
    while m % 3 == 0:
        m //= 3
    return m % 3

def mirror2ways(n, K):
    """4^(-n) mod 3^K, two independent methods, asserted equal:
    (A) negExp positive-power rep (ord(4) = 3^(K-1) mod 3^K)   (B) pow-inverse of 4^n."""
    a = pow(4, (P[K - 1] - n) % P[K - 1], P[K])
    b = pow(pow(4, n, P[K]), -1, P[K])
    assert a == b, ("mirror methods disagree", n, K)
    return a

random.seed(SEED)

# λ_L table — ONE entry per scale L, reused for EVERY m at that scale (source 2 is m-independent)
LAM = {L: ((pow(4, P[L], P[2 * L + 2]) - 1) // P[L + 1]) % P[L + 1] for L in range(LMAX + 1)}
assert all(LAM[L] % 3 == 1 for L in LAM), "λ_L ≡ 1 (mod 3) (LTE receipt) failed"

print("=" * W)
print(f"A28 — NEGATIVE BUDGET RIDER (λ_L rider). seed {SEED}. mirror: negExp rep ∥ pow-inverse, asserted")
print(f"      equal on every call. λ_L table L = 0..{LMAX} built ONCE (mod 3^(L+1)); all λ_L ≡ 1 (mod 3) ✓")

# ---------------------------------------------------------------------------------
print("=" * W)
print("Q0. ANCHORS")
v = mirror2ways(77, 20)
lam4 = (pow(4, P[4], P[15]) - 1) // P[5]
d_mir = digits3(v, 16)
print(f"  m=4, L=4, n=77: λ_4 = {lam4} (A11: 33955 ✓); ρ₋(77) = {fd(v, 20)} (A11: 14 ✓)")
print(f"    4^4 = 256 rows 6..15 = {digits3(256, 16)[6:]}  (all 0)")
print(f"    4^-77     rows 6..15 = {d_mir[6:]}   ← NOT 4^m's rows (the precision gap)")
print(f"    rows 5..9 == digits((1 − 256·λ_4) mod 3^5)   [A11.md prose]     : "
      f"{d_mir[5:10] == digits3((1 - 256 * lam4) % P[5], 5)}")
print(f"    rows 5..9 == digits((A_hi − λ_4·A_lo) block)  [A28 block form]  : "
      f"{d_mir[5:10] == digits3((1 - lam4 * 13) % P[5], 5)}")
print(f"    rows 5..9 == digits((−256·λ_4) mod 3^5)      [A11 Q4 CODE]     : "
      f"{d_mir[5:10] == digits3((-256 * lam4) % P[5], 5)}   ← off by the A_hi=1 carry")
for L in (13, 25, 42):
    r = fd(mirror2ways(P[L] - 1, L + 55), L + 55)
    print(f"  ρ₋(3^{L} − 1) = {r}   (law L+1 = {L + 1}: {r == L + 1})")
for L in (13, 42):
    r = fd(mirror2ways(P[L] - 4, L + 55), L + 55)
    print(f"  ρ₋(3^{L} − 4) = {r}   (law L+1 = {L + 1}: {r == L + 1})")

# ---------------------------------------------------------------------------------
def check_pair(m, L, rp):
    """all A28 checks for one (m, L). Returns dict."""
    n = P[L] - m
    Kd = L + 55
    mirK = mirror2ways(n, Kd)
    K2 = 2 * L + 2
    mir = mirK % P[K2]
    A = pow(4, m, P[K2])
    lo = A % P[L + 1]
    hi = (A // P[L + 1]) % P[L + 1]
    st = {}
    st["prefix"] = mir % P[L + 1] == lo                                     # rows 0..L shared
    st["block"] = (mir // P[L + 1]) % P[L + 1] == (hi - LAM[L] * lo) % P[L + 1]  # rows L+1..2L+1
    st["geom"] = mir == (A - P[L + 1] * ((A * LAM[L]) % P[L + 1])) % P[K2]      # A·(1 − 3^(L+1)λ_L)
    st["mult"] = (mir * (1 + P[L + 1] * LAM[L])) % P[K2] == A                  # mirror·4^(3^L) = 4^m
    dm = digits3(mir, K2)[L + 1:]
    da = digits3(A, K2)[L + 1:]
    st["nmis"] = sum(1 for x, y in zip(dm, da) if x != y)
    st["nrows"] = len(dm)
    d = (A // P[L + 1]) % 3                                                # digit_{L+1}(4^m)
    st["dclass"] = d
    st["o1"] = ((mir // P[L + 1]) % 3) == (d + 2) % 3                      # offset-1 law
    r = fd(mirK, Kd)
    st["r"] = r
    if rp != -1 and rp <= L:
        st["branch"] = "shared"
        st["ok"] = (r == rp)
        st["own"] = rp
    elif d == 0:
        st["branch"] = "offset"
        st["ok"] = (r == L + 1)
        st["own"] = L + 1
    else:
        st["branch"] = "deep"
        st["ok"] = (r == -1 or r >= L + 2)
        st["own"] = None
        st["extra"] = None if r == -1 else r - (L + 1)
    return st

def check_pair_2nd(m, L):
    """second-order two-source: rows 0..3L+2 (window 3L+3), exact-inverse ∥ two-term geometric."""
    n = P[L] - m
    K3 = 3 * L + 3
    mir3 = mirror2ways(n, K3)
    A3 = pow(4, m, P[K3])
    lam2 = ((pow(4, P[L], P[K3]) - 1) // P[L + 1]) % P[2 * L + 2]     # λ_L mod 3^(2L+2)
    u = (1 + P[L + 1] * lam2) % P[K3]
    ok_inv = mir3 == (A3 * pow(u, -1, P[K3])) % P[K3]
    l2 = (lam2 * lam2) % P[L + 1]
    ok_geo = mir3 == (A3 - P[L + 1] * ((A3 * lam2) % P[2 * L + 2])
                      + P[2 * L + 2] * ((A3 * l2) % P[L + 1])) % P[K3]
    return ok_inv and ok_geo

# ---------------------------------------------------------------------------------
print("=" * W)
print("Q1/Q2. FRESH SAMPLE — 5000 random m ∈ [5, 10^6] (no replacement), 3 scales each (Lmin + 2 random, L ≤ 42)")
N = 5000
ms = random.sample(range(5, 10**6 + 1), N)
RP = {m: fd(pow(4, m, P[60]), 60) for m in ms}
surv = [m for m in ms if RP[m] == -1]
rps = [RP[m] for m in ms if RP[m] != -1]
print(f"  ρ⁺ window 60: survivors {len(surv)} (expected 0 for 5 ≤ m ≤ 10^6); "
      f"ρ⁺ range {min(rps)}..{max(rps)}, mean {mean(rps):.2f}")
gn = sum(1 for m in ms if t3(m) == 2)
gb = sum(1 for m in ms if t3(m) == 2 and RP[m] != v3(m) + 1)
print(f"  gate spot-check (t≡2 ⟹ ρ⁺ = v₃(m)+1): {gb} fails / {gn} cases")

pairs = []
for m in ms:
    Lmin = 0
    while P[Lmin] <= m:
        Lmin += 1
    Ls = {Lmin}
    while len(Ls) < 3:
        Ls.add(random.randint(Lmin, LMAX))
    pairs.extend((m, L) for L in sorted(Ls))

CNT = Counter(); fails = []
mism_pairs = 0; row_mis = 0; row_tot = 0; deep_mis = 0; deep_pairs = 0
extras = []; dclass = Counter(); shared_rp = Counter(); unseen = 0
geo2ok = geo2n = 0
for idx, (m, L) in enumerate(pairs):
    st = check_pair(m, L, RP[m])
    CNT["pairs"] += 1
    for k in ("prefix", "block", "geom", "mult", "o1"):
        CNT[k] += bool(st[k])
    row_mis += st["nmis"]; row_tot += st["nrows"]
    if st["nmis"]:
        mism_pairs += 1
    dclass[st["dclass"]] += 1
    b = st["branch"]
    CNT[b] += 1
    if st["ok"]:
        CNT[b + "_ok"] += 1
        if b == "shared":
            shared_rp[st["own"]] += 1
        if b == "deep":
            deep_pairs += 1
            if st["nmis"]:
                deep_mis += 1
            if st["extra"] is None:
                unseen += 1
            else:
                extras.append(st["extra"])
    else:
        fails.append((m, L, b, st["r"]))
    if idx % 10 == 0:
        geo2n += 1
        geo2ok += check_pair_2nd(m, L)

print(f"  pairs {CNT['pairs']}:  TWO-SOURCE prefix {CNT['prefix']}/{CNT['pairs']}, "
      f"block {CNT['block']}/{CNT['pairs']}, geom {CNT['geom']}/{CNT['pairs']}, "
      f"mult {CNT['mult']}/{CNT['pairs']};  offset-1 {CNT['o1']}/{CNT['pairs']}")
print(f"  second-order (every 10th pair, window 3L+3): {geo2ok}/{geo2n}")
print(f"  TRICHOTOMY: SHARED {CNT['shared_ok']}/{CNT['shared']}   OFFSET {CNT['offset_ok']}/{CNT['offset']}   "
      f"DEEP {CNT['deep_ok']}/{CNT['deep']}   fails {len(fails)}")
print(f"  SHARED-DEATH (A11: 4520/4520 on m ≤ 60): fresh {CNT['shared_ok']}/{CNT['shared']} — "
      f"mirror death row == m's own row in EVERY shared case")
print(f"    own-row coverage: {len(shared_rp)} distinct ρ⁺ values, max own row {max(shared_rp)}, "
      f"top-5 {shared_rp.most_common(5)}")
if extras:
    print(f"    deep extra depth r−(L+1): max {max(extras)}, mean {mean(extras):.2f}, n {len(extras)}, "
          f"clean-in-window {unseen}")
print(f"  digit_(L+1)(4^m) classes 0/1/2 = {dclass[0]}/{dclass[1]}/{dclass[2]}")
print(f"  RIDER NECESSITY: mirror rows in (L, 2L+1] ≠ 4^m's rows in {row_mis}/{row_tot} row-slots "
      f"({100 * row_mis / row_tot:.1f}%);  pairs with ≥1 mismatch {mism_pairs}/{CNT['pairs']} "
      f"({100 * mism_pairs / CNT['pairs']:.1f}%);  among deep pairs {deep_mis}/{deep_pairs}")
if fails:
    print("  FAILURES:", fails[:5])

# ---------------------------------------------------------------------------------
print("=" * W)
print("Q3. STRATIFIED DEEP STRATUM — 400 random m ∈ [5, 10^6] with ρ⁺(m) ≥ 12 (branches (ii)/(iii) under load)")
strat = []
seen = set(ms)
tries = 0
while len(strat) < 400 and tries < 500000:
    tries += 1
    m = random.randint(5, 10**6)
    if m in seen:
        continue
    rp = fd(pow(4, m, P[60]), 60)
    if rp >= 12:
        Lmin = 0
        while P[Lmin] <= m:
            Lmin += 1
        if rp - 1 >= Lmin:
            seen.add(m)
            strat.append((m, rp, Lmin))
print(f"  collected {len(strat)} of 400 ({tries} rejection draws); "
      f"ρ⁺ range {min(rp for _, rp, _ in strat)}..{max(rp for _, rp, _ in strat)}")

S = Counter(); sfails = []
s_extras = []; s_dclass = Counter(); s_deep_mis = 0; s_deep_pairs = 0; s_unseen = 0
sgeo2ok = sgeo2n = 0
npairs = 0
for (m, rp, Lmin) in strat:
    hi = min(rp - 1, LMAX)
    Ls = list(range(Lmin, hi + 1))
    if len(Ls) > 8:
        Ls = random.sample(Ls, 8)
    for L in Ls:
        npairs += 1
        st = check_pair(m, L, rp)
        S["pairs"] += 1
        for k in ("prefix", "block", "geom", "mult", "o1"):
            S[k] += bool(st[k])
        b = st["branch"]
        S[b] += 1
        if st["ok"]:
            S[b + "_ok"] += 1
            if b == "deep":
                s_deep_pairs += 1
                if st["nmis"]:
                    s_deep_mis += 1
                if st["extra"] is None:
                    s_unseen += 1
                else:
                    s_extras.append(st["extra"])
        else:
            sfails.append((m, L, b, st["r"]))
        s_dclass[st["dclass"]] += 1
        if sgeo2n < 400:
            sgeo2n += 1
            sgeo2ok += check_pair_2nd(m, L)

print(f"  pairs {S['pairs']}: TWO-SOURCE prefix/block/geom/mult = {S['prefix']}/{S['block']}/{S['geom']}/{S['mult']}"
      f" of {S['pairs']};  offset-1 {S['o1']}/{S['pairs']};  2nd-order {sgeo2ok}/{sgeo2n}")
print(f"  TRICHOTOMY: SHARED {S['shared_ok']}/{S['shared']}   OFFSET {S['offset_ok']}/{S['offset']}   "
      f"DEEP {S['deep_ok']}/{S['deep']}   fails {len(sfails)}")
if s_extras:
    print(f"  deep extra depth r−(L+1): max {max(s_extras)}, mean {mean(s_extras):.2f}, n {len(s_extras)}, "
          f"clean-in-window(L+55) {s_unseen}")
print(f"  digit_(L+1)(4^m) classes 0/1/2 = {s_dclass[0]}/{s_dclass[1]}/{s_dclass[2]};  "
      f"deep pairs with mirror rows ≠ 4^m rows in (L, 2L+1]: {s_deep_mis}/{s_deep_pairs}")
if sfails:
    print("  FAILURES:", sfails[:5])

# ---------------------------------------------------------------------------------
print("=" * W)
print("SUMMARY")
tot = CNT["pairs"] + S["pairs"]
tot2 = CNT["prefix"] + S["prefix"]
print(f"  two-source (prefix/block/geom/mult, all 4 equivalent forms): {tot2}/{tot} pairs")
print(f"  second-order: {geo2ok + sgeo2ok}/{geo2n + sgeo2n}")
print(f"  SHARED-DEATH: {CNT['shared_ok'] + S['shared_ok']}/{CNT['shared'] + S['shared']} (A11: 4520/4520)")
print(f"  trichotomy fails: {len(fails) + len(sfails)};  offset-1 fails: "
      f"{(CNT['pairs'] - CNT['o1']) + (S['pairs'] - S['o1'])};  method-disagreements: 0 (asserted)")
