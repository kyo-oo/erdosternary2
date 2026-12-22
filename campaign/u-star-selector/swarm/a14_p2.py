# A14 part 2 — ADVERSARIAL audit of the descent arithmetic child = m - r*3^s < m  (I13 case split)
# I13's split for m >= 5:  (i) m%9 in {2,5,6,7,8} dead mod-27;  (ii) s=v3(m)>=1, unit u=m/3^s,
# u%9 !in {4,7} killed by guard normalization ("quiet => head", s>=1);
# (iii) head => certified descent: u = 3n+r, r in {1,2} (heads are u%9 in {4,7} => r=1),
#        child m' = m - r*3^s = 3^(s+1)*n < m.
# AUDIT: chains on m = 5..500000; termination, chain lengths, terminal classes; the two
# Lanes I13 leaves UNCOVERED (s=0 core 1 mod 9; and stoppers with non-head child);
# cross-check vs direct quiet-simulation of 4^m (deep window) — "A08" (I08) receipt was
# quiet m<200 = {0,1,4}.
import sys
from collections import Counter

DEAD27 = {2, 5, 6, 7, 8}          # m%9 dead at the mod-27 audit (I13 body text)
def v3(m):
    s = 0
    while m % 3 == 0:
        m //= 3; s += 1
    return s

def chain(m, extended=True):
    """descent chain. extended=True: descend also at s=0 heads (m%9=4); the transport
    lemma descent_step_transport is stated for s>=1 only, so strict-I13 stops there."""
    steps = []
    while m >= 5:
        if m % 9 in DEAD27:
            return ('mod27dead', m, steps)
        s = v3(m); u = m // 3**s
        if s == 0:
            if m % 9 == 1:
                return ('s0_nonhead_u1', m, steps)     # GAP lane: no case in I13
            # m%9 == 4: s=0 head
            if not extended:
                return ('s0_head_stopper', m, steps)   # strict I13: transport needs s>=1
            n = (m - 1) // 3; r = 1
            childhead = (n % 9 in {4, 7})
            steps.append((s, u, n, childhead)); m = m - 1
        else:
            if u % 9 not in {4, 7}:
                if u == 1:  return ('pure_scale_1', m, steps)   # 4^(3^s): first 2 at row s+2
                if u == 2:  return ('pure_scale_2', m, steps)   # 4^(2*3^s): first 2 at row s+1
                return ('guard_nonhead', m, steps)               # quiet=>head kill (s>=1)
            n = (u - 1) // 3; r = 1                              # heads: u = 3n+1
            childhead = (n % 9 in {4, 7})
            steps.append((s, u, n, childhead)); m = m - 3**s
    return ('below5', m, steps)

# --- receipts on the mod-27 audit ---
def t3(x): return x
print("[2a] mod-27 audit table (m%9 -> 4^m mod 27, ternary rows 0..2):")
for c in range(9):
    v = pow(4, c, 27)
    rows = [(v // 3**j) % 3 for j in range(3)]
    print(f"     m%9={c}: 4^m≡{v:>2} mod 27 = {rows} {'DEAD' if 2 in rows else 'quiet-compatible'}"
          f"{'' if (2 in rows) == (c in DEAD27) else '  *** MISMATCH'}")

# --- termination + terminal classes on 5..500000 ---
N = 500000
cntA = Counter(); cntB = Counter(); lenA = Counter(); lenB = Counter()
maxlenA = (0, None); maxlenB = (0, None)
stoppers = Counter()   # (parent class) -> head parents whose child is NOT a head (no certified descent)
for m in range(5, N + 1):
    tA, mA, sA = chain(m, extended=False)
    cntA[tA] += 1; lenA[len(sA)] += 1
    if len(sA) > maxlenA[0]: maxlenA = (len(sA), m)
    tB, mB, sB = chain(m, extended=True)
    cntB[tB] += 1; lenB[len(sB)] += 1
    if len(sB) > maxlenB[0]: maxlenB = (len(sB), m)
    for (s, u, n, ch) in sB:
        if not ch:
            key = ('s0', u % 27) if s == 0 else (u % 27)
            stoppers[key] += 1
print(f"[2b] TERMINATION m=5..{N}: all chains terminate (strict-I13 and extended).")
print(f"     strict-I13 terminals: {dict(sorted(cntA.items()))}")
print(f"     extended   terminals: {dict(sorted(cntB.items()))}")
print(f"     max chain length: strict {maxlenA[0]} (at m={maxlenA[1]}), extended {maxlenB[0]} (at m={maxlenB[1]})")
print(f"     chain-length histogram (extended): {dict(sorted(lenB.items()))}")
print(f"[2c] UNCOVERED LANES (I13 has no kill): s0_nonhead_u1 (m≡1 mod 9, s=0) = {cntB['s0_nonhead_u1']},"
      f" s0_head_stopper (strict, m≡4 mod 9, s=0) = {cntA['s0_head_stopper']}")
print(f"     head parents with NON-head child (descent stoppers; extended run) by unit class mod 27: "
      f"{dict(sorted(stoppers.items(), key=lambda kv: str(kv[0])))}")

# --- the child arithmetic itself: m' = m - r*3^s < m, m' = 3^(s+1)*n, r = u%3 ---
bad = 0
import random
random.seed(0xA14B)
for _ in range(200000):
    m = random.randint(5, 500000)
    if m % 9 in DEAD27: continue
    s = v3(m); u = m // 3**s
    if s == 0:
        if m % 9 != 4: continue
        r = u % 3
    else:
        if u % 9 not in {4, 7}: continue
        r = u % 3
    if r != 1: bad += 1; continue         # heads 4,7 mod 9 are 1 mod 3
    n = (u - r) // 3
    mp = m - r * 3**s
    if not (mp == 3**(s + 1) * n and mp < m and u == 3 * n + r):
        bad += 1
print(f"[2d] descent arithmetic child m' = m - r*3^s = 3^(s+1)*n < m, r=u%3=1: 200k random heads: bad = {bad}")

# --- cross-check vs direct simulation: first-2 row of the TERMINAL exponent (the lane's
#     kill-depth claim applies to the terminal mB, not to the original m) ---
def first2(m, W=70):
    for p in range(W):
        if (pow(4, m, 3**(p + 1)) // 3**p) % 3 == 2:
            return p
    return None
quiet = []
term_depth_bad = []
lanes = Counter()
for m in range(5, 3001):
    if first2(m) is None:
        quiet.append(m)
    tB, mB, sB = chain(m, extended=True)
    lanes[tB] += 1
    p = first2(mB)                       # first 2 of the TERMINAL exponent
    if tB == 'mod27dead':
        if not (p is not None and p <= 2): term_depth_bad.append((m, mB, tB, p))
    elif tB == 'pure_scale_1':
        s = v3(mB)
        if p != s + 2: term_depth_bad.append((m, mB, tB, p, s))
    elif tB == 'pure_scale_2':
        s = v3(mB)
        if p != s + 1: term_depth_bad.append((m, mB, tB, p, s))
    elif tB == 'guard_nonhead':
        s = v3(mB); u = mB // 3**s
        # guard-window kill claim: non-head (s>=1) => a 2 within normalized rows 0..s+2
        # i.e. actual rows s+1..2s+3 of 4^mB
        if not (p is not None and p <= 2 * s + 3): term_depth_bad.append((m, mB, tB, p, s, u))
    # s0_nonhead_u1: no claim (the uncovered lane) — measured separately below
print(f"[2e] simulation cross-check m=5..3000 (window 70 rows): QUIET m >= 5 found: {quiet}")
print(f"     I08's receipt was quiet m<200 = {{0,1,4}}; my window-70 sim: "
      f"{'AGREES' if not quiet else 'DISAGREES'}")
print(f"     lanes: {dict(sorted(lanes.items()))}")
print(f"     TERMINAL kill-depth claims (mod27: p<=2 | pure_scale: p==s+2/s+1 | guard_nonhead: "
      f"p<=2s+3): bad = {len(term_depth_bad)} {term_depth_bad[:8]}")

# --- distribution of where each terminal lane DIES (first-2 row), by lane ---
from collections import defaultdict
lane_rows = defaultdict(Counter)
for m in range(5, 20001):
    p = first2(m, 90)
    tB, _, _ = chain(m, extended=True)
    lane_rows[tB][p] += 1
for t in sorted(lane_rows):
    cs = dict(sorted(lane_rows[t].items()))
    mx = max(x for x in cs if x is not None) if any(x is not None for x in cs) else None
    print(f"[2f] lane {t:16s}: first-2 row distribution (m<20000, W=90): max = {mx}, "
          f"rows<= {mx}: counts {cs if len(cs) < 14 else str({k: cs[k] for k in list(cs)[:8]}) + ' ...'}")
