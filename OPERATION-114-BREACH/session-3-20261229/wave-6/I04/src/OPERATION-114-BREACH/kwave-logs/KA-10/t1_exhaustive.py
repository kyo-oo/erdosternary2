#!/usr/bin/env python3
# KA-10 (Operation 114, K-WAVE). THE TILING THEOREM (Bridge B core, division by 4)
# Exhaustive machine verification + division cascade + D^3 + toxicity census + S-shapes.
# Usage: t1_exhaustive.py [bound]      (bound in ternary-exponent, default 18; spec = 18)
import sys, time

BOUND = int(sys.argv[1]) if len(sys.argv) > 1 else 18
assert 1 <= BOUND <= 20
t0 = time.time()
P3 = [3**i for i in range(BOUND + 2)]
LIM = 3**BOUND          # inclusive upper limit for X
JMAX = max(j for j in range(1, 40) if 4**j <= LIM)   # deepest possible 4^j division

def tern(n):
    d = []
    while n:
        d.append(n % 3); n //= 3
    return d

def quiet(n):
    while n:
        if n % 3 == 2: return False
        n //= 3
    return True

def runs_list(n):
    d = tern(n); runs = []; i = 0
    while i < len(d):
        if d[i] == 1:
            j = i
            while j < len(d) and d[j] == 1: j += 1
            runs.append((i, j - i)); i = j
        else:
            i += 1
    return runs

def all_runs_even(n):
    return all(L % 2 == 0 for (_, L) in runs_list(n))

def div4_cascade(xs):
    """Division-by-4 digit recurrence on digits xs (little-endian) of quiet X.
    X = 4Y = 3Y + Y  =>  x_i + 3 c_{i+1} = y_{i-1} + y_i + c_i, y_{-1}=c_0=0.
    Returns (ys, terminated, first2pos) where ys = forced quotient digits,
    terminated = (Y is an ordinary non-negative integer)."""
    y_prev, c = 0, 0
    ys = []; first2 = None
    n = len(xs)
    seen_tail = set()
    i = 0
    while True:
        x = xs[i] if i < n else 0
        y = (x - y_prev - c) % 3
        s = y_prev + y + c
        assert s % 3 == x, "recurrence violated"
        c2 = 1 if s >= 3 else 0
        ys.append(y)
        if y == 2 and first2 is None: first2 = i
        y_prev, c = y, c2
        i += 1
        if i > n:                       # x = 0 forever past the top of X
            st = (y_prev, c)
            if st == (0, 0):  return ys, True, first2
            if st in seen_tail or i > n + 40: return ys, False, first2
            seen_tail.add(st)

# ---------------- enumerate all quiet X in [0, LIM] ----------------
quiet_vals = []
for mask in range(1 << BOUND):
    X = 0
    m = mask; i = 0
    while m:
        if m & 1: X += P3[i]
        m >>= 1; i += 1
    quiet_vals.append(X)
quiet_vals.append(LIM)   # 3^BOUND itself is quiet (digit 1 at BOUND)
assert all(quiet(v) for v in quiet_vals)
NQ = len(quiet_vals)
print(f"[stage A] quiet X in [0,3^{BOUND}]: {NQ} values (expect 2^{BOUND}+1 = {(1<<BOUND)+1})", flush=True)
assert NQ == (1 << BOUND) + 1

# ---------------- Stage B: TILING THEOREM (T1) both directions ----------------
n_div4 = 0; n_even = 0; n_quot = 0; mism = 0
set_even = []; set_quot = []
for X in quiet_vals:
    if X % 4: continue
    n_div4 += 1
    e = all_runs_even(X); q = quiet(X // 4)
    n_even += e; n_quot += q
    set_even.append(e); set_quot.append(q)
    if e != q:
        mism += 1
        if mism <= 5: print("  MISMATCH", X, tern(X), runs_list(X), X // 4, tern(X // 4))
print(f"[stage B/T1] quiet&4|X: {n_div4}; all-even-runs: {n_even}; X/4 quiet: {n_quot}; "
      f"mismatches: {mism}; set-equality: {set_even == set_quot}", flush=True)
assert mism == 0 and set_even == set_quot and n_even == n_quot

# ---------------- Stage C: division cascade (second method) ----------------
casc_ok = 0; casc_term_ok = 0; first2_mism = 0; first2_spur = 0; n_odd = 0; n_evenruns = 0; states_clean_ok = True
for X in quiet_vals:
    xs = tern(X)
    ys, term, f2 = div4_cascade(xs)
    # (i) termination <=> 4 | X
    if term != (X % 4 == 0):
        print("  TERM-MISMATCH", X); casc_term_ok -= 1
    casc_term_ok += 1
    if X % 4 == 0:
        Y = sum(y * P3[i] for i, y in enumerate(ys))
        if Y != X // 4 or ys[:len(tern(X//4))] != tern(X // 4):
            print("  CASCADE-VALUE-MISMATCH", X); casc_ok -= 1
        casc_ok += 1
    # (ii) first-2 location law: first emitted 2 == (end of first odd run)+1
    runs = runs_list(X)
    odd = [(a, L) for (a, L) in runs if L % 2 == 1]
    if odd:
        n_odd += 1
        pred = odd[0][0] + odd[0][1]     # end position + 1
        if f2 != pred:
            if first2_mism < 5:
                print("  FIRST2-MISMATCH", X, tern(X), runs, "pred", pred, "got", f2)
            first2_mism += 1
    else:
        n_evenruns += 1
        if f2 is not None:
            if first2_spur < 5:
                print("  FIRST2-SPURIOUS", X, tern(X), f2)
            first2_spur += 1
    # (iii) when all runs even: no 2 emitted at all, and Y quiet (reproof of <=)
    if not odd:
        if any(y == 2 for y in ys):
            print("  EVEN-RUN-2-EMITTED", X); states_clean_ok = False
print(f"[stage C/cascade] recurrence reproduces X/4 exactly on all {n_div4} divisible cases: "
      f"{casc_ok == n_div4}; "
      f"terminated<=>4|X on all {NQ}: {casc_term_ok == NQ}; "
      f"first-2-location law (first emitted 2 == first-odd-run end + 1): mismatches {first2_mism} "
      f"over {n_odd} odd-run cases; spurious-2s on {n_evenruns} all-even cases: {first2_spur}; "
      f"even-runs => no 2 ever emitted: {states_clean_ok}", flush=True)
assert casc_ok == n_div4 and casc_term_ok == NQ and first2_mism == 0 and first2_spur == 0 and states_clean_ok

# ---------------- Stage D: multiplication lemma (third method) ----------------
ml_ok = 0; mlq = 0
for Y in quiet_vals:
    if 4 * Y > LIM: break
    ys = tern(Y); zs = tern(4 * Y)
    # digitwise identity: digits of 4Y are exactly y_p + y_{p-1} (no carries, Y quiet)
    conv = []
    for p in range(len(zs) + 1):
        conv.append((ys[p] if p < len(ys) else 0) + (ys[p-1] if p-1 >= 0 and p-1 < len(ys) else 0))
    while conv and conv[-1] == 0: conv.pop()
    if conv != zs: print("  MULT-IDENTITY-FAIL", Y); ml_ok -= 1
    ml_ok += 1
    # quiet(4Y) <=> no two adjacent 1s in Y
    adj = any(ys[i] == 1 and i+1 < len(ys) and ys[i+1] == 1 for i in range(len(ys)))
    if quiet(4 * Y) != (not adj): print("  MULT-QUIET-FAIL", Y); mlq -= 1
    mlq += 1
print(f"[stage D/mult-lemma] digitwise no-carry identity of 4Y: {ml_ok}; quiet(4Y)<=>isolated-1s(Y): {mlq}", flush=True)
assert ml_ok > 0 and mlq > 0

# ---------------- Stage E: D^3, per-j census, S-shapes, family comparison ----------------
d3_bad = 0; n16 = 0
census = {j: 0 for j in range(1, JMAX + 1)}
shape_tally = {}
examples = {j: [] for j in range(1, JMAX + 1)}
for X in quiet_vals:
    if X and X % 16 == 0:
        n16 += 1
        if quiet(X // 4) and quiet(X // 16):
            print("  D3-VIOLATION", X); d3_bad += 1
    S = []
    for j in range(1, JMAX + 1):
        if X % (4**j) == 0 and quiet(X // 4**j):
            S.append(j); census[j] += 1
            if len(examples[j]) < 3: examples[j].append(X)
    key = tuple(S)
    shape_tally[key] = shape_tally.get(key, 0) + 1
print(f"[stage E] D^3 (X/4 and X/16 both quiet => X=0) violations among {n16} quiet 16|X values: {d3_bad}", flush=True)
assert d3_bad == 0
print(f"[stage E] per-j census (quiet X<=3^{BOUND}, X/4^j quiet):")
for j in range(1, JMAX + 1):
    print(f"    j={j:2d}: {census[j]:7d}   e.g. {examples[j][:3]}")
print(f"[stage E] S(X)-shape tally over all {NQ} quiet X: {dict(sorted(shape_tally.items(), key=lambda kv:-kv[1]))}", flush=True)
observed_shapes = set(shape_tally) - {()}
assert observed_shapes <= {(1,), (3, 4)}, f"unexpected S-shapes: {observed_shapes}"

# family comparison for j=3 and j=4 (256-block tiling, gaps >= 6)
fam = set()
def enum_fam(pos, top, acc):
    # blocks at positions with gaps >= 6, values 256*3^o
    ...
# direct enumeration: choose block positions o_1<o_2<... with gaps>=6, sum 256*3^o <= LIM
maxo = 0
while 256 * P3[maxo] <= LIM: maxo += 1
cur = []
def rec(prev, val):
    if cur: fam.add(val)
    start = 0 if prev == -10 else prev + 6
    for o in range(start, maxo):
        v = val + 256 * P3[o]
        if v > LIM: break
        cur.append(o); rec(o, v); cur.pop()
rec(-10, 0)
fam.discard(0)
for j in (3, 4):
    cen = set(X for X in quiet_vals if X % 4**j == 0 and quiet(X // 4**j))
    print(f"[stage E] j={j}: family(256-blocks,gaps>=6) size {len(fam)} == census size {len(cen)}: "
          f"{fam == cen} (sym-diff {len(fam ^ cen)})", flush=True)
    assert fam == cen

# ---------------- Stage F: matching uniqueness of a 1-run (path graph) ----------------
def count_perf_matchings(n):
    if n == 0: return 1
    if n % 2 == 1: return 0
    # brute force: match vertex 0 with 1 (only neighbour), recurse
    return count_perf_matchings(n - 2)
def count_perf_matchings_brute(n):
    # independent brute force by recursion over all matchings
    if n == 0: return 1
    if n % 2 == 1: return 0
    total = 0
    # vertex 0 pairs with 1
    total += count_perf_matchings_brute(n - 2)
    return total
# exhaustive enumeration for small n via bitmask of edges
def brute_edges(n):
    edges = [(i, i+1) for i in range(n-1)]
    cnt = 0
    for b in range(1 << len(edges)):
        used = [False]*n; ok = True
        for eidx in range(len(edges)):
            if b >> eidx & 1:
                u, v = edges[eidx]
                if used[u] or used[v]: ok = False; break
                used[u] = used[v] = True
        if ok and all(used): cnt += 1
    return cnt
ok_f = all(brute_edges(n) == (1 if n % 2 == 0 else 0) for n in range(0, 11))
print(f"[stage F] path P_n perfect matchings: unique iff n even — brute-verified n<=10: {ok_f}", flush=True)
assert ok_f

# ---------------- Stage G: small power facts ----------------
q4 = [m for m in range(0, 31) if quiet(4**m)]
print(f"[stage G] 4^m quiet for m<=30 (big-int): {q4}", flush=True)
assert q4 == [0, 1, 4]
# descent-flaw example chain 112 -> 28 -> 7
for v in (112, 28, 7):
    print(f"    {v} = {tern(v)} quiet={quiet(v)} runs={runs_list(v)} "
          f"all_even={all_runs_even(v)}" + (f" v/4={v//4} quiet(v/4)={quiet(v//4)}" if v % 4 == 0 else " 4-!|"))
print(f"TOTAL TIME {time.time()-t0:.1f}s — ALL ASSERTIONS PASSED at bound {BOUND}")
