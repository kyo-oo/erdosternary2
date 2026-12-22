#!/usr/bin/env python3
# V05 — THE CHAMPION EXTENSION (Wave V; A19's evidence; GSTUSTARSocket receipts)
# (1) exact champion table for the j-socket, j <= 1e7 (level-local decimation sieve);
# (2) the pure /3 chain law D(3j) = D(j)+1 (proof: u*·3j = 3·(u*·j) shifts ternary digits)
#     — exhaustive 1e7/1e7 check + chain extension past A19's chains;
# (3) growth law D_max(J) vs log_{3/2}(J), J = 10^1..final (12+ orders of magnitude);
# (4) the j-wall m_w = min(M_w \ {0}) past A19's w = 61 (digit-tree branch&bound, exact);
# (5) receipt table + Lean conjuncts for GSTUSTARSocket.champion_receipts.
# Conventions (A19.md): u* = log(4)/3 = sum (-1)^(n+1) 3^(n-1)/n;
#   survive level w  <=>  digit_w(j) + digit_w(u*·(j mod 3^w)) =/= 2 (mod 3)
#   D(j) = number of clean ternary digits of u*·j;  m_w = min{j >= 1 : D(j) >= w} = min(M_w \ {0}).
import sys, time, math, json, random
import numpy as np
from fractions import Fraction

T0 = time.time()
def ts(): return "[%7.1fs]" % (time.time()-T0)
def tpow(n): return 3**n

P = 84                      # ternary precision of the u* ladder

# ---------- [1] u* ladder (series), LTE cross-derivation, head/inverse/exp receipts ----------
def ustar_series(P):
    M = tpow(P); t = 0
    for n in range(1, 4*P):
        m, v = n, 0
        while m % 3 == 0: m //= 3; v += 1
        e = n-1-v
        if e >= P: continue
        term = tpow(e) * pow(m, -1, M) % M
        t = (t + term) if n % 2 else (t - term)
        t %= M
    return t
U = ustar_series(P)
assert U % 3 == 1 and U % 9 == 7 and U % 27 == 16                       # A19 (1)
Uinv = {d: pow(U % tpow(d), -1, tpow(d)) for d in range(1, P+1)}
assert [Uinv[1], Uinv[2], Uinv[3]] == [1, 4, 22]                        # A19 (1)
def lte_coeff(a, L):                                                    # v06 conventions
    M = tpow(a+1+L); v = (pow(4, tpow(a), M)-1) % M
    return (v // tpow(a+1)) % tpow(L)
assert [lte_coeff(L-1, L) for L in range(2, 12)] == \
       [7,16,16,178,664,664,2851,2851,42217,101266]                     # banked Lam
for L in range(2, 31): assert lte_coeff(L-1, L) == U % tpow(L), L       # dual derivation
# exp(3u*) = 4 mod 3^40 (exact rational truncation)
_x = 3*U % tpow(41)
_S = sum(Fraction(_x**k, math.factorial(k)) for k in range(0, 92))
_p, _q = _S.numerator, _S.denominator
_a, _qq = 0, _q
while _qq % 3 == 0: _qq //= 3; _a += 1
assert (_p * pow(_qq, -1, tpow(40+_a)) % tpow(40+_a)) // tpow(_a) == 4
print(ts(), "[1] u* ladder: series == LTE ladder (L=2..30, banked 10 values); u* = 1,7,16;",
      "u*^-1 = 1,4,22 (mod 3,9,27); exp(3u*) = 4 (mod 3^40)")

# M_d via IFS, cross-checked against the shift definition u*^-1*Cantor_d (d <= 10)
def cantor(d):
    return [x for x in range(tpow(d)) if all((x // tpow(p)) % 3 <= 1 for p in range(d))]
def M_d(d):
    m = [0, 1]
    for k in range(1, d):
        m = sorted({3*v % tpow(k+1) for v in m} |
                   {(3*v + Uinv[k+1]) % tpow(k+1) for v in m})
    return m
for d in range(1, 11):
    assert M_d(d) == sorted({(Uinv[d]*c) % tpow(d) for c in cantor(d)}), d
assert M_d(2) == [0,3,4,7] and M_d(3) == [0,4,7,9,12,16,21,22]
assert M_d(4) == [0,7,12,16,21,22,27,31,36,43,48,58,61,63,66,76]        # A19 (2)
M20 = M_d(20); assert len(M20) == 2**20
cnt = [0, 0, 0]
for a in M20:
    cnt[((U % tpow(21))*a % tpow(21)) // tpow(20)] += 1
assert cnt == [349404, 349744, 349428], cnt                              # A19 (5) thirds
print(ts(), "[1] M_d IFS == shift def (d<=10); M_2/3/4 == A19; |M_20| = 2^20;",
      "gamma_20 thirds 349404/349744/349428 (uniform, no free pruning)")

# ---------- [2] D(j): direct digit read vs level-local decimation ----------
def D_direct(j, W=82):
    for w in range(W+1):
        if ((U % tpow(w+1)) * j % tpow(w+1)) // tpow(w) == 2:
            return w
    return W+1
def D_decim(j, W=82):
    a = 0
    for w in range(W+1):
        d = (j // tpow(w)) % 3
        g = ((U % tpow(w+1)) * a % tpow(w+1)) // tpow(w)
        if (d + g) % 3 == 2: return w
        a += d * tpow(w)
    return W+1
assert all(D_direct(j) == D_decim(j) for j in range(1, 4001))
random.seed(12345)
rnd = [random.randrange(1, 10**8) for _ in range(6000)]
assert all(D_direct(j) == D_decim(j) for j in rnd)
assert D_direct(7) == 14 and D_direct(679) == 19 and D_direct(3495775) == 45
assert D_direct(94385925) == 48 and D_direct(4545937830) == 58
assert D_direct(1515312610) == 57 and D_direct(68728276381) == 61        # A19 (4)
print(ts(), "[2] level-local decimation law: D_direct == D_decim on 4000 consecutive +",
      "6000 randoms <= 1e8; A19 champion D-values reproduced (7,679,3495775,94385925,",
      "1515312610,4545937830,68728276381) = (14,19,45,48,57,58,61)")

# ---------- [3] exact sieve, j <= 1e7 ----------
B = 10**7
D = np.zeros(B+1, dtype=np.uint8)
S = np.arange(1, B+1, dtype=np.int64)
for w in range(15):
    p3w, p3w1 = tpow(w), tpow(w+1); Uw = U % p3w1
    g = ((Uw * (S % p3w)) % p3w1) // p3w
    bad = (((S // p3w) % 3) + g) % 3 == 2
    D[S[bad]] = w
    S = S[~bad]
alive = [int(v) for v in S]
w = 15
while alive:
    p3w = tpow(w); Mw = tpow(w+1); Uw = U % Mw
    nxt = []
    for j in alive:
        if (Uw*j % Mw) // p3w != 2: nxt.append(j)
        else: D[j] = w
    alive = nxt; w += 1
assert not alive
Dm = D[1:].astype(np.int16)
# spot: sieve == bigint ground truth
assert all(D_direct(j) == int(D[j]) for j in
           [1, 2, 3, 4, 6, 7, 100, 679, 2037, 3495775] +
           [random.randrange(1, B+1) for _ in range(300)])
# chain law, exhaustive 1e7/1e7
n3 = B // 3
jj = np.arange(1, n3+1)
viol = int(np.count_nonzero(D[3*jj].astype(np.int16) != D[jj].astype(np.int16) + 1))
assert viol == 0
runmax = np.maximum.accumulate(Dm)
isnew = np.concatenate(([True], Dm[1:] > runmax[:-1]))
ch = np.flatnonzero(isnew) + 1
champions_1e7 = [(int(i), int(D[i])) for i in ch]
mw_sieve = {}
for w in range(1, 60):
    idx = np.flatnonzero(Dm >= w)
    if idx.size == 0: break
    mw_sieve[w] = int(idx[0]) + 1
Dmax_sieve = {k: int(Dm[:10**k].max()) for k in range(1, 8)}
deep40 = [int(i) for i in np.flatnonzero(Dm >= 40) + 1]
hist_tail = {w: int((Dm == w).sum()) for w in range(30, 46)}
print(ts(), "[3] sieve 1e7: D_max =", Dmax_sieve[7], "at j = 3495775; champions",
      len(champions_1e7), "->", ", ".join(f"{j}({d})" for j, d in champions_1e7))
print(ts(), "[3] chain law D(3j)=D(j)+1: 0 violations in", n3, "pairs;",
      "deep tail D>=40:", deep40)

# ---------- [4] digit-tree branch & bound (exact m_w for any bound) ----------
LIMB = 14; L3E = tpow(LIMB)
def gamma_np(A, w):
    """digit_w(u*·a mod 3^(w+1)) for int64 array A (a < 3^w), w <= 38 (3-limb split)."""
    M = tpow(w+1); Uw = U % M
    ul = []
    x = Uw
    while x: ul.append(x % L3E); x //= L3E
    a0 = A % L3E; a1 = (A // L3E) % L3E; a2 = (A // L3E**2) % L3E
    K = len(ul) + 2
    C = [None]*(K+3)
    for i, ui in enumerate(ul):
        if ui:
            for slot, arr in ((i, a0), (i+1, a1), (i+2, a2)):
                C[slot] = ui*arr if C[slot] is None else C[slot] + ui*arr
    R = np.zeros(A.size, dtype=np.int64)
    k = 0
    while 14*k <= w:
        mod = tpow(w+1-14*k)
        ck = C[k] if C[k] is not None else 0
        R += (ck % mod) * tpow(14*k)
        R[R >= M] -= M
        k += 1
    return R // tpow(w)
def step_np(A, w, vmax):
    g = gamma_np(A, w)
    forb = (2 - g) % 3
    p3w = tpow(w)
    parts = []
    for d in (0, 1, 2):
        if d == 0:
            parts.append(A[forb != 0])
        else:
            c = A + d*p3w
            parts.append(c[(forb != d) & (c <= vmax)])
    return np.concatenate(parts)
def step_py(lst, w, vmax):
    p3w = tpow(w); M = tpow(w+1); Uw = U % M
    out = []; ap = out.append
    for a in lst:
        g = ((Uw*a) % M) // p3w
        forb = 2 - g if g < 2 else 0                    # (2-g) mod 3
        if forb != 0: ap(a)
        if forb != 1:
            c = a + p3w
            if c <= vmax: ap(c)
        if forb != 2:
            c = a + 2*p3w
            if c <= vmax: ap(c)
    return out
def prefixes(k, vmax):
    lvl = [0]
    for w in range(k):
        lvl = step_py(lvl, w, vmax)
    return lvl
def bfs_pass(a0, w0, vmax, W, mins, counts, deep, deep_from):
    A = np.array([a0], dtype=np.int64)
    w = w0
    while w <= 38:
        if A.size:
            counts[w] = counts.get(w, 0) + int(A.size)
            nz = A[A > 0]
            if nz.size:
                m = int(nz.min())
                if m < mins.get(w, 1 << 62): mins[w] = m
                if deep_from is not None and w >= deep_from:
                    deep.setdefault(w, set()).update(int(v) for v in nz)
        A = step_np(A, w, vmax)
        if A.size > 30_000_000: raise RuntimeError("frontier too big; raise ksplit")
        w += 1
    lst = [int(v) for v in A] if A.size else []
    while lst and w <= W:
        nz = [v for v in lst if v]
        if not nz: break
        counts[w] = counts.get(w, 0) + len(lst)
        m = min(nz)
        if m < mins.get(w, 1 << 62): mins[w] = m
        if deep_from is not None and w >= deep_from:
            deep.setdefault(w, set()).update(nz)
        lst = step_py(lst, w, vmax)
        w += 1
def champion_run(vmax, W, ksplit, deep_from=None, tag=""):
    mins, counts, deep = {}, {}, {}
    t0 = time.time()
    lv = [0]
    for w in range(ksplit):                  # build+record levels 1..ksplit-1 once
        lv = step_py(lv, w, vmax)
        if w+1 < ksplit:
            nz = [v for v in lv if v]
            counts[w+1] = counts.get(w+1, 0) + len(lv)
            if nz:
                m = min(nz)
                if m < mins.get(w+1, 1 << 62): mins[w+1] = m
    for a0 in lv:                            # lv = level-ksplit nodes = M_ksplit
        bfs_pass(a0, ksplit, vmax, W, mins, counts, deep, deep_from)
    E = 1
    while E in mins: E += 1
    print(ts(), f"[4] BFS {tag}: vmax = {vmax:.3e}, ksplit = {ksplit} ->",
          f"D_max = {E-1} (extinct at {E}), deepest j = {mins[E-1]}",
          f"[{time.time()-t0:.0f}s]")
    return mins, counts, deep, E-1

# engine self-test: BFS(1e7) == sieve
mins7, _, _, dmax7 = champion_run(B, 55, 0, tag="1e7 selftest")
assert dmax7 == Dmax_sieve[7]
assert all(mins7[w] == mw_sieve[w] for w in mw_sieve), \
    [(w, mins7.get(w), mw_sieve[w]) for w in mw_sieve if mins7.get(w) != mw_sieve[w]]
print(ts(), "[4] engine self-test: BFS(1e7) m_w == sieve m_w for w = 1..45; D_max = 45")

# A19 verification runs
A19_MW = {1: 1, 2: 3, 3: 4}
for w in range(4, 15): A19_MW[w] = 7
for w, v in {15: 21, 16: 63, 17: 189, 18: 567, 19: 679, 20: 2037}.items():
    A19_MW[w] = v
for w in range(21, 23): A19_MW[w] = 4111          # 4111 holds w=21..22 (D=22)
for w in range(23, 28): A19_MW[w] = 5215          # 5215 (23..27), D=27
for w, v in {28: 15645, 29: 46935, 30: 140805, 31: 422415,
             32: 1267245, 33: 2729236}.items():   # 5215's /3-chain then fresh 2729236 (D=33)
    A19_MW[w] = v
for w in range(34, 46): A19_MW[w] = 3495775
for w, v in {46: 10487325, 47: 31461975, 48: 94385925, 49: 283157775,
             50: 849473325}.items(): A19_MW[w] = v
for w in range(51, 58): A19_MW[w] = 1515312610
for w, v in {58: 4545937830, 59: 13637813490, 60: 40913440470, 61: 68728276381}.items():
    A19_MW[w] = v
runs = {}
for tag, (vmax, W, k) in {"1e8": (10**8, 55, 0), "1e9": (10**9, 56, 0),
                          "1e10": (10**10, 60, 1), "1e11": (10**11, 62, 0)}.items():
    mins, _, _, dmax = champion_run(vmax, W, k, tag=tag)
    runs[tag] = dmax
    if tag == "1e11":
        bad = [(w, mins[w], A19_MW[w]) for w in range(1, 62) if mins[w] != A19_MW[w]]
        assert not bad, bad
assert runs == {"1e8": 48, "1e9": 50, "1e10": 58, "1e11": 61}
print(ts(), "[4] A19 table m_w (w=1..61) EXACTLY reproduced (61/61 values);",
      "D_max(1e8,1e9,1e10,1e11) = 48,50,58,61 (A19: 48,?,58,61)")

# ---------- [5] extension runs ----------
final = None
ext_points = []
for vmax, k in [(10**12, 2), (3*10**12, 3), (10**13, 4)]:
    mins, counts, deep, dmax = champion_run(vmax, 79, k, deep_from=58, tag="EXT")
    final = (vmax, mins, counts, deep, dmax)
    ext_points.append((vmax, dmax))
    if dmax >= 70:
        break
vmax, mins, counts, deep, dmax = final
bad = [(w, mins[w], A19_MW[w]) for w in range(1, 62) if mins[w] != A19_MW[w]]
assert not bad, bad
MW = dict(A19_MW)
for w in range(62, dmax+1): MW[w] = mins[w]
# bigint re-verification of every m_w (>= w part)
assert all(D_direct(MW[w]) >= w for w in range(1, dmax+1))
assert D_direct(mins[dmax]) == dmax
champ_vals = [MW[1]] + [MW[w] for w in range(2, dmax+1) if MW[w] != MW[w-1]]
champ_D = {j: D_direct(j) for j in champ_vals}
def fact3(j):
    t = 0
    while j % 3 == 0: j //= 3; t += 1
    return t, j
print(ts(), "[5] EXTENDED champion table (distinct m_w, fresh = 3∤j):")
for j in champ_vals:
    t, s = fact3(j)
    tag = f"chain 3^{t}*{s} (D(s)={champ_D[s] if t else '-'})" if t else "FRESH"
    wlo = min(w for w in MW if MW[w] == j)
    whi = max(w for w in range(1, dmax+1) if MW[w] == j)
    print(f"    m_w = {j:>15,d}  w = {wlo}..{whi}  D = {champ_D[j]:>2}  {tag}")
print(ts(), "[5] m_w table tail:", "; ".join(f"w{w}:{MW[w]:,}" for w in range(60, dmax+1)))
print(ts(), "[5] deep survivors (j <= %.2e with D >= 58):" % vmax)
for w in sorted(deep):
    lst = sorted(deep[w])
    print(f"    D >= {w}: {len(lst)} j's; min chain-forms:",
          [f"{j}=3^{fact3(j)[0]}*{fact3(j)[1]}" for j in lst[:8]])

# ---------- [6] growth law ----------
fit_rows = []
xs, ys = [], []
for J, d in ([(10**k, Dmax_sieve[k]) for k in range(1, 8)] +
             [(10**8, runs["1e8"]), (10**9, runs["1e9"]),
              (10**10, runs["1e10"]), (10**11, runs["1e11"])] + ext_points):
    x = math.log(J)/math.log(1.5); xs.append(x); ys.append(d)
    fit_rows.append((J, d, x, d - x))
xs = np.array(xs); ys = np.array(ys)
Amat = np.vstack([xs, np.ones(len(xs))]).T
(a, b), res, _, _ = np.linalg.lstsq(Amat, ys, rcond=None)
pred = a*xs + b
rmax = float(np.max(np.abs(ys - pred)))
print(ts(), "[6] D_max(J) vs log_{3/2} J over", len(xs), "points (J = 1e1 .. %.1e):" % max(r[0] for r in fit_rows))
for J, d, x, off in fit_rows:
    print(f"    J = {J:>13,d}  D_max = {d:>3}  log_(3/2)J = {x:6.2f}  offset {off:+5.2f}")
print(ts(), f"[6] FIT: D_max = {a:.4f}*log_(3/2)J + {b:+.2f}; max|resid| = {rmax:.2f}",
      f"(slope {a:.3f} vs 1; implied survivor decay rho = {1.5**(1/a):.4f} vs 3/2)")
cw = {w: MW[w]/1.5**w for w in range(4, dmax+1)}
print(ts(), f"[6] m_w/(3/2)^w band over w=4..{dmax}: min = {min(cw.values()):.4f},",
      f"max = {max(cw.values()):.4f} (sawtooth: flat runs /1.5, chains x2)")
rat = {}
for w in range(2, dmax+1): rat.setdefault(MW[w]/MW[w-1], []).append(w)
summary = {f"x{r:g}": (f"{len(ws)} levels" if len(ws) > 3 else ws) for r, ws in sorted(rat.items())}
print(ts(), "[6] per-level growth ratios m_w/m_(w-1):", summary)
fresh = [(j, min(w for w in MW if MW[w] == j)) for j in champ_vals if j % 3 != 0]
fx = np.array([w for _, w in fresh][2:]); fy = np.array([math.log(j) for j, _ in fresh][2:])
A2 = np.vstack([fx, np.ones(len(fx))]).T
(al, be), *_ = np.linalg.lstsq(A2, fy, rcond=None)
print(ts(), f"[6] fresh-champion entry envelope: ln m = {al:.4f}*w + {be:.2f} ->",
      f"base = {math.exp(al):.4f} vs 3/2 = 1.5 (w = {fx.min()}..{fx.max()})")

# ---------- [7] receipts ----------
print(ts(), "[7] RECEIPT TABLE (all machine-checked above):")
for j in sorted(champ_vals):
    t, s = fact3(j)
    print(f"    j = {j:>15,d}  D = {champ_D[j]:>2}  = 3^{t}*{s}" + (f"  (s fresh D={champ_D[s]})" if t else "  (FRESH)"))
assert all(champ_D[j] == fact3(j)[0] + champ_D[fact3(j)[1]] for j in champ_vals)
print(ts(), "[7] chain law: D(3^t*s) = t + D(s) holds for every champion;",
      "exhaustive 1e7/1e7 sieve check above.")
print(ts(), f"[7] EXTINCTION RECEIPT: M_inf cap Z cap [1, {vmax:.2e}] = empty —",
      f"every 1 <= j <= {vmax:.2e} has udigit j w = 2 for some w <= {dmax}.")
print(ts(), "[7] LEAN CONJUNCTS (GSTUSTARSocket.champion_receipts extension):")
newj = [j for j in champ_vals if j not in
        (7, 679, 3495775, 94385925, 4545937830, 68728276381)]
for j in sorted(newj):
    print(f"    (∀ v : Nat, v < {champ_D[j]} → udigit {j} v ≠ 2) ∧ udigit {j} {champ_D[j]} = 2")
out = {"MW": MW, "champ_vals": champ_vals, "champ_D": champ_D,
       "dmax": dmax, "vmax": vmax, "runs": runs, "Dmax_sieve": Dmax_sieve,
       "deep": {str(w): sorted(v) for w, v in deep.items()},
       "fit": {"a": float(a), "b": float(b), "rmax": rmax, "npts": int(len(xs))}}
with open("/home/z/my-project/swarm/forge/v05_results.json", "w") as f:
    json.dump(out, f, indent=1)
print(ts(), "[7] saved v05_results.json; DONE.")
