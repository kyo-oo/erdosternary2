import sys, os, random; sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from V6COMMON import d, digits_lsb, quiet, first2, span, face_decompose

R = []
def runs1(x):
    """maximal 1-runs of quiet x: list of (start, len) LSB-indexed, ascending."""
    ds = digits_lsb(x); out = []; i = 0
    while i < len(ds):
        if ds[i] == 1:
            j = i
            while j < len(ds) and ds[j] == 1: j += 1
            out.append((i, j-i)); i = j
        else: i += 1
    return out

# ---------- Q1: cascade law + tiling iff, exhaustive quiet X with 4|X, X < 3^16 ----------
def gen_quiet(NB):  # all quiet x with span <= NB (x < 3^NB)
    for m in range(1 << NB):
        x = 0
        for i in range(NB):
            if (m >> i) & 1: x += 3**i
        yield x
iff_ok = iff_tot = else_ok = else_tot = top_ok = top_tot = 0
viol = []
for x in gen_quiet(16):
    if x < 4 or x % 4: continue
    rs = runs1(x)
    alleven = all(L % 2 == 0 for _, L in rs)
    q4 = x // 4
    # tiling iff: x/4 quiet <=> all 1-runs even
    lhs = quiet(q4); iff_tot += 1
    if lhs == alleven: iff_ok += 1
    else: viol.append(('IFF', x))
    if not alleven:  # else branch of cascade law
        odd_runs = [(s, L) for s, L in rs if L % 2 == 1]
        e = odd_runs[0][0] + odd_runs[0][1] - 1  # end of first odd run
        else_tot += 1
        k = first2(q4)
        ok = (k == e + 1) and d(e, q4) == 1 and d(e+1, q4) == 2
        if ok: else_ok += 1
        else: viol.append(('ELSE', x, k, e))
        # first odd run never the top run
        if odd_runs[0] is not rs[-1] and odd_runs[0] != rs[-1]: top_ok += 1
        else: viol.append(('TOP', x))
        top_tot += 1
R.append(f"Q1 quiet X, 4|X, X<3^16: tiling iff (X/4 quiet <=> all 1-runs even): {iff_ok}/{iff_tot}; else-branch (first2(X/4)=e+1, digits (1,2) at (e,e+1) of X/4): {else_ok}/{else_tot}; first-odd-run-not-top: {top_ok}/{top_tot}; violations: {viol[:5]} (total {len(viol)})")

# ---------- Q2: random extension to 3^24 ----------
rng = random.Random(114)
ok2 = tot2 = 0
for _ in range(20000):
    NB = rng.randint(17, 24); m = rng.getrandbits(NB)
    x = sum(3**i for i in range(NB) if (m >> i) & 1)
    if x < 4 or x % 4: continue
    rs = runs1(x); alleven = all(L % 2 == 0 for _, L in rs)
    tot2 += 1
    if quiet(x//4) == alleven: ok2 += 1
R.append(f"Q2 random quiet X with 4|X, spans 17..24 (20k draws, {tot2} valid): iff holds {ok2}/{tot2}")

# ---------- Q3: spine + ladder on powers ----------
bad_spine = [m for m in range(0, 404) if quiet(4**m) != (m in (0,1,4))]
R.append(f"Q3 spine 4^m quiet <=> m in {{0,1,4}}, m<=403: violations {bad_spine} (banked: m<=150000)")
# ladder: every m>=5: 4^m, 4^(m-1), ..., hits exponent ≡ 2 mod 3 within <= 2 steps unless m ≡ 2 (mod 3) itself
lad_bad = []
for m in range(5, 404):
    if m % 3 == 2: continue
    k = 0
    while (m - k) % 3 != 2: k += 1
    if k > 2 or quiet(4**(m-k)): lad_bad.append(m)
R.append(f"Q4 /4-ladder: for every m in [5,403] with m≢2 (mod 3), the exponent m-k≡2 (mod 3) is reached with k<=2 and 4^(m-k) loud (=7 mod 9): violations {lad_bad}")

# ---------- Q5: pinned portrait on faces (hypothetical-quiet derivation receipts) ----------
bad9 = []
for v in range(5, 501):
    X0 = 4**(3*v); X1 = 4**(3*v+1)
    if X0 % 9 != 1: bad9.append(('X0', v))
    if X0 // 4 % 9 != 7: bad9.append(('X0/4', v))
    if X1 % 9 != 4: bad9.append(('X1', v))
    if X1 // 4 % 9 != 1: bad9.append(('X1/4', v))
R.append(f"Q5 face mod-9 receipts, v in [5,500]: 4^(3v)≡1 (unit run length exactly 1: d0=1,d1=0); 4^(3v-1)≡7=21_3 (Thm-1 wall); 4^(3v+1)≡4=11_3 (unit run length >=2); 4^(3v)≡1: violations {bad9}")

# ---------- Q6: the pinned portrait ON THE FOUR CORES ----------
R.append("Q6 cores realize the falsifier's pinned portrait (quiet witnesses):")
for c, eps in [(562,0),(7489,0),(61933,0),(871070230939,1)]:
    q = 4**eps * c**3
    assert quiet(q)
    rs = runs1(q)
    odd_runs = [(s,L) for s,L in rs if L%2==1]
    e = odd_runs[0][0] + odd_runs[0][1] - 1
    k = first2(q//4)
    ok_loc = (k == e+1) and d(e, q//4) == 1 and d(e+1, q//4) == 2
    not_top = odd_runs[0] != rs[-1]
    R.append(f"   core {c} (eps={eps}): face q quiet, runs={rs}; first odd run {odd_runs[0]}, e={e}; q/4 loud first2={k}, digits (1,2) at (e,e+1) of q/4: {ok_loc}; first odd run not top: {not_top}; # odd runs: {len(odd_runs)}")

# ---------- Q7: F1 core all-even sub-case: is c^3 (the partner) quiet? ----------
R.append("Q7 partner faces (F1 core): q/4 = c^3 quiet? (all-even sub-case realized?)")
c, eps = 871070230939, 1
q = 4*c**3
R.append(f"   c=871070230939: q=4c^3 quiet={quiet(q)}; q/4=c^3 quiet={quiet(c**3)}; first2(c^3)={first2(c**3)}")
for c0 in (562, 7489, 61933):
    R.append(f"   F0 core {c0}: face c^3 quiet; partner 4*c^3 quiet? {quiet(4*c0**3)} (if quiet, this c0 would also be an F1 core => all-even sub-case witness)")

# ---------- Q8: counterexample search: quiet 4^m with all runs even (m>=5) ----------
found = [m for m in range(5, 300) if quiet(4**m) and all(L % 2 == 0 for _, L in runs1(4**m))]
R.append(f"Q8 search quiet 4^m (m in [5,300)) with all 1-runs even: found {found} (expected none: all 4^m loud here anyway; the THEOREM is conditional: IF quiet then odd run exists, via cascade+Thm1)")

print("\n".join(R))
