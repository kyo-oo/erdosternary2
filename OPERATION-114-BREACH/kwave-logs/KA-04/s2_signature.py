# s2_signature.py — ROUTE 2: killed-digit mirror + viable-root census + permeability.
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KA-04")
from ka04_lib import *

print("=" * 78)
print("KA-04 ROUTE 2 — kill signatures j*(r_t) = (2 - d_{t+1}(kappa*r_t^3)) mod 3")
print("=" * 78)

def sig_table(n, kap, label):
    L = span(n)
    tmax = 3 * span(kap * n**3) + 3
    sig = kill_signature(n, kap, tmax)
    # verify along the actual path: e_t != j*(r_t) at every fertile level
    ok = True
    for t in range(1, tmax):
        e = digit(n, t)
        if e == sig[t]:
            ok = False
            print(f"  !! PATH VIOLATION at t={t}: e_t={e} == j*(r_t)={sig[t]}")
    print(f"{label}: span={L} sig[1..40] = {sig[1:41]}")
    print(f"   path avoids kill at all levels 1..{tmax-1}: {ok}")
    return sig

sig562 = sig_table(562, 1, "562     (F0 core)")
sig7489 = sig_table(7489, 1, "7489    (F0 core)")
sig61933 = sig_table(61933, 1, "61933   (F0 core)")
sig1959 = sig_table(1959572833924, 1, "1959... (F0 core)")
sig653 = sig_table(653190945016, 1, "653...  (F0 forest member = 562*(3^19+1))")
sig871 = sig_table(871070230939, 4, "871...  (F1 primitive)")

print()
print("=" * 78)
print("SHIFT-INVARIANCE TEST: signature of forest member vs core, shift = j+1")
print("=" * 78)
c, j = 562, 19
n = c * (3**j + 1)
kap = 1
tmax = 3 * span(kap * n**3) + 3
sigN = kill_signature(n, kap, tmax)
sigC = kill_signature(c, kap, 3 * span(kap * c**3) + 3)
# deep window: t >= j+1+span(c) so that c's node is full c; and t+1 <= j+1+D
Dc = max(i for i, d in enumerate(digits(kap * c**3)) if d)
lo, hi = j + 1 + span(c), j + 1 + Dc
matches = sum(1 for t in range(lo, hi + 1) if sigN[t] == sigC[t - j - 1])
total = hi - lo + 1
print(f"window t in [{lo},{hi}] (shift j+1={j+1}): matches {matches}/{total}")
print(f"  sigN[{lo}:{hi+1}] = {sigN[lo:hi+1]}")
print(f"  sigC[shifted]    = {[sigC[t-j-1] for t in range(lo, hi+1)]}")
assert matches == total, "shift-invariance FAILED in clean deep window"

# also compare on the WHOLE signature with best shift (informational):
best = None
for s in range(1, 80):
    m = sum(1 for t in range(max(s, 1), min(len(sigN), len(sigC) + s)) if sigN[t] == sigC[t - s])
    tot = min(len(sigN), len(sigC) + s) - max(s, 1)
    if best is None or m / tot > best[2]:
        best = (s, m, m / tot, tot)
print(f"best full-signature shift: shift={best[0]} matches={best[1]}/{best[3]} = {best[2]:.2f}")

print()
print("primitive 871... signature vs 562-family signatures (should share nothing):")
for s in range(1, 80):
    m = sum(1 for t in range(max(s, 1), min(len(sig871), len(sig562) + s)) if sig871[t] == sig562[t - s])
    tot = min(len(sig871), len(sig562) + s) - max(s, 1)
    if m == tot and tot >= 5:
        print(f"  !! full match with shift {s} over {tot} levels")
print("  (no output above = no perfect shifted match vs 562; primitive confirmed)")

print()
print("=" * 78)
print("VIABLE-ROOT CENSUS — level-p unit nodes whose 2-child is alive")
print("  root viability: n0 quiet, 3-|n0, kappa*n0^3 quiet mod 3^{p+1} (fertile node),")
print("  and d_{p+1}(kappa*n0^3) != 0 (2-child survives its next-level test)")
print("=" * 78)
for kap, name in [(1, "F0"), (4, "F1")]:
    print(f"--- {name} tree ---")
    for p in range(1, 13):
        # level-p fertile unit nodes: quiet(kappa*r^3 mod 3^{p+1})
        cntfert = 0
        cntviab = 0
        for r0 in range(1, 3**p, 2):  # hmm need 3-|r; iterate all r mod 3^p with r%3!=0
            pass
        # faster: walk the tree level by level (unit fertile tree = 2-regular)
        lev = [1]
        for t in range(1, p):
            new = []
            p3 = 3**t
            for r in lev:
                if digit(kap * r**3, t) <= 1:
                    new.extend([r, r + p3, r + 2 * p3])
            lev = new
        # lev = level-p survivors quiet mod 3^p (all-or-nothing children of level p-1 fertiles)
        # fertile at level p: d_p(kappa r^3) != 2 ; viable: additionally d_{p+1} != 0
        for r in lev:
            if digit(kap * r**3, p) <= 1:
                cntfert += 1
                if digit(kap * r**3, p + 1) != 0:
                    cntviab += 1
        print(f"  p={p:2d}: level-p fertile unit nodes={cntfert} (2^{p-1}={2**(p-1)}), "
              f"2-permeable={cntviab}  fraction={cntviab/max(cntfert,1):.3f}")

print()
print("=" * 78)
print("PERMEABILITY DISTRIBUTION of D_t = d_{t+1}(kappa*r^3) over level-t fertile unit nodes")
print("=" * 78)
for kap, name in [(1, "F0"), (4, "F1")]:
    lev = [1]
    for t in range(1, 13):
        p3 = 3**t
        new = []
        for r in lev:
            if digit(kap * r**3, t) <= 1:
                new.extend([r, r + p3, r + 2 * p3])
        lev = new
        # now lev = quiet mod 3^t (level t survivors); classify D_t
        hist = [0, 0, 0]
        for r in lev:
            hist[digit(kap * r**3, t + 1)] += 1
        tot = sum(hist)
        print(f"  {name} t={t:2d}: D=0 (2-child dead): {hist[0]:6d}  D=1: {hist[1]:6d}  "
              f"D=2 (0-child dead): {hist[2]:6d}   2-permeable fraction={(hist[1]+hist[2])/tot:.3f}")
        # note: lev here = all unit residues quiet mod 3^{t+1}? no: quiet mod 3^{t+1} requires
        # d_t <= 1 which we imposed when building 'new' from level t-1... see assert:
    print("  (counts above: |S_t^unit| = 3*2^(t-2) for t>=2)")
