# KB-06 run 1: the a-census (M3) + psi prefix machine (M4), p = 1..14, cross-check.
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KB-06')
from kb06_lib import *

print("=" * 78)
print("KB-06 RUN 1: G(p) census, two independent methods (M3 a-census, M4 psi-machine)")
print("=" * 78)

# --- structural law verifications (cycle rigidity receipts) ---
print("\n--- cycle-law receipts ---")
ok1 = ok2 = ok3 = True
for T in range(2, 41):
    m = 3 ** T
    if pow(4, 3 ** (T - 1), m) != 1: ok1 = False
    if pow(4, 3 ** (T - 2), m) == 1: ok1 = False   # order is exactly 3^(T-1)
for T in range(3, 41):
    m = 3 ** T
    if pow(64, 3 ** (T - 2), m) != 1: ok2 = False
    if pow(64, 3 ** (T - 3), m) == 1: ok2 = False  # order is exactly 3^(T-2)
for t in range(0, 39):
    mu = (pow(4, 3 ** t, 3 ** (t + 2)) - 1) // 3 ** (t + 1)
    if mu % 3 == 0: ok3 = False
print(f"ord(4) mod 3^T == 3^(T-1) for T=2..40: {ok1}")
print(f"ord(64) mod 3^T == 3^(T-2) for T=3..40: {ok2}")
print(f"mu_t = (4^(3^t)-1)/3^(t+1) is a 3-adic unit for t=0..38: {ok3}")

# --- the psi-shift identity (foundation of the top-test): random check ---
print("\n--- psi-shift identity psi(y+2*3^k) = psi(y)+2*3^k (mod 3^(k+1)) ---")
import random
random.seed(114)
bad = 0
for _ in range(20000):
    k = random.randint(1, 25)
    y = random.randint(0, 3 ** k - 1)
    if (psi(y + 2 * 3 ** k) - psi(y) - 2 * 3 ** k) % 3 ** (k + 1) != 0:
        bad += 1
print(f"random y,k checks: 20000, failures: {bad}")

# --- prefix machine table ---
print("\n--- P_l table (quiet y prefixes with quiet psi), l = 0..13 ---")
Ps = P_machine(13)
for l in range(14):
    print(f"  P_{l:2d}: |P| = {len(Ps[l]):6d}   density vs 2^l = {Fraction(len(Ps[l]), 2**l)}   vals={Ps[l] if len(Ps[l])<=12 else str(Ps[l][:12])+'...'}")

# --- census p = 1..14: M3 vs M4 ---
print("\n--- census: |G(p)| and verdicts, M3 (a-census) vs M4 (psi machine) ---")
print(f"{'p':>3} {'|AP|':>6} {'|P_{p-1}|':>9} {'|G| M3':>7} {'|G| M4':>7} {'agree':>6} {'max death digit':>15} {'#deaths at p+1 (=|P_{p-1}|)':>26} verdict")
census = {}
for p in range(1, 15):
    G3, hist, mx = G_census_m3(p)
    G4, ov = G_census_m4(p, Ps) if p - 1 < len(Ps) else (None, None)
    if G4 is not None:
        agree = sorted(G3) == G4
    else:
        G4 = []
        agree = None
    npat = len(build_prefix_vals(p))
    death_top = hist.get(p + 1, 0)
    verdict = "KILLED" if not G3 else "SURVIVORS"
    census[p] = (G3, hist, mx)
    print(f"{p:>3} {npat:>6} {len(Ps[p-1]) if p-1 < len(Ps) else -1:>9} {len(G3):>7} {len(G4):>7} {str(agree):>6} {mx if G3 is None or not G3 else '-':>15} {death_top:>26} {verdict}")

print("\n--- witness details ---")
def base3(x):
    s = []
    while x:
        s.append(x % 3); x //= 3
    return ''.join(map(str, reversed(s))) or '0'
for p in range(1, 15):
    G3, hist, mx = census[p]
    if G3:
        print(f"  p={p}: G(p) = {G3}   (a-classes mod 3^{p+1})")
        for a in G3:
            print(f"       a={a} = {base3(a)}_3")
print("\n--- death histograms (first bad digit of a^3, per p) ---")
for p in range(1, 15):
    G3, hist, mx = census[p]
    if not G3:
        print(f"  p={p}: {dict(sorted(hist.items()))}  max={mx} (=p+1 razor-thin: {mx==p+1})")

def base3(x):
    s = []
    while x:
        s.append(x % 3); x //= 3
    return ''.join(map(str, reversed(s))) or '0'
