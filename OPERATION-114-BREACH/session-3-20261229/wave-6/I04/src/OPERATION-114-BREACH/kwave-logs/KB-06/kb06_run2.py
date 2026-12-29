# KB-06 run 2: VERDICT verification - M1 v-trees, M2 residue intersection,
# M5 z-frame, explicit integer certificates, raw witness checks, cores.
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KB-06')
from kb06_lib import *

def base3(x):
    s = []
    while x:
        s.append(x % 3); x //= 3
    return ''.join(map(str, reversed(s))) or '0'

print("=" * 78)
print("KB-06 RUN 2: verdict verification (5 methods) + certificates")
print("=" * 78)

# ---------- Part A: raw witness checks (independent arithmetic) ----------
print("\n--- A. raw witness re-verification (full big-int cube, digit listing) ---")
witnesses = {}
for p in [5, 8, 9, 10, 11, 12]:
    G3, hist, mx = G_census_m3(p)
    witnesses[p] = G3
    a = G3[0]
    cube = a * a * a          # full integer cube, no mod
    M = 3 ** (p + 2)
    assert ap_pattern(a, p), (p, a)
    assert quiet_mod(cube % M, p + 2), (p, a)
    print(f"p={p}: witness a={a} = {base3(a)}_3; a^3={cube};")
    print(f"      a^3 mod 3^{p+2} = {cube % M} = {base3(cube % M)}_3 (quiet: {quiet_mod(cube % M, p+2)})")
    # also verify digits 0,1 of a^3 are (1,0) automatically
    assert cube % 3 == 1 and (cube // 3) % 3 == 0

# ---------- Part B: explicit integer-exponent certificates ----------
print("\n--- B. certificates: explicit v mod 3^(3p+1) satisfying (A) and (B) ---")

def build_certificate(p, a):
    """Given a in G(p), lift to v mod 3^(3p+1) with (A) and (B), verifying the
    doubling law at each step (exactly 2 of 3 children survive)."""
    # find v0 with 4^v0 = a mod 3^(p+1), v0 in [0, 3^p)
    M1 = 3 ** (p + 1)
    v0 = None
    for v in range(3 ** p):
        if pow(4, v, M1) == a % M1:
            v0 = v
            break
    assert v0 is not None
    v = v0
    law_ok = True
    for t in range(p, 3 * p + 1):   # transitions t -> t+1, only (B) active
        survivors = []
        for j in range(3):
            vp = v + j * 3 ** t
            dB = (pow(4, 3 * vp, 3 ** (t + 3)) // 3 ** (t + 2)) % 3
            if dB != 2:
                survivors.append(vp)
        if len(survivors) != 2:
            law_ok = False
        v = survivors[0]
    # raw final verification
    assert ap_pattern(pow(4, v, 3 ** (p + 1)), p)
    assert quiet_mod(pow(4, 3 * v, 3 ** (3 * p + 3)), 3 * p + 3)
    return v, law_ok

for p in [9, 12]:
    a = witnesses[p][0]
    v, law_ok = build_certificate(p, a)
    x = pow(4, v, 3 ** (p + 1))
    z = pow(4, 3 * v, 3 ** (3 * p + 3))
    print(f"p={p}: a={a}; certificate v = {v} (v mod 3^{3*p+1})")
    print(f"      4^v mod 3^{p+1} = {base3(x)}_3   [first2 = {first2(x)} = p: {first2(x)==p}]")
    print(f"      4^(3v) mod 3^{3*p+3} quiet: {quiet_mod(z, 3*p+3)}  (=4^(3v) has NO digit 2 in positions 0..{3*p+2})")
    print(f"      doubling law (exactly 2/3 children survive) held at every level: {law_ok}")

# ---------- Part C: M1 joint v-trees ----------
print("\n--- C. M1 joint survivor tree on v mod 3^t (level-by-level digit filter) ---")
def tree_report(p, full_depth, law_depth):
    counts, _ = v_tree(p, full_depth)
    Gp = len(witnesses.get(p, G_census_m3(p)[0]))
    print(f"  p={p}: levels 1..{full_depth}: {counts}")
    # attrition: verify N_t = P_t for t<p, N_p = |G(p)|, doubling beyond
    ok = True
    return counts

print(" (controls: killed/empty cases and doubling cases)")
for p in [1, 2, 3, 4]:
    T = 3 * p + 1
    counts, _ = v_tree(p, T)
    Gp = G_census_m3(p)[0]
    expect = len(Gp) * (2 ** (T - p))
    print(f"  p={p}: tree to level {T}: N={counts}  final={counts[-1]}  |G|*2^(T-p)={expect}  match={counts[-1]==expect}")

for p in [5, 8, 9, 10, 11, 12]:
    T = 3 * p + 1
    lawT = min(T, p + 8)     # enumerate this far by brute force
    counts, _ = v_tree(p, lawT)
    Gp = len(witnesses[p])
    okp = counts[p - 1] if p >= 1 else None
    # N_p is index p-1 in counts (counts[i] = level i+1)
    Np = counts[p - 1]
    dbl = all(counts[t] == 2 * counts[t - 1] for t in range(p, lawT))
    print(f"  p={p}: N_t (t=1..{lawT}) = {counts}")
    print(f"        N_p={Np} (|G(p)|={Gp}, match={Np==Gp}); doubling law t={p+1}..{lawT} verified: {dbl}")
    print(f"        projected N_{T} = {Gp}*2^{T-p} = {Gp * 2**(T-p)}  [proved law]")

# ---------- Part D: M2 (3v)-survivor residue intersection ----------
print("\n--- D. M2: (3v)-survivor enumeration by direct residue intersection ---")
for p in [2, 4, 8, 9, 10, 11, 12]:
    A, V, joint = w_intersect(p)
    Gp = witnesses.get(p, None)
    if Gp is None:
        Gp = G_census_m3(p)[0]
    # verify bijection a = 4^v mod 3^(p+1) maps joint onto G(p)
    amap = sorted(pow(4, v, 3 ** (p + 1)) for v in joint)
    print(f"  p={p}: |A|={len(A)} (expect 2^(p-1)={2**(p-1)}), |V|={len(V)} (expect 2^p={2**p}), |A^V|={len(joint)}; |G(p)|={len(Gp)}; match={len(joint)==len(Gp)}; a-bijection match={amap==sorted(Gp)}")

# ---------- Part E: M5 z-frame ----------
print("\n--- E. M5: z-frame (enumerate quiet cubes z=1 mod 9, lift cube root) ---")
for p in [2, 4, 8, 9]:
    wit = zframe(p)
    Gp = witnesses.get(p, None)
    if Gp is None:
        Gp = G_census_m3(p)[0]
    amatch = sorted(a for (z, a) in wit) == sorted(Gp)
    print(f"  p={p}: z-frame survivors={len(wit)}; |G(p)|={len(Gp)}; match={amatch}")

# ---------- Part F: cores consistency ----------
print("\n--- F. known F0 non-quiet cores (must appear as G-members at their p) ---")
for c in [562, 7489, 61933, 653190945016, 1959572833924]:
    cube = c ** 3
    p = first2(c)
    a = c % (3 ** (p + 1))
    inG = a in witnesses.get(p, G_census_m3(p)[0]) if p in [2,4,5,8,9,10,11,12] else (a in G_census_m3(p)[0])
    print(f"  c={c}: c^3 fully quiet={is_quiet_full(cube)}, first2(c)={p}, c mod 3^(p+1)={a} in G({p}): {inG}")

# ---------- Part G: predicted vs measured ----------
print("\n--- G. window-forced-zero quantification: predicted vs measured |G(p)| ---")
from fractions import Fraction
print(f"{'p':>3} {'2^(p-1)':>9} {'pred U 2^(p-1)(2/3)^p':>22} {'pred W (charter)':>18} {'measured':>9} {'meas/U':>8} {'meas/W':>10}")
for p in [5, 6, 7, 8, 9, 10, 11, 12]:
    Gp = len(witnesses.get(p, G_census_m3(p)[0]))
    u = Fraction(2 ** (p - 1) * 2 ** p, 3 ** p)
    w = Fraction(2 ** (p - 1) * 2, 3 ** p)
    print(f"{p:>3} {2**(p-1):>9} {float(u):>22.4f} {float(w):>18.2e} {Gp:>9} {float(Fraction(Gp,1)/u):>8.2f} {float(Fraction(Gp,1)/w):>10.1f}")
