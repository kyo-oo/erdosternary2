# v21_sweep.py — corrected tree conventions + main v-sweep with anchor-zone death classification.
import sys, time
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V21')
from v21_core import *
from collections import Counter, defaultdict

t0 = time.time()
print("=== TREE LAWS (correct conventions) ===")
# N^eps_t := {v in [0,3^t): 4^(3v+eps) quiet mod 3^(t+2)}  (digits 0..t+1); claim |N|=2^t, binary tree.
for eps in (0, 1):
    prev = None
    for t in range(0, 11):
        m = 3 ** (t + 2)
        S = [v for v in range(3 ** t) if quiet_mod(pow(4, 3 * v + eps, m), t + 2)]
        print(f"eps={eps} t={t:2d} |N_t|={len(S):6d} pred 2^t={2**t} {'OK' if len(S)==2**t else 'MISMATCH'}")
        prev = S
print(f"[{time.time()-t0:.1f}s]")

print("=== BRANCHING on N-tree: each node exactly 2 of 3 kids survive; killed kid r* satisfies face-odometer ===")
bad = 0; nodes = 0; killed_hist = Counter()
for eps in (0, 1):
    for t in range(0, 8):
        m = 3 ** (t + 3)
        for v in range(3 ** t):
            if not quiet_mod(pow(4, 3 * v + eps, 3 ** (t + 2)), t + 2):
                continue
            nodes += 1
            kids = []
            for r in range(3):
                vv = v + r * 3 ** t
                kids.append(quiet_mod(pow(4, 3 * vv + eps, m), t + 3))
            if sum(kids) != 2:
                bad += 1
            killed = [r for r in range(3) if not kids[r]]
            if len(killed) == 1:
                killed_hist[(eps, killed[0])] += 1
print(f"nodes={nodes} bad={bad} (expect 0); killed-kid residue histogram {dict(killed_hist)}")
print(f"[{time.time()-t0:.1f}s]")

print("=== FACE-ODOMETER: d_j(4^(3(v+r*3^(j-2))+eps)) r=0,1,2 is a permutation of {0,1,2} for j>=2 ===")
bad = 0; tested = 0
for eps in (0, 1):
    for j in range(2, 9):
        m = 3 ** (j + 1)
        for v in range(0, 3 ** (j - 2) * 3, 3 ** (j - 2) if j > 2 else 1):
            vals = sorted(d3(j, pow(4, 3 * (v + r * 3 ** (j - 2)) + eps, m)) for r in range(3))
            tested += 1
            if vals != [0, 1, 2]:
                bad += 1
print(f"face-odometer permutation tests={tested} violations={bad} (expect 0)")
print(f"[{time.time()-t0:.1f}s]")

print("=== MAIN SWEEP: v in [5,3000], both eps: death column + zone classification ===")
ZONES = ['pre', 'A1', 'Bw', 'A2', 'BCw', 'A34', 'tail']
def zone_of(j, p):
    if j is None: return 'QUIET?!'
    if j < p + 1: return 'pre'
    if j == p + 1: return 'A1'
    if j < 2 * p + 1: return 'Bw'
    if j == 2 * p + 1: return 'A2'
    if j < 3 * p: return 'BCw'
    if j <= 3 * p + 1: return 'A34'
    return 'tail'

zone_counts = {eps: Counter() for eps in (0, 1)}
deep = {eps: [] for eps in (0, 1)}
A1_ground = {eps: Counter() for eps in (0, 1)}
anchor34_ground = {eps: Counter() for eps in (0, 1)}
p_hist = Counter()
cross_ok = 0; cross_bad = 0
maxdepth = {0: (0, None), 1: (0, None)}
for v in range(5, 3001):
    X = 4 ** v
    for eps in (0, 1):
        s = m2_split(X, eps, check=(v < 50))
        p = s['p']
        p_hist[p] += 1
        # walk to death (cap 3p+400)
        dA = digits3(s['A']); dB = digits3(s['B']); dC = digits3(s['C']); dD = digits3(s['D'])
        lenA, lenB, lenC, lenD = len(dA), len(dB), len(dC), len(dD)
        assert lenA <= 3 * p + (2 if eps else 0), "A span claim failed"
        kappa = 0; dc = None; rec = {}
        for j in range(0, 3 * p + 400):
            g = dA[j] if j < lenA else 0
            if j >= p + 1:
                i = j - (p + 1)
                g += dB[i] if i < lenB else 0
            if j >= 2 * p + 1:
                i = j - (2 * p + 1)
                g += dC[i] if i < lenC else 0
            if j >= 3 * p:
                i = j - 3 * p
                g += dD[i] if i < lenD else 0
            t = g + kappa
            if j in (p + 1, 2 * p + 1, 3 * p, 3 * p + 1):
                rec[j] = (g, kappa, t % 3)
            if t % 3 == 2:
                dc = j; break
            kappa = t // 3
            if kappa == 0 and j > 3 * p + 20 and g == 0:
                # landscape dead and carry dead beyond blocks: face quiet if all blocks ended
                if j >= max(lenA, p + 1 + lenB, 2 * p + 1 + lenC, 3 * p + lenD):
                    break
        if dc is None:
            print(f"!! v={v} eps={eps}: no death found within window — INVESTIGATE")
            continue
        zone_counts[eps][zone_of(dc, p)] += 1
        if dc > maxdepth[eps][0]:
            maxdepth[eps] = (dc, (v, p))
        if dc > 3 * p + 1:
            deep[eps].append((v, p, dc))
        if p + 1 in rec:
            A1_ground[eps][rec[p + 1][0]] += 1  # g at A1 = d_{p+1}(A) + 2 (B seed); ground A digit = g-2
        if 3 * p in rec:
            anchor34_ground[eps][rec[3 * p][0]] += 1
        # cross-check method 2 for a sample
        if v <= 60 or v % 250 == 0:
            dc2 = face_death_direct(v, eps, cap=dc + 1)
            if dc2 == dc:
                cross_ok += 1
            else:
                cross_bad += 1
                print(f"CROSS MISMATCH v={v} eps={eps} machine={dc} direct={dc2}")
print("zone death counts (zone: death col j vs anchors p+1,2p+1,3p,3p+1):")
for eps in (0, 1):
    tot = sum(zone_counts[eps].values())
    print(f"eps={eps} total={tot}: " + ", ".join(f"{z}={zone_counts[eps][z]}" for z in ZONES))
print(f"first2(4^v)=p histogram over sweep (both eps): {dict(sorted(p_hist.items()))}")
print(f"landscape G at death-anchored A1 (g = d(p+1,A)+2): eps0 {dict(A1_ground[0])} eps1 {dict(A1_ground[1])}")
print(f"landscape G at column 3p: eps0 {dict(anchor34_ground[0])} eps1 {dict(anchor34_ground[1])}")
print(f"deepest deaths: eps0 {maxdepth[0]} eps1 {maxdepth[1]}")
print(f"cross-check (machine vs direct first2): ok={cross_ok} bad={cross_bad}")
ne0 = len(deep[0]); ne1 = len(deep[1])
print(f"pure-tail deaths (>3p+1): eps0 {ne0}, eps1 {ne1}; deepest tail examples eps0 {deep[0][:3]} ... eps1 {deep[1][:3]}")
print(f"[{time.time()-t0:.1f}s]")
