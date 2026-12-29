"""Attack T4: tiling law. n in F_eps <=> n(3^j+1) in F_eps for j >= M+1 ; digit 2 at 3M for j=M (Q quiet, 3-free)."""
import sys, random
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-2/I-02")
from engine_i02 import digits, quiet, first2, span, r, inF

def d(x, p):
    return (x // 3 ** p) % 3

def check(n, eps, stats, big=True):
    """Check T4 on (n, eps). Returns list of violations."""
    Q = (4 ** eps) * n ** 3
    M = span(Q)
    q = quiet(Q)
    viol = []
    js = list(range(M + 1, M + 7))
    if big:
        js += [2 * M, 3 * M, 7 * M + 1, 50, 100, 173]
        js = sorted(set(j for j in js if j >= M + 1))
    for j in js:
        P = (4 ** eps) * (n * (3 ** j + 1)) ** 3
        if quiet(P) != q:
            viol.append(('iff', j))
        stats['pairs'] += 1
        # structural: digit string of P is 4 disjoint copies of Q's string
        if not big and j <= M + 7:
            qs = digits(Q)
            for s in (0, j + 1, 2 * j + 1, 3 * j):
                for i, dd in enumerate(qs):
                    if d(P, s + i) != dd:
                        viol.append(('copy', j, s, i))
                        break
    # j = M
    P = (4 ** eps) * (n * (3 ** M + 1)) ** 3
    if q and n % 3 != 0:
        if d(P, 3 * M) != 2:
            viol.append(('j=M digit', d(P, 3 * M)))
        if quiet(P):
            viol.append(('j=M quiet',))
        stats['jM'] += 1
    if q and n % 3 == 0:
        if not quiet(P):
            viol.append(('j=M 3|n not quiet',))
        stats['jM3'] += 1
    stats['n'] += 1
    return viol

random.seed(114)
stats = {'pairs': 0, 'n': 0, 'jM': 0, 'jM3': 0}
viol_all = []
families = {}
# (a) all 3-free n <= 3^9 (members and non-members) -- full check with small j list
mem0 = mem1 = 0
for n in range(1, 3 ** 9 + 1):
    if n % 3 == 0:
        continue
    for eps in (0, 1):
        v = check(n, eps, stats, big=False)
        viol_all += [(n, eps) + x for x in v]
        if inF(n, eps):
            mem0 += eps == 0; mem1 += eps == 1
print(f"[all 3-free n<=3^9] stats {stats}; members met: F0 {mem0}, F1 {mem1}; violations {len(viol_all)} {viol_all[:3]}")

# (b) repunits, (c) n_k family, (d) run-structured n, (e) near-top n : big shifts too
stats = {'pairs': 0, 'n': 0, 'jM': 0, 'jM3': 0}
viol_all = []
cands = set()
for t in range(1, 41):
    cands.add(r(t))
for k in range(3, 31):
    cands.add(3 ** (2 * k - 1) + 3 ** k + 1)
# runs of ones of various lengths, separated by single zeros / double zeros, odd and even
for L1 in range(1, 12):
    for gap in (1, 2, 3):
        for L2 in range(1, 12):
            n = r(L1) + (r(L2) << 0) * 3 ** (L1 + gap)
            cands.add(n)
            cands.add(1 + 3 ** (L1 + gap) * r(L2) + 3 ** (2 * (L1 + gap) + L2) * r(L1))
# long single runs up to 60 and (3^s-1)/2 with a few digits flipped
for s in range(1, 61):
    cands.add(r(s))
for _ in range(400):
    s = random.randint(3, 40)
    n = r(s)
    for _ in range(random.randint(1, 4)):
        pos = random.randint(0, s - 1)
        n += (random.randint(0, 2) - 1) * 3 ** pos   # flip digit 1 -> 0 or 2
    if n >= 1:
        cands.add(n)
# near the top of the 3^12 range
for n in range(3 ** 12 - 400, 3 ** 12 + 1):
    cands.add(n)
for n in range(3 ** 11 - 100, 3 ** 11 + 1):
    cands.add(n)
nmem = {0: 0, 1: 0}
for n in sorted(cands):
    if n < 1:
        continue
    for eps in (0, 1):
        if inF(n, eps):
            nmem[eps] += 1
        v = check(n, eps, stats, big=True)
        viol_all += [(n, eps) + x for x in v]
print(f"[structured families: {len(cands)} n] stats {stats}; members among them: F0 {nmem[0]}, F1 {nmem[1]}; violations {len(viol_all)} {viol_all[:5]}")

# (f) members of F_eps with many 3-adic shifts: n = 3^a * c for members c (both eps), a<=10
stats = {'pairs': 0, 'n': 0, 'jM': 0, 'jM3': 0}
viol_all = []
cnt = 0
for c in range(1, 3000):
    for eps in (0, 1):
        if c % 3 == 0 or not inF(c, eps):
            continue
        for a in range(0, 8):
            n = 3 ** a * c
            v = check(n, eps, stats, big=False)
            viol_all += [(n, eps) + x for x in v]
            cnt += 1
print(f"[3^a * member, {cnt} pairs] stats {stats}; violations {len(viol_all)} {viol_all[:3]}")

# (g) repunit-specific: r_t(3^t+1) = r_{2t} chain and the threshold for r_t
print("[repunits] span(4 r_t^3) vs 3t-1 and clean shifts j in [0, M+2]:")
for t in range(1, 9):
    for eps in (0, 1):
        n = r(t)
        Q = (4 ** eps) * n ** 3
        M = span(Q)
        clean = [j for j in range(0, M + 3) if quiet((4 ** eps) * (n * (3 ** j + 1)) ** 3)]
        print(f"   t={t} eps={eps} r_t in F_{eps}: {inF(n, eps)}, M={span(Q)}, clean j={clean}")
