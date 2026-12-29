#!/usr/bin/env python3
"""Socket coverage on the integer lattice: K = 5..KMAX.
For each K: admissible decompositions (s,a,j), D(c) with c = 4^a j u*, margin = max(s - D(c)),
socket-killed iff margin >= 0.  For all K compute the exact first-2 position p2(K) and check the
socket prediction  p2(K) = min over admissible s of (first2(4^a) if 4^a not quiet else s+1+D(c) if D(c)<=s).
For non-killed K: classify where the actual first 2 sits relative to the largest admissible s."""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import core
from collections import Counter

KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 6
t0 = time.time()
INF = 10 ** 9
LIM = 120

def quiet_low(x, n):
    for _ in range(n):
        if x % 3 == 2:
            return False
        x //= 3
    return True

margin_dist = Counter()
class_dist = Counter()
offset_dist = Counter()
top_margin = []          # (margin, K)
low_margin = []          # (margin, K) among K with decompositions
pred_fail = 0
p2_records = []          # (p2, K) records of first-2 position
best_p2 = -1
cancel_examples = []
killed = 0
no_dec = 0
no_dec_mod3 = Counter()
nonkilled_p2 = Counter()

def first2(K):
    r = core.first_two_int(pow(4, K, 3 ** LIM), LIM)
    if r is None:
        r = core.first2(K, 400)
    return r

for K in range(5, KMAX + 1):
    decs = core.admissible_decompositions(K)
    best = -INF
    pred = INF
    info = []
    for (s, a, j) in decs:
        Dc = core.D(4 ** a * j)
        Dc_ = INF if Dc is None else Dc
        m = s - Dc_
        best = max(best, m)
        fa = core.first_two_int(4 ** a, s + 1)     # None if 4^a quiet below 3^(s+1)
        if fa is not None:
            pred = min(pred, fa)
        elif Dc_ <= s:
            pred = min(pred, s + 1 + Dc_)
        info.append((s, a, j, Dc_, fa))
    margin_dist[best] += 1
    p2 = first2(K)
    if p2 is None:
        print("NO DIGIT 2 FOUND for K =", K); continue
    if p2 > best_p2:
        best_p2 = p2
        p2_records.append((p2, K))
    if pred < INF:
        if p2 != pred:
            pred_fail += 1
            if pred_fail < 5:
                print("PREDICTION FAIL", K, decs, p2, pred)
    else:
        # socket silent: predicted quiet through 2*s_max+1 for every admissible s
        smax = max(s for (s, a, j) in decs) if decs else None
        if smax is not None:
            assert p2 >= 2 * smax + 2, (K, p2, smax)
    if best >= 0:
        killed += 1
        class_dist["KILLED"] += 1
    elif not decs:
        no_dec += 1
        no_dec_mod3[K % 3] += 1
        class_dist["NO-DECOMPOSITION"] += 1
    else:
        smax = max(s for (s, a, j, Dc_, fa) in info)
        s, a, j, Dc_, fa = [t for t in info if t[0] == smax][0]
        off = p2 - (2 * smax + 2)
        offset_dist[off] += 1
        nonkilled_p2[p2] += 1
        if p2 < 2 * smax + 2:
            cls = "INSIDE-4^a(p2<2s+2)"
        elif Dc_ == smax + 1:
            cls = "CANCELLED(D=s+1)"
        elif p2 == 2 * smax + 2:
            cls = "TRAP-DOOR(p2=2s+2)"
        elif p2 <= 3 * smax + 1:
            cls = "QUADRATIC-ZONE(2s+2<p2<=3s+1)"
        else:
            cls = "BEYOND-QUADRATIC(p2>3s+1)"
        class_dist[cls] += 1
        if cls.startswith("CANCELLED") and len(cancel_examples) < 10:
            cancel_examples.append((K, smax, Dc_, p2))
    if decs:
        low_margin.append((best, K))
    top_margin.append((best, K))

top_margin.sort(key=lambda t: (-t[0], t[1]))
low_margin.sort(key=lambda t: (t[0], t[1]))
out = os.path.join(os.path.dirname(os.path.abspath(__file__)), f"socket_{KMAX}.txt")
with open(out, "w") as f:
    f.write(f"Socket coverage K=5..{KMAX}\n")
    f.write(f"socket-killed (margin>=0): {killed} = {killed/(KMAX-4):.4f}\n")
    f.write(f"no admissible decomposition: {no_dec}  (by K mod 3: {dict(no_dec_mod3)})\n")
    f.write(f"prediction failures (p2 != socket prediction): {pred_fail}\n")
    f.write("margin distribution (margin: count):\n")
    for m in sorted(margin_dist, key=lambda z: (z == -INF, z)):
        f.write(f"  {m}: {margin_dist[m]}\n")
    f.write("class distribution of non-killed K:\n")
    for c, v in class_dist.most_common():
        f.write(f"  {c}: {v}\n")
    f.write("offset p2-(2*smax+2) for non-killed K with decompositions:\n")
    for o in sorted(offset_dist):
        f.write(f"  {o}: {offset_dist[o]}\n")
    f.write("first-2 position distribution for non-killed K with decompositions (p2: count):\n")
    for o in sorted(nonkilled_p2):
        f.write(f"  {o}: {nonkilled_p2[o]}\n")
    f.write("largest margins (margin, K), top 25:\n")
    for m, K in top_margin[:25]:
        f.write(f"  {m} {K}\n")
    f.write("most negative margins (margin, K), top 25:\n")
    for m, K in low_margin[:25]:
        f.write(f"  {m} {K}\n")
    f.write("records of first-2 position (p2, K):\n")
    for p, K in p2_records:
        f.write(f"  {p} {K}\n")
    f.write("examples of cancelled linear hits (K, smax, D(c), p2):\n")
    for e in cancel_examples:
        f.write(f"  {e}\n")
print(open(out).read())
print("time", time.time() - t0)
