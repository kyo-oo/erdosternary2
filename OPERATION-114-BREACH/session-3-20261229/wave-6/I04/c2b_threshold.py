# I04 claim (2b): threshold law on the non-quiet cores (direct) + P1 multi-shift clean-chain check.
import sys, random
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/I04')
from i04_lib import *
random.seed(11411)

print("== threshold law on the four non-quiet cores + two descendants ==")
for c, eps in [(562, 0), (7489, 0), (61933, 0), (653190945016, 0), (1959572833924, 0), (871070230939, 1)]:
    q = (4 ** eps) * c ** 3
    s = span(q)
    dead = [j for j in range(1, s + 1) if not inF(c * (3 ** j + 1), eps)]
    ts = [twos((4 ** eps) * (c * (3 ** j + 1)) ** 3) for j in (s - 1, s)]
    alive = [inF(c * (3 ** j + 1), eps) for j in (s + 1, s + 2, s + 5)]
    print(f"c={c} eps={eps} s={s} T=s+1={s+1}: dead j in 1..s: {len(dead)}/{s}; twos at j=s-1: {ts[0][:3]}..{len(ts[0])}; at j=s: {ts[1]}; member at s+1,s+2,s+5: {alive}")

print("== P1 multi-shift clean chains: membership, 4^k disjoint face copies, span, quiet iff ==")
cores = [(1, 0), (1, 1), (4, 1), (13, 1), (28, 0), (40, 1), (82, 0), (121, 1), (244, 0), (562, 0), (7489, 0), (61933, 0), (871070230939, 1)]
checks = 0; fails = []
for c, eps in cores:
    q = (4 ** eps) * c ** 3
    assert quiet(q)
    M = span(q)
    L = span(c)
    for trial in range(6):
        k = random.randint(1, 4)
        js = []
        Mr = M
        for r in range(k):
            j = Mr + 1 + random.randint(0, 3)
            js.append(j)
            Mr = 3 * j + Mr           # predicted span of depth-r face
        a = random.randint(0, 2)
        n = (3 ** a) * c
        for j in js:
            n *= (3 ** j + 1)
        face = (4 ** eps) * n ** 3
        checks += 1
        ok_member = inF(n, eps)
        ok_quiet_iff = quiet(n) == quiet(c)
        ok_span = span((4 ** eps) * (n // 3 ** a) ** 3) == Mr
        # disjoint copies of q at the subset offsets
        offs = [0]
        for j in js:
            offs = [o + d for o in offs for d in (0, j + 1, 2 * j + 1, 3 * j)]
        suppq = [i for i, d in enumerate(digits(q)) if d]
        union = sorted({o + a_ for o in offs for a_ in suppq})
        face_n = (4 ** eps) * (n // 3 ** a) ** 3
        ok_copies = union == [i for i, d in enumerate(digits(face_n)) if d] and len(union) == len(offs) * len(suppq) and quiet(face_n)
        ok_mod = (n % 3 == c % 3) if a == 0 else (n % 3 == 0)
        if not (ok_member and ok_quiet_iff and ok_span and ok_copies and ok_mod):
            fails.append((c, eps, js, ok_member, ok_quiet_iff, ok_span, ok_copies, ok_mod))
print(f"chains checked {checks}; failures {len(fails)} {fails[:3]}")

print("== the weakest clean condition: j_1 >= span(c) makes the c-copies disjoint (n quiet iff c quiet) even when j_1 < T ==")
cnt = 0; bad = 0; nonmember = 0
for c, eps in cores:
    L = span(c); M = span((4 ** eps) * c ** 3)
    for j in range(L, M + 1):
        n = c * (3 ** j + 1)
        cnt += 1
        if quiet(n) != quiet(c):
            bad += 1
        if not inF(n, eps):
            nonmember += 1
print(f"single shifts j in [span(c), s]: {cnt}; quiet-iff failures {bad}; but NOT an F-member in {nonmember} cases (face collides)")
