"""Task 4 (proof checks): absorber existence for x(4^h) with quiet input (h <= 10) and the
iteration obstruction 'no nonzero Y with Y, 4Y, 16Y all quiet' (brute force over finite Y)."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f01lib import is_quiet, digits_low


def runs_even(X):
    ds = digits_low(X)
    run = 0
    ok = True
    for v in ds + [0]:
        if v == 1:
            run += 1
        else:
            if run % 2 == 1:
                ok = False
            run = 0
    return ok


# (i) persistence: in the quiet-input / quiet-output subgraph reachable from C_0 = 0, is there a cycle?
print("(i) x(4^h), quiet input words {0,1}, quiet output: reachable states / persistent states / a shortest periodic absorber")
for h in range(1, 11):
    n = 4 ** h
    succ = {}
    for C in range(0, n):
        succ[C] = [(d, (C + n * d) // 3) for d in (0, 1) if (C + n * d) % 3 != 2]
    reach = {0}
    fr = [0]
    while fr:
        C = fr.pop(0)
        for (d, s) in succ[C]:
            if s not in reach:
                reach.add(s)
                fr.append(s)
    alive = set(reach)
    while True:
        dead = {C for C in alive if not any(s in alive for (_, s) in succ[C])}
        if not dead:
            break
        alive -= dead
    best = None
    for s0 in sorted(alive):
        dist = {s0: (0, None, None)}
        fr = [s0]
        found = None
        while fr and found is None:
            v = fr.pop(0)
            for (d, w) in succ[v]:
                if w == s0:
                    found = (v, d)
                    break
                if w not in dist and w in alive:
                    dist[w] = (dist[v][0] + 1, v, d)
                    fr.append(w)
        if found is None:
            continue
        length = dist[found[0]][0] + 1
        if best is None or length < best[0]:
            word = [found[1]]
            v = found[0]
            while v != s0:
                (_, pred, dd) = dist[v]
                word.append(dd)
                v = pred
            word.reverse()
            best = (length, s0, tuple(word))
    print("   h=%2d n=%8d reachable %5d persistent %5d shortest periodic absorber: length %d from carry %s with input word %s"
          % (h, n, len(reach), len(alive), best[0], best[1], "".join(map(str, best[2]))))

# (ii) iteration obstruction, brute force
print("(ii) brute force: Y in [0, 3^L) with Y, 4Y, 16Y all quiet -> list (expect only Y = 0)")
for L in (8, 10, 12):
    good = [Y for Y in range(3 ** L) if is_quiet(Y) and is_quiet(4 * Y) and is_quiet(16 * Y)]
    pairs = [Y for Y in range(3 ** L) if is_quiet(Y) and is_quiet(4 * Y)]
    print("    L=%d: Y with Y,4Y,16Y quiet: %s ; #(Y quiet & 4Y quiet) = %d" % (L, good, len(pairs)))

# (iii) the two-step obstruction and the run parity law, brute force
print("(iii) for quiet Y < 3^L:  4Y quiet <=> Y has no factor '11'")
print("    for all X = 4Y with Y < 3^L:   (X quiet & X/4 quiet)  <=>  (X quiet & all 1-runs of X even)")
for L in (9, 11):
    bad1 = bad2 = 0
    cnt = 0
    for Y in range(3 ** L):
        if not is_quiet(Y):
            continue
        ds = digits_low(Y)
        has11 = any(ds[i] == 1 and ds[i + 1] == 1 for i in range(len(ds) - 1))
        if is_quiet(4 * Y) == has11:
            bad1 += 1
        cnt += 1
        X = 4 * Y
        if (is_quiet(X) and is_quiet(Y)) != (is_quiet(X) and runs_even(X)):
            bad2 += 1
    print("    L=%d: quiet Y tested %d ; violations of '4Y quiet <=> no 11': %d ; violations of the run-parity equivalence: %d" % (L, cnt, bad1, bad2))
