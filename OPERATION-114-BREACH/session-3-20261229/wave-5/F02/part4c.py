import sys
from math import comb
from collections import Counter
def acceptable(h, C, win):
    Cc = C; w = list(win)
    for _ in range(400):
        w = [0] + w[:h]
        S = sum(comb(h, i) * w[i] for i in range(h+1)); T = Cc + S
        if T % 3 == 2: return False
        Cc = T // 3
        if Cc == 0 and all(x == 0 for x in w): return True
    return False
out = []
for h in range(1, 9):
    # all reachable states (any length), quiet binary input
    cur = {(0, (0,)*h)}; seen = set(cur); fr = list(cur)
    while fr:
        C, win = fr.pop()
        for d in (0, 1):
            w2 = (d,) + win[:h]
            S = sum(comb(h, i) * w2[i] for i in range(h+1)); T = C + S
            if T % 3 == 2: continue
            s = (T // 3, w2)
            if s not in seen: seen.add(s); fr.append(s)
    acc = sorted(s for s in seen if acceptable(h, *s))
    out.append(f"h={h}: reachable states = {len(seen)}; acceptable (survive the zero tail) = {len(acc)}: {acc[:6]}{' ...' if len(acc) > 6 else ''}")
txt = "\n".join(out); print(txt); open(sys.argv[1], 'w').write(txt + "\n")
