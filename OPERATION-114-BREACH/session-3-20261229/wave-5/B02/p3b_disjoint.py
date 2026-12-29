"""B02 part 3b: fixed disjoint-support check for representations n = t + t', n < 3^8.
Claim: n in T <=> every representation has ternary-disjoint supports; n not in T <=> every representation overlaps at every digit-2 position."""
L = 8
M = 3 ** L
def digs(x):
    out = []
    while x:
        out.append(x % 3); x //= 3
    return out
def quiet(x):
    return all(d != 2 for d in digs(x))
T = [t for t in range(M) if quiet(t)]
Tset = set(T)
bad = 0
for n in range(M):
    pos2 = [i for i, d in enumerate(digs(n)) if d == 2]
    for t in T:
        tt = n - t
        if tt in Tset and tt < M:
            dt, dtt = digs(t), digs(tt)
            overlap = any(i < len(dt) and i < len(dtt) and dt[i] == 1 and dtt[i] == 1 for i in range(L))
            for i in pos2:
                if not (i < len(dt) and dt[i] == 1 and i < len(dtt) and dtt[i] == 1):
                    bad += 1
            if (not pos2) and overlap:
                bad += 1
            if pos2 and not overlap:
                bad += 1
print("fixed representation-structure violations for n < 3^8:", bad)
