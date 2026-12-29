"""I06 attack on C01 Theorem C (cube criterion), Theorem T (T2,T3,T4,R1), product lemma, Theorem X.
Brute force below 3^13.  python3 -I cubes.py -> cubes-output.txt
"""
OUT = open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I06/cubes-output.txt", "w")


def P(*a):
    s = " ".join(str(x) for x in a)
    OUT.write(s + "\n")
    print(s)


def digs(x):
    out = []
    while x:
        out.append(x % 3)
        x //= 3
    return out


def quiet_int(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


def cube_via_recursion(S):
    """digits of (sum_{i in S} 3^i)^3 by the carry recursion of Theorem C; also returns quiet flag."""
    Sset = set(S)
    Sarr = sorted(S)
    nmax = 3 * Sarr[-1] if Sarr else 0
    e = 0
    digits = []
    C = {}
    for i in Sarr:
        for j in Sarr:
            for k in Sarr:
                C[i + j + k] = C.get(i + j + k, 0) + 1
    for n in range(nmax + 1):
        t = C.get(n, 0) + e
        d = t % 3
        e = (t - d) // 3
        digits.append(d)
    while e:
        digits.append(e % 3)
        e //= 3
    return digits


N = 13
pw = [3 ** i for i in range(60)]
# ---------- Theorem C: all quiet Y < 3^13 ----------
tested = viol = 0
quiet_cubes = 0
crit_mismatch = 0
for mask in range(2 ** N):
    S = [i for i in range(N) if (mask >> i) & 1]
    Y = sum(pw[i] for i in S)
    Y3 = Y ** 3
    tested += 1
    d_rec = cube_via_recursion(S)
    d_dir = digs(Y3)
    if Y == 0:
        d_rec = []
    if d_rec != d_dir:
        viol += 1
    q = quiet_int(Y3)
    if q:
        quiet_cubes += 1
    # criterion: (C_n + e_{n-1}) mod 3 != 2 for all n  -- recompute independently
    e = 0
    Cn = {}
    for i in S:
        for j in S:
            for k in S:
                Cn[i + j + k] = Cn.get(i + j + k, 0) + 1
    ok = True
    for n in range(3 * (N - 1) + 2):
        t = Cn.get(n, 0) + e
        if t % 3 == 2:
            ok = False
            break
        e = (t - t % 3) // 3
        if e == 0 and n > 3 * (N - 1):
            break
    if ok != q:
        crit_mismatch += 1
P("Theorem C: quiet Y < 3^13 tested", tested, " recursion-vs-direct mismatches", viol,
  " quiet cubes", quiet_cubes, " criterion mismatches", crit_mismatch)

# ---------- 4Y^3: if Y^3 quiet then 4Y^3 quiet <=> Y^3 has no factor 11 ----------
tested = viol = 0
four_quiet = 0
for mask in range(2 ** N):
    S = [i for i in range(N) if (mask >> i) & 1]
    Y = sum(pw[i] for i in S)
    Y3 = Y ** 3
    if not quiet_int(Y3):
        continue
    tested += 1
    d = digs(Y3)
    has11 = any(d[i] == 1 and d[i + 1] == 1 for i in range(len(d) - 1))
    q4 = quiet_int(4 * Y3)
    if q4:
        four_quiet += 1
    if q4 == has11:
        viol += 1
P("4Y^3 criterion: quiet cubes tested", tested, " 4Y^3 quiet", four_quiet, " violations", viol)

# ---------- T2: S = {a, a+b}, b >= 1, a+b <= 12 ----------
tested = viol = 0
sol_b = set()
for a in range(0, 13):
    for b in range(1, 14):
        if a + b > 12:
            continue
        Y = pw[a] + pw[a + b]
        Y3 = Y ** 3
        q = quiet_int(Y3)
        if q:
            sol_b.add(b)
        if Y3 != pw[3 * a] * (1 + pw[b + 1] + pw[2 * b + 1] + pw[3 * b]):
            viol += 1
        if q != (b >= 2):
            viol += 1
        tested += 1
P("T2: (a,b) tested", tested, " violations", viol, " quiet b-values", sorted(sol_b))

# ---------- T3: S = {a, a+b, a+c}, 1 <= b < c, a+c <= 12 ----------
tested = viol = 0
sol = set()
for a in range(0, 13):
    for b in range(1, 13):
        for c in range(b + 1, 14):
            if a + c > 12:
                continue
            Y = pw[a] + pw[a + b] + pw[a + c]
            q = quiet_int(Y ** 3)
            tested += 1
            if q:
                sol.add((b, c))
            claim = ((b, c) == (1, 2)) or (c == 2 * b - 1 and b >= 3)
            if q != claim:
                viol += 1
P("T3: (a,b,c) tested", tested, " violations", viol, " solutions (b,c)", sorted(sol))

# ---------- T4: full runs S = {a..a+N-1}, a+N-1 <= 12 ----------
tested = viol = 0
for a in range(0, 13):
    for Nn in range(1, 14 - a):
        Y = sum(pw[a + i] for i in range(Nn))
        q = quiet_int(Y ** 3)
        tested += 1
        if q != (Nn % 2 == 1):
            viol += 1
        if Nn % 2 == 1:
            RN = (pw[Nn] - 1) // 2
            form = sum(pw[2 * k] for k in range((Nn - 1) // 2 + 1)) + sum(pw[2 * Nn + 1 + 2 * k] for k in range((Nn - 3) // 2 + 1))
            if RN ** 3 != form or not quiet_int(form):
                viol += 1
        else:
            d = digs(Y ** 3)
            for pos in range(3 * a + Nn + 1, 3 * a + 2 * Nn, 2):
                if pos >= len(d) or d[pos] != 2:
                    viol += 1
P("T4: runs tested", tested, " violations", viol)

# ---------- R1: lowest-run law ----------
tested = viol = 0
for mask in range(2 ** N):
    S = [i for i in range(N) if (mask >> i) & 1]
    if not S:
        continue
    a = S[0]
    L = 1
    while a + L in S:
        L += 1
    if L % 2 == 0 and L >= 2 and a + L <= 12:
        Y = sum(pw[i] for i in S)
        Y3 = Y ** 3
        tested += 1
        if (Y3 // pw[3 * a + L + 1]) % 3 != 2 or quiet_int(Y3):
            viol += 1
P("R1: quiet Y < 3^13 with even lowest run (run end <= 12): tested", tested, " violations", viol)

# ---------- Product lemma: all pairs of quiet U, V < 3^7 ----------
Q7 = [sum(pw[i] for i in range(7) if (mask >> i) & 1) for mask in range(2 ** 7)]


def diffs(x):
    S = [i for i in range(14) if (x // pw[i]) % 3 == 1]
    return {i - j for i in S for j in S}


D = {u: diffs(u) for u in Q7}
hyp = 0
viol = 0
conv = 0
for u in Q7:
    for v in Q7:
        if D[u] & D[v] == {0}:
            hyp += 1
            if not quiet_int(u * v):
                viol += 1
        elif quiet_int(u * v):
            conv += 1
P("Product lemma: pairs satisfying hypothesis", hyp, " violations", viol,
  " (pairs with quiet product but hypothesis failing, not claimed:", conv, ")")

# ---------- Theorem X(i): counts and lift behaviour ----------
for p in range(1, 13):
    cnt = 0
    badlift = 0
    Ap = [y for y in range(3 ** p) if y % 3 and quiet_int(pow(y, 3, 3 ** (p + 1)))]
    cnt = len(Ap)
    if cnt != 2 ** (p - 1):
        badlift += 1
    for y in Ap:
        ds = set()
        for e in range(3):
            yy = y + e * 3 ** p
            if yy % 3 == 0:
                continue
            ds.add((pow(yy, 3, 3 ** (p + 2)) // pw[p + 1]) % 3)
        if len(ds) != 3:
            badlift += 1
    P("Theorem X: p", p, " unit nodes with quiet cube mod 3^(p+1):", cnt, " (expect 2^(p-1) =", 2 ** (p - 1), ") violations", badlift)
OUT.close()
