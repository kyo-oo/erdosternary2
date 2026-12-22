# K15 part 2 — cycles in the output-0 subgraph + kill table + receipts
P = 60; M = 3**P
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k - v, M) * inv(k2, M) % M
L4 = 0; k = 1
while k < P + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M; k += 1
ustar = L4 // 3
alpha = inv(ustar, M)
def digs(n, L):
    r = []
    for _ in range(L): r.append(n % 3); n //= 3
    return r
ds = digs(ustar, 60)
print("u* digits[0..59] =", "".join(map(str, ds)))
S60 = "121022010212101121000120012010002120112102000111102110102201"
print("matches DOSSIER string:", "".join(map(str, ds)) == S60, "| u* mod 3^20 ok:",
      ustar % 3**20 == 235352482)
def clean_depth(j, L=60):
    if j == 0: return 10**9
    v = (j % M) * ustar % M
    for w in range(L):
        if v % 3 > 1: return w
        v //= 3
    return L
def step(c, d):
    t = (c + d * alpha) % M; o = t % 3
    return (t - o) // 3, o
def F0(c):
    d = (-c) % 3
    t = (c + d * alpha) % M
    return t // 3, d

# ---------- (1) frontier table, champion = deepest NONTRIVIAL (j>=1) ----------
print("\n=== (1) frontier w=1..10: |C_w|, deadlocks, survivors, champion ===")
cur = [(0, 0, 0)]
for w in range(1, 11):
    pw = 3**(w-1); nxt = []
    for (c, e, O) in cur:
        for d in (0, 1):
            c2, o = step(c, d); nxt.append((c2, e + d*pw, O + o*pw))
    cur = nxt
    res = []
    for (c, e, O) in cur:
        v = ((-c) % M) * ustar % M; L = 0
        cap = 60 - w - 2
        while L < cap and v % 3 <= 1: v //= 3; L += 1
        res.append((O, L, c))
    nt = [t for t in res if t[0] >= 1]
    ok = all(clean_depth(O) - w == L for (O, L, c) in nt)
    best = max(nt, key=lambda t: t[1])
    ndead = sum(1 for (O, L, c) in res if c % 3 == 1)
    nfin = sum(1 for (O, L, c) in nt if L >= 1)
    print(f"w={w:2d} |C|={len(cur):5d} dead(c=1mod3)={ndead:4d} surv>=1(j>=1)={nfin:4d} "
          f"champ j*={best[0]:6d} L*={best[1]:2d} D(j*)={clean_depth(best[0]):2d} "
          f"maxdepth={w+best[1]:2d}  L*=D(j)-w for all j>=1: {ok}")

# ---------- (2) cycle census ----------
def mobius(n):
    if n == 1: return 1
    f = {}; m = n; d = 2
    while d*d <= m:
        while m % d == 0: f[d] = f.get(d, 0)+1; m //= d
        d += 1
    if m > 1: f[m] = 1
    if any(v > 1 for v in f.values()): return 0
    return (-1)**len(f)
def exact_pts(base, p):
    return sum(mobius(p//d)*base**d for d in range(1, p+1) if p % d == 0)
def clean_block(bits, p):   # bits: p-bit mask -> ternary-clean block value
    return sum(((bits >> i) & 1) * 3**i for i in range(p))
def exact_period(D, p):
    for q in range(1, p):
        if p % q == 0:
            dd = digs(D, q)
            if sum(dd[i % q]*3**i for i in range(p)) == D: return q
    return p

print("\n=== (2) cycle census: output-0 subgraph, period p<=20 ===")
print("p : clean cycles : full cycles(0/1/2) : with-2 : brute-verified (p<=7)")
tot_c = tot_f = 0
for p in range(1, 21):
    nc = exact_pts(2, p)//p; nf = exact_pts(3, p)//p
    tot_c += nc; tot_f += nf
    chk = ""
    if p <= 7:
        good_c = good_f = 0
        for D in range(3**p):
            if exact_period(D, p) != p: continue
            c0 = alpha * D % M * inv(3**p - 1, M) % M
            c = c0; good = True
            for i in range(p):
                cn, d = F0(c)
                if d != (D // 3**i) % 3: good = False; break
                c = cn
            if good and (c - c0) % 3**(P-p) == 0:
                good_f += 1
                if all((D // 3**i) % 3 <= 1 for i in range(p)): good_c += 1
        assert good_c == exact_pts(2, p) and good_f == exact_pts(3, p), (p, good_c, good_f)
        chk = f"brute clean={good_c//p} full={good_f//p} OK"
    print(f"p={p:2d} clean={nc:12d} full={nf:16d} with2={nf-nc:16d} {chk}")
print(f"TOTAL p<=20: clean={tot_c}, full={tot_f}, with-2={tot_f-tot_c}")

# conjugacy receipt
import random
random.seed(1)
print("\nconjugacy receipt: F0(-a*x) = -a*shift(x), forced input digit = digit0(x):")
for _ in range(3):
    xd = [random.randint(0, 1) for _ in range(40)]
    X = sum(d*3**i for i, d in enumerate(xd))
    c = (-alpha * X) % M
    cn, d = F0(c)
    Xs = (X - xd[0])//3
    print(f"  digit0(x)={d}: F0(-a x) == -a shift(x):", (cn - (-alpha*Xs) % M) % 3**(P-1) == 0)

# ---------- (3) named cycles, candidate, kill ----------
print("\n=== (3) candidate test + kill table ===")
c = alpha * inv(2, M) % M
cn, d = F0(c)
print(f"cycle A: c=u*^-1/2, c%3={c%3}: forced input digit d={d} (CLEAN, no 2), "
      f"F0(c)==c:", (cn - c) % 3**(P-1) == 0)
c = alpha
cn, d = F0(c)
print(f"cycle B: c=u*^-1,   c%3={c%3}: forced input digit d={d} (DIGIT 2), "
      f"F0(c)==c:", (cn - c) % 3**(P-1) == 0)
print("=> CANDIDATE 'every output-0 cycle forces input digit 2 in one period': FALSE (cycle A).")

print("\nkill table: reachability of ALL clean cycles (p<=8, all rotations) from start:")
reach = {}
cur = [(0, 0, 0)]
for w in range(1, 13):
    pw = 3**(w-1); nxt = []
    for (c, e, O) in cur:
        for d in (0, 1):
            c2, o = step(c, d); nxt.append((c2, e + d*pw, O + o*pw))
    cur = nxt; reach[w] = set(t[0] % 3**(P-13) for t in cur)
tot = nm = 0; hits = []
for p in range(1, 9):
    for b in range(2**p):
        D = clean_block(b, p)
        if exact_period(D, p) != p: continue
        c0 = alpha * D % M * inv(3**p - 1, M) % M
        hit = next((w for w in range(1, 13) if c0 % 3**(P-13) in reach[w]), None)
        tot += 1
        if hit is not None: hits.append((p, D, hit)); nm += 1
print(f"clean cycles p<=8 tested: {tot} | REACHED via clean prefix (w<=12): {nm} -> {hits}")

print("\nreverse machine (x u*, input digits of j, output must be clean):")
j = 7; c = 0; eout = []
jd = digs(j, 20)
for w in range(20):
    t = (c + jd[w]*ustar) % M; o = t % 3
    if o == 2:
        print(f"  j=7: DEADLOCK at step {w} (carry==2 mod3). D(7)={clean_depth(7)}"); break
    eout.append(o); c = (t - o)//3
print("  j=7 emitted e-digits:", "".join(map(str, eout)),
      "== digits of 7u*:", eout == digs(7*ustar % M, len(eout)))

print("\nsocket reformulation: at w=12, carries with infinite output-0 future =",
      "only c=0 (j=0):", sum(1 for (c,e,O) in cur if clean_depth(O) >= 10**8), "trivial;",
      "nontrivial max D(O_w) =", max(clean_depth(O) for (c,e,O) in cur if O >= 1))
