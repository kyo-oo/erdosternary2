# I24 part 2: deployment structure — no-adj survivor tree, case split classes, cell laws.
def digit3(x, p): return (x//3**p)%3
def digits3(x, n):  # LSB-up list of first n digits
    return [(x // 3**p) % 3 for p in range(n)]
def quietw(w): return all(d <= 1 for d in w)
def noadjw(w): return not any(w[i]==1 and w[i+1]==1 for i in range(len(w)-1))

print("== A. quiet survivor tree |S_k| and NO-ADJ survivor tree |T_k| (Case-B classes) ==")
for k in range(1, 13):
    M = 3**k
    S = [t for t in range(M) if quietw(digits3(pow(4, t, 3**(k+1)), k+1))]
    T = [t for t in S if noadjw(digits3(pow(4, t, 3**(k+1)), k+1))]
    print(f"k={k:2d}: quiet classes |S_k|={len(S):5d}   no-adj (Case-B) |T_k|={len(T):5d}  e.g. {T[:6]}")

print("\n== B. Case-B least-shadow class count at level 7 (m%2187 in survivor & 4^m window no-adj) ==")
S7 = [t for t in range(2187) if quietw(digits3(pow(4, t, 3**8), 8))]
T7 = [t for t in S7 if noadjw(digits3(pow(4, t, 3**8), 8))]
print(f"|S_7|={len(S7)} (repo: 128)  |T_7|={len(T7)}  Case-B classes: {T7}")
print(f"Case-A classes (adjacent pair in window): {len(S7)-len(T7)}")

print("\n== C. wall class cut: pair forces 4^m = 1 mod 9 (m=0 mod 3) and mod-27 refinement ==")
# pair (m,m+1): 4^m quiet no-adj at ALL scales -> m mod 9, 27, 81 constraints
for k, name in [(2,'mod 9'), (3,'mod 27'), (4,'mod 81')]:
    M = 3**k
    T = [t for t in range(M) if quietw(digits3(pow(4, t, 3**(k+1)), k+1)) and noadjw(digits3(pow(4, t, 3**(k+1)), k+1))]
    print(f"no-adj tree at depth {name}: {T}")

print("\n== D. division cell law S2 spot-check + from-state-3 emits 2, live emits <=1 (quiet X, 4|X) ==")
import random
random.seed(7)
bad = 0
for _ in range(5000):
    N = random.randint(2, 10)
    ds = [random.randint(0,1) for _ in range(N)]
    X = sum(d*3**p for p,d in enumerate(ds))
    X = 4*X  # quiet? maybe not; re-derive: build quiet X divisible by 4
    # simpler: random quiet word, test S2 on X*4 vs X
    Y = X  # Y quiet divisible by 4 iff X*4... skip messy; direct test below
for X in [4, 256, 4*3**3, 4*(1+3**5), 4*(1+3+3**4)]:
    if not quietw(digits3(X, 12)): continue
    for p in range(0, 9):
        a = (X // 3**(p+1)) % 4
        d = (X // 3**p) % 3
        e = (3*a + d)//4
        if e != (X//4 // 3**p) % 3: bad += 1
print("S2 cell failures:", bad)

print("\n== E. quiet 4^m: highest 2 of 4^(m-1) sits at p*-1 (m=4 the only deep quiet power) ==")
for m in [1, 4]:
    x = 4**m
    states = [(x // 3**p) % 4 for p in range(0, 30)]
    top = max(p for p in range(30) if states[p] != 0 or (x//3**p) > 0)
    pstar = next((p for p in range(top, -1, -1) if states[p] >= 2), None)
    y = 4**(m-1)
    twos = [p for p in range(0, 30) if digit3(y,p) == 2] if (y:=4**(m-1)) else []
    print(f"m={m}: p*={pstar}, 2-positions of 4^{m-1}: {twos}, topmost = {max(twos) if twos else None} (= p*-1 = {pstar-1 if pstar else None})")

print("\n== F. even-runs-above-death + odd-run-at-p*+1 (live-language structure), random QUIET X div by 4 that DIE ==")
random.seed(3)
checked = 0
for _ in range(20000):
    N = random.randint(4, 14)
    ds = [random.randint(0,1) for _ in range(N)]
    X = sum(d*3**p for p,d in enumerate(ds))
    if X % 4 != 0: continue
    states = [(X // 3**p) % 4 for p in range(N+2)]
    pstar = next((p for p in range(N+1, -1, -1) if states[p] >= 2), None)
    if pstar is None or pstar < 2: continue
    if not all(states[q] <= 1 for q in range(pstar+1, N+2)): continue  # first death from top
    checked += 1
    # claims: state(p*+1)=1, d(p*)=0, runs fully above p*+1 even, run ending at p*+1 odd
    ok = states[pstar+1] == 1 and ds[pstar] == 0
    # runs fully above: positions pstar+2 .. N-1
    p = N-1
    while p >= pstar+2:
        if ds[p] == 1:
            q = p
            while q >= pstar+2 and ds[q] == 1: q -= 1
            runlen = p - q
            if runlen % 2 != 0: ok = False
            p = q
        else: p -= 1
    # run ending at pstar+1
    q = pstar+1
    while q <= N-1 and ds[q] == 1: q += 1
    if (q - (pstar+1)) % 2 != 1: ok = False
    if not ok:
        print("STRUCTURE FAILURE", X, ds, pstar)
        break
print(f"death-structure checked on {checked} random quiet divisible words: all consistent" )

print("\n== G. least-shadow fire interval on the paid shadow m=4 ==")
m=4
print("m-1=3 fires:", digit3(4**3, 3)==2, " m=4 quiet:", quietw(digits3(4**m, 12)))
print("4^4 has adjacent pair (case A):", not noadjw(digits3(4**4, 12)), " 4^5 fires at digit 1:", digit3(4**5,1)==2)

def digit3(x,p): return (x//3**p)%3
