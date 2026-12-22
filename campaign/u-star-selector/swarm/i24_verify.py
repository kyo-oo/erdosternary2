# I24 verification: consecutive-quiet law as universal ammunition.
# Pure integer arithmetic; no dependencies.
import random

def digit3(x, p): return (x // (3**p)) % 3
def quiet(x, bound=None):
    # x quiet iff all ternary digits <= 1 (checked up to size of x)
    B = bound if bound else (x.bit_length() // 1)  # safe: check up to len
    p = 0
    while 3**p <= x:
        if digit3(x, p) == 2: return False
        p += 1
    return True
def noadj(x):
    p = 0
    while 3**(p+1) <= x or 3**p <= x:
        if digit3(x,p)==1 and digit3(x,p+1)==1: return False
        p += 1
    return True
def passState(x, p): return (x // 3**p) % 4
def passAccepted(x):
    p = 0
    while 3**p <= x:
        if passState(x,p) > 1: return False
        p += 1
    return True  # states above the roof are 0

print("== 1. quiet powers 4^m, m<400 ==")
quiet_ms = [m for m in range(400) if quiet(4**m)]
print("quiet m:", quiet_ms)

print("\n== 2. S9 CATCH: passAccepted(4^m) for m=0..24 (literal I08 S9 is false at m=2) ==")
for m in range(25):
    x = 4**m
    print(f"m={m:2d} quiet={quiet(x)} passAccepted={passAccepted(x)}", end="")
    if quiet(x) and passAccepted(x): print("  <-- quiet AND accepted (pair!)", end="")
    print()

print("\n== 3. no-adjacent-ones quiet powers, m<400 (pair-lower candidates) ==")
noadj_ms = [m for m in range(400) if quiet(4**m) and noadj(4**m)]
print("no-adj quiet m:", noadj_ms)

print("\n== 4. adjacent quiet PAIRS (m, m+1), m<400 ==")
pairs = [m for m in range(399) if quiet(4**m) and quiet(4**(m+1))]
print("quiet pairs:", pairs)

print("\n== 5. MIRROR WALL: quiet no-adj X with X%3==1 => 4X clean, digits (1,1) at (0,1), 16X fires at digit 1 ==")
random.seed(1)
bad = 0
for _ in range(20000):
    # random quiet no-adj word
    N = random.randint(1, 12)
    ds = [0]*N
    for p in range(N):
        if p>0 and ds[p-1]==1: ds[p]=0
        else: ds[p]=random.randint(0,1)
    X = sum(d*3**p for p,d in enumerate(ds))
    if X % 3 != 1: continue
    Y = 4*X; Z = 16*X
    ok = quiet(Y) and digit3(Y,0)==1 and digit3(Y,1)==1 and digit3(Z,1)==2
    # tile formula digit3(4X)_p = d_p + d_{p-1}
    dsp = ds + [0]
    for p in range(N+1):
        want = dsp[p] + (dsp[p-1] if p>0 else 0)
        if digit3(Y,p) != want: ok=False
    if not ok: bad += 1
print("wall failures over random words:", bad)

print("\n== 6. wall on the paid pair (0,1) and paid shadow m=4 (case A) ==")
print("4^0=1 no-adj:", noadj(1), " 4^1=4:", digit3(4,0), digit3(4,1), " 4^2=16 digit_1:", digit3(16,1), "(=2 fires)")
print("4^4=256 digits:", [digit3(256,p) for p in range(7)])
print("4^5=1024 digits:", [digit3(1024,p) for p in range(8)], "-> first adjacent pair of 256 at (0,1), top=1; 4^5 digit_1 =", digit3(1024,1))

print("\n== 7. first division death p*, structure above, first 2 of 4^(m-1) at p*-1 ==")
def first_death(x):
    # smallest p with state 3 or 2, scanning from the roof down = largest p with 3^p<=x desc
    top = 0
    while 3**(top+1) <= x: top += 1
    for p in range(top, -1, -1):
        if passState(x,p) >= 2: return p, passState(x,p)
    return None, None
for m in [4, 8, 12, 20, 31]:
    x = 4**m
    pstar, st = first_death(x)
    if pstar is None:
        print(f"m={m}: no death (pass accepted)"); continue
    above = all(passState(x,q) <= 1 for q in range(pstar+1, 40))
    y = 4**(m-1)
    first2 = next(p for p in range(0, 60) if digit3(y,p)==2)
    # run structure above p*: runs of 1s in positions > pstar
    digs = [digit3(x,p) for p in range(0, 40)]
    print(f"m={m}: p*={pstar} state={st} states_above_live={above} state(p*+1)={passState(x,pstar+1)} d(p*)={digit3(x,pstar)} first2(4^(m-1))@{first2} (p*-1={pstar-1})")

print("\n== 8. death-at-p* pumping period: state_p(4^m) depends on m mod 3^(p-1) ==")
for (m, p) in [(4,4),(8,2),(12,3)]:
    per = 3**(p-1)
    x = 4**m
    st = passState(x,p)
    recur = all(passState(4**(m+k*per), p) == st for k in range(1,4))
    print(f"m={m} p*={p}: state={st}, period 3^{p-1}={per}, recurs for k=1..3: {recur}")

print("\n== 9. consecutive law: NO quiet TRIPLE m<400 (and no pair beyond (0,1) empirically) ==")
trip = [m for m in range(1,399) if quiet(4**(m-1)) and quiet(4**m) and quiet(4**(m+1))]
print("quiet triples:", trip)

print("\n== 10. S8a pumping prototype: quiet & accepted & no-adj => X=0 (X < 3^10) ==")
cnt = 0
for X in range(3**10):
    if X==0: continue
    if quiet(X) and passAccepted(X) and noadj(X):
        cnt += 1
        if cnt < 6: print("counterexample to S8a:", X)
print("S8a counterexamples below 3^10 (excl. 0):", cnt)

print("\n== 11. level-7 survivor classes: 128 classes; intersection with m%3==0 (Case-B pin) ==")
surv = [r for r in range(2187) if all(digit3(pow(4, r, 3**8), p) != 2 for p in range(8))]
print("count survivor7:", len(surv))
mod3_0 = [r for r in surv if r % 3 == 0]
print("survivor classes with m%3==0 (Case-B least shadows):", len(mod3_0))
print("paid shadows' classes: m=0:", 0 in surv, " m=1:", 1 in surv, " m=4:", 4 in surv)
