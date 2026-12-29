# V08/V09/V10 CORE BATTERY — GLM personal execution (S2b route)
import sys
def t3(n):
    d=[]
    while n: d.append(n%3); n//=3
    return d
def quiet(n): return all(c in (0,1) for c in t3(n)) if n>0 else True
def dp4(K,p): return pow(4,K,3**(p+1))//3**p%3
def v3(k):
    v=0
    while k%3==0: v+=1; k//=3
    return v
def ustar_mod(D):
    total=0
    for k in range(1,2*D+6):
        val=k-1-v3(k)
        if val>=D: continue
        kp=k//3**v3(k)
        term=pow(3,val,3**D)*pow(kp,-1,3**D)%3**D
        total=(total+(-term if k%2==0 else term))%3**D
    return total
assert ustar_mod(20)==235352482, "u* engine FAIL"

# ---- V08: F0 census (n: n^3 quiet) < 3^12; cores = non-quiet members ----
LIM=3**12
F0=[]; cores=[]; quietm=[]
for n in range(1,LIM+1):
    if quiet(n**3):
        F0.append(n)
        (quietm if quiet(n) else cores).append(n)
print("V08 F0 members < 3^12:", len(F0), "| quiet:", len(quietm), "| non-quiet cores:", cores)
cores3=[n for n in cores if n%3!=0]
print("V08 3-free cores:",cores3)
assert cores3==[562,7489,61933], "3-FREE CORES MISMATCH: %r"%cores3
# cube-shift law: n in F0 <=> 3n in F0 (27X digit-shift by 2) — verify on census
for n in cores[:6]:
    assert quiet(27*(n**3))==True  # trivially (27 n^3 = (3n)^3)
shift_ok=all(((3*n) in set(F0)) for n in F0 if 3*n<=LIM)
print("V08 cube-shift law n in F0 <=> 3n in F0 (all members, 3n<=3^12):",shift_ok)
# portrait of quiet F0 members: 1-run parity distribution of n itself
from collections import Counter
def runs(w):
    out=[];i=0
    while i<len(w):
        if w[i]==1:
            j=i
            while j<len(w) and w[j]==1: j+=1
            out.append(j-i); i=j
        else: i+=1
    return out
allE=someO=0
for n in quietm:
    r=runs(t3(n))
    if all(x%2==0 for x in r): allE+=1
    else: someO+=1
print("V08 portrait: quiet F0 members with ALL 1-runs even: %d / %d (rest %d)"%(allE,len(quietm),someO))
# face window law via ladder (V06): for member n=4^m hypothetical => exponent side; here direct check:
# for each quiet F0 member n, the exponent e = log4(n) is not integer unless power of 4; the ladder
# check on FACE level: n^3 quiet => rows 0.. of n^3. Portrait stall law: n^3 quiet & 4|n^3 => n^3/4 quiet iff runs even
stall=agree=0
for n in quietm:
    X=n**3
    if X%4==0:
        stall+=1
        re=all(x%2==0 for x in runs(t3(X)))
        if (quiet(X//4)==re): agree+=1
        else: print("CASCADE MISMATCH n=%d"%n)
print("V08 cascade-on-faces: %d/%d agree"%(agree,stall))

# ---- V09: repunit conjugacy: r_t=(3^t-1)/2 in F1 (4 r_t^3 quiet), t=2..10 ----
ok=True
for t in range(2,11):
    r=(3**t-1)//2
    q=quiet(4*r**3)
    if not q: print("REPUNIT FAIL t=%d"%t); ok=False
    print("r_%d=%d in F1: %s  (4r^3 quiet = %s)"%(t,r,q,q))
print("V09 repunit conjugacy t=2..10:", "ALL IN F1" if ok else "FAIL")
# u*-window conjugacy: the repunit exponent class 3^t-1... K=r_t is in Q_t (quiet through rows)?
for t in range(2,9):
    r=(3**t-1)//2
    qq=all(dp4(r,p) in (0,1) for p in range(0,t+2))
    print("  exponent r_%d quiet through row %d: %s"%(t,t+1,qq))

# ---- V10: dictionary divergence: tree quiet classes vs u*-stream clean classes ----
print("V10 dictionary divergence:")
for D in range(2,11):
    M=3**D
    u=ustar_mod(D)
    tree=set(); sock=set()
    for c in range(M):
        if all(dp4(c,p) in (0,1) for p in range(D)): tree.add(c)
        prod=(c*u)%M
        if all(x in (0,1) for x in t3(prod)) or prod==0: sock.add(c)
    same = (tree==sock)
    inter=len(tree&sock)
    print("  D=%2d: |tree|=%d |socket-stream|=%d |∩|=%d equal=%s"%(D,len(tree),len(sock),inter,same))
    if not same and D<=8:
        print("     tree-only:",sorted(tree-sock)[:8],"socket-only:",sorted(sock-tree)[:8])
