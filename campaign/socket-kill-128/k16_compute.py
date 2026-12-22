#!/usr/bin/env python3
# K16 — transition blowup theorem: DFA measurements + Nerode receipts
import time
t0 = time.time()

PREC = 131; M3 = 3**PREC
def inv(a,m): return pow(a,-1,m)
def term3(k,sign):
    v=0;k2=k
    while k2%3==0: k2//=3; v+=1
    return sign*pow(3,k-v,M3)*inv(k2,M3)%M3
L4=0;k=1
while k<PREC+5:
    L4=(L4+term3(k,1 if k%2 else -1))%M3; k+=1
ustar=L4//3
target="121022010212101121000120012010002120112102000111102110102201"
assert ''.join(str((ustar//3**i)%3) for i in range(60))==target
assert ustar%(3**20)==235352482 and ustar%9==7 and ustar%3==1
invs=pow(ustar,-1,M3)   # u*^{-1}
print("[0] u* ladder OK (digits 59, mod 3^20 = 235352482); u*^-1 mod 3^10 =", invs%(3**10))

# ---------- carry machinery ----------
def carry_mod(x,w,K):
    """c_w(x) mod 3^K for the x*u*^-1 transducer (input prefix value x, width w)."""
    T=3**(w+K); hi=x*invs%T; b=x*invs%(3**w)
    return ((hi-b)%T)//3**w

# |C_w| = 3^w spot check (M14 T2 receipt)
for w in (4,6,8):
    cs={carry_mod(x,w,2*w) for x in range(3**w)}
    assert len(cs)==3**w, (w,len(cs))
print("[1] |C_w| = 3^w re-verified for w=4,6,8 (carries distinct mod 3^{2w})")

# ---------- the width-w family L_w' ----------
# input p (LSB-first digit string, value e_p), x*u*^-1 transducer; accepted iff the
# output window closes: exists v<=w-1 with output digits [v,w) all 0  <=> top output
# digit 0 <=> (e_p*u*^-1 mod 3^w) < 3^(w-1).
def cvals(n,sigma):
    if sigma==3: return range(3**n)
    r=[0]
    for t in range(n): r=[v+d*3**t for d in range(sigma) for v in r]
    return r

def minDFA(w,sigma,theta=1):
    mod=3**w; thr=3**(w-theta); P=3**w
    acc=bytearray(P)
    for v in range(P): acc[v]=1 if (v*invs)%mod<thr else 0
    if sigma==2:
        for v in range(P):
            t=v
            while t:
                if t%3==2: acc[v]=0; break
                t//=3
    classes=set(); has_empty=False
    for i in range(w+1):
        us=cvals(i,sigma); fs=cvals(w-i,sigma); p3=3**i
        for u in us:
            mask=0
            for j,f in enumerate(fs):
                if acc[u+p3*f]: mask|=1<<j
            if mask: classes.add((w-i,mask))
            else: has_empty=True
    nL=sum(1 for v in cvals(w,sigma) if acc[v])
    return len(classes)+(1 if has_empty else 0), nL

print("[2] FAM-A: L_w' over CLEAN alphabet {0,1}  (window-closure, theta=1)")
A=[]
for w in range(1,15):
    st,nL=minDFA(w,2); A.append(st)
    print(f"    w={w:2d}  minDFA={st:6d}  |L|={nL:6d}   size^(1/w)={st**(1.0/w):.4f}")

print("[3] FAM-B: L_w' over FULL alphabet {0,1,2} (window-closure, theta=1)")
B=[]
for w in range(1,12):
    st,nL=minDFA(w,3); B.append((w,st))
    print(f"    w={w:2d}  minDFA={st:6d}  |L|={nL:6d}   size^(1/w)={st**(1.0/w):.4f}")

# formula face for FAM-B (validated below): classes(depth i) = |{c_i(x) mod 3^(w-i)}|
def classesB(w):
    mod=3**w; invm=invs%mod; tot=0; det=[]
    for i in range(w):
        s={(x*invm)%mod//3**i for x in range(3**i)}
        det.append(len(s)); tot+=len(s)
    return tot+2, det
for w in range(1,10):
    stb=minDFA(w,3)[0]; stf,_=classesB(w)
    assert stb==stf, ("formula mismatch",w,stb,stf)
print("[4] formula classes(i)=|pi_{w-i}(C_i)| VALIDATED vs brute force, w=1..9")
for w in (12,13):
    stf,det=classesB(w)
    print(f"    w={w:2d}  minDFA(formula)={stf:6d}   size^(1/w)={stf**(1.0/w):.4f}")

# growth fits
import math
def fit(sz):
    ws=list(range(1,len(sz)+1))
    n=len(sz); s=0; sb=0; sw=0; sw2=0
    for w,y in zip(ws,[math.log(x) for x in sz]):
        s+=w*y; sb+=y; sw+=w; sw2+=w*w
    slope=(n*s-sw*sb)/(n*sw2-sw*sw)
    return math.exp(slope)
print(f"[5] growth law FAM-A (w=1..14): fit base = {fit(A):.4f}  (theory sqrt(2)=1.41421)")
print(f"    last ratios size(w)/size(w-2): {[round(A[w]/A[w-2],3) for w in range(4,14,2)]} -> 2")
print(f"    growth law FAM-B: fit base (w<=11) = {fit([b for _,b in B[:9]]):.4f} (theory sqrt(3)=1.73205)")

# ---------- Myhill-Nerode distinguishing-suffix receipt ----------
# suffix sigma = digits of (-c * u*) : from carry c the output tail = c + sigma*u*^-1 = 0
# (accept); from c' != c the tail = c'-c is not eventually 0 (reject).
print("[6] Nerode witness: sigma = digits(-c*u*), width w=4, horizon K=36")
w=4; K=36; ok=0; tested=0
for x1 in (0,1,2,5,7,11,17,23,31,41,53,61,70):
    for x2 in (3,4,13,29,43,59,76):
        if x1==x2: continue
        c1=carry_mod(x1,w,K); c2=carry_mod(x2,w,K)
        if c1==c2: continue
        sig=(-c1*ustar)%3**K
        T1=(c1+sig*invs)%3**K; T2=(c2+sig*invs)%3**K
        o1=[(T1//3**t)%3 for t in range(K)]; o2=[(T2//3**t)%3 for t in range(K)]
        assert all(d==0 for d in o1), ("accept-side fails",x1)
        # reject side: not eventually 0 within horizon (nonzero digit in last third)
        assert any(d!=0 for d in o2[2*K//3:]), ("reject-side fails",x1,x2)
        ok+=1; tested+=1
print(f"    {ok} carry pairs distinguished by the single suffix shape digits(-c*u*): accept->all-0, reject->nonzero tail")

# extra receipt: from ANY carry c, suffix digits(-c*u*) zeroes the output completely
c=carry_mod(17,4,K); sig=(-c*ustar)%3**K; T=(c+sig*invs)%3**K
assert T==0
print("    identity receipt: c + (-c*u*)*u*^-1 = 0 mod 3^36 (exact)")

print(f"[7] total runtime {time.time()-t0:.1f}s")
