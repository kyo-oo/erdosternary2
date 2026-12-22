# K26 composite: Phi-basis on tree-window grids (champion path + siblings), Bareiss exact.
from math import log
PREC=60; M=3**PREC
def inv(a,m): return pow(a,-1,m)
def term3(k,sign):
    v=0;k2=k
    while k2%3==0: k2//=3; v+=1
    return sign*pow(3,k-v,M)*inv(k2,M)%M
L4=0;k=1
while k<PREC+5:
    L4=(L4+term3(k,1 if k%2==1 else -1))%M; k+=1
ustar=L4//3
assert ustar%3**20==235352482, "ustar FAIL"
K=48; MK=3**K
memo={}
def D(j):
    if j in memo: return memo[j]
    x=(j%M)*ustar%M; d=0
    for i in range(PREC):
        if x%3<=1: d+=1; x//=3
        else: break
    memo[j]=d; return d
champ={}
for lev in range(1,17):
    champ[lev]=next(j for j in range(1,40000) if D(j)>=lev)
print("CHAMPIONS 1..16:", [champ[l] for l in range(1,17)])
print("D:", {j:D(j) for j in (7,21,63,97,189,265,291,2037,4111)})

def bareiss(mat):
    A=[r[:] for r in mat]; n=len(A); sign=1; prev=1
    for i in range(n-1):
        if A[i][i]==0:
            for r in range(i+1,n):
                if A[r][i]!=0: A[i],A[r]=A[r],A[i]; sign=-sign; break
            else: return 0
        for r in range(i+1,n):
            for c in range(i+1,n):
                A[r][c]=(A[r][c]*A[i][i]-A[r][i]*A[i][c])//prev
        prev=A[i][i]
    return sign*A[-1][-1]
def v3(x):
    if x==0: return None
    v=0
    while x%3==0: v+=1; x//=3
    return v
def l3(x): return log(abs(x),3)
def phimat(cols,r0,n):
    pw=[pow(4,j,MK) for j in cols]
    return [[(pw[c]//3**i)%3 for c in range(len(cols))] for i in range(r0,r0+n)]
def vdm(cols):
    d=1
    for a in range(len(cols)):
        for b in range(a+1,len(cols)): d*=cols[b]-cols[a]
    return d

# ---- pipeline validation vs S04 receipts ----
CH=[2037,6111,4111,12333,36999,10363,31089,5215,15645,46935,140805]
for r0 in (0,1):
    dlt=bareiss(phimat(CH,r0,11))
    print("VAL champ20-30 rows Phi_%d..Phi_%d: det=%s v3=%s log3=%.2f"%(r0,r0+10,dlt,v3(dlt),l3(dlt)))
wcols=[r for r in range(12,3**12,81) if D(r)>=8][:16]
print("WIN16 cols:",wcols)
for r0 in range(0,7):
    dlt=bareiss(phimat(wcols,r0,16))
    print("VAL win16 rows Phi_%d..: v3=%s log3=%s"%(r0,v3(dlt),round(l3(dlt),2) if dlt else "det=0"))

# ---- grid families ----
def sibsT(cd,d):  # tree siblings: other surviving children of champion's parent
    par=cd%3**(d-1); node=cd%3**d; out=[]
    for t in range(3):
        ch=par+t*3**(d-1)
        if ch!=node and D(ch)>=d: out.append(ch)
    return out
def sibsC(cd,d,k=2):  # census siblings: next-smallest level-d survivors
    out=[]; r=cd+1
    while len(out)<k and r<3**d:
        if D(r)>=d: out.append(r)
        r+=1
    return out
def sibsS(cd,d,k=2):  # scale siblings: smallest level-d survivors at fresh scale >= 3^(d-1)
    out=[]; r=3**(d-1)
    while len(out)<k and r<3**d:
        if D(r)>=d and r!=cd: out.append(r)
        r+=1
    return out
FAM={'T':sibsT,'C':sibsC,'S':sibsS}
def build(w,s,mode):
    cols=[]
    for d in range(w-s+1,w+1):
        cd=champ[d]
        for x in [cd]+FAM[mode](cd,d):
            if x not in cols: cols.append(x)
    return cols
def fit(xs,ys):
    n=len(xs); mx=sum(xs)/n; my=sum(ys)/n
    return sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)

for mode in ('T','C','S'):
    print("="*20,"FAMILY",mode)
    pts=[]
    for s in (4,5,6):
        for w in range(8,15):
            cols=build(w,s,mode); n=len(cols)
            if n<2: print("w=%d s=%d n=%d SKIP"%(w,s,n)); continue
            dp=bareiss(phimat(cols,0,n)); dv=vdm(cols)
            if dp==0:
                dp2=bareiss(phimat(cols,w-s+1,n))
                print("w=%2d s=%d n=%2d det=0 | shifted r0=%d: %s"%(w,s,n,w-s+1, ("v3=%s log3=%.2f"%(v3(dp2),l3(dp2))) if dp2 else "0"))
                continue
            sv=v3(dp); sl=l3(dp); sep=sv-sl
            vs=v3(dv); vl=l3(dv); vsep=vs-vl
            print("w=%2d s=%d n=%2d | Phi v3=%2d log3=%7.2f sep=%+7.2f | VdM v3=%2d log3=%9.2f sep=%+9.2f | surp/pt=%+6.1f"%(
                w,s,n,sv,sl,sep,vs,vl,vsep,(sep-vsep)/n))
            pts.append((w,sv,sep))
    if len(pts)>2:
        xs=[p[0] for p in pts]; print("FAM %s: slope(v3 vs w)=%.3f slope(sep vs w)=%.3f over %d grids"%(
            mode,fit(xs,[p[1] for p in pts]),fit(xs,[p[2] for p in pts]),len(pts)))
# flat champion ladder baseline (same depths)
print("="*20,"FLAT LADDER")
for s in (4,5,6):
    for w in range(8,15):
        cols=[]
        for d in range(w-s+1,w+1):
            if champ[d] not in cols: cols.append(champ[d])
        n=len(cols)
        if n<2: print("w=%d s=%d flat: single node %s (DEGENERATE)"%(w,s,cols)); continue
        dp=bareiss(phimat(cols,0,n))
        print("w=%2d s=%d flat n=%d cols=%s -> %s"%(w,s,n,cols,("v3=%s log3=%.2f"%(v3(dp),l3(dp))) if dp else "det=0"))
