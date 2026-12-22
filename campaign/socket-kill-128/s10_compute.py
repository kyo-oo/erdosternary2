import math, sympy
from collections import Counter

PREC=45; M=3**PREC
def inv(a,m): return pow(a,-1,m)
def term3(k,sign):
    v=0;k2=k
    while k2%3==0:k2//=3;v+=1
    return sign*pow(3,k-v,M)*inv(k2,M)%M
L4=0;k=1
while k<PREC+5:
    L4=(L4+term3(k,1 if k%2 else -1))%M;k+=1
ustar=L4//3
assert ustar%9==7 and ustar%3**20==235352482

def D(j):
    x=j*ustar%M;c=0
    while c<PREC and x%3<2: x//=3;c+=1
    return c

def E(k):
    s={0}
    for i in range(k): s={x+b*3**i for x in s for b in (0,1)}
    return s

def Mk(k):
    m={0}
    for lev in range(1,k+1):
        mod=3**lev;ui=inv(ustar%mod,mod)
        m={x*3%mod for x in m}|{(ui+x*3)%mod for x in m}
    return m

M12=Mk(12); assert len(M12)==4096
assert sorted(M12)[:8]==[0,7,21,63,97,189,265,291]
for j,d in [(7,14),(21,15),(63,16),(189,17),(97,16),(291,17),(265,13),(2037,20),(6111,21),(4111,22)]:
    assert D(j)==d,(j,D(j),d)
print("BANKED-OK u*%3^12=",ustar%3**12," M12cap[0,300]=",sorted(j for j in M12 if j<=300))

def v3(n):
    a=0
    while n%3==0:n//=3;a+=1
    return a

def Cnk(n,k):
    a=min(v3(n),k); np=n//3**v3(n); mod=3**(k-a); i=inv(np%mod,mod)
    C=set()
    for f in E(k-a):
        m0=f*i%mod
        for t in range(3**a): C.add(m0+t*mod)
    return C

mod8=3**8; Ek8=E(8)
for n in range(1,31):
    assert {m for m in range(mod8) if (m*n)%mod8 in Ek8}==Cnk(n,8)
print("Cnk-BRUTE-OK k=8 n=1..30")
print("n v3 |C8| |C9| |C10| |C11| |C12| minm  #<=300 #<=1000")
for n in range(1,31):
    a=v3(n); Cs=[Cnk(n,kk) for kk in range(8,13)]; C12=Cs[4]
    print(n,a,*[len(c) for c in Cs],min(m for m in C12 if m>0),
          sum(1 for m in C12 if 1<=m<=300),sum(1 for m in C12 if 1<=m<=1000))
for n in [1,2,4,7]:
    C=Cnk(n,12)
    print("n=",n,"C12&[1,100]=",sorted(m for m in C if 1<=m<=100))
scan={j for j in range(mod8) if (j*ustar)%mod8 in Ek8}
assert scan==Mk(8) and len(scan)==256
print("UNION-VIEW-OK {j: u* in E8/j} = M8 card 256 (same object)")

first={}
for j in range(3**12):
    d=D(j)
    if d>0 and d not in first: first[d]=j
champ={}
ws=sorted(first)
for w in range(1,max(ws)+1):
    champ[w]=min(first[d] for d in ws if d>=w)
print("FIRST-TO-DEPTH 12..30:",{w:champ[w] for w in range(12,31)})
dmax=max(first); print("MAX-D below 3^12:",dmax,"at",champ[dmax])

Dt=[0]+[D(j) for j in range(1,10001)]
pairs=[(m,n,m*n,Dt[m],Dt[n],Dt[m*n]) for m in range(1,101) for n in range(m,101)]
sel=[p for p in pairs if p[5]>=10]
print("PAIRS 1<=m<=n<=100:",len(pairs)," D(mn)>=10:",len(sel)," (null ~87; j-count D>=10 in [1,10^4] =",sum(1 for j in range(1,10001) if Dt[j]>=10),", null ~173)")
top=sorted(sel,key=lambda p:-p[5])[:16]
print("m  n  mn  D(m) D(n) D(mn) defect")
for m,n,j,dm,dn,dj in top: print(m,n,j,dm,dn,dj,dm+dn-dj)
amp=max(p[5]-p[3]-p[4] for p in pairs)
print("MAX-AMPLIFICATION D(mn)-D(m)-D(n) over all pairs:",amp)
both=[p for p in pairs if p[3]>=4 and p[4]>=4]
defs=[p[3]+p[4]-p[5] for p in both]
print("BOTH-DEEP(D>=4) pairs:",len(both),"defect mean/min/max:",round(sum(defs)/len(defs),2),min(defs),max(defs))
selmin=Counter(min(p[3],p[4]) for p in sel); selmax=Counter(max(p[3],p[4]) for p in sel)
print("D(mn)>=10: hist of min(Dm,Dn):",sorted(selmin.items())," max(Dm,Dn):",sorted(selmax.items()))
xs=[p[3]+p[4] for p in pairs]; ys=[p[5] for p in pairs]
mx=sum(xs)/len(xs); my=sum(ys)/len(ys)
cov=sum((a-mx)*(b-my) for a,b in zip(xs,ys)); vx=sum((a-mx)**2 for a in xs); vy=sum((b-my)**2 for b in ys)
print("corr(D(m)+D(n), D(mn)) =",round(cov/math.sqrt(vx*vy),3))
print("j<=10^4 D>=18 (j, D, factors):")
for j in range(2,10001):
    if Dt[j]>=18: print(" ",j,Dt[j],sympy.factorint(j))
print("COMPOSITION GAINS (u*v, D, factors' D, gain over max):")
for tup in [(7,97),(7,265),(97,265),(7,7),(97,97),(265,265),(7,679),(97,679),(679,679),
            (7,97,265),(7,7,97),(7,97,97),(265,265,265),(7,97,265,265)]:
    p=math.prod(tup); dp=D(p); ds=[D(t) for t in tup]
    print("  ",tup,"prod",p,"D",dp,"factors-D",ds,"gain",dp-max(ds))
for j in [7,97,679,49,5215,4111]:
    assert all(D(3**a*j)==D(j)+a for a in range(1,4))
print("DIV3-LAW-OK D(3^a j)=D(j)+a")

for k in range(2,11):
    mod=3**k;H=[x for x in E(k) if x%3==1]
    P={(a*b)%mod for a in H for b in H}
    assert P==set(range(1,mod,3)),(k,len(P))
print("E^x*E^x = 1+3Z_k EXACT k=2..10")
for k in range(2,9):
    mod=3**k;H=[x for x in E(k) if x%3==1];G=list(range(1,mod,3));Hs=set(H)
    T={frozenset((a*h)%mod for h in H) for a in G}
    capH={x for x in H if inv(x,mod) in Hs}
    HH={(h1*inv(h2,mod))%mod for h1 in H for h2 in H}
    print("k",k,"|G|",len(G),"|H|",len(H),"#distinct-translates",len(T),"|H/H|",len(HH),"H^x∩inv:",sorted(capH))
for k in range(8,13):
    mod=3**k;H={x for x in E(k) if x%3==1};ui=inv(ustar%mod,mod)
    orb={(ui*h)%mod for h in H}
    assert orb=={j for j in Mk(k) if j%3==1} and len(orb)==2**(k-1)
print("ORBIT u*^-1*E_k^x = M_k cap (1+3Z_k), card 2^(k-1), k=8..12 OK")
mod=3**12;H={x for x in E(12) if x%3==1};ui=inv(ustar%mod,mod)
orb=sorted((ui*h)%mod for h in H)
dist=Counter(D(j) for j in orb)
print("ORBIT12 depth dist (D:count):",sorted(dist.items()))
print("ORBIT12 members <=300:",[j for j in orb if j<=300])
M13=Mk(13)
br=Counter(sum(1 for t in range(3) if (j+t*mod) in M13) for j in orb)
print("ORBIT12 unit-class children in M13 (0/1/2/3 -> #classes):",sorted(br.items()))
