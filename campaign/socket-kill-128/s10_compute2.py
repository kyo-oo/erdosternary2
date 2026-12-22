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
# champion ladder excluding j=0
first={}
for j in range(1,3**12):
    d=D(j)
    if d>0 and d not in first: first[d]=j
ws=sorted(first)
champ={w:min(first[d] for d in ws if d>=w) for w in range(13,max(ws)+1)}
print("FIRST-TO-DEPTH:",champ)
print("MAX-D in [1,3^12):",max(ws),"first at",first[max(ws)])
D16=champ[20]
print("DOSSIER check w=20..30:",[champ[w] for w in range(20,31)])
# anatomy of 5215 and friends
for j in [5,7,35,149,745,1043,5215,4111,2037,679,6111]:
    print("D(",j,")=",D(j),sympy.factorint(j))
# family persistence
print("7*3^a:",[(a,D(7*3**a)) for a in range(0,8)])
print("97*3^a:",[(a,D(97*3**a)) for a in range(0,6)])
print("679*3^a:",[(a,D(679*3**a)) for a in range(0,4)])
print("4111*3^a:",[(a,D(4111*3**a)) for a in range(0,3)])
print("5215*3^a:",[(a,D(5215*3**a)) for a in range(0,3)])
# amplification max pair
pairs=[(m,n,m*n,D(m),D(n),D(m*n)) for m in range(1,101) for n in range(m,101)]
amp=max(p[5]-p[3]-p[4] for p in pairs)
best=[p for p in pairs if p[5]-p[3]-p[4]==amp]
print("MAX-AMP",amp,"pairs:",[(p[0],p[1],p[2],p[3],p[4],p[5]) for p in best[:8]])
# shallow-shallow reaching depth >=10
ss=[(m,n,mn,dm,dn,dmn) for m,n,mn,dm,dn,dmn in pairs if dmn>=10 and dm<=1 and dn<=1]
print("shallow(<=1)x shallow(<=1) pairs reaching D>=10:",len(ss),ss[:10])
# orbit top members k=12
mod=3**12
ui=inv(ustar%mod,mod)
orb=sorted((ui*h)%mod for h in {x for x in E(12) if x%3==1})
top=[(j,D(j)) for j in orb if D(j)>=24]
print("ORBIT12 D>=24:",[(j,d,sympy.factorint(j)) for j,d in top])
# clean-product census anchor: Cantor numbers <=30000 (T1 null)
print("#Cantor<=30000:",sum(1 for m in range(1,30001) if m in E(10) or (m<3**9 and m in E(9))))
