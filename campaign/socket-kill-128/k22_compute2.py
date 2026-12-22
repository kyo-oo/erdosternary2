import numpy as np, gmpy2, math, time
from gmpy2 import mpz
t0=time.time()
L=80; M3=3**L
def term3(k,sign):
    v=0;k2=k
    while k2%3==0:k2//=3;v+=1
    return sign*pow(3,k-v,M3)*pow(k2,-1,M3)%M3
L4=0;k=1
while k<L+10:
    L4=(L4+term3(k,1 if k%2==1 else -1))%M3;k+=1
ustar=L4//3
assert ustar%3**20==235352482
U=pow(ustar,-1,M3)
def D(j,W=L):
    x=j*ustar%3**W; c=0
    while c<W and x%3<2: x//=3; c+=1
    return c
def Ds(x,W=L):
    c=0
    while c<W and x%3<2: x//=3; c+=1
    return c
# census receipt (M_12 head + champs)
c12=None; ch={}
cur=np.zeros(1,dtype=np.int64)
for d in range(1,25):
    m=3**d; Ud=int(U%m); a=cur*3; b=(Ud+a)%m
    cur=np.unique(np.concatenate([a,b])); ch[d]=int(cur[1])
    if d==12: c12=cur.copy()
print("M_12 head (dossier 0,7,21,63,97,189,265,291):",c12[:8].tolist())
# brute champion scans
first={}; rec={}; best=0
for j in range(1,500001):
    d=D(j,45)
    if d not in first: first[d]=j
    if d>best: best=d; rec[d]=j
print("D-exact champs w=17..31:",[(w,first[w]) for w in range(17,32) if w in first])
print("D>=w envelope w=17..31:",[(w,rec[w]) for w in range(17,32) if w in rec])
ws=[w for w in range(17,32) if w in rec]; ys=[math.log(rec[w]) for w in ws]
n=len(ws); mx=sum(ws)/n; my=sum(ys)/n
sl=sum((w-mx)*(y-my) for w,y in zip(ws,ys))/sum((w-mx)**2 for w in ws)
ic=my-sl*mx
ssxy=sum((w-mx)*(y-my) for w,y in zip(ws,ys)); ssxx=sum((w-mx)**2 for w in ws); ssyy=sum((y-my)**2 for y in ys)
print(f"envelope fit slope={sl:.4f} ln(3/2)={math.log(1.5):.4f} R2={ssxy**2/(ssxx*ssyy):.4f} m61pred={math.exp(ic+61*sl):.2e}")
# door a: 3-adic clean prefix of 4^m (Phi-reads)
def c0(m,W=60):
    x=pow(4,m,3**W); c=0
    while c<W and x%3<2: x//=3; c+=1
    return c
print("=== door a: c0(q*j) vs D(j), s*=6+2v3(j) ===")
for j in [679,2037,4111,10363,5215]:
    print(f"j={j:6d} D={D(j)} v3={0 if j%3 else 1} c0(j)={c0(j)} c0(3j)={c0(3*j)} c0(9j)={c0(9*j)} c0(27j)={c0(27*j)}")
# quiet powers
clean=[m for m in range(0,401) if all(ch in '01' for ch in gmpy2.digits(mpz(4)**m,3))]
print("fully-clean 4^m, m<=400:",clean)
# real ternary near-miss of shadow candidates m=9j
def realstats(m):
    s=gmpy2.digits(mpz(4)**m,3); n=len(s); n2=s.count('2'); best=0; cur=0
    for cch in s:
        cur=cur+1 if cch in '01' else 0; best=max(best,cur)
    p=0
    while p<n and s[p] in '01': p+=1
    q=0
    while q<n and s[n-1-q] in '01': q+=1
    return n,round(n2/n,3),best,p,q
for j in [679,4111,10363,5215]:
    n,f2,run,ptop,pbot=realstats(9*j)
    print(f"4^(9*{j}): digits={n} frac2={f2} longest01run={run} cleanTop={ptop} cleanLow={pbot}")
# lane depths V_c
V1=4*ustar%3**L; V4=256*ustar%3**L
for j in [679,4111,10363,5215]:
    print(f"lanes j={j}: D(u*)={D(j)} D(4u*)={Ds(j*V1%3**L)} D(256u*)={Ds(j*V4%3**L)}")
# ancestor sanity: a_k*u* = tail_k clean for k<=D
def anc(j,kk):
    E=(j*ustar)%3**kk
    return ((j-U*E)%3**L)//(3**kk)
j=5215
print("anc in M_inf (tail clean):",all(Ds(anc(j,kk)*ustar%3**(L-kk),L-kk)>=27-kk for kk in range(0,28)))
print("elapsed",round(time.time()-t0,1))
