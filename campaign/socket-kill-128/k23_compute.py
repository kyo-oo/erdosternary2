import numpy as np, time
from functools import lru_cache
t0=time.time()

# ---------- u* mod 3^61 via DOSSIER ladder ----------
PREC=61; M=3**PREC
def term3(k,sign):
    v=0;k2=k
    while k2%3==0: k2//=3; v+=1
    return sign*pow(3,k-v,M)*pow(k2,-1,M)%M
L4=0;k=1
while k<PREC+5:
    L4=(L4+term3(k,1 if k%2 else -1))%M;k+=1
ustar=L4//3
assert ustar%9==7 and ustar%2187==664
print("u* OK: 7 mod 9, 664 mod 2187; digits:",''.join(str((ustar//3**i)%3) for i in range(12)))

# ---------- depth sweep j<=10^6 (uint64-split mod 3^40) ----------
X=10**6
P20=3**20; P40=3**40
u0=ustar%P20; u1=(ustar//P20)%P20
j=np.arange(X+1,dtype=np.uint64)
r=(j*np.uint64(u0)+np.uint64(P20)*((j*np.uint64(u1))%np.uint64(P20)))%np.uint64(P40)
alive=np.ones(X+1,dtype=bool); alive[0]=False
D=np.zeros(X+1,dtype=np.int32); D[0]=-1
t=r.copy()
for lev in range(40):
    if not alive.any(): break
    d3=t%np.uint64(3)
    newly=alive&(d3==np.uint64(2))
    D[newly]=lev
    alive&=(d3<np.uint64(2))
    t//=np.uint64(3)
assert (not alive.any())
print("max depth <=1e6:",D[1:].max(),"(M06 receipt: 30)  time %.1fs"%(time.time()-t0))
n3=X//3
assert np.array_equal(D[3::3][:n3],D[1:n3+1]+1),"div3 law FAIL"
print("div3 law D(3j)=D(j)+1 EXACT for all 3j<=1e6")

pm=np.maximum.accumulate(D)          # pm[x]=max D over 1..x (j=0 carries -1)
recs=np.nonzero(D[1:]>pm[:-1])[0]+1  # fresh entries (records, first exact depth)
recD=D[recs]
champ_ref={20:2037,21:6111,22:4111,23:12333,24:36999,25:10363,26:31089,27:5215,28:15645,29:46935,30:140805}
mine={int(d):int(jj) for jj,d in zip(recs,recD)}
assert all(mine.get(w)==v for w,v in champ_ref.items())
print("fresh entries D=20..30 MATCH M-INTEL/M04 EXACT")
print("all fresh entries:",[(int(a),int(b)) for a,b in zip(recs,recD)])

# ---------- descent table ----------
deep=np.nonzero(D>=8)[0]; Dd=D[deep]
RHOS=[('1/3',lambda j:(j-1)//3),('1/2',lambda j:(j-1)//2),('0.6',lambda j:(3*j)//5),
      ('0.66',lambda j:(33*j)//50),('2/3',lambda j:(2*j)//3),('1',lambda j:j-1)]
best={};delta={}
for nm,f in RHOS:
    idx=np.array([f(int(x)) for x in deep],dtype=np.int64)
    best[nm]=pm[idx]; delta[nm]=Dd-best[nm]
print("\nDESCENT TABLE  D | n_j | maxdelta@rho: 1/3 1/2 0.6 0.66 2/3 1 | n(d23<=1) n(d23<=2)")
for d in range(8,31):
    m=Dd==d
    if not m.any(): continue
    print(d,int(m.sum()),*[int(delta[nm][m].max()) for nm,_ in RHOS],
          int((delta['2/3'][m]<=1).sum()),int((delta['2/3'][m]<=2).sum()))
isrec=np.zeros(X+1,bool); isrec[recs]=True
nr=~isrec[deep]
print("non-record deep j: maxdelta per rho (count>1, count>2):")
for nm,_ in RHOS:
    print("  ",nm,int(delta[nm][nr].max()),int((delta[nm][nr]>1).sum()),int((delta[nm][nr]>2).sum()))

# ---------- breakers ----------
def brk(nm,c):
    m=delta[nm]>c; return deep[m],delta[nm][m]
print("\nBREAKER SETS (D>=8): rho,c | n | n<=1e3,1e4,1e5,1e6")
for nm,c in [('2/3',1),('2/3',2),('0.66',1),('1/2',1),('1/2',2),('1/3',1)]:
    b,db=brk(nm,c)
    print(" ",nm,c,len(b),[int((b<=g).sum()) for g in (10**3,10**4,10**5,10**6)])
b,db=brk('2/3',1)
order=np.argsort(-db)
print("worst breakers (2/3,1): j  D  j%3  bestAnc<=2j/3  D(anc)  delta")
for i in order[:14]:
    jj=int(b[i]); y=(2*jj)//3
    ai=int(np.argmax(D[1:y+1]))+1
    print("  ",jj,int(D[jj]),jj%3,ai,int(D[ai]),int(db[i]))
nrb=sorted(set(int(x) for x in b)-set(int(x) for x in recs))
print("non-record breakers(2/3,1):",nrb[:40],"... total",len(nrb))
prims=[int(x) for x in recs if x%3]
print("primitive (3-free) fresh entries:",prims)
print("counts <=1e3,1e4,1e5,1e6: records",[(g,int((recs<=g).sum())) for g in (10**3,10**4,10**5,10**6)],
      "primitives",[(g,int(sum(1 for p in prims if p<=g))) for g in (10**3,10**4,10**5,10**6)])

# ---------- population ----------
@lru_cache(maxsize=None)
def P(W,Xx):
    if W<=0: return int(Xx)
    return int((D[1:int(Xx)+1]>=W).sum())
print("\nfluid receipt (W,X,P,X*(2/3)^W):")
for (W,Xx) in [(4,10000),(6,100000),(8,100000),(10,1000000),(12,1000000)]:
    print("  ",W,Xx,P(W,Xx),"%.1f"%(Xx*(2/3)**W))
Xg=np.unique(np.logspace(3,6,28).astype(int))
pairs=[('1/3',1,lambda x:x//3),('1/3',2,lambda x:x//3),('1/3',3,lambda x:x//3),
       ('1/2',1,lambda x:x//2),('1/2',2,lambda x:x//2),
       ('0.6',1,lambda x:(3*x)//5),('0.66',1,lambda x:(33*x)//50),
       ('2/3',1,lambda x:(2*x)//3),('2/3',2,lambda x:(2*x)//3)]
print("POPULATION: rho,c | pred=rho*(3/2)^c | meas fluid ratio | max deficit (W,X,P,P') | recs-in-window")
for nm,c,f in pairs:
    rs=[];md=-10**9;am=None
    for Xx in Xg:
        for W in range(2,31):
            if W-c<0: continue
            pX=P(W,int(Xx))
            if pX==0: continue
            pY=P(W-c,f(int(Xx)))
            if pX>=3 and Xx*(2/3)**W>=3: rs.append(pY/pX)
            if pX-pY>md: md=pX-pY; am=(W,int(Xx),pX,pY)
    rin=None
    if am:
        W,Xx,pX,pY=am; y=f(Xx); rin=int(((recs>y)&(recs<=Xx)).sum())
    print("  %s %d pred=%.3f meas=%s maxdef=%d %s recsWin=%s"%(
        nm,c,(2/3)**0 if False else ({'1/3':1/3,'1/2':1/2,'0.6':0.6,'0.66':0.66,'2/3':2/3}[nm])*(1.5)**c,
        ("%.3f"%(sum(rs)/len(rs)) if rs else "-"),md,am,rin))
# critical pair detail
rows=[]
for Xx in Xg:
    for W in range(2,31):
        pX=P(W,int(Xx)); pY=P(W-1,(2*int(Xx))//3)
        if pX>0 and pX-pY>0:
            y=(2*int(Xx))//3; rin=int(((recs>y)&(recs<=int(Xx))).sum())
            rows.append((pX-pY,W,int(Xx),pX,pY,rin))
rows.sort(reverse=True)
print("top deficits at (2/3,1): def W X P(W,X) P(W-1,2X/3) recsWin:")
for q in rows[:12]: print("  ",q)
print("grid pts with deficit>0:",len(rows),"of",28*29,"| max def overall:",rows[0][0] if rows else 0)
print("total time %.1fs"%(time.time()-t0))
