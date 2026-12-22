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
assert ustar%3**20==235352482, "u* receipt FAIL"
U=pow(ustar,-1,M3)
def D(j,W=L):
    x=j*ustar%3**W; c=0
    while c<W and x%3<2: x//=3; c+=1
    return c

# ---------- census / champions ----------
cur=np.zeros(1,dtype=np.int64); ch={}
for d in range(1,25):
    m=3**d; Ud=int(U%m)
    a=cur*3
    b=(Ud+a)%m
    cur=np.unique(np.concatenate([a,b]))
    assert len(cur)==2**d
    ch[d]=int(cur[1])
banked={20:2037,21:6111,22:4111,23:12333,24:36999,25:10363,26:31089,27:5215,28:15645,29:46935,30:140805}
ok=all(ch[d]==banked[d] for d in range(20,25))
print("census champs d=17..24:",[ch[d] for d in range(17,25)],"| banked20-24 match:",ok)

tab={19:ch[19]}; tab.update(banked)
seeds=[]
for w in range(19,31):
    j=tab[w]; s=j
    while s%3==0: s//=3
    if s not in seeds: seeds.append(s)
print("seeds(3-free) w/ depth:",[(s,D(s)) for s in seeds])
s0=seeds[0]
print("ray law on",s0,":", all(D(3**t*s0)==D(s0)+t for t in range(0,45)))

# ---------- Lambda(CAP) ----------
def lam(CAP):
    best=(0,0)
    for j in range(1,CAP+1):
        d=D(j,45)
        if d>best[0]: best=(d,j)
    return best
LA=lam(10**6)
print("Lambda(10^6) = (depth, j) =",LA)

# ---------- ancestor chains ----------
def anc_chain(j,K=20):
    E=0; out=[]
    for kk in range(0,K+1):
        if kk>0:
            E=(j*ustar)%3**kk           # prefix digits (clean while kk<=D(j))
            a=((j-U*E)%3**L)//(3**kk)   # ancestor, residue in [0,3^(L-kk))
        else:
            a=j%3**L
        out.append(a)
    return out
def v3(x,W):
    c=0
    while c<W and x%3==0: x//=3; c+=1
    return c
CAP=10**6
print("=== ancestor near-integrality profiles (k=1..20) ===")
names={}
for j in [679,2037,4111,10363,5215,15645,46935,140805]:
    A=anc_chain(j,20); dj=D(j)
    NI=[];B=[];BS=[];Z=[]
    for kk in range(1,21):
        a=A[kk]; m=round(j/3**kk)
        NI.append(v3((a-m)%3**(L-kk),L-kk) if a!=m else L-kk)
        b=0
        for v in range(1,min(L-kk,40)+1):
            if a%3**v<CAP: b=v
        B.append(b)
        bs=0
        for v in range(1,min(L-kk,40)+1):
            if a%3**v<j: bs=v
        BS.append(bs)
        # zero-run starting at forced depth d_k = D(j)-kk
        x=a; pos=max(dj-kk,0); w=L-kk; run=0
        for _ in range(pos,w):
            if x%3==0: x//=3; run+=1
            else: break
        Z.append(run)
    print(f"j={j:6d} D={dj}: NI={NI}")
    print(f"        B(CAP=1e6)={B}")
    print(f"        B(self=j) ={BS}")
    print(f"        zero-run@forced-depth={Z}")
print("elapsed",time.time()-t0)
