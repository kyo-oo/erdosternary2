import time, math, itertools
from collections import Counter
t0 = time.time()
PREC = 66; M3 = 3**PREC
def inv(a,m): return pow(a,-1,m)
def term3(k, sign):
    v=0; k2=k
    while k2%3==0: k2//=3; v+=1
    return sign*pow(3,k-v,M3)*inv(k2,M3)%M3
L4=0; k=1
while k < PREC+5:
    L4 = (L4 + term3(k, 1 if k%2==1 else -1)) % M3; k+=1
ustar = L4//3
def digits3(x,L):
    d=[]
    for _ in range(L): d.append(x%3); x//=3
    return d
assert ''.join(map(str,digits3(ustar,60))) == "121022010212101121000120012010002120112102000111102110102201"
assert ustar%2187==664 and ustar%9==7 and ustar%3==1
print("u* ladder verified (60 digits + 664 mod 2187), t=%.1fs"%(time.time()-t0))
LW=3**25
def ndig(n): return digits3((n*ustar)%LW,25)
def depth_ds(ds):
    d=0
    while d<25 and ds[d]<2: d+=1
    return d
def depth_n(n):
    x=(n*ustar)%M3; d=0
    while x%3<2 and d<74: x//=3; d+=1
    return d

# ---------- PART 1: margin table A(n,k) = max_{e in E_k} v3(n*u* - e), E_k={e<3^k, digits {0,1}}
rows={}
for n in range(1,301):
    ds=ndig(n); d=depth_ds(ds); A=[]
    for kk in range(21):
        if kk>=d: A.append(d)
        else:
            j=kk
            while ds[j]==0: j+=1
            A.append(j)
    rows[n]=(d,A)
assert all(max(A)==d for d,A in rows.values()), "max_k A != depth"
def v3i(x):
    v=0
    while x%3==0: x//=3; v+=1
    return v
chain_ok = all(rows[n][0]-v3i(n)==rows[n//3**v3i(n)][0] for n in range(1,301))
print("P1 max_k A(n,k)=depth(n): 300/300 EXACT; div3 chain depth(n)-v3(n)=depth(core):", chain_ok)
def v3(x):
    if x==0: return 999
    v=0
    while x%3==0: x//=3; v+=1
    return v
ok=True
for n in range(1,13):
    x=(n*ustar)%LW; ds=ndig(n); d=depth_ds(ds)
    for kk in range(11):
        best=max(v3(x-e) for e in (sum(b*3**i for i,b in enumerate(bits)) for bits in itertools.product((0,1),repeat=kk)))
        if kk<d:
            j=kk
            while ds[j]==0: j+=1
        else: j=d
        if best!=j: ok=False; print("BF MISMATCH",n,kk,best,j)
print("P1 brute-force over E_k (n<=12, k<=10, 2^k e each):", ok)
c300=Counter(d for d,A in rows.values())
print("P1 depth hist n<=300:", dict(sorted(c300.items())))
tops=sorted(((d,n) for n,(d,A) in rows.items()),reverse=True)[:8]
print("P1 champions n<=300 (depth,n):", tops)
for n in [1,2,3,4,5,6,7,8,9,10,13,21,63,97,189,265,291]:
    d,A=rows[n]
    print("P1 n=%3d depth=%2d A(k=0..20)=%s"%(n,d,A))
for n in [7,21,63,189]:
    d,A=rows[n]
    print("P1 M-view n=%d: max_k M(n,k)=%d (A-v3(n))"%(n,max(A)-v3i(n)))

# ---------- PART 2/3: depth pass to 1e7
print("=== depth pass n<=1e7 ===", flush=True)
pow23=[(2/3)**d for d in range(75)]
cps=sorted(set([10**j for j in range(2,8)]+[3**j for j in range(1,14)]+[2**j for j in range(4,24)]))
cpset=set(cps); sn={}
f=0; hist=[0]*75; S=0.0; dmax=-1; champ=0; chev=[]
for n in range(1,10**7+1):
    f=(f+ustar)%M3
    g=f; d=0
    while g%3<2 and d<74: g//=3; d+=1
    hist[d]+=1; S+=pow23[d]
    if d>dmax: dmax=d; champ=n; chev.append((d,n))
    if n in cpset:
        tail=[0]*76; acc=0
        for w in range(74,-1,-1): acc+=hist[w]; tail[w]=acc
        C=max(tail[w]*(1.5**w)/n for w in range(0,dmax+1))
        sn[n]=(dmax,S/n,C,tail)
    if n%10**6==0: print("  n=%d t=%.1f dmax=%d"%(n,time.time()-t0,dmax), flush=True)
print("pass done t=%.1f Dmax(1e7)=%d champ=%d #records=%d"%(time.time()-t0,dmax,champ,len(chev)))
print("records:", chev)

print("=== PART 2: distribution vs Yaglom-geometric (1/3)(2/3)^w ===")
for w in range(0,22):
    exp=10**7*(1/3)*(2/3)**w
    print("w=%2d count=%8d expect=%9.1f ratio=%.3f"%(w,hist[w],exp,hist[w]/exp if exp else float('nan')))
print("S(N)/N ledger (sum rule, c=3/5 target):")
for N in [10**j for j in range(2,8)]:
    print("  N=%9d S/N=%.5f dev=%+.5f Dmax=%2d C(N)=%.3f"%(N,sn[N][1],sn[N][1]-0.6,sn[N][0],sn[N][2]))
for L in range(1,14):
    N=3**L
    pred=0.6+0.4*(4/9)**L
    print("  N=3^%-2d=%8d S/N=%.7f block-exact-pred=%.7f ok=%s"%(L,N,sn[N][1],pred,abs(sn[N][1]-pred)<2e-6))
print("dyadic shells:", " ".join("2^%d:%.4f"%(j,sn[2**j][1]) for j in range(12,24,2)))

print("=== PART 3: conditional tails P_N(depth>=w) / (2/3)^w ===")
for N in [10**3,10**5,10**7]:
    tl=sn[N][3]
    print("N=%d:"%N+" ".join("w%d:%.3f"%(w,tl[w]/N/((2/3)**w)) for w in [3,6,9,12,15,18,21,24] if tl[w]>0))
print("=== PART 3: extremes / Gumbel ===")
lnr=math.log(1.5)
for N in [10**j for j in range(2,8)]:
    dN=sn[N][0]; off=dN-math.log(N)/lnr
    print("N=%9d Dmax=%2d log1.5N=%6.2f GumbelG=%+5.2f C(N)=%.2f"%(N,dN,math.log(N)/lnr,off*lnr,sn[N][2]))
for N,d in [(10**8,48),(10**10,58),(10**11,61)]:
    print("banked N=%9d Dmax=%2d GumbelG=%+5.2f"%(N,d,(d-math.log(N)/lnr)*lnr))
print("record spikes (3/2)^w / m_w  [C(N) lower bounds at champion N]:")
chlist=[(14,7),(15,21),(16,63),(17,189),(19,679),(20,2037),(22,4111),(25,10363),(27,5215),(30,140805),(31,422415),(32,1267245),(33,2729236),(45,3495775),(48,94385925),(57,1515312610),(58,4545937830),(61,68728276381)]
mx=0
for w,m in chlist:
    r=1.5**w/m
    if r>mx: mx=r; arg=(w,m)
    print("  w=%2d m=%11d spike=%.2f"%(w,m,r))
print("sup spike (banked+session)=%.2f at w=%d m=%d"%((mx,)+arg))
rs=[m/1.5**w for w,m in chlist]
print("champion price band m_w/(3/2)^w: min=%.3f max=%.3f (no-arbitrage band)"%(min(rs),max(rs)))

print("=== PART 4: identities ===")
allok=True
for kk in range(1,13):
    got=sn[3**kk][3][kk]
    if got!=2**kk: allok=False; print("  ID1 FAIL k=%d got=%d"%(kk,got))
print("ID1 #{n<=3^k: depth>=k}=2^k for k=1..12:", allok)
for kk in range(1,11):
    got=sn[3**(kk+1)][3][kk]
    print("  mandate-form k=%d: #{n<=3^(k+1): depth>=k}=%d vs 2^k=%d (3*2^k=%d)"%(kk,got,2**kk,3*2**kk))
yok=True
for L in [12,13]:
    tl=sn[3**L][3]
    for w in range(0,L+1):
        if tl[w]!=2**w*3**(L-w): yok=False; print("  YAGLOM FAIL",L,w,tl[w],2**w*3**(L-w))
print("Yaglom-exact #{n<=3^L: depth>=w}=2^w*3^(L-w), L=12,13 all w<=L:", yok)
print("empirical Markov P(depth>=k+s | depth>=k) vs (2/3)^s, N=1e7:")
tl=sn[10**7][3]
for k in [2,5,8,12,16]:
    print("  k=%2d "%k+" ".join("s%d:%.3f(vs %.3f)"%(s,tl[k+s]/tl[k],(2/3)**s) for s in range(1,6)))
okc=0; tot=0
for kk in range(0,8):
    P=3**kk
    for r in range(0,3**8):
        if depth_n(r)<kk: continue
        tot+=1
        c=sum(1 for t in range(3) if depth_n(r+t*P)>=kk+1)
        if c==2: okc+=1
print("cousin lemma (exactly 2 of {r, r+3^k, r+2*3^k} survive to k+1): %d/%d blocks, n<3^8, k<=7"%(okc,tot))
for (r,kk,ss) in [(0,6,4),(7,10,3),(7,5,4),(97,8,3),(189,7,3),(5215,12,3),(2037,14,3)]:
    P=3**kk; c=sum(1 for t in range(3**ss) if depth_n(r+t*P)>=kk+ss)
    print("node-Markov r=%d k=%d s=%d: survivors=%d vs 2^s=%d"%(r,kk,ss,c,2**ss))
print("=== C(N) exact scan N<=30000 ===")
darr=[99]+[depth_n(n) for n in range(1,30001)]
tailc=[0]*80; best=(0,None,None)
for N in range(1,30001):
    tailc[darr[N]]+=1
    acc=0; Cmax=0.0; wbest=0
    for w in range(48,-1,-1):
        acc+=tailc[w]
        r=acc*(1.5**w)/N
        if r>Cmax: Cmax=r; wbest=w
    if Cmax>best[0]: best=(Cmax,N,wbest)
print("sup_{N<=3e4, w} P_N(depth>=w)*(3/2)^w = %.2f at N=%d w=%d"%best)
print("TOTAL t=%.1fs"%(time.time()-t0))
