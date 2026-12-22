import numpy as np, time
t0=time.time()
# ---- u* ladder (DOSSIER recipe) ----
PR=27; M3=3**PR; L4=0
for k in range(1,PR+5):
    v=0;k2=k
    while k2%3==0: k2//=3; v+=1
    t=(pow(3,k-v,M3)*pow(k2,-1,M3))%M3
    L4=(L4+t)%M3 if k%2 else (L4-t)%M3
ustar=L4//3
assert ustar%9==7 and ustar%2187==664
print("ustar ok, mod 3^10 =", ustar%3**10)

# ---- build M_W by the 2-lift (K19 one-line census), W<=20 ----
Wmax=20
Ms=[np.array([0],dtype=np.int64)]
for w in range(Wmax):
    um=ustar%(3**(w+1)); c=Ms[-1]
    d=(c*um)%(3**(w+1))//3**w          # digit_w(c*u*)
    poison=(2-d)%3                      # the one killed lift t
    pw=3**w
    nxt=np.concatenate([c[poison!=t]+t*pw for t in range(3)])
    Ms.append(np.sort(nxt))
for w in range(1,Wmax+1): assert len(Ms[w])==2**w
# cross-check M_W = v*E_W mod 3^W (w<=10) + dossier M_12 head
for w in [4,7,10]:
    v=pow(ustar,-1,3**w); E=[]
    for i in range(2**w):
        e=0
        for j in range(w):
            if (i>>j)&1: e+=3**j
        E.append(e)
    assert set((np.array(E)*v)%3**w)==set(Ms[w].tolist()), w
print("M_W == v*E_W verified w=4,7,10; M_12 head:",Ms[12][:8].tolist())

# ---- discrepancy ----
def disc(a,P):  # a sorted in [0,P), N=len -> (D_W K19-style, D* star normalized)
    N=len(a); rho=N/P; i=np.arange(N)
    E1=i-rho*a                       # at r=a_i
    a2=np.concatenate([a[1:]-1,[P-1]])
    E2=np.concatenate([i[:-1]-rho*a2[:-1],[N-1-rho*(P-1)]])
    DW=max(np.max(np.abs(E1)),np.max(np.abs(E2)))
    t=a/P
    DS=max(np.max(np.abs((i+1)/N-t)),np.max(np.abs(i/N-t)))
    return DW,DS
res={}
for w in range(4,Wmax+1):
    DW,DS=disc(Ms[w],3**w); res[w]=(DW,DS)
DW={w:2**w*res[w][1] for w in res}   # K19 convention EXACT (2^W * star D*)
for w in range(8,Wmax+1): print(w, round(DW[w],1))
DW[21]=215.3; DW[22]=390.1  # K19 (my series matches theirs exactly to w=20)
K19={8:5.4,9:4.1,10:7.2,11:9.1,12:12.1,13:16.2,14:29.3,15:41.0,16:46.8,17:47.3,18:64.2,19:87.7,20:122.3}
print("K19 match (max rel dev):", max(abs(DW[w]-K19[w])/K19[w] for w in K19))
def fit(ws):
    x=np.array(ws,dtype=float); y=np.log2([DW[w] for w in ws])
    return np.polyfit(x,y,1)[0]
for ws in [range(8,17),range(16,21),range(8,21),range(18,23),range(8,23)]:
    b=fit(ws); print(f"beta[{ws[0]}..{ws[-1]}]={b:.3f}  lambda2=2^(beta-1)={2**(b-1):.4f}")
# star-discrepancy rate (normalized classes)
x=np.arange(8,21,dtype=float); y=np.log2([res[w][1] for w in range(8,21)])
sl=np.polyfit(x,y,1)[0]
print("D*(C_W) ~ 2^(-b* W): b* =", round(-sl,3), " lambda2 := D* rate =", round(2**sl,4))
print("D_W/2^(W/2):", [round(DW[w]/2**(w/2),2) for w in range(8,23)])

# ---- MC random baseline ----
rng=np.random.default_rng(7)
for w in [12,14]:
    P=3**w; N=2**w; vals=[]
    for _ in range(30):
        a=np.sort(rng.choice(P,N,replace=False)); vals.append(disc(a,P)[1])
    print(f"w={w}: random D* mean {np.mean(vals):.2e} max {max(vals):.2e} | socket {res[w][1]:.2e} | ratio {np.mean(vals)/res[w][1]:.1f}x")

# ---- Fourier: exact twisted Riesz product ----
def muhat(W,h):  # muhat_W(h) = prod_{k=1..W} (1+zeta_{3^k}^{h v})/2, v=u*^-1 mod 3^W
    v=pow(ustar,-1,3**W); h=np.asarray(h,dtype=np.int64); out=np.ones(h.shape,complex)
    for k in range(1,W+1):
        out*= (1+np.exp(2j*np.pi*(h*(v%3**k))%3**k/ (3.0**k)*1.0 +0j)+0) if False else (1+np.exp(2j*np.pi*h*(v%3**k)/3.0**k))/2
    return out
# direct check W=8
a8=Ms[8]; hh=np.arange(1,51)
direct=np.array([np.sum(np.exp(2j*np.pi*a8*h/3**8)) for h in hh])/2**8
print("product formula max|err| W=8:", np.max(np.abs(direct-muhat(8,hh))))
# cascade identity muhat_W(3^(W-L) m)=R_L(m): W=12,L=3
L=3; W=12; m=np.arange(1,10)
RL=np.array([np.sum(np.exp(2j*np.pi*Ms[L]*mm/3**L)) for mm in m])/2**L
print("cascade max|err|:", np.max(np.abs(muhat(W,3**(W-L)*m)-RL)))
# low-mode decay ~ 2^-W?
for h in [1,2,3,5,7]:
    v=[abs(muhat(W,[h])[0]) for W in range(8,17)]
    print(f"h={h}: |muhat_W|*2^W =", [round(x*2**W,1) for W,x in zip(range(8,17),v)])

# ---- L2 Lyapunov (Parseval): sum_m |R_L(m)|^2 = (3/2)^L ----
for L in [6,8,10,12]:
    x=np.zeros(3**L); x[Ms[L]]=1
    F=np.fft.fft(x)/2**L
    s=np.sum(np.abs(F)**2)
    print(f"L={L}: Parseval sum={s:.3f} vs (3/2)^L={(1.5)**L:.3f}  ratio={s/(1.5)**L:.6f}")

# ---- ET L1 mass of the cascade band: ET_L = sum |R_L(m)|/m ----
print("L : ET_L : ET_L*2^(L/2) : ET_L/L*2^(L/2)")
for L in range(4,13):
    x=np.zeros(3**L); x[Ms[L]]=1
    F=np.fft.fft(x)/2**L; m=np.arange(1,3**L)
    et=np.sum(np.abs(F[1:])/m)
    print(L, f"{et:.4f}", f"{et*2**(L/2):.3f}", f"{et*2**(L/2)/L:.3f}")

# ---- Galerkin matrix of T_W on e_0..e_20 ----
def galerkin(W,K=20):
    P=3**W; um=ustar%(3**(W+1))
    c=np.arange(P,dtype=np.int64)
    d=(c*um)%(3**(W+1))//3**W; p=(2-d)%3
    A=np.zeros((K+1,K+1),complex)
    kk=np.arange(K+1)
    S=np.array([np.sum(np.exp(2j*np.pi*h*np.arange(3)/3)) for h in kk])
    for h in kk:
        vec=np.exp(2j*np.pi*h*c/3**(W+1))*0.5*(S[h]-np.exp(2j*np.pi*h*p/3))
        F=np.fft.fft(vec)/P
        A[:,h]=F[:K+1]
    return A
Alist=[galerkin(W) for W in [10,11,12]]
A=np.mean(Alist,axis=0)
print("Galerkin checks: A[m,3m] (shift) =", [round(np.real(A[m,3*m]),4) for m in range(1,7)])
ev=np.linalg.eigvals(A); ev=ev[np.argsort(-np.abs(ev))]
print("eig |.| top6:", [round(abs(e),4) for e in ev[:6]])
# per-level poison distribution (invariant-measure face)
for W in [10,12]:
    um=ustar%(3**(W+1)); c=np.arange(3**W,dtype=np.int64)
    d=(c*um)%(3**(W+1))//3**W; p=(2-d)%3
    print(f"W={W} poison freq over all classes:", [round(float(np.mean(p==t)),4) for t in range(3)])
print("total %.1fs"%(time.time()-t0))
