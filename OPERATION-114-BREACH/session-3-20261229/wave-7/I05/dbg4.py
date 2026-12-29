import sys, time; sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I05")
import i05_lib as L, math
def cols_of(n): return [(i,j) for i in range(n+1) for j in range(n+1-i)]
def k04_avatar(n, W):
    N=(n+1)*(n+2)//2; M=3**W; U=L.U(W)
    e=[pow(4,t,M) for t in range(1,N+1)]; l=[U*t%M for t in range(1,N+1)]
    mat=[[pow(e[v],i,M)*pow(l[v],j,M)%M for (i,j) in cols_of(n)] for v in range(N)]
    return L.bareiss(mat), N
for (n,W) in ((7,8),(7,20),(10,12),(14,20),(3,300),(7,400)):
    t=time.time(); D,N=k04_avatar(n,W); print(n,W,N,"v3",L.v3(D) if D else None,"det0",D==0,f"{time.time()-t:.1f}s",flush=True)
