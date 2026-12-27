# V16/V17/V18/V20 compressed battery — GLM personal (S1 main assault)
def v3(k):
    v=0
    while k%3==0: v+=1; k//=3
    return v
def ustar_mod(D):
    total=0
    for k in range(1,2*D+6):
        val=k-1-v3(k)
        if val>=D: continue
        kp=k//3**v3(k)
        term=pow(3,val,3**D)*pow(kp,-1,3**D)%3**D
        total=(total+(-term if k%2==0 else term))%3**D
    return total
def dp4(K,p): return pow(4,K,3**(p+1))//3**p%3

# 1. TREE LAWS: |R_P| (4^E quiet through row P-1... test both conventions) and face trees
for P in range(1,15):
    M=3**P
    treeR=set()
    for E in range(M):
        if all(dp4(E,p) in (0,1) for p in range(P)): treeR.add(E)
    f0=set(); f1=set()
    for v in range(M):
        if all(dp4(3*v,p) in (0,1) for p in range(P)): f0.add(v)
        if all(dp4(3*v+1,p) in (0,1) for p in range(P)): f1.add(v)
    # split of treeR over r mod 3
    sp=[sum(1 for E in treeR if E%3==r) for r in range(3)]
    print("P=%2d: |R|=%5d (2^(P-1)=%5d) |F0|=%5d (3*2^(P-2)=%5d) |F1|=%5d split=%s"%(P,len(treeR),2**(P-1),len(f0),max(3*2**(P-2),0),len(f1),sp))
