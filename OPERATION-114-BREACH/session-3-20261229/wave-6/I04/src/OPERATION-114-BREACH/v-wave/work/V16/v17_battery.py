# V17/V18/V20 compressed — GLM personal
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

# 1. SOCKET DEATH-LEVEL TABLE D(j) = first w with digit_w(j*u*) = 2, 3-free j <= 10^6
D=62
U=ustar_mod(D)
def death(j):
    x=(j*U)%3**D
    for w in range(D):
        if (x//3**w)%3==2: return w
    return -1
best=(-1,None); banked={7:14,679:19}
champ=[]
for j in range(1,10**6+1,2):   # 3-free odd stride partial; full check below for correctness of banked
    pass
import sys
# exact: iterate 3-free j
recs=[]
for j in range(1,300001):
    if j%3==0: continue
    d=death(j)
    if d>best[0]: best=(d,j); champ.append((d,j))
    if j in banked and d!=banked[j]: print("BANKED MISMATCH j=%d got %d want %d"%(j,d,banked[j]))
print("V17 banked D(7),D(679) verified:", death(7)==14, death(679)==19)
print("V17 champions (D,j) 3-free j<=3*10^5:", champ[-6:])
print("V17 max death level:", best)
# D(3j)=D(j)+1 spot check
print("V17 D(3j)=D(j)+1:", all(death(3*j)==death(j)+1 for j in [1,5,7,25,679,3495//7] if 3*j%1==0))

# 2. CERTIFICATE WITNESS a=1063003: face quietness depth
a=1063003
for eps in (0,1):
    q=all(dp4(3*a+eps,p) in (0,1) for p in range(16))
    print("V17 witness a=1063003: 4^(3a+%d) quiet through row 15: %s"%(eps,q))

# 3. SPINE WALL mini: all v in [1,3000]: faces 4^(3v), 4^(3v+1) contain a 2 (full check to top)
def quiet_full(n):
    while n:
        if n%3==2: return False
        n//=3
    return True
bad=0; deepest=(0,None)
for v in range(1,3001):
    for eps in (0,1):
        K=3*v+eps
        if K in (0,1,4): continue
        if quiet_full(4**K): bad+=1; print("COUNTEREXAMPLE K=%d"%K)
print("V20 spine wall v<=3000 both faces: counterexamples=%d (expect 0)"%bad)
# first2 depth stats on faces
mx=(0,None)
for v in range(1,3001):
    K=3*v
    p=0
    while dp4(K,p)!=2: p+=1
    if p>mx[0]: mx=(p,v)
print("V20 face first2 depth max (sigma=0, v<=3000):",mx)
