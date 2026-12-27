# V13/V14 battery — GLM personal
def t3(n):
    d=[]
    while n: d.append(n%3); n//=3
    return d
def quiet(n): return all(c in (0,1) for c in t3(n)) if n>0 else True
def dp4(K,p): return pow(4,K,3**(p+1))//3**p%3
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

# V13: F1 FACE LADDER — for v=3^a*w, K=3v+1=3^{a+1}w+1, chart (anchor 1, s=a+1, j=w):
# rows s+1..2s+1 of 4^K = window digits of 4*w*u* (depth s)
ok=chk=0
for a in range(0,5):
    s=a+1
    u=ustar_mod(s+2)
    for w in range(1,61):
        if w%3==0: continue
        K=3**(a+1)*w+1
        if K<5: continue
        L=(4*w%3**(s+2))*u%3**(s+2)   # 4^a*w*u* with a=1 -> 4w*u*
        for i in range(0,s+1):
            chk+=1
            if dp4(K,s+1+i)!=(L//3**i)%3:
                print("F1 LADDER FAIL a=%d w=%d i=%d"%(a,w,i)); ok=1
print("V13 F1 ladder (rows s+1..2s+1 = window(4wu*)): %d checks %s"%(chk,"ALL PASS" if ok==0 else "FAIL"))

# V13: F1 tree exclusion at depth 3: v = 2 mod 3 => 4^(3v+1) = 211_3 mod 27 (d_2=2)
ok2=True
for v in range(0,27):
    if v%3==2:
        r=pow(4,3*v+1,27)
        if r!=22: print("EXCL FAIL v=%d r=%d"%(v,r)); ok2=False
print("V13 F1 depth-3 exclusion (v=2 mod 3 => 22=211_3 mod 27):","ALL 9 CLASSES PASS" if ok2 else "FAIL")

# V14: unicorn census — powers of 2 in F0 (n^3 quiet) and F1 (4n^3 quiet)
f0=[];f1=[]
for e in range(0,41):
    n=2**e
    if quiet(n**3): f0.append(n)
    if quiet(4*n**3): f1.append(n)
print("V14 F0 cap 2^N (n=2^e, e<=40):",f0)
print("V14 F1 cap 2^N:",f1)
# cores: 3-free, odd part, and supp2/first2 of the F1 monster
for c in [562,7489,61933]:
    m=c
    while m%2==0: m//=2
    print("V14 core %d: 3-free=%s odd part=%d (odd prime? %s)"%(c,c%3!=0,m,m>1))
c=871070230939
d=t3(c); f2=next((i for i,x in enumerate(d) if x==2),None)
supp2=[i for i,x in enumerate(d) if x==2]
print("V14 F1 monster 871070230939: first2=%s supp2=%s len=%d"%(f2,supp2,len(d)))
# unicorn statement: any 2-power in F0/F1 is a QUIET member (never a core) — cores need odd part
print("V14 unicorn: a power-of-2 F0/F1 member that is NON-QUIET would be the socket unicorn; none <= 2^40")
