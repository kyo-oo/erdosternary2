#!/usr/bin/env python3
# KG-07 — adversarial acceptance audit: independent spot re-verification of the corpus's
# most-synthesis-quoted numbers. Exact big-int; two methods for quietness where cheap.
import sys
from sympy import isprime

def dig(X):           # little-endian ternary digit list
    d=[]
    while X: d.append(X%3); X//=3
    return d
def quiet(X):
    return all(t<=1 for t in dig(X))
def d_(p,X): return (X//3**p)%3
def first2(X):
    d=dig(X)
    for i,t in enumerate(d):
        if t==2: return i
    return None
def span(X):
    d=dig(X); return len(d)
def supp2(X): return [i for i,t in enumerate(dig(X)) if t==2]

OK=[];BAD=[]
def chk(name,cond,extra=""):
    (OK if cond else BAD).append(name+(" :: "+extra if extra else ""))
    print(("PASS " if cond else "FAIL ")+name+(" :: "+extra if extra else ""))

# 1. Thresholds on the four non-quiet cores + boundary receipts
cores=[(562,18,19,54),(7489,25,26,75),(61933,31,32,93)]
for c,M,T,col in cores:
    chk(f"span({c}^3)={M}", span(c**3)==M, f"got {span(c**3)}")
    chk(f"({c}*(3^{T}+1))^3 quiet", quiet((c*(3**T+1))**3))
    # j=T-1 dirty with single 2 at 3M
    X=(c*(3**(T-1)+1))**3
    chk(f"{c}@j=T-1: supp2={{3M}}", supp2(X)==[3*M], f"got {supp2(X)[:8]}{'...' if len(supp2(X))>8 else ''} n2={len(supp2(X))}")
n=871070230939
q=4*n**3
chk("falsifier face span=77", span(q)==77, f"got {span(q)}")
chk("falsifier face quiet", quiet(q))
chk("falsifier first2=5", first2(n)==5)
chk("falsifier mod9=4", n%9==4)
chk("falsifier supp2", supp2(n)==[5,6,9,10,19,21], str(supp2(n)))
chk("falsifier factorization", n==254731*3419569 and isprime(254731) and isprime(3419569))
X=4*(n*(3**77+1))**3
chk("falsifier@j=77: supp2={231}", supp2(X)==[231], f"n2={len(supp2(X))}")
chk("falsifier@j=78 clean", quiet(4*(n*(3**78+1))**3))
for j in range(1,78):
    if quiet(4*(n*(3**j+1))**3): BAD.append(f"falsifier clean at j={j}"); print(f"FAIL falsifier clean at j={j}")
print("PASS falsifier dirty j=1..77 (no early clean)" )

# 2. Descendant identities + census core correction
chk("653190945016 = 562*(3^19+1)", 562*(3**19+1)==653190945016)
chk("1959572833924 = 562*(3^20+1)", 562*(3**20+1)==1959572833924)
chk("653190945016 in F0 (cube quiet)", quiet(653190945016**3))
chk("653190945016 non-quiet", not quiet(653190945016))
chk("562^3 quiet", quiet(562**3)); chk("7489^3 quiet", quiet(7489**3)); chk("61933^3 quiet", quiet(61933**3))
chk("562 non-quiet", not quiet(562))

# 3. Ladder + kills
for m,S in [(12,"1011120101000101"),(13,"11200021111001111"),(5,"1101221"),(6,"12121201"),(7,"211110211")]:
    s="".join(str(t) for t in reversed(dig(4**m)))
    chk(f"4^{m} string", s==S, s)
chk("4^12 2s at {10}", supp2(4**12)==[10]); chk("4^13 2s at {10,14}", supp2(4**13)==[10,14])
lq=[m for m in range(0,1001) if quiet(4**m)]
chk("4^m quiet iff m in {0,1,4} (m<=1000)", lq==[0,1,4], str(lq))
# first2(4^m) max for m<=260 = 15 at m=166 (KA-09)
recs=[(first2(4**m),m) for m in range(0,261) if first2(4**m) is not None]
mx=max(recs); chk("first2(4^m) max=15 at m=166 (m<=260)", mx==(15,166), str(mx))

# 4. Tree law |S1_t|=3*2^(t-2) brute (t<=12)
for t in range(2,13):
    S={r for r in range(0,3**t) if r%3 and quiet(4*r**3 % 3**t) and all(x<=1 for x in dig(r)) is None or True}
# simpler: recount properly
def S1count(t):
    cnt=0
    for r in range(0,3**t):
        if r%3==0: continue
        X=4*r**3
        if all((X//3**p)%3<=1 for p in range(t)): cnt+=1
    return cnt
bad=[t for t in range(2,13) if S1count(t)!=3*2**(t-2)]
chk("|S1_t|=3*2^(t-2) t=2..12", not bad, str(bad))

# 5. Kill records (KE-03/KD-01/KE-07)
def D(sig,m):
    K=3*m+sig; p=0
    while d_(p,4**K)!=2: p+=1
    return p
for (sig,m,v) in [(0,4243,27),(1,11316,23),(0,189,21),(1,1918,19),(1,26523,28),(1,41661,36),(0,53539,32),(0,15541,27),(1,17590,23)]:
    chk(f"D_{sig}({m})={v}", D(sig,m)==v, f"got {D(sig,m)}")
# max over m<=20000 == 27 (both faces)
mx0=max((D(0,m),m) for m in range(5,20001))
mx1=max((D(1,m),m) for m in range(5,20001))
chk("max D_0 = 27 over m<=20000", mx0[0]==27, str(mx0))
chk("max D_1 = 23 over m<=20000", mx1[0]==23, str(mx1))

# 6. pow2 membership scan
F1p=[w for w in range(0,65) if quiet(4*(2**w)**3)]
F0p=[w for w in range(0,65) if quiet((2**w)**3)]
chk("F1 cap pow2 = {1,4} (w<=64; n=2^w)", F1p==[0,2], str(F1p)+" -> n in {1,4}")
chk("F0 cap pow2 = {1} (w<=64; n=2^w)", F0p==[0], str(F0p)+" -> n=1")

# 7. F0 census 3^13 = 165 members (KC-06)
cnt=0
for nn in range(1,3**13):
    if quiet(nn**3): cnt+=1
chk("F0 members < 3^13 = 165", cnt==165, str(cnt))

# 8. quiet units |R_P| = 2^(P-1) brute P<=8 (mask enumeration)
for P in range(2,9):
    c=0
    for X in range(0,3**P):
        if X%3==1 and quiet(X): c+=1
    if c!=2**(P-1): BAD.append(f"|R_{P}|: {c}"); print(f"FAIL |R_{P}|={c}")
print("PASS |R_P|=2^(P-1) P=2..8")

# 9. F1 two-shift spot: core 562 box j1<=j2<=M+2 all non-members
c=562; M=18; hits=0; pairs=0
for j1 in range(1,M+3):
    for j2 in range(j1,M+3):
        pairs+=1
        if quiet((c*(3**j1+1)*(3**j2+1))**3): hits+=1
chk("562 two-shift box: 0 members", hits==0, f"{hits}/{pairs}")

# 10. Theorem 1 & mod-8 & odd2 receipts
chk("4^(3m+2)%9=7 m=0..500", all((4**(3*m+2))%9==7 for m in range(501)))
chk("odd2 mod9", all((2**(2*u+1))%9 in (2,5,8) for u in range(2000)))
chk("3^j+1 pow2 iff j in {0,1} (j<=60)", all(((3**j+1)&(3**j))==0 for j in [0,1]) and all(((3**j+1)&(3**j))!=0 for j in range(2,61)))

print()
print(f"TOTAL: PASS={len(OK)} FAIL={len(BAD)}")
if BAD:
    print("FAILURES:"); [print(" -",b) for b in BAD]
sys.exit(1 if BAD else 0)
