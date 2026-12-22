PREC = 46; M = 3**PREC
def inv(a,m): return pow(a,-1,m)
def term3(k, sign):
    v=0; k2=k
    while k2%3==0: k2//=3; v+=1
    return sign*pow(3,k-v,M)*inv(k2,M)%M
L4=0; k=1
while k < PREC+5:
    L4=(L4+term3(k,1 if k%2==1 else -1))%M; k+=1
ustar = L4//3
assert ustar % 3**20 == 235352482, ustar % 3**20
def digs(x,n):
    d=[]
    for _ in range(n): d.append(x%3); x//=3
    return d
assert ''.join(map(str,digs(ustar,20)))=='12102201021210112100'
print("ustar OK; digits[0:20] match DOSSIER; mod 3^20 =", ustar%3**20)

def img_full(alpha, w):
    M2=3**(2*w); Mw=3**w; s=set()
    for x in range(Mw): s.add((alpha*x)%M2//Mw)
    return len(s)
def img_clean(alpha, w):
    M2=3**(2*w); Mw=3**w; s=set()
    for mask in range(1<<w):
        x=0
        for i in range(w):
            if (mask>>i)&1: x+=3**i
        s.add((alpha*x)%M2//Mw)
    return len(s)

for face,alpha in [("u*",ustar),("u*inv",inv(ustar%3**40,3**40))]:
    full=[img_full(alpha%3**(2*w),w) for w in range(1,10)]
    cl=[img_clean(alpha%3**(2*w),w) for w in range(1,13)]
    print(face,"full-alphabet residue image w=1..9:",full,"== 3^w:", full==[3**w for w in range(1,10)])
    print(face,"clean frontier residue image w=1..12:",cl,"== 2^w:", cl==[2**w for w in range(1,13)])

al = inv(ustar%3**40,3**40)%3**24
def c_w(alpha,x,w,P):
    M2=3**(w+P); r=(alpha*x)%M2; y=r%3**w
    return ((r-y)//3**w)%3**P
c0 = 0; c1 = c_w(al,1,2,12)
def v3(x):
    if x==0: return 99
    v=0
    while x%3==0: x//=3; v+=1
    return v
v = v3((c1-c0)%3**12); print("c2(1) mod 3^12 =",c1,"digits:",digs(c1,6),"v3(c1-c0)=",v)
print("suffix demo: digit '0' (first digit of -c0*u*=0): output from c2(0)=0:", (c0+0*al)%3, "; from c2(1):", (c1+0*al)%3)
ct = (-inv(ustar%3**20,3**20))%3**20
print("trap demo: c=-u*inv (corrector -c*u* = 1, CLEAN): read '1':", (ct+1*al)%3, "; from c+1:", (ct+1+al)%3)
