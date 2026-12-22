PREC=46; M=3**PREC
def inv(a,m): return pow(a,-1,m)
def term3(k,sign):
    v=0;k2=k
    while k2%3==0:k2//=3;v+=1
    return sign*pow(3,k-v,M)*inv(k2,M)%M
L4=0;k=1
while k<PREC+5: L4=(L4+term3(k,1 if k%2==1 else -1))%M;k+=1
ustar=L4//3
alpha=inv(ustar%3**40,3**40)  # u*^-1, K15 face

def simulate(x,w):  # transducer sim, carry tracked mod 3^(2w)
    P=2*w; Mp=3**P; c=0
    for i in range(w):
        d=(x//(3**i))%3
        o=(c+d*alpha)%3
        c=((c+d*alpha-o)*inv(3,Mp))%Mp if False else ((c+d*alpha-o)//3)%Mp
    return c
import random
ok=True
for _ in range(200):
    w=random.choice([4,5,6]); x=random.randrange(3**w)
    M2=3**(2*w); h=(alpha*x)%M2//3**w
    if simulate(x,w)%3**w!=h: ok=False;print("MISMATCH",w,x)
print("sim check:",ok)

# union residue index: |{c_w(x) mod 3^W : w<=12, x<3^w}|
for W in range(1,9):
    res=set()
    for w in range(1,13):
        M2=3**(2*w);Mw=3**w
        if w>=W:
            for x in range(Mw): res.add(((alpha*x)%M2//Mw)%3**W)
        else: # residues of lower-width carries mod 3^W: need carries as full 3-adics mod 3^W -> use higher precision: c_w(x) mod 3^W via (alpha*x mod 3^(w+W) - y)/3^w
            P=w+W;MP=3**P
            for x in range(3**w):
                r=(alpha*x)%MP; y=r%3**w
                res.add(((r-y)//3**w)%3**W)
    print("W=",W,"union index:",len(res),"== 3^W:",len(res)==3**W)

# quality-2 approximants at w=6 (K15 face alpha=u*inv): pairs with same high half
w=6;M2=3**(2*w);Mw=3**w
from collections import defaultdict
g=defaultdict(list)
for x in range(Mw): g[(alpha*x)%M2//Mw].append(x)
coll=[(h,xs) for h,xs in g.items() if len(xs)>1]
print("w=6: classes:",len(g),"colliding classes:",len(coll),"max class:",max(len(v) for v in g.values()))
# explicit approximant: x,x' same h -> D=x-x', E=y-y' with alpha*D-E=0 mod 3^12
h,xs=sorted(coll,key=lambda t:-len(t[1]))[0]
D=xs[1]-xs[0]; y1=(alpha*xs[0])%Mw; y2=(alpha*xs[1])%Mw; E=y2-y1
print("sample: h=",h,"xs=",xs[:4],"D=",D,"E=",E,"check v3(alpha*D-E):", (alpha*D-E)%M2==0)
