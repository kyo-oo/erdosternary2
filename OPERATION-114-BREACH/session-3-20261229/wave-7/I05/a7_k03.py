import sys, math; sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I05")
import i05_lib as L
out=open(L.pad("a7_k03.out"),"w")
def P(*a):
    s=" ".join(str(x) for x in a); out.write(s+"\n"); out.flush(); print(s)
P("== A7. K03 grid on rider -1/2: Delta_W = det[F_i(c_w)], F_i(x)=(2i-1)! * sum_{k<=2i-1}(3x)^k/k!, c_w=(3^w-1)/2 ==")
for W in (4,6,8,10):
    Q=[(3**w-1)//2 for w in range(1,W+1)]
    V=L.bareiss([[q**i for q in Q] for i in range(W)])
    fact=[1]*(2*W+2)
    for k in range(1,len(fact)): fact[k]=fact[k-1]*k
    mat=[]
    for i in range(1,W+1):
        Ti=2*i-1; f=fact[Ti]; row=[]
        for q in Q:
            s=sum((f//fact[k])*3**k*q**k for k in range(Ti+1)); row.append(s)
        mat.append(row)
    D=L.bareiss(mat); vD=L.v3(D); szD=L.log3(D)
    fac3=sum(L.v3(fact[2*i-1]) for i in range(1,W+1))
    P(f"W={W:2d}: v3(V)={L.v3(V):3d} ((W^3-W)/6={(W**3-W)//6}) v3(D)={vD:3d} log3|D|={szD:7.1f} balance={vD-szD:7.1f} ({(vD-szD)/W**3:+.3f} W^3) | rational rebate v3(D)-sum v3((2i-1)!)={vD-fac3}")
out.close()
