import sys; sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I05")
import i05_lib as L
N=40; M=3**N
bad=0
for K in (30, 57, 84, 111, 138, 1000, 177165):
    for (s,a,j) in L.admissible(K):
        c=L.core(a,j,N)
        phys=(pow(4,K,3**(N+s+1))-4**a)//3**(s+1)%M
        p=L.pi(c,a,s,N)
        if p!=phys:
            bad+=1; print(K,s,"pi mismatch, v3(diff)=",L.v3((p-phys)%M))
print("bad",bad)
