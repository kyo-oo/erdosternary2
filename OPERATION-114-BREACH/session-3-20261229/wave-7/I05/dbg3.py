import sys; sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I05")
import i05_lib as L
N=40; M=3**N; u=L.U(N)
fails=0
for j in (1,2,4,5):
    K=30+3**37*j; e=L.admissible(K)
    for i in range(3):
        for k in range(i+1,3):
            s,a,jj=e[i]; s2,a2,j2=e[k]; g=s2-s; r=jj%3**g
            cs=L.core(a,jj,N)
            ok = cs % 3**g == pow(4,a,M)*r%M*u%3**g
            ok2 = (jj-r)%3**g==0
            if not ok or not ok2: fails+=1; print("j",j,"pair",(s,s2),"ARii",ok,"trivial?",ok2, "g",g)
print("fails",fails)
