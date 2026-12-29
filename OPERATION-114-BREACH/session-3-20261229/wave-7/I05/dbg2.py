import sys, time; sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I05")
import i05_lib as L
t=time.time(); e=L.admissible(3**37+30); print("adm K0", time.time()-t, e)
t=time.time(); print(L.A_of(48), time.time()-t)
t=time.time()
n=0
for s3 in range(37,49):
    for a in range(L.A_of(s3)+1):
        for j in range(1,25):
            if j%3: K=a+3**s3*j; n+=len(L.admissible(K))
print("loop", time.time()-t, n)
