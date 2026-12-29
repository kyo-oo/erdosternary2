import sys, time; sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I05")
import i05_lib as L
def iwasawa_log(u, K):
    M = 3 ** K
    x = (u - 1) % M; vx = L.v3(x); xu = x // 3 ** vx; s = 0; t = 1
    while t * vx - L.v3(t) < K:
        tp = t // 3 ** L.v3(t)
        term = pow(3, t * vx - L.v3(t), M) * pow(xu, t, M) % M * pow(tp, -1, M) % M
        s = (s + (term if t % 2 else -term)) % M
        t += 1
    return s
for K in (20, 80):
    t0=time.time(); v=iwasawa_log((3**1-1)//2, K); print("log K",K,time.time()-t0, v, L.v3(v), flush=True)
