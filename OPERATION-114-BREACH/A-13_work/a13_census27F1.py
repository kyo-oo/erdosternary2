# a13_census27F1.py — F1 census to 3^27 (second-primitive hunt after the L1 kill).
import sys, time
sys.path.insert(0, "/home/z/breach-reports/A-13_work")
from a13_lib import quiet, tri
from array import array

TMAX = 27
t0 = time.time()
T = array('q', [1])
F = 4
for t in range(1, TMAX):
    p3 = 3**t
    newT = array('q')
    ap = newT.append
    for r in T:
        v = F*r*r*r
        if (v // p3) % 3 <= 1:
            ap(r); ap(r+p3); ap(r+2*p3)
    T = newT
    print(f"  |T_{t+1}| = {len(T)}  ({time.time()-t0:.0f}s)", flush=True)
assert len(T) == 3*2**(TMAX-2)
print(f"|T_27| = {len(T)} = 3*2^25 OK")
p3 = 3**TMAX
cores = []
for u in T:
    w = (F*u*u*u) // p3
    while w:
        if w % 3 == 2:
            break
        w //= 3
    else:
        cores.append(u)
print(f"F1 unit cores < 3^{TMAX} = {3**TMAX}: {len(cores)}")
nq = [u for u in cores if not quiet(u)]
print(f"NON-QUIET F1 cores (L1 falsifiers) < 3^{TMAX}: {nq}")
for u in nq:
    print(f"   {u} = {tri(u)}_3")
tot = 0
for u in cores:
    v = u
    while v < p3:
        tot += 1
        v *= 3
print(f"F1 members < 3^{TMAX}: {tot}; total time {time.time()-t0:.0f}s")
