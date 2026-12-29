import sys, time; sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I05")
import i05_lib as L
exec(open(L.pad("a_h01_A5A6.py")).read().split("# ------------------------------------------------------------------ 6.")[0].split("P(\"== A5.")[0].replace('out = open(L.pad("a_h01_A5A6.out"), "w")','out = open(L.pad("a5b.out"), "w")'))
P("== A5b. certified true valuation of the chain object, n=4 (N=15) ==")
for K in (600, 800):
    t0=time.time(); D,_=chain_object_det(4,K); v=L.v3(D)
    P(f"n=4 N=15 K={K}: v3={v} (det=0? {D==0}) [{'TRUE' if v<K else 'not certified'}] log3|det|={L.log3(D):.1f} [{time.time()-t0:.0f}s]")
out.close()
