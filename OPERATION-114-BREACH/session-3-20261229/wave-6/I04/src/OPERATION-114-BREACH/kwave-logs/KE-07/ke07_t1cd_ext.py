# ke07_t1cd_ext.py — formal logged extension of TASK 1(c): face wall to m <= 100,000
# (charter asks m <= 20,000 wall + m <= 30,000 deepest-kill search; KE-07 pushes the
# wall to 100,000 both faces as new evidence). Also logs the kill-column records.
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KE-07")
from ke07_lib import log_open, face_kill

out, LOGF = log_open("/home/z/breach-reports/K-work/KE-07/ke07_t1cd_ext.log")
out("=== TASK 1(c) EXTENSION: face wall 4^(3m+sigma) non-quiet, m = 0..100000 ===")
best = (None, None, -1)
recs = []
nq = 0
for sigma in (0, 1):
    for m in range(0, 100001):
        q, kind = face_kill(3 * m + sigma, cap=64)
        if kind == "QUIET":
            nq += 1
            out(f"  QUIET FACE FOUND: m={m} sigma={sigma}")
        elif q > best[2]:
            best = (m, sigma, q)
        if q is not None and q > 27:
            recs.append((m, sigma, q))
out(f"quiet face points (m <= 100000, both faces): {nq} (expect 0 outside m in {{0,1}} "
    f"sigma=1 / m=0 sigma=0; those three are below the wall's m>=5 range and were "
    f"verified in ke07_t1cd)")
wall_viol = [ (m,sg) for sg in (0,1) for m in range(5,100001) if face_kill(3*m+sg, cap=64)[1] == "QUIET" ]
out(f"wall verdict for 5 <= m <= 100000, both faces: "
    f"{'STANDS: 0 quiet faces in the wall domain (the 3 quiet points above all have m<5)' if not wall_viol else 'VIOLATIONS: ' + str(wall_viol)}")
out(f"deepest kill column over m <= 100000: q = {best[2]} at m = {best[0]}, sigma = {best[1]}")
out(f"all faces with kill column > 27: {recs}")
LOGF.close()
