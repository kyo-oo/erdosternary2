"""A05 part 2 sweep: s=1..4, all admissible a, j=1..JMAX.  For each case: linear hits (digit i of c = 2),
physical digits via oracle (truth) and via truncated exponential r=12 (prediction).  Cancelled hit = hit & physical != 2.
Records the longest run of consecutive cancelled hits (rows >= s+1)."""
import sys, json
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-4/A05')
from lib import *

JMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
MAXROW = int(sys.argv[2]) if len(sys.argv) > 2 else 60
out = []
tot_rows = 0; tot_mism_r12 = 0; tot_mism_full = 0; r12_rows = 0
for s in range(1, 5):
    n = s + 1
    adm = [a for a in range(3 ** s) if 4 ** a < 3 ** n]
    rfull = rows_needed(s, MAXROW)
    v13 = 12 * n - v3(13 * 12 * 11 * 10 * 9 * 8 * 7 * 6 * 5 * 4 * 3 * 2)
    for a in adm:
        rec = []  # (runlen, start, j)
        ncases = 0; nhits = 0; ncancel = 0; mism_r12 = 0; mism_full = 0; rows_r12 = 0
        run_hist = {}
        for j in range(1, JMAX + 1):
            c = c_mod(a, j, MAXROW + 1)
            L = digits_low(c, MAXROW + 1)
            OR = oracle_rows(a, s, j, MAXROW + 1)
            HF = H_rows(a, s, c, MAXROW + 1, rfull)
            H12 = H_rows(a, s, c, MAXROW + 1, 12)
            for i in range(n, MAXROW + 1):
                if HF[i] != OR[i]:
                    mism_full += 1
                if i < v13:
                    rows_r12 += 1
                    if H12[i] != OR[i]:
                        mism_r12 += 1
            flags = [(L[i] == 2 and OR[i] != 2) for i in range(n, MAXROW + 1)]
            nhits += sum(1 for i in range(n, MAXROW + 1) if L[i] == 2)
            ncancel += sum(flags)
            rl, rs = max_run(flags)
            if rl > 0:
                run_hist[rl] = run_hist.get(rl, 0) + 1
                rec.append((rl, rs + n, j))
            ncases += 1
        rec.sort(reverse=True)
        best = rec[0] if rec else (0, -1, -1)
        out.append(dict(s=s, a=a, ncases=ncases, rows=MAXROW + 1 - n, nhits=nhits, ncancel=ncancel,
                        mism_full=mism_full, r12_rows=rows_r12, mism_r12=mism_r12, rfull=rfull, v13=v13,
                        best=best, top=rec[:8], hist=run_hist))
        print(f"s={s} a={a} cases={ncases} hits={nhits} cancelled={ncancel} mism_full={mism_full} "
              f"r12: rows={rows_r12} mism={mism_r12} (v13={v13}, rfull={rfull}) | best run={best[0]} at row {best[1]} j={best[2]} | top={rec[:5]}",
              flush=True)
        tot_rows += ncases * (MAXROW + 1 - n); tot_mism_r12 += mism_r12; tot_mism_full += mism_full; r12_rows += rows_r12
print(f"TOTAL rows compared={tot_rows} full-order mismatches={tot_mism_full}; r=12 rows={r12_rows} mismatches={tot_mism_r12}")
json.dump(out, open('/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-4/A05/sweep_%d.json' % JMAX, 'w'))
