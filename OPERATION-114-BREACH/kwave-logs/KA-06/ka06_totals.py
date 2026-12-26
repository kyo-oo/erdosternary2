# KA-06 totals, extended 4^k chains, triple-shift spot receipts, family laws.
import sys, json
sys.path.insert(0, '/home/z/breach-reports/K-work/KA-06')
import ka06_lib as L
from ka06_lib import quiet, feps, span, is_pow2

LOG = open('/home/z/breach-reports/K-work/KA-06/ka06_totals.log', 'w')
def P(*a):
    s = ' '.join(str(x) for x in a)
    print(s); LOG.write(s + '\n'); LOG.flush()

R = json.load(open('/home/z/breach-reports/K-work/KA-06/ka06_results.json'))
tot_col = 0; tot_members = 0; ncls = 0
pow2_col = []
for k, v in R.items():
    ncls += 1
    tot_col += len(v['col'])
    tot_members += v['members']
P(f"member (core,class) combos: {ncls}")
P(f"total single-shift collision members (j<=M-1) over all cores/classes: {tot_col}")
P(f"total members in tables [1,M+3]: {tot_members}")

# family laws from the run
P("\n=== FAMILY LAWS (machine, t<=24) ===")
P("ALL-ONES r_t=(3^t-1)/2, t=2..24:")
inF0 = [t for t in range(2, 25) if f"{(3**t-1)//2}|0" in R]
inF1 = [t for t in range(2, 25) if f"{(3**t-1)//2}|1" in R]
P(f"  r_t in F0 exactly for t in {inF0}  (ALL ODD)")
P(f"  r_t in F1 for all t in {inF1}  (all t=2..24, Theorem D)")
colf1 = {t: R[f"{(3**t-1)//2}|1"]['col'] for t in inF1}
P(f"  Col_F1(r_t) = {{t}} for every t: {all(v == [t] for t, v in colf1.items())}")
colf0 = {t: R[f"{(3**t-1)//2}|0"]['col'] for t in inF0}
P(f"  Col_F0(r_t) = empty for every odd t: {all(v == [] for v in colf0.values())}")
P("  doubling identity receipts: r_t*(3^t+1)=r_2t and member j=t is exactly r_2t:")
for t in (2, 3, 4, 5, 8, 12, 24):
    c = (3**t - 1) // 2
    n = c * (3**t + 1)
    P(f"    r_{t}*(3^{t}+1) = {n} = r_{{{2*t}}}: {n == (3**(2*t)-1)//2}, in F1: {quiet(4*n*n*n)}")

P("ONE-PLUS p_t=3^t+1, t=1..24:")
inF0p = [t for t in range(1, 25) if f"{3**t+1}|0" in R]
inF1p = [t for t in range(1, 25) if f"{3**t+1}|1" in R]
P(f"  p_t in F0 exactly for t in {inF0p}  (all t>=2)")
P(f"  p_t in F1 exactly for t in {inF1p}  (t=1 and all t>=3; t=2 fails)")
P(f"  Col sizes F0: " + str({t: len(R[f'{3**t+1}|0']['col']) for t in inF0p}))
P(f"  Col sizes F1: " + str({t: len(R[f'{3**t+1}|1']['col']) for t in inF1p}))

# extended 4^k chain (multi-shift all-j=1, the only possible power-of-2 multi-shifts)
P("\n=== EXTENDED 4^k CHAINS (k<=40) — multi-shift j=1 chains from 2-power cores ===")
for c in (1, 4):
    for eps in (0, 1):
        ks = [k for k in range(0, 41) if quiet(feps(c * 4**k, eps))]
        P(f"c={c} F{eps}: c*4^k in F{eps} for k in {ks}")

# triple-shift spot receipts (iterated structure at depth 3)
P("\n=== TRIPLE-SHIFT SPOT RECEIPTS ===")
chains = [
    (1, 1, [(1, 'F1')]),        # 1 -> 4 (collision) -> ...
    (4, 1, [(2, 'F1'), (4, 'F1')]),   # 4 -> 40 -> 3280 (doubling chain)
    (13, 1, [(3, 'F1'), (6, 'F1')]),  # 13 -> 364 -> 265720
]
for c, eps, shifts in chains:
    n = c
    seq = [c]
    for (j, _) in shifts:
        n = n * (3**j + 1)
        seq.append(n)
    last = seq[-1]
    P(f"chain {seq}: final in F{eps}: {quiet(feps(last, eps))}; pow2: {is_pow2(last)}")
# and a 3-deep clean chain from a nonquiet core: 562 -> j=19 -> j=3*19+18+1=76 -> j=3*76+75+1=304
n = 562
n = n * (3**19 + 1); m1 = span(n**3)
n2 = n * (3**76 + 1); m2 = span(n2**3)     # expect m1 = 75, m2 = 3*76+75 = 303
n3 = n2 * (3**304 + 1)
P(f"562 ->(j=19) span(c1^3)={m1} ->(j=76, clean: 3*19+18+1=76) span(c2^3)={m2} (expect 303) "
  f"->(j=304=3*76+75+1) member: {quiet(n3**3)}")
LOG.close()
