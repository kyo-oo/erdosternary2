"""Aggregate the 10 chunks: champions, n_t for t<=48, verification against the independent reference."""
import sys, pickle, random
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-5/D02')
from common import *
DIR = '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-5/D02/'
hist = [0] * 121
big = []
for ci in range(10):
    r = pickle.load(open(DIR + 't2_chunk_%02d.pkl' % ci, 'rb'))
    assert r['n0'] == ci * 10 ** 7 + 1 and r['n1'] == (ci + 1) * 10 ** 7
    for d, h in enumerate(r['hist']):
        hist[d] += h
    big += r['big']
assert sum(hist) == 10 ** 8
big.sort()
# champions: scan the D>=30 list in order; earlier champions come from t1 (n_t)
champs = [(1, 1), (3, 2), (4, 3), (7, 14), (21, 15), (63, 16), (189, 17), (567, 18), (679, 19), (2037, 20), (4111, 22), (5215, 27), (15645, 28), (46935, 29)]
best = 29
for n, d in big:
    if d > best:
        champs.append((n, d))
        best = d
# verification: every listed D>=30 recomputed with the independent reference ustar_ref (mod 3^60)
U = ustar_ref(60)
bad = [(n, d) for n, d in big if digits_low((n * U) % 3 ** 60, 60).index(2) != d]
# random sample of 3000 n in [1,1e8] via the chunk algorithm re-run on a tiny window vs direct
random.seed(114)
samp = [random.randint(1, 10 ** 8) for _ in range(3000)] + [random.randint(1, 10 ** 6) for _ in range(1000)]
sys.argv = ['x']
import importlib.util
spec = importlib.util.spec_from_file_location('t2_scan', DIR + 't2_scan.py')
mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
def D_direct(n):
    return digits_low((n * U) % 3 ** 60, 60).index(2)
def D_scan(n):   # replicate the chunk inner loop on a single n
    lo = ((n - 1) * mod.U20) % mod.M20
    lo += mod.U20
    if lo >= mod.M20: lo -= mod.M20
    d = mod.TAB[lo % mod.M10]
    if d == 10:
        y = lo // mod.M10
        for i in range(10, 20):
            if y % 3 == 2: d = i; break
            y //= 3
        else:
            y = ((n * mod.U) % mod.M) // mod.M20; d = 20
            while d < 120 and y % 3 != 2: y //= 3; d += 1
    return d
bad2 = [(n, D_scan(n), D_direct(n)) for n in samp if D_scan(n) != D_direct(n)]
# n_t from the scan: n_t = min n with D(n) >= t  (= champion structure)
nt = {}
for n, d in big:
    for t in range(30, d + 1):
        if t not in nt: nt[t] = n
with open(DIR + 't2_results.txt', 'w') as f:
    f.write('# D(n) for n in [1,1e8], mod 3^120. count=%d\n' % sum(hist))
    f.write('# histogram: t : #{n<=1e8 : D(n)=t}\n')
    for t, h in enumerate(hist):
        if h: f.write('%d %d\n' % (t, h))
    f.write('# champions (n, D(n)) with D>=30 found by scan (earlier ones in t1_nt.txt):\n')
    for n, d in champs[14:]: f.write('%d %d\n' % (n, d))
    f.write('# n_t for t=30..max from scan:\n')
    for t in sorted(nt): f.write('%d %d\n' % (t, nt[t]))
    f.write('# all n<=1e8 with D>=44:\n')
    for n, d in big:
        if d >= 44: f.write('%d %d\n' % (n, d))
    f.write('# verification: D>=30 list rechecked with ustar_ref(60): mismatches=%d of %d; random sample mismatches=%d of %d\n' % (len(bad), len(big), len(bad2), len(samp)))
    f.write('# #{D>=t} vs 1e8*(2/3)^t for t=1,5,10,20,30: %s\n' % ' '.join('%d:%d/%.1f' % (t, sum(hist[t:]), 1e8 * (2 / 3) ** t) for t in (1, 5, 10, 20, 30)))
print('max D =', max(i for i, h in enumerate(hist) if h), ' champions(D>=30):', champs[14:])
print('n_t t=30..max:', sorted(nt.items()))
print('verify mismatches:', len(bad), len(bad2), ' #D>=44:', [(n, d) for n, d in big if d >= 44])
print('#{D>=t}:', [(t, sum(hist[t:]), round(1e8 * (2 / 3) ** t)) for t in (1, 5, 10, 20, 30)])
