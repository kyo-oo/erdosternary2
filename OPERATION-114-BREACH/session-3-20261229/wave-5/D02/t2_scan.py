"""Task 2: D(n) for all n in [1, 10^8] by repeated addition of u* (mod 3^120, with a mod-3^20 fast path),
checkpointed in chunks.  Usage: python3 -I t2_scan.py <chunk_index>   (chunk = 10^7 numbers)
Writes  t2_chunk_XX.txt  (champions found in the chunk that beat the running best, histogram, list of n with D>=30)
and appends a summary line to t2_summary.txt.  t2_state.txt holds the running best (D, n)."""
import sys, time, pickle
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-5/D02')
from common import *
DIR = '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-5/D02/'
CHUNK = 10 ** 7
NMAX = 10 ** 8
U = ustar_mod(120)
M = 3 ** 120
M20 = 3 ** 20
M10 = 3 ** 10
U20 = U % M20
TAB = bytearray(3 ** 10)
for x in range(3 ** 10):
    y, i = x, 0
    while i < 10 and y % 3 != 2:
        y //= 3
        i += 1
    TAB[x] = i

def run(ci):
    n0 = ci * CHUNK + 1
    n1 = min(NMAX, (ci + 1) * CHUNK)
    lo = ((n0 - 1) * U20) % M20   # value for n0-1; the loop adds u* first, so lo is n*u* when n is processed
    tab = TAB; u20 = U20; m20 = M20; m10 = M10
    hist = [0] * 121
    big = []          # n with D >= 30
    t0 = time.time()
    for n in range(n0, n1 + 1):
        lo += u20
        if lo >= m20:
            lo -= m20
        d = tab[lo % m10]
        if d == 10:
            y = lo // m10
            for i in range(10, 20):
                if y % 3 == 2:
                    d = i
                    break
                y //= 3
            else:
                x = (n * U) % M
                y = x // m20
                d = 20
                while d < 120 and y % 3 != 2:
                    y //= 3
                    d += 1
                if d >= 30:
                    big.append((n, d))
        hist[d] += 1
    # champions inside the chunk (record = strictly larger D than all smaller n); running best applied by caller
    return dict(ci=ci, n0=n0, n1=n1, hist=hist, big=big, secs=time.time() - t0)

if __name__ == '__main__':
    ci = int(sys.argv[1])
    r = run(ci)
    with open(DIR + 't2_chunk_%02d.pkl' % ci, 'wb') as f:
        pickle.dump(r, f)
    tot = sum(r['hist'])
    print('chunk %d  n in [%d, %d]  count=%d  secs=%.1f  #D>=30=%d  maxD=%d' % (
        ci, r['n0'], r['n1'], tot, r['secs'], len(r['big']), max(i for i, h in enumerate(r['hist']) if h)))
