"""Task 3: integer checks for the family list, and 3-adic double trees over the quiet tree."""
import sys, time
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-6/C01')
from c01lib import quiet, digs

def s3(n): return ''.join(str(d) for d in reversed(digs(n)))
print("integer K with 4^K quiet, K<=40:", [K for K in range(41) if quiet(4 ** K)])
for K in (0, 1, 4):
    Y = 4 ** K
    fams = {
        '4^(2K)': 4 ** (2 * K), '4^(3K)': 4 ** (3 * K), '4^(4K)': 4 ** (4 * K), '4^(K^2)': 4 ** (K * K),
        '2*4^K': 2 * Y, '4^K+4^K': 2 * Y, '(4^K-1)/3': (Y - 1) // 3, '4^K-1': Y - 1, '4^K+1': Y + 1,
        '4^(K+1)': 4 ** (K + 1), '4^(K+3)': 4 ** (K + 3), '4^(K+4)': 4 ** (K + 4),
    }
    print("K=%d:" % K, {k: quiet(v) for k, v in fams.items()})
print("4^16 =", s3(4 ** 16), "_3 ; first 2 at", digs(4 ** 16).index(2))
print("4^12 first 2 at", digs(4 ** 12).index(2), "; 4^3 =", s3(64))

# 3-adic double trees: nodes K mod 3^p with 4^K quiet mod 3^(p+1) and 4^f(K) quiet mod 3^(p+1)
t0 = time.time()
P = 18
def companion_counts(f):
    nodes = [0]
    out = []
    for p in range(1, P + 1):
        m = 3 ** (p + 1)
        nxt = []
        for K in nodes:
            for e in (0, 1, 2):
                KK = K + e * 3 ** (p - 1)
                if not quiet(pow(4, KK, m)):
                    continue
                if not quiet(pow(4, f(KK), m)):
                    continue
                nxt.append(KK)
        nodes = nxt
        out.append(len(nodes))
    return out
print("quiet tree sizes (should be 2^(p-1)):", companion_counts(lambda K: 0))
for name, f in (('2K', lambda K: 2 * K), ('3K', lambda K: 3 * K), ('4K', lambda K: 4 * K), ('K^2', lambda K: K * K),
                ('K+1', lambda K: K + 1), ('K+3', lambda K: K + 3), ('K+4', lambda K: K + 4), ('K-1', lambda K: K - 1), ('5K', lambda K: 5 * K)):
    print("nodes with 4^K and 4^(%s) both quiet, levels 1..%d:" % (name, P), companion_counts(f), "time", round(time.time() - t0))
