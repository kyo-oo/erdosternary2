import random, sys
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-2/I-01")
from lib import *
random.seed(7); U = ustar_log(80)
tot = ok = ok2 = 0
for s in range(1, 9):
    n = s + 1
    for a in range(0, amax(s) + 1):
        for _ in range(25):
            j = random.randrange(1, 10 ** 6)
            if j % 3 == 0: j += 1
            K = a + P3[s] * j
            D = oracle_digs(K, n + 3 * n - 1)
            M = P3[3 * n]
            c = pow(4, a, M) * j % M * (U % M) % M
            X = c + P3[n] * pow(c, 2, M) % M * pow(2 * pow(4, a, M), -1, M) % M
            X2 = X + P3[2 * n - 1] * pow(c, 3, M) % M * pow(2 * pow(16, a, M), -1, M) % M
            for i in range(2 * n - 1, 3 * n - 1):
                tot += 1; ok += (D[n + i] == dig(X2 % P3[3 * n], i)); ok2 += (D[n + i] == dig(X % P3[3 * n], i))
print("Theorem 5 cubic-zone rows: %d, three-term formula ok: %d ; two-term formula still ok there: %d (should fail at row 2n-1 only)" % (tot, ok, ok2))
