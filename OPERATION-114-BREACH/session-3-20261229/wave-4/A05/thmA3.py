"""A05 Theorem A(iv) greedy construction (deterministic, PROVED to work): x_0 = 1; for t = 1..s-1 take x_t = 0 unless
digit_t(q) = 2, in which case x_t = 1 flips digit_t(q) to 0 (shift by exactly +1: q(x+3^t) = q(x) + 3^t mod 3^(t+1)).
Chart: c = x (mod 3^s), digit_s = 0, digits s+1..2s = 2.  Verified with the oracle for s=1..60, all admissible a."""
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-4/A05')
from lib import *

ok = tot = flips = 0; maxflip = 0
for s in range(1, 61):
    n = s + 1
    a = 0
    while 4 ** a < 3 ** n:
        tot += 1
        inv = pow(2 * 4 ** a, -1, P3[s])
        x = 1; nf = 0
        for t in range(1, s):
            q = x * x % P3[t + 1] * (inv % P3[t + 1]) % P3[t + 1]
            if (q // P3[t]) % 3 == 2:
                x += P3[t]; nf += 1
                q2 = x * x % P3[t + 1] * (inv % P3[t + 1]) % P3[t + 1]
                assert (q2 // P3[t]) % 3 == 0, (s, a, t)   # the +1 shift: 2 -> 0
        flips += nf; maxflip = max(maxflip, nf)
        q = x * x % P3[s] * inv % P3[s]
        assert all((q // P3[t]) % 3 != 2 for t in range(1, s))
        c = x + sum(2 * P3[i] for i in range(n, 2 * s + 1))
        j = c * pow(4 ** a * ustar(2 * s + 1), -1, P3[2 * s + 1]) % P3[2 * s + 1]
        K = a + P3[s] * j
        OR = oracle_rows(a, s, j, 2 * s + 2)
        cc = digits_low(c_mod(a, j, 2 * s + 1), 2 * s + 1)
        good = all(cc[i] <= 1 for i in range(n)) and all(cc[i] == 2 for i in range(n, 2 * s + 1)) \
            and all(OR[i] != 2 for i in range(n, 2 * s + 1)) and all(cc[i] == OR[i] for i in range(n))
        ok += good
        a += 1
print(f"greedy quiet-low two-term-zone silencing verified by oracle: {ok}/{tot} (s=1..60, all admissible a); "
      f"digits flipped to 1: {flips} (max {maxflip} in one chart)")
