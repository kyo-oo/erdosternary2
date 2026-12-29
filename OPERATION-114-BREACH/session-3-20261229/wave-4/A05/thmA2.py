"""A05 Theorem A part (2): construction realised as integers K, oracle-verified, s=1..40, all admissible a.
c: low s digits x quiet (DFS search: digit t of q = x^2*inv(2 4^a) mod 3^s depends only on x mod 3^(t//2+1)),
   (DFS: digit t of q depends on x mod 3^(t+1)); q_1..q_{s-1} != 2; digit_s = 0; rows s+1..2s all equal 2.  Fallback (never needed?): c_low = 2^(a+1) mod 3^s.
"""
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-4/A05')
from lib import *


def quiet_prefix(s, a):
    """DFS over quiet digits of x (lowest first).  digit t of q = x^2*inv(2 4^a) mod 3^s depends on x mod 3^(t+1)
    (x a unit), so after choosing digit t we check q_t for 1 <= t < s; x_0 = 1."""
    inv = pow(2 * 4 ** a, -1, P3[s])
    stack = [(1, 1)]
    while stack:
        x, t = stack.pop()
        if t == s:
            return x
        for b in (0, 1):
            x2 = x + b * P3[t]
            if t < s:
                q = x2 * x2 % P3[t + 1] * (inv % P3[t + 1]) % P3[t + 1]
                if (q // P3[t]) % 3 == 2:
                    continue
            if t + 1 == s:
                return x2
            stack.append((x2, t + 1))
    return None


def adm(s):
    n = s + 1; out = []; a = 0
    while 4 ** a < 3 ** n:
        out.append(a); a += 1
    return out

ok = tot = quiet_ok = nxt = fallback = 0
for s in range(1, 41):
    n = s + 1
    for a in adm(s):
        tot += 1
        xs = quiet_prefix(s, a)
        if xs is None:
            c_low = pow(2, a + 1, P3[s]); fallback += 1; kind = 'unconstrained'
        else:
            c_low = xs; kind = 'quiet-low'
        c = c_low + sum(2 * P3[i] for i in range(n, 2 * s + 1))
        j = c * pow(4 ** a * ustar(2 * s + 1), -1, P3[2 * s + 1]) % P3[2 * s + 1]
        if j == 0:
            j = P3[2 * s + 1]
        K = a + P3[s] * j
        OR = oracle_rows(a, s, j, 2 * s + 2)
        cc = digits_low(c_mod(a, j, 2 * s + 1), 2 * s + 1)
        good = all(cc[i] == 2 for i in range(n, 2 * s + 1)) and all(OR[i] != 2 for i in range(n, 2 * s + 1)) \
            and all(cc[i] == OR[i] for i in range(n))
        lowquiet = all(cc[i] <= 1 for i in range(n))
        ok += good; quiet_ok += (good and lowquiet); nxt += (OR[2 * s + 1] == 2)
        if not good or s <= 6:
            print(f"    s={s} a={a} kind={kind} c_low={c_low} j={j} K={K} oracle zone digits={OR[n:2*s+1]} low-quiet={lowquiet} next-row-digit={OR[2*s+1]} OK={good}", flush=True)
print(f"(2) constructions verified by oracle: {ok}/{tot}; with quiet low rows 0..s: {quiet_ok}/{tot}; fallback used: {fallback}; run followed by digit 2 at row 2s+1: {nxt}/{tot}")
