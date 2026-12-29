"""Final checks:
 (Z) zone entry rows: first row where sum_{m<=k} T_m differs from sum_{m<=k-1} T_m must equal v_k=(k-1)n - v3(k!)
 (X) exact count of suffixes (L_n..L_P) making rows n..P quiet = 2^(P+1-n)  (brute force, small P)
 (Y) minimal counterexamples (s=1,a=0): smallest K with c having a 2 at position <=2 but 4^K having no 2 at position <= P
Usage: python3 -I final_checks.py
"""
import sys, itertools
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/A01')
from core import ustar_mod, digits_low, v3, H_series, H_direct

N = 60
M3 = 3 ** (N + 12)
P3 = [3 ** i for i in range(N + 14)]
U = ustar_mod(N + 12)


def terms(a, s, j, N):
    """list of T_k mod 3^N, k=1..K"""
    n = s + 1
    Mb = 3 ** (N + n + 2)
    c = pow(4, a, Mb) * (j % Mb) * ustar_mod(N + n + 2) % Mb
    out = []
    k = 1
    while (k - 1) * n - k // 2 < N:
        kf = 1
        for t in range(2, k + 1):
            kf *= t
        v = v3(kf)
        val = (k - 1) * n - v
        if val < N:
            out.append(pow(3, val, Mb) * pow(c, k, Mb) % Mb * pow(kf // 3 ** v, -1, Mb) % Mb % 3 ** N)
        k += 1
    return out


print('=== (Z) zone entry rows vs formula v_k = (k-1)n - v3(k!) ===')
okz = 0; totz = 0
for s in range(1, 7):
    n = s + 1
    for a in range(0, 12):
        if 4 ** a >= 3 ** n:
            break
        for j in (1, 2, 5, 14):
            T = terms(a, s, j, N)
            Hs = []
            acc = 0
            for t in T:
                acc = (acc + t) % 3 ** N
                Hs.append(digits_low(acc, N))
            for k in range(1, len(T) - 1):
                vk = (k) * n - v3(__import__('math').factorial(k + 1))      # entry row of term k+1
                if vk >= N - 1:
                    continue
                first = next((i for i in range(N) if Hs[k][i] != Hs[k - 1][i]), None)
                totz += 1
                if first == vk:
                    okz += 1
                else:
                    print('MISMATCH s=%d a=%d j=%d term=%d formula=%d observed=%s' % (s, a, j, k + 1, vk, first))
print('zone entry rows: %d / %d agree' % (okz, totz))
for n in (2, 3, 4):
    print('n=%d: entry rows v_2..v_12 =' % n, [(k - 1) * n - v3(__import__('math').factorial(k)) for k in range(2, 13)])

print('=== (X) number of quiet suffixes = 2^(P+1-n) ===')
for (s, a, P) in ((1, 0, 6), (1, 1, 6), (2, 0, 7), (3, 0, 8)):
    n = s + 1
    low = [1] + [0] * (n - 1)
    cnt = 0
    for suf in itertools.product((0, 1, 2), repeat=P + 1 - n):
        L = low + list(suf)
        j, K = None, None
        c = sum(L[i] * P3[i] for i in range(P + 1))
        inv = pow(pow(4, a, P3[P + 1]) * U % P3[P + 1], -1, P3[P + 1])
        j = c * inv % P3[P + 1]
        D = digits_low(H_direct(a, s, j, P + 2), P + 2)
        if all(D[i] <= 1 for i in range(n, P + 1)):
            cnt += 1
    print('s=%d a=%d P=%d: quiet suffixes %d, predicted %d -> %s' % (s, a, P, cnt, 2 ** (P + 1 - n), cnt == 2 ** (P + 1 - n)))

print('=== (Y) minimal K (s=1,a=0) with a 2 in c at position <=2 and no 2 in 4^K at positions <= P ===')
rec = {}
JM = 1500000
c = 0
for j in range(1, JM + 1, 2):          # odd j only? no: need 3∤j; step over all
    pass
x = U
Dall = None
import math
for j in range(1, JM + 1):
    if j % 3 == 0:
        continue
    K = 3 * j
    D = digits_low(pow(4, K, P3[26]), 26)
    if 2 in D[:25]:
        p1 = D.index(2)
    else:
        p1 = 99
    cc = j * U % P3[26]
    L = digits_low(cc, 26)
    if 2 in L[:3]:
        for P in (6, 8, 10, 12, 15, 18, 20, 24):
            if p1 > P and P not in rec:
                rec[P] = (K, L.index(2), p1)
    if len(rec) == 8:
        break
for P in sorted(rec):
    K, l2, p1 = rec[P]
    print('P=%d: minimal K=%d (j=%d); first 2 in c at position %d; first 2 in 4^K at position %s' % (P, K, K // 3, l2, p1 if p1 < 99 else '>25'))
