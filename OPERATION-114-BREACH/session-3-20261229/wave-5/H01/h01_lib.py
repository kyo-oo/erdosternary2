# H01 library: exact integer arithmetic only (python3 -I).
import math

def v3(x):
    if x == 0: return 10**9
    x = abs(x); v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v

def ustar_mod(N):
    # u* = log(4)/3 mod 3^N, log(1+3) = sum (-1)^(k+1) 3^k/k; term k vanishes mod 3^(N+1) iff k-v3(k) >= N+1
    M = 3 ** (N + 1); log4 = 0; T = N + 1
    for k in range(1, 2 * T + 1):
        e, kp = 0, k
        while kp % 3 == 0: e += 1; kp //= 3
        if k - e < T:
            t = pow(3, k - e, M) * pow(kp, -1, M) % M
            log4 = (log4 + t) if k % 2 else (log4 - t)
    return (log4 % M) // 3

def log3(x):
    x = abs(int(x))
    if x == 0: return float('-inf')
    b = x.bit_length()
    if b > 900:
        sh = b - 900; x = x >> sh
        return math.log(x, 3) + sh*math.log(2, 3)
    return math.log(x, 3)

def det_bareiss(mat):
    n = len(mat); m = [list(map(int, r)) for r in mat]
    if n == 0: return 1
    sign = 1; prev = 1
    for k in range(n - 1):
        piv = next((r for r in range(k, n) if m[r][k] != 0), None)
        if piv is None: return 0
        if piv != k: m[k], m[piv] = m[piv], m[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                m[i][j] = (m[i][j] * m[k][k] - m[i][k] * m[k][j]) // prev
            m[i][k] = 0
        prev = m[k][k]
    return sign * m[-1][-1]

def vdm(points):
    return det_bareiss([[p ** i for p in points] for i in range(len(points))])
