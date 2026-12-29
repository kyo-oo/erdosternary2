"""General criterion (all rows i >= n) + run statistics + constructive "free choice" checks.
  Q  := (H - c)/3^n  = sum_{k>=2} 3^((k-2)n - v3(k!)) * c^k * (u_k * 4^((k-1)a))^{-1},  u_k = k!/3^v3(k!)
  digit_i(H) = (L_i + Q_{i-n} + g_i) mod 3,  g_n = 0, g_{i+1} = [L_i + Q_{i-n} + g_i >= 3]   (i >= n)
  hit (L_i = 2) cancelled  <=>  (Q_{i-n} + g_i) mod 3 != 0.
Usage python3 -I general.py [JMAX] [SMAX]
"""
import sys
sys.path.insert(0, '/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/A01')
from core import ustar_mod, digits_low, v3, H_series, H_direct

JMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
SMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 6
N = 40
U = ustar_mod(N + 12)
M3 = 3 ** (N + 12)


def Q_series(a, s, j, N):
    n = s + 1
    Mb = 3 ** (N + n + 2)
    u = ustar_mod(N + n + 2)
    c = pow(4, a, Mb) * (j % Mb) * u % Mb
    Q = 0
    k = 2
    while (k - 2) * n - k // 2 < N:
        kf = 1
        for t in range(2, k + 1):
            kf *= t
        v = v3(kf)
        w = (k - 2) * n - v
        if w < N:
            unit = kf // 3 ** v
            Q = (Q + pow(3, w, Mb) * pow(c, k, Mb) % Mb * pow(unit * pow(4, (k - 1) * a, Mb), -1, Mb)) % Mb
        k += 1
    return Q % 3 ** N, c


chk = {'rows': 0, 'digit_fail': 0, 'hits': 0, 'cancelled': 0, 'crit_mismatch': 0}
maxrun_all = {}
maxrun_zone = {}
delay = {}     # (s) -> max over cases of (first physical 2 position) - (first linear 2 position), when linear first 2 at i>=n
quiet_a = (0, 1, 4)
no2 = {}
examples = {}
for s in range(1, SMAX + 1):
    n = s + 1
    for a in range(0, 12):
        if 4 ** a >= 3 ** n:
            break
        for j in range(1, JMAX + 1):
            if j % 3 == 0:
                continue
            Q, c = Q_series(a, s, j, N)
            L = digits_low(c, N)
            Qd = digits_low(Q, N)
            D = digits_low(H_direct(a, s, j, N), N)
            g = 0
            run = 0
            for i in range(n, N - 1):
                dig = (L[i] + Qd[i - n] + g) % 3
                chk['rows'] += 1
                if dig != D[i]:
                    chk['digit_fail'] += 1
                if L[i] == 2:
                    chk['hits'] += 1
                    cancelled = (D[i] != 2)
                    crit = ((Qd[i - n] + g) % 3 != 0)
                    chk['cancelled'] += cancelled
                    if crit != cancelled:
                        chk['crit_mismatch'] += 1
                        if 'crit' not in examples:
                            examples['crit'] = (a, s, j, i)
                    run = run + 1 if cancelled else 0
                    maxrun_all[s] = max(maxrun_all.get(s, 0), run)
                    if i <= 2 * n - 2:
                        maxrun_zone[s] = max(maxrun_zone.get(s, 0), run)
                else:
                    run = 0
                g = 1 if (L[i] + Qd[i - n] + g) >= 3 else 0
            if a in quiet_a:
                fl = L.index(2) if 2 in L else None
                if fl is not None and fl >= n:
                    p1 = n + D.index(2) if 2 in D else None
                    key = s
                    if p1 is not None:
                        delay[key] = max(delay.get(key, 0), p1 - (n + fl))
                    else:
                        no2[key] = no2.get(key, 0) + 1
print('range s=1..%d, all admissible a, 1<=j<=%d, 3∤j; rows i=n..%d' % (SMAX, JMAX, N - 2))
print('digit formula rows=%d failures=%d' % (chk['rows'], chk['digit_fail']))
print('hits=%d cancelled=%d criterion mismatches=%d' % (chk['hits'], chk['cancelled'], chk['crit_mismatch']))
print('max consecutive cancelled hits, any row, per s:', maxrun_all)
print('max consecutive cancelled hits within two-term zone, per s:', maxrun_zone)
print('max delay (first physical 2) - (n + first linear 2) over quiet-a cases with first linear 2 at i>=n, per s:', delay)
print('cases (quiet a, first linear 2 at i>=n) with NO physical 2 in rows n..N-2, per s:', no2)
print('examples', examples)
