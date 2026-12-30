#!/usr/bin/env python3
"""GhostRay survivors to higher levels using the modular LTE recurrence
c_n = c_{n-1} + 3^n c_{n-1}^2 + 3^(2n+1) c_{n-1}^3 (mod 3^K)."""
K = 26
M = 3 ** K
c = 1
cm = [1]  # cm[n] = c n mod 3^K
for n in range(1, K):
    c = (c + 3 ** n * c * c + 3 ** (2 * n - 1) * c ** 3) % M
    cm.append(c)
surv = [u for u in range(9) if u % 3 != 0]
for k in range(3, K + 1):
    lo, hi = 3 ** (k - 1), 2 * 3 ** (k - 1)
    mod = 3 ** k
    surv = [v for u in surv for v in (u, u + 3 ** (k - 1), u + 2 * 3 ** (k - 1)) if lo <= (cm[k - 1] * v) % mod < hi]
    if k % 4 == 0 or k == K:
        print(f"level {k}: {len(surv)} survivors mod 3^{k}; min = {min(surv)}, max/3^k = {max(surv)/mod:.3f}")
