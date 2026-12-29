import importlib.util
def v3(n):
    n = abs(n); e = 0
    while n % 3 == 0: n //= 3; e += 1
    return e
SEAT = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d"
spec = importlib.util.spec_from_file_location("ai", SEAT + "/scripts/audit_intelligence.py")
ai = importlib.util.module_from_spec(spec); spec.loader.exec_module(ai)
s, u = 3, 7; N = 20; M = 3 ** N
us = ai.ustar_mod(N); uu = u * us % M
Q = (4 ** (3 ** s * u) - 1) // 3 ** (s + 1)
# exact 3-adic series with rational coefficients handled exactly: term_k = 3^(4(k-1)) uu^k / k!
acc = 0
for k in range(1, 8):
    num = 3 ** (4 * (k - 1)) * pow(uu, k, M)
    den = 1
    for i in range(2, k + 1): den *= i
    e3 = v3(den); den //= 3 ** e3
    term = num // 3 ** e3 * pow(den, -1, M) % M       # num has 3-valuation >= e3
    acc = (acc + term) % M
    print(f"k={k}: predicted valuation {4*(k-1) - v3(den) - e3 if False else 4*(k-1) - e3},  v3(Q - [terms<=k]) = {v3(Q - acc)}")
