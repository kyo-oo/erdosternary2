# I08 adversarial re-check of B03 T3 (carry law / low digits) and T4 (Lucas-zero positions).
# python3 -I b_t3_t4.py    exact integers only
from math import comb

def tdigs(x):
    out = []
    while x:
        out.append(x % 3); x //= 3
    return out

# ---------------- T3: K = 5..20000
bad = dict(dig=0, firstcarry=0, cmid=0, cnu=0, firstc=0, firstcarry_exact=0)
cnt = 0
nu_hist = {}
examples = []
for K in range(5, 20001):
    k = tdigs(K)
    k += [0] * (20 - len(k))
    nu = next(s for s in range(1, 20) if k[s] != 0)
    nu_hist[nu] = nu_hist.get(nu, 0) + 1
    # oracle digits of 4^K at positions 0..nu+1
    N = pow(4, K, 3 ** (nu + 2))
    d = [(N // 3 ** p) % 3 for p in range(nu + 2)]
    # predicted digits
    pred = [1, k[0], ((1 if k[0] == 2 else 0) + k[1]) % 3]
    pred += [0] * (nu + 2 - len(pred))          # positions 3..nu are 0 (if nu >= 3)
    if nu >= 2:
        pred[nu + 1] = k[nu]
    ok = (d == pred)
    if not ok:
        bad["dig"] += 1
        if len(examples) < 5: examples.append((K, nu, d, pred))
    # carries, two independent ways: recurrence, and c_p = floor(T_{p-1}/3^p) with exact T
    c = 0; cs = [0]
    Tprev = 0
    for p in range(0, nu + 2):
        b = comb(K, p)
        c = (b + c) // 3
        cs.append(c)
        Tprev += b * 3 ** p
        if c != Tprev // 3 ** (p + 1):
            bad["firstcarry_exact"] += 1
    nz = [p for p in range(0, nu + 2) if cs[p] != 0]
    if nz[0] != 2 or cs[2] != K // 3 or cs[2] < 1:
        bad["firstcarry"] += 1
    if any(cs[p] % 3 != 0 for p in range(2, nu + 1)):
        bad["cmid"] += 1
    if cs[nu + 1] % 3 != k[nu]:
        bad["cnu"] += 1
    fm = [p for p in range(0, nu + 2) if cs[p] % 3 != 0]
    if fm[0] != nu + 1:
        bad["firstc"] += 1
    cnt += 1
print("T3 K=5..20000: %d values; nu histogram: %s" % (cnt, dict(sorted(nu_hist.items()))))
print("T3 digit formula (oracle) failures: %d  %s" % (bad["dig"], examples))
print("T3(a) first nonzero carry at 2 with c_2=floor(K/3)>=1 failures: %d" % bad["firstcarry"])
print("T3(b) c_p=0 mod 3 for 2<=p<=nu failures: %d ; c_{nu+1}=k_nu mod 3 failures: %d ; first carry nonzero mod 3 at nu+1 failures: %d"
      % (bad["cmid"], bad["cnu"], bad["firstc"]))
print("T3 carry recurrence vs floor(T_{p-1}/3^p) failures: %d" % bad["firstcarry_exact"])

# ---------------- T4: K = 5..3000, all p in 0..K+1 ; C(K,p) mod 3 by exact recurrence (no Lucas)
K1, K2 = 5, 3000
tests = 0; lucas_bad = 0; first_bad = 0; allmask_K = []
first_bad_ex = []
for K in range(K1, K2 + 1):
    k = tdigs(K)
    b = 1
    first = None
    for p in range(0, K + 2):
        if p == 0:
            b = 1
        elif p <= K:
            b = (b * (K - p + 1)) // p
        else:
            b = 0
        # sub-mask test (digitwise), p's digits
        q = p; s = 0; sub = True
        while q or s < len(k):
            ps = q % 3; ks = k[s] if s < len(k) else 0
            if ps > ks:
                sub = False
            q //= 3; s += 1
        tests += 1
        if (b % 3 == 0) != (not sub):
            lucas_bad += 1
        if first is None and b % 3 == 0:
            first = p
    # predicted first zero
    t = next((s for s in range(len(k)) if k[s] < 2), None)
    if t is None:
        allmask_K.append(K)
        pred = K + 1
    else:
        pred = (k[t] + 1) * 3 ** t
    if first != pred:
        first_bad += 1
        if len(first_bad_ex) < 5: first_bad_ex.append((K, first, pred))
print("T4 K=%d..%d, p=0..K+1: %d binomial coefficients tested; Lucas (sub-mask) mismatches: %d" % (K1, K2, tests, lucas_bad))
print("T4 first Lucas-zero position == (k_t+1)3^t (or K+1 when K=3^L-1): %d failures %s" % (first_bad, first_bad_ex))
print("T4 K with all ternary digits 2 (K=3^L-1) in range: %s" % allmask_K)
