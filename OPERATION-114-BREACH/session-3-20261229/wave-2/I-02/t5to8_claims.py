"""Attack T5(b), T6, T7, T8, C1 and the final claim 10 (boundary)."""
import sys, itertools
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-2/I-02")
from engine_i02 import digits, quiet, first2, span, sigma, r, inF

def runs_of(x):
    """maximal runs of 1s as (start, length), LSB indexed."""
    ds = digits(x); out = []; n = 0
    while n < len(ds):
        if ds[n] == 1:
            s = n
            while n < len(ds) and ds[n] == 1:
                n += 1
            out.append((s, n - s))
        else:
            n += 1
    return out

# ---------------- T6
bad = 0
for t in range(1, 201):
    rt = r(t)
    lhs = 4 * rt ** 3
    rhs = r(3 * t) - 3 ** (t + 1) * rt
    if lhs != rhs: bad += 1; print("T6 identity fail t", t)
    w = [1] * (t + 1) + [0] * t + [1] * (t - 1)   # LSB-first: positions 0..t ones, t+1..2t zeros, 2t+1..3t-1 ones
    while w and w[-1] == 0:
        w.pop()                                  # t=1: the zero at position 2 is the leading digit
    if digits(lhs) != w: bad += 1; print("T6 word fail t", t, digits(lhs), w)
    if not inF(rt, 1): bad += 1; print("T6 F1 fail t", t)
    if inF(rt, 0) != (t % 2 == 1): bad += 1; print("T6 F0 fail t", t)
print("[T6] t in [1,200]: identity, word, F1 membership, F0 iff t odd -- failures:", bad)
t = 1000
print("[T6] t=1000 spot: identity", 4 * r(t) ** 3 == r(3 * t) - 3 ** (t + 1) * r(t), "F1", inF(r(t), 1), "F0", inF(r(t), 0))

# ---------------- T7
bad = 0
for k in range(3, 101):
    nk = 3 ** (2 * k - 1) + 3 ** k + 1
    S = [6 * k - 3, 5 * k - 1, 4 * k - 1, 4 * k, 3 * k + 1, 2 * k + 1, 2 * k, k + 1, 0]
    if len(set(S)) != 9: bad += 1; print("T7 exponents collide k", k)
    if sorted(S, reverse=True) != [6 * k - 3, 5 * k - 1, 4 * k, 4 * k - 1, 3 * k + 1, 2 * k + 1, 2 * k, k + 1, 0]:
        bad += 1; print("T7 order k", k)
    if nk ** 3 != sum(3 ** e for e in S): bad += 1; print("T7 cube identity fail k", k)
    if not quiet(nk ** 3): bad += 1; print("T7 not F0 k", k)
    if first2(4 * nk ** 3) != 2 * k + 1: bad += 1; print("T7 first2 fail k", k, first2(4 * nk ** 3))
    if inF(nk, 1): bad += 1; print("T7 in F1?! k", k)
print("[T7] k in [3,100]: nine distinct exponents, exact cube identity, F0 membership, first2(4 n_k^3)=2k+1 -- failures:", bad)
for k in (1, 2):
    nk = 3 ** (2 * k - 1) + 3 ** k + 1
    print(f"[T7] k={k} (outside range): n_k={nk}, n_k^3 quiet? {quiet(nk**3)}, digits {digits(nk**3)}")
print("[T7] big spot k=300: cube identity", (3 ** 599 + 3 ** 300 + 1) ** 3 == sum(3 ** e for e in [6*300-3, 5*300-1, 4*300-1, 4*300, 3*300+1, 2*300+1, 2*300, 300+1, 0]))

# ---------------- T8
bad = 0; cnt = 0; badX = []
for X in range(4, 3 ** 13, 4):
    if not quiet(X):
        continue
    cnt += 1
    W = X // 4
    even = all(l % 2 == 0 for _, l in runs_of(X))
    if quiet(W) != even:
        bad += 1; badX.append((X, even))
    if not even:
        odd = [(s, l) for s, l in runs_of(X) if l % 2 == 1]
        s, l = odd[0]; e = s + l - 1
        if first2(W) != e + 1 or digits(W)[e] != 1 or digits(W)[e + 1] != 2:
            bad += 1; badX.append((X, 'loc'))
print(f"[T8] quiet X<=3^13, 4|X: {cnt} numbers; iff-run-law and (1,2) localisation failures: {bad} {badX[:3]}")
# the report's counterexample X=28
print("[T8] X=28: quiet", quiet(28), "X/4=7 digits", digits(7), "runs", runs_of(28))

# ---------------- T5(b): products of shift factors equal to a power of 2
found = []; cnt = 0
facs = {j: 3 ** j + 1 for j in range(0, 7)}
for nf in range(1, 5):
    for js in itertools.combinations_with_replacement(range(0, 7), nf):
        p = 1
        for j in js: p *= facs[j]
        cnt += 1
        if p & (p - 1) == 0 and any(j >= 2 for j in js):
            found.append(js)
print(f"[T5b] {cnt} products of (3^j+1), j<=6, <=4 factors: powers of 2 using some j>=2: {found}")
print("[T5b] 3^j+1 for j=0..8:", [3 ** j + 1 for j in range(9)], "; odd part of 3^j+1, j odd:", [(3**j+1)//4 for j in (3, 5, 7)])
# (a) every 2^e in G: 2 = 3^0+1, 4 = 3^1+1
print("[T5a] 3^0+1 =", 3 ** 0 + 1, "3^1+1 =", 3 ** 1 + 1)

# ---------------- C1 low-digit conditions, all 3-free n <= 3^12 in F_eps
bad = {0: 0, 1: 0}; cnt = {0: 0, 1: 0}
for n in range(1, 3 ** 12 + 1):
    if n % 3 == 0:
        continue
    for eps in (0, 1):
        if not inF(n, eps):
            continue
        cnt[eps] += 1
        ys = digits(n) + [0, 0]
        ok = (n % 3 == 1) and (n % 9 in (1, 4)) and quiet((4 ** eps) * n ** 3 % 27)
        d3 = ((4 ** eps) * n ** 3 // 27) % 3
        if eps == 0:
            ok = ok and d3 == (2 * ys[1] + ys[2]) % 3 and d3 != 2
        else:
            ok = ok and d3 == ys[2] % 3 and d3 != 2
        bad[eps] += (not ok)
print(f"[C1] 3-free members n<=3^12: F0 {cnt[0]}, F1 {cnt[1]}; violations of C1: {bad}")

# ---------------- Final claim: 4^m in F_eps <=> 4^(3m+eps) quiet ; K-boundary
bad = 0
for m in range(1, 601):
    for eps in (0, 1):
        if inF(4 ** m, eps) != quiet(4 ** (3 * m + eps)):
            bad += 1
quietK = [K for K in range(1, 401) if quiet(4 ** K)]
print(f"[claim10] 4^m in F_eps <=> 4^(3m+eps) quiet, m<=600: failures {bad}; quiet 4^K for K in [1,400]: K = {quietK}")
print("[claim10] m>=2 <=> K>=5 for eps=0,1: ", all(3 * m + eps >= 5 for m in range(2, 100) for eps in (0, 1)), "; K=4 <-> (m,eps)=(1,1):", 3 * 1 + 1 == 4)
print("[claim10] m=4,eps=1 <-> K=13; 4^13 quiet?", quiet(4 ** 13), "; 4^4 in F_1?", inF(4 ** 4, 1))
