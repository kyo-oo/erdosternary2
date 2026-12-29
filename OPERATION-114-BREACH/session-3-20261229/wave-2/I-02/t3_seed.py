"""Attack T3: forced-seed trichotomy. Exhaustive over all Y (3-free, first2(Y)=p<=P) below a bound; Y=4^m."""
import sys
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-2/I-02")
from engine_i02 import digits, quiet, first2

def d(x, p):
    return (x // 3 ** p) % 3

def classify(Y, eps):
    """Return (p, case, first2(Z)) following the report's definitions."""
    p = first2(Y)
    Yq = Y % 3 ** p
    A = (4 ** eps) * Yq ** 3
    Z = (4 ** eps) * Y ** 3
    Am = A % 3 ** (p + 1)
    if not quiet(Am):
        case = 'A'
    elif (A // 3 ** (p + 1)) % 3 == 0:
        case = 'B'
    else:
        case = 'C'
    return p, case, first2(Z), Z, A, Am

def attack(Y, eps, fails):
    p = first2(Y)
    if p is None or p == 0 or Y % 3 == 0:
        return None
    p, case, f2, Z, A, Am = classify(Y, eps)
    # digits 0..p agree with A mod 3^{p+1}
    for n in range(p + 1):
        if d(Z, n) != d(Am, n):
            fails['digits'].append((Y, eps, n))
    # forced digit at p+1
    if d(Z, p + 1) != ((A // 3 ** (p + 1)) + 2) % 3:
        fails['forced'].append((Y, eps, p, d(Z, p + 1), ((A // 3 ** (p + 1)) + 2) % 3))
    # conclusions
    if case == 'A' and f2 != first2(Am) or case == 'A' and f2 is None or case == 'A' and f2 > p:
        fails['A'].append((Y, eps))
    if case == 'B' and f2 != p + 1:
        fails['B'].append((Y, eps, p, f2))
    if case == 'C' and (f2 is not None and f2 <= p + 1):
        fails['C'].append((Y, eps, p, f2))
    if (f2 == p + 1) != (case == 'B'):
        fails['iff'].append((Y, eps, p, case, f2))
    return case

fails = {k: [] for k in ('digits', 'forced', 'A', 'B', 'C', 'iff')}
# --- Exhaustive: all Y < 3^13 with 3∤Y, first2(Y) <= 4
P = 4; BOUND = 3 ** 13
cnt = {'A': 0, 'B': 0, 'C': 0}; nY = 0
for Y in range(1, BOUND):
    if Y % 3 == 0:
        continue
    p = first2(Y)
    if p is None or p == 0 or p > P:
        continue
    nY += 1
    for eps in (0, 1):
        c = attack(Y, eps, fails)
        cnt[c] += 1
print(f"[T3 exhaustive] Y<3^13, 3-free, first2(Y)<=4: {nY} Y x 2 eps = {2*nY} instances; cases {cnt}")
print("   failures:", {k: (len(v), v[:3]) for k, v in fails.items() if v}, " (none listed = 0 failures)")

# --- Larger p: all Y < 3^11 with first2(Y) in [5,8]
fails2 = {k: [] for k in ('digits', 'forced', 'A', 'B', 'C', 'iff')}
cnt = {'A': 0, 'B': 0, 'C': 0}; nY = 0
for Y in range(1, 3 ** 11):
    if Y % 3 == 0:
        continue
    p = first2(Y)
    if p is None or not (5 <= p <= 8):
        continue
    nY += 1
    for eps in (0, 1):
        c = attack(Y, eps, fails2)
        cnt[c] += 1
print(f"[T3 larger p] Y<3^11, 3-free, first2 in [5,8]: {nY} Y x 2 eps; cases {cnt}")
print("   failures:", {k: (len(v), v[:3]) for k, v in fails2.items() if v}, " (none listed = 0 failures)")

# --- Powers of 4, m <= 600
fails3 = {k: [] for k in ('digits', 'forced', 'A', 'B', 'C', 'iff')}
cnt = {0: {'A': 0, 'B': 0, 'C': 0}, 1: {'A': 0, 'B': 0, 'C': 0}}
cnt400 = {0: {'A': 0, 'B': 0, 'C': 0}, 1: {'A': 0, 'B': 0, 'C': 0}}
pmin = 99
for m in range(1, 601):
    Y = 4 ** m
    assert Y % 3 == 1
    if first2(Y) is None:
        print("   (4^%d is quiet; T3 hypotheses do not apply)" % m)
        continue
    for eps in (0, 1):
        c = attack(Y, eps, fails3)
        cnt[eps][c] += 1
        if 2 <= m <= 400:
            cnt400[eps][c] += 1
    p = first2(Y)
    pmin = min(pmin, p)
print(f"[T3 powers] m in [1,600]: cases eps=0 {cnt[0]}, eps=1 {cnt[1]}; min first2(4^m) = {pmin}")
print(f"   report's counts for m in [2,400]: eps=0 A69 B259 C70, eps=1 A50 B299 C49 -> mine {cnt400}")
print("   failures:", {k: (len(v), v[:3]) for k, v in fails3.items() if v}, " (none listed = 0 failures)")

# --- Which first2 do the 4^m have? distribution of p for m<=600
from collections import Counter
print("   distribution of first2(4^m), m<=600:", sorted(Counter(first2(4 ** m) for m in range(1, 601)).items(), key=lambda t: (t[0] is None, t[0])))

# --- Weaker hypothesis: 'Y_q^3 quiet mod 3^p AND no carry into column p+1' (i.e. Y_q^3 < 3^{p+1}) => first2 = p+1?
weak_ok = weak_fail = 0; ex = []
for Y in range(1, 3 ** 12):
    if Y % 3 == 0:
        continue
    p = first2(Y)
    if p is None or p < 1:
        continue
    Yq = Y % 3 ** p
    for eps in (0, 1):
        A = (4 ** eps) * Yq ** 3
        if quiet(A % 3 ** p) and A < 3 ** (p + 1):   # weak hypotheses (on 4^eps Y_q^3)
            f2 = first2((4 ** eps) * Y ** 3)
            if f2 == p + 1:
                weak_ok += 1
            else:
                weak_fail += 1
                if len(ex) < 6:
                    ex.append((Y, eps, p, f2, Yq))
print(f"[weak hypothesis] instances satisfying it: {weak_ok+weak_fail}; first2(Z)=p+1 in {weak_ok}, NOT in {weak_fail}")
print("   examples where weak hyp holds but first2(Z) != p+1:", ex)
# same with the hypothesis stated on Y_q^3 alone (eps-independent)
wk = wf = 0; ex2 = []
for Y in range(1, 3 ** 12):
    if Y % 3 == 0:
        continue
    p = first2(Y)
    if p is None or p < 1:
        continue
    Yq = Y % 3 ** p
    if quiet(Yq ** 3 % 3 ** p) and Yq ** 3 < 3 ** (p + 1):
        for eps in (0, 1):
            f2 = first2((4 ** eps) * Y ** 3)
            if f2 == p + 1: wk += 1
            else:
                wf += 1
                if len(ex2) < 4: ex2.append((Y, eps, p, f2))
print(f"[weak hypothesis on Y_q^3 alone] first2=p+1 in {wk}, NOT in {wf}; examples {ex2}")
# Y = 58 check
Y = 58
print("Y=58:", "digits", digits(58)[::-1], "first2", first2(58), "Yq", 58 % 27, "Yq^3", 4 ** 3, digits(64)[::-1],
      "Y^3 digits", digits(58 ** 3)[::-1], "first2(Y^3)", first2(58 ** 3))
# --- Report's section-4 counts: Y in [1,3000], Y=1 mod 3, first2>=1, eps in {0,1}: A156 B1366 C268 ; (i) 268 ; (ii) 80, smallest Y=58 eps=0
cnt = {'A': 0, 'B': 0, 'C': 0}; n = 0; h2 = 0; h3 = 0; h3ex = []
for Y in range(1, 3001):
    if Y % 3 != 1:
        continue
    p = first2(Y)
    if p is None or p < 1:
        continue
    Yq = Y % 3 ** p
    for eps in (0, 1):
        A = (4 ** eps) * Yq ** 3
        Am = A % 3 ** (p + 1)
        f2 = first2((4 ** eps) * Y ** 3)
        c = 'A' if not quiet(Am) else ('B' if (A // 3 ** (p + 1)) % 3 == 0 else 'C')
        cnt[c] += 1; n += 1
        if quiet(Am) and f2 != p + 1: h2 += 1
        if (A // 3 ** (p + 1)) % 3 == 0 and f2 != p + 1:
            h3 += 1
            if len(h3ex) < 3: h3ex.append((Y, eps, p, f2))
print(f"[report sec.4 recount] instances {n}, cases {cnt}; H2 alone failures {h2}; H3 alone failures {h3} smallest {h3ex[:1]}")
# smallest power-of-4 instance of H2-alone failure
for m in range(2, 100):
    Y = 4 ** m
    for eps in (0, 1):
        p = first2(Y); A = (4 ** eps) * (Y % 3 ** p) ** 3
        if quiet(A % 3 ** (p + 1)) and first2((4 ** eps) * Y ** 3) != p + 1:
            print("   smallest 4^m H2-alone failure: m", m, "eps", eps, "p", p, "A", A, "first2(Z)", first2((4 ** eps) * Y ** 3))
            break
    else:
        continue
    break
