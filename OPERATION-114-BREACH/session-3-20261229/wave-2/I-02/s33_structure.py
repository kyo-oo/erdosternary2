"""Attack section 3.3 (core decomposition, even members, intersections) and section 3.2 claims, using my own census to 3^20."""
import sys, json
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-2/I-02")
from engine_i02 import quiet, first2, span, digits

BASE = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/"
mine = json.load(open(BASE + "wave-2/I-02/census20_i02.json"))
F = {0: set(mine["F0"]), 1: set(mine["F1"])}
N20 = 3 ** 20

def strip3(n):
    a = 0
    while n % 3 == 0:
        n //= 3; a += 1
    return a, n

def removable(c, eps):
    """All (j, quotient) with j>=0, (3^j+1) | c, quotient in F_eps."""
    out = []
    j = 0
    while 3 ** j + 1 <= c:
        f = 3 ** j + 1
        if c % f == 0 and (c // f) in F[eps]:
            out.append((j, c // f))
        j += 1
    return out

def cores_of(c, eps, memo={}):
    """Set of cores reachable by repeatedly stripping removable shift factors."""
    key = (c, eps)
    if key in memo:
        return memo[key]
    rem = removable(c, eps)
    if not rem:
        memo[key] = frozenset([c]); return memo[key]
    acc = set()
    for j, q in rem:
        acc |= cores_of(q, eps)
    memo[key] = frozenset(acc)
    return memo[key]

def is_core(c, eps):
    return c in F[eps] and not removable(c, eps)

for eps in (0, 1):
    members = sorted(F[eps])
    print(f"=== eps={eps}: |F|<=3^20 = {len(members)}")
    # intersections / differences
    print(f"   F0∩F1={len(F[0] & F[1])}, F0\\F1={len(F[0] - F[1])}, F1\\F0={len(F[1] - F[0])} (<=3^20);  <=3^12: ",
          len([n for n in F[0] & F[1] if n <= 3 ** 12]), len([n for n in F[0] - F[1] if n <= 3 ** 12]), len([n for n in F[1] - F[0] if n <= 3 ** 12]))
    # cores
    cores = sorted(c for c in members if is_core(c, eps))
    print(f"   cores (<=3^20): {len(cores)}; 3-divisible cores: {[c for c in cores if c % 3 == 0]}")
    for k in (12, 16, 18, 20):
        print(f"   cores <= 3^{k}: {len([c for c in cores if c <= 3 ** k])} -> {[c for c in cores if c <= 3 ** k]}")
    nonquiet = [c for c in cores if not quiet(c)]
    print(f"   non-quiet cores <=3^20: {nonquiet}")
    # uniqueness of decomposition: every 3-free member has exactly one reachable core
    multi = []; none_ = []
    for n in members:
        a, c = strip3(n)
        cs = cores_of(c, eps)
        if len(cs) == 0: none_.append(n)
        if len(cs) > 1: multi.append((n, sorted(cs)))
    print(f"   members with NO core: {len(none_)}; members with >1 core: {len(multi)} {multi[:3]}")
    # even members
    ev = [n for n in members if n % 2 == 0]
    oddparts = {}
    for n in ev:
        o = n
        while o % 2 == 0: o //= 2
        oddparts.setdefault(o, []).append(n)
    for k in (16, 20):
        evk = [n for n in ev if n <= 3 ** k]
        opk = set()
        for n in evk:
            o = n
            while o % 2 == 0: o //= 2
            opk.add(o)
        print(f"   even members <=3^{k}: {len(evk)}, distinct odd parts {len(opk)}, odd parts in F_{eps}: {sorted(o for o in opk if o in F[eps])}")
    # powers of 2 in F
    pw = [n for n in members if n & (n - 1) == 0]
    print(f"   powers of two in F_{eps} (<=3^20): {pw}")

# --- section 3.2 specific numbers
def supp2(x):
    out = set(); p = 0
    while x:
        if x % 3 == 2: out.add(p)
        x //= 3; p += 1
    return out
n = 871070230939
print("=== 871070230939: in F_1:", quiet(4 * n ** 3), "; in F_0:", quiet(n ** 3), "; first2(n):", first2(n), "; supp2(n):", sorted(supp2(n)),
      "; 3^24<n<3^26:", 3 ** 24 < n < 3 ** 26, "; span(4n^3):", span(4 * n ** 3),
      "; factorization 254731*3419569:", 254731 * 3419569 == n)
Q = 4 * n ** 3; M = span(Q)
clean = [j for j in range(0, M + 2) if quiet(4 * (n * (3 ** j + 1)) ** 3)]
print("   clean shifts j in [0, M+1]:", clean, " (M =", M, ")")
for c in (562, 7489, 61933):
    Q = c ** 3; M = span(Q)
    clean = [j for j in range(0, M + 2) if quiet((c * (3 ** j + 1)) ** 3)]
    print(f"=== {c}: in F_0 {quiet(c**3)}, quiet(n)? {quiet(c)}, M={M}, clean j in [0,M+1]: {clean}")
print("562(3^19+1) in F_0:", quiet((562 * (3 ** 19 + 1)) ** 3), "; 562(3^20+1):", quiet((562 * (3 ** 20 + 1)) ** 3))
print("F_1 contains {4,13,28,40,82,121,244}:", [quiet(4 * c ** 3) for c in (4, 13, 28, 40, 82, 121, 244)])
# --- E3: powers of two up to 2^3000 (k even only matters)
bad = []
for k in range(0, 3001):
    for eps in (0, 1):
        if quiet((4 ** eps) * (2 ** k) ** 3):
            bad.append((k, eps))
print("=== (2^k, eps) with 4^eps 2^{3k} quiet, k<=3000:", bad)
