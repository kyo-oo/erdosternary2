"""Part 3/4 analysis: core decomposition, tiling-law checks, brief-claim checks."""
import sys, json
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/F-CUBE")
from engine import quiet, first2, supp2, digits

D = json.load(open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/F-CUBE/census16.json"))
F = {0: set(D["F0"]), 1: set(D["F1"])}
N = D["N"]

def span(x):
    """number of ternary digits of x>=1"""
    return len(digits(x))

def shift_factor(n):
    """return (j) for the smallest j>=0 with (3^j+1) | n, else None"""
    j = 0
    while 3 ** j + 1 <= n:
        if n % (3 ** j + 1) == 0:
            return j
        j += 1
    return None

def cores_of(n, eps):
    """all cores reachable by stripping factors (3^j+1) with quotient in F_eps"""
    res = set()
    stack = [n]
    seen = set()
    while stack:
        x = stack.pop()
        if x in seen:
            continue
        seen.add(x)
        j = 0
        found = False
        while 3 ** j + 1 <= x:
            f = 3 ** j + 1
            if x % f == 0 and (x // f) in F[eps]:
                stack.append(x // f); found = True
            j += 1
        if not found:
            res.add(x)
    return res

for eps in (0, 1):
    members = sorted(F[eps])
    core_sets = {}
    multi = 0
    for n in members:
        cs = cores_of(n, eps)
        if len(cs) > 1:
            multi += 1
        for c in cs:
            core_sets.setdefault(c, []).append(n)
    print(f"\n=== eps={eps}: |F|={len(members)} (n<=3^16={N}); members with >1 core: {multi}")
    print("cores (count of members reaching):")
    for c in sorted(core_sets):
        print(f"   {c:>12d}  -> {len(core_sets[c]):4d} members; 3-free={c%3!=0}; quiet(n)={quiet(c)}; first2={first2(c)}; span(Q)={span(4**eps*c**3)}")

# Tiling law check: for all 3-free n in F_eps (n<=3^12) and all j in [0, M+3]: product quiet iff j>=M+1 ?
print("\n=== Tiling law / threshold check (3-free n in F_eps, n<=3^12, j in [0,M+3]) ===")
for eps in (0, 1):
    viol_iff = 0; below_clean = []; tot = 0
    for n in sorted(F[eps]):
        if n > 3 ** 12 or n % 3 == 0:
            continue
        M = span(4 ** eps * n ** 3)
        for j in range(0, M + 4):
            tot += 1
            q = quiet(4 ** eps * (n * (3 ** j + 1)) ** 3)
            if j >= M + 1 and not q:
                viol_iff += 1
            if j <= M - 1 and q:
                below_clean.append((n, j, M))
            if j == M and q:
                below_clean.append((n, j, M, "j=M"))
    print(f"eps={eps}: pairs tested={tot}; violations of (j>=M+1 => quiet)={viol_iff}; clean products with j<=M: {len(below_clean)}")
    print("   exceptions (n, j, M):", below_clean[:40])

# Converse direction: n not in F_eps (3-free), j>=M+1 => product not quiet. Test n <= 3^8, j in [M+1, M+3]
print("\n=== Converse: n notin F_eps, 3-free, n<=3^8, j in [M+1,M+3] => product not quiet ===")
for eps in (0, 1):
    tot = 0; bad = 0
    for n in range(1, 3 ** 8 + 1):
        if n % 3 == 0 or n in F[eps]:
            continue
        M = span(4 ** eps * n ** 3)
        for j in range(M + 1, M + 4):
            tot += 1
            if quiet(4 ** eps * (n * (3 ** j + 1)) ** 3):
                bad += 1
    print(f"eps={eps}: tested={tot} violations={bad}")
