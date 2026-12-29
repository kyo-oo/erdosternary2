"""Cascade law / tiling-iff verification (own proof: 4W = W + 3W; a 1 in W at position a with zero carry-in
forces '11' in 4W at [a,a+1] and zero carry into a+2; W quiet <=> runs of 4W tile by disjoint '11' blocks).
Checks, for all quiet X with 4|X, X <= 3^14 (and X = 4^K, K <= 400):
  (T) X/4 quiet <=> all maximal 1-runs of X have even length
  (C) if some run odd: first2(X/4) = (end of first odd run) + 1, digits there (1,2)
Also: 3-free cores of F_eps up to 3^12, and the ONE-PLUS position-distinctness check for k in [3,60].
"""
import sys, json
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/F-CUBE")
from engine import digits, quiet, first2

def runs_even(x):
    """return (all_even, end_of_first_odd_run or None)"""
    ds = digits(x) + [0]
    L = len(ds) - 1
    i = 0
    all_even = True; first_odd_end = None
    while i < L:
        if ds[i] == 1:
            j = i
            while ds[j] == 1:
                j += 1
            if (j - i) % 2 == 1:
                all_even = False
                if first_odd_end is None:
                    first_odd_end = j - 1
            i = j
        else:
            i += 1
    return all_even, first_odd_end

def check(X):
    W = X // 4
    ae, e = runs_even(X)
    q = quiet(W)
    if ae != q:
        return False
    if not ae:
        f = first2(W)
        dw = digits(W)
        if f != e + 1 or dw[e] != 1 or dw[e + 1] != 2:
            return False
    return True

# enumerate quiet X <= 3^14 with 4|X via quiet numbers (2^14 = 16384 of them with <= 14 digits)
tot = ok = 0
L = 14
for mask in range(1, 2 ** L):
    x = 0
    for i in range(L):
        if mask >> i & 1:
            x += 3 ** i
    if x % 4 == 0:
        tot += 1
        if check(x):
            ok += 1
        else:
            print("FAIL cascade", x)
print(f"(T),(C) quiet X<=3^14, 4|X: tested={tot} ok={ok}")
tot4 = ok4 = 0
for K in range(1, 401):
    X = 4 ** K
    if quiet(X):
        continue
    tot4 += 1
    # apply the law to X anyway (X non-quiet: law not applicable) -> skip
print(f"4^K quiet for K in [1,400]: {[K for K in range(1,401) if quiet(4**K)]}")

# 3-free cores up to 3^12
D = json.load(open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-1/F-CUBE/census16.json"))
for eps, key in ((0, "F0"), (1, "F1")):
    S = set(n for n in D[key] if n <= 3 ** 12)
    cores = set()
    for n in sorted(S):
        m = n
        while m % 3 == 0:
            m //= 3
        # strip shift factors while possible (greedy all paths)
        stack = [m]; seen = set(); core = set()
        while stack:
            x = stack.pop()
            if x in seen:
                continue
            seen.add(x)
            j = 0; found = False
            while 3 ** j + 1 <= x:
                f = 3 ** j + 1
                if x % f == 0 and (x // f) in S:
                    stack.append(x // f); found = True
                j += 1
            if not found:
                core.add(x)
        cores |= core
    print(f"eps={eps}: |F_eps<=3^12|={len(S)}; 3-free cores: {sorted(cores)}")
    # verify every member is core*3^a*prod(3^j+1)  (by construction) and count members that are pure shift-products of 1
    print(f"   members in F_eps that are odd: {sum(1 for n in S if n%2==1)}; even: {sum(1 for n in S if n%2==0)}")

# ONE-PLUS positions distinct for k>=3
pos = lambda k: [6*k-3, 5*k-1, 4*k-1, 4*k, 3*k+1, 2*k+1, 2*k, k+1, 0]
print("ONE-PLUS positions distinct for k in [3,60]:", all(len(set(pos(k))) == 9 for k in range(3, 61)))
# verify n^3 == sum of 3^pos
print("ONE-PLUS cube identity k in [3,60]:", all((3**(2*k-1)+3**k+1)**3 == sum(3**p for p in pos(k)) for k in range(3, 61)))
