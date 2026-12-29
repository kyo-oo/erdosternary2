#!/usr/bin/env python3
# ka03_classify.py — KA-03 tasks 2 & 4: factor every F1 member to 3^27, GT-ancestry,
# closure-law coverage, unexplained list, collision (small-j) product census.
import sys, time, json
sys.path.insert(0, "/home/z/breach-reports/K-work/KA-03")
from ka03_lib import P3, quiet, tri, span, first2, digs, quiet_trit_scan
from sympy import factorint

LOG = open("/home/z/breach-reports/K-work/KA-03/classify.log", "w")
def log(*a):
    print(*a, flush=True)
    print(*a, file=LOG, flush=True)

t0 = time.time()
B27 = P3[27]
FALS = 871070230939

cores = [int(x) for x in open("/home/z/breach-reports/K-work/KA-03/cores27.txt")]
assert len(cores) == 133
# all members = core * 3^a < 3^27
members = set()
for u in cores:
    v = u
    while v < B27:
        members.add(v)
        v *= 3
members = sorted(members)
assert len(members) == 1217
log(f"cores: {len(cores)}, members: {len(members)}")

# ---------- base families ----------
ONES = {1}
t = 1
while (P3[t]-1)//2 < B27:
    ONES.add((P3[t]-1)//2); t += 1
ONEPLUS = {3**k + 1 for k in range(3, 27) if 3**k + 1 < B27}
log(f"ONES base family (t=1..{t-1}): {len(ONES)} values")
log(f"ONEPLUS base family (t=3..26): {len(ONEPLUS)} values")
# sanity: all bases are members
for b in sorted(ONES | ONEPLUS | {FALS}):
    assert b in members or b >= B27, b
assert FALS in cores

# ---------- task 2: factor every member ----------
fact = {}
for m in members:
    v3 = 0
    x = m
    while x % 3 == 0:
        x //= 3; v3 += 1
    fact[m] = (v3, factorint(x))   # (a, factorization of 3-free part)
log(f"factored all {len(members)} members (sympy factorint) [{time.time()-t0:.0f}s]")
# factor the falsifier's own factors
from sympy import isprime
assert factorint(FALS) == {254731: 1, 3419569: 1}
assert isprime(254731) and isprime(3419569)
log("falsifier 871070230939 = 254731 * 3419569 (both prime): VERIFIED")

# ---------- classification / closure law (task 4) ----------
bases = sorted(ONES | ONEPLUS | {FALS})
baseclass = {}
for b in ONES:  baseclass[b] = "ONES"
for b in ONEPLUS: baseclass[b] = "ONEPLUS"
baseclass[FALS] = "FALSIFIER"

memo = {}
def explain(m):
    """Return (base, [j1..jk]) with m = base * prod (3^ji+1) (3-free part), or None."""
    if m in memo: return memo[m]
    res = None
    if m in baseclass:
        res = (baseclass[m], [])
    else:
        for j in range(1, 28):
            d = P3[j] + 1
            if d > m: break
            if m % d == 0:
                sub = explain(m // d)
                if sub is not None:
                    res = (sub[0], sorted(sub[1] + [j]))
                    break
    memo[m] = res
    return res

rows = []
unexplained = []
cls_count = {}
for m in members:
    v3, f = fact[m]
    e = explain(m // 3**v3)
    if e is None:
        unexplained.append(m)
        cls = "UNEXPLAINED"
    else:
        cls = e[0] + ("*3^a" if v3 else "")
        # family label for member: base class
        cls = e[0]
    cls_count[e[0] if e else "UNEXPLAINED"] = cls_count.get(e[0] if e else "UNEXPLAINED", 0) + 1
    rows.append((m, v3, f, e))

log("\n=== TASK 4: closure coverage ===")
log(f"bases = ONES(t<=27) U ONEPLUS(3<=t<=26) U {{falsifier}}: {len(bases)} bases")
log(f"members explained: {len(members)-len(unexplained)} / {len(members)}")
log(f"UNEXPLAINED members: {len(unexplained)}")
for m in unexplained:
    v3, f = fact[m]
    log(f"  UNEXPLAINED: {m} = 3^{v3} * {f}  trits={tri(m)}")
log(f"class histogram over 1217 members: {cls_count}")

# core-level view
corecls = {}
for u in cores:
    e = explain(u)
    corecls[u] = e[0] if e else "UNEXPLAINED"
cc = {}
for u in cores: cc[corecls[u]] = cc.get(corecls[u], 0) + 1
log(f"core class histogram over 133 cores: {cc}")

# formal cores: members not = c'*(3^j+1) with c' an F1 MEMBER
member_set = set(members)
formal_cores = []
for u in cores:
    isformal = True
    for j in range(1, 28):
        d = P3[j] + 1
        if d > u: break
        if u % d == 0 and (u // d) in member_set:
            isformal = False; break
    if isformal:
        formal_cores.append(u)
log(f"\nformal cores (no (3^j+1) divisor with F1 quotient): {len(formal_cores)}")
for u in formal_cores:
    log(f"  formal core {u} class={corecls[u]} factors={factorint(u)}")

# ---------- collision census: closure products that are NOT members ----------
prodset = set()
from collections import deque
def gen_products(base):
    """All products base * prod(3^j+1) < 3^27 (any multiset of shifts j>=1)."""
    seen = {base}
    dq = deque([base])
    while dq:
        x = dq.popleft()
        prodset.add(x)
        for j in range(1, 28):
            d = P3[j] + 1
            nx = x * d
            if nx < B27 and nx not in seen:
                seen.add(nx); dq.append(nx)
for b in bases:
    if b < B27:
        gen_products(b)
log(f"\nclosure products < 3^27 (bases x any multiset of (3^j+1), j>=1): {len(prodset)}")
inF1 = {p for p in prodset if p in member_set}
colls = sorted(prodset - member_set)
log(f"  products that ARE F1 members: {len(inF1)}")
log(f"  products that are NOT members (small-j collisions): {len(colls)}")
log(f"  members NOT expressible as products: {len(member_set - prodset)} (should equal unexplained)")
log("  sample collisions (product, first bad trit position of 4n^3): "
    f"{[(x, quiet_trit_scan(4*x*x*x)) for x in colls[:8]]}")

# smallest collisions
log(f"  smallest 15 collisions: {colls[:15]}")

json.dump({
    "cores": cores, "members": members,
    "unexplained": unexplained,
    "class_hist_members": cls_count,
    "core_class": {str(k): v for k, v in corecls.items()},
    "formal_cores": formal_cores,
    "products_in_F1": len(inF1), "collisions": len(colls),
}, open("/home/z/breach-reports/K-work/KA-03/classify.json", "w"))
with open("/home/z/breach-reports/K-work/KA-03/members_annotated.tsv", "w") as f:
    f.write("member\tv3\tfactorization_3free\tbase_class\tshift_js\n")
    for m, v3, fa, e in rows:
        fs = "*".join(f"{p}^{e2}" if e2 > 1 else f"{p}" for p, e2 in sorted(fa.items()))
        f.write(f"{m}\t{v3}\t{fs}\t{e[0] if e else 'UNEXPLAINED'}\t{e[1] if e else ''}\n")
log(f"\nclassify total time {time.time()-t0:.0f}s")
