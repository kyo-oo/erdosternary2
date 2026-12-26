# t2_zoo.py — KA-05 Task 2 (necessity direction): the small-j COLLISION zoo.
# (a) For every F0 member c <= LIM and every j in 1..40: is c*(3^j+1) in F0?
#     Classify hits: CLEAN (j >= J(c), guaranteed by law) vs SMALL-J COLLISION (j < J(c)).
# (b) RESURRECTION scan: c not in F0 (c <= LIM2) with c*(3^j+1)^3 quiet — members whose
#     shift-quotient is NOT a member. For each, test whether n has ANY clean decomposition.
# (c) F0 census to 10^7 with full descent classification (core / clean-child /
#     collision-only / divisible-no-descent).
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KA-05")
from ka05_lib import quiet, core_info, v3, first2

LIM = 200000      # F0 member enumeration bound for (a)
LIM2 = 200000     # resurrection bound for (b)
JMAX = 40

print("enumerating F0 members c <= %d ..." % LIM, flush=True)
F0 = [c for c in range(1, LIM + 1) if quiet(c**3)]
F0set = set(F0)
print(f"  |F0 members <= {LIM}| = {len(F0)}; non-quiet among them: "
      f"{[c for c in F0 if not quiet(c)][:20]}")

Jc = {c: core_info(c, "F0")["J"] for c in F0}
clean, coll = [], []
for c in F0:
    for j in range(1, JMAX + 1):
        n = c * (3**j + 1)
        if quiet(n**3):
            (clean if j >= Jc[c] else coll).append((c, j, n))
print(f"(a) F0 x j=1..40 scan: {len(F0)*JMAX} pairs tested; "
      f"{len(clean)} clean member-products (j>=J(c)); {len(coll)} SMALL-J COLLISIONS:")
for c, j, n in coll:
    print(f"      collision: {c}*(3^{j}+1) = {n} in F0 with j={j} < J({c})={Jc[c]}")
if not coll:
    print("      (none)")

print("(b) resurrection scan (c not in F0, c <= %d, j <= %d) ..." % (LIM2, JMAX), flush=True)
res = []
for c in range(1, LIM2 + 1):
    if c in F0set:
        continue
    c0 = c
    while c0 % 3 == 0:
        c0 //= 3
    if c0 % 3 == 2:      # n = c(3^j+1) == 2 mod 3 after strip => cube ends in 2 => skip
        continue
    for j in range(1, JMAX + 1):
        n = c * (3**j + 1)
        if quiet(n**3):
            res.append((c, j, n))
print(f"  resurrection hits (n = c(3^j+1) in F0 but c not in F0): {len(res)}")
cleanable = 0
for c, j, n in res:
    # does n have ANY decomposition n = c'(3^{j'}+1), c' in F0, j' >= J(c')?
    found = []
    jp = 1
    while 3**jp + 1 <= n:
        d = 3**jp + 1
        if n % d == 0:
            m = n // d
            if m in F0set and jp >= Jc[m]:
                found.append((m, jp))
        jp += 1
    if found:
        cleanable += 1
    print(f"      {c}*(3^{j}+1) = {n} in F0, c not in F0; clean decomp: {found}"
          + ("" if found else "   <== TRUE COLLISION (no clean decomp)"))
print(f"  of {len(res)} resurrection hits, {cleanable} still have a clean decomp, "
      f"{len(res)-cleanable} are TRUE collisions outside the clean forest closure")

print("(c) F0 census <= 10^7 with descent classification ...", flush=True)
LIM7 = 10**7
F07 = [c for c in range(1, LIM7 + 1) if quiet(c**3)]
F07set = set(F07)
core, cleanchild, collonly, nodesc = [], [], [], []
for n in F07:
    tags = []
    for jp in range(1, 30):
        d = 3**jp + 1
        if d > n:
            break
        if n % d == 0:
            m = n // d
            if m in F07set:
                if jp >= core_info(m, "F0")["J"]:
                    tags.append(("clean", m, jp))
                else:
                    tags.append(("coll", m, jp))
            else:
                tags.append(("nodesc", m, jp))
    if any(t[0] == "clean" for t in tags):
        cleanchild.append(n)
    elif any(t[0] == "coll" for t in tags):
        collonly.append(n)
    elif tags:
        nodesc.append(n)
    else:
        core.append(n)
print(f"  |F0 <= {LIM7}| = {len(F07)}; core(no 3^j+1 divisor): {len(core)}; "
      f"clean-child: {len(cleanchild)}; collision-only-child: {len(collonly)}; "
      f"divisible-no-descent: {len(nodesc)}")
print(f"  non-quiet F0 members <= 10^7: {[c for c in F07 if not quiet(c)]}")
print(f"  collision-only children: {collonly[:12]}")
print("T2-ZOO DONE")
