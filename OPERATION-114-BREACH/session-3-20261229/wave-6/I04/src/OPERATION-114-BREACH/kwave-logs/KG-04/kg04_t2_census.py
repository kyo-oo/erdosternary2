# kg04_t2_census.py — TASK 2 (census part): INDEPENDENT regeneration of the F-member
# censuses (my own implementation), then the GROUND-NECESSITY EXPERIMENT on every member.
#   usage: kg04_t2_census.py <F> <TMAX> <tag>     F=1 -> F0 (n^3 quiet), F=4 -> F1 (4n^3 quiet)
# Growth law (Theorem A, all-or-nothing form): children r, r+3^t, r+2*3^t of a survivor
# mod 3^t share digit t of F*r^3 (cross terms start at column t+1), so the parent's digit t
# decides the whole class; |S_t| = 3*2^(t-2).
# Cores: u in S_TMAX with F*u^3 FULLY quiet.  Members < 3^TMAX: 3^a * u.
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KG-04")
from array import array
from kg04_lib import quiet, first2, v3, digs, tdig, seed_identity, tri

F = int(sys.argv[1]); TMAX = int(sys.argv[2]); tag = sys.argv[3]
t0 = time.time()
B = 3 ** TMAX

S = array('q', [1])
for t in range(1, TMAX):
    p3 = 3 ** t
    new = array('q')
    ap = new.append
    for r in S:
        if (F * r * r * r // p3) % 3 <= 1:
            ap(r); ap(r + p3); ap(r + 2 * p3)
    S = new
    if t >= 1:
        assert len(S) == 3 * 2 ** (t - 1), (t, len(S))   # after step t: survivors mod 3^(t+1)
print(f"[{tag}] |S_{TMAX}| = {len(S)} (law 3*2^{TMAX-2} = {3*2**(TMAX-2)})  [{time.time()-t0:.0f}s]")

cores = []
for u in S:
    w = (F * u * u * u) // B
    while w:
        if w % 3 == 2:
            break
        w //= 3
    else:
        cores.append(u)
print(f"[{tag}] unit cores (< 3^{TMAX}, F*u^3 fully quiet): {len(cores)}  [{time.time()-t0:.0f}s]")
nq = [u for u in cores if not quiet(u)]
print(f"[{tag}] NON-QUIET unit cores: {nq}")
for u in nq:
    print(f"     {u} = {tri(u)}_3   first2={first2(u)}")

members = []
for u in cores:
    v = u
    while v < B:
        members.append(v)
        v *= 3
members.sort()
print(f"[{tag}] members < 3^{TMAX}: {len(members)}")
with open(f"t2_members_{tag}.txt", "w") as f:
    for m in members:
        f.write(f"{m}\n")

# ---- the ground-necessity experiment over the FULL member list ----
# (B) applies to non-quiet members: strip 3^a, then the window machine on the 3-free core.
nquiet_members = 0
nonquiet = []
for m in members:
    if quiet(m):
        nquiet_members += 1
    else:
        nonquiet.append(m)
print(f"[{tag}] quiet members: {nquiet_members}; NON-QUIET members: {len(nonquiet)}")
print(f"[{tag}] non-quiet members: {nonquiet}")

print(f"[{tag}] === GROUND-NECESSITY CHECK on every non-quiet member (strip v3 -> core u) ===")
bad = 0
for m in nonquiet:
    a = v3(m)
    u = m // 3 ** a
    r = seed_identity(u, F)
    assert r is not None, (m, u)
    ok = (r["law_ok"] and r["low_ok"] and r["s"] == 2 and r["a_p1"] in (1, 2))
    if not ok:
        bad += 1
    print(f"   member {m:>15} = 3^{a}*{u}: p={r['p']}, a_(p+1)={r['a_p1']}"
          f" (in {{1,2}}: {r['a_p1'] in (1,2)}), seed law exact: {r['law_ok']}, zero-carry-in: {r['low_ok']}"
          f"   {'OK' if ok else 'VIOLATION'}")
assert bad == 0, bad

# inheritance on the primitive-core clean families (c*(3^j+1), clean j) — all non-quiet members:
fam_ok = 0
FAM = {1: [(562, 1), (7489, 1), (61933, 1)], 4: [(871070230939, 4)]}
if F in FAM:
    for c, mm in FAM[F]:
        p = first2(c)
        r0 = seed_identity(c, mm)
        for j in range(1, 60):
            m = c * (3 ** j + 1)
            if m >= B:
                break
            if quiet(F * m ** 3 if F == 4 else m ** 3):
                r = seed_identity(m, mm)
                assert r is not None and r["law_ok"] and r["low_ok"] and r["a_p1"] in (1, 2)
                assert r["p"] == p and r["a_p1"] == r0["a_p1"] and r["n0"] == r0["n0"]
                fam_ok += 1
    print(f"[{tag}] clean-family inheritance (same n0, same a_(p+1) as core): {fam_ok} members OK")
print(f"[{tag}] total elapsed {time.time()-t0:.0f}s")
print(f"[{tag}] ALL CHECKS: PASS")
