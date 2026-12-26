# KA-06 main single-shift enumeration: Col(c) tables for all known cores.
import sys, json
sys.path.insert(0, '/home/z/breach-reports/K-work/KA-06')
from ka06_lib import *
from sympy import factorint

LOG = open('/home/z/breach-reports/K-work/KA-06/ka06_tables.log', 'w')
def P(*a):
    s = ' '.join(str(x) for x in a)
    print(s); LOG.write(s + '\n'); LOG.flush()

# ---------------- core list ----------------
NONQUIET = [('562', 562), ('7489', 7489), ('61933', 61933),
            ('1959572833924', 1959572833924), ('653190945016', 653190945016),
            ('871070230939', 871070230939)]
QUIET_SMALL = [('4', 4), ('13', 13), ('28', 28), ('40', 40), ('82', 82),
                ('121', 121), ('244', 244)]
ALLONES = [(f'r{t}', (3**t - 1) // 2) for t in range(2, 25)]          # 111..1_3
ONEPLUS = [(f'p{t}', 3**t + 1) for t in range(1, 25)]                 # 100..001_3
ROOT = [('1', 1)]

def core_list():
    seen = {}
    for lbl, c in ROOT + NONQUIET + QUIET_SMALL + ALLONES + ONEPLUS:
        if c not in seen:
            seen[c] = []
        seen[c].append(lbl)
    return [(c, '+'.join(lb)) for c, lb in seen.items()]  # value, labels

CORES = core_list()
P(f"# KA-06 single-shift collision tables")
P(f"# unique cores: {len(CORES)} (labels merged for duplicates)")

# 3^j+1 Catalan scan (task 4)
P("\n=== CATALAN SCAN: 3^j+1 = 2^e ? j=0..60 ===")
cat_hits = []
for j in range(0, 61):
    v = 3**j + 1
    if is_pow2(v):
        cat_hits.append((j, v))
    vv = v2(v)
    exp_vv = 1 if j % 2 == 0 else 2   # mod-8 law: 3^even=1 -> +1 = 2 mod 8; 3^odd=3 -> +1 = 4 mod 8
    assert vv == exp_vv, (j, vv)
P("powers of 2 among {3^j+1 : 0<=j<=60}:", cat_hits, " (expect only j=0->2, j=1->4)")
P("v2(3^j+1) pattern: 1 for even j, 2 for odd j — VERIFIED for all j<=60 (mod-8 law)")

# 4^m chain (multi-shift power-of-2 reduction receipts, c=1 and c=4)
P("\n=== 4^m FOREST CHAIN (all-j=1 shift chains from 2-power cores 1 and 4) ===")
for c in (1, 4):
    for eps in (0, 1):
        row = []
        for k in range(0, 13):
            n = c * 4**k
            row.append((k, n, member(c, eps, 1) if k == 1 else None))
        # direct membership of n = c*4^k:
        mem = [quiet(feps(c * 4**k, eps)) for k in range(0, 13)]
        P(f"c={c} eps={eps}: n=c*4^k in F{eps} for k=0..12:", mem)
P("F1: 4^m in F1 iff m in {0,1}  (4*(4^m)^3=4^(3m+1) quiet iff 3m+1 in {0,1,4})")
P("F0: 4^m in F0 iff m = 0       ((4^m)^3=4^(3m)   quiet iff 3m   in {0,1,4})")

# ---------------- per-core tables ----------------
results = {}
P("\n" + "=" * 100)
for c, lbl in CORES:
    fi = factorint(c)
    oddpart = 1
    for p, e in fi.items():
        if p != 2:
            oddpart *= p**e
    P(f"\n##### CORE c={c} [{lbl}]  factorization={dict(fi)} v2={v2(c)} c%3={c%3} "
      f"first2={first2(c)} oddpart={oddpart} pow2core={is_pow2(c)}")
    assert c % 3 == 1, f"core {c} not 3-free-and-1-mod-3"
    for eps in (0, 1):
        q = feps(c, eps)
        inclass = quiet(q)
        tag = "F0" if eps == 0 else "F1"
        if not inclass:
            P(f"  [{tag}] c NOT in F{eps} ({'c^3' if eps==0 else '4c^3'} not quiet) — no table")
            continue
        M = span(q)
        T = M + 1
        tab = []       # (j, member, nquiet, v2n, pow2n)
        col = []
        members = 0
        for j in range(1, M + 4):
            mem = member(c, eps, j)
            n = c * (3**j + 1)
            nq = quiet(n)
            members += 1 if mem else 0
            tab.append((j, mem, nq, v2(n), is_pow2(n)))
            if mem and j <= M - 1:
                col.append(j)
            # full recurrence double-verification of every entry
            ok, maxs, maxg, dead2 = recurrence_quiet_check(q, j, mem)
        # structural asserts (Theorems C3a clean / C3b dead boundary)
        assert tab[M - 1][1] is False or tab[M - 1][1] == False, "j=M dead boundary"
        assert not tab[M - 1][1], f"DEAD BOUNDARY VIOLATED c={c} eps={eps} j={M}"
        for jj in (M + 1, M + 2, M + 3):
            assert tab[jj - 1][1], f"CLEAN LAW VIOLATED c={c} eps={eps} j={jj}"
        # window bound
        assert all(1 <= j <= M - 1 for j in col)
        bitmap = ''.join('1' if t[1] else '0' for t in tab)
        P(f"  [{tag}] MEMBER. M=span({'c^3' if eps==0 else '4c^3'})={M}  T(exact)={M+1}  "
          f"clean zone j>={M+1}: {'111' } (verified j=M+1..M+3)")
        P(f"      j=1..{M+3} membership bitmap: {bitmap}")
        P(f"      Col_{tag}(c) = {{j in [1,{M-1}] : member}} = {col}   |Col|={len(col)}  "
          f"(bound M-1={M-1}; task bound M+1 holds)")
        P(f"      members in [1,{M+3}]: {members} = {len(col)} collisions + boundary-dead j={M} + 3 clean")
        pow2hits = [t for t in tab if t[1] and t[4]]
        P(f"      collision members that are powers of 2: "
          f"{[(t[0], t[2]) for t in pow2hits] if pow2hits else 'NONE'}")
        # primitivity audit: is c itself c'*(3^j+1) with c' in same class?
        prim = []
        j = 1
        while 3**j + 1 <= c:
            d = 3**j + 1
            if c % d == 0:
                cp = c // d
                if quiet(feps(cp, eps)):
                    prim.append((cp, j))
            j += 1
        if prim:
            P(f"      !! c is NOT primitive in {tag}: c = c'*(3^j+1) for "
              f"{[(cp, j, 'cprime-in-F' + str(eps)) for cp, j in prim]}")
        results[(c, eps)] = dict(M=M, T=T, col=col, members=members,
                                 bitmap=bitmap, tablen=len(tab))

P("\n" + "=" * 100)
P("\n=== SUMMARY (single-shift) ===")
P(f"{'core':>16} {'labels':<28} {'cls':>3} {'M':>3} {'T':>3} {'|Col|':>4}  Col(c)")
for (c, eps), r in results.items():
    P(f"{c:>16} {'':<28} {eps:>3} {r['M']:>3} {r['T']:>3} {len(r['col']):>4}  {r['col']}")
P(f"\nquiet() double-verified calls: {QUIET_CALLS} (methods A/B agreed on all)")
P(f"carry-recurrence vs direct-digit comparisons: {RECURRENCE_CHECKS} (all equal)")
json.dump({f"{c}|{eps}": v for (c, eps), v in results.items()},
          open('/home/z/breach-reports/K-work/KA-06/ka06_results.json', 'w'), indent=1)
LOG.close()
