# A14 part 4 — ADVERSARIAL audit of the five-of-nine certification / per-class
# quiet-parent languages L(s, class mod 27), s <= 6: which classes are KILLED (empty
# language) vs NON-EMPTY (the honest risk), + the A-affine child-bank transducer runs.
# Objects (independent reimplementation of GSTGraphV2OmegaWaveLaw.lean):
#   Q_s(u) = omegaCutWord s u = (4^(3^s u) - 1)/3^(s+1)   (normalized sheet; shadow 4^m,
#            m = 3^s u  <=>  Q_s(u) has no digit 2 anywhere)
#   guardF = omegaShadowTailF clauses (head {4,7} s>=1 / {1} s=0, sheet gate, clauses B/C,
#            s=0 all-depth row clause [bounded J0], tower clauses)
#   quiet tree: level n = residues u mod 3^(n+1), head, Q_s(u) rows 0..n quiet (nested).
import random
from collections import Counter, defaultdict

def Qs(s, u, N):
    """Q_s(u) mod 3^N"""
    M = 3**(N + s + 1)
    return ((pow(4, (3**s) * u, M) - 1) // 3**(s + 1)) % 3**N

def rowQ(s, u, j):
    return (Qs(s, u, j + 1) // 3**j) % 3

def lte_coeff(s):
    return (4**(3**s) - 1) // 3**(s + 1)

# cross-check against i25_lib (independent implementation, same objects)
import sys
sys.path.insert(0, '/home/z/my-project/swarm')
from i25_lib import Q_mod, rowQ as rowQ25
ok = all(Qs(s, u, N) == Q_mod(s, u, N) for s in range(0, 5) for u in [1, 4, 7, 10, 13, 22, 100, 941]
         for N in range(1, 8))
ok2 = all(rowQ(s, u, j) == rowQ25(s, u, j) for s in range(0, 4) for u in [1, 4, 7, 13, 22, 58, 121] for j in range(0, 9))
print(f"[4a] independent Q_s implementation vs i25_lib: {ok}; rowQ vs i25: {ok2}")

HEADS = {4, 7}
def guardF_core(s, core, J0=30):
    """omegaShadowTailF clauses for K = 3^s * core (core = unit); None if killed."""
    if core % 3 == 0: return None
    if core % 9 == 4: pass
    elif s == 0 and core % 9 == 1: pass
    elif 1 <= s and core % 9 == 7: pass
    else: return None
    if not (Qs(s, core, s + 2) < 2 * 3**(s + 1)): return None       # clause A (sheet gate)
    L = lte_coeff(s)
    if 1 <= s and core % 9 == 4:
        if not (3**(s + 2) <= (L * core) % 3**(s + 3)): return None  # clause B
    if 1 <= s and core % 9 == 7:
        r = (L * core) % 3**(s + 3)
        if not (r < 3**(s + 2) or 2 * 3**(s + 2) <= r): return None  # clause C
    if s == 0:
        for j in range(2, J0 + 1):
            if not (Qs(0, core, j + 1) < 2 * 3**j): return None      # all-depth row clause (bounded)
    for k in range(3, s + 2):
        if not ((L * core) % 3**k < 2 * 3**(k - 1)): return None     # tower
    return (s, core)

# ---------------- quiet tree per s ----------------
NMAX = {1: 13, 2: 13, 3: 13, 4: 13, 5: 12, 6: 12}
trees = {}
for s in range(1, 7):
    n0 = s + 2                                   # root: guard sheet window rows 0..s+2
    mod = 3**(n0 + 1)
    root = [u for u in range(mod) if u % 9 in HEADS
            and all(rowQ(s, u, j) != 2 for j in range(0, n0 + 1))]
    levels = {n0: root}
    for n in range(n0, NMAX[s]):
        nxt = []
        pw = 3**(n + 1)
        for u in levels[n]:
            for t in range(3):
                u2 = u + t * pw
                if rowQ(s, u2, n + 1) != 2:       # rows 0..n inherited
                    nxt.append(u2)
        levels[n + 1] = nxt
    trees[s] = levels
    print(f"[4b] s={s}: quiet-tree level sizes (root n={n0}): "
          + " ".join(f"n{n}:{len(v)}" for n, v in sorted(levels.items())))

# ---------------- per-class kill table ----------------
print("\n[4c] PER-CLASS TABLE (s, class c = u mod 27): quiet-parent language status.")
print("     killed@n = class has 0 quiet-tree survivors at level n (nested: stays dead);")
print("     alive@N  = survivors at deepest level (HONEST RISK).")
kill_depth = {}
alive = {}
for s in range(1, 7):
    lev = trees[s]
    row = {}
    for c in range(27):
        if c % 3 == 0 or c % 9 not in HEADS:
            row[c] = ('nonhead/guard', None)
            continue
        status = None
        for n in sorted(lev):
            cnt = sum(1 for u in lev[n] if u % 27 == c)
            if cnt == 0:
                status = ('killed', n)
                break
        if status is None:
            n = max(lev)
            status = ('ALIVE', (n, sum(1 for u in lev[n] if u % 27 == c)))
        row[c] = status
    kill_depth[s] = row
    for c in range(27):
        if c % 9 in HEADS and c % 3 != 0:
            st, info = row[c]
            tag = f"{st}@{info}" if st == 'killed' else f"{st} depth {info[0]} ({info[1]} u's)"
            print(f"     s={s} class {c:>2}: {tag}")

# ---------------- guard pass counts (complete residue system) ----------------
print("\n[4d] guard (omegaShadowTailF) pass counts per class over u mod 3^(s+3) (complete):")
for s in range(1, 7):
    mod = 3**(s + 3)
    cnt = Counter()
    for u in range(1, mod):
        if u % 3 == 0: continue
        if guardF_core(s, u) is not None:
            cnt[u % 27] += 1
    tot = sum(cnt.values())
    print(f"     s={s}: guard-passing units {tot} of {2*3**(s+2)}; by class mod 27: "
          f"{dict(sorted(cnt.items()))}")

# ---------------- five-of-nine: two-cut children ----------------
print("\n[4e] FIVE-OF-NINE (two cuts): parents quiet through row n, children u+t*3^(n+1)+t'*3^(n+2)")
print("     quiet through row n+2; count survivors of the 9 (claim: <= 5; single-cut <= 2).")
for s in range(1, 7):
    n = s + 1                                     # guard clause-A frontier
    mod = 3**(n + 1)
    pars = [u for u in range(mod) if u % 9 in HEADS
            and all(rowQ(s, u, j) != 2 for j in range(0, n + 1))]
    c2 = Counter(); c1 = Counter()
    for u in pars:
        k = 0
        for t in range(3):
            for tp in range(3):
                u2 = u + t * 3**(n + 1) + tp * 3**(n + 2)
                if all(rowQ(s, u2, j) != 2 for j in range(0, n + 3)):
                    k += 1
        c2[k] += 1
        k1 = sum(1 for t in range(3)
                 if all(rowQ(s, u + t * 3**(n + 1), j) != 2 for j in range(0, n + 2)))
        c1[k1] += 1
    print(f"     s={s} (n={n}, {len(pars)} parents): two-cut-of-9 dist {dict(sorted(c2.items()))}"
          f" (max {max(c2)}); single-cut-of-3 dist {dict(sorted(c1.items()))} (max {max(c1)})")

# ---------------- transducer: child banks for the surviving classes ----------------
print("\n[4f] A-AFFINE CHILD-BANK TRANSDUCER on surviving classes:")
print("     child exponent m' = 3^(s+1)*n, n = (u-1)/3; child sheet 4^m' quiet <=> Q_{s+1}(n) quiet.")
print("     bank check: 4^m' mod 3^K == Ainv*(4^m mod 3^K) mod 3^K (A = 4^(3^s)); child head: n%9.")
for s in range(1, 6):
    lev = trees[s]; n = max(lev)
    A = 4**(3**s)
    byc = defaultdict(list)
    for u in lev[n]:
        byc[u % 27].append(u)
    for c in sorted(byc):
        us = byc[c]
        childclasses = Counter()
        minfirst2 = 999; quietchild = 0; bank_ok = True
        J = min(n, 12)
        for u in us:
            nc = (u - 1) // 3
            childclasses[nc % 27] += 1
            # child quiet through J rows of Q_{s+1}(nc):
            f2 = next((j for j in range(0, J + 1) if rowQ(s + 1, nc, j) == 2), None)
            if f2 is None:
                quietchild += 1
            else:
                minfirst2 = min(minfirst2, f2)
            # bank spot check (first few u)
            if bank_ok and u == us[0]:
                m = 3**s * u; mp = 3**(s + 1) * nc
                for K in range(1, min(n + 2, 15)):
                    if pow(4, mp, 3**K) != (pow(A, -1, 3**K) * pow(4, m, 3**K)) % 3**K:
                        bank_ok = False
        nxt = ', '.join(f"{k}:{v}" for k, v in sorted(childclasses.items()))
        print(f"     s={s} class {c:>2} ({len(us)} u's at depth {n}): child classes mod 27 {{{nxt}}}; "
              f"child quiet through Q-rows<={J}: {quietchild}/{len(us)}; "
              f"min child first-2 row: {minfirst2 if minfirst2 < 999 else None}; bank Ainv check: {bank_ok}")

# ---------------- s=0 lane (sampled; all-depth row clause) ----------------
print("\n[4g] s=0 lane (HFTAIL residual core classes {1,4} mod 9): sampled guard+quiet (u<2^21):")
random.seed(0xA14D)
for c in [1, 4, 10, 13, 19, 22]:
    g = q = 0
    exq = None
    for _ in range(3000):
        u = c + 27 * random.randint(0, (2**21) // 27)
        if guardF_core(0, u, J0=40) is not None: g += 1
        if all(rowQ(0, u, j) != 2 for j in range(0, 45)): q += 1; exq = u
    print(f"     class {c:>2}: guard passes {g}/3000, quiet-through-45-rows {q}/3000"
          + (f" e.g. u={exq}" if exq else ""))
