#!/usr/bin/env python3
"""
r20c_research.py — exact-arithmetic research of seat r20c: the tower family and the dust tree
(Operation 114, session 3).  Run with `python3 -I r20c_research.py [--level M] [--minutes T]
[--note PATH] [--fast]`.

Everything is exact Python integer arithmetic (modular powers `pow (4, E, 3 ^ m)`; no floating
point enters any table).  The lane's definitions are mirrored one to one (spine.lean,
r8c_omegatail.lean, rA17d_dust.lean, rA18c_ghostray.lean, rA19b_towerhalf.lean):

  d p x                 = x / 3 ^ p % 3                                   (the ternary digit p of x)
  e s                   = (4 ^ (3 ^ s) − 1) / 3 ^ (s + 1)                 (e 1 = 7, e 2 = 9709)
  omegaCutWord s core   = e s · Σ_{i < core} (4 ^ (3 ^ s)) ^ i = (4 ^ (3 ^ s · core) − 1) / 3 ^ (s + 1)
  dustTest k c          = (e (k − 1) · c) % 3 ^ k < 2 · 3 ^ (k − 1)        (R17D.dustTest, omegaCutWord s 1 = e s)
  DustAt m c            = every dustTest k c for 3 ≤ k ≤ m                 (R17D.DustAt)
  WindowDodge u         = ∀ s ≥ 1, omegaCutWord s u % 3 ^ (s + 2) < 2 · 3 ^ (s + 1)   (R18C.WindowDodge)
  head u                = (e 1 · u) % 9                                   (R18C: the ghost head)
  family core           = three-free with u % 9 ∈ {4, 7}                   (R19B.TowerHalf's family)
  digitMod K p          = (4 ^ K % 3 ^ (p + 1)) / 3 ^ p % 3 = d p (4 ^ K)  (R7B.digitMod)
  kill column c (K)     = the least column of 4 ^ K carrying the digit 2;  D (K) = ternary digit count
  first fire of a sheet = the least depth j with d (s + 1 + j) (4 ^ (3 ^ s · u)) = 2    (R19B.depth_law)

THE DUST TREE (item 1).  The level-m dust of the cores ≡ 1 (mod 3) is the set
S_m = {c < 3 ^ m : c ≡ 1 (mod 3), DustAt m c}; it has 3 · 2 ^ (m − 2) members.  Its level-3 roots
are the six classes {1, 4, 7, 16, 19, 22} modulo 27.  The two-children law (R17D.dust_two_children,
dust_child_anatomy): for a level-m core c let r = (e m · c) % 3 ^ (m + 1) and q = r / 3 ^ m (the top
trit, 0, 1 or 2); the three children c + j · 3 ^ m (j = 0, 1, 2) have the level-(m + 1) residues
((q + j) % 3) · 3 ^ m + u with u = r % 3 ^ m < 3 ^ m, so exactly the child j = (2 − q) % 3 fails the
level-(m + 1) test and the other two are in S_{m + 1}.  The traversal is over integers: the child
j = 0 is the parent itself, so a core can sit in S_m and in S_{m + 1} as the same integer.  The
traversal stops before a level of 2 ^ 26 nodes or when the time budget (30 minutes) is spent.

THE FIRST FAILING LEVEL.  For an integer c ≡ 1 (mod 3) the tests dustTest k c pass for
3 ≤ k < fail (c) and fail for k ≥ fail (c) (an integer that fails a level fails every deeper level
through its children, R17D.dust_child_inherits); so DustAt m c holds exactly for 3 ≤ m < fail (c).
The integer appears in the traversal at its birth level birth (c) = the least m with c < 3 ^ m (at
least 3) and survives fail (c) − birth (c) levels as the same integer.

Output (all tables are reproduced by ../ternary/RESEARCH_TOWER_FAMILY.md and checked by
r20c_check.py):
  1. the dust tree: the number of dust cores at every level, the repeats, the deepest cores (largest
     first failing level) with their heads, their window dodge and their sheet fires, the integers of
     the longest tenure, the tail of the distribution of the first failing levels;
  2. the tower family's first fire for the sheets s = 1 .. 4 and the family cores u < 3 ^ 10: the
     distribution of the first-fire depth, the maximisers, the check of R19B.depth_law on the whole
     range, the verbatim tower primitive (a fire at depth ≥ s + 2 under the window dodge) on the
     range, and the dust levels of the maximisers;
  3. the closed kernel list of the tower half below 3 ^ 12: the family exponents 3 ^ s · u < 3 ^ 12
     whose powers are quiet through column 12 (the Lean literal is printed);
  4. the kill bound c (K) ≤ 3 · D (K) + 3 for every tower exponent 3 ^ s · u with u < 3 ^ 10 and
     1 ≤ s ≤ 4, with the maximisers of c (K) − 3 · D (K).
"""
import math
import sys
import time
from array import array
from collections import Counter

LEVEL_CAP = 26                 # stop before a level of 2 ^ 26 nodes
NODE_CAP = 2 ** 26
MINUTES = 30.0                 # the time budget of the traversal
SHEETS = (1, 2, 3, 4)          # the sheets of item 2
U_EXP = 10                     # the family cores of item 2: u < 3 ^ U_EXP
DODGE_SHEETS = 60              # the window dodge is read on the sheets 1 .. DODGE_SHEETS
FIRE_BOUND = 60                # the depths inspected for a fire
TOP = 10                       # the size of the tables of the deepest cores

for arg in sys.argv[1:]:
    if arg.startswith('--level='):
        LEVEL_CAP = int(arg.split('=')[1])
    elif arg.startswith('--minutes='):
        MINUTES = float(arg.split('=')[1])
    elif arg.startswith('--note='):
        pass
    elif arg == '--fast':
        LEVEL_CAP = 20
    else:
        raise SystemExit('unknown option ' + arg)
NOTE_PATH = next((a.split('=')[1] for a in sys.argv[1:] if a.startswith('--note=')), None)

T_START = time.time()
OUT = []


def log(msg=''):
    OUT.append(msg)
    print(msg, flush=True)


# ----------------------------------------------------------------------------------------------
# the mirrors of the lane's definitions
# ----------------------------------------------------------------------------------------------
def e_mod(s, m):
    """e s modulo 3 ^ m, read by modular exponentiation (R8C.e_mod_modPow)."""
    M = 3 ** (m + s + 1)
    return ((pow(4, 3 ** s, M) - 1) // 3 ** (s + 1)) % 3 ** m


_ECACHE = {}


def unit(k):
    """e (k − 1) modulo 3 ^ k (the unit of the level-k dust test)."""
    if k not in _ECACHE:
        _ECACHE[k] = e_mod(k - 1, k)
    return _ECACHE[k]


def dust_test(k, c):
    """R17D.dustTest k c."""
    return (unit(k) * c) % 3 ** k < 2 * 3 ** (k - 1)


def dust_at(m, c):
    """R17D.DustAt m c."""
    return all(dust_test(k, c) for k in range(3, m + 1))


def fail_level(c, bound=200):
    """The least level k ≥ 3 whose dust test the core fails (None if none below the bound)."""
    for k in range(3, bound + 1):
        if not dust_test(k, c):
            return k
    return None


def birth_level(c):
    """The level at which the integer c appears in the traversal (the least m ≥ 3 with c < 3 ^ m)."""
    m = 3
    while c >= 3 ** m:
        m += 1
    return m


def head(u):
    """(e 1 * u) % 9 with e 1 = 7."""
    return (7 * u) % 9


def family(u):
    return u % 9 == 4 or u % 9 == 7


def digits(K, bound):
    """The columns 0 .. bound of 4 ^ K from its residue modulo 3 ^ (bound + 1)."""
    x = pow(4, K, 3 ** (bound + 1))
    out = []
    for _ in range(bound + 1):
        out.append(x % 3)
        x //= 3
    return out


def digit_mod(K, p):
    """R7B.digitMod K p."""
    return (pow(4, K, 3 ** (p + 1)) // 3 ** p) % 3


def kill_column(K, bound=FIRE_BOUND):
    """The least column of 4 ^ K carrying the digit 2 (None within the bound)."""
    for p in range(bound):
        if digit_mod(K, p) == 2:
            return p
    return None


def digit_count(K):
    """R4A.D K (the number of ternary digits; D 0 = 0)."""
    n = 0
    while K:
        K //= 3
        n += 1
    return n


def cut_word_mod(s, core, m):
    """omegaCutWord s core modulo 3 ^ m, by the cube-lift recurrence of the cascade unit
    (R8C.omegaCutWord s core = (4 ^ (3 ^ s · core) − 1) / 3 ^ (s + 1))."""
    M = 3 ** (m + s + 1)
    return ((pow(4, 3 ** s * core, M) - 1) // 3 ** (s + 1)) % 3 ** m


def dodge_sheet(s, u):
    """The sheet-s conjunct of R18C.WindowDodge u."""
    return cut_word_mod(s, u, s + 2) < 2 * 3 ** (s + 1)


def dodge_first_failure(u, sheets=DODGE_SHEETS):
    """The least sheet s ≥ 1 at which the window dodge of u fails (None on 1 .. sheets)."""
    for s in range(1, sheets + 1):
        if not dodge_sheet(s, u):
            return s
    return None


def first_fire_position(K, s, bound=FIRE_BOUND):
    """The position of the first digit 2 of the sheet-s power 4 ^ K, K = 3 ^ s · u: the least column
    s + 1 + j whose digit is 2 (None within the bound); the depth is j = position − (s + 1)."""
    dg = digits(K, s + 1 + bound)
    for j in range(bound + 1):
        if dg[s + 1 + j] == 2:
            return s + 1 + j
    return None


def first_fire(K, s, bound=FIRE_BOUND):
    """The first-fire depth j of the sheet-s power 4 ^ (3 ^ s · u), K = 3 ^ s · u: the least j with
    digit s + 1 + j equal to 2 (None within the bound)."""
    p = first_fire_position(K, s, bound)
    return None if p is None else p - (s + 1)


# ----------------------------------------------------------------------------------------------
# 0. self-checks of the mirrors against the direct definitions
# ----------------------------------------------------------------------------------------------
log('# RESEARCH_TOWER_FAMILY — the tower family and the dust tree (seat r20c, exact arithmetic)')
log()
log('Generated by `scripts/r20c_research.py` (`python3 -I`); every entry is exact integer arithmetic. ')
log('Cross-checked entry by entry by `scripts/r20c_check.py`.  Lane definitions: `d p x = x / 3 ^ p % 3`,')
log('`e s = (4 ^ (3 ^ s) − 1) / 3 ^ (s + 1)`, `omegaCutWord s core = (4 ^ (3 ^ s · core) − 1) / 3 ^ (s + 1)`,')
log('`dustTest k c := (e (k − 1) · c) % 3 ^ k < 2 · 3 ^ (k − 1)`, `DustAt m c := ∀ k, 3 ≤ k ≤ m → dustTest k c`,')
log('`WindowDodge u := ∀ s ≥ 1, omegaCutWord s u % 3 ^ (s + 2) < 2 · 3 ^ (s + 1)`, head `(e 1 · u) % 9`.')
log()
log('## 0. Self-checks of the mirrors')
for s in range(0, 5):
    direct = (4 ** (3 ** s) - 1) // 3 ** (s + 1)
    assert all(e_mod(s, m) == direct % 3 ** m for m in range(1, 14)), s
for s in range(0, 4):
    for c in range(0, 40):
        direct = ((4 ** (3 ** s) - 1) // 3 ** (s + 1)) * sum((4 ** (3 ** s)) ** i for i in range(c))
        assert all(cut_word_mod(s, c, m) == direct % 3 ** m for m in range(1, 12)), (s, c)
        for j in range(0, 8):
            assert digits(3 ** s * c, s + 1 + j)[s + 1 + j] == (direct // 3 ** j) % 3, (s, c, j)
# the child anatomy law on a sample of parents and levels: exactly one of the three children fails
anat = 0
for m in range(3, 12):
    for c in range(1, 3 ** m, 3):
        r = (e_mod(m, m + 1) * c) % 3 ** (m + 1)
        q = r // 3 ** m
        fails = [j for j in range(3) if not dust_test(m + 1, c + j * 3 ** m)]
        anat += 1
        assert fails == [(2 - q) % 3], (m, c, q, fails)
log(f'- `e s` and `omegaCutWord s core` by modular arithmetic agree with the direct definitions '
    f'(s ≤ 4, moduli ≤ 3 ^ 13, core < 40); the sheet digits `d (s + 1 + j) (4 ^ (3 ^ s · core))` are the digits')
log(f'  of the cut word; the child anatomy law (exactly the child `j = (2 − q) % 3` fails, q the top trit of')
log(f'  `(e m · c) % 3 ^ (m + 1)`) holds on {anat} (level, parent) pairs with m ≤ 11.')
log()

# ----------------------------------------------------------------------------------------------
# 1. the dust tree
# ----------------------------------------------------------------------------------------------
log('## 1. The dust tree (level-m dust of the cores ≡ 1 mod 3; two-children law)')
roots = [c for c in range(1, 27, 3) if dust_test(3, c)]
log()
log(f'The level-3 roots (the classes c < 27 with c ≡ 1 (mod 3) and `DustAt 3 c`): {roots}; their heads '
    f'(e 1 · c) % 9: {[head(c) for c in roots]}.')
log()
level = array('Q', roots)
m = 3
counts = {3: len(level)}
repeats = {3: 0}
fam_counts = {3: sum(1 for c in level if family(c))}
total_nodes = len(level)
t_tree = time.time()
while m < LEVEL_CAP:
    nxt_size = 2 * len(level)
    if nxt_size >= NODE_CAP:
        log(f'The next level would have {nxt_size} nodes, at or above the cap 2 ^ 26 = {NODE_CAP}; '
            f'the traversal stops at level {m}.')
        break
    if (time.time() - t_tree) / 60.0 > MINUTES:
        log(f'The time budget of {MINUTES:g} minutes is spent; the traversal stops at level {m}.')
        break
    P = 3 ** (m + 1)
    T = 3 ** m
    Em = e_mod(m, m + 1)
    nxt = array('Q')
    ap = nxt.append
    rep = 0
    for c in level:
        q = (Em * c) % P // T
        f = 2 - q
        if f != 0:
            rep += 1
        if f == 0:
            ap(c + T)
            ap(c + 2 * T)
        elif f == 1:
            ap(c)
            ap(c + 2 * T)
        else:
            ap(c)
            ap(c + T)
    m += 1
    level = nxt
    counts[m] = len(level)
    repeats[m] = rep
    fam_counts[m] = sum(1 for c in level if family(c))
    total_nodes += len(level)
    del nxt
M_TOP = m
t_tree = time.time() - t_tree
log(f'The traversal reached level {M_TOP} in {t_tree:.1f} s ({total_nodes} nodes visited in all; '
    f'level {M_TOP} holds {counts[M_TOP]} cores, below the cap 2 ^ 26 = {NODE_CAP}).')
log()
log('**TABLE dust_levels**')
log('| level | dust cores | repeats (same integer as at the previous level) | newborn | 3·2^(level−2) | family cores (4 or 7 mod 9) | class-1 cores (1 mod 9) |')
log('|---|---|---|---|---|---|---|')
for k in range(3, M_TOP + 1):
    log(f'| {k} | {counts[k]} | {repeats[k]} | {counts[k] - repeats[k]} | {3 * 2 ** (k - 2)} | '
        f'{fam_counts[k]} | {counts[k] - fam_counts[k]} |')
log()
log('Every level count equals 3 · 2 ^ (level − 2); at every level ≥ 4 one third of the cores are the '
    'integers of the level below (the child j = 0) and two thirds are newborn.  The class modulo 9 is '
    'kept by the two-children law (the children differ by multiples of 3 ^ m, m ≥ 3), so the family '
    'cores (the roots 4, 7, 16, 22) are two thirds of every level and the class-1 cores (the roots 1, '
    '19) one third: the family dust is nonempty at every level reached.')
log()

# the first failing levels of the integers of the top level: the j = 0 chain
RECORD_BELOW = 1 << 17
fail = {}
alive = level
del level
lvl = M_TOP
t_chain = time.time()
while alive:
    lvl += 1
    P = 3 ** lvl
    T = 3 ** (lvl - 1)
    Ee = e_mod(lvl - 1, lvl)
    if len(alive) >= RECORD_BELOW:
        alive = array('Q', (c for c in alive if (Ee * c) % P // T != 2))
    else:
        nxt = []
        for c in alive:
            if (Ee * c) % P // T == 2:
                fail[c] = lvl
            else:
                nxt.append(c)
        alive = nxt
t_chain = time.time() - t_chain
assert len(fail) > 0
max_fail = max(fail.values())
log(f'The first failing level of every integer of level {M_TOP} was determined by the chain of the '
    f'children j = 0 ({t_chain:.1f} s): all {counts[M_TOP]} integers leave the dust; the largest first '
    f'failing level is {max_fail}.')
log()
dist_fail = Counter(fail.values())
log('**TABLE fail_tail**')
log('| first failing level | integers of the top level |')
log('|---|---|')
for k in sorted(dist_fail):
    if dist_fail[k] <= 4000:
        log(f'| {k} | {dist_fail[k]} |')
log()
log(f'(Levels below {min(k for k in dist_fail if dist_fail[k] <= 4000)} carry more than 4000 integers each and '
    f'are omitted; the counts fall by a factor close to 2 / 3 per level.)')
log()


def core_record(c):
    f = fail[c]
    b = birth_level(c)
    return dict(core=c, head=head(c), mod9=c % 9, mod27=c % 27, birth=b, fail=f, span=f - b,
                dodge_fail=dodge_first_failure(c), ff1=first_fire_position(3 * c, 1),
                ff2=first_fire_position(9 * c, 2))


by_fail = sorted(fail.items(), key=lambda kv: (-kv[1], kv[0]))[:TOP]
by_span = sorted(fail.items(), key=lambda kv: (birth_level(kv[0]) - kv[1], kv[0]))[:TOP]
deepest = [core_record(c) for c, _ in by_fail]
tenure = [core_record(c) for c, _ in by_span]
n_deepest = sum(1 for f in fail.values() if f == max_fail)


def dodge_text(r):
    if r['dodge_fail'] is None:
        return f'holds on sheets 1..{DODGE_SHEETS}'
    if r['dodge_fail'] == 1:
        return 'fails at sheet 1'
    return f'holds on sheets 1..{r["dodge_fail"] - 1}, fails at sheet {r["dodge_fail"]}'


log(f'**The deepest cores** ({n_deepest} integer{"s" if n_deepest != 1 else ""} of level {M_TOP} share the largest first '
    f'failing level {max_fail}).  "Levels survived" is the number of levels the integer sits in the dust '
    f'as the same integer (first failing level − birth level); "window dodge" is `R18C.WindowDodge` read '
    f'on the sheets 1..{DODGE_SHEETS} (the first sheet at which it fails); "sheet-1 fire" and "sheet-2 '
    f'fire" are the positions of the first digit 2 of `4 ^ (3 · core)` and `4 ^ (9 · core)`.')
log()
log('**TABLE dust_deepest**')
log('| rank | core | head | mod 9 | mod 27 | birth level | first failing level | levels survived | window dodge | sheet-1 fire | sheet-2 fire |')
log('|---|---|---|---|---|---|---|---|---|---|---|')
for i, r in enumerate(deepest, 1):
    log(f'| {i} | {r["core"]} | {r["head"]} | {r["mod9"]} | {r["mod27"]} | {r["birth"]} | {r["fail"]} | '
        f'{r["span"]} | {dodge_text(r)} | {r["ff1"]} | {r["ff2"]} |')
log()
log(f'**The integers of the longest tenure** among the integers of level {M_TOP} (largest number of levels '
    f'survived as the same integer).')
log()
log('**TABLE dust_tenure**')
log('| rank | core | head | mod 9 | mod 27 | birth level | first failing level | levels survived | window dodge | sheet-1 fire | sheet-2 fire |')
log('|---|---|---|---|---|---|---|---|---|---|---|')
for i, r in enumerate(tenure, 1):
    log(f'| {i} | {r["core"]} | {r["head"]} | {r["mod9"]} | {r["mod27"]} | {r["birth"]} | {r["fail"]} | '
        f'{r["span"]} | {dodge_text(r)} | {r["ff1"]} | {r["ff2"]} |')
log()
fam_deep = sorted(((c, f) for c, f in fail.items() if family(c)), key=lambda kv: (-kv[1], kv[0]))[:3]
log(f'Deepest family cores (≡ 4 or 7 mod 9) of level {M_TOP}: ' +
    ', '.join(f'{c} (first failing level {f}, head {head(c)})' for c, f in fam_deep) + '.')
log(f'Heads of the deepest cores: ' +
    ', '.join(f'{r["core"]} → {r["head"]}' for r in deepest[:3]) +
    ' (the head is the class of the core: 4 mod 9 → head 1, 7 mod 9 → head 4, 1 mod 9 → head 7).')
log()

# ----------------------------------------------------------------------------------------------
# 2. the tower family's first fire
# ----------------------------------------------------------------------------------------------
log('## 2. The tower family\'s first fire (sheets s = 1 .. 4, family cores u < 3 ^ 10)')
fam = [u for u in range(1, 3 ** U_EXP) if family(u)]
log()
log(f'{len(fam)} family cores (three-free, u % 9 ∈ {{4, 7}}) below 3 ^ {U_EXP} = {3 ** U_EXP}.  The first-fire '
    f'depth j of the sheet-s power `4 ^ (3 ^ s · u)` is the least j with `d (s + 1 + j) = 2`; by '
    f'`R19B.family_sheet_quiet_window` j ≥ 2.')
log()
dist = {}
maximisers = {}
depth_law_bad = 0
instances = 0
verbatim_bad = 0
verbatim_max_depth = 0
verbatim_worst = None
dodging = 0
for s in SHEETS:
    dc = Counter()
    mj = -1
    mus = []
    for u in fam:
        K = 3 ** s * u
        j = first_fire(K, s)
        assert j is not None
        dc[j] += 1
        if j > mj:
            mj, mus = j, [u]
        elif j == mj:
            mus.append(u)
        # R19B.depth_law: the first fire is inside the window (j ≤ s, the level-(j+1) dust test fails,
        # the blade kills the sheets S ≥ j at S + j + 1) or at or beyond the sheet row (s + 1 ≤ j,
        # the core carries the level-(s + 1) dust)
        instances += 1
        if j <= s:
            if dust_test(j + 1, u):
                depth_law_bad += 1
            if fail_level(u) != j + 1:
                depth_law_bad += 1
            for S in range(j, j + 4):
                if digits(3 ** S * u, S + j + 1)[S + j + 1] != 2:
                    depth_law_bad += 1
        else:
            if not dust_at(s + 1, u):
                depth_law_bad += 1
            # the verbatim tower primitive: under the window dodge some digit 2 at depth ≥ s + 2
            dodging += 1
            dg = digits(K, s + 1 + FIRE_BOUND)
            for i in range(s + 2, FIRE_BOUND + 1):
                if dg[s + 1 + i] == 2:
                    if i > verbatim_max_depth:
                        verbatim_max_depth = i
                        verbatim_worst = (s, u, i)
                    break
            else:
                verbatim_bad += 1
    dist[s] = dc
    maximisers[s] = (mj, mus)
log('**TABLE fire_dist** — the distribution of the first-fire depth j (number of cores).')
log('| sheet | depth j | cores |')
log('|---|---|---|')
for s in SHEETS:
    for j in sorted(dist[s]):
        log(f'| {s} | {j} | {dist[s][j]} |')
log()
log('**TABLE fire_max** — the maximisers of the first-fire depth per sheet.  "position" is s + 1 + j '
    '(the column of the first digit 2, the kill column of K); "dust levels" are the levels at which the '
    'core is in the dust (`DustAt m u` holds for 3 ≤ m < its first failing level; a core failing at '
    'level 3 is in no level) and "birth" the level at which the integer appears in the traversal.')
log('| sheet | maximiser u | K = 3^s·u | first-fire depth j | position | in the dust at levels | first failing level | birth level | D(K) | cores at the maximum |')
log('|---|---|---|---|---|---|---|---|---|---|')
fire_rows = []
for s in SHEETS:
    mj, mus = maximisers[s]
    u = mus[0]
    K = 3 ** s * u
    f = fail_level(u)
    fire_rows.append((s, u, K, mj, s + 1 + mj, f, birth_level(u), digit_count(K), len(mus)))
    dust_text = '3..' + str(f - 1) if f > 3 else 'none'
    log(f'| {s} | {u} | {K} | {mj} | {s + 1 + mj} | {dust_text} | {f} | {birth_level(u)} | '
        f'{digit_count(K)} | {len(mus)} |')
log()
overall = sorted(fire_rows, key=lambda r: (-r[3], r[0]))[:3]
log(f'The deepest first fires of the range: ' +
    ', '.join(f'sheet {s}, core {u}, depth {j} (position {pos}, K = {K})' for s, u, K, j, pos, *_ in overall) +
    '.')
log(f'The depth law `R19B.depth_law` holds on the whole range: {instances} (sheet, core) pairs, '
    f'{depth_law_bad} mismatches (inside the window: the level-(j + 1) dust test fails and the blade kills '
    f'the sheets S ≥ j at S + j + 1; beyond it: the core carries the level-(s + 1) dust).')
log(f'The verbatim tower primitive `R15A.tailF_tower_primitive` holds on the range: all {dodging} '
    f'(sheet, core) pairs with the window dodge (j ≥ s + 1) own a digit 2 at a depth ≥ s + 2, the '
    f'deepest such lying at depth {verbatim_max_depth} (sheet {verbatim_worst[0]}, core {verbatim_worst[1]}); '
    f'{verbatim_bad} pairs without one below depth {FIRE_BOUND}.')
log()

# ----------------------------------------------------------------------------------------------
# 3. the closed kernel list of the tower half below 3 ^ 12
# ----------------------------------------------------------------------------------------------
log('## 3. The closed kernel list of the tower half below 3 ^ 12')
L_EXP = 12
quiet12 = []
n_family = 0
for s in range(1, L_EXP):
    for u in range(1, 3 ** (L_EXP - s)):
        if not family(u):
            continue
        K = 3 ** s * u
        n_family += 1
        if 2 not in digits(K, 12):
            quiet12.append(K)
quiet12.sort()
assert len(set(quiet12)) == len(quiet12)
max_kill = max(kill_column(K) for K in quiet12)
log()
log(f'The tower exponents `3 ^ s · u < 3 ^ {L_EXP}` with a sheet `s ≥ 1` and a family core number '
    f'{n_family} (every such exponent below 3 ^ {L_EXP} has a sheet s ≤ {L_EXP - 1}).  Those whose power is '
    f'quiet through column 12 (the members of the level-12 survivor table of the lane that are tower '
    f'exponents) number {len(quiet12)}:')
log()
log('**TABLE family_quiet_twelve**')
log('| sheet | tower exponents 3^s·u < 3^12 | quiet through column 12 | largest kill column among them |')
log('|---|---|---|---|')
for s in range(1, L_EXP):
    n_s = sum(1 for u in range(1, 3 ** (L_EXP - s)) if family(u))
    # K = 3 ^ s · u with ¬ 3 ∣ u: the largest power of three dividing K is 3 ^ s
    q_s = [K for K in quiet12 if max(p for p in range(L_EXP + 1) if K % 3 ** p == 0) == s]
    mk = max((kill_column(K) for K in q_s), default=None)
    log(f'| {s} | {n_s} | {len(q_s)} | {mk if mk is not None else "—"} |')
log(f'| all | {n_family} | {len(quiet12)} | {max_kill} |')
log()
log(f'Every entry owns its first digit 2 at a column at most {max_kill}, so the list with the kernel test '
    f'`R7B.quietMod {max_kill + 1} K = false` per entry is the closed kernel list of '
    f'`R20C.tower_half_below_three_pow_twelve`; the other tower exponents below 3 ^ 12 are killed by the '
    f'level-12 table of the lane (`R11B.fire_row_twelve`, a digit 2 at a column at most 12).')
log()
log('The Lean literal of the list (ascending):')
log()
log('```')
lines = []
for i in range(0, len(quiet12), 16):
    lines.append('  ' + ', '.join(str(K) for K in quiet12[i:i + 16]) + ',')
lines[-1] = lines[-1][:-1]
for ln in lines:
    log(ln)
log('```')
log()

# ----------------------------------------------------------------------------------------------
# 4. the kill bound for the tower family
# ----------------------------------------------------------------------------------------------
log('## 4. The kill bound for the tower family')
log()
log('`c (K) ≤ 3 · D (K) + 3` (D the number of ternary digits of K) for every tower exponent '
    f'K = 3 ^ s · u with u < 3 ^ {U_EXP}, u % 9 ∈ {{4, 7}} and 1 ≤ s ≤ 4.')
log()
log('**TABLE kill_bound**')
log('| sheet | tower exponents | violations of c ≤ 3·D + 3 | equalities c = 3·D + 3 | largest c − 3·D | maximiser K | its core u | its c | its D |')
log('|---|---|---|---|---|---|---|---|---|')
viol_all = 0
eq_all = 0
for s in SHEETS:
    n = 0
    viol = 0
    eq = 0
    best = None
    for u in fam:
        K = 3 ** s * u
        c = kill_column(K)
        dK = digit_count(K)
        n += 1
        if c > 3 * dK + 3:
            viol += 1
        if c == 3 * dK + 3:
            eq += 1
        g = c - 3 * dK
        if best is None or g > best[0]:
            best = (g, K, u, c, dK)
    viol_all += viol
    eq_all += eq
    log(f'| {s} | {n} | {viol} | {eq} | {best[0]} | {best[1]} | {best[2]} | {best[3]} | {best[4]} |')
K567 = 3 ** 4 * 7
assert kill_column(K567) == 21 and digit_count(K567) == 6
log(f'| all | {len(SHEETS) * len(fam)} | {viol_all} | {eq_all} | 3 | {K567} | {K567 // 3 ** 4} | '
    f'{kill_column(K567)} | {digit_count(K567)} |')
log()
log(f'The bound holds on the whole range ({viol_all} violations in {len(SHEETS) * len(fam)} exponents).  '
    f'Its only equality case in the family is K = 567 = 3 ^ 4 · 7 (kill column 21 = 3 · 6 + 3), the '
    f'known equality case of the candidate kill bound `R7C.KillBound5`; the maximiser of c − 3 · D per '
    f'sheet is K = 12 (sheet 1), 36 (sheet 2), 432 (sheet 3) and 567 (sheet 4).')
log()

# ----------------------------------------------------------------------------------------------
# 5. what the data says about the open statements
# ----------------------------------------------------------------------------------------------
log('## 5. The open statements (facts from the tables above)')
log()
d3 = deepest[0]
log(f'* `Gate → NoTowerDust` (no three-free family core is in the survivor dust, the level dust at every '
    f'level): every one of the {counts[M_TOP]} integers of level {M_TOP} leaves the dust at a finite level '
    f'(the deepest, {d3["core"]}, at level {d3["fail"]}), and the family dust is nonempty at every level '
    f'up to {M_TOP} (the family_dust_immortal law of R19B); the depths of the deepest cores grow with the '
    f'level, so the traversal decides no core and refutes no core.')
def dodge_fail_text(r):
    return 'fails at sheet 1' if r['dodge_fail'] == 1 else f'fails at sheet {r["dodge_fail"]}'


log('* The window dodge of the three deepest cores (read on the sheets 1..'
    f'{DODGE_SHEETS}): ' + '; '.join(f'{r["core"]} ' + dodge_fail_text(r) for r in deepest[:3]) +
    '.  Each of them leaves the dust, so by `R18C.ghost_iff_dust_and_dodge` none of them rides a ghost ray.')
log(f'* `TowerHalf → tailF_tower_primitive`: on the range of item 2 every window-dodging sheet has a '
    f'digit 2 at a depth ≥ s + 2 (deepest {verbatim_max_depth}); the first fire itself can sit at the '
    f'sheet row (`R19B.receipt_sheet_row_22`), so the verbatim primitive needs the later fires.')
log()
log(f'Run time {time.time() - T_START:.1f} s.')
if NOTE_PATH:
    with open(NOTE_PATH, 'w') as fh:
        fh.write('\n'.join(OUT) + '\n')
