#!/usr/bin/env python3
"""
r20c_check.py — exact-arithmetic cross-check of seat r20c: every receipt of
`OPERATION-114-SESSION-3/lean/rA20c_towerdata.lean` and every table entry of
`OPERATION-114-SESSION-3/scripts/ternary/RESEARCH_TOWER_FAMILY.md`
(run with `python3 -I r20c_check.py [--fast] [--note PATH] [--lean PATH]`).

The research script `r20c_research.py` computes its tables with the child-anatomy law of the lane
(`R17D.dust_child_anatomy`: the failing child is `j = (2 − q) % 3`, q the top trit of the parent's
level-(m + 1) residue) and with the cascade unit read by modular exponentiation.  This script reads
everything a second way:

  * the cascade unit `e s` modulo `3 ^ k` is computed by the cube-lift recurrence of the lane
    (`R8C.lteCoeff`: `E (s + 1) = E s + 3 ^ (s + 1) · E s ^ 2 + 3 ^ (2 s + 1) · E s ^ 3`), never by
    a modular power of 4;
  * the dust tests of a child are evaluated directly on the three children (`dustTest (m + 1) (c + j · 3 ^ m)`,
    `j = 0, 1, 2`), so that the two-children law itself is re-verified at every node;
  * the digits of a sheet power are read column by column (`digitMod K p` for each column), not from
    one residue of `4 ^ K`;
  * the window dodge is read through the sheet-digit law `R18C.cut_word_sheet_digit`
    (`d (s + 1) (omegaCutWord s u) = (d (s + 1) (e s · u) + q u) % 3` with `q u = u · (u − 1) / 2`).

Every table row of the note and every Lean receipt is one MATCH or MISMATCH; the counts are printed
per table and per receipt, and the script exits with status 1 on any mismatch.  `--fast` limits the
re-traversal of the dust tree to level 20 (the rows of the level table above level 20, the tail of the
first failing levels and the two maximality claims — "no integer of the top level fails later" and
"no integer of the top level survives longer" — are then skipped and reported as such).
"""
import re
import sys
from array import array
from collections import Counter
from pathlib import Path

FAST = '--fast' in sys.argv
HERE = Path(__file__).resolve().parent
NOTE = Path(next((a.split('=', 1)[1] for a in sys.argv[1:] if a.startswith('--note=')),
                 HERE / 'ternary' / 'RESEARCH_TOWER_FAMILY.md'))
LEAN = Path(next((a.split('=', 1)[1] for a in sys.argv[1:] if a.startswith('--lean=')),
                 HERE.parent / 'lean' / 'rA20c_towerdata.lean'))
FAST_LEVEL = 20
DODGE_SHEETS = 60
FIRE_BOUND = 60

MATCH = {}
MISMATCH = {}
FIRST_BAD = {}
SKIPPED = []


def record(name, ok, info=''):
    if ok:
        MATCH[name] = MATCH.get(name, 0) + 1
    else:
        MISMATCH[name] = MISMATCH.get(name, 0) + 1
        FIRST_BAD.setdefault(name, info)


# ----------------------------------------------------------------------------------------------
# the second way of reading the lane's definitions
# ----------------------------------------------------------------------------------------------
def e_rec(s, M):
    """e s modulo M by the cube-lift recurrence (R8C.lteCoeff), from E 0 = 1."""
    E = 1 % M
    for t in range(0, s):
        E = (E + 3 ** (t + 1) * E * E + 3 ** (2 * t + 1) * E * E * E) % M
    return E


def unit_rec(k):
    """e (k − 1) modulo 3 ^ k."""
    return e_rec(k - 1, 3 ** k)


_UNIT = {}


def unit(k):
    if k not in _UNIT:
        _UNIT[k] = unit_rec(k)
    return _UNIT[k]


def dust_test(k, c):
    """R17D.dustTest k c with the recurrence unit."""
    return (unit(k) * c) % 3 ** k < 2 * 3 ** (k - 1)


def dust_at(m, c):
    return all(dust_test(k, c) for k in range(3, m + 1))


def fail_level(c, bound=160):
    for k in range(3, bound + 1):
        if not dust_test(k, c):
            return k
    return None


def digit_mod(K, p):
    """R7B.digitMod K p, one modular power per column."""
    return (pow(4, K, 3 ** (p + 1)) // 3 ** p) % 3


def first_fire_position(K, s, bound=FIRE_BOUND):
    """The first column ≥ s + 1 carrying the digit 2 of 4 ^ K (None within the bound)."""
    for j in range(bound + 1):
        if digit_mod(K, s + 1 + j) == 2:
            return s + 1 + j
    return None


def kill_column(K, bound=FIRE_BOUND):
    for p in range(bound):
        if digit_mod(K, p) == 2:
            return p
    return None


def digit_count(K):
    n = 0
    while K:
        K //= 3
        n += 1
    return n


def head(u):
    return (7 * u) % 9


def family(u):
    return u % 9 in (4, 7)


def birth_level(c):
    m = 3
    while c >= 3 ** m:
        m += 1
    return m


def dodge_sheet(s, u):
    """The sheet-s conjunct of R18C.WindowDodge u through R18C.cut_word_sheet_digit:
    digit s + 1 of the cut word is (digit s + 1 of e s · u + q u) % 3 with q u = u (u − 1) / 2."""
    M = 3 ** (s + 2)
    w = (e_rec(s, M) * u) % M                       # e s · u modulo 3 ^ (s + 2)
    dig = (w // 3 ** (s + 1)) % 3                    # digit s + 1 of the sheet word
    return (dig + u * (u - 1) // 2) % 3 != 2


def dodge_first_failure(u, sheets=DODGE_SHEETS):
    for s in range(1, sheets + 1):
        if not dodge_sheet(s, u):
            return s
    return None


# self-checks of the second reading against the direct definitions
for m in range(1, 11):
    # e (m − 1) mod 3 ^ m by the recurrence against the direct quotient
    assert unit(m) == ((4 ** (3 ** (m - 1)) - 1) // 3 ** m) % 3 ** m, m
for s in range(1, 6):
    for u in range(0, 30):
        # the dodge conjunct through the sheet-digit law against the cut word itself
        assert dodge_sheet(s, u) == (((4 ** (3 ** s * u) - 1) // 3 ** (s + 1)) % 3 ** (s + 2)
                                     < 2 * 3 ** (s + 1)), (s, u)
print('second reading ok (cube-lift unit, per-column digits, sheet-digit law of the dodge)')


# ----------------------------------------------------------------------------------------------
# the note and its tables
# ----------------------------------------------------------------------------------------------
def load_tables(text):
    tables = {}
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        m = re.match(r'\*\*TABLE (\w+)\*\*', lines[i])
        if m:
            rows = []
            j = i + 1
            while j < len(lines) and not lines[j].startswith('|'):
                j += 1
            header = [c.strip() for c in lines[j].strip().strip('|').split('|')]
            j += 2
            while j < len(lines) and lines[j].startswith('|'):
                cells = [c.strip() for c in lines[j].strip().strip('|').split('|')]
                rows.append(dict(zip(header, cells)))
                j += 1
            tables[m.group(1)] = rows
            i = j
        else:
            i += 1
    return tables


def num(cell):
    return int(cell)


def dodge_cell(cell):
    m = re.search(r'fails at sheet (\d+)', cell)
    return int(m.group(1)) if m else None


if not NOTE.exists():
    print(f'note not found: {NOTE}')
    sys.exit(1)
TABLES = load_tables(NOTE.read_text())
print(f'note: {NOTE} ({", ".join(f"{k}: {len(v)} rows" for k, v in TABLES.items())})')


def check_row(name, ok, info):
    record(f'table {name}', ok, info)


# --- TABLE dust_levels: re-traversal with explicit tests of the three children ------------------
rows = TABLES.get('dust_levels', [])
top_level = max(num(r['level']) for r in rows)
levels = {3: array('Q', [c for c in range(1, 27, 3) if dust_test(3, c)])}
reps = {3: 0}
fam_counts = {3: sum(1 for c in levels[3] if family(c))}
explicit_level = min(top_level, FAST_LEVEL if FAST else top_level)
two_children_bad = 0
for m in range(3, explicit_level):
    P = 3 ** (m + 1)
    T = 3 ** m
    nxt = array('Q')
    rep = 0
    for c in levels[m]:
        keep = [j for j in range(3) if dust_test(m + 1, c + j * T)]
        if len(keep) != 2:
            two_children_bad += 1
        if 0 in keep:
            rep += 1
        for j in keep:
            nxt.append(c + j * T)
    levels[m + 1] = nxt
    reps[m + 1] = rep
    fam_counts[m + 1] = sum(1 for c in nxt if family(c))
record('two-children law (explicit tests on all parents up to level %d)' % explicit_level,
       two_children_bad == 0, two_children_bad)
for r in rows:
    m = num(r['level'])
    if m > explicit_level:
        if FAST:
            SKIPPED.append(f'table dust_levels level {m} (fast mode)')
        continue
    ok = (num(r['dust cores']) == len(levels[m]) and num(r['repeats (same integer as at the previous level)'])
          == reps[m] and num(r['newborn']) == len(levels[m]) - reps[m]
          and num(r['3·2^(level−2)']) == 3 * 2 ** (m - 2) == len(levels[m])
          and num(r['family cores (4 or 7 mod 9)']) == fam_counts[m] == 2 ** (m - 1)
          and num(r['class-1 cores (1 mod 9)']) == len(levels[m]) - fam_counts[m])
    check_row('dust_levels', ok, r)

# --- TABLE fail_tail and the maximality claims: the chain of the children j = 0 -------------------
top = levels[explicit_level]
max_fail_note = max(num(r['first failing level']) for r in TABLES.get('dust_deepest', []))
if not FAST:
    alive = top
    lvl = explicit_level
    tail = Counter()
    record_below = 1 << 17
    fail = {}
    while alive:
        lvl += 1
        if len(alive) >= record_below:
            alive = array('Q', (c for c in alive if dust_test(lvl, c)))
        else:
            nxt = []
            for c in alive:
                if dust_test(lvl, c):
                    nxt.append(c)
                else:
                    fail[c] = lvl
                    tail[lvl] += 1
            alive = nxt
    deepest_note = TABLES.get('dust_deepest', [])
    check_row('dust_deepest maximality (the largest first failing level among the integers of the top level)',
              max(fail.values()) == max_fail_note and
              sum(1 for f in fail.values() if f == max_fail_note) ==
              sum(1 for r in deepest_note if num(r['first failing level']) == max_fail_note),
              max(fail.values()))
    tenure_note = TABLES.get('dust_tenure', [])
    best_span = max(f - birth_level(c) for c, f in fail.items())
    check_row('dust_tenure maximality (the largest number of levels survived among the integers of the top level)',
              best_span == max(num(r['levels survived']) for r in tenure_note),
              best_span)
    for r in TABLES.get('fail_tail', []):
        k = num(r['first failing level'])
        check_row('fail_tail', tail.get(k, 0) == num(r['integers of the top level']), r)
    for k, n in sorted(tail.items()):
        if n <= 4000 and not any(num(r['first failing level']) == k for r in TABLES.get('fail_tail', [])):
            check_row('fail_tail', False, f'level {k} with {n} integers missing from the table')
else:
    SKIPPED.append('table fail_tail, dust_deepest maximality, dust_tenure maximality (fast mode)')
    for r in TABLES.get('fail_tail', []):
        SKIPPED.append(f"table fail_tail level {r['first failing level']} (fast mode)")

# --- TABLES dust_deepest and dust_tenure: every entry of every row --------------------------------
for name in ('dust_deepest', 'dust_tenure'):
    for r in TABLES.get(name, []):
        c = num(r['core'])
        f = fail_level(c)
        b = birth_level(c)
        p1 = first_fire_position(3 * c, 1)
        p2 = first_fire_position(9 * c, 2)
        dcell = dodge_cell(r['window dodge'])
        ok = (c % 3 == 1 and f is not None and num(r['first failing level']) == f and dust_at(f - 1, c)
              and not dust_test(f, c) and num(r['birth level']) == b and 3 ** (b - 1) <= c < 3 ** b
              and num(r['levels survived']) == f - b and num(r['head']) == head(c)
              and num(r['mod 9']) == c % 9 and num(r['mod 27']) == c % 27
              and dcell == dodge_first_failure(c) and num(r['sheet-1 fire']) == p1
              and num(r['sheet-2 fire']) == p2 and (dcell is None) == r['window dodge'].startswith('holds on sheets 1..%d' % DODGE_SHEETS))
        check_row(name, ok, r)
    rows_n = TABLES.get(name, [])
    if rows_n:
        key = (lambda r: -num(r['first failing level'])) if name == 'dust_deepest' else (lambda r: -num(r['levels survived']))
        order = [key(r) for r in rows_n]
        check_row(f'{name} order (descending by the ranked quantity)',
                  all(order[i] <= order[i + 1] for i in range(len(order) - 1)), order)

# --- TABLE fire_dist: the distribution of the first-fire depth ------------------------------------
fam = [u for u in range(1, 3 ** 10) if family(u)]
dist = {}
maximisers = {}
depth_law_bad = 0
verbatim_bad = 0
verbatim_max_depth = 0
dodging = 0
for s in (1, 2, 3, 4):
    dc = Counter()
    mj = -1
    mus = []
    for u in fam:
        K = 3 ** s * u
        p = first_fire_position(K, s)
        assert p is not None
        j = p - (s + 1)
        dc[j] += 1
        if j > mj:
            mj, mus = j, [u]
        elif j == mj:
            mus.append(u)
        if j <= s:
            if dust_test(j + 1, u) or fail_level(u) != j + 1:
                depth_law_bad += 1
            for S in range(j, j + 4):
                if digit_mod(3 ** S * u, S + j + 1) != 2:
                    depth_law_bad += 1
        else:
            if not dust_at(s + 1, u):
                depth_law_bad += 1
            dodging += 1
            for i in range(s + 2, FIRE_BOUND + 1):
                if digit_mod(K, s + 1 + i) == 2:
                    verbatim_max_depth = max(verbatim_max_depth, i)
                    break
            else:
                verbatim_bad += 1
    dist[s] = dc
    maximisers[s] = (mj, mus)
record('depth_law (R19B.depth_law on sheets 1..4, family cores < 3^10)', depth_law_bad == 0, depth_law_bad)
record('verbatim tower primitive on the range (a digit 2 at depth >= s+2 under the window dodge)',
       verbatim_bad == 0, verbatim_bad)
print(f'  depth law: {4 * len(fam)} (sheet, core) pairs checked; window-dodging pairs {dodging}, '
      f'deepest fire at depth >= s+2: {verbatim_max_depth}')
for r in TABLES.get('fire_dist', []):
    s, j, n = num(r['sheet']), num(r['depth j']), num(r['cores'])
    check_row('fire_dist', dist[s].get(j, 0) == n, r)
for s in (1, 2, 3, 4):
    for j, n in sorted(dist[s].items()):
        if not any(num(r['sheet']) == s and num(r['depth j']) == j for r in TABLES.get('fire_dist', [])):
            check_row('fire_dist', False, f'sheet {s} depth {j} count {n} missing from the table')

# --- TABLE fire_max: the maximisers per sheet ---------------------------------------------------
for r in TABLES.get('fire_max', []):
    s, u, K = num(r['sheet']), num(r['maximiser u']), num(r['K = 3^s·u'])
    mj, mus = maximisers[s]
    j = num(r['first-fire depth j'])
    f = fail_level(u)
    dust_text = '3..' + str(f - 1) if f > 3 else 'none'
    ok = (K == 3 ** s * u and family(u) and u < 3 ** 10 and j == mj and u in mus
          and num(r['position']) == s + 1 + j == first_fire_position(K, s)
          and num(r['cores at the maximum']) == len(mus) and r['in the dust at levels'] == dust_text
          and num(r['first failing level']) == f and num(r['birth level']) == birth_level(u)
          and num(r['D(K)']) == digit_count(K))
    check_row('fire_max', ok, r)
overall = sorted(((num(r['first-fire depth j']), num(r['sheet']), num(r['maximiser u']), num(r['position']))
                 for r in TABLES.get('fire_max', [])), reverse=True)
check_row('fire_max (four sheets, one maximiser each)', len(TABLES.get('fire_max', [])) == 4
          and all(len(maximisers[s][1]) == 1 for s in (1, 2, 3, 4)), overall)

# --- TABLE family_quiet_twelve ------------------------------------------------------------------
quiet12 = []
n_family = 0
per_sheet = {}
for s in range(1, 12):
    n_s = 0
    q_s = []
    for u in range(1, 3 ** (12 - s)):
        if not family(u):
            continue
        K = 3 ** s * u
        n_s += 1
        n_family += 1
        if all(digit_mod(K, p) != 2 for p in range(13)):
            q_s.append(K)
            quiet12.append(K)
    per_sheet[s] = (n_s, q_s)
quiet12.sort()
for r in TABLES.get('family_quiet_twelve', []):
    s = r['sheet']
    if s == 'all':
        ok = (num(r['tower exponents 3^s·u < 3^12']) == n_family and num(r['quiet through column 12']) == len(quiet12)
              and num(r['largest kill column among them']) == max(kill_column(K) for K in quiet12))
    else:
        n_s, q_s = per_sheet[num(s)]
        ok = (num(r['tower exponents 3^s·u < 3^12']) == n_s and num(r['quiet through column 12']) == len(q_s)
              and (r['largest kill column among them'] == '—' if not q_s
                   else num(r['largest kill column among them']) == max(kill_column(K) for K in q_s)))
    check_row('family_quiet_twelve', ok, r)
record('closed list: every entry quiet through column 12 and killed at a column at most 32',
       all(2 not in [digit_mod(K, p) for p in range(13)] and kill_column(K) <= 32 for K in quiet12)
       and max(kill_column(K) for K in quiet12) == 32, len(quiet12))
record('closed list: every tower exponent below 3^12 outside the list is killed at a column at most 12 '
       '(the killed classes of the level-12 table)',
       all(kill_column(3 ** s * u) <= 12 for s in range(1, 12) for u in range(1, 3 ** (12 - s))
           if family(u) and 3 ** s * u not in set(quiet12)), ())
# the literal printed in the note
note_text = NOTE.read_text()
blocks = re.findall(r'```\n(.*?)```', note_text, re.S)
literal = [int(x) for b in blocks for x in re.findall(r'\d+', b)] if blocks else []
record('closed list literal of the note equals the recomputed list', literal == quiet12, len(literal))

# --- TABLE kill_bound ---------------------------------------------------------------------------
viol_all = 0
eq_all = 0
best_all = None
for r in TABLES.get('kill_bound', []):
    s = r['sheet']
    if s == 'all':
        ok = (num(r['tower exponents']) == 4 * len(fam) and num(r['violations of c ≤ 3·D + 3']) == viol_all
              and num(r['equalities c = 3·D + 3']) == eq_all and num(r['largest c − 3·D']) == best_all[0]
              and num(r['maximiser K']) == best_all[1] and num(r['its core u']) == best_all[2]
              and num(r['its c']) == best_all[3] and num(r['its D']) == best_all[4])
    else:
        s = num(s)
        viol = eq = 0
        best = None
        for u in fam:
            K = 3 ** s * u
            c = kill_column(K)
            dK = digit_count(K)
            viol += c > 3 * dK + 3
            eq += c == 3 * dK + 3
            g = c - 3 * dK
            if best is None or g > best[0]:
                best = (g, K, u, c, dK)
        viol_all += viol
        eq_all += eq
        if best_all is None or best[0] > best_all[0]:
            best_all = best
        ok = (num(r['tower exponents']) == len(fam) and num(r['violations of c ≤ 3·D + 3']) == viol
              and num(r['equalities c = 3·D + 3']) == eq and num(r['largest c − 3·D']) == best[0]
              and num(r['maximiser K']) == best[1] and num(r['its core u']) == best[2]
              and num(r['its c']) == best[3] and num(r['its D']) == best[4])
    check_row('kill_bound', ok, r)
record('kill bound c(K) <= 3 D(K) + 3 for every tower exponent 3^s·u, u < 3^10, s = 1..4', viol_all == 0, viol_all)

# ----------------------------------------------------------------------------------------------
# the receipts of the Lean file
# ----------------------------------------------------------------------------------------------
print()
if not LEAN.exists():
    print(f'Lean file not found: {LEAN}')
    sys.exit(1)
lean = LEAN.read_text()


def statement(name):
    """The normalised statement of a theorem or def of the Lean file (up to `:=`)."""
    m = re.search(r'^(theorem|def) ' + re.escape(name) + r'\b(.*?):=', lean, re.S | re.M)
    if not m:
        return None
    return re.sub(r'\s+', ' ', m.group(2)).strip()


def block(name):
    """The statement and the proof of a declaration (up to the next declaration or print)."""
    m = re.search(r'^(theorem|def) ' + re.escape(name) + r'\b.*?(?=^(?:theorem|def|#print|/-!|end) |\Z)',
                  lean, re.S | re.M)
    return re.sub(r'\s+', ' ', m.group(0)) if m else ''


def receipts(name, pattern, groups):
    st = statement(name)
    if st is None:
        record(f'lean {name}', False, 'statement not found')
        return None
    m = re.search(pattern, st)
    if not m:
        record(f'lean {name}', False, 'statement shape not recognised: ' + st)
        return None
    return [int(m.group(g)) for g in groups]


def check_dust_receipt(name):
    g = receipts(name, r'R17D\.DustAt (\d+) (\d+) ∧ ¬ R17D\.DustAt (\d+) \2 ∧ 3 \^ (\d+) ≤ \2 ∧ \2 < 3 \^ (\d+)',
                  (1, 2, 3, 4, 5))
    if g is None:
        return
    m_, c, m1, b1, b = g
    ok = (m1 == m_ + 1 and fail_level(c) == m1 and dust_at(m_, c) and c % 3 == 1
          and 3 ** b1 <= c < 3 ** b and birth_level(c) == b)
    record(f'lean {name}', ok, g)
    return c


def check_fire_receipt(name, sheet, core, p1, p2=None):
    K = 3 ** sheet * core
    ok = all(digit_mod(K, q) != 2 for q in range(p1)) and digit_mod(K, p1) == 2
    if p2 is not None:
        ok = ok and first_fire_position(K, sheet) == p1
    record(f'lean {name}', ok, (sheet, core, p1))


DEEPEST = {}
for i, name in enumerate(('dust_deepest_one', 'dust_deepest_two', 'dust_deepest_three')):
    c = check_dust_receipt(name)
    DEEPEST[name] = c
    g = receipts(name.replace('dust_', 'head_'), r'\(e 1 \* (\d+)\) % 9 = (\d+) ∧ \1 % 9 = (\d+)', (1, 2, 3))
    if g is not None:
        c2, h, cls = g
        record(f'lean {name.replace("dust_", "head_")}', c2 == c and h == head(c) and cls == c % 9
               and (7 * c) % 9 == h, g)
    g = receipts(name.replace('dust_', 'fire_'),
                 r'p < (\d+) → R7B\.digitMod \(3 \^ 1 \* (\d+)\) p ≠ 2\) ∧ R7B\.digitMod \(3 \^ 1 \* \2\) (\d+) = 2 ∧ '
                 r'\(∀ p : Nat, p < (\d+) → R7B\.digitMod \(3 \^ 2 \* \2\) p ≠ 2\) ∧ R7B\.digitMod \(3 \^ 2 \* \2\) (\d+) = 2',
                 (1, 2, 3, 4, 5))
    if g is not None:
        q1, c2, f1, q2, f2 = g
        K1, K2 = 3 * c2, 9 * c2
        ok = (c2 == c and q1 == f1 and q2 == f2 and all(digit_mod(K1, p) != 2 for p in range(f1))
              and digit_mod(K1, f1) == 2 and first_fire_position(K1, 1) == f1
              and all(digit_mod(K2, p) != 2 for p in range(f2)) and digit_mod(K2, f2) == 2
              and first_fire_position(K2, 2) == f2)
        record(f'lean {name.replace("dust_", "fire_")}', ok, g)
        # the table of the deepest cores carries the same positions
        row = next((r for r in TABLES.get('dust_deepest', []) if num(r['core']) == c), None)
        record(f'lean {name.replace("dust_", "first_fire_")} (the d-form corollary agrees with the fire receipt)',
               statement(name.replace('dust_', 'first_fire_')) is not None
               and f'd {f1} (4 ^ (3 ^ 1 * {c})) = 2' in statement(name.replace('dust_', 'first_fire_'))
               and f'd {f2} (4 ^ (3 ^ 2 * {c})) = 2' in statement(name.replace('dust_', 'first_fire_')),
               (f1, f2))
        record('table dust_deepest meets the Lean receipts (the three deepest cores are the first three rows)',
               row is not None and TABLES['dust_deepest'].index(row) == i, c)

# the window dodge receipts
for name, c in (('no_window_dodge_deepest_one', DEEPEST.get('dust_deepest_one')),
                ('no_window_dodge_deepest_two', DEEPEST.get('dust_deepest_two')),
                ('no_window_dodge_deepest_three', DEEPEST.get('dust_deepest_three'))):
    st = statement(name)
    g = re.search(r'¬ R18C\.WindowDodge (\d+)', st) if st else None
    if g is None:
        record(f'lean {name}', False, 'statement not found or not recognised')
        continue
    cc = int(g.group(1))
    dfail = dodge_first_failure(cc)
    record(f'lean {name}', cc == c and dfail is not None and dfail <= DODGE_SHEETS, (cc, dfail))
g = receipts('dodge_sheets_deepest_three',
             r'R8C\.cutModB \(3 \^ 1 \* (\d+)\) 1 \(1 \+ 1 \+ 1\) < 2 \* 3 \^ \(1 \+ 1\)\) ∧ '
             r'\(R8C\.cutModB \(3 \^ 2 \* \1\) 2 \(2 \+ 1 \+ 1\) < 2 \* 3 \^ \(2 \+ 1\)\) ∧ '
             r'¬ \(R8C\.cutModB \(3 \^ 3 \* \1\) 3 \(3 \+ 1 \+ 1\) < 2 \* 3 \^ \(3 \+ 1\)\)', (1,))
if g is not None:
    c = g[0]
    record('lean dodge_sheets_deepest_three', c == DEEPEST.get('dust_deepest_three')
           and dodge_sheet(1, c) and dodge_sheet(2, c) and not dodge_sheet(3, c)
           and dodge_first_failure(c) == 3, g)

# the maximisers of the first fire: (core, position of the first digit 2, first failing level of the core)
MAX = {1: (53539, 32, 3), 2: (43207, 29, 4), 3: (48838, 32, 7), 4: (43747, 28, 8)}
for word, sh in (('one', 1), ('two', 2), ('three', 3), ('four', 4)):
    u0, p0, f0 = MAX[sh]
    st = statement(f'dust_max_sheet_{word}')
    if st is None:
        record(f'lean dust_max_sheet_{word}', False, 'statement not found')
    else:
        m1 = re.search(r'R17D\.DustAt (\d+) (\d+) ∧ ¬ R17D\.DustAt (\d+) \2', st)
        m2 = re.search(r'¬ R17D\.DustAt (\d+) (\d+)$', st)
        if m1 is not None:
            m_, u, f = (int(m1.group(i)) for i in (1, 2, 3))
            record(f'lean dust_max_sheet_{word}',
                   u == u0 and f == f0 and f == m_ + 1 and fail_level(u) == f and dust_at(f - 1, u)
                   and dust_at(sh + 1, u) and family(u), (m_, u, f))
        elif m2 is not None and sh == 1:
            f, u = int(m2.group(1)), int(m2.group(2))
            record(f'lean dust_max_sheet_{word}', u == u0 and f == f0 == 3 and fail_level(u) == 3
                   and not dust_test(3, u) and family(u), (f, u))
        else:
            record(f'lean dust_max_sheet_{word}', False, 'statement shape not recognised: ' + st)
    g = receipts(f'fire_max_sheet_{word}',
                 rf'p < (\d+) → R7B\.digitMod \(3 \^ {sh} \* (\d+)\) p ≠ 2\) ∧ R7B\.digitMod \(3 \^ {sh} \* \2\) (\d+) = 2',
                 (1, 2, 3))
    if g is not None:
        q1, u, f1 = g
        mj, mus = maximisers[sh]
        check_fire_receipt(f'fire_max_sheet_{word}', sh, u, f1)
        record(f'lean fire_max_sheet_{word} (the receipt is the maximiser of its sheet)',
               u == u0 == mus[0] and mj == f1 - (sh + 1) == max(j for j in dist[sh]) and f1 == p0, (u, f1))
        st = statement(f'first_fire_max_sheet_{word}')
        record(f'lean first_fire_max_sheet_{word} (the d-form corollary agrees)',
               st is not None and f'd {f1} (4 ^ (3 ^ {sh} * {u})) = 2' in st, st)
        row = next((r for r in TABLES.get('fire_max', []) if num(r['sheet']) == sh), None)
        record(f'table fire_max sheet {sh} meets the Lean receipts',
               row is not None and num(row['maximiser u']) == u and num(row['position']) == f1, row)

# the closed list of the Lean file
def exact_sheet(K):
    """The sheet of a tower exponent K = 3 ^ s · u with ¬ 3 ∣ u: the largest s with 3 ^ s ∣ K."""
    s = 0
    while K % 3 ** (s + 1) == 0:
        s += 1
    return s


m = re.search(r'^def familyQuietTwelve : List Nat :=\s*\[(.*?)\]', lean, re.S | re.M)
if m is None:
    record('lean familyQuietTwelve', False, 'list not found')
else:
    lean_list = [int(x) for x in re.findall(r'\d+', m.group(1))]
    record('lean familyQuietTwelve (the literal equals the recomputed list of %d entries)' % len(quiet12),
           lean_list == quiet12, (len(lean_list), len(quiet12)))
    quiet33 = all(any(digit_mod(K, p) == 2 for p in range(33)) for K in lean_list)
    record('lean familyQuietTwelve_fire (every entry has a digit 2 below column 33)',
           'R7B.quietMod 33 K = false' in (statement('familyQuietTwelve_fire') or '') and quiet33, ())
    st = statement('familySearch') or ''
    record('lean familySearch (the bounded search over the sheets below 12)',
           'familySearch 12 K' in (statement('familyQuietTwelve_filter') or ''), ())
    # the mirror of the kernel receipt: the exact bounded search over the sheets 1 .. 11, applied to
    # the members of the level-12 table (the classes below 3 ^ 12 whose powers are quiet through
    # column 12), selects exactly the list
    def family_search_exact(K, bound=12):
        return any(0 < s and K % 3 ** s == 0 and (K // 3 ** s) % 9 in (4, 7) for s in range(bound))

    table12 = [r for r in range(3 ** 12) if all(digit_mod(r, p) != 2 for p in range(13))]
    record('level-12 table of the lane by per-column digits (4096 members)',
           len(table12) == 4096 and table12 == sorted(table12), len(table12))
    record('lean familyQuietTwelve_filter (the exact search selects exactly the list among the table members)',
           [r for r in table12 if family_search_exact(r)] == quiet12, ())
    record('lean familyQuietTwelve_filter (the entries are the tower exponents of the family)',
           all(family(K // 3 ** exact_sheet(K)) for K in quiet12), ())
    # every family exponent below 3^12 is either in the list or killed at a column <= 12
    outside_ok = True
    in_list = set(quiet12)
    for s in range(1, 12):
        for u in range(1, 3 ** (12 - s)):
            if not family(u):
                continue
            K = 3 ** s * u
            if K not in in_list and kill_column(K, 13) is None:
                outside_ok = False
    record('lean tower_half_below_three_pow_twelve (the range splits into the list and the killed classes)',
           outside_ok and 'R11B.fire_row_twelve' in block('tower_half_below_three_pow_twelve')
           and 'familyQuietTwelve_fire' in block('tower_half_below_three_pow_twelve')
           and '3 ^ s * u < 3 ^ 12' in (statement('tower_half_below_three_pow_twelve') or ''), ())
    record('lean familySearch_of_witness (the hypothesis direction holds for every list entry)',
           all(exact_sheet(K) < 12 for K in quiet12), ())

# the kill bound receipts
g = receipts('record_432', r'p < (\d+) → R7B\.digitMod 432 p ≠ 2\) ∧ R7B\.digitMod 432 (\d+) = 2 ∧ R4A\.D 432 = (\d+)',
             (1, 2, 3))
if g is not None:
    record('lean record_432', g[0] == g[1] == kill_column(432) and g[2] == digit_count(432) == 6
           and all(digit_mod(432, p) != 2 for p in range(g[0])) and digit_mod(432, g[0]) == 2, g)
g = receipts('kill_432', r'R4A\.killColumn 432 = some (\d+)', (1,))
if g is not None:
    record('lean kill_432', g[0] == kill_column(432), g)
g = receipts('kill_columns_family_maximisers',
             r'R4A\.killColumn 12 = some (\d+) ∧ R4A\.D 12 = (\d+) ∧ R4A\.killColumn 36 = some (\d+) ∧ R4A\.D 36 = (\d+) ∧ '
             r'R4A\.killColumn 432 = some (\d+) ∧ R4A\.D 432 = (\d+) ∧ R4A\.killColumn 567 = some (\d+) ∧ R4A\.D 567 = (\d+)',
             (1, 2, 3, 4, 5, 6, 7, 8))
if g is not None:
    ok = True
    for K, c, dK in zip((12, 36, 432, 567), g[0::2], g[1::2]):
        ok = ok and c == kill_column(K) and dK == digit_count(K)
    record('lean kill_columns_family_maximisers', ok, g)
    gaps = {12: g[0] - 3 * g[1], 36: g[2] - 3 * g[3], 432: g[4] - 3 * g[5], 567: g[6] - 3 * g[7]}
    # these are the maximisers of c - 3D per sheet of the range
    best = {}
    for s in (1, 2, 3, 4):
        bg, bK = None, None
        for u in fam:
            K = 3 ** s * u
            gap = kill_column(K) - 3 * digit_count(K)
            if bg is None or gap > bg:
                bg, bK = gap, K
        best[s] = (bK, bg)
    record('lean kill_columns_family_maximisers (they are the maximisers of c − 3·D per sheet)',
           best == {1: (12, gaps[12]), 2: (36, gaps[36]), 3: (432, gaps[432]), 4: (567, gaps[567])}, best)
    record('lean kill_bound_family_maximisers (the bound holds at the four maximisers)',
           all(c <= 3 * d + 3 for c, d in ((g[0], g[1]), (g[2], g[3]), (g[4], g[5]), (g[6], g[7])))
           and '∃ p, p ≤ 3 * R4A.D 12 + 3' in (statement('kill_bound_family_maximisers') or ''), gaps)

# the rules of the lane on the file
stripped = re.sub(r'/-.*?-/', '', lean, flags=re.S)
stripped = re.sub(r'--[^\n]*', '', stripped)
record('lean file: no sorry / admit / axiom / opaque / native_decide / unsafe / partial / implemented_by',
       not re.search(r'\b(sorry|admit|axiom|opaque|native_decide|unsafe|partial|implemented_by)\b', stripped))
record('lean file: no exponentiation.threshold option',
       not re.search(r'set_option\s+exponentiation\.threshold', stripped))
record('lean file: ends with #print axioms for its main theorems',
       '#print axioms tower_half_below_three_pow_twelve' in lean and '#print axioms kill_bound_family_maximisers' in lean)

# ----------------------------------------------------------------------------------------------
# summary
# ----------------------------------------------------------------------------------------------
print()
for name in list(MATCH) + [n for n in MISMATCH if n not in MATCH]:
    print(f"{'MATCH   ' if MISMATCH.get(name, 0) == 0 else 'MISMATCH'}  {name}  "
          f"(ok {MATCH.get(name, 0)}, bad {MISMATCH.get(name, 0)})")
    if MISMATCH.get(name, 0):
        print(f"          first bad instance: {FIRST_BAD[name]}")
for s in SKIPPED:
    print(f'SKIPPED  {s}')
total_m = sum(MATCH.values())
total_x = sum(MISMATCH.values())
print(f'TOTAL MATCH {total_m}, MISMATCH {total_x}' + (f', SKIPPED {len(SKIPPED)}' if SKIPPED else ''))
sys.exit(1 if total_x else 0)
