# KA-06 second pass: structural receipts + detail tables + correct tallies.
import sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KA-06')
import ka06_lib as L
from ka06_lib import ter_digits_A, quiet, span, feps, v2, is_pow2, first2

LOG = open('/home/z/breach-reports/K-work/KA-06/ka06_verify2.log', 'w')
def P(*a):
    s = ' '.join(str(x) for x in a)
    print(s); LOG.write(s + '\n'); LOG.flush()

NONQUIET = [562, 7489, 61933, 1959572833924, 653190945016, 871070230939]
DETAIL = [1, 4, 13, 28, 40, 82, 121, 244] + NONQUIET

def core_list():
    seen = {}
    items = [(1, '1')] + [(c, str(c)) for c in NONQUIET] + \
            [(4, '4'), (13, '13'), (28, '28'), (40, '40'), (82, '82'), (121, '121'), (244, '244')] + \
            [((3**t - 1) // 2, f'r{t}') for t in range(2, 25)] + \
            [(3**t + 1, f'p{t}') for t in range(1, 25)]
    for c, lbl in items:
        seen.setdefault(c, []).append(lbl)
    return [(c, '+'.join(v)) for c, v in seen.items()]

P("# KA-06 SECOND PASS — structural receipts (Lemma A/B, Theorems C3a/C3b/C4)")
tot_triples = 0
max_s_global = 0      # Lemma A: column sum s_i <= 4 ALWAYS
max_g_global = 0      # Lemma B: carry gamma_i <= 1 ALWAYS
deadcol_exact = 0     # j=M: dead columns == [3M] exactly (Theorem C3b)
twofold_pairs = 0     # (c,eps,j) in regime j > M/2
twofold_maxg0 = 0     # of which carries stayed 0 (Theorem C4)
twofold_member = 0
twofold_member_dead2_eq_s2 = 0   # members: no dead columns at all
twofold_nonmember_dead2_eq_s2 = 0  # non-members: dead columns == double-1 columns
clean_maxs1 = 0       # j >= M+1: max column multiplicity <= 1 (Theorem C3a)
clean_checked = 0
carry_events = 0      # columns where a carry (gamma=1) was injected, over ALL products
s4_columns = 0        # columns with s = 4 (4-fold pile-ups) observed
s3_columns = 0
detail_rows = {}

for c, lbl in core_list():
    for eps in (0, 1):
        q = feps(c, eps)
        if not quiet(q):
            continue
        M = span(q)
        a = ter_digits_A(q)
        assert a[0] == 1 and a[M-1] == 1 and all(d in (0, 1) for d in a)
        offs = (0, None, None, None)  # per j
        for j in range(1, M + 4):
            offs = (0, j + 1, 2*j + 1, 3*j)
            def A(i, a=a, M=M):
                return a[i] if 0 <= i < M else 0
            # full recurrence with instrumentation
            ds = []; g = 0; dead2 = []; maxs = 0; maxg = 0
            for i in range(3*j + M):
                s = A(i-offs[0]) + A(i-offs[1]) + A(i-offs[2]) + A(i-offs[3])
                t = s + g
                maxs = max(maxs, s); 
                if s == 4: s4_columns += 1
                if s == 3: s3_columns += 1
                if t in (2, 5): dead2.append(i)
                ds.append(t % 3)
                g = t // 3
                maxg = max(maxg, g)
                if g == 1: carry_events += 1
            while g:
                ds.append(g % 3); g //= 3
            prod_val = q * (3**j + 1)**3
            assert ds == ter_digits_A(prod_val), f"recurrence mismatch c={c} eps={eps} j={j}"
            mem = all(d <= 1 for d in ds)
            max_s_global = max(max_s_global, maxs)
            max_g_global = max(max_g_global, maxg)
            tot_triples += 1
            # Theorem C3a receipt: clean zone multiplicity <= 1
            if j >= M + 1:
                clean_checked += 1
                assert maxs <= 1 and maxg == 0 and mem
                clean_maxs1 += 1
            # Theorem C3b receipt: j = M -> exactly one dead column at 3M
            if j == M:
                assert dead2 == [3*M], (c, eps, j, dead2, 3*M)
                assert not mem
                deadcol_exact += 1
            # Theorem C4 receipt regime: j > M/2 (at most 2 blocks/column)
            if j >= M // 2 + 1 and j <= M - 1:
                twofold_pairs += 1
                if maxg == 0:
                    twofold_maxg0 += 1
                # double-1 column set
                s2cols = []
                for i in range(3*j + M):
                    s = A(i-offs[0]) + A(i-offs[1]) + A(i-offs[2]) + A(i-offs[3])
                    if s == 2:
                        s2cols.append(i)
                if mem:
                    twofold_member += 1
                    assert dead2 == []
                    twofold_member_dead2_eq_s2 += 1
                else:
                    if dead2 == s2cols:
                        twofold_nonmember_dead2_eq_s2 += 1
                    else:
                        P(f"  NOTE c={c} eps={eps} j={j}: dead2 {dead2} != s2cols {s2cols} (carry interference)")
            if c in DETAIL:
                detail_rows.setdefault((c, eps, M), []).append(
                    (j, mem, quiet(c * (3**j + 1)), v2(c * (3**j + 1)), is_pow2(c * (3**j + 1))))

P(f"(c, eps, j) triples recomputed via recurrence: {tot_triples}")
P(f"Lemma A  (column sum s_i <= 4):  GLOBAL MAX s = {max_s_global}  (over every column of every product)")
P(f"Lemma B  (carry gamma_i <= 1):    GLOBAL MAX gamma = {max_g_global}  (over every column of every product)")
P(f"columns with 4-fold pile-up (s=4): {s4_columns};  with s=3: {s3_columns};  carry-injected columns (t>=3): {carry_events}")
P(f"Theorem C3a (clean j>=M+1: multiplicity<=1, no carries, member): {clean_maxs1}/{clean_checked} VERIFIED")
P(f"Theorem C3b (j=M: dead columns exactly [3M], non-member):       {deadcol_exact}/{deadcol_exact} VERIFIED")
P(f"Theorem C4 (M/2 < j <= M-1): pairs={twofold_pairs}, carries stayed 0 in {twofold_maxg0}/{twofold_pairs}; "
  f"members={twofold_member} (all with zero dead columns: {twofold_member_dead2_eq_s2}); "
  f"non-members with dead-cols == double-1-cols: {twofold_nonmember_dead2_eq_s2}")

P("\n=== DETAIL TABLES (j, member?, n_quiet?, v2(n), pow2?) for named cores ===")
for (c, eps, M), rows in sorted(detail_rows.items(), key=lambda kv: (kv[0][0], kv[0][1])):
    P(f"\n-- c={c} [{ 'F0: n^3 quiet' if eps==0 else 'F1: 4n^3 quiet' }] M={M} T={M+1}")
    P(f"{'j':>4} {'member':>7} {'n quiet?':>9} {'v2(n)':>6} {'n=2^e?':>7}")
    for (j, mem, nq, v, p2) in rows:
        P(f"{j:>4} {str(mem):>7} {str(nq):>9} {v:>6} {str(p2):>7}")

P(f"\nquiet() double-method calls (tally): {L.QUIET_CALLS}, all A/B agreed: {L.QUIET_AGREE == L.QUIET_CALLS}")
P(f"recurrence-vs-direct digit comparisons (1st pass): {L.RECURRENCE_CHECKS}")
LOG.close()
