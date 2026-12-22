#!/usr/bin/env python3
"""I14 — THE PURE DATA ASSAULT on the survivor tree of shadows.

Node r at level L survives  <=>  ternary digits of 4^r in rows 0..L are all in {0,1}.
Tree: level-L node r has children r + t*3^L (t=0,1,2) at level L+1.
Outputs: swarm/I14-data.json + stdout summary.
"""
import json, time
from collections import Counter

T0 = time.time()
def el(): return round(time.time() - T0, 1)

# ---------------- helpers ----------------
P = [3**i for i in range(130)]         # P[i] = 3^i

def first_dirty(x, k):
    """first i < k with ternary digit_i(x) == 2, else -1"""
    for i in range(k):
        if x % 3 == 2:
            return i
        x //= 3
    return -1

def digits3(x, k):
    ds = []
    for _ in range(k):
        ds.append(x % 3); x //= 3
    return ds

def clean_residues(k):
    """all numbers < 3^k whose k low ternary digits are in {0,1} (2^k of them)"""
    out = []
    for mask in range(1 << k):
        w = 0
        for i in range(k):
            if (mask >> i) & 1:
                w += P[i]
        out.append(w)
    return sorted(out)

# ================================================================
# PART A — THE TREE to depth DMAX
# ================================================================
DMAX = 18
M = 3**(DMAX + 8)                      # big enough for delta checks mod 3^(L+7)
g  = [pow(4, P[L], M) for L in range(DMAX + 1)]   # 4^(3^L) mod M
g2 = [(x * x) % M for x in g]

levels = [[(0, 1)]]                    # level 0: node r=0, W = 4^0 mod M
level_stats = {}
law1_violations = []                   # (kind, L, r, d, t)
paid_records = []                      # (L, r, d, dead_t, children)
spine_records = []                     # (L, r, d, dead_t, children)
pernode_raw = {}                       # L -> [[r, d, dead_t], ...] for L <= 12

for L in range(DMAX):
    p3, p3a = P[L], P[L + 1]
    cur = levels[L]
    nxt = []
    d_hist = Counter(); t_cens = Counter(); dead_cens = Counter()
    raw = [] if L <= 12 else None
    spine_set = {P[L], 1 + P[L], 4 + P[L], 4 + 2*P[L]}
    for (r, W) in cur:
        d = (W // p3a) % 3             # parent's OWN pending digit, row L+1
        d_hist[d] += 1
        dead = (2 - d) % 3             # LAW: exactly one child dies
        children = []
        for t in (0, 1, 2):
            Wc = (W * (1 if t == 0 else (g[L] if t == 1 else g2[L]))) % M
            dt = (Wc // p3a) % 3
            if t == dead:
                if dt != 2:
                    law1_violations.append(('dead_survived', L, r, d, t))
            else:
                if dt == 2:
                    law1_violations.append(('survivor_died', L, r, d, t))
                else:
                    rc = r + t * p3
                    nxt.append((rc, Wc)); children.append(rc); t_cens[t] += 1
        dead_cens[dead] += 1
        if raw is not None:
            raw.append([r, d, dead])
        if r in (0, 1, 4):
            paid_records.append([L, r, d, dead, children])
        if r in spine_set:
            spine_records.append([L, r, d, dead, children])
    assert len(nxt) == 2 * len(cur), (L, len(nxt), len(cur))
    levels.append(nxt)
    if raw is not None:
        pernode_raw[L] = raw
    level_stats[L] = {
        'n_nodes': len(cur), 'd_hist': {str(k): v for k, v in sorted(d_hist.items())},
        'children_hist': {'2': len(cur)},
        'dead_t_hist': {str(k): v for k, v in sorted(dead_cens.items())},
        't_census': {str(k): v for k, v in sorted(t_cens.items())},
    }
level_stats[DMAX] = {'n_nodes': len(levels[DMAX])}

survivors = [sorted(r for r, _ in lv) for lv in levels]
assert all(len(s) == 2**L for L, s in enumerate(survivors))
assert len(survivors[5]) == 32           # R02 receipt: 32 classes mod 243
print(f"[A] tree to depth {DMAX} built, law1 violations = {len(law1_violations)}  t={el()}s")

# consistency: paid points present at every feasible level
for L in range(DMAX + 1):
    s5 = set(survivors[L])
    assert 0 in s5
    if P[L] > 1: assert 1 in s5
    if P[L] > 4: assert 4 in s5

# ================================================================
# PART B — DROP LEVELS of every m in 0..3000 (full certificate)
#   drop(m) = first dirty row index p of 4^m  (m survives levels 0..p-1)
#   -1  <=> 4^m fully clean  <=> m eternal shadow
# ================================================================
dropm = {}
for m in range(0, 3001):
    W = pow(4, m, P[64])
    d = first_dirty(W, 64)
    if d < 0:                          # deep full scan (definitive)
        x = 4**m; i = 0; d = -1
        while x > 0:
            if x % 3 == 2: d = i; break
            x //= 3; i += 1
    dropm[m] = d
paid_shadows = [m for m in range(5) if dropm[m] == -1]
assert paid_shadows == [0, 1, 4], paid_shadows
assert all(dropm[m] >= 1 for m in range(5, 8))          # paid non-shadows 2,3,5,6,7
assert all(dropm[m] >= 1 for m in range(5, 3001))       # NO shadow <= 3000 (full cert)
drop_hist_5_3000 = Counter(dropm[m] for m in range(5, 3001))
print(f"[B] drop levels 5..3000 done; max drop = {max(dropm[m] for m in range(5,3001))}  t={el()}s")

# cross-check drop vs tree membership for L <= 18
xcheck = 0
for L in range(0, DMAX + 1):
    sL = set(survivors[L])
    for m in range(0, 3001):
        in_tree = (m % P[L]) in sL
        should = (dropm[m] == -1) or (dropm[m] > L)
        assert in_tree == should, (m, L)
        xcheck += 1
print(f"[B2] tree<->drop cross-check {xcheck} pairs OK  t={el()}s")

# ================================================================
# PART E — the stabilized unit u* = log(4)/3  (lambda-series)
#   u_L = (4^(3^L) - 1)/3^(L+1);  Law 6: u_L = u* mod 3^j for L >= j
# ================================================================
P60 = P[60]
lam = 0
for n in range(1, 80):
    s, m2 = 0, n
    while m2 % 3 == 0: m2 //= 3; s += 1
    e = n - 1 - s
    if e >= 60: break
    if e < 0: continue
    term = P[e] * pow(m2, -1, P60) % P60
    lam = (lam + (term if n % 2 == 1 else -term)) % P60
u_star = lam
u_star_digits = digits3(u_star, 60)

uL_ok = True
for L in range(0, 51):
    x = pow(4, P[L], P[L + 61])
    uL = ((x - 1) // P[L + 1]) % P60
    if (uL - u_star) % P[min(L + 1, 60)] != 0:
        uL_ok = False
        print(f"   u_{L} - u* NOT 0 mod 3^{min(L+1,60)}")
assert uL_ok
u1 = ((pow(4, 3, P[62]) - 1) // 9) % P60      # = 7
u2 = ((pow(4, 9, P[63]) - 1) // 27) % P60      # = 9709
assert u1 == 7 and u2 == 9709
V = {c: (pow(4, c, P60) * u_star) % P60 for c in (0, 1, 4)}
V_digits = {c: digits3(V[c], 40) for c in V}
print(f"[E] u* = log(4)/3 stabilized; u_L==u* mod 3^(L+1) for L<=50: {uL_ok}; "
      f"u* digits[0:12] = {u_star_digits[:12]}  t={el()}s")

def rho(c, j, k=None):
    """first i with digit_i(j*4^c*u_k) == 2; k=None -> u* (60-digit cap -> 60)"""
    if k is None:
        X = (j * V[c]) % P60
        r = first_dirty(X, 60)
        return 60 if r < 0 else r
    uk = ((pow(4, P[k], P[k + 61]) - 1) // P[k + 1]) % P60
    X = (j * pow(4, c, P60) % P60) * uk % P60
    r = first_dirty(X, 60)
    return 60 if r < 0 else r

# ================================================================
# PART C — drop vs v3(m - 0/1/4):  the DROP LAW
#   m = c + 3^k * j (k = v3(m-c) max),  drop = k+1+rho(c,j) if rho <= k & k >= deg_c
#   deg_c: 4^c < 3^(k+1)  <=>  c=0: k>=0, c=1: k>=1, c=4: k>=5
# ================================================================
DEG = {0: 0, 1: 1, 4: 5}
def v3(x):
    v = 0
    while x % 3 == 0: x //= 3; v += 1
    return v

per_m = []                # [m, drop, kmax, winning_c, j, e]
e_hist = Counter(); no_valid = []; mism = []
match = 0
max_drop_by_k = {}
for m in range(5, 3001):
    drop = dropm[m]
    cands = []
    for c in (0, 1, 4):
        k = v3(m - c)
        if k >= DEG[c]:
            j = (m - c) // P[k]
            r = rho(c, j)
            if r <= k:
                cands.append((k + 1 + r, c, k, j, r))
    kmax = max(v3(m - c) for c in (0, 1, 4))
    e = drop - (kmax + 1)
    e_hist[e] += 1
    if not cands:
        no_valid.append(m)
        per_m.append([m, drop, kmax, -1, 0, e])
    else:
        best = min(cands)
        if best[0] == drop:
            match += 1
            per_m.append([m, drop, kmax, best[1], best[3], e])
        else:
            mism.append((m, drop, best))
            per_m.append([m, drop, kmax, best[1], best[3], e])
    max_drop_by_k.setdefault(kmax, [0, 0])
    if drop > max_drop_by_k[kmax][0]:
        max_drop_by_k[kmax] = [drop, m]
sup_e = max(e_hist)
worst_e = sorted([r for r in per_m if r[5] >= max(3, sup_e - 2)], key=lambda z: -z[5])[:12]
winner_c = Counter(r[3] for r in per_m if r[3] >= 0)
print(f"[C] drop-law matches {match}/2996; no-valid-c: {len(no_valid)}; mismatches: {len(mism)}; "
      f"sup e = {sup_e}  t={el()}s")
if mism[:5]: print("    mismatches sample:", mism[:5])
if no_valid[:10]: print("    no-valid m:", no_valid[:10])

# ================================================================
# PART D — rho(c,j) growth over j <= 10^6 (u* version)
# ================================================================
P9 = P[9]
clean9 = set(clean_residues(9))
rho_table_small = {c: {} for c in (0, 1, 4)}   # j <= 2000, 3 !| j
growth = {c: {} for c in (0, 1, 4)}
rho_hist = {c: Counter() for c in (0, 1, 4)}
sup_by_J = {c: {} for c in (0, 1, 4)}
tops = {c: [] for c in (0, 1, 4)}
CHECKJ = sorted(set([10**i for i in range(2, 7)] + [P[i] for i in (4, 6, 8, 10, 12)]))
for c in (0, 1, 4):
    V9 = V[c] % P9
    sup = -1
    for j in range(1, 1000001):
        if j % 3 == 0: continue
        X = (j * V9) % P9
        if X in clean9:
            r = rho(c, j)          # deep scan with u*
        else:
            r = 0
            while X % 3 != 2: X //= 3; r += 1
        rho_hist[c][r] += 1
        if r > sup:
            sup = r; tops[c].append([r, j])
        if j <= 2000:
            rho_table_small[c][j] = r
        for CJ in CHECKJ:
            if j == CJ:
                sup_by_J[c][CJ] = sup
    growth[c] = {'sup_rho': sup, 'growth_at_J': {str(k): v for k, v in sorted(sup_by_J[c].items())},
                 'top_records': tops[c][-8:]}
    print(f"[D] c={c}: sup rho (j<=1e6, 3!|j) = {growth[c]['sup_rho']}; "
          f"growth {growth[c]['growth_at_J']}  t={el()}s")

# ================================================================
# PART F — I10 u_L-perturbation: delta rows L+1..L+6 of child r+3^L vs parent
#   identity: (W_child - W_parent)/3^(L+1) == (W mod 3^6)*(u* mod 3^6)  (mod 3^6)  [t=1]
#                                                                2*u*            [t=2]
# ================================================================
u6 = u_star % 729
D1 = {w: digits3((w * u6) % 729, 6) for w in clean_residues(6)}
chk1 = viol1 = chk2 = viol2 = 0
for L in range(6, DMAX):
    p3a = P[L + 1]
    for (r, W) in levels[L]:
        w6 = W % 729
        Wc = (W * g[L]) % M
        if ((Wc - W) // p3a) % 729 == (w6 * u6) % 729: chk1 += 1
        else: viol1 += 1
        Wc2 = (W * g2[L]) % M
        if ((Wc2 - W) // p3a) % 729 == (w6 * (2 * u6 % 729)) % 729: chk2 += 1
        else: viol2 += 1
print(f"[F] I10 delta: t=1 checked {chk1} viol {viol1}; t=2 checked {chk2} viol {viol2}  t={el()}s")

# ================================================================
# PART G — structure near paid points: spine tail law
#   rows L+1+i of 4^(c+3^L)  ==  digit_i(V_c)   for L >= 5, i <= L-1
# ================================================================
spine_ok = spine_tot = 0
spine_detail = []
for L in range(5, 15):
    for c in (0, 1, 4):
        m = c + P[L]
        Wb = pow(4, m, P[L + 2 + 26])
        for i in range(0, min(L - 1, 26) + 1):
            spine_tot += 1
            if (Wb // P[L + 1 + i]) % 3 == V_digits[c][i]:
                spine_ok += 1
            elif len(spine_detail) < 5:
                spine_detail.append([L, c, i, (Wb // P[L + 1 + i]) % 3, V_digits[c][i]])
# drops of the pure spine exponents 3^L, 1+3^L, 4+3^L
spine_drops = {}
for c in (0, 1, 4):
    for L in range(0, 13):
        m = c + P[L]
        if m < 5: continue
        W = pow(4, m, P[64])
        d = first_dirty(W, 64)
        spine_drops[f"c{c}_L{L}"] = [m, d, L + 1 + rho(c, 1)]
print(f"[G] spine tail law: {spine_ok}/{spine_tot} digit matches  t={el()}s")
if spine_detail: print("    spine mismatches:", spine_detail)

# ================================================================
# PART H — family checks beyond 3000:  m = c + 3^k j, k=5..12, small j
# ================================================================
fam_ok = fam_tot = fam_invalid = 0
fam_bad = []
for c in (0, 1, 4):
    for k in range(5, 13):
        for j in (1, 2, 4, 5, 7, 8, 10, 11, 13, 14):
            m = c + P[k] * j
            r = rho(c, j)
            if r > k:
                fam_invalid += 1; continue
            pred = k + 1 + r
            W = pow(4, m, P[64])
            d = first_dirty(W, 64)
            fam_tot += 1
            if d == pred: fam_ok += 1
            else: fam_bad.append([c, k, j, m, d, pred])
print(f"[H] family drop-law: {fam_ok}/{fam_tot} match ({fam_invalid} invalid skipped); bad: {fam_bad[:5]}  t={el()}s")

# ================================================================
# DUMP
# ================================================================
out = {
  'meta': {'agent': 'I14', 'frame': 'PURE DATA ASSAULT', 'DMAX': DMAX, 'drop_range': [0, 3000],
           'law1_violations': len(law1_violations), 'elapsed_s': el()},
  'survivors': {str(L): survivors[L] for L in range(0, DMAX + 1)},
  'level_stats': {str(L): level_stats[L] for L in level_stats},
  'pernode_children_raw_L0_12': {str(L): pernode_raw[L] for L in pernode_raw},
  'paid_records': paid_records, 'spine_records': spine_records,
  'drop_levels_0_3000': {str(m): dropm[m] for m in range(0, 3001)},
  'drop_hist_5_3000': {str(k): v for k, v in sorted(drop_hist_5_3000.items())},
  'max_drop_by_kmax': {str(k): v for k, v in sorted(max_drop_by_k.items())},
  'v3_drop_analysis': {
      'per_m': per_m, 'e_hist': {str(k): v for k, v in sorted(e_hist.items())},
      'sup_e': sup_e, 'match': match, 'no_valid_c': no_valid, 'mismatches': mism,
      'winner_c_hist': {str(k): v for k, v in sorted(winner_c.items())},
      'worst_e': worst_e},
  'u_star': {'digits60': u_star_digits, 'is_log4_over_3': True,
             'uL_stabilization_L_le_50': uL_ok, 'V_digits40': {str(c): V_digits[c] for c in V},
             'rho_c1': {'c0': rho(0,1), 'c1': rho(1,1), 'c4': rho(4,1)}},
  'rho_table_j_le_2000': {str(c): rho_table_small[c] for c in (0,1,4)},
  'rho_growth_to_1e6': {str(c): growth[c] for c in (0,1,4)},
  'I10_delta': {'table_D1_w_to_w_ustar_mod729': {str(k): v for k, v in D1.items()},
                't1_checked': chk1, 't1_violations': viol1,
                't2_checked': chk2, 't2_violations': viol2},
  'spine': {'tail_law_matches': spine_ok, 'tail_law_total': spine_tot,
            'spine_drops_vs_pred': spine_drops},
  'family_checks_k5_12': {'ok': fam_ok, 'tot': fam_tot, 'invalid': fam_invalid, 'bad': fam_bad[:20]},
}
with open('/home/z/my-project/swarm/I14-data.json', 'w') as f:
    json.dump(out, f, separators=(',', ':'))
print(f"[OUT] JSON written  t={el()}s")
print("=== SUMMARY ===")
print("LAW1 violations:", len(law1_violations))
print("drop-law match:", match, "/ 2996;  no-valid:", len(no_valid), " mism:", len(mism))
print("e_hist:", dict(sorted(e_hist.items())))
print("max_drop_by_kmax:", {k: v for k, v in sorted(max_drop_by_k.items())})
print("rho(c,1):", {c: rho(c, 1) for c in (0,1,4)}, " V_c digits[0:10]:", {c: V_digits[c][:10] for c in V})
print("sup rho j<=1e6:", {c: growth[c]['sup_rho'] for c in (0,1,4)})
print("growth c=0:", growth[0]['growth_at_J'])
print("spine tail law:", spine_ok, "/", spine_tot)
