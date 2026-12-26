"""KC-01 TASK 1 — INDEPENDENT re-derivation of the single-shift collision bound + census.

For each core/member c (mode mu) with quiet cube X of span M:
  * verify member(c) [X quiet], record M, first2(c), v3(c);
  * for every j in [1, M+3]: verdict member(c*(3^j+1)) by Method A (big-int) AND Method B
    (block convolution) — verdicts must agree;
  * EXPECTED (my derivation, to be verified): j >= M+1  => member (clean, 4 disjoint copies);
    j = M => DEAD (column 3M has total 2, carry-in 0) for 3-free c with M >= 2;
    hence Col*(c) = members with j in [1, M-1],  |Col*| <= M-1;
  * spot-check span formula: span(X*(3^j+1)^3) == 3j+M for j in {M+1, M+2}.
"""
import json, sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-01')
from kc01_lib import quiet, span, digits3, first2, Xof, member, offs, shift_factor
from kc01_lib import memberB, v2, is_pow2, cube_from_blocks, kfold_offsets

NONQUIET6 = [
    (562, 0, "562", "F0 primitive non-quiet core"),
    (7489, 0, "7489", "F0 primitive non-quiet core"),
    (61933, 0, "61933", "F0 primitive non-quiet core"),
    (871070230939, 1, "871070230939", "F1 primitive non-quiet core (the L1 falsifier)"),
    (1959572833924, 0, "1959572833924", "F0 non-quiet member = 562*(3^20+1) (clean descendant)"),
    (653190945016, 0, "653190945016", "F0 non-quiet member = 562*(3^19+1) (clean descendant)"),
]
QUIET10 = [
    (1, 1, "1", "ALL-ONES r_1 (also in F0)"),
    (4, 1, "4", "ALL-ONES r_2 = ONE-PLUS p_1"),
    (13, 1, "13", "ALL-ONES r_3"),
    (28, 1, "28", "ONE-PLUS p_3 (= 1*(3^3+1), clean descendant of 1)"),
    (40, 1, "40", "ALL-ONES r_4"),
    (82, 1, "82", "ONE-PLUS p_4"),
    (121, 1, "121", "ALL-ONES r_5"),
    (244, 1, "244", "ONE-PLUS p_5"),
    (364, 1, "364", "ALL-ONES r_6"),
    (730, 1, "730", "ONE-PLUS p_6"),
]

def census(c, mu, label, note):
    X = Xof(c, mu)
    M = span(X)
    assert quiet(X), f"{label}: X not quiet?!"
    assert member(c, mu)
    v3 = 0
    t = c
    while t % 3 == 0:
        v3 += 1; t //= 3
    row = dict(c=c, mu=mu, label=label, note=note, M=M, T=M + 1,
               first2c=first2(c), v3c=v3, colstar=[], jverdicts={}, span_checks={})
    for j in range(1, M + 4):
        n = c * shift_factor(j)
        mA = member(n, mu)
        okB, mB, _ = memberB(c, [j], mu)
        assert okB, f"{label} j={j}: method B value identity FAILED"
        assert mA == mB, f"{label} j={j}: METHOD DISAGREEMENT A={mA} B={mB}"
        row["jverdicts"][str(j)] = int(mA)
        if mA and j <= M - 1:
            row["colstar"].append(j)
    # clean-region + boundary expectations
    row["clean_all_member"] = all(row["jverdicts"][str(j)] == 1 for j in range(M + 1, M + 4))
    row["jM_dead"] = (row["jverdicts"][str(M)] == 0)
    # span formula spot-checks
    for j in (M + 1, M + 2):
        Xj = X * shift_factor(j) ** 3
        row["span_checks"][str(j)] = (span(Xj), 3 * j + M)
        assert span(Xj) == 3 * j + M
    return row

def main():
    rows = []
    for (c, mu, label, note) in NONQUIET6 + QUIET10:
        rows.append(census(c, mu, label, note))
        r = rows[-1]
        print(f"{label:>14} mu={r['mu']} M={r['M']:>3} T={r['T']:>3} first2(c)={r['first2c']:>3} "
              f"v3={r['v3c']} Col*={r['colstar']} clean(j>=T)={r['clean_all_member']} "
              f"j=M dead={r['jM_dead']}")
    # assertions of the THEOREM (single-shift finiteness + sharpening)
    for r in rows:
        assert r["clean_all_member"], f"{r['label']}: clean region broken at T=M+1?!"
        if r["v3c"] == 0 and r["M"] >= 2:
            assert r["jM_dead"], f"{r['label']}: j=M should be dead for 3-free core"
            assert all(1 <= j <= r["M"] - 1 for j in r["colstar"])
            assert len(r["colstar"]) <= r["M"] - 1
    # expected verdicts to cross-check with KA-06: non-quiet cores Col* = {}
    for r in rows[:6]:
        print(f"NON-QUIET {r['label']}: Col* = {r['colstar']}  (KA-06 claim: empty)")
    with open('/home/z/breach-reports/K-work/KC-01/task1_single.json', 'w') as f:
        json.dump(rows, f, indent=1)
    print("TASK1 OK — all method-A/method-B verdicts agree; thresholds verified.")

if __name__ == '__main__':
    main()
