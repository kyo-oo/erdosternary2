"""KC-01 TASK 2 — MULTI-SHIFT COLLISIONS: 16-block structure, finiteness theorem, enumeration.

THEOREM (block count): for n = c*prod_{i=1..k}(3^{j_i}+1):
    X_n = X * prod (3^{j_i}+1)^3 = sum over the 4^k k-fold sums of O(j_i) of X*3^o.
  k=2: 16 blocks; k=3: 64 blocks. Verified as an integer identity on samples.

ENUMERATION (charter): c = 562 (F0) and c = 871070230939 (F1), all pairs j1,j2 in [1,40]^2
  (1600 pairs each; also [0,40]^2 = 1681 pairs as bonus — j=0 factor 2), FULL quietness of the
  cube, both methods; count members; verify all members non-powers-of-2.

EXTENSIONS (this seat):
  (E1) full PRIMARY COLLISION BOX per my reduction theorem: sorted a<=b, 1<=a<=M, a<=b<=3a+M+1
       — beyond the charter box [1,40]^2;
  (E2) TAIL reduction checks: for sample a (in and out of Col*), b >= 3a+M+2 must reproduce
       the single-shift verdict of a;
  (E3) NESTED-CLEAN boundary checks: (a, 3a+M+1) member (clean), (a, 3a+M) machine verdict;
  (E4) three-shift evidence: block identity on samples + full [1,40]^3 for 562 and [1,30]^3
       for the falsifier.
"""
import json, sys, time
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-01')
from kc01_lib import quiet, span, digits3, Xof, member, offs, shift_factor
from kc01_lib import memberB, v2, is_pow2, cube_from_blocks, kfold_offsets

OUT = {}

def two_shift_sweep(c, mu, label, jmax=40):
    """Charter box [1,40]^2 (and [0,40]^2 bonus). Full quietness, both methods."""
    X = Xof(c, mu); M = span(X)
    res = dict(label=label, M=M, T=M + 1, box_members=[], box_nonmembers_pow2=0,
               counts=dict(pairs=jmax * jmax, members=0, method_agree=0, pow2_members=0))
    # [1,40]^2
    for j1 in range(1, jmax + 1):
        for j2 in range(1, jmax + 1):
            n = c * shift_factor(j1) * shift_factor(j2)
            mA = member(n, mu)
            okB, mB, _ = memberB(c, [j1, j2], mu)
            assert okB
            assert mA == mB, f"{label} ({j1},{j2}) method disagreement"
            res["counts"]["method_agree"] += 1
            if mA:
                res["counts"]["members"] += 1
                assert not is_pow2(n), f"{label}: POWER OF 2 MEMBER at ({j1},{j2})!"
                res["box_members"].append([j1, j2, v2(n)])
    # [0,40]^2 bonus (includes j=0 => factor 2; skip (0,0) = c itself)
    bonus_members = []
    for j1 in range(0, jmax + 1):
        for j2 in range(0, jmax + 1):
            if j1 == 0 and j2 == 0:
                continue
            n = c * shift_factor(j1) * shift_factor(j2)
            if member(n, mu):
                bonus_members.append([j1, j2])
                assert not is_pow2(n), f"{label}: POWER OF 2 MEMBER at ({j1},{j2}) (bonus)!"
    res["bonus_0to40_members"] = bonus_members
    return res

def primary_box(c, mu, label):
    """EXTENSION E1: full primary collision box: sorted a<=b, 1<=a<=M, b<=3a+M+1."""
    X = Xof(c, mu); M = span(X)
    npairs = 0; members = []
    for a in range(1, M + 1):
        for b in range(a, 3 * a + M + 2):
            n = c * shift_factor(a) * shift_factor(b)
            npairs += 1
            if member(n, mu):
                assert not is_pow2(n)
                members.append([a, b])
    return dict(label=label, M=M, primary_pairs=npairs, primary_members=members,
                primary_member_count=len(members))

def tail_checks(c, mu, label):
    """EXTENSION E2: tail reduction. For sample a's: b >= 3a+M+2 => verdict == single verdict of a."""
    X = Xof(c, mu); M = span(X)
    single = {a: member(c * shift_factor(a), mu) for a in range(1, M + 1)}
    checks = 0; ok = 0
    for a in range(1, M + 1):
        for b in range(3 * a + M + 2, 3 * a + M + 6):  # 4 values of b per a
            n = c * shift_factor(a) * shift_factor(b)
            v = member(n, mu)
            assert v == single[a], f"{label}: TAIL REDUCTION FAILED a={a} b={b}"
            checks += 1; ok += 1
    return dict(label=label, tail_checks=checks, tail_ok=ok)

def nested_clean_checks(c, mu, label):
    """EXTENSION E3: nested-clean boundary: (a, 3a+M+1) must be member for a >= M+1;
    also record verdicts just below the boundary (clean-descendant collision zone)."""
    X = Xof(c, mu); M = span(X)
    out = []
    for a in list(range(M + 1, M + 4)):
        b = 3 * a + M + 1
        n = c * shift_factor(a) * shift_factor(b)
        assert member(n, mu), f"{label}: nested-clean ({a},{b}) NOT member?!"
        out.append([a, b, True])
    return dict(label=label, nested_clean_verified=out)

# ------------------------------ block-identity verification ----------------------------------
def block_identity_checks():
    """The 16/64-block identities as exact integer identities, with distinct-offset census."""
    ok16 = 0; ok64 = 0; coinc = {}
    for (j1, j2) in [(1, 1), (1, 2), (2, 2), (2, 3), (3, 5), (7, 11), (19, 40), (40, 40)]:
        O = kfold_offsets([j1, j2])
        assert len(O) == 16
        lhs = shift_factor(j1) ** 3 * shift_factor(j2) ** 3
        rhs = sum(3 ** o for o in O)
        assert lhs == rhs
        ok16 += 1
        coinc[f"{j1},{j2}"] = 16 - len(set(O))
    for (j1, j2, j3) in [(1, 1, 1), (2, 3, 5), (7, 11, 13), (19, 20, 40)]:
        O = kfold_offsets([j1, j2, j3])
        assert len(O) == 64
        lhs = shift_factor(j1) ** 3 * shift_factor(j2) ** 3 * shift_factor(j3) ** 3
        rhs = sum(3 ** o for o in O)
        assert lhs == rhs
        ok64 += 1
    return dict(id16_checked=ok16, id64_checked=ok64, coincident_offsets=coinc)

# ------------------------------ three-shift evidence ----------------------------------------
def three_shift_evidence(c, mu, label, jmax):
    X = Xof(c, mu); M = span(X)
    n3 = 0; mem3 = 0; agree = 0; members = []
    for j1 in range(1, jmax + 1):
        for j2 in range(j1, jmax + 1):
            for j3 in range(j2, jmax + 1):
                n = c * shift_factor(j1) * shift_factor(j2) * shift_factor(j3)
                mA = member(n, mu)
                if (j1, j2, j3) in [(1, 1, 1), (1, 2, 3), (2, 5, 5), (3, 3, 3), (jmax // 2, jmax // 2, jmax)]:
                    okB, mB, _ = memberB(c, [j1, j2, j3], mu)
                    assert okB and mA == mB
                    agree += 1
                n3 += 1
                if mA:
                    mem3 += 1
                    assert not is_pow2(n)
                    members.append([j1, j2, j3])
    return dict(label=label, triples=n3, members=mem3, methodB_cross=agree, member_triples=members)

def main():
    t0 = time.time()
    OUT["block_identities"] = block_identity_checks()
    print("block identities:", OUT["block_identities"])

    for (c, mu, label) in [(562, 0, "562"), (871070230939, 1, "871070230939")]:
        r = two_shift_sweep(c, mu, label, jmax=40)
        OUT[f"two_shift_40_{label}"] = r
        print(f"{label}: [1,40]^2 pairs={r['counts']['pairs']} members={r['counts']['members']} "
              f"(method A/B agree on all {r['counts']['method_agree']}) members list={r['box_members']}")
        print(f"{label}: [0,40]^2 bonus members (pairs incl. one j=0): {r['bonus_0to40_members']}")
        pb = primary_box(c, mu, label)
        OUT[f"primary_box_{label}"] = pb
        print(f"{label}: PRIMARY BOX pairs={pb['primary_pairs']} members={pb['primary_member_count']} {pb['primary_members']}")
        tc = tail_checks(c, mu, label)
        OUT[f"tail_{label}"] = tc
        print(f"{label}: tail checks {tc['tail_ok']}/{tc['tail_checks']} OK")
        nc = nested_clean_checks(c, mu, label)
        OUT[f"nested_{label}"] = nc
        print(f"{label}: nested-clean boundary verified: {nc['nested_clean_verified']}")

    e3a = three_shift_evidence(562, 0, "562", 40)
    OUT["three_shift_562"] = e3a
    print(f"562 three-shift [1,40]^3(sorted): triples={e3a['triples']} members={e3a['members']} "
          f"methodB cross-checks={e3a['methodB_cross']}")
    e3b = three_shift_evidence(871070230939, 1, "falsifier", 30)
    OUT["three_shift_falsifier"] = e3b
    print(f"falsifier three-shift [1,30]^3(sorted): triples={e3b['triples']} members={e3b['members']} "
          f"methodB cross-checks={e3b['methodB_cross']}")
    print(f"member triples 562: {e3a['member_triples'][:20]}{'...' if len(e3a['member_triples'])>20 else ''}")
    print(f"member triples falsifier: {e3b['member_triples'][:20]}{'...' if len(e3b['member_triples'])>20 else ''}")
    print(f"elapsed {time.time()-t0:.1f}s")
    with open('/home/z/breach-reports/K-work/KC-01/task2_multi.json', 'w') as f:
        json.dump(OUT, f, indent=1)
    print("TASK2 OK")

if __name__ == '__main__':
    main()
