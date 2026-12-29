"""KC-01 TASK 4 — COLLISION CENSUS CROSS-TAB, extended to all quiet cores at my disposal.

Families:
  ALL-ONES  r_t = (3^t-1)/2 (t ones in ternary),  t = 1..24
  ONE-PLUS p_t = 3^t + 1   (100...001 in ternary), t = 1..23

For every family member that is an F1 member (all r_t are, by Theorem D — re-verified
algebraically below; p_t for t=1 and t>=3), compute the FULL collision set
Col*(c) = {j in [1, M-1] : c*(3^j+1) in F1}, M = span(4c^3).

Algebraic laws verified on the way (independent re-derivations):
  (L1) 4 r_t^3 = r_t + 3^t + (r_t - 1) * 3^{2t}            [Theorem D, all-ones]
       -> r_t in F1 for ALL t, with X = 4r_t^3 having ones at {0..t} u {2t+1..3t-1}, span 3t.
  (L2) r_t * (3^t + 1) = r_{2t}   ->  t in Col(r_t) for ALL t >= 1 (since r_{2t} in F1).
  (L3) p_t in F1 for t = 1 or t >= 3 (t=2 dead: 4*10^3 = 4000 has a 2); X = 4p_t^3 has ones
       at {0,1,t+1,t+2,2t+1,2t+2,3t,3t+1}, span 3t+2 (t >= 3).
"""
import json, sys
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-01')
from kc01_lib import quiet, span, digits3, Xof, member, shift_factor, first2

OUT = {"allones": [], "oneplus": []}

def colstar(c, mu):
    """Full single-shift collision census: all j in [1, M-1] (+ boundary info j=M, j=M+1)."""
    X = Xof(c, mu)
    M = span(X)
    cs = [j for j in range(1, M) if member(c * shift_factor(j), mu)]
    # sanity: j=M dead, j=M+1 (clean) member — both hold for 3-free members with M>=2
    assert not member(c * shift_factor(M), mu)
    assert member(c * shift_factor(M + 1), mu)
    return M, cs

# ---- algebraic law verifications -------------------------------------------------------
for t in range(1, 25):
    r = (3 ** t - 1) // 2
    # (L1)
    assert 4 * r ** 3 == r + 3 ** t + (r - 1) * 3 ** (2 * t)
    X = 4 * r ** 3
    ones = set(i for i, d in enumerate(digits3(X)) if d == 1)
    assert ones == set(range(0, t + 1)) | set(range(2 * t + 1, 3 * t)), (t, sorted(ones))
    # span: top band {2t+1..3t-1} empty iff t=1, so span = 3t for t>=2, = 2 for t=1
    assert span(X) == (2 if t == 1 else 3 * t)
    assert quiet(X)  # r_t in F1 for ALL t (algebraic, not just swept)
    # (L2)
    if 2 * t <= 24:
        assert r * (3 ** t + 1) == (3 ** (2 * t) - 1) // 2
print("L1 (Theorem D) + L2 (r_t*(3^t+1)=r_{2t}) verified for t=1..24; r_t in F1 for all t<=24")

for t in range(1, 24):
    p = 3 ** t + 1
    inF = member(p, 1)
    expect = (t == 1) or (t >= 3)
    assert inF == expect, (t, p, inF)
    if inF:
        X = 4 * p ** 3
        if t >= 3:  # the four bands {0,1},{t+1,t+2},{2t+1,2t+2},{3t,3t+1} are separated iff t>=3
            ones = set(i for i, d in enumerate(digits3(X)) if d == 1)
            assert ones == {0, 1, t + 1, t + 2, 2 * t + 1, 2 * t + 2, 3 * t, 3 * t + 1}, (t, ones)
            assert span(X) == 3 * t + 2
        else:  # t = 1: bands collide, carries resolve to 256 = 100111_3
            assert t == 1 and X == 256
print("L3 verified: p_t in F1 exactly for t=1 or t>=3 (t<=23); X-digit layout + span 3t+2")

# ---- census sweep -----------------------------------------------------------------------
print("\nALL-ONES family (t, M, Col*):")
for t in range(1, 25):
    r = (3 ** t - 1) // 2
    M, cs = colstar(r, 1)
    OUT["allones"].append(dict(t=t, c=r, M=M, colstar=cs))
    print(f"  r_{t:>2}: M={M:>2}  Col*={cs}   (law predicts {{t}} = {{{t}}})")
    assert cs == [t], f"ALL-ONES law broken at t={t}: {cs}"
print("ALL-ONES LAW CONFIRMED: Col*_F1(r_t) = {t} for all t = 1..24 (t in Col algebraically for ALL t).")

print("\nONE-PLUS family (t, M, Col*):")
for t in range(1, 24):
    p = 3 ** t + 1
    if not member(p, 1):
        OUT["oneplus"].append(dict(t=t, c=p, member=False))
        print(f"  p_{t:>2} = {p}: NOT an F1 member (t=2 only)")
        assert t == 2
        continue
    M, cs = colstar(p, 1)
    OUT["oneplus"].append(dict(t=t, c=p, member=True, M=M, colstar=cs))
    print(f"  p_{t:>2}: M={M:>2}  Col*={cs}")
print("ONE-PLUS census complete, t = 1..23.")

with open('/home/z/breach-reports/K-work/KC-01/task4_census.json', 'w') as f:
    json.dump(OUT, f, indent=1)
print("TASK4 OK")
