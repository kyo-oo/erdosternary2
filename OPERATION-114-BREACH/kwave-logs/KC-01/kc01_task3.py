"""KC-01 TASK 3 — THE COLLISION-POWER COLLISION: reduction of power-of-2 F-members to the
primitive question (KB division).

Pieces (each machine-verified here, proofs in report §3):
  (P1) 3^j + 1 = 2^e  <=>  j in {0,1}   [elementary LTE proof; numeric sweep j<=200]
       and odd part of 3^j+1 is >= 5 for every j >= 2.
  (P2) Odd-prime carriage: every one of the 6 non-quiet cores/members carries an odd prime
       (562 = 2*281; 7489, 61933, 871070230939 = 254731*3419569 odd; descendants inherit);
       hence c*prod(3^j+1) is NEVER a power of 2, for ANY shifts (incl. j in {0,1}) —
       verified on every product enumerated in tasks 1-2 (spot + exhaustive within boxes).
  (P3) Primitive correspondence: 2^e in F0  <=> e even and 4^{3e/2} quiet;
                                  2^e in F1  <=> e even and 4^{3e/2+1} quiet.
       Verified e <= 80.  Hence F-membership of powers of 2 is EXACTLY the primitive question.
  (P4) 4^m quiet <=> m in {0,1,4} for m <= 60 (evidence; general = KB division).
       Combined with (P3): F0/F1 contain no power of 2 beyond {1,4} for e <= 80.
  (P5) Theorem 1 (banked, r=2 rung) re-verified: 4^{3v+2} never quiet, v <= 25.
"""
import json, sys
from sympy import factorint
sys.path.insert(0, '/home/z/breach-reports/K-work/KC-01')
from kc01_lib import quiet, span, Xof, member, is_pow2, v2, shift_factor

OUT = {}

def odd_part(n):
    return n >> v2(n)

# (P1) 3^j+1 a power of 2 only for j in {0,1}; odd part >= 5 for j >= 2
p1 = dict(pow2_js=[], min_oddpart=10**9)
for j in range(0, 201):
    v = 3 ** j + 1
    if is_pow2(v):
        p1["pow2_js"].append(j)
    if j >= 2:
        p1["min_oddpart"] = min(p1["min_oddpart"], odd_part(v))
assert p1["pow2_js"] == [0, 1], p1
assert p1["min_oddpart"] >= 5
OUT["P1"] = p1
print("P1:", p1)

# (P2) odd-prime carriage of the 6 non-quiet cores
CORES6 = [(562, 0), (7489, 0), (61933, 0), (871070230939, 1),
          (1959572833924, 0), (653190945016, 0)]
p2 = {}
for (c, mu) in CORES6:
    f = factorint(c)
    odd = {q: e for q, e in f.items() if q != 2}
    assert odd, f"{c} carries NO odd prime?!"
    p2[str(c)] = dict(factorization=f"{c} = " + " * ".join(
        (str(q) if e == 1 else f"{q}^{e}") for q, e in sorted(f.items())),
        smallest_odd_prime=min(odd))
OUT["P2"] = p2
for k, v in p2.items():
    print("P2:", v["factorization"])

# (P2b) the algebraic no-power-of-2 lemma verified on ALL products in the task-1/2 boxes:
#   any product c*(3^{j1}+1)*(3^{j2}+1) with c carrying odd prime q keeps q | product.
for (c, mu) in [(562, 0), (871070230939, 1)]:
    q = min(p for p in factorint(c) if p != 2)
    cnt = 0
    for j1 in range(0, 41):
        for j2 in range(0, 41):
            n = c * shift_factor(j1) * shift_factor(j2)
            assert n % q == 0
            assert not is_pow2(n)
            cnt += 1
    print(f"P2b: {c}: q={q} divides all {cnt} products [0,40]^2; none is a power of 2")
    OUT.setdefault("P2b", {})[str(c)] = dict(q=q, products_checked=cnt)

# (P3) primitive correspondence, e <= 80
p3 = dict(F0_powers=[], F1_powers=[], corr_checks=0)
for e in range(0, 81):
    n = 2 ** e
    inF0 = member(n, 0)
    inF1 = member(n, 1)
    if inF0: p3["F0_powers"].append(e)
    if inF1: p3["F1_powers"].append(e)
    # correspondence: 2^e in F0 <=> e even and 4^{3e/2} quiet
    if e % 2 == 0:
        v = e // 2
        assert inF0 == quiet(4 ** (3 * v)), f"F0 correspondence fails at e={e}"
        assert inF1 == quiet(4 ** (3 * v + 1)), f"F1 correspondence fails at e={e}"
        p3["corr_checks"] += 1
    else:
        assert not inF0 and not inF1, f"odd e={e} in F?!"
OUT["P3"] = p3
print("P3:", p3)

# (P4) 4^m quiet iff m in {0,1,4}, m <= 60
p4 = [m for m in range(0, 61) if quiet(4 ** m)]
assert p4 == [0, 1, 4], p4
OUT["P4"] = p4
print("P4: quiet powers of 4 up to m=60:", p4)

# (P5) banked Theorem 1 re-verified: 4^{3v+2} never quiet, v <= 25
for v in range(0, 26):
    assert not quiet(4 ** (3 * v + 2))
OUT["P5"] = "4^(3v+2) never quiet for v<=25: VERIFIED"
print("P5: done")

# quiet powers of 2 up to e=160 (harmless members; the falsifier-relevant ones are non-quiet)
qp2 = [e for e in range(0, 161) if quiet(2 ** e)]
OUT["quiet_powers_of_2_e160"] = qp2
print("quiet powers of 2, e<=160:", qp2)

with open('/home/z/breach-reports/K-work/KC-01/task3_power.json', 'w') as f:
    json.dump(OUT, f, indent=1)
print("TASK3 OK")
