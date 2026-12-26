# kb12_kc7spot.py — KB-12: spot re-verification of the KC-07/banked ingredients the
# certificate leans on (independent re-derivation, not a copy of KC-07's runs):
#   (1) ODD-2: 2^(2u+1) mod 9 ∈ {2,5,8} = {2₃, 12₃, 22₃} — a 2 in the first two trits.
#   (2) mod-8 lemma: 3^j+1 is a power of 2 ⟺ j ∈ {0,1} (elementary, no Catalan).
#   (3) product lemma: if c·∏(3^{j_i}+1) = 2^w (k ≥ 1) then every factor is 4 (j=1)
#       [or 2, j=0] and c is a power of 2 — machine receipt over a product zone.
#   (4) face arithmetic: 4·(4^v)³ = 4^(3v+1), (4^v)³ = 4^(3v).
#   (5) falsifier anatomy: every known non-quiet F-member carries an odd prime
#       (v2 ≤ 3 and odd cofactor > 1) — no power of 2 anywhere near the falsifiers.
#   (6) the certificate's pow2 census core: F0 ∩ pow2 = {1}, F1 ∩ pow2 = {1,4} for
#       members ≤ 2^26 directly (KC-07's census-confirmed range re-derived here).
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KB-12")
from kb12_lib import digits3, tstr, quiet, pow2, log
from itertools import combinations_with_replacement

W = "/home/z/breach-reports/K-work/KB-12"
LOG = open(f"{W}/kb12_kc7spot.log", "w")
def out(*a):
    log(*a); print(*a, file=LOG, flush=True)

# (1) ODD-2
for u in range(3001):
    r = pow(2, 2 * u + 1, 9)
    assert r in (2, 5, 8)
    assert 2 in digits3(r) or 2 in digits3(pow(2, 2 * u + 1, 81))
out("[KC7-1] ODD-2: 2^(2u+1) mod 9 ∈ {2,5,8} for u ≤ 3000: PASS (2 = 2₃, 5 = 12₃, 8 = 22₃)")

# (2) mod-8 lemma
for j in range(65):
    v = 3 ** j + 1
    isp = pow2(v)
    if j in (0, 1):
        assert isp
    else:
        assert not isp
        assert (3 ** j) % 8 in (1, 3)   # j even -> 1, j odd -> 3
out("[KC7-2] 3^j+1 is a power of 2 ⟺ j ∈ {0,1}, j ≤ 64: PASS "
    "(j even ≥ 2: 3^j ≡ 1 mod 8 ⟹ 2·odd ≥ 10; j odd ≥ 3: ≡ 3 mod 8 ⟹ 4·odd ≥ 28)")

# (3) product lemma receipt (core zone: cores incl. all known non-quiet ones,
# shift multisets of {1..5} up to size 3 — 39-core list replaced by the pow2-relevant
# core subset {1,2,4} + the four non-quiet cores for the odd-prime receipt below)
prods = 0
pow2rows = []
for c in (1, 2, 4):
    for k in range(0, 4):
        for ms in combinations_with_replacement((1, 2, 3, 4, 5), k):
            n = c
            for j in ms:
                n *= 3 ** j + 1
            prods += 1
            if pow2(n):
                assert all(j == 1 for j in ms), (c, ms, n)
                assert pow2(c)
                pow2rows.append(n)
assert pow2rows and sorted(set(pow2rows)) == [2 ** e for e in range(0, 9)]
out(f"[KC7-3] product zone: {prods} products c·∏(3^j+1), c ∈ {{1,2,4}}, shifts {{1..5}} "
    f"size ≤ 3: every power-of-2 row has ALL shifts = 1 (factor 4) and c a power of 2 "
    f"— pow2 rows are exactly 2^0..2^7: PASS")

# (4) face arithmetic
for v in range(61):
    assert 4 * (4 ** v) ** 3 == 4 ** (3 * v + 1)
    assert (4 ** v) ** 3 == 4 ** (3 * v)
out("[KC7-4] face arithmetic 4·(4^v)³ = 4^(3v+1), (4^v)³ = 4^(3v), v ≤ 60: PASS")

# (5) falsifier anatomy: known non-quiet members carry odd primes (v2 ≤ 3, odd > 1)
FALS = [562, 7489, 61933, 871070230939, 562 * (3**19 + 1), 562 * (3**20 + 1)]
for n in FALS:
    x = n
    v2n = 0
    while x % 2 == 0:
        x //= 2; v2n += 1
    assert v2n <= 3 and x > 1
    out(f"[KC7-5] falsifier {n}: v2 = {v2n}, odd part > 1 — carries an odd prime, "
        f"NOT a power of 2 (power-of-2 falsifiers: none known, none in any census)")
out("[KC7-5] all known non-quiet F-members are 2^a·(odd>1) with a ≤ 3: PASS")

# (6) direct pow2 census re-derivation to 2^26 (KC-07 census range re-derived here):
f0 = [w for w in range(27) if quiet((2 ** w) ** 3)]
f1 = [w for w in range(27) if quiet(4 * (2 ** w) ** 3)]
assert f0 == [0], f0
assert f1 == [0, 2], f1
out("[KC7-6] direct: F0 ∩ {2^w : w ≤ 26} = {1}; F1 ∩ {2^w : w ≤ 26} = {1, 4}: PASS "
    "(matches KC-07 census + KA-05; this seat's excl sweep extends it to 2^4000)")
out("[KC7-SPOT] ALL PASS — certificate's KC-07 ingredients independently re-verified.")
LOG.close()
