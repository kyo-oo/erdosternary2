# kg04_t1.py — TASK 1: NECESSITY AUDIT of the KC-04 signature (A)-(G).
# Focus: (B) seed-on-nonzero-ground (carry analysis closed), (D) the proposed refinement
# "prefix-cube 2-free on [p+2, 2p]" (tested against the four primitives), (A) mod-9 gate,
# (C) carry-1 injection, plus the two UNLISTED forced entries (C-term 1 at 2p+1, D-term 2 at 3p).
import random
import sys
sys.path.insert(0, "/home/z/breach-reports/K-work/KG-04")
from kg04_lib import (digs, tdig, quiet, first2, span, tri, supp2, terms, seed,
                      ground, seed_identity, ripple, split)

random.seed(11404)
CORES = [(562, 1), (7489, 1), (61933, 1), (871070230939, 4)]  # (core, mult): F0 x3, F1 x1

print("=== KG-04 T1a: the four primitives — window-machine necessity receipts ===")
for n, mult in CORES:
    p = first2(n)
    n0, w, A, B, C, D = terms(n, p, mult)
    cube = mult * n ** 3
    assert cube == A + B * 3 ** (p + 1) + C * 3 ** (2 * p + 1) + D * 3 ** (3 * p)
    assert quiet(cube), n
    a_p1 = tdig(A, p + 1)
    s = (mult * n0 * n0 * w) % 3
    # (B): ground in {1,2} + EXACT seed law + zero carry-in
    assert a_p1 in (1, 2), (n, a_p1)
    assert tdig(cube, p + 1) == (a_p1 + s) % 3
    assert all(tdig(cube, i) == tdig(A, i) for i in range(p + 1)), n   # c_p = 0 (Lemma 1)
    assert s == 2
    # (C): seed absorbed, carry 1 injected into p+2
    assert a_p1 + s in (3, 4) and tdig(cube, p + 1) == (a_p1 + s) % 3
    # unlisted forced entries: c0 = mult*n0*w^2 = 1 mod 3 at 2p+1; d0 = mult*w^3 = 2 mod 3 at 3p
    c0 = tdig(C, 0); d0 = tdig(D, 0)
    assert (c0, d0) == (1, 2), (n, c0, d0)
    # A's own 2s vs zones; window contents
    a2 = supp2(A)
    pre = [x for x in a2 if x <= p]
    win = [x for x in a2 if p + 2 <= x <= 2 * p]
    b_win = [i for i in range(p + 2, 2 * p + 1) if tdig(B, i - (p + 1)) != 0]
    cube_win = "".join(str(tdig(cube, i)) for i in range(p + 2, 2 * p + 1))
    rows, ok, _ = ripple(n, mult)
    assert ok
    print(f"core {n:>13} mult={mult} p={p}  a_p1={a_p1}  A={tri(A)}_3")
    print(f"   supp2(A)={a2}  pre-seed 2s (<=p): {pre}  A-2s in [p+2,2p]: {win}"
          f"   B-trits in window at cols {b_win}")
    print(f"   cube window [p+2,2p]=[{p+2},{2*p}] digits: '{cube_win}'  c0={c0} (at 2p+1)  d0={d0} (at 3p)")
    # every A-2 must be annihilated: at its column the running sum is != 2 mod 3 (cube quiet)
    for x in a2:
        a, b, c, d, cin, sm, dg, cout = rows[x]
        assert x >= p + 1 and dg in (0, 1), (n, x, dg)

print("\n=== KG-04 T1b: REFUTATION TEST of the proposed refined (D): 'A 2-free on [p+2, 2p]' ===")
n, mult = 871070230939, 4
p = first2(n)
n0, w, A, B, C, D = terms(n, p, mult)
a2win = [x for x in supp2(A) if p + 2 <= x <= 2 * p]
print(f"F1 primitive {n}: p={p}, window [{p+2},{2*p}], A-2s in window: {a2win}")
if a2win:
    x = a2win[0]
    rows, ok, _ = ripple(n, mult)
    a, b, c, d, cin, sm, dg, cout = rows[x]
    print(f"  -> column {x}: a={a} b={b} carry_in={cin} sum={sm} digit={dg}: the A-2 IS in the")
    print(f"     window and the member is ALIVE (b-trit {b} at column {x} = B-trit {x-(p+1)} absorbs it).")
    print("  ==> 'prefix-cube 2-free on [p+2,2p]' is NOT a necessary condition. REFUTED as stated.")
else:
    print("  (no A-2 in window on this core — statement not refuted here)")

print("\n=== KG-04 T1c: (A) mod-9 gate necessity — c = 7 mod 9 dies at column 2, BOTH faces ===")
# Proof: c = 1+3u; c^3 = 1 + 9u + 27u^2 + 27u^3 = 1 + 9u(1+3u+3u^2); u = 2 mod 3 =>
# c^3 = 1 + 18*(1+6+12)=... exact: c^3 ≡ 19 = 201_3 (mod 27); 4c^3 ≡ 76 ≡ 22 = 211_3 (mod 27).
cnt = 0
for _ in range(100000):
    u = random.randrange(1, 10 ** 12)
    c = 1 + 3 * u
    if c % 9 != 7:
        continue
    cnt += 1
    assert tdig(c ** 3, 2) == 2, c            # F0 face dies at column 2
    assert tdig(4 * c ** 3, 2) == 2, c        # F1 face dies at column 2
    assert first2(c ** 3) == 2 and first2(4 * c ** 3) == 2
print(f"random c = 7 mod 9 (both faces): {cnt} cases, ALL die with first 2 at column 2  -> (A) mod-9 in {{1,4}} NECESSARY")
for n, mult in CORES:
    assert n % 9 in (1, 4), (n, n % 9)
print("four primitives mod 9:", [(n, n % 9) for n, _ in CORES], "all in {1,4} OK")

print("\n=== KG-04 T1d: adversarial carry test — seed identity + zero-carry-in on RANDOM n ===")
# For ANY n (member or not) with first2 = p >= 1, n = 1 mod 3: digits 0..p of mult*n^3
# equal digits of A (no ripple below the seed), and d_{p+1} = (a_{p+1} + 2) mod 3 EXACTLY.
viol = 0
tested = 0
for trial in range(200000):
    bits = random.randrange(8, 400)
    n = random.getrandbits(bits) | 1          # odd
    mult = 1 if trial % 2 == 0 else 4
    if n % 3 != 1:
        n += 3 - (n % 3) if n % 3 == 2 else 0
        if n % 3 != 1:
            n += 1
        if n % 3 != 1:
            continue
    r = seed_identity(n, mult)
    if r is None:
        continue
    tested += 1
    if not (r["law_ok"] and r["low_ok"] and r["s"] == 2):
        viol += 1
        print("VIOLATION", n, mult, r)
        break
print(f"random n (both mults): {tested} window splits tested, violations of the exact seed law"
      f" / zero-carry-in: {viol}")
print("(this is the machine face of Lemma 1+2: the carry into p+1 is STRUCTURALLY 0 —")
print(" the other three binomial terms are all 0 mod 3^(p+1) — no quietness used.)")

print("\n=== KG-04 T1e: necessity classification of (A)-(G) — data ===")
# (E) bottom/top digits of the quiet cube;  (G) family twos; quick receipts.
for n, mult in CORES:
    cube = mult * n ** 3
    assert tdig(cube, 0) == 1 and tdig(cube, span(cube) - 1) == 1
print("(E) unit-1 bottom and top digit on all four quiet cubes: OK (necessary: n=1 mod 3 => cube=1 mod 3;")
print("    a quiet number's leading trit is 1 by definition).")
print("ALL CHECKS: PASS")
