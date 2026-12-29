#!/usr/bin/env python3
# KF-08 Task 1a — ODOMETER LAW: independent re-derivation + verification.
# LAW: for all P >= 1, v >= 0, integers r:
#         d_P(4^(v + r*3^(P-1))) = (d_P(4^v) + r) % 3.
# PROOF RE-DERIVED (see report §3):
#   e_P := (4^(3^(P-1)) - 1) / 3^P  (integer by LTE: v3(4^n-1) = 1 + v3(n)).
#   Cubing recursion (P >= 1): 4^(3^P) = (1 + e_P*3^P)^3
#       = 1 + e_P*3^(P+1) + e_P^2*3^(2P+1) + e_P^3*3^(3P)
#   => e_{P+1} = e_P + 3^P * e_P^2 + 3^(2P-1) * e_P^3      (*)
#   Every added term is divisible by 3 (P>=1, 2P-1>=1) and e_1 = (4-1)/3 = 1,
#   hence e_P === 1 (mod 3) for all P  [THE ODOMETER CONSTANT].
#   Then 4^(3^(P-1)) = 1 + e_P*3^P = 1 + 3^P + (e_P-1)*3^P  with 3 | e_P - 1
#   => 4^(3^(P-1)) === 1 + 3^P (mod 3^(P+1)).
#   Binomial (only two terms survive mod 3^(P+1), since 2P >= P+1):
#   (1 + 3^P*u)^r === 1 + r*3^P*u (mod 3^(P+1)) for any integer u, r >= 0.
#   So 4^(v + r*3^(P-1)) = 4^v * (4^(3^(P-1)))^r === 4^v*(1 + r*3^P)
#       === 4^v + r*3^P*4^v === 4^v + r*3^P  (mod 3^(P+1))   [4^v == 1 mod 3].
#   Digit extraction at column P turns "+ r*3^P (mod 3^(P+1))" into "+r mod 3".
#   THE "+r mod 3" MECHANISM: the carry from e_P*r is 3^P*(e_P-1)*r, which is
#   0 mod 3^(P+1) because e_P === 1 (mod 3); the trit-wrap carry when
#   v_{P-1}+r >= 3 goes to trit P+1 and NEVER pollutes digit P.
# Methods: m1 = digit law by powmod; m2 = the stronger residue-level congruence
#   4^(v+r*3^(P-1)) === 4^v + r*3^P (mod 3^(P+1)); m3 = e_P by direct powmod
#   vs by the cubing recursion (*). All big-int exact, no floats.
import random

random.seed(11408)
ok = True
counts = {"e_parity": 0, "e_exact": 0, "e_res": 0, "odometer_digits": 0,
          "odometer_residues": 0, "witness": 0}

def v3(n):
    v = 0
    while n and n % 3 == 0:
        v += 1; n //= 3
    return v

def d(p, X):  # ternary digit, p = 0 = units
    return (X // 3**p) % 3

# ---------- [m3] e_P: recursion (*) vs direct powmod; e_P == 1 mod 3 ----------
# exact big-int recursion, P = 1..10
e = 1  # e_1
assert (4**1 - 1)//3 == 1
for P in range(1, 11):
    e_next = (4**(3**P) - 1) // 3**(P+1)
    assert e_next == e + 3**P * e * e + 3**(2*P - 1) * e**3, f"e-recursion fail P={P}"
    assert e % 3 == 1, f"e_{P} not 1 mod 3"
    counts["e_exact"] += 1
    e = e_next
# high P by powmod (e_P mod 9 vs recursion mod 9), P = 1..40
e_rec = 1  # e_1 mod 9
assert (4**(3**0) - 1)//3**1 % 3 == 1
for P in range(1, 40):
    # recursion mod 9: e_{P+1} = e_P + 3^P e_P^2 + 3^(2P-1) e_P^3 (mod 9), P>=1 => last two terms 0 mod 9 when P>=2
    e_rec = (e_rec + (3**P * e_rec * e_rec + 3**(2*P - 1) * e_rec**3)) % 9
    e_dir = ((pow(4, 3**P, 3**(P + 3)) - 1) // 3**(P + 1)) % 9
    assert e_rec == e_dir, f"e recursion vs powmod mismatch P+1={P+1}"
    assert e_rec % 3 == 1, f"e_{P+1} not 1 mod 3"
    counts["e_parity"] += 1

# residue form: 4^(3^(P-1)) == 1 + 3^P (mod 3^(P+1)), P = 1..40
for P in range(1, 41):
    assert pow(4, 3**(P - 1), 3**(P + 1)) == (1 + 3**P) % 3**(P + 1), f"residue e fail P={P}"
    counts["e_res"] += 1
print(f"[m3] e_P: exact recursion P<=10 ({counts['e_exact']}), parity+recursion-mod-9 "
      f"P<=40 ({counts['e_parity']}), residue 4^(3^(P-1))=1+3^P mod 3^(P+1) P<=40 ({counts['e_res']}): ALL PASS")

# ---------- [m1/m2] odometer law, complete ranges ----------
# P = 1..9: ALL v < 3^P, r in {0..5} (covers each r mod 3 twice + trit-wrap carry)
for P in range(1, 10):
    M = 3**(P + 1)
    for v in range(3**P):
        base = pow(4, v, M)
        dv = (base // 3**P) % 3
        for r in range(6):
            w = v + r * 3**(P - 1)
            x = pow(4, w, M)
            # m1: digit law
            assert (x // 3**P) % 3 == (dv + r) % 3, f"digit-law fail P={P} v={v} r={r}"
            # m2: residue-level congruence (stronger)
            assert x == (base + r * 3**P) % M, f"residue fail P={P} v={v} r={r}"
            counts["odometer_digits"] += 1
            counts["odometer_residues"] += 1
# sampled large P = 10..18
for P in range(10, 19):
    M = 3**(P + 1)
    for _ in range(200):
        v = random.randrange(3**P)
        base = pow(4, v, M)
        dv = (base // 3**P) % 3
        for r in range(6):
            x = pow(4, v + r * 3**(P - 1), M)
            assert (x // 3**P) % 3 == (dv + r) % 3
            assert x == (base + r * 3**P) % M
            counts["odometer_digits"] += 1
            counts["odometer_residues"] += 1
print(f"[m1] odometer digit law: {counts['odometer_digits']} checks "
      f"(P<=9 complete: all v<3^P x r in 0..5; P=10..18: 200 random v each)")
print(f"[m2] residue congruence 4^(v+r*3^(P-1)) = 4^v + r*3^P (mod 3^(P+1)): "
      f"{counts['odometer_residues']} checks: ALL PASS")

# ---------- witness family (KE-04 A2): d_P(4^(r*3^(P-1))) = r mod 3 ----------
for P in range(1, 25):
    trip = tuple((pow(4, r * 3**(P - 1), 3**(P + 1)) // 3**P) % 3 for r in range(3))
    assert trip == (0, 1, 2), f"witness family fail P={P}: {trip}"
    counts["witness"] += 1
print(f"[witness] d_P(4^(r*3^(P-1))) = r (r=0,1,2), P=1..24 ({counts['witness']}): (0,1,2) all: PASS")

total = sum(counts.values())
print(f"TOTAL CHECKS: {total}")
print("KF08_ODOMETER: ALL_OK", total >= 50000)
