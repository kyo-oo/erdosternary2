#!/usr/bin/env python3
# A30 (Op 128, Wave A quick auditor) — QUICK VERIFY of I04-wave-digit-engine.md §stabilized_tower_read.
# (1) STR: trit(S+k) of 4^(3^S*e) == trit(k-1) of lteCoeff(k-1)*e, for S<=10, k<=6 (k<=S+1), e<=100.
# (2) selector_transition identity + its 2-of-3 law on 10000 random (K,L) states.
import random
random.seed(3030)

def trit(X, p): return (X // 3**p) % 3
def pd(E, p): return (pow(4, E, 3**(p+1)) // 3**p) % 3     # trit p of 4^E
def lteCoeff(j): return (4**(3**j) - 1) // 3**(j+1)        # banked def: tailmod(j,1) (i07)

# cross-check lteCoeff vs A13's cube recurrence LTE[j+1]=LTE[j]+3^(j+1)LTE[j]^2+3^(2j+1)LTE[j]^3
REC = [1]
for r in range(6):
    REC.append(REC[-1] + 3**(r+1)*REC[-1]**2 + 3**(2*r+1)*REC[-1]**3)
assert all(REC[j] == lteCoeff(j) for j in range(7)), "lteCoeff definition mismatch"
gam = [lteCoeff(j) % 3**(j+1) for j in range(1, 8)]
print("gamma_1..7 =", gam, "(I04 claims 7,16,16,178,664,664,2851); recurrence cross-check: OK")

# --- (1) STR sweep: S<=10, k<=6, in-hypothesis k<=S+1, e<=100 ---
tot = match = 0; fails = []
for S in range(1, 11):
    for k in range(1, 7):
        if k > S + 1: continue                     # hypothesis k <= S+1
        C = lteCoeff(k - 1)
        for e in range(0, 101):
            tot += 1
            if pd(3**S * e, S + k) == trit(C * e, k - 1): match += 1
            else: fails.append((S, k, e))
print(f"STR (S<=10, k<=6, k<=S+1, e<=100): {match}/{tot} MATCH, failures = {len(fails)} {fails[:5]}")
sh = sum(1 for S in range(1, 7) for e in range(101)
         if pd(3**S * e, 2*S + 2) != trit(lteCoeff(S + 1) * e, S + 1))
print(f"  sharpness probe just outside box (k=S+2, S<=6, e<=100): {sh} mismatches (boundary real)")

# --- (2) selector_transition + 2-of-3 law, 10000 random states ---
N = 10000
id_bad = ok23 = 0
for _ in range(N):
    L = random.randrange(0, 12)
    K = random.randrange(0, 10**6)
    P = 3**L
    p = K % P
    base = pd(p, L + 1)
    if pd(K, L + 1) != (base + (K // P) % 3) % 3: id_bad += 1        # the identity
    ds = [pd(p + t * P, L + 1) for t in range(3)]                    # 3 children, DIRECT read
    if sorted(ds) == [0, 1, 2]: ok23 += 1                             # => exactly 2 clean, 1 dirty
print(f"selector_transition identity, {N} random (K,L): failures = {id_bad}")
print(f"2-of-3 law (children p+t*3^L read all 3 digits at row L+1 => exactly 2 clean/1 dirty): {ok23}/{N} states OK")
print("VERDICT:", "VERIFIED" if (match == tot and id_bad == 0 and ok23 == N) else "FAILURES FOUND")
