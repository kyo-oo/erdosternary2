"""Task 2 (cube): exact carry geometry of Z = 4^eps * Y^3.   (corrected version -- see report, section 5)

(A) Two exact recurrences, both checked against the direct digits of 4^eps Y^3:
    (i)  column-sum carry:  c_n = sum_{i+j+k=n} y_i y_j y_k,  kappa_0 = 0,
         z_n = (4^eps c_n + kappa_n) mod 3,  kappa_{n+1} = (4^eps c_n + kappa_n - z_n)/3.
    (ii) quotient carry:   Y_p = Y mod 3^p,  C_p = floor(4^eps Y_p^3 / 3^p);
         d_0(Z) = d_0(Y);  d_p(Z) = C_p mod 3 for p >= 1;  and for p >= 1
         C_{p+1} = floor(C_p/3) + 4^eps Y_p^2 d_p + 4^eps Y_p d_p^2 3^p + 4^eps d_p^3 3^(2p-1).
(B) The carry alone is NOT a Markov state (same carry, same next digit, different next output digit).
(C) No finite-state digit transducer exists: the pair  (f Y_p^3 // 3^p, f (Y_p + 3^p)^3 // 3^p)
    is injective on [0, 3^p), so distinct prefixes of length p are inequivalent (continuation 0 or 1).
(D) Window structure:
    (D1) (C_p mod 3^w, Y_p mod 3^(w-1)) determines digits p .. p+w-1 for p >= w-1.   [sufficient]
    (D2a) (C_p mod 3^(w-1), Y_p mod 3^(w-1)) does not determine w digits.           [negative control]
    (D2b) (C_p mod 3^w, Y_p mod 3^(w-2)) does not determine w digits (w >= 3).      [negative control]
    (D3) stationary window automaton: for q >= w+1,
         C_{q+1} mod 3^(w+1) = ( floor(C_q/3) + f (Y mod 3^(w+1))^2 d_q ) mod 3^(w+1).   [exact]
"""
import os, sys, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from f01lib import digits_low, cube_carry_history, is_quiet

random.seed(114)


def Cq(eps, Yp, p):
    return (4 ** eps * Yp ** 3) // 3 ** p


def check_A(eps, Y):
    f = 4 ** eps
    Z = f * Y ** 3
    zd = digits_low(Z)
    yd = digits_low(Y)
    rows = cube_carry_history(eps, Y)
    # (i)
    ok_i = len(rows) >= len(zd)
    for (n, k, c, z, kn) in rows:
        if n < len(zd) and zd[n] != z: ok_i = False
        if n >= len(zd) and z != 0: ok_i = False
        if not (z + 3 * kn == f * c + k and 0 <= z <= 2 and kn >= 0): ok_i = False
    # independent recomputation of c_n by brute force over triples
    L = len(yd)
    for n in range(3 * L - 2):
        cn = sum(yd[i] * yd[j] * yd[k] for i in range(L) for j in range(L) for k in range(L) if i + j + k == n)
        if n < len(rows) and rows[n][2] != cn: ok_i = False
    # (ii)
    ok_ii = (zd[0] == yd[0]) if (zd and yd) else True
    for p in range(1, len(zd) + 1):
        Cp = Cq(eps, Y % 3 ** p, p)
        if (zd[p] if p < len(zd) else 0) != Cp % 3:
            ok_ii = False
        Yp = Y % 3 ** p
        d = yd[p] if p < len(yd) else 0
        Cn = Cq(eps, Y % 3 ** (p + 1), p + 1)
        rhs = Cp // 3 + f * Yp ** 2 * d + f * Yp * d ** 2 * 3 ** p + f * d ** 3 * 3 ** (2 * p - 1)
        if Cn != rhs:
            ok_ii = False
    return ok_i, ok_ii


sample = list(range(0, 400)) + [4 ** m for m in range(0, 13)] + [random.randrange(3 ** 12) for _ in range(300)]
sample += [sum(random.randrange(2) * 3 ** i for i in range(12)) for _ in range(150)]
A_i = A_ii = tot = 0
for eps in (0, 1, 2):
    for Y in sample:
        a, b = check_A(eps, Y)
        tot += 1
        A_i += a
        A_ii += b
print("(A) column-sum recurrence (with brute-force c_n) matches digits: %d/%d ;  quotient-carry recurrence: %d/%d" % (A_i, tot, A_ii, tot))

# (B) carry alone is not Markov
print("(B) carry alone is not a Markov state. Counterexamples (eps, p, Y_p, Y'_p, C_p, d_p -> next digit z, z'):")
found = 0
for eps in (0, 1):
    for p in (1, 2, 3):
        for Yp in range(0, 3 ** p):
            for Yq in range(Yp + 1, 3 ** p):
                if Cq(eps, Yp, p) != Cq(eps, Yq, p):
                    continue
                for d in (0, 1, 2):
                    z1 = Cq(eps, Yp + d * 3 ** p, p + 1) % 3
                    z2 = Cq(eps, Yq + d * 3 ** p, p + 1) % 3
                    if z1 != z2:
                        found += 1
                        if found <= 6:
                            print("    eps=%d p=%d  Y_p=%d  Y'_p=%d  C_p=%d  d_p=%d  ->  z=%d vs z'=%d" % (eps, p, Yp, Yq, Cq(eps, Yp, p), d, z1, z2))
print("    total (eps, p, Y_p, Y'_p, d_p) with equal full carry C_p and equal next digit but different next output: %d" % found)

# (C) injectivity of the pair of tails
print("(C) #distinct values of the pair (f Y_p^3 // 3^p, f (Y_p + 3^p)^3 // 3^p) over prefixes  (must equal #prefixes)")
for eps in (0, 1):
    for p in range(1, 9):
        vals = set((Cq(eps, y, p), Cq(eps, y + 3 ** p, p)) for y in range(3 ** p))
        qvals = set((Cq(eps, y, p), Cq(eps, y + 3 ** p, p)) for y in range(3 ** p) if y % 3 == 1 and is_quiet(y))
        single = set(Cq(eps, y, p) for y in range(3 ** p))
        print("    eps=%d p=%d: all prefixes %d distinct of %d ; quiet unit prefixes %d distinct of %d ; (single tail only: %d distinct)" % (eps, p, len(vals), 3 ** p, len(qvals), 2 ** (p - 1), len(single)))

# (D) window tests
def window_groups(eps, w, carry_mod, ymod, p_list, per=400):
    f = 4 ** eps
    groups = {}
    for p in p_list:
        for _ in range(per):
            Yp = random.randrange(3 ** p)
            key = (p, Cq(eps, Yp, p) % carry_mod, Yp % ymod)
            groups.setdefault(key, []).append(Yp)
    compared = bad = 0
    for (p, _, _), members in groups.items():
        if len(members) < 2:
            continue
        conts = [0] + [random.randrange(3 ** (w - 1)) if w >= 2 else 0 for _ in range(3)]
        for W in conts:
            ref = members[0] + W * 3 ** p
            refdig = tuple((f * ((ref % 3 ** (q + 1)) ** 3) // 3 ** q) % 3 for q in range(p, p + w))
            for other in members[1:]:
                compared += 1
                oth = other + W * 3 ** p
                dig = tuple((f * ((oth % 3 ** (q + 1)) ** 3) // 3 ** q) % 3 for q in range(p, p + w))
                if dig != refdig:
                    bad += 1
    return compared, bad


print("(D1) window (C_p mod 3^w, Y_p mod 3^(w-1)) determines the next w digits, p >= w-1:")
random.seed(7)
for eps in (0, 1):
    for w in (1, 2, 3, 4, 5):
        c, b = window_groups(eps, w, 3 ** w, 3 ** (w - 1), list(range(max(w - 1, 1), w + 3)))
        print("    eps=%d w=%d: within-group comparisons %d, disagreements %d" % (eps, w, c, b))
print("(D2a) negative control: window (C_p mod 3^(w-1), Y_p mod 3^(w-1)) does NOT determine w digits:")
for eps in (0, 1):
    for w in (2, 3, 4):
        c, b = window_groups(eps, w, 3 ** (w - 1), 3 ** (w - 1), list(range(w - 1, w + 3)))
        print("    eps=%d w=%d: within-group comparisons %d, disagreements %d (expected > 0)" % (eps, w, c, b))
print("(D2b) negative control: window (C_p mod 3^w, Y_p mod 3^(w-2)) does NOT determine w digits (w >= 3):")
for eps in (0, 1):
    for w in (3, 4, 5):
        c, b = window_groups(eps, w, 3 ** w, 3 ** (w - 2), list(range(w - 1, w + 3)))
        print("    eps=%d w=%d: within-group comparisons %d, disagreements %d (expected > 0)" % (eps, w, c, b))
print("(D2c) window (C_p mod 3^w, Y_p mod 3^(w-1)) one step too early (p = w-2) :")
for eps in (0, 1):
    for w in (2, 3, 4):
        c, b = window_groups(eps, w, 3 ** w, 3 ** (w - 1), [max(w - 2, 1)])
        print("    eps=%d w=%d p=%d: within-group comparisons %d, disagreements %d" % (eps, w, max(w - 2, 1), c, b))
print("(D3) stationary window automaton: C_{q+1} mod 3^(w+1) = (floor(C_q/3) + f (Y mod 3^(w+1))^2 d_q) mod 3^(w+1) for q >= w+1")
random.seed(11)
for eps in (0, 1):
    for w in (1, 2, 3, 5):
        f = 4 ** eps
        bad = tot = 0
        for _ in range(200):
            Y = random.randrange(3 ** 20)
            m = 3 ** (w + 1)
            yd = digits_low(Y, 24)
            for q in range(w + 1, 18):
                Cq_ = Cq(eps, Y % 3 ** q, q)
                pred = ((Cq_ // 3) + f * (Y % m) ** 2 * yd[q]) % m
                actual = Cq(eps, Y % 3 ** (q + 1), q + 1) % m
                tot += 1
                if pred != actual:
                    bad += 1
        print("    eps=%d w=%d: checks %d, failures %d" % (eps, w, tot, bad))
print("(D3') negative control: the same formula at q = w (one step too early) fails:")
for eps in (0, 1):
    for w in (1, 2, 3):
        f = 4 ** eps
        bad = tot = 0
        for _ in range(200):
            Y = random.randrange(3 ** 20)
            m = 3 ** (w + 1)
            yd = digits_low(Y, 24)
            q = w
            Cq_ = Cq(eps, Y % 3 ** q, q)
            pred = ((Cq_ // 3) + f * (Y % m) ** 2 * yd[q]) % m
            actual = Cq(eps, Y % 3 ** (q + 1), q + 1) % m
            tot += 1
            if pred != actual:
                bad += 1
        print("    eps=%d w=%d: checks %d, failures %d (expected > 0)" % (eps, w, tot, bad))
