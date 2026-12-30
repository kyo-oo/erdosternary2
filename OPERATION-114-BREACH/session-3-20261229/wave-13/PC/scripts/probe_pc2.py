# Operation 114, seat PC (Division C): second probe file -- the sharpness and core-scale laws.
# Run: python3 -I probe_pc2.py   (exact integers only)
def d(K, p):
    return pow(4, K, 3 ** (p + 1)) // 3 ** p % 3

def quiet(K, R):
    return all(d(K, p) != 2 for p in range(R))

out = []
# ---- Core 1 at the next scale: digit_{s+2}(4^(3^s)) = 2 for s >= 1; rows 0..s+1 quiet --------
ok = all(d(3 ** s, s + 2) == 2 and quiet(3 ** s, s + 2) for s in range(1, 13))
out.append(f"core 1: digit_(s+2)(4^(3^s)) = 2 and rows 0..s+1 quiet, s = 1..12: {ok}")
out.append("  c s % 9 for s = 1..6: " + str([(4 ** (3 ** s) - 1) // 3 ** (s + 1) % 9 for s in range(1, 7)]))

# ---- Core = 2 (mod 3): digit_(s+1)(4^(3^s * core)) = 2 ------------------------------------
bad = [(s, c) for s in range(1, 8) for c in range(2, 60, 3) if d(3 ** s * c, s + 1) != 2]
out.append(f"core = 2 mod 3 (cores 2..59, s = 1..7): digit_(s+1) = 2, violations {len(bad)}")

# ---- Prefix is sharp: for every anchor a and level s some trit b < 3 dies exactly at row s+1 --
bad = 0; n = 0
for a in range(0, 120):
    for s in range(0, 7):
        n += 1
        b = (5 - d(a, s + 1)) % 3
        if not (b < 3 and d(a + 3 ** s * b, s + 1) == 2):
            bad += 1
out.append(f"prefix sharp (anchors a < 120, s = 0..6: dead trit b = (5 - digit_(s+1)(4^a)) % 3 < 3 has digit_(s+1) = 2): checked {n}, violations {bad}")
qa = [a for a in range(0, 120) if quiet(a, 7)]
bad2 = sum(1 for a in qa for s in range(0, 7) if not quiet(a + 3 ** s * 0, s + 1) or
           not (d(a + 3 ** s * ((5 - d(a, s + 1)) % 3), s + 1) == 2 and quiet(a + 3 ** s * ((5 - d(a, s + 1)) % 3), s + 1)))
out.append(f"quiet anchors (rows 0..6 quiet, {len(qa)} of a < 120), s = 0..6: dead-trit member quiet in rows 0..s, digit 2 at row s+1: violations {bad2}")
bad = sum(1 for s in range(1, 9) if not (d(0 + 3 ** s * 2, s + 1) == 2 and quiet(3 ** s * 2, s + 1)))
out.append(f"anchor 0, member 3^s * 2: digit_(s+1) = 2, rows 0..s quiet (s = 1..8): violations {bad}")

# ---- Amplification count for the anchor a = 4 (rows 0..5 quiet) ------------------------------
line = []
for n in range(0, 6):
    s = 5
    cnt = sum(1 for beta in range(3 ** n) if quiet(4 + 3 ** s * beta, s + n + 1))
    line.append(f"n={n}:{cnt}/{2**n}")
out.append("classes below row 5+n+1 for anchor 4 at level 5: " + " ".join(line))

# ---- The forced family of a hypothetical counterexample, simulated on the real one K = 4 ----
# rows 0..s of 4^(4 + 3^s * b) equal those of 4^4 for every b (s = 1..6, b = 0..99)
bad = sum(1 for s in range(1, 7) for b in range(100) for p in range(s + 1)
          if d(4 + 3 ** s * b, p) != d(4, p))
out.append(f"Cantorian K = 4: rows 0..s of 4^(4 + 3^s b) equal those of 4^4 (s = 1..6, b < 100): violations {bad}")
# and the members are NOT Cantorian: first digit-2 row of 4^(4 + 3^5 b) for b = 0..9
out.append("  first digit-2 row of 4^(4 + 3^5 b), b = 1..9: " +
           str([next(p for p in range(60) if d(4 + 3 ** 5 * b, p) == 2) for b in range(1, 10)]))

# ---- Empirical content of the happy climb: a HappyCell (digit 2, carry 0 or 3) at a row >= 3 ----
def carry(K, p):
    x = pow(4, K, 3 ** p)
    return (4 * x) // 3 ** p
none = [K for K in range(8, 3001)
        if not any(d(K, p) == 2 and carry(K, p) in (0, 3) for p in range(3, 80))]
low = [K for K in range(8, 3001) if any(d(K, p) == 2 and carry(K, p) in (0, 3) for p in range(0, 3))]
out.append(f"happy climb (HappyCell at row >= 3), K = 8..3000: exponents with none {len(none)}; with a HappyCell below row 3: {len(low)}")
with open("probe_pc2.out", "w") as f:
    f.write("\n".join(out) + "\n")
print("\n".join(out))
