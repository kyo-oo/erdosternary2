# Operation 114, seat PC (Division C): exact-integer probes for the amplification law.
# Run: python3 -I probe_pc.py   (exact integers only)
def d(K, p):            # ternary digit p (LSB-indexed) of 4^K -- the fast exact oracle
    return pow(4, K, 3 ** (p + 1)) // 3 ** p % 3

def quiet(K, R):        # rows 0..R-1 of 4^K free of digit 2
    return all(d(K, p) != 2 for p in range(R))

def first2(K, cap=64):
    """least p with digit p of 4^K equal to 2, or None if none below `cap` (rows 0..cap-1 quiet)"""
    for p in range(cap):
        if d(K, p) == 2:
            return p
    return None

out = []
# ---- Law 1 (uniformity): for p <= s, digit p of 4^(a + 3^s b) = digit p of 4^a ------------
bad = 0; n = 0
for s in range(0, 7):
    for a in range(0, 40):
        for b in range(0, 25):
            for p in range(0, s + 1):
                n += 1
                if d(a + 3 ** s * b, p) != d(a, p):
                    bad += 1
out.append(f"L1 uniformity rows<=s unchanged: checked {n} digit identities, violations {bad}")

# ---- Law 2 (odometer at the anchor): digit s+1 of 4^(a+3^s b) = (digit s+1 of 4^a + b) % 3
bad = 0; n = 0
for s in range(0, 7):
    for a in range(0, 40):
        for b in range(0, 25):
            n += 1
            if d(a + 3 ** s * b, s + 1) != (d(a, s + 1) + b) % 3:
                bad += 1
out.append(f"L2 odometer at anchor row s+1: checked {n}, violations {bad}")

# ---- Law 3 (exact two): lifts a + t*3^s (t<3) quiet in rows 0..s+1  <=>  a quiet in rows 0..s
bad = 0; n = 0; cnt = {0: 0, 1: 0, 2: 0, 3: 0}
for s in range(0, 8):
    for a in range(0, 3 ** min(s, 5) + 30):
        surv = sum(1 for t in range(3) if quiet(a + t * 3 ** s, s + 2))
        cnt[surv] += 1
        for t in range(3):
            n += 1
            lhs = quiet(a + t * 3 ** s, s + 2)
            rhs = quiet(a, s + 1) and (d(a, s + 1) + t) % 3 != 2
            if lhs != rhs:
                bad += 1
        if (surv == 2) != quiet(a, s + 1):
            bad += 1
out.append(f"L3 exact-two iff: checked {n} lifts, violations {bad}; survivor-count histogram {cnt}")

# ---- Law 4 (amplification): quiet rows 0..R-1 at anchor a, s >= R-1 => all b quiet rows 0..R-1
bad = 0; n = 0
anchors = [a for a in range(0, 200) if quiet(a, 6)]
for a in anchors:
    f2 = first2(a, 8)
    R = 8 if f2 is None else f2          # rows 0..R-1 of 4^a are quiet (R = 8: no digit 2 below row 8)
    for s in range(R - 1, R + 4):
        for b in range(0, 40):
            n += 1
            if not quiet(a + 3 ** s * b, R):
                bad += 1
out.append(f"L4 amplification s>=R-1 all b: {len(anchors)} anchors (rows<6 quiet), checked {n}, violations {bad}")

# ---- Law 5 (class uniformity): for s < R-1 quietness of rows 0..R-1 depends only on b mod 3^(R-1-s)
bad = 0; n = 0
for a in [0, 1, 4, 13]:
    f2 = first2(a, 9)
    for R in range(1, (9 if f2 is None else f2) + 1):
        for s in range(0, R - 1):
            m = 3 ** (R - 1 - s)
            for b in range(0, 2 * m + 3):
                n += 1
                if quiet(a + 3 ** s * b, R) != quiet(a + 3 ** s * (b % m), R):
                    bad += 1
            surv = sum(1 for beta in range(m) if quiet(a + 3 ** s * beta, R))
            if surv != 2 ** (R - 1 - s):
                bad += 1
out.append(f"L5 class uniformity + 2^(R-1-s) classes: checked {n}, violations {bad}")

# ---- The quiet tree: surviving classes mod 3^s below row s+1 (count 2^s) ---------------------
surv = [0]
line = []
for s in range(0, 9):
    nxt = sorted(x + t * 3 ** s for x in surv for t in range(3) if quiet(x + t * 3 ** s, s + 2))
    line.append(f"s={s+1}: {len(nxt)}")
    surv = nxt
out.append("quiet tree sizes " + " ".join(line))

# ---- Amplification STOPS at the shared prefix: quiet anchor a, member a + 3^s (b=1), first 2-row
rows = []
for a in [0, 1, 4, 13, 40, 121]:
    f2 = first2(a, 64)
    R = 64 if f2 is None else f2
    rows.append(f"a={a} (4^a quiet rows 0..{R-1}): member a+3^s first2 = " +
                " ".join(f"s{s}:{first2(a + 3**s, 80)}" for s in range(max(R - 1, 1), max(R - 1, 1) + 4)))
out.append("STOP (first digit-2 row of family member b=1):")
out.extend("  " + r for r in rows)

# ---- Same 3-free core at increasing scale: first digit-2 row of 4^(3^s * core) -----------------
for core in [1, 4, 13, 40, 121]:
    out.append(f"core {core}: first2(4^(3^s*core)) for s=0..7 = " +
               " ".join(str(first2(3 ** s * core, 60)) for s in range(8)))

# ---- Cantorian exponents known: 0, 1, 4 (full integer division, K below 6000) ----------------
cant = []
for K in range(6000):
    x = 4 ** K
    ok = True
    while x > 0:
        if x % 3 == 2:
            ok = False
            break
        x //= 3
    if ok:
        cant.append(K)
out.append("Cantorian exponents K < 6000 (exact big-integer division): " + str(cant))
with open("probe_pc.out", "w") as f:
    f.write("\n".join(out) + "\n")
print("\n".join(out))
