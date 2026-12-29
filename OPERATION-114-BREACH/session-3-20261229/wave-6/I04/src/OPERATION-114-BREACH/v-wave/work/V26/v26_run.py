import sys, os; sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from V6COMMON import d, digits_lsb, quiet, first2, span, face_decompose

CORES = [(562, 0), (7489, 0), (61933, 0), (871070230939, 1)]
R = []

# ---------- Q1: seed theorem on v<=500 faces (both eps) ----------
n_ok = n_id = 0; kills_at_seed = 0; bare = onground = 0
kill_le_p = 0
for v in range(5, 501):
    for eps in (0, 1):
        p, n0, w, A, B, C, D = face_decompose(v, eps)
        X = 4**(3*v+eps)
        assert X == A + B*3**(p+1) + C*3**(2*p+1) + D*3**(3*p)
        n_id += 1
        # second method: modular identity mod 3^{3p+60} and exact split of 4^v
        assert (4**v - (n0 + 3**p*w)) == 0 and n0 == 4**v % 3**p
        assert B % 3 == 2 and D % 3 == 2 and C % 3 == 1 and n0 % 3 == 1 and w % 3 == 2
        n_ok += 1
        k = first2(X)
        if k is not None and k < p+1: kill_le_p += 1
        if k == p+1:
            kills_at_seed += 1
            # ground analysis at seed column
            g = d(p+1, A)  # A's ground digit (blocks B,C,D start at p+1, 2p+1, 3p >= p+1)
            if g == 0: bare += 1
            else: onground += 1
R.append(f"Q1 seed theorem: v in [5,500], eps in {{0,1}}: {n_ok}/992 blocks satisfy B=D=2,C=1 (mod 3), n0=1,w=2 (mod 3); block identity exact {n_id}/992.")
R.append(f"Q1b kill at seed column p+1 itself: {kills_at_seed}/992 faces; of those bare-ground (d_(p+1)(A)=0): {bare}, on-ground: {onground}.")
R.append(f"Q1c faces with kill column < p+1 (kill inside A's own low block): {kill_le_p}/992.")

# ---------- Q2: the four cores: seed + absorption anatomy ----------
core_lines = []
for c, eps in CORES:
    p = first2(c); n0 = c % 3**p; w = (c - n0)//3**p
    q4 = 4**eps
    A = q4*n0**3; B = q4*n0**2*w; Cc = q4*n0*w**2; D = q4*w**3
    q = q4*c**3
    assert q == A + B*3**(p+1) + Cc*3**(2*p+1) + D*3**(3*p)
    seed_col_digit = d(p+1, q)
    # where did the seed 2 go? ground digit + carry into p+1 (only A below p+1)
    g = d(p+1, A)
    # carry out of A's columns 0..p:
    car = (A % 3**(p+1)) # carry into p+1 is carry from summing A's digits 0..p = floor((A mod 3^{p+1}) ... ) -> compute by cascade
    cc = 0
    for k in range(p+1):
        t = d(k, A) + cc
        cc = t // 3
    core_lines.append((c, eps, p, n0 % 3, w % 3, B % 3, g, cc, seed_col_digit, span(q), quiet(q)))
R.append("Q2 cores (c, eps, p=first2(c), seed=B%3, ground d_(p+1)(A), carry-in, face digit at p+1 [absorbed], span(q), quiet):")
for cl in core_lines:
    R.append(f"   c={cl[0]}, eps={cl[1]}, p={cl[2]}, B%3={cl[5]}, ground={cl[6]}, carry_in={cl[7]}, face_d_(p+1)={cl[8]}, M={cl[9]}, quiet={cl[10]}")

# ---------- Q3: threshold law constants on the four cores ----------
R.append("Q3 threshold law (T=M+1, clean<=>j>=T; j=M gives single 2 at 3M):")
for c, eps in CORES:
    q = 4**eps * c**3
    M = span(q); T = M + 1
    banked = {562:(18,19),7489:(25,26),61933:(31,32),871070230230939:(77,78)}.get(c, (77,78))
    # verify clean <=> j>=T over j in [0, T+2]
    bad = 0
    for j in range(0, T+3):
        prod = q*(3**j+1)**3
        isq = quiet(prod)
        if isq != (j >= T): bad += 1
    # at j=M: exactly one 2 at column 3M
    prod = q*(3**M+1)**3
    twos = [i for i, dd in enumerate(digits_lsb(prod)) if dd == 2]
    ok_single = (twos == [3*M])
    R.append(f"   c={c}: M={M} (banked {banked[0]}), T={T} (banked {banked[1]}), clean<=>j>=T violations over j in [0,{T+2}]: {bad}; j=M: 2-set={twos} single-at-3M ok={ok_single}")

# ---------- Q4: seed-vs-tiling: span(A) regimes over v<=500 ----------
reg_clean = reg_dirty = 0
for v in range(5, 501):
    for eps in (0, 1):
        p, n0, w, A, B, C, D = face_decompose(v, eps)
        # clean-tiling branch for the A/B gap: A does not reach column p+1
        if span(A) <= p+1: reg_clean += 1
        else: reg_dirty += 1
R.append(f"Q4 regimes v<=500: clean-branch (span(A)<=p+1, A cannot reach seed column): {reg_clean}/992; dirty-branch (span(A)>=p+2, seed lands on A's ground): {reg_dirty}/992.")

# ---------- Q5: on dirty-branch faces, is the ground at p+1 nonzero when seed absorbed? ----------
absorbed_nonzero = absorbed_zero = esc = 0
for v in range(5, 501):
    for eps in (0, 1):
        p, n0, w, A, B, C, D = face_decompose(v, eps)
        X = 4**(3*v+eps)
        if span(A) >= p+2:
            g = d(p+1, A); cc = 0
            for k in range(p+1):
                t = d(k, A) + cc; cc = t // 3
            if g + cc == 0: absorbed_zero += 1      # ground+carry = 0 -> digit 2 -> kill AT p+1
            else:
                absorbed_nonzero += 1
                if d(p+1, X) == 2: esc += 1          # absorbed ground but still 2? (carry interplay)
R.append(f"Q5 dirty-branch: ground+carry=0 (kill exactly at seed col): {absorbed_zero}; ground+carry>=1: {absorbed_nonzero} (of which still digit 2 at p+1: {esc}).")

print("\n".join(R))
