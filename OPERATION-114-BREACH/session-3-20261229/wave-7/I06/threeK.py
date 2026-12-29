"""I06 attack on C01: 4^(3K) loud for K = 1 or 6 mod 9 (given 4^K quiet); double tree (K, 3K).
python3 -I threeK.py -> threeK-output.txt
"""
OUT = open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I06/threeK-output.txt", "w")


def P(*a):
    s = " ".join(str(x) for x in a)
    OUT.write(s + "\n")
    print(s)


def quiet_mod(x, mod):
    x %= mod
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True


# mod-81 census of 4^(3K) by K mod 9, and mod-27 census of 4^K by K mod 9
cls81 = {}
cls27 = {}
for K in range(9):
    v = pow(4, 3 * K, 81)
    cls81[K] = (v, quiet_mod(v, 81))
    v = pow(4, K, 27)
    cls27[K] = (v, quiet_mod(v, 27))
P("4^(3K) mod 81 by K mod 9 (value, quiet):", cls81)
P("4^K mod 27 by K mod 9 (value, quiet):", cls27)
P("K mod 9 with 4^(3K) loud mod 81:", [k for k in range(9) if not cls81[k][1]])
P("K mod 9 with 4^K loud mod 27 (already dead):", [k for k in range(9) if not cls27[k][1]])
P("K mod 9 with 4^K quiet mod 27 AND 4^(3K) quiet mod 81 (genuinely undecided at depth 4):",
  [k for k in range(9) if cls27[k][1] and cls81[k][1]])

# exhaustive K <= 3000
tested = bad = 0
uncond = 0
for K in range(0, 3001):
    if K % 9 in (1, 6):
        tested += 1
        v = pow(4, 3 * K, 81)
        if (v // 27) % 3 != 2 or quiet_mod(v, 81):
            bad += 1
    if K % 9 == 1:
        if pow(4, K, 27) == 4:
            uncond += 1
P("K<=3000, K=1 or 6 mod 9: tested", tested, " violations (digit 3 of 4^(3K) != 2):", bad)
P("K<=3000, K=1 mod 9: count with 4^K = 4 mod 27 (no quietness assumed):", uncond, "of", 334)
# the two known integer quiet exponents
for K in (1, 4):
    P("K", K, ": 4^(3K) mod 3^8 =", pow(4, 3 * K, 3 ** 8), "digits", [(pow(4, 3 * K, 3 ** (p + 1)) // 3 ** p) % 3 for p in range(8)])

# double tree (K, 3K): K mod 3^p with 4^K and 4^(3K) quiet mod 3^(p+1)
seat = [2, 4, 6, 12, 18, 32, 46, 78, 118, 188, 276, 430]
for p in range(1, 13):
    nodes = [k for k in range(3 ** p) if quiet_mod(pow(4, k, 3 ** (p + 1)), 3 ** (p + 1))
             and quiet_mod(pow(4, 3 * k, 3 ** (p + 1)), 3 ** (p + 1))]
    extra = ""
    if p == 6:
        extra = " classes mod 27: " + str(sorted({k % 27 for k in nodes}))
    P("double tree (K,3K) level", p, ":", len(nodes), "(seat:", seat[p - 1], ")", extra)
OUT.close()
