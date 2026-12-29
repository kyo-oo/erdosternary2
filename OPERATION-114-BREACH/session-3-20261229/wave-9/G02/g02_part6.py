"""G02 part 6: forbidden-remainder theorem (charter item 10; G01 T6) and residue gates.  Exact integers."""
def oracle(K, p):
    return pow(4, K, 3 ** (p + 1)) // 3 ** p % 3
def carryK(K, p):
    return (4 * pow(4, K, 3 ** p)) // 3 ** p
ok = 0; tot = 0
for P in range(2, 10):
    M = 3 ** (P - 1)
    surv = [rho for rho in range(M) if all(oracle(rho, p) != 2 for p in range(P))]
    ok += (len(surv) == 2 ** (P - 1)); tot += 1
    # position depends only on the class; counts 2^(p-1) 3^(P-1-p)
    cnt = {}
    for rho in range(M):
        if rho in surv:
            continue
        pos = min(p for p in range(P) if oracle(rho, p) == 2)
        for K in (rho, rho + M, rho + 7 * M, rho + 1000 * M):
            ok += (min(p for p in range(P + 3) if oracle(K, p) == 2) == pos); tot += 1
        cnt[pos] = cnt.get(pos, 0) + 1
    for p in range(1, P):
        ok += (cnt.get(p, 0) == 2 ** (p - 1) * 3 ** (P - 1 - p)); tot += 1
print("forbidden remainders: |S_P| = 2^(P-1) (P=2..9), position depends only on the class (4 representatives), "
      "#{p(rho)=p} = 2^(p-1) 3^(P-1-p): %d/%d" % (ok, tot))
print("residue 19 mod 27 (K=6 mod 9): digit 2 at column 2 with carry %d (NULL gate); residue 22 (K=7 mod 9): carry %d"
      % (carryK(6, 2), carryK(7, 2)))
