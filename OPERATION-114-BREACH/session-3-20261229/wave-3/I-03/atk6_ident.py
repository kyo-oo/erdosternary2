"""Attack 6: identification  Kill_<=R  <->  first2 < N_R^*(s_max),  and ND vs admissibility."""
import sys
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-3/I-03")
import mylib as L
U = L.ustar_limit(40)
X = 3 ** 9
nd = 0; nd_not2 = 0; non2_nodes = 0; has2_nodes = 0; bad_ident = 0; bad_union = 0; cnt_dec = 0; cnt_kill = 0
NRstar = {}
for R in (1, 2, 4):
    NRstar[R] = {s: max(2 * 0 + (s + 1) + L.min_v(r, s + 1)[0] for r in range(1, R + 1)) for s in range(1, 12)}
for K in range(3, X):
    dec = L.decomps(K)
    D = L.oracle_digits(K, 40); f2 = D.index(2) if 2 in D else None
    if not dec:
        nd += 1
        nd_not2 += (K % 3 != 2)
        if K % 3 == 2 and D[1] != 2: bad_union += 1
        continue
    cnt_dec += 1
    has2_nodes += (f2 is not None)
    killed = {}
    for R in (1, 2, 4):
        killed[R] = False
        for (s, a, j) in dec:
            for r in range(1, R + 1):
                n = s + 1; m, E = L.min_v(r, n); Nex = n + m
                if 2 in L.digits(L.predict(a, s, j, r, U, 3 ** Nex), Nex): killed[R] = True
        # identification: killed iff f2 < N_R^*(s_max)
        smax = max(s for s, a, j in dec)
        rhs = (f2 is not None and f2 < NRstar[R][smax])
        if killed[R] != rhs: bad_ident += 1
    if killed[4]: cnt_kill += 1
print(f'K in [3, 3^9): ND count {nd}; of which K != 2 mod 3: {nd_not2} (proof says 0); ND exponents with 4^K not = 7 mod 9: {bad_union}')
print(f'   decomposable K: {cnt_dec}; with a digit 2 in first 40 columns: {has2_nodes}; killed at order <= 4: {cnt_kill}')
print(f'   identification failures (K in Kill_<=R  iff first2 < N_R^*(s_max)), R=1,2,4: {bad_ident}')
