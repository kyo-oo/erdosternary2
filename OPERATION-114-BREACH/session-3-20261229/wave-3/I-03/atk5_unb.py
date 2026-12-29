"""Attack 5: the constructed exponents (construct_120.txt): oracle first2, r(K) from the DEFINITIONS (positions < n+m_r),
and the non-sharp variant (positions < n+v_{r+1}) that A-SOCK's construct.py actually used."""
import sys
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-3/I-03")
import mylib as L
KS = {20: 4727249679, 40: 66811514805140553390, 60: 220421009153509236220306837044,
      80: 685189981282783603677740283937761460704, 100: 3747610274468627642217086601214475837005267129101,
      120: 12015640337612764288092806998813399091434794860499060147045}
REP = {20: (23, 14), 40: (49, 31), 60: (71, 46), 80: (85, 55), 100: (104, 67), 120: (123, 79)}
LIM = 150
U = L.ustar_limit(LIM + 3)
def rK(K, sharp=True, rmax=200):
    """least r such that some admissible decomposition has P_r with a 2 below its validity range."""
    dec = L.decomps(K)
    for r in range(1, rmax + 1):
        for (s, a, j) in dec:
            n = s + 1; m, E = L.min_v(r, n)
            Nex = n + (m if sharp else L.vk(r + 1, n))
            M = 3 ** Nex
            P = L.predict(a, s, j, r, U, M)
            if 2 in L.digits(P, Nex): return r, (s, a, m, tuple(E), Nex)
    return None, None
for P in (20, 40, 60, 80, 100, 120):
    K = KS[P]
    D = L.oracle_digits(K, LIM); f2 = D.index(2)
    dec = L.decomps(K)
    r_sh, det = rK(K, True); r_ns, _ = rK(K, False)
    print(f'P={P}: K has {len(str(K))} digits; admissible decompositions: {[(s, a, j == K // 3) for s, a, j in dec]}; K mod 81 = {K % 81}; '
          f'oracle first2 = {f2} (A-SOCK {REP[P][0]});  r(K) by definition (n+m_r) = {r_sh} {det};  non-sharp (n+v_(r+1)) = {r_ns}  (A-SOCK {REP[P][1]})')
    # the r = 79..81 detail for P = 120
    if P == 120:
        s, a, j = dec[0]; n = 2
        for r in (77, 78, 79, 80, 81, 82):
            m, E = L.min_v(r, n); Nex = n + m; M = 3 ** Nex
            P_ = L.predict(a, s, j, r, U, M); d = L.digits(P_, Nex)
            print(f'   r={r}: v_(r+1)={L.vk(r+1, n)}, m_r={m}, E_r={E}, N_r(1)={Nex}, non-sharp N={2 + L.vk(r+1, n)}, P_r has a 2 below N_r: {2 in d};  '
                  f'v_78..v_84 = {[L.vk(k, n) for k in range(78, 85)]}')
