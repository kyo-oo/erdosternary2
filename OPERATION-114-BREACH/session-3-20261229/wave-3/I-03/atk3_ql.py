"""Attack 3 (QL) and Attack 7 (census sample)."""
import sys, random
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-3/I-03")
import mylib as L
# --- QL: count K mod 3^(N-1) with 4^K quiet below N; also verify the period claim ord(4) mod 3^N = 3^(N-1)
for N in range(2, 13):
    M = 3 ** N; per = 3 ** (N - 1)
    ordok = (pow(4, per, M) == 1) and (pow(4, per // 3, M) != 1)
    cnt = 0; x = 1
    quiet = 0
    for K in range(per):
        y = pow(4, K, M)
        if 2 not in L.digits(y, N): quiet += 1
    # survivors below column N among K mod 3^(N-1), but also check: K in [0, 3^(N-1)) each residue once
    print(f'N={N:2d}: period check ord(4)=3^(N-1) mod 3^N: {ordok};  #quiet = {quiet}, 2^(N-1) = {2 ** (N - 1)}, equal: {quiet == 2 ** (N - 1)}, (2/3)^(N-1) = {quiet / per:.6f}')
# --- Attack 7: random sample in [1e7, 1e8)
random.seed(20261229)
bad = 0; fmax = 0; fhist = {}
S = 3000
for i in range(S):
    K = random.randint(10 ** 7, 10 ** 8 - 1)
    f = L.first2(K, 64)
    if f is None: bad += 1; print('NO 2 IN 64 COLUMNS', K)
    else: fmax = max(fmax, f); fhist[f] = fhist.get(f, 0) + 1
print(f'Attack 7: {S} random K in [1e7,1e8): {bad} without a 2 in first 64 columns; max first2 = {fmax}')
print('first2 distribution:', sorted(fhist.items()))
