"""I05 part A (cont.): certified true valuations for n=6,7; best-modulus avatar; moduli that are not powers of 3."""
import sys, time, math
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/I05")
import i05_lib as L
out = open(L.pad("a_h01b.out"), "w")
def P(*a):
    s = " ".join(str(x) for x in a); out.write(s + "\n"); out.flush(); print(s, flush=True)
def cols_of(n): return [(i, j) for i in range(n + 1) for j in range(n + 1 - i)]
def avatar(n, M, unit_u):
    """entries 4^(it) (u* t)^j reduced mod M (u* taken mod M)."""
    N = (n + 1) * (n + 2) // 2
    e = [pow(4, t, M) for t in range(1, N + 1)]; l = [unit_u * t % M for t in range(1, N + 1)]
    mat = [[pow(e[v], i, M) * pow(l[v], j, M) % M for (i, j) in cols_of(n)] for v in range(N)]
    return L.bareiss(mat), N
P("== A3b. certified true 3-adic valuations, n=6,7 (modulus 3^K with K above the valuation) ==")
for n, Ks in ((6, (700, 1000)), (7, (1000, 1300))):
    N = (n + 1) * (n + 2) // 2
    row = []
    for K in Ks:
        t0 = time.time(); D, _ = avatar(n, 3 ** K, L.U(K)); v = L.v3(D)
        row.append(f"K={K}: v3={v} (det=0? {D == 0}) [{'TRUE' if v < K else 'not certified'}] [{time.time() - t0:.0f}s]")
    P(f"n={n} N={N}: ", " | ".join(row), "| v3(VdM(4^t)) =", sum(1 + L.v3(b - a) for a in range(1, N + 1) for b in range(a + 1, N + 1)))
P("== A3c. best-modulus avatar (W = true v3 + 1): surplus = v3 - log3|det| = -log3(3-free part) ==")
for n, v in ((3, 40), (4, 102), (5, 213)):
    D, N = avatar(n, 3 ** (v + 1), L.U(v + 1))
    P(f"n={n} N={N}: W={v + 1}: v3={L.v3(D)} log3|det|={L.log3(D):.1f} surplus={L.v3(D) - L.log3(D):.1f}  (N*W={N * (v + 1)})")
P("== A3d. moduli that are not powers of 3 (n=3, N=10) ==")
for M, lab in ((2 * 3 ** 8, "2*3^8"), (3 ** 8 + 1, "3^8+1 (coprime to 3)"), (5 * 3 ** 8, "5*3^8")):
    D, N = avatar(3, M, L.ustar_mod(30) % M)
    P(f"M={lab}: v3(det)={L.v3(D)} log3|det|={L.log3(D):.1f} surplus={L.v3(D) - L.log3(D):.1f}")
out.close()
