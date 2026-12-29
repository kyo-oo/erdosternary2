"""Attack T1: carry recurrence, termination bound (b), digit identity (c), digit-sum identity (d)."""
import sys
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-2/I-02")
from engine_i02 import digits, quiet, sigma, span, carry_recurrence


def strip(z):
    z = list(z)
    while z and z[-1] == 0:
        z.pop()
    return z


ok_a = ok_c = ok_d = 0
bad_a = bad_c = bad_d = 0
viol_b = {}   # (b) as stated: kappa_n = 0 for n >= 3L
viol_c = {}   # (c) parenthetical: z_n = 0 for n >= 3L
viol_corr = []  # corrected: kappa_n = z_n = 0 for n >= 3L+eps
max_ext = {0: -99, 1: -99, 2: -99}
max_ext_ex = {}
rng = list(range(0, 3000)) + [3 ** L - 1 for L in range(1, 40)] + [4 ** m for m in range(0, 60)] + \
        [(3 ** L - 1) // 2 for L in range(1, 40)] + [(3 ** L - 2) for L in range(1, 40)]
for Y in rng:
    ys = digits(Y)
    L = len(ys)
    for eps in (0, 1, 2):
        mult = 4 ** eps
        z, kappa, c = carry_recurrence(ys, mult)
        Z = mult * Y ** 3
        good = True
        for n in range(len(z)):
            if z[n] + 3 * kappa[n + 1] != (mult * c[n] if n < len(c) else 0) + kappa[n]:
                good = False
            if not (0 <= z[n] <= 2) or kappa[n] < 0:
                good = False
        ok_a += good; bad_a += (not good)
        good = (sum(zn * 3 ** n for n, zn in enumerate(z)) == Z) and (strip(z) == digits(Z))
        ok_c += good; bad_c += (not good)
        good = (sigma(Z) == mult * sigma(Y) ** 3 - 2 * sum(kappa))
        ok_d += good; bad_d += (not good)
        nz = [n for n in range(3 * L, len(kappa)) if kappa[n] != 0]
        if nz:
            viol_b.setdefault(eps, []).append((Y, L, nz[0], kappa[nz[0]]))
        nz2 = [n for n in range(3 * L, len(z)) if z[n] != 0]
        if nz2:
            viol_c.setdefault(eps, []).append((Y, L, nz2[0], z[nz2[0]]))
        if any(kappa[n] != 0 for n in range(3 * L + eps + 1, len(kappa))) or \
           any(z[n] != 0 for n in range(3 * L + eps + 1, len(z))):
            viol_corr.append((Y, eps, L))
        if strip(z):
            top = len(strip(z)) - 1
            if top - 3 * L > max_ext[eps]:
                max_ext[eps] = top - 3 * L
                max_ext_ex[eps] = (Y, L, top)

print("tested Y:", len(rng), "x eps in {0,1,2} =", 3 * len(rng))
print(f"(a) recurrence + range: ok={ok_a} bad={bad_a}")
print(f"(c) z = digits(Z_eps):  ok={ok_c} bad={bad_c}")
print(f"(d) sigma identity:     ok={ok_d} bad={bad_d}")
for eps in (0, 1, 2):
    v = viol_b.get(eps, [])
    vc = viol_c.get(eps, [])
    print(f"(b) 'kappa_n=0 for n>=3L' eps={eps}: violations={len(v):5d}  smallest (Y,L,n,kappa_n)={v[0] if v else None}")
    print(f"(c) 'z_n=0 for n>=3L'     eps={eps}: violations={len(vc):5d}  smallest (Y,L,n,z_n)={vc[0] if vc else None}")
    print(f"    max(top index of nonzero z) - 3L = {max_ext[eps]}  (example Y,L,top = {max_ext_ex.get(eps)})")
print("corrected bound kappa_n=z_n=0 for n>=3L+eps+1: violations:", len(viol_corr), viol_corr[:5])
# Carry size past the digits of c: kappa_N = floor(Z/3^N) for N>=3L, hence kappa_{3L} < 4^eps.
# For N<3L the correct closed form is kappa_N = floor(4^eps * C_N / 3^N), C_N = sum_{n<N} c_n 3^n.
bad = 0; bad2 = 0; maxk = {0: 0, 1: 0, 2: 0}
for Y in rng[:1500]:
    ys = digits(Y)
    L = len(ys)
    for eps in (0, 1, 2):
        z, kappa, c = carry_recurrence(ys, 4 ** eps)
        Z = (4 ** eps) * Y ** 3
        CN = 0
        for N in range(len(kappa)):
            if N >= 3 * L and kappa[N] != Z // 3 ** N:
                bad += 1
            if kappa[N] != ((4 ** eps) * CN) // 3 ** N:
                bad2 += 1
            if N < len(c):
                CN += c[N] * 3 ** N
        if kappa[3 * L] >= 4 ** eps:
            maxk[eps] = -1
        maxk[eps] = max(maxk[eps], kappa[3 * L])
print("kappa_N == floor(Z_eps/3^N) for N>=3L: violations =", bad)
print("kappa_N == floor(4^eps*C_N/3^N) for all N: violations =", bad2)
print("max kappa_{3L} over Y<1500 per eps (must be < 4^eps):", maxk)
# Y=0 edge
z, kappa, c = carry_recurrence([], 4)
print("Y=0: z,kappa,c =", z, kappa, c, "; sigma(Z)=0, mult*sigma(Y)^3 - 2*sum(kappa) =", 4 * 0 - 2 * sum(kappa))
