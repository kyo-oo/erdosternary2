"""B02 part 7: is there an affine map psi(K) = alpha K + beta with  [4^K in Q_3  <=>  psi(K) in Q_3]  for ALL K in Z_3 ?
Such psi must satisfy {alpha K + beta : K u* in Q*} = Q_3 (mod 3^m for every m), Q* = Phi^{-1}(Q_3).
Exhaustive search over (alpha, beta) mod 3^m.  A negative answer for one m is a complete proof that no such psi exists."""
import sys
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/scripts")
from audit_intelligence import ustar_mod
m = int(sys.argv[1]) if len(sys.argv) > 1 else 6
N = m + 3
Mm = 3 ** m
u = ustar_mod(N)
uinv = pow(u, -1, 3 ** N)

def log1p3w(w, N):
    """log(1+3w)/3 mod 3^N"""
    M = 3 ** (N + 2)
    s = 0
    for k in range(1, 2 * N + 4):
        kk = k; v = 0
        while kk % 3 == 0:
            kk //= 3; v += 1
        t = pow(3, k - v, M) * pow(w, k, M) % M * pow(kk, -1, M) % M
        s = (s + t) if k % 2 == 1 else (s - t)
        s %= M
    return s // 3 % 3 ** N

# Q_3 mod 3^m  (all 0/1 digit strings)
Q = [sum(((k >> i) & 1) * 3 ** i for i in range(m)) for k in range(2 ** m)]
Qset = set(Q)
# Q* mod 3^m : Phi^{-1}(w) for w in Q mod 3^N  (take w lifted to 3^N precision by padding zero digits)
Qstar = set(log1p3w(w, N) % Mm for w in [sum(((k >> i) & 1) * 3 ** i for i in range(m)) for k in range(2 ** m)])
# A = {K : Ku* in Q*} = Q*/u*   (mod 3^m)
A = sorted(set(z * uinv % Mm for z in Qstar))
print("m=%d: |A mod 3^m| = %d, |Q mod 3^m| = %d" % (m, len(A), len(Q)))
print("A mod 3^m contains 0,1,4 ?", 0 in A, 1 in A, 4 in A, "; contains 2,3 ?", 2 in A, 3 in A)
# exhaustive: alpha unit, beta arbitrary
found = []
units = [a for a in range(Mm) if a % 3 != 0]
for a in units:
    aA = [a * k % Mm for k in A]
    for b in range(Mm):
        ok = True
        for v in aA:
            if (v + b) % Mm not in Qset:
                ok = False; break
        if ok:                      # |A| = 2^m = |Q| checked above, so inclusion is equality
            found.append((a, b))
print("m=%d: number of (alpha,beta) mod 3^m with alpha*A+beta == Q (mod 3^m): %d" % (m, len(found)), found[:10])
