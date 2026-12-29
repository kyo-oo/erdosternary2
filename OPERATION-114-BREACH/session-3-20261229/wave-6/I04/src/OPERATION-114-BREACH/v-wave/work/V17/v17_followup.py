#!/usr/bin/env python3
"""V17 follow-up: (a) is the repunit point -1/2 on the SPINE sponge and the JOINT tree?
(b) second-method verification of the family death columns via socket windows;
(c) deeper look at negative-lattice survivors; (d) KB-06 witness 1063003 additional readings."""
import sys, time
sys.path.insert(0, '/home/z/my-project/operation-114/v-wave/work/V17')
from engine import *

t0 = time.time()

# --- [a] repunit classes on the SPINE tree: is 4^(r_t) clean through col t+1? ---
print("[a] spine repunit check: r_t = (3^t-1)/2 as EXPONENT: is 4^(r_t) clean through col t+1?")
ok = 0; bad = []
for t in range(1, 41):
    r = (3 ** t - 1) // 2
    X = pow(4, r, 3 ** (t + 2))
    clean = all((X // 3 ** q) % 3 != 2 for q in range(1, t + 2))
    if clean:
        ok += 1
    else:
        bad.append(t)
print(f"    t=1..40: clean-through-(t+1) count = {ok}/40; failures at t = {bad}")
if bad:
    for t in bad[:6]:
        r = (3 ** t - 1) // 2
        X = pow(4, r, 3 ** (t + 3))
        f2 = next((q for q in range(1, t + 3) if (X // 3 ** q) % 3 == 2), None)
        print(f"      t={t}: spine first2(4^(r_t)) = {f2}")
print("[a2] joint-tree membership of repunit class: r_t in Q_t and in F^eps_t (t<=20):")
for eps in (0, 1):
    joint_ok = all(
        (pow(4, (3 ** t - 1) // 2, 3 ** (t + 2)) // 3 ** q) % 3 != 2
        for t in range(1, 21) for q in range(1, t + 2))
    face_ok = all(
        (pow(4, 3 * ((3 ** t - 1) // 2) + eps, 3 ** (t + 3)) // 3 ** q) % 3 != 2
        for t in range(1, 21) for q in range(2, t + 3))
    print(f"    eps={eps}: repunit spine-clean t<=20: {joint_ok}; repunit face-clean t<=20: {face_ok}")

# --- [b] second method for the family death columns: socket window streams ---
def ustar_mod(D):
    total = 0
    def v3(k):
        v = 0
        while k % 3 == 0:
            v += 1; k //= 3
        return v
    for k in range(1, 2 * D + 6):
        val = k - 1 - v3(k)
        if val >= D:
            continue
        kp = k // 3 ** v3(k)
        term = pow(3, val, 3 ** D) * pow(kp, -1, 3 ** D) % 3 ** D
        total = (total + (-term if k % 2 == 0 else term)) % 3 ** D
    return total

U = ustar_mod(10)
print(f"[b] u* mod 3^10 = {U} (banked mod 3^20 = 235352482; check prefix: {235352482 % 3**10 == U})")
print(f"    u* digits LSB: {[ (U // 3**i) % 3 for i in range(8) ]} (banked: 1,2,1,0,2,2,0,1,...)")
A0 = U                      # window for family [2]: A = u* (anchor 0, j=1)
A1 = 256 * U % 3 ** 10      # window for family [3]: A = 4^4 * u* (anchor 4, j=1)
D0 = next(i for i in range(10) if (A0 // 3 ** i) % 3 == 2)
D1 = next(i for i in range(10) if (A1 // 3 ** i) % 3 == 2)
print(f"    D(u*) = {D0} (death col t+1+D = t+{1+D0} for family [2]: observed t+2)")
print(f"    D(256 u*) = {D1} (death col t+1+D = t+{1+D1} for family [3]: observed t+3)")

# --- [c] negative-lattice survivors: how deep do they go? ---
def neg_face_clean(n, eps, q):
    M = 3 ** (q + 1)
    X = pow(4, eps, M) * pow(pow(4, 3 * n, M), -1, M) % M
    return (X // 3 ** q) % 3 != 2

print("[c] negative survivors from [5], followed deeper (cols to 120):")
for (n, eps) in [(15077, 0), (7044, 1), (12029, 1), (19131, 1)]:
    q = 2
    while q <= 120 and neg_face_clean(n, eps, q):
        q += 1
    print(f"    v=-{n}, eps={eps}: face 4^(3v+eps) clean through col {q-1}, dies at col {q if q<=120 else '>120'}")

# --- [d] KB-06 witness 1063003: additional readings ---
a = 1063003
print(f"[d] a={a} additional readings:")
# is a mod 3^37 a quiet class of the SPINE to depth 37? (= first2(4^a) >= 37+1)
# already: first2(4^a)=10. Try: class a mod 3^37 on face trees: covered (7/11).
# try: 3a+eps mod 3^37 with quiet face?
for eps in (0, 1):
    K = 3 * a + eps
    f2 = None
    for q in range(2, 60):
        if pow(4, K, 3 ** (q + 1)) // 3 ** q % 3 == 2:
            f2 = q; break
    print(f"    face eps={eps}: first2 = {f2}")
# maybe a is a witness for G(12): count classes mod 3^12 surviving deep:
cnt = {}
for v in range(3 ** 12):
    pass  # too big for full; sample the class a mod 3^12 region instead
print(f"    a mod 3^12 = {a % 3**12}; a in [0,3^13): {a < 3**13}; digits: "
      f"{[ (a // 3**i) % 3 for i in range(13) ]}")
print("    NOTE: no natural reading reproduces depth 37; flagged in report.")

print(f"=== follow-up done in {time.time()-t0:.1f}s ===")
