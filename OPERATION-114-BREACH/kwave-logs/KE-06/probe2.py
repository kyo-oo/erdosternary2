import time
def powdig(b, e, i):
    m = 3 ** (i + 1)
    return (pow(b, e, m) // (3 ** i)) % 3
def first2_pow(b, e, cap=400):
    for i in range(cap):
        if powdig(b, e, i) == 2: return i
    return None

t0 = time.time()
K = 398808318
print("first2(4^K), K=398808318 =", first2_pow(4, K), "(banked: 24)  [%.2fs]" % (time.time()-t0))
m = K // 3
print("K = 3*%d + %d" % (m, K - 3*m))
t0 = time.time()
p = first2_pow(4, m, cap=3000)
print("first2(4^m), m=132936106 (the root) =", p, " [%.2fs]" % (time.time()-t0))
# timing probe for the 1e6 certification scan design
t0 = time.time()
cnt = 0
P3 = [3**k for k in range(40)]
for n in range(1, 200001):
    x = n
    p = None
    i = 0
    while x:
        if x % 3 == 2: p = i; break
        x //= 3; i += 1
    if p is None or p > 8: continue
    cnt += 1
    n0 = n % P3[p]; w = n // P3[p]
    X = n**3
    # actual digits p..3p+2 face 0
    t = X // P3[p]
    for _ in range(2*p+3): t //= 3
    # machine window face 0 (light version)
    A = n0**3
    B = (n0*n0*(w % P3[2*p+2])) % P3[2*p+2]
    C = (n0*(w % P3[p+2])**2) % P3[p+2]
    D = ((w % 27)**3) % 27
    carry = 0
    for c in range(p, 3*p+3):
        s = ((A // P3[c]) % 3) + carry
        if c >= p+1: s += (B // P3[c-p-1]) % 3
        if c >= 2*p+1: s += (C // P3[c-2*p-1]) % 3
        if c >= 3*p: s += (D // P3[c-3*p]) % 3
        carry = s // 3
print("200k light scan (face 0, no compare): %d elig, %.2fs -> est full 1e6 x2 faces ~ %.0fs"
      % (cnt, time.time()-t0, (time.time()-t0)*5*2))
