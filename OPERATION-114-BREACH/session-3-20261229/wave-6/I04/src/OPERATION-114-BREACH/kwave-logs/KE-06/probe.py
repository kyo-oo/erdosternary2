# KE-06 probe: pin down the v_p family behavior before writing the engine.
def dig(X, i): return (X // 3**i) % 3
def tern(X):
    ds = []
    while X: ds.append(X % 3); X //= 3
    return ds
def first2(X):
    i = 0
    while X:
        if X % 3 == 2: return i
        X //= 3; i += 1
    return None

print("n=7 both faces: first2(7)=%d  first2(7^3)=%d  first2(4*7^3)=%d" %
      (first2(7), first2(7**3), first2(4*7**3)))
print()
print("v_p = 7*3^(p-1)+1 family, both faces:")
for p in range(1, 13):
    n = 7*3**(p-1)+1
    fp = first2(n)
    d0 = first2(n**3)
    d1 = first2(4*n**3)
    print("p=%2d  v_p=%12d  first2(v_p)=%2s  death F0=%3s  death F1=%3s   (2p=%d, p+1=%d, 2p+1=%d)"
          % (p, n, fp, d0, d1, 2*p, p+1, 2*p+1))
