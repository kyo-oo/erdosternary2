# I08: second look at the solution tree of 4^x = 1 + 3x.  Two trees:
#   T_m = { x mod 3^m     : 4^x = 1+3x (mod 3^(m+2)) }   (g(x) = (4^x-1-3x)/9 = 0 mod 3^m ; x known mod 3^m)
#   S_m = { x mod 3^(m+1) : 4^x = 1+3x (mod 3^(m+2)) }   (B03 T9 convention)
# python3 -I e_tree2.py
def ok(x, m):
    M = 3 ** (m + 2)
    return pow(4, x, M) == (1 + 3 * x) % M

def v3(x):
    v = 0
    while x % 3 == 0:
        x //= 3; v += 1
    return v

T = [x for x in range(3) if ok(x, 1)]
print("m=1 |T_1| =", len(T), T)
hist = []
for m in range(1, 61):
    if m > 1:
        T = [x + t * 3 ** (m - 1) for x in T for t in range(3) if ok(x + t * 3 ** (m - 1), m)]
    hist.append(len(T))
print("|T_m| m=1..60:", hist)
M = 3 ** 60
half = (M - 1) // 2
print("T_60 residues mod 3^60 (sorted):")
for x in sorted(T):
    print("   ", x, " ==0:%s ==1:%s ==-1/2:%s" % (x == 0, x == 1, x == half), " x mod 3^6 =", x % 729)
# brute-force cross-check at m = 10 (all 3^10 residues)
bf = [x for x in range(3 ** 10) if ok(x, 10)]
print("brute force m=10: |T_10| =", len(bf))
# singularity data: g'(x) = (u* 4^x - 1)/3 ; u* = lim (4^(3^t)-1)/3^(t+1)
N = 45; t = 60
u = ((pow(4, 3 ** t, 3 ** (N + t + 1)) - 1) // 3 ** (t + 1)) % 3 ** N
print("v_3(u*-1) =", v3(u - 1), "  v_3(4u*-1) =", v3(4 * u - 1), " ( g'(1) = (4u*-1)/3 )")
print("u* mod 3^12 =", u % 3 ** 12)
