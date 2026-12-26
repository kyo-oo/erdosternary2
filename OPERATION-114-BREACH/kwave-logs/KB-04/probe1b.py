import random
random.seed(114)
def dig(w, i): return (pow(4, w, 3**(i+1)) // 3**i) % 3
# find failing cases for claim 2
fails = []
for _ in range(3000):
    v = random.randrange(0, 3**9)
    i = random.randrange(0, 9)
    k = random.randrange(1, 50)
    if i >= 1:
        w1 = 3*v+1; w2 = 3*(v + k*3**(i-1))+1
        if dig(w1, i) != dig(w2, i):
            fails.append((v, i, k, w1, w2, dig(w1,i), dig(w2,i)))
print("num fails:", len(fails))
for f in fails[:5]:
    v, i, k, w1, w2, d1, d2 = f
    print("v=%d i=%d k=%d w1=%d w2=%d w2-w1=%d (k*3^i=%d) d1=%d d2=%d" % (v,i,k,w1,w2,w2-w1,k*3**i,d1,d2))
    # direct: is 4^w1 == 4^w2 mod 3^(i+1)?
    print("   4^w1 mod 3^(i+1) =", pow(4,w1,3**(i+1)), " 4^w2 mod 3^(i+1) =", pow(4,w2,3**(i+1)))
