# Probe: binding levels of digit constraints.
# CLAIM 1: digit i of 4^v depends only on v mod 3^i (i.e., period 3^i).
# CLAIM 2: digit i of 4^(3v+1) depends only on v mod 3^(i-1).
import random
random.seed(114)
def dig(w, i): return (pow(4, w, 3**(i+1)) // 3**i) % 3

c1 = c2 = 0
for _ in range(3000):
    v = random.randrange(0, 3**9)
    i = random.randrange(0, 9)
    # claim 1: v and v + 3^i * k have same digit i
    k = random.randrange(1, 50)
    if dig(v, i) == dig(v + k*3**i, i): c1 += 1
    # claim 2: digit i of 4^(3v+1) unchanged when v -> v + k*3^(i-1)
    if i >= 1:
        w1 = 3*v+1; w2 = 3*(v + k*3**(i-1))+1
        if dig(w1, i) == dig(w2, i): c2 += 1
print("claim1 (digit i of 4^v has period 3^i):", c1, "/3000")
print("claim2 (digit i of 4^(3v+1) has period 3^(i-1) in v):", c2, "/3000")

# exact order of 4 mod 3^T (LTE: v3(4^(3^k)-1)=k+1)
for T in range(2, 12):
    # find order of 4 mod 3^T
    x = 4; o = 1
    while x != 1 % 3**T:
        x = x*4 % 3**T; o += 1
    print("ord(4) mod 3^%d = %d (expect %d)" % (T, o, 3**(T-1)))
