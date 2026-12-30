"""Seat PD: how much memory does the one-trit memory d_s(a) = digit_s(Nav(s,a)) itself need?
d_s restricted to a < 3^s: is it a function of a mod 3^k for k < s?  (exact, python3 -I)"""
def digit(x, p):
    return (x // 3 ** p) % 3
def nav(s, b, P):
    M = 3 ** (s + 1 + P)
    return ((pow(4, 3 ** s * b, M) - 1) // 3 ** (s + 1)) % 3 ** P
for s in range(1, 8):
    d = {a: digit(nav(s, a, s + 1), s) for a in range(3 ** s)}
    minimal = None
    for k in range(0, s + 1):
        if all(d[a] == d[a % 3 ** k] for a in d):
            minimal = k
            break
    # distribution of the memory trit over all bases and over survivor bases
    surv = [a for a in range(3 ** s) if all(digit(nav(s, a, s), j) != 2 for j in range(s))]
    dist_all = [sum(1 for a in d if d[a] == t) for t in range(3)]
    dist_surv = [sum(1 for a in surv if d[a] == t) for t in range(3)]
    print("s=%d: d_s is a function of a mod 3^k only for k >= %d (of %d trits); distribution over all bases %d, over survivors %s: %s"
          % (s, minimal, s, len(d), len(surv), dist_surv))
