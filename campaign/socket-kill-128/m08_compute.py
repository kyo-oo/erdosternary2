#!/usr/bin/env python3
# M08 / D4b: Cobham base-independence measurements — carry transducer, gamma factorization,
# rational toy sockets, 2-face receipt. Repo numbers per DOSSIER recipes.
import sys
from collections import deque, Counter

PREC = 131
M3 = 3 ** PREC

def inv(a, m): return pow(a, -1, m)

def term3(k, sign):
    v = 0; k2 = k
    while k2 % 3 == 0:
        k2 //= 3; v += 1
    return sign * pow(3, k - v, M3) * inv(k2, M3) % M3

L4 = 0; k = 1
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3
    k += 1
ustar = L4 // 3   # u* exact mod 3^130

# ---------- [A] sanity: DOSSIER/BRIEF constants ----------
assert ustar % 3 == 1 and ustar % 9 == 7 and ustar % 27 == 16
assert ustar % 243 == 178 and ustar % 729 == 664 and ustar % 2187 == 664
# ERRATUM found this session: DOSSIER says u* mod 3^20 = 221734132; four independent engines
# (digit string, ladder, 2log(-2)=3u*, exp_3(3u*)=4 mod 3^40) give u* mod 3^20 = 235352482.
assert ustar % 3**20 == 235352482
def d3(x, w): return (x // 3**w) % 3
s60 = ''.join(str(d3(ustar, i)) for i in range(60))
assert s60 == "121022010212101121000120012010002120112102000111102110102201", s60
print("[A] u* sanity: DOSSIER constants + BRIEF 60-digit stream ALL MATCH")

def clean_int(x):
    while x:
        if x % 3 == 2: return False
        x //= 3
    return True

# ---------- M_w via the banked IFS ----------
def Mset(w):
    S = [0]
    for d in range(1, w + 1):
        m = 3 ** d
        iu = inv(ustar % m, m)
        S = sorted({(3 * x) % m for x in S} | {(iu + 3 * x) % m for x in S})
    return S
for w in range(1, 13):
    assert len(Mset(w)) == 2 ** w
assert Mset(2) == [0, 3, 4, 7]
assert Mset(12)[:8] == [0, 7, 21, 63, 97, 189, 265, 291]
for w in (6, 8, 10):
    assert all(d3(ustar * a, i) != 2 for a in Mset(w) for i in range(w))
print("[A] IFS M_w: census 2^w (w<=12), M_12 head = DOSSIER, M_w prefix-clean (w<=10)")

# ---------- M1a: carry transducer, width + resolution + merging ----------
# state after w input digits of j: r_w(j) = (j*u* mod 3^(w+K)) div 3^w  (= slice [w,w+K))
print("[M1] carry transducer (u*, K=16): w | |R_w| | K* (min separating res) | thirds dig_w(ju*)")
for w in range(1, 11):
    K = 16
    R = set((ustar * j % 3 ** (w + K)) // 3 ** w for j in range(3 ** w))
    Ks = None
    for k in range(1, 26 - w):
        if len(set((ustar * j % 3 ** (w + k)) // 3 ** w for j in range(3 ** w))) == 3 ** w:
            Ks = k; break
    c = Counter(d3(ustar * j, w) for j in range(3 ** w))
    print(f"  w={w:2d} |R_w|={len(R):6d} K*={Ks} thirds={[c[0],c[1],c[2]]}")
print("[M1] resolution curves |R_w mod 3^K| (no merging => hits 3^w):")
for w in (4, 6, 8, 10):
    row = [len(set((ustar * j % 3 ** (w + k)) // 3 ** w for j in range(3 ** w))) for k in (2, 4, 6, 8, 10, 12, 16)]
    print(f"  w={w:2d} K=2,4,6,8,10,12,16 -> {row}  (3^w = {3**w})")

# explicit carries w=1..3 (resolution 8) — the computed transducer states
for w in (1, 2, 3):
    R = sorted(set((ustar * j % 3 ** (w + 8)) // 3 ** w for j in range(3 ** w)))
    print(f"  R_{w} (res 8) = {R}")

# transition law receipt: r_{w+1}(j) = (r_w(j) + t*u* - d)/3, d = digit_w(j u*), t = digit_w(j)
import random
random.seed(1)
for _ in range(2000):
    w = random.randrange(1, 6); j = random.randrange(3 ** (w + 1))
    t = d3(j, w)
    r_w = (ustar * (j % 3 ** w) - (ustar * (j % 3 ** w) % 3 ** w)) // 1  # placeholder
    r_w = (ustar * (j % 3 ** w) % 3 ** (w + 12)) // 3 ** w
    d = d3(ustar * j, w)
    r_next = (ustar * j % 3 ** (w + 1 + 12)) // 3 ** (w + 1)
    assert (r_w + t * ustar - d) // 3 % 3 ** 11 == r_next % 3 ** 11  # (r+t u*-d)/3 mod 3^11
print("[M1] transition law r'=(r+t*u*-d)/3 verified 2000/2000 (mod 3^11)")

# banked kill-rule receipt: digit_w(ju*) = (digit_w(j) + digit_w(u**a)) mod 3, a = j mod 3^w
for _ in range(20000):
    j = random.randrange(1, 10 ** 8); w = random.randrange(1, 25)
    assert d3(ustar * j, w) == (d3(j, w) + d3(ustar * (j % 3 ** w), w)) % 3
print("[M1] banked kill rule digit_w(j)+digit_w(u**(j mod 3^w)) verified 20000/20000")

# rational controls: bounded carries
def carries_int(a, w):
    S = {0}
    for _ in range(w):
        S = {(a * t + c) // 3 for c in S for t in (0, 1, 2)}
    return S
print("[M1] rational controls |carries(a,w)| (w=1,2,3,5,8,12):")
for a in (7, 664):
    print(f"  a={a}: {[len(carries_int(a, w)) for w in (1, 2, 3, 5, 8, 12)]}")

# ---------- M2: gamma factorization through M_w -> M_{w-s} ----------
print("[M2] factorization: w | (s, #fibers=2^(w-s), #broken):")
for w in range(6, 15):
    Mw = Mset(w); row = []
    for s in (1, 2, 3):
        if w - s < 1: continue
        mod = 3 ** (w - s)
        fib = {}
        for a in Mw:
            fib.setdefault(a % mod, set()).add(d3(ustar * a, w))
        row.append((s, len(fib), sum(1 for g in fib.values() if len(g) > 1)))
    print(f"  w={w:2d} {row}")
# uniform thirds over M_w (independent version of banked gamma thirds)
for w in (10, 14):
    c = Counter(d3(ustar * a, w) for a in Mset(w))
    print(f"[M2] thirds of digit_w(u**a) over M_{w}: {[c[0], c[1], c[2]]} of {2**w}")

# ---------- M3: toy sockets on the rational ladder ----------
def toy_socket(a):
    def goal(c): return clean_int(c)
    start = (0, False); seen = {start}; q = deque([start]); par = {}
    g = None
    while q:
        st = q.popleft(); c, nz = st
        if nz and goal(c): g = st; break
        for t in (0, 1, 2):
            if (a * t + c) % 3 == 2: continue
            ns = ((a * t + c) // 3, nz or t != 0)
            if ns not in seen:
                seen.add(ns); par[ns] = (st, t); q.append(ns)
    if g is None: return None, len(seen)
    ds = []
    while g != start:
        p, t = par[g]; ds.append(t); g = p
    ds.reverse()  # path collected goal->start; index i must be LSB-first
    return sum(t * 3 ** i for i, t in enumerate(ds)), len(seen)

ladder = [ustar % 3 ** n for n in range(1, 11)]
print("[M3] rational ladder a_n = u* mod 3^n:", ladder)
print("[M3] n | a_n | toy verdict | witness j | states | d(j) | witness certificate")
for n, a in enumerate(ladder, 1):
    j, st = toy_socket(a)
    if j is None:
        assert not any(clean_int(a * x) for x in range(1, 300000))
        print(f"  n={n:2d} a={a:6d} EMPTY (machine-decided) states={st}")
    else:
        assert clean_int(a * j)  # certificate: a*j is a Cantor-clean integer
        assert all(d3(ustar * j, i) != 2 for i in range(n))  # true level-n survivor
        d = next(w for w in range(0, 130) if d3(ustar * j, w) == 2)
        print(f"  n={n:2d} a={a:6d} witness j={j:7d} states={st:6d} d(j)={d} gap d-n={d-n}")

# ---------- M4: 2-face receipt ----------
cl = [n for n in range(1, 201) if clean_int(2 ** n)]
print("[M4] clean 2^n for 1<=n<=200:", cl)
assert cl == [2, 8]
print("[M4] 2^2=4=11_3, 2^8=256=100111_3 — the only clean 2-powers to n=200 (receipt range)")
