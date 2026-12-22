#!/usr/bin/env python3
# M07 / D4a — subword complexity computations for the u*-socket (Operation SK-128)
# All recipes from DOSSIER.md. Python: /home/z/.venv/bin/python3
import random, json, sys
sys.setrecursionlimit(10000)

PREC = 4110
M3 = 3 ** PREC

def term3(k, sign):           # sign*3^k/k with 3s factored out of k (DOSSIER recipe)
    v = 0; k2 = k
    while k2 % 3 == 0:
        k2 //= 3; v += 1
    return sign * pow(3, k - v, M3) * pow(k2, -1, M3) % M3

L4 = 0
for k in range(1, PREC + 6):
    L4 = (L4 + term3(k, 1 if k % 2 == 1 else -1)) % M3
ustar = L4 // 3               # exact: log(4) = 3*unit

# log(1-3) = -sum 3^k/k  -> log(-2); check 3u* = 2 log(-2) mod 3^4000
L2 = 0
for k in range(1, PREC + 6):
    L2 = (L2 - term3(k, 1)) % M3
assert (3 * ustar - 2 * L2) % 3 ** 4000 == 0, "3u* = 2log(-2) FAILED"

def digits3(x, n):
    d = []
    for _ in range(n):
        d.append(x % 3); x //= 3
    return d

D = digits3(ustar, 4000)
ref = "121022010212101121000120012010002120112102000111102110102201"
assert ''.join(map(str, D[:60])) == ref, "digit-60 mismatch vs DOSSIER"
assert ustar % 2187 == 664 and ustar % 9 == 7 and ustar % 3 == 1
# NOTE: DOSSIER's "u* mod 3^20 = 221734132" FAILS the machine check: the DOSSIER's own
# 60-digit string forces u* mod 3^20 = 235352482 (and 221734132 % 2187 = 763 != 664).
print("[erratum] DOSSIER 'u* mod 3^20 = 221734132' is wrong; correct = %d" % (ustar % 3**20))
print("[ok] u* ladder: digits[0..59] match DOSSIER; u* mod 2187 = 664; 3u* = 2log(-2) mod 3^4000")

def p_comp(digs, n):
    s = set()
    for i in range(len(digs) - n + 1):
        s.add(tuple(digs[i:i+n]))
    return len(s)

def max_comp(digs, n, base):
    L = len(digs)
    return min(base ** n, L - n + 1)

# ---------- TASK 1: complexity of the u* digit stream ----------
out = {}
freq = {d: D.count(d) for d in (0, 1, 2)}
print(f"\n[T1] u* digit stream, length 4000, frequencies 0/1/2 = {freq[0]}/{freq[1]}/{freq[2]}")
rnd = random.Random(30061)
mc = {n: [] for n in range(1, 41)}
for _ in range(120):
    R = [rnd.randrange(3) for _ in range(4000)]
    for n in range(1, 41):
        mc[n].append(p_comp(R, n))
print("[T1] n : p(n) | max=min(3^n,4001-n) | MC(mean of random ternary)")
t1 = []
for n in range(1, 41):
    p = p_comp(D, n); m = max_comp(D, n, 3)
    mu = sum(mc[n]) / len(mc[n])
    t1.append((n, p, m, round(mu, 1)))
    if n <= 12 or n in (15, 20, 30, 40):
        print(f"      {n:2d} : {p:5d} | {m:5d} | {mu:8.1f}   ratio {p/m:.3f}")
n8 = [p for n, p, m, _ in t1 if n >= 8]
print(f"      all-distinct for n>=8? {all(p == 4001-n for n,p in [(n,p) for n,p,_,_ in t1])}")
print(f"      p(n)=4001-n for all n in 8..40: {all(p == 4001 - n for n, p, _, _ in t1 if n >= 8)}")

# ---------- TASK 2: champions ----------
champs = [679, 2037, 6111, 4111, 12333, 36999, 10363, 31089, 5215, 15645, 46935, 140805,
          3495775, 94385925, 1515312610, 4545937830, 68728276381]
def death_level(j, cap=4090):
    x = (j * ustar) % 3 ** cap
    d = digits3(x, cap)
    for i, t in enumerate(d):
        if t > 1:
            return i
    return cap

def mc_profile(L, nmax, trials=4000, seed=777):
    r = random.Random(seed)
    prof = {n: [] for n in range(1, nmax + 1)}
    for _ in range(trials):
        R = [r.randrange(2) for _ in range(L)]
        for n in range(1, nmax + 1):
            prof[n].append(p_comp(R, n))
    return {n: (sum(v)/len(v)) for n, v in prof.items()}

print("\n[T2] champions: death level (first digit>=2 in j*u*), clean prefix complexity (binary)")
print(f"      {'j':>12} {'3-free':>8} {'death':>6} {'prefix 1-freq':>13}  p(n)/min(2^n,L-n+1) n=1..8 vs MC(coin)")
rows = []
for j in champs:
    dl = death_level(j)
    core = j
    while core % 3 == 0: core //= 3
    x = (j * ustar) % 3 ** (dl + 1)
    pref = digits3(x, dl)          # all in {0,1} by construction
    ones = sum(pref)
    L = dl
    nmax = min(L, 14)
    mcp = mc_profile(L, nmax, trials=3000)
    prof, profm = [], []
    for n in range(1, nmax + 1):
        prof.append(p_comp(pref, n)); profm.append(round(mcp[n], 1))
    rows.append(dict(j=j, core=core, death=dl, len=L, ones=ones,
                     p=prof, mc=profm, prefix=''.join(map(str, pref))))
    print(f"      {j:>12} {core:>8} {dl:>6} {ones:>6}/{L:<3d}    p={prof} MC={profm}")
# div3-chain law receipt: death(3j) = death(j)+1
ok3 = all(death_level(3*j) == death_level(j) + 1 for j in [679, 2037, 4111, 12333, 5215, 140805, 3495775])
print(f"      div3-chain D(3j)=D(j)+1 receipt: {ok3}")

# ---------- sieve: champion growth + population complexity ----------
J = 3_000_000
print(f"\n[T2b] sieve j <= {J}: champion table (level w = death level exactly w)")
surv = list(range(1, J + 1))
level = 0
table = {}
pop_at = {}
while surv and level < 60:
    pw = 3 ** level
    mod = 3 ** (level + 1)
    um = ustar % mod
    keep = [j for j in surv if ((j % mod) * um) % mod // pw <= 1]
    if keep:
        table[level + 1] = min(keep)
        if 1200 <= len(keep) <= 3000:
            pop_at[level + 1] = list(keep)
    if len(surv) <= 40 and keep and level + 1 not in table:
        table[level + 1] = min(keep)
    surv = keep
    level += 1
import math
print(f"      first j reaching level w (this run): " +
      " ".join(f"{w}:{j}" for w, j in sorted(table.items())))
print(f"      max death level reached: {max(table)}")
Dmax = max(table)
print(f"      log_1.5({J}) = {math.log(J)/math.log(1.5):.1f}  vs max death {Dmax}")

# population complexity at the level with ~1-3k survivors
if pop_at:
    w, pop = sorted(pop_at.items(), key=lambda kv: len(kv[1]))[0]
    pw = 3 ** w
    prefs = []
    for j in pop[:1500]:
        x = (j * ustar) % 3 ** w
        prefs.append(digits3(x, w))
    nmax = min(w, 12)
    agg = {n: [] for n in range(1, nmax + 1)}
    onefreq = []
    for pr in prefs:
        onefreq.append(sum(pr) / len(pr))
        for n in range(1, nmax + 1):
            agg[n].append(p_comp(pr, n))
    mcp = mc_profile(w, nmax, trials=2000)
    print(f"\n[T2c] population: {len(prefs)} level-{w} survivors (j<= {J}); mean 1-frequency = "
          f"{sum(onefreq)/len(onefreq):.4f}")
    for n in range(1, nmax + 1):
        mu = sum(agg[n])/len(agg[n]); var = sum((v-mu)**2 for v in agg[n])/len(agg[n])
        print(f"      n={n:2d}: population mean p(n) = {mu:7.2f} (sd {var**0.5:5.2f}) | coin MC = {mcp[n]:7.2f} | max = {min(2**n, w-n+1)}")

# ---------- riders / ghost rays ----------
print("\n[T2d] riders: m/2 in Z_3 (clean streams of ghost-ray multipliers u = m/(2u*))")
Q4 = 3 ** 4000
for m in (-1, -7, 1, 5, -5, 7):
    x = (m * pow(2, -1, Q4)) % Q4
    d = digits3(x, 64)
    first2 = next((i for i, t in enumerate(d) if t > 1), None)
    u = (x * pow(ustar % Q4, -1, Q4)) % Q4
    du = digits3(u, 4000)
    pd_ = [p_comp(digits3(x, 40), n) for n in range(1, 8)]
    pu = [p_comp(du, n) for n in (5, 10, 20)]
    print(f"      m={m:3d}: digits(m/2)[:24]={''.join(map(str, d[:24]))} first-2 at {first2}; "
          f"p(n of m/2 stream, n<=7)={pd_}; p(n of u=m/(2u*), n=5/10/20)={pu}")

# ---------- near-max M_infty point by construction ----------
r = random.Random(20250712)
A_dig = [r.randrange(2) for _ in range(4000)]
A = sum(t * 3**i for i, t in enumerate(A_dig))
u = (A * pow(ustar % Q4, -1, Q4)) % Q4
# u*u* mod 3^4000 must equal A (receipt of M_inf membership)
assert (u * ustar) % Q4 == A
pA = [p_comp(A_dig, n) for n in (1, 4, 7, 10, 20)]
pu_ = [p_comp(digits3(u, 4000), n) for n in (1, 4, 7, 10, 20)]
print(f"\n[T2e] constructed M_inf point u = A/u* (A = 4000 pseudo-random Cantor digits): "
      f"clean (u*u* = A in {{0,1}}) VERIFIED to depth 4000")
print(f"      p(n) of clean stream A: {pA} (max { [min(2**n, 4001-n) for n in (1,4,7,10,20)] })")
print(f"      p(n) of multiplier u's own ternary digits: {pu_} (max { [min(3**n, 4001-n) for n in (1,4,7,10,20)] })")

json.dump(dict(t1=t1, rows=rows, table=table), open("/home/z/my-project/socketwar/m07_out.json", "w"))
print("\n[done] wrote m07_out.json")
