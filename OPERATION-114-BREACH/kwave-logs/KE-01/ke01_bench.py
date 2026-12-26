#!/usr/bin/env python3
"""KE-01 bench/sanity: validate the digit extractor against banked strings,
KD-01 receipts, and measure per-K cost to size the main sweep."""
import time, sys

P = "/home/z/breach-reports/K-work/KE-01/"

POW3 = [1] * 80
for j in range(1, 80):
    POW3[j] = POW3[j - 1] * 3
MOD62 = POW3[62]          # residue gives digits p = 0..61 exactly

def digits_of(x):
    """little-endian ternary digits of exact int x"""
    ds = []
    while x:
        x, r = divmod(x, 3)
        ds.append(r)
    return ds or [0]

def first2_exact(x):
    for p, d in enumerate(digits_of(x)):
        if d == 2:
            return p
    return -1  # quiet

def first2_mod(K, cap=60):
    """first p<=cap with d_p(4^K)==2 via one modular pow; -1 => survivor (first2>cap or quiet)."""
    R = pow(4, K, MOD62)
    for p in range(cap + 1):
        if (R // POW3[p]) % 3 == 2:
            return p
    return -1

def first2_brief(K, cap=60):
    """the brief's exact weapon formula, digit by digit (independent code path)."""
    for p in range(cap + 1):
        if (pow(4, K, POW3[p + 1]) // POW3[p]) % 3 == 2:
            return p
    return -1

ok = True
def chk(name, cond):
    global ok
    print(("PASS" if cond else "FAIL"), name)
    if not cond:
        ok = False

# --- banked strings (brief + KD-01) ---
banked = {
    5:  "1101221",       # brief / KD-01
    6:  "12121201",      # KD-01 D-set
    7:  "211110211",     # KD-01 D-set
    12: "1011120101000101",   # brief ladder
    13: "11200021111001111",  # brief ladder
}
for K, s in banked.items():
    ds = digits_of(4 ** K)
    st = "".join(str(d) for d in reversed(ds))
    chk(f"string 4^{K} == {s}", st == s)
    chk(f"first2(4^{K}) exact==mod: {first2_exact(4**K)}", first2_exact(4 ** K) == first2_mod(K))
    chk(f"first2(4^{K}) brief==mod", first2_brief(K) == first2_mod(K))
# expected first2 values: 4^5->1, 4^6->2, 4^7->2 (d_2=2 in 211110211_3), 4^12->10, 4^13->10 (KD-01: m=4 both faces 10)
for K, want in [(5, 1), (6, 2), (7, 2), (12, 10), (13, 10)]:
    chk(f"first2(4^{K})=={want}", first2_mod(K) == want)

# --- KD-01 walk-theorem spot receipts (their C2: all m<=1200 both faces, kill = t*+2) ---
def jstar(t, sig, mu):
    d = (pow(4, 3 * mu + sig, POW3[t + 3]) // POW3[t + 2]) % 3
    return (2 - d) % 3

def walk_kill(m, sig, tmax=58):
    mu, t, mt = 0, 0, m % 3
    while t <= tmax:
        if mt == jstar(t, sig, mu):
            return t + 2
        mu += mt * POW3[t]
        t += 1
        mt = (m // POW3[t]) % 3
    return -2

bad = 0
for m in range(0, 1201):
    for sig in (0, 1):
        a = walk_kill(m, sig); b = first2_mod(3 * m + sig)
        # sentinels: walk -2 == survivor == mod -1 (quiet/beyond-cap: only m=0,1 known)
        if not (a == b or (a == -2 and b == -1)):
            bad += 1
            if bad < 5: print("  walk mismatch:", m, sig, a, b)
chk("walk law == direct first2 on all m<=1200 both faces (2402 walks; sentinel-aligned)", bad == 0)

# --- KD-01 deepest kills m<=20000 (C6): 27 @ 4243 sigma=0 ; 23 @ 11316 sigma=1 ---
mx0 = max(first2_mod(3 * v) for v in range(5, 20001))
mx1 = max(first2_mod(3 * v + 1) for v in range(5, 20001))
f0 = [v for v in range(5, 20001) if first2_mod(3 * v) == mx0]
f1 = [v for v in range(5, 20001) if first2_mod(3 * v + 1) == mx1]
chk(f"KD-01 parity sigma=0: max={mx0} first at v={f0[0]} (all: {f0})", mx0 == 27 and f0[0] == 4243)
chk(f"KD-01 parity sigma=1: max={mx1} first at v={f1[0]} (all: {f1})", mx1 == 23 and f1[0] == 11316)

# --- Theorem 1 (r=2 face) spot check: d_1(4^(3m+2)) == 2 for all m<=5000 ---
chk("Theorem1 r=2 face d_1==2 m<=5000",
    all((pow(4, 3 * m + 2, 27) // 3) % 3 == 2 for m in range(0, 5001)))

# --- timing ---
t0 = time.time()
N = 200000
for v in range(5, N + 1):
    first2_mod(3 * v)
t1 = time.time()
for v in range(5, N + 1):
    first2_mod(3 * v)
    first2_mod(3 * v + 1)
    first2_mod(v)   # parent
t2 = time.time()
print(f"timing: one-face sweep v<= {N}: {t1-t0:.2f}s   three-pow per v (both faces + parent): {t2-t1:.2f}s")
print(f"projected VMAX=1e6 main sweep (3 pows/v): {(t2-t1)*5:.1f}s")

print("ALL SANITY:", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
