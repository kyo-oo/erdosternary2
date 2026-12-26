#!/usr/bin/env python3
# KB-01 Task 3 machine verification: exact minimal periods of the digit maps v -> d_p(4^v),
# cycle contents (0/1/2 counts), digit-bijection law. No floats.
import sys
from collections import Counter

def dpow(p, e):
    m = 3 ** (p + 1)
    return (pow(4, e, m) // 3 ** p) % 3

fails = []
def check(name, ok):
    if not ok: fails.append(name)
    return ok

PMAX = 12

# ---------- (A) minimal period + cycle content, primary method (3-arg pow) ----------
rows = []
cycstr = {}
for p in range(0, PMAX + 1):
    L = 3 ** p
    arr = [dpow(p, v) for v in range(L)]
    # minimal period: test cand = 3^j ascending; a cand is a period iff cyclic shift by cand
    # fixes the block arr (justified since 3^p is a proven period of the infinite sequence).
    T = None
    for j in range(p + 1):
        cand = 3 ** j
        if all(arr[(v + cand) % L] == arr[v] for v in range(L)):
            T = cand
            break
    check(f"period p={p}", T == L)
    cnt = Counter(arr)
    if p == 0:
        okC = (cnt[0] == 0 and cnt[1] == 1 and cnt[2] == 0); exp = (0, 1, 0)
    else:
        e = L // 3
        okC = (cnt[0], cnt[1], cnt[2]) == (e, e, e); exp = (e, e, e)
    check(f"content p={p}", okC)
    rows.append((p, T, cnt[0], cnt[1], cnt[2], exp))
    if p <= 5:
        cycstr[p] = "".join(map(str, arr))
    frac2 = cnt[2] / L if L else 0.0
    print(f"p={p:2d}  minimal period = {T:>7}  ({'OK==3^' + str(p) if T == L else 'FAIL'})   "
          f"counts 0/1/2 over one period = {cnt[0]}/{cnt[1]}/{cnt[2]} (expected {exp})   "
          f"frac2 = {cnt[2]}/{L} = 1/3 exactly: {okC}")

print()
print("cycles (d_p(4^v))_{v=0..3^p-1}, little-endian positions p<=5:")
for p in range(0, 6):
    print(f"  p={p}: {cycstr[p]}")

# ---------- (B) 2nd method for minimal period: multiplication-chain residues ----------
ok_all = True
for p in range(0, 10):
    L = 3 ** p; M = 3 ** (p + 1)
    arr = []
    r = 1
    for v in range(L):
        arr.append((r // 3 ** p) % 3)
        r = r * 4 % M
    T = None
    for j in range(p + 1):
        cand = 3 ** j
        if all(arr[(v + cand) % L] == arr[v] for v in range(L)):
            T = cand; break
    if T != L: ok_all = False
check("period 2nd method p<=9", ok_all)
print(f"\n[B] 2nd method (multiplication-chain residues), minimal period == 3^p for p=0..9: {'PASS' if ok_all else 'FAIL'}  [10 periods]")

# ---------- (C) 2nd method for content: count U_1 residues r ≡ 1 mod 3 by digit p ----------
ok_all = True
for p in range(1, PMAX + 1):
    tp = 3 ** p; M = 3 ** (p + 1)
    c2 = Counter((r // tp) % 3 for r in range(1, M, 3))
    if (c2[0], c2[1], c2[2]) != (tp // 3,) * 3: ok_all = False
check("content 2nd method", ok_all)
print(f"[C] 2nd method (count r≡1 mod 3 in [0,3^(p+1)) by digit p): each of 0/1/2 occurs 3^(p-1) times, p=1..{PMAX}: "
      f"{'PASS' if ok_all else 'FAIL'}  [{PMAX} levels]")

# ---------- (D) digit-bijection law: v -> (4^v - 1)/3 mod 3^p is a bijection ----------
ok_all = True
for p in range(0, PMAX + 1):
    L = 3 ** p; M = 3 ** (p + 1)
    vals = sorted(((pow(4, v, M) - 1) // 3) % L for v in range(L))
    if vals != list(range(L)): ok_all = False
check("bijection", ok_all)
print(f"[D] v -> (4^v-1)/3 mod 3^p is a bijection Z/3^p -> Z/3^p, p=0..{PMAX}: {'PASS' if ok_all else 'FAIL'}  "
      f"[{sum(3**p for p in range(PMAX+1))} pow evaluations, full sorted comparison]")

# ---------- (E) 2nd method for bijection: tuple map v -> (d_1..d_p) is injective ----------
ok_all = True
for p in range(1, 8):
    L = 3 ** p; M = 3 ** (p + 1)
    s = set(); r = 1
    for v in range(L):
        s.add(tuple((r // 3 ** i) % 3 for i in range(1, p + 1)))
        r = r * 4 % M
    if len(s) != L: ok_all = False
check("bijection 2nd method", ok_all)
print(f"[E] 2nd method: v -> (d_1(4^v),...,d_p(4^v)) injective on Z/3^p (hence bijective onto {{0,1,2}}^p), p=1..7: "
      f"{'PASS' if ok_all else 'FAIL'}  [7 levels]")

# ---------- (F) closed form d_1(4^v) = v mod 3 over full period ----------
bad = [v for v in range(3 ** 5) if dpow(1, v) != v % 3]
check("d1 closed form", not bad)
print(f"[F] d_1(4^v) = v mod 3 for all v < 3^5: {'PASS' if not bad else 'FAIL'}  [243 checks]")

print()
print("RESULT:", "ALL CHECKS PASS" if not fails else "FAILURES: " + str(fails))
sys.exit(0 if not fails else 1)
