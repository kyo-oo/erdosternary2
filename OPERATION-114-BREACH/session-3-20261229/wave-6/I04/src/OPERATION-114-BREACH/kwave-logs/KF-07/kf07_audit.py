#!/usr/bin/env python3
"""KF-07 — STATEMENT-FREEZE AUDIT: independent spot-checks of every drift item.

Verifies, from scratch (no seat code imported), the statement-level disputes:
  A. Threshold law:  T = M+1 exact (562, falsifier); refutes 'clean iff j >= span'
     and the brief's 'j >= M+2 necessity'; boundary 2 at column 3M at j = M.
  B. Kill formula:   killed child j* = (2 - D) mod 3 on the S1 tree, t <= 10.
  C. Cascade law:    first2(X/4) = end of first odd run + 1; the digit 2 sits at
     end+1 (KD-08 sec3.4's 'd_{e+2l} = 2' is a typo); X = 28 adjudication.
  D. Period law:     d_i(4^v) has period exactly 3^i; 2*3^(i-1) is NOT a period.
  E. Theorem 1:      4^(3m+2) = 21_3 (mod 9) for all m in range.
  F. Ladder/census anchors: 653190945016 = 562*(3^19+1) in F0 (M+2 not needed).
"""
import sys

def digits(X):
    d = []
    while X:
        d.append(X % 3); X //= 3
    return d

def quiet(X):
    return all(t <= 1 for t in digits(X))

def d_(p, X):
    return (X // (3**p)) % 3

def first2(X):
    for p, t in enumerate(digits(X)):
        if t == 2:
            return p
    return None

def span(X):
    return len(digits(X)) if X else 1

fails = 0
def check(name, cond):
    global fails
    print(("PASS " if cond else "FAIL ") + name)
    if not cond:
        fails += 1

# ---------- A. Threshold law ----------
print("== A. THRESHOLD LAW (T = span(face)+1 = top+2; 2 at column 3M at j = M) ==")
for c, face_mult, name in [(562, 1, "562/F0"), (871070230939, 4, "871070230939/F1")]:
    q = face_mult * c**3
    assert quiet(q)
    M = span(q)
    # quiet for j = M+1, M+2 ; dirty at j = M with single 2 at 3M ; dirty at M-1
    j_clean = M + 1
    ok_clean = quiet(face_mult * (c * (3**j_clean + 1))**3)
    ok_clean2 = quiet(face_mult * (c * (3**(M+2) + 1))**3)
    nM = c * (3**M + 1)
    cubeM = face_mult * nM**3
    dirty_M = not quiet(cubeM)
    twos = [p for p, t in enumerate(digits(cubeM)) if t == 2]
    ok_boundary = twos == [3*M]
    nMm1 = c * (3**(M-1) + 1)
    dirty_Mm1 = not quiet(face_mult * nMm1**3)
    check(f"{name}: M={M}, quiet at j=M+1 ({j_clean})", ok_clean)
    check(f"{name}: quiet at j=M+2", ok_clean2)
    check(f"{name}: dirty at j=M with exactly one 2 at column 3M={3*M} (got {twos})", dirty_M and ok_boundary)
    check(f"{name}: dirty at j=M-1", dirty_Mm1)
    # refutation of 'clean iff j >= span (=M)': j = M must NOT be clean
    check(f"{name}: REFUTES brief clause 'clean iff j >= span' (j=M={M} is dirty)", dirty_M)

# ---------- B. Kill formula j* = 2 - D ----------
print("== B. THEOREM A KILL FORMULA (j* = 2 - D mod 3) on S1 tree, t<=10 ==")
S = {1}
tot = kill_ok = oldform_ok = 0
for t in range(1, 11):
    Snew = set()
    for r in S:
        for j in (0, 1, 2):
            child = r + j * 3**t
            if quiet(4 * child**3 % 3**(t+2)) if False else True:
                # membership test mod 3^(t+1): need ALL digits 0..t of 4*child^3 <= 1
                v = (4 * child**3) % 3**(t+1)
                if all(tt <= 1 for tt in digits(v)) and (v // 3**t) % 3 <= 1:
                    Snew.add(child)
    S = Snew
# now check the branching law at each node of the final levels
S2 = {1}
for t in range(1, 9):
    nodes = [r for r in S2]
    for r in nodes:
        D = d_(t+1, 4*r**3)
        cands = {}
        for j in (0, 1, 2):
            child = r + j*3**t
            # digit at t+1 of 4*child^3
            dd = d_(t+1, 4*child**3)
            cands[j] = dd
        killed = [j for j in (0,1,2) if cands[j] == 2]
        tot += 1
        if killed == [(2 - D) % 3]:
            kill_ok += 1
        if killed == [(-D) % 3]:
            oldform_ok += 1
    # advance tree
    S2 = {r + j*3**t for r in S2 for j in (0,1,2)
          if all(tt <= 1 for tt in digits((4*(r + j*3**t)**3) % 3**(t+1)))}
check(f"kill formula j* = 2-D: {kill_ok}/{tot} nodes", tot > 0 and kill_ok == tot)
check(f"OLD banked form j* = -D matches killed child: {oldform_ok}/{tot} (expect 0)", oldform_ok == 0)

# ---------- C. Cascade law ----------
print("== C. CASCADE LAW (first2(X/4) = end of first odd run + 1) ==")
def first_odd_run_end(X):
    ds = digits(X)
    i = 0
    n = len(ds)
    while i < n:
        if ds[i] == 1:
            j = i
            while j < n and ds[j] == 1:
                j += 1
            if (j - i) % 2 == 1:
                return j - 1   # end position of first odd run
            i = j
        else:
            i += 1
    return None

import random
random.seed(114)
fires = ok_law = ok_end_digit = 0
for trial in range(4000):
    # random quiet X with 4 | X
    L = random.randint(2, 40)
    X = sum((1 if random.random() < 0.5 else 0) * 3**i for i in range(L))
    X += 3**L if random.random() < 0.5 else 0
    if X % 4 or not quiet(X) or X < 4:
        continue
    e2l = first_odd_run_end(X)
    if e2l is None:
        continue  # all-even: X/4 quiet (Bridge B)
    fires += 1
    Y = X // 4
    if first2(Y) == e2l + 1:
        ok_law += 1
    if d_(e2l, Y) == 1 and d_(e2l + 1, Y) == 2:
        ok_end_digit += 1
check(f"cascade first2(X/4) = end+1: {ok_law}/{fires} random fires", fires > 100 and ok_law == fires)
check(f"cascade digit pair d_end(X/4)=1, d_(end+1)(X/4)=2: {ok_end_digit}/{fires}", ok_end_digit == fires)
# X = 28 adjudication of KD-08 sec3.4 typo
X = 28; Y = 7
check("X=28: first odd run [0,0], first2(7)=1=end+1", first_odd_run_end(X) == 0 and first2(Y) == 1)
check("X=28: d_0(7)=1 != 2  => KD-08 sec3.4 literal 'd_{e+2l}(X/4)=2' is FALSE (typo confirmed)",
      d_(0, Y) == 1 and d_(1, Y) == 2)

# ---------- D. Period law ----------
print("== D. PERIOD LAW (period of d_i(4^v) is exactly 3^i; not 2*3^(i-1)) ==")
ok_per = ok_min = ok_ref = True
for i in range(1, 7):
    P = 3**i
    for v in range(0, 3*P, max(1, P//3)):
        if d_(i, pow(4, v + P, 3**(i+2))) != d_(i, pow(4, v, 3**(i+2))):
            ok_per = False
    # minimality: 3^(i-1) is not a period
    v0 = d_(i, pow(4, 0, 3**(i+2)))
    v1 = d_(i, pow(4, 3**(i-1), 3**(i+2)))
    v2 = d_(i, pow(4, 2*3**(i-1), 3**(i+2)))
    if not (v0 != v1 and v1 != v2 and v0 != v2):
        ok_min = False
    # refutation of 2*3^(i-1) as period
    if d_(i, pow(4, 2*3**(i-1), 3**(i+2))) != d_(i, pow(4, 0, 3**(i+2))):
        pass  # good: differs
    else:
        ok_ref = False
check("d_i(4^v) has period 3^i (sample)", ok_per)
check("minimal: v, v+3^(i-1), v+2*3^(i-1) give pairwise distinct digits (0,1,2 family)", ok_min)
check("2*3^(i-1) is NOT a period (charter's old form refuted)", ok_ref)

# ---------- E. Theorem 1 ----------
print("== E. THEOREM 1 (4^(3m+2) = 21_3 mod 9, all m) ==")
ok = all(pow(4, 3*m+2, 9) == 7 for m in range(300))
check("4^(3m+2) mod 9 == 7 (=21_3) for m = 0..299", ok)

# ---------- F. M+2 not necessary (brief sec1 erratum) ----------
print("== F. BRIEF sec1 'j >= M+2' IS NOT NECESSARY (j = M+1 suffices) ==")
c = 562
M = span(c**3)                      # 18
n19 = c * (3**19 + 1)
check("653190945016 == 562*(3^19+1)", n19 == 653190945016)
check(f"562: j = M+1 = {M+1} < M+2 = {M+2} ALREADY clean => brief 'exactly at M+2' wrong",
      quiet(n19**3) and M + 1 < M + 2)
n20 = c * (3**20 + 1)
check("1959572833924 == 562*(3^20+1)", n20 == 1959572833924)
check("both descendants non-quiet (falsifiers)", not quiet(n19) and not quiet(n20))
check("falsifier anatomy: 871070230939 = 254731*3419569", 254731*3419569 == 871070230939)

print()
print("ALL CHECKS PASS" if fails == 0 else f"{fails} FAILURES")
sys.exit(1 if fails else 0)
