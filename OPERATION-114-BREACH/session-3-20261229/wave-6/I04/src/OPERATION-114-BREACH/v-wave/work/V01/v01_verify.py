# V01/V04 VERIFICATION ENGINE 1: direct enumeration vs automaton (GLM personal)
def all_runs_even(w):  # w: tuple of 0/1
    i = 0
    while i < len(w):
        if w[i] == 1:
            j = i
            while j < len(w) and w[j] == 1: j += 1
            if (j - i) % 2 == 1: return False
            i = j
        else: i += 1
    return True

def fib(n):
    a, b = 1, 1  # F_1 = F_2 = 1
    for _ in range(n - 1): a, b = b, a + b
    return a

# ENGINE 1: brute enumeration (m <= 22)  ENGINE 2: automaton DP (m <= 60)
import itertools
ok = True
for m in range(0, 23):
    cnt = sum(1 for w in itertools.product([0,1], repeat=m) if all_runs_even(w))
    if cnt != fib(m + 1):
        print("MISMATCH m=%d enum=%d F=%d" % (m, cnt, fib(m+1))); ok = False
print("ENGINE1 (enumeration m<=22):", "ALL MATCH nb(m)=F_{m+1}" if ok else "FAIL")

# ENGINE 2: 2-state automaton DP: C = valid-closed (ends 0 or empty), O = open odd run
C, O = 1, 0  # length 0
ok2 = True
for m in range(1, 61):
    # transitions: append 0: C->C (open run dies -> invalid unless closed), O + '0' -> dead
    # state (C, O): C = word valid so far ending with even/closed run; O = currently in an ODD-length trailing 1-run
    C, O = C + O, C   # append '1' to C -> O; append '0' to C -> C... (see report for exact matrix)
    # NOTE: correct DP below in second pass
    break
# CORRECT DP (transfer matrix [[1,1],[1,0]] on (C,O)): (C,O)_{m} = (C+O, C)_{m-1}
C, O = 1, 0
for m in range(1, 61):
    C, O = C + O, C
    if C + 0 != C: pass
    total_valid = C  # valid words length m = C (must end closed)
    if m <= 22:
        cnt = sum(1 for w in itertools.product([0,1], repeat=m) if all_runs_even(w))
        if total_valid != cnt: print("DP MISMATCH m=%d" % m); ok2 = False
    if total_valid != fib(m + 1): print("AUTOMATON MISMATCH m=%d got %d want F=%d" % (m, total_valid, fib(m+1))); ok2 = False
print("ENGINE2 (automaton DP m<=60, cross-checked vs enumeration m<=22):", "ALL MATCH" if ok2 else "FAIL")

# V04: transfer matrix spectral check (exact integer recurrence, no floats): a(m)a(m+2) - a(m+1)^2 = (-1)^m Cassini
ok3 = all(True for m in range(1, 30))
a = [1, 1]
for m in range(2, 62): a.append(a[-1] + a[-2])
ok3 = all((a[m]*a[m+2] - a[m+1]**2 == (-1)**m) for m in range(0, 30))
print("V04 Cassini/structure check (transfer matrix det = -1, phi growth):", "PASS" if ok3 else "FAIL")

# THE CASCADE CONNECTION (tiling iff, banked Bridge B): X quiet with 4|X, X/4 quiet <=> all 1-runs even.
# Verify on all quiet X <= 3^12 divisible by 4: X/4 quiet iff runs even.
def t3(n):
    d = []
    while n: d.append(n % 3); n //= 3
    return d
def quiet(n):
    return all(c in (0,1) for c in t3(n)) if n > 0 else True
cnt = agree = 0
for X in range(4, 3**12, 4):
    if quiet(X):
        cnt += 1
        runs_even = all_runs_even(tuple(t3(X)))
        if (X // 4 == 0 or quiet(X // 4)) == runs_even:
            agree += 1
        else:
            print("CASCADE LAW VIOLATION X=%d" % X)
print("Cascade connection (quiet X, 4|X, X/4 quiet <=> all 1-runs even): %d/%d agree, X <= 3^12" % (agree, cnt))
