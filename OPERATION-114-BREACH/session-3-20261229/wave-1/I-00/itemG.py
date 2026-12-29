# I-00 audit, item G: "Fibonacci adjacency law nb(m) = F_{m+1}".
# (G1) V01 statement (precise): # of words in {0,1}^m whose maximal runs of 1s all have even length = F_{m+1}
#      (F_1 = F_2 = 1).  Brute force m <= 24 + 2-state automaton DP m <= 300.
# (G2) The ORIGINAL corpus definition (KH-01 l.202 / KH-02 l.114): nb(m) := #{e mod 3^m : e and e+1 both quiet mod 3^(m+1)}.
#      Computed directly m <= 10 and compared with F_{m+1}.
# (G3) V01's "cascade connection" = tiling iff (Bridge B): X quiet, 4 | X  ==>  X/4 quiet <=> all 1-runs of X even.
#      Exhaustive for X < 3^12; plus the cascade first2 law (first2(X/4) = end of first odd run + 1, digits (1,2) there).
import time
def fib(n):
    a, b = 1, 1
    for _ in range(n - 1):
        a, b = b, a + b
    return a
def all_even_runs(w):
    run = 0
    for ch in w:
        if ch == 1:
            run += 1
        else:
            if run % 2:
                return False
            run = 0
    return run % 2 == 0
t0 = time.time()
# (G1)
bad = 0
for m in range(0, 25):
    cnt = sum(1 for n in range(1 << m) if all_even_runs([(n >> i) & 1 for i in range(m)]))
    if cnt != fib(m + 1):
        bad += 1
        print("G1 m=%d brute %d vs F_{m+1}=%d MISMATCH" % (m, cnt, fib(m + 1)))
print("(G1) V01 statement, brute force m=0..24: mismatches %d -> %s ;  values m=0..13: %s" % (bad, "MATCH" if bad == 0 else "MISMATCH", [fib(m + 1) for m in range(14)]))
C, O = 1, 0
bad2 = 0
for m in range(0, 300):
    if C != fib(m + 1):
        bad2 += 1
    C, O = C + O, C          # C --0--> C, O --1--> C ; C --1--> O
print("(G1) 2-state automaton DP m=0..299 vs F_{m+1}: mismatches %d" % bad2)

# (G2) original definition
def quiet(x):
    while x:
        x, r = divmod(x, 3)
        if r == 2:
            return False
    return True
vals = []
for m in range(0, 11):
    mod = 3**(m + 1)
    cnt = sum(1 for e in range(3**m) if quiet(e % mod) and quiet((e + 1) % mod))
    vals.append(cnt)
print("(G2) ORIGINAL nb(m) = #{e mod 3^m : e, e+1 both quiet mod 3^(m+1)}, m=0..10 :", vals)
print("      F_{m+1}                                              :", [fib(m + 1) for m in range(11)])
print("      -> %s" % ("MATCH" if vals == [fib(m + 1) for m in range(11)] else "MISMATCH (first at m=%d: %d vs F_{m+1}=%d)" % (next(i for i in range(11) if vals[i] != fib(i + 1)), vals[next(i for i in range(11) if vals[i] != fib(i + 1))], fib(next(i for i in range(11) if vals[i] != fib(i + 1)) + 1))))

# (G3) tiling iff, exhaustive X < 3^12
def runs_of(x):
    """maximal 1-runs of quiet x as (start, length), LSB-indexed"""
    out = []; p = 0; run = 0; start = None
    while x:
        x, r = divmod(x, 3)
        if r == 1:
            if run == 0:
                start = p
            run += 1
        else:
            if run:
                out.append((start, run))
            run = 0
        p += 1
    if run:
        out.append((start, run))
    return out
def first2(x):
    p = 0
    while x:
        x, r = divmod(x, 3)
        if r == 2:
            return p
        p += 1
    return None
n_div = n_even = viol = casc_viol = 0
xs = [0]
for p in range(12):
    xs += [x + 3**p for x in xs]
assert len(xs) == 4096 and all(quiet(x) for x in xs)
for X in xs:
    if X % 4:
        continue
    n_div += 1
    rr = runs_of(X)
    ev = all(l % 2 == 0 for _, l in rr)
    n_even += ev
    if quiet(X // 4) != ev:
        viol += 1
    if not ev:
        # first odd run (LSB-first order), its end position
        st, l = next((st, l) for st, l in rr if l % 2 == 1)
        end = st + l - 1
        Y = X // 4
        d = [(Y // 3**i) % 3 for i in range(end + 3)]
        if first2(Y) != end + 1 or d[end] != 1 or d[end + 1] != 2:
            casc_viol += 1
print("(G3) quiet X < 3^12 with 4|X: %d (corpus 1055) ; all-even-runs among them: %d (corpus 232 = F_13 - 1) ; tiling-iff violations: %d -> %s"
      % (n_div, n_even, viol, "MATCH" if viol == 0 and n_div == 1055 and n_even == 232 else "MISMATCH"))
print("      cascade law (first2(X/4) = end of first odd run + 1, digits (1,2) at (end, end+1)): violations %d of %d" % (casc_viol, n_div - n_even))
print("t=%.1fs" % (time.time() - t0))
