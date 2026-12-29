"""E02 Task 1: recompute v_3(W_s(u)) - s (s = 1..12) for quiet cores K = 0,1,4 and 600 other exponents."""
import sys, random, csv
sys.path.insert(0, "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/E02")
from e02_engine import *

SEAT = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/E02"
SMAX, N = 12, 24
U = ustar_mod(N)
# --- Lemma A cross-check: c(s) = u* mod 3^(s+1), c(s) != u* mod 3^(s+2) ---
lemmaA = all((c_mod(s, N) - U) % 3 ** (s + 1) == 0 and (c_mod(s, N) - U) % 3 ** (s + 2) != 0
            for s in range(0, N - 2))
print("Lemma A (c(s) ~ u* mod 3^(s+1), not mod 3^(s+2)), s = 0..%d: %s" % (N - 3, lemmaA))
print("u* digits (LSB first, 12):", digits_low(U, 12))

C = [None] + [c_exact(s) for s in range(1, SMAX + 1)]   # exact integers

def pat(u):
    return [v3(6 * u * C[s] + 27 - 6 * A(u)) for s in range(1, SMAX + 1)]   # v_3(W_s(u)) - s exactly

print("\n== quiet cores (exact integers) ==")
quiet = {}
for K in (0, 1, 4):
    sig, u = three_free(K)
    quiet[K] = pat(u)
    print("K=%d  u=%d  v3(W_s(u))-s, s=1..%d: %s   rho1=%d predicted %s" % (K, u, SMAX, quiet[K], rho1(u, N), predicted_pattern(u, SMAX, N)))

# --- 600 other exponents ---
random.seed(20261229)
Ks = list(range(5, 305)) + sorted(random.sample(range(5, 10 ** 5 + 1), 300))
rows, ok, ties, tie_ok, hist, const3, cls1, cls4 = [], 0, 0, 0, {}, 0, 0, 0
for K in Ks:
    sig, u = three_free(K)
    f2 = first2(K, 40)
    p = pat(u)
    pred = predicted_pattern(u, SMAX, N)
    agree = all((q.startswith(">=") and p[i] >= int(q[2:])) or (q.startswith("=") and p[i] == int(q[1:]))
                for i, q in enumerate(pred))
    ok += agree
    ties += any(q.startswith(">=") for q in pred)
    tie_ok += (any(q.startswith(">=") for q in pred) and agree)
    hist[p[-1]] = hist.get(p[-1], 0) + 1
    const3 += (len(set(p[2:])) == 1)
    if u % 81 == 1 and K != 1: cls1 += (p == quiet[1])
    if u % 81 == 4 and K != 4: cls4 += (p == quiet[4])
    rows.append([K, sig, u, f2, rho1(u, N)] + p + pred)
with open(SEAT + "/task1-patterns.csv", "w", newline="") as fh:
    w = csv.writer(fh); w.writerow(["K", "sigma", "u", "first2(<40)", "rho1"] + ["s=%d" % s for s in range(1, SMAX + 1)] + ["pred%d" % s for s in range(1, SMAX + 1)])
    w.writerows(rows)
n = len(Ks)
print("\n== %d exponents K in [5, 1e5] (300 consecutive 5..304 + 300 random, seed 20261229) ==" % n)
print("all loud (a digit 2 below position 40): %d / %d;  max first2 = %s" % (sum(r[3] is not None for r in rows), n, max(r[3] for r in rows if r[3] is not None)))
print("pattern == 1+min(rho1, s+1+v3(u)) (ties >=): %d / %d   (ties predicted: %d, of which >= holds: %d)" % (ok, n, ties, tie_ok))
print("v3(W_12(u))-12 histogram:", dict(sorted(hist.items())))
print("constant for all s>=3: %d / %d;  v3(W_12)-12 == 4: %d" % (const3, n, hist.get(4, 0)))
print("u == 1 mod 81 (K != 1): %d cores, pattern == K=1 pattern: %d;  u == 4 mod 81 (K != 4): %d cores, == K=4 pattern: %d" % (
    sum(r[2] % 81 == 1 for r in rows), cls1, sum(r[2] % 81 == 4 for r in rows), cls4))
