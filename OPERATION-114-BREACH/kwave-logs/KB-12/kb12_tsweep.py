# kb12_tsweep.py — KB-12: DIRECT FULL-THEOREM sweep on the complete exponent block
# K = 5..9001 (the union of the class-specific runs), one clean receipt:
#   T: ∀ 5 ≤ K ≤ 9001: ¬quiet(4^K)  — method A (full divmod ternary chain),
# with per-class method-B receipts:
#   r=2: d_0 = 1, d_1 = 2 (Theorem 1, modular formula);
#   r=0: first2 cross-receipt vs modular scan;
#   r=1: same.
# This is the empirical closure of the certificate's residue decomposition over the
# block — EVIDENCE, not proof (no finite-computation victory claimed).
import sys, time
sys.path.insert(0, "/home/z/breach-reports/K-work/KB-12")
from kb12_lib import quiet, first2, digit_mod, first2_mod, log

W = "/home/z/breach-reports/K-work/KB-12"
LOG = open(f"{W}/kb12_tsweep.log", "w")
t0 = time.time()
def out(*a):
    log(*a); print(*a, file=LOG, flush=True)

KMIN, KMAX = 5, 9001
cnt = {0: 0, 1: 0, 2: 0}
viol = []
for K in range(KMIN, KMAX + 1):
    X = 4 ** K
    if quiet(X):
        viol.append(K)
        continue
    r = K % 3
    cnt[r] += 1
    if r == 2:
        assert digit_mod(K, 0) == 1 and digit_mod(K, 1) == 2   # Theorem 1 receipt
    else:
        f = first2(X)
        assert f >= 0 and first2_mod(K, f + 2) == f             # cross receipt
out(f"[T-SWEEP] K = {KMIN}..{KMAX} ({KMAX-KMIN+1} exponents): quiet(4^K) = FALSE for ALL: "
    f"{'PASS' if not viol else 'VIOLATIONS ' + str(viol)}")
out(f"[T-SWEEP] class census: r=0 (needs L0-EXCL): {cnt[0]}, r=1 (needs L1-EXCL): {cnt[1]}, "
    f"r=2 (Theorem 1, unconditional): {cnt[2]} "
    f"({cnt[2]/(KMAX-KMIN+1):.4f} of the block)")
out(f"[T-SWEEP] receipts: r=2 nodes carry d_0=1,d_1=2 modular proof-receipts; "
    f"r=0/1 nodes carry first2 cross-receipts (methods A vs B agree)")
out(f"[T-SWEEP] runtime {time.time()-t0:.1f}s — EVIDENCE for the pending lemmas, not proof.")
LOG.close()
