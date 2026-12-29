# K-WAVE — THE FINAL BATTLEFIELD BRIEF (v1, Command-issued; read FIRST, every seat)

TARGET (Erdos ternary on powers of 4): forall K >= 5, exists p: d_p(4^K) = 2.
d_p(Y) = (Y // 3^p) % 3 (p=0 = units). Quiet(X) := all ternary digits of X in {0,1}.
HFTAIL is BYPASSED and FORBIDDEN as a dependency. Numerics are EVIDENCE, not proof —
label every claim VERIFIED / EVIDENCE / CONJECTURED.

## 1. DEFINITIONS (frozen)
- F0 := {n >= 1 : n^3 quiet}. F1 := {n >= 1 : 4n^3 quiet}. S1_t := {r mod 3^t : 3-!r, 4r^3 quiet mod 3^t}; S0_t same for r^3. |S1_t| = |S0_t| = 3*2^(t-2) (t>=2), LAW, machine-verified t<=24.
- Shift-product: for a member c and shift j: the number c*(3^j+1). Identity (carry-free four copies):
  (3^j+1)^3 = 3^(3j) + 3^(2j+1) + 3^(j+1) + 1.
- Core: an F-member NOT itself of the form c'*(3^j+1) with c' an F-member. Clean threshold: if c^3
  quiet mod 3^M and j >= M+2 then c*(3^j+1) is an F-member exactly (LAW, machine-verified families).
- Non-quiet forest members (the falsifiers): F-members that are NOT quiet. CORRECTED primitive non-quiet
  cores (K-wave KA-02/06/07, machine-verified): F0: {562, 7489, 61933}; F1: {871070230939}
  (= 254731*3419569, smallest L1 falsifier, in (3^24, 3^26)). THE TWO "CORES" 1959572833924 AND
  653190945016 ARE 562's CLEAN DESCENDANTS (562*(3^20+1), 562*(3^19+1)) — census correction banked.
  ALL non-quiet cores have EMPTY collision sets (Col = {}: no colliding j survives) and every
  collision product in 97,505 two-shift pairs contains 0 powers of 2 — COLLISION CONTRIBUTION: EMPTY.
- first2(X) := position of first ternary digit 2. v2 = 2-adic valuation, v3 = 3-adic.

## 2. BANKED THEOREMS (proved, machine-verified — build on these, do not re-prove)
- THEOREM 1 (r=2 rung, PROVED unconditional): 16u^3 = 7 or 2 mod 9 => 4^(3m+2) always has a 2.
- THEOREM ODD-2 (PROVED): 2^(2u+1) mod 9 in {2,5,8} — odd powers of 2 die in first two digits.
- THEOREM PP (PROVED, modulo GT + collisions): falsifier forests DISJOINT from powers of 2:
  3^j+1 = 2^e iff j in {0,1} (Catalan); clean members need j >= span+2 >= 5; every known non-quiet
  core carries an odd prime; remaining small-j products = COLLISIONS (finite, machine-enumerable).
- THEOREM A (K-wave KA-01, PROVED with CORRECTED constant): children of r in S1_t share parent's
  4u^3 mod 3^(t+1) (all-or-nothing); digit_{t+1}(4(r + j*3^t)^3) = (D + 4*r^2*j) mod 3 with
  4r^2 = 1 mod 3 (3-!r), so EXACTLY ONE of the 3 children dies (digit 2) at every node, forever;
  KILLED child j*(r) = 2 - D mod 3 where D = d_{t+1}(4r^3) [NOTE: the old banked form
  j* = -D*(4r^2)^(-1) picked the FERTILE digit-0 child — corrected by KA-01, 0/1,572,862 matches
  for old form, 1,572,862/1,572,862 for the corrected form]. Tree = {0,1}^infinity, both F0 and F1.
- THRESHOLD LAW (KA-02/06/07, PROVED): four copies at offsets 0, j+1, 2j+1, 3j, consecutive gaps
  j+1, j, j-1 DECREASING; clean (quiet, carry-free) iff j-1 >= top position of block = span-1,
  i.e. j >= span (equivalently j >= s+1 where s = top = span-1; briefs' "span+2" convention:
  j >= top+2). For 3-free cores: T = M+1 exactly (M = span of cube); at j = T-1 exactly one 2
  at column 3(T-1). Depth chains: M_k = 4^k(M+1)-1.
- THEOREM B/C (A-02): window bounds are DEAD — parents with arbitrary delayed death exist
  (v_p = 7*3^(p-1)+1 dies at column exactly 2p, p<=30 hand-proved).
- THEOREM D (A-02): all-ones prefix 2-intolerance: 4r_t^3 = r_t + 3^t + (r_t-1)3^(2t).
- Shift-product mechanism: (3^j+1)*c gives n with n^3 = four digit-disjoint copies of c^3
  (blocks at 0, j+1, 2j+1, 3j) — THE "11"-TILING = BOSS's Bridge B division tiles.
- 4^m quiet iff m in {0,1,4}, machine-verified m <= 30. Ladder kills: 4^3 = 2101_3,
  4^12 = 1011120101000101_3, 4^13 = 11200021111001111_3 (all contain 2).
- u* = 3-adic log(4)/3; u* mod 3^20 = 235352482; exp_3(3u*) = 4 mod 3^60; digits 1,2,1,0,2,2,...
- ustar3adic.py in OPERATION-114-BREACH/TOOLS/ computes u* mod 3^N (certified).
- CENSUS: F1 to 3^27: 1217 members, all quiet except 871070230939-family; F0 non-quiet cores at
  3^26 as above; L1/L0r violations at 10^7: ZERO (census was blind to the deep falsifiers).

## 3. THE REDUCTION (proved logic — the whole theorem hangs on three items)
Strong induction on K, minimal counterexample K0 >= 5, K0 = 3m+r:
- r=2: DEAD (Theorem 1).
- r=1: needs L1-POWER: 4^(3m+1) = 4*(4^m)^3 quiet => 4^m quiet.
- r=0: needs L0r-POWER: 4^(3m) = (4^m)^3 quiet => 4^m quiet.
- m < K0 => by induction m in {0,1,4} => K0 in {1,4,13} u {0,3,12} — killed by ladder checks.
L1-POWER + L0r-POWER follow from: (i) GT: every non-quiet F1/F0 member factors as
3^a * c * prod(3^{j_i}+1), c a non-quiet core, gaps explicit; (ii) NO POWER OF 2 IS A NON-QUIET
F1/F0 PRIMITIVE (the heart — direct attack: carry-window machine vs the rigid digit cycles of
powers of 4: d_p(4^v) is periodic in v with period dividing 3^(p) — LTE: v3(4^n - 1) = 1 + v3(n));
(iii) collision enumeration (small-j products, finite, machine).
Falsifier anatomy: 871070230939 = 10002021101101022112201011_3 (26 trits), 4n^3 quiet, n not
quiet, first2(n) = 5, factors 254731*3419569 (both odd primes); its clean family j >= 78 verified.
562*(3^19+1) = 653190945016: n^3 quiet, n not quiet, v2 = 3. Falsifiers from core c first
appear at size ~9c^4 (why censuses were blind).

## 4. THE WINDOW MACHINE (A-18 para 5 — the direct-attack engine)
n with first 2 at p: n = n0 + 3^p*w, n0 = n mod 3^p fully quiet, w = 2 mod 3 (3-free unit case
after stripping 3^t: n0 = 1 mod 3). Then:
  4n^3 = 4n0^3 + (4 n0^2 w) 3^(p+1) + (4 n0 w^2) 3^(2p+1) + 4 w^3 3^(3p).
Seed: 4n0^2w = 4*1*2 = 2 mod 3 — FORCED +2 at column p+1:
  d_{p+1}(4n^3) = (a_{p+1} + 2 + c_p) mod 3, a = digits of 4n0^3, c_p in {0,1}.
Quiet at p+1 forces (a_{p+1}, c_p) in {(1,0),(0,1),(2,0),(1,1)} and ALWAYS injects carry
c_{p+1} = 1 into p+2. Absorption = the finite carry-tree at columns p+1, p+2, p+3 (term3 enters
at 2p+1, term4 at 3p; for p >= 2 columns p+2..2p are pure a-digits + running carry).
Survivor structure: mod 9: u = 2,5,8 die (4u^3 = 5 = 12_3); mod 27 survivors {1,10,19} u {4,13,22}.

## 5. WEAPONS (python3 = THE verifier; /home/z/.venv/bin/python3; sympy 1.14; NO Wolfram)
- d_p(4^K) = pow(4, K, 3**(p+1)) // 3**p % 3   (O(p^2 log K), works K in millions)
- digits of X: while X: t.append(X % 3); X //= 3 (little-endian)
- quiet(X): all(d <= 1 for d in ternary(X))
- first2(X), span = length of ternary expansion
- cycle law: pow(4, v + 3**(t-1), 3**t) == pow(4, v, 3**t) for all v (verify per t)
- EVERY load-bearing computational claim: verify TWICE (second method or independent re-derivation),
  state exact counts checked. Big-int is exact. No floating point in proofs.
- Long jobs: write script to your work dir, run with nohup or direct; timeout discipline 10 min
  per command — chunk longer censuses.

## 6. REPORT CONTRACT (every seat, EXACTLY these 7 sections)
Write /home/z/breach-reports/<SEAT-ID>.md:
1. THE THEOREM (formal statement, every hypothesis named)
2. STATUS: BANKED (proved+verified) | MINOR (routine gap) | SOCKET (real obstruction) | DEAD
3. FULL DERIVATION (every step; no gaps over "it follows")
4. MACHINE VERIFICATION (code path + receipts + exact counts + second method)
5. SELF-COUNTEREXAMPLE SEARCH (what you fired at your own theorem; what survived)
6. LEAN DEPENDENCIES (which banked statements this builds on; what a Lean port needs)
7. REMAINING OBSTACLE (precise, one paragraph max)
Work dir: /home/z/breach-reports/K-work/<SEAT-ID>/ (scripts + logs there).

## 7. LAWS
- 12 acceptance conditions bind (no HFTAIL; no disguised unrestricted power-of-4 assumption; no
  assumption linear hits survive correction; censuses are evidence; no finite-computation victory;
  no sorry/admit in anything called verified; etc.).
- Do not modify anything outside your work dir + report. Do NOT git push (Command pushes).
- Do not touch tokens or secrets. Time discipline: derive, verify, write, return.
- Banned: hedging, hope-language, reviving the dead ledger (C10-old, C11-old, C7-old, C12-old,
  B6-full-clean, R10-quadratic, R6, K28 artanh, Rajchman, CF-attack, Adamczewski-Bugeaud,
  fixed-width selectors, naive Furstenberg, bounded-delay windows (Theorem III killed them)).
