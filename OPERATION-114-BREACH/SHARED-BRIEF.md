# OPERATION 114 SHARED BRIEF (v3, updated after the falsifier discoveries — read with A-18-AMENDMENT-1.md)
TARGET: forall K>=5, exists p: d_p(4^K)=2. HFTAIL BYPASSED. Quiet := all ternary digits <= 1.
CONVENTIONS (verified): u* = 3-adic log(4)/3, exp_3(3u*)=4 certified 3^60; digits 1,2,1,0,2,2,...
L_i(n) = i-th 3-adic digit of n*u*. K = a + 3^s j (3∤j, s>=1, 4^a<3^(s+1)).
THEOREMS (all machine-verified): I: d_{s+1+i}(4^K)=L_i(j 4^a), i<=s. II: d_{2(s+v)+2}=(L_{s+2v+1}+2)%3,
seed c_0=2 identically (A-11), trap door (free 2) iff L_{s+2v+1}=0. III: arbitrary delay real —
witness K=398808318. IV (socket) ⟺ C11b. THEOREM 1 (A-18 §2): 16u³ never quiet (mod 9) —
K ≡ 2 mod 3 DEAD unconditionally.
CRITICAL UPDATE (Wave 1 continuation): L1-general FALSE (falsifier 871070230939, 4n³ quiet, n not
quiet, between 3^24 and 3^26); L0r-general FALSE (562·(3^19+1), v₂=3; all v₂-repairs dead).
THE ARCHITECTURE IS NOW THE POWER DESCENT (A-18-AMENDMENT-1.md): Theorem 1 + L1-POWER (4^{3m+1}
quiet ⟹ 4^m quiet) + L0r-POWER (4^{3m} quiet ⟹ 4^m quiet) + finite checks = THEOREM, by strong
induction on K. Both POWER rungs reduce (Theorem PP: Catalan kills 3^j+1 = 2^e except j∈{0,1},
violating gap conditions; every falsifier core carries an odd prime; Theorem ODD-2: 2^odd ≡
{2,5,8} mod 9 all contain a 2) to: GT (doubling law: every survivor path with a 2 is a doubled
copy of a shorter survivor path) + NO POWER OF 2 IS A NON-QUIET F0/F1 PRIMITIVE (the window
machine vs the rigid digit cycles of powers of 4, period 3^{t−1}).
BANKED TOOLS/FACTS: ustar3adic.py (TOOLS/); |S_t| = 3·2^(t−2) law (branching: exactly 1-of-3
dies per node forever, digit_{t+1}(4(r+j3^t)³) = (D + 4r²j) mod 3, 4r² ≡ 1 mod 3); F1 census to
3^27: 1217 members, all quiet except the falsifier family (cores: ALL-ONES ∪ ONE-PLUS ∪
{4,13,28,40,82,121,244}·(3^j+1) semigroup, threshold law j ≥ span+2 exact); F0 non-quiet cores
{562, 7489, 61933, 1959572833924, 653190945016} at 3^26; shift-product (3^j+1)³ = 3^{3j} +
3^{2j+1} + 3^{j+1} + 1 (four carry-free copies); 4^m quiet ⟺ m ∈ {0,1,4} verified m ≤ 30;
4³ = 2101₃, 4¹² = 1011120101000101₃, 4¹³ = 11200021111001111₃ (ladder kills, banked).
OUTPUT CONTRACT: report to /home/z/breach-reports/<ID>.md: THE THEOREM / STATUS (BANKED|MINOR|
SOCKET|DEAD) / FULL DERIVATION / MACHINE VERIFICATION / SELF-COUNTEREXAMPLE / LEAN DEPS /
REMAINING OBSTACLE. Reports are committed AND pushed to GitHub immediately (persistence law).
12 ACCEPTANCE CONDITIONS: see the directive — the binding ones for current work: censuses are
EVIDENCE not proof; falsifiers are top-priority results (they save the operation from false
lemmas); "guaranteed" needs rigor first.
PERSISTENCE LAW: sandbox is volatile — local state has been wiped twice this operation. Every
artifact is committed AND PUSHED to GitHub immediately. Local-only = lost.

## SYNTHESIS NOTE (Berserker, after reading BOSS's ASTRA_HFTAIL_BYPASS_PLAN.md)
BOSS's BRIDGE B (division machine: X quiet, 4|X ⟹ X/4 quiet IFF every maximal 1-run of X's ternary
has EVEN length; quiet division tiles by 0 and 11; least shadow m ≥ 6 with even runs descends to
m−1) is THE SAME STRUCTURE as our GT doubling law (shift-product copies = "11" tiles). BRIDGE A
(copied window: r = m mod 3^L, 4^r < 3^{L+1}, window-class equality) is the same representative
r — BOSS flags it needs a genuinely different transfer (Π/Navigation) — that transfer is our
carry-window machine. UNIFIED NEXT MOVE: minimal counterexample 4^m (m ≥ 6) quiet must have (i) an
ODD maximal 1-run (else Bridge B descends), AND (ii) survive the carry-window machine (our
Theorem PP + falsifier-forest exclusion — 4^m never enters the forests). The kill = prove the
intersection [power-of-4 digit cycles, period 3^{t−1}] ∩ [quiet] ∩ [odd-run-forced] = ∅. Even-run
census for K ≤ 40 + the tiling-vs-cycle rigidity analysis is the immediate next seat.
