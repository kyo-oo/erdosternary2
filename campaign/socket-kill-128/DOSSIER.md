# SOCKET-DOSSIER — verified numbers + compute recipes (Operation SK-128)

Every number below was re-derived from scratch THIS session (dual-engine: series-ladder
vs structure checks). Python: /home/z/.venv/bin/python3. THIS FILE IS THE COMPUTE SOURCE.

## 1. u* — the war's soul (re-verified to level 130)
u* = log(4)/3 = log(1+3)/3 in Z_3, computed by the exact valuation-aware ladder:
```python
PREC = 131; M = 3**PREC
def inv(a, m): return pow(a, -1, m)
def term3(k, sign):           # sign*3^k/k with 3s factored out of k
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    return sign * pow(3, k-v, M) * inv(k2, M) % M
L4 = 0; k = 1                 # log(1+3) = sum (-1)^(k+1) 3^k / k
while k < PREC + 5:
    L4 = (L4 + term3(k, 1 if k%2==1 else -1)) % M; k += 1
ustar = L4 // 3               # EXACT division: log(4) = 3*unit
```
- digits[0..59] = 121022010212101121000120012010002120112102000111102110102201 (base 3)
- u* = 1 mod 3, = 7 mod 9, = 664 mod 2187 (ladder 7, 16, 178, 664 — matches V14 §0)
- 3u* = 2*log(-2) EXACT mod 3^131 (log(-2) = log(1-3); both series re-run)
- exp(3u*) = 4 mod 3^40 (verified: carry the 3^(k-v3(k!)) factor in exp terms)
- u* mod 3^20 = 235352482 (handy constant; verified 3× this session + M03/M04/M05/M07/M08/M13/M14/M16)

## 2. The socket M_inf (re-verified)
- IFS: M_inf = 3*M_inf ⊔ (u*^-1 + 3*M_inf); census |M_d| = 2^d exact for d = 1..12.
  M_12 (residues mod 3^12) starts [0, 7, 21, 63, 97, 189, 265, 291, ...].
- M_inf ∩ Z ∩ [1, 3*10^5] = EMPTY (level-40 sieve, this session).
- Banked evidence (Op-128): M_inf ∩ Z ∩ [0, 10^11] = {0}; extinction at levels
  49/59/62; champions m_w ~ c*(3/2)^w computed to w = 61.
- Champion table (first j reaching level w), this session's independent run:
  w=20: 2037, 21: 6111, 22: 4111, 23: 12333, 24: 36999, 25: 10363, 26: 31089,
  27: 5215, 28: 15645, 29: 46935, 30: 140805. NOTE non-monotone (27 dips to 5215) —
  champion growth is (3/2)^w TREND, not a law per level.
- Clean(j) test (level LEVEL): digits of (j*ustar mod 3^LEVEL) all in {0,1}.
- u*^-1 mod 3^20 for IFS work: pow(ustar % 3**20, -1, 3**20).

## 3. Banked identities the attack must ride (receipted, do not re-derive)
- shadow_iff_ustar_stream_clean (I29-T9): EternallyShadowed m ⟺ cantor-clean stream of
  the all-order exp; 4^m = 4^c * exp_3(3^(k+1) * j * u*) at ALL orders; spine = carry-free
  read of j*V_c (V_c = 4^c * u*); break row s* = 2k+2+2*v_3(j).
- Kill rule: survive level w ⟺ digit_w(j) + digit_w(u* * (j mod 3^w)) =/= 2 mod 3.
- Class kernel: 2059/2187 classes mod 3^7 dead rows 1-7; 128 survivors; K_J dead row 6.
- Two pins {58,43} mod 243; parity staircase f(s) = 3s+2+(s mod 2).
- Six exclusions (SLOT-1 riders m ∈ {±1,±5,±7}): 201/201 σ ≤ 200 dual-engine;
  window law (m^2-4)/8 σ-independent.
- MahlerSharp banked: integer linear forms in log(-2) + growth control ⟹ u* ∉ Q.
- gamma_w: uniform thirds (349404/349744/349428 at w=20), UNBOUNDED memory
  (no factorization M_w → M_{w−s}, w = 6..18).
- 3^997 ghost-ray walls; depth-1000 pins; E ∩ E^-1 = {1} (3-line, banked).

## 4. The two-theorem attack (from V14-SOCKET-PLAN.md — the starting line)
- THEOREM A (Tier-1 mechanics ~150-230 lines): stabilized decimation automaton —
  Φ_w level-local s-independent exp window; head contact digit_1(4^m) = digit_0(m*u*);
  step law digit_3(4^(r+t*3^(w-1))) w = (digit_3(4^r) w + t) % 3. Proof steps drafted
  in V14 §1 (A.0 coherence via lteCoeff_step_mod; A.1 LTE rung + binomial; A.2 head).
- THEOREM B (THE socket, no skeleton): M_inf = 3*M_inf ⊔ (u*^-1 + 3*M_inf), u*^-1 ∉ Q
  ⟹ no nonzero integer in M_inf. Shape: Mahler determinant port — the 2^w multi-level
  grid; divisibility 3^(cW) | Delta vs Hadamard |Delta| < 3^(cW) forces Delta = 0;
  contradiction with unbounded memory / irrationality. THE K-WAVE BUILDS THIS.

## 5. ERRATA + CONVENTIONS (V08's final sweep — read before citing)
- CHAMPION CONVENTION: two readings exist — B_w = min{j : D(j) = w} (exact-death; K24's
  m51..m60 column) vs m_w = min{j : D(j) ≥ w} (the ≥-champion; = 1,515,312,610 for w = 51..57).
  They differ exactly at w = 51..56, coincide at 57. Cite the reading you use.
- Extinction ladder (corrected from banked 49/59/62): D_max = 48/50/58/61/71 at
  10^8..10^12; witness B_71 = 490,246,152,316 (3-free fresh). M_∞ ∩ Z ∩ [0,10^12] = {0}.
- γ₂₀ thirds (M04 convention, t = 0,1,2): 349428/349744/349404 (DOSSIER line above had
  two transposed).
- M06's "max depth 30@10^6" → 31 @ j = 422415.
- Class-exponent census range: a_cens ∈ [2.707, 2.711] (q = 31 gives 2.707; L05 fix).

## 6. Field discipline (grave 12)
Every lemma must declare its field: Z_3 (the war), Q (banked irrationality), R (real
face — log_3 4 irrational, Mahler), Z_2 (the twin face). Cross-field transfer needs a
lemma. u* is 3-adic; E is 3-adic; M_inf is 3-adic; j is an ordinary integer.
