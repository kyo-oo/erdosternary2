# KD-03 Task 1: Bridge A formalized + master decomposition -> Theorems I & II
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from kd03_lib import *

log = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "kd03_p1.log"), "w")
def P(*a):
    s = " ".join(str(x) for x in a)
    print(s); log.write(s + "\n"); log.flush()

U = ustar(60)          # u* mod 3^60
# --- receipt 0: u* identity, two methods + banked constants -------------------
P("== R0: u* certification ==")
P("u* mod 3^20 =", U % 3**20, "(banked: 235352482)", "MATCH" if U % 3**20 == 235352482 else "FAIL")
P("u* digits (first 12):", digits3(U)[:12], "(banked: [1,2,1,0,2,2,0,1,0,2,1,2])")
assert digits3(U)[:12] == [1,2,1,0,2,2,0,1,0,2,1,2]
P("exp3(3*u*) mod 3^60 == 4 mod 3^60:", exp3(3*U % 3**60, 60) == 4 % 3**60,
  " (second method: exp3 route)")
assert exp3(3*U % 3**60, 60) == 4 % 3**60
P("u* mod 3 =", U % 3, "; mod 9 =", U % 9, "(banked: 1; 7)")
assert U % 3 == 1 and U % 9 == 7

# --- R1: pow4_mod_window_class (Bridge A leg 1) -------------------------------
P("== R1: pow4_mod_window_class: 4^m mod 3^(L+1) == 4^(m mod 3^L) mod 3^(L+1) ==")
cnt = 0
for L in range(0, 13):
    M = 3**(L+1)
    for m in range(0, 251):
        assert pow(4, m, M) == pow(4, m % 3**L, M)
        cnt += 1
P("checked", cnt, "pairs (L=0..12, m=0..250): all equal. PASS")
# second method: order of 4 mod 3^(L+1) is exactly 3^L
P("-- second method: ord(4) mod 3^(L+1) == 3^L --")
for L in range(0, 13):
    M1, M2 = 3**(L+1), 3**(L+2)
    assert pow(4, 3**L, M1) == 1 % M1
    assert pow(4, 3**L, M2) != 1 % M2      # exact order
P("ord(4) mod 3^(L+1) = 3^L exactly, L=0..12 (13/13). PASS  [=> 4^m = 4^(r+3^L q) = 4^r (4^(3^L))^q]")

# --- R2: copied window (realizability 4^r < 3^(L+1)) ---------------------------
P("== R2: copied window: rows 0..L of 4^m == full expansion of 4^r, r = m mod 3^L, when 4^r < 3^(L+1) ==")
cnt = 0; ex = []
for L in range(1, 11):
    M = 3**(L+1)
    for r in range(0, min(3**L, 400)):
        if 4**r < M:
            for k in range(0, 5):
                m = r + k * 3**L
                if m > 300: break
                X = pow(4, m, M)     # rows 0..L of 4^m
                assert X == 4**r     # the roof IS the whole small power
                cnt += 1
                if len(ex) < 3 and k > 0: ex.append((m, L, r))
P("checked", cnt, "(m,L) pairs: 4^m mod 3^(L+1) == 4^r exactly (the full number). PASS; e.g.",
  ex)

# --- R3: master decomposition  4^m = 4^a + 3^(s+1) T,  T = 4^a Q_s(j) ---------
P("== R3: master decomposition T = 4^a * Q_s(j) (integer-exact) + digit block split ==")
cnt = nch = 0
for m in range(5, 301):
    for (a, s, j) in charts(m):
        X = 4**m
        T = (X - 4**a) // 3**(s+1)
        assert (X - 4**a) % 3**(s+1) == 0
        assert T == 4**a * Q(s, j)                       # Navigation quotient identity
        # digit split: rows 0..s = digits of 4^a ; rows s+1+i = digits of T
        for p in range(0, s+1):
            assert dg(X, p) == dg(4**a, p)
        for i in range(0, s+3):
            assert dg(X, s+1+i) == dg(T, i)
        cnt += 1; nch += 1
P("checked", cnt, "legal charts (m=5..300): T = 4^a Q_s(j) exact; d_p(4^m)=d_p(4^a) (p<=s);",
  "d_(s+1+i)(4^m)=d_i(T). PASS")
# second method for T: exp3-series route
P("-- second method (exp3 route) on all charts of m in {7, 11, 13, 22, 40, 121, 257}: --")
c2 = 0
for m in [7, 11, 13, 22, 40, 121, 257, 296]:
    for (a, s, j) in charts(m):
        prec = 2*s + 22
        Mp = 3**prec
        V = (j % Mp) * U % Mp                    # j*u* (unit)
        E = Ehat(V, s+1, prec)                    # E_s(j) = sum_k (3^(s+1)V)^k/(k+1)!
        T3 = pow(4, a, Mp) * V % Mp * E % Mp
        T = (4**m - 4**a) // 3**(s+1)
        assert T % Mp == T3, (m, a, s, j)
        c2 += 1
P("T == 4^a * j*u* * E_s(j) via exp3 series:", c2, "charts. PASS")

# --- R4: Theorems I & II re-derived from Bridge A + master decomposition -------
P("== R4: THEOREM I (spine) + THEOREM II (boundary) reconstruction ==")
cnt = nI = nII = 0
esc = []
for m in range(2, 301):
    for (a, s, j) in charts(m):
        prec = s + 24
        Mp = 3**prec
        Lin = pow(4, a, Mp) * (j % Mp) % Mp * U % Mp      # 4^a j u* mod 3^prec
        L = lambda i: dg(Lin, i)
        X = 4**m
        okI = all(dg(X, s+1+i) == L(i) for i in range(0, s+1))
        okII = dg(X, 2*s+2) == (L(s+1) + 2) % 3
        assert okI and okII, (m, a, s, j)
        nI += s+1; nII += 1; cnt += 1
        if L(s+1) == 0:
            esc.append((m, a, s, j, 2*s+2))
P("THEOREM I: d_(s+1+i)(4^m) = L_i (0<=i<=s):", nI, "digit checks over", cnt, "charts. PASS")
P("THEOREM II: d_(2s+2)(4^m) = (L_(s+1)+2) mod 3:", nII, "charts. PASS")
P("   ESCAPE rows (L_(s+1)=0 -> physical 2 at row 2s+2), first few:", esc[:6], "count:", len(esc))
# the SHARED-CONTEXT live witness
a, s, j = 2, 2, 1
Lin = pow(4, a, 3**8) * j % 3**8 * (U % 3**8) % 3**8
P("witness K=11 (a=2,s=2,j=1): L_3 =", dg(Lin, 3), "-> physical row 6 of 4^11 =",
  dg(4**11, 6), "(banked: 0 -> 2, ESCAPE)")
assert dg(Lin, 3) == 0 and dg(4**11, 6) == 2

# --- R5: window-class equality -------------------------------------------------
P("== R5: window-class equality: window(4^m) = window(4^r), r = m mod 3^(2s+2); class data (a,s,j mod 3^(s+2)) ==")
cnt = 0
for m in range(5, 201):
    for (a, s, j) in charts(m):
        L2 = 2*s + 2
        r = m % 3**L2
        j2 = j % 3**(s+2)
        assert r == a + 3**s * j2 and r < 3**L2          # class representative carries same chart
        assert chart_legal(r, s) == (a, j2)              # (a,s) chart of r too, same anchor
        X, Y = 4**m, 4**r
        for p in range(0, L2+1):
            assert dg(X, p) == dg(Y, p)                  # whole roof equal (cycle law)
        # and the window formula depends only on j mod 3^(s+2):
        prec = s + 24
        Mp = 3**prec
        T1 = (X - 4**a) // 3**(s+1)
        T2 = (4**(a + 3**s * j2) - 4**a) // 3**(s+1)
        assert T1 % 3**(s+2) == T2 % 3**(s+2)
        cnt += 1
P("checked", cnt, "charts (m=5..200): rows 0..2s+2 of 4^m == rows of 4^r with r = m mod 3^(2s+2)",
  "< 3^(2s+2); T(a,s,j) == T(a,s, j mod 3^(s+2)) mod 3^(s+2). PASS")

# --- R6: boundary +2 constant (algebraic form) ---------------------------------
P("== R6: E-term boundary: T == 4^a V + 3^(s+1)*(4^a V^2 /2) mod 3^(s+2), V = j u* ==")
cnt = 0
for m in range(5, 301):
    for (a, s, j) in charts(m):
        prec = s + 24
        Mp = 3**prec
        V = (j % Mp) * U % Mp
        T = (4**m - 4**a) // 3**(s+1)
        c = pow(4, a, 3**(s+2)) * (V*V % 3**(s+2)) % 3**(s+2) * pow(2, -1, 3**(s+2)) % 3**(s+2)
        assert (pow(4, a, Mp) * V + pow(3, s+1, Mp) * c) % 3**(s+2) == T % 3**(s+2)
        assert c % 3 == 2     # the correction digit is exactly 2 (units: 4^a=j^2=u*^2=1, 2^-1=2 mod 3)
        cnt += 1
P("checked", cnt, "charts: T == Lin + 3^(s+1)*(unit 2) mod 3^(s+2); correction digit == 2 always. PASS")
P("ALL PART-1 CHECKS PASS")
log.close()
