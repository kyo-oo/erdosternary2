# V07-A: (1) |4 M_d cap M_d| = F_{d+2}, d=4..14; (3) S17 n=2 mod 3 barrier at depth 16
def ustar_mod(prec):
    """u* = log(4)/3 mod 3^prec, valuation-aware ladder (DOSSIER sec1, re-derived)."""
    M = 3 ** (prec + 1)
    L4 = 0
    for k in range(1, prec + 6):
        v, k2 = 0, k
        while k2 % 3 == 0:
            k2 //= 3; v += 1
        L4 = (L4 + (1 if k % 2 == 1 else -1) * pow(3, k - v, M) * pow(k2, -1, M)) % M
    assert L4 % 3 == 0
    return (L4 // 3) % (3 ** prec)

fib = [0, 1, 1]
while len(fib) < 70:
    fib.append(fib[-1] + fib[-2])
F = lambda n: fib[n]  # F(1)=F(2)=1

u20 = ustar_mod(20)
print("[u*] mod 3^20 =", u20, "| match 235352482:", u20 == 235352482)

def E_set(k):
    E = {0}; p = 1
    for i in range(k):
        E = E | {e + p for e in E}; p *= 3
    return E

dmax = 14
u = ustar_mod(dmax + 1)
uinv = pow(u % 3 ** dmax, -1, 3 ** dmax)

print("\n[TASK 1] d | |4M_d^M_d| | F_{d+2} | fib_ok | E-route | M==u*^-1*E | census 2^d")
M = {0}; allok = True; m12 = None
for d in range(1, dmax + 1):
    p = 3 ** d
    M = {(3 * x) % p for x in M} | {(uinv + 3 * x) % p for x in M}
    assert len(M) == 2 ** d
    Ed = E_set(d)
    Mc = {(uinv % p) * e % p for e in Ed}
    same = (M == Mc)
    ovM = sum(1 for x in M if 4 * x % p in M)
    ovE = sum(1 for x in Ed if 4 * x % p in Ed)
    if d >= 4:
        ok = (ovM == F(d + 2)) and (ovM == ovE) and same
        allok &= ok
        print(d, ovM, F(d + 2), ovM == F(d + 2), ovE, same, len(M) == 2 ** d)
    if d == 12:
        m12 = sorted(M)[:8]
print("M_12 head:", m12, "| expected [0, 7, 21, 63, 97, 189, 265, 291]:",
      m12 == [0, 7, 21, 63, 97, 189, 265, 291])
print("TASK1 VERDICT:", "ALL MATCH F_{d+2}, d=4..14" if allok else "MISMATCH")

print("\n[TASK 3] barrier n = 2 mod 3: N_k = #{x in E_k : n*x mod 3^k in E_k}, k=1..16")
allok3 = True
for n in [2, 5, 8, 11]:
    assert n % 3 == 2
    Nk = []
    for k in range(1, 17):
        Ek = E_set(k); pk = 3 ** k
        Nk.append(sum(1 for x in Ek if n * x % pk in Ek))
    ok = all(v == 1 for v in Nk)
    allok3 &= ok
    print(f"n={n}: N_16={Nk[-1]}  all-1(k=1..16)={ok}  Nk={Nk}")
ctrl = True
for k in range(1, 17):
    Ek = E_set(k); pk = 3 ** k
    if sum(1 for x in Ek if 4 * x % pk in Ek) != F(k + 2):
        ctrl = False; break
print("control n=4 (n=1 mod 3): N_k = F_{k+2} for k=1..16:", ctrl, "| N_16 =", F(18))
print("TASK3 VERDICT:", "E cap E/n = {0} confirmed at depth 16 for n=2,5,8,11" if allok3 else "MISMATCH")
