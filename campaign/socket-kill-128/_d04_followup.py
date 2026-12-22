import time
t0 = time.time()
def log(*a):
    print(" ".join(map(str, a)), flush=True)

PREC = 50
M3 = 3**PREC
def inv(a, m): return pow(a, -1, m)
L4 = 0
for k in range(1, PREC + 6):
    v = 0; k2 = k
    while k2 % 3 == 0: k2 //= 3; v += 1
    L4 = (L4 + (1 if k % 2 == 1 else -1) * pow(3, k - v, M3) * inv(k2, M3)) % M3
ustar = L4 // 3
assert ustar % 3**20 == 235352482

def depth3(n, cap=50):
    x = (n*ustar) % M3; w = 0
    while w < cap and x % 3 <= 1:
        x //= 3; w += 1
    return w

# --- (1) champion convention check: smallest n with d3 EXACTLY w ---
N = 10**6
d3 = [0]*(N+1)
for n in range(1, N+1):
    x = (n*ustar) % M3; w = 0
    while w < 40 and x % 3 <= 1:
        x //= 3; w += 1
    d3[n] = w
champ_eq = []
for w in range(20, 32):
    champ_eq.append(next((i for i in range(1, N+1) if d3[i] == w), None))
log("champions, smallest n with d3 EXACTLY w, w=20..31:", champ_eq)
log("K30/DOSSIER claim: [2037, 6111, 4111, 12333, 36999, 10363, 31089, 5215, 15645, 46935, 140805, 422415]")
champ_ge = []
for w in range(20, 32):
    champ_ge.append(next(i for i in range(1, N+1) if d3[i] >= w))
log("champions, smallest n with d3 >= w:      ", champ_ge)

# --- (2) strip-3 law: exact relation ---
def census(n, d):
    cur = {0: 1}
    for _ in range(d):
        nxt = {}
        for c, w in cur.items():
            for x in (0, 1):
                t = n*x + c
                if t % 3 <= 1:
                    nxt[t//3] = nxt.get(t//3, 0) + w
        cur = nxt
    return sum(cur.values())
log("\nSTRIP-3 probe (S17 claims N_k(3m) = N_k(m)):")
for (m3m, m, k) in ((12, 4, 8), (21, 7, 8), (48, 16, 10), (12, 4, 12), (30, 10, 10)):
    log(f"  N_{k}({m3m})={census(m3m,k)}  N_{k}({m})={census(m,k)}  2*N_(k-1)({m})={2*census(m,k-1)}  N_(k-1)({m})={census(m,k-1)}")
log("set-version S_(3m)=S_m still true (digit shift); only the finite census formula is misstated.")

# --- (3) true growth rates: deep census slopes ---
log("\nRHO (asymptotic growth) via deep census depth 90, slope over k=70..90:")
rho_claim = {4:1.6180, 7:1.6180, 10:1.6180, 13:1.4656, 16:1.3247, 19:1.4656, 22:1.3247,
            25:1.4656, 28:1.6180, 31:1.4971, 34:1.3247, 37:1.4656, 40:1.3803, 43:1.0076,
            46:1.1129, 49:1.0076, 73:1.6180, 82:1.6180, 85:1.4656, 91:1.4656}
for n in sorted(rho_claim):
    a = census(n, 70); b = census(n, 90)
    rho = (b/a)**(1/20)
    log(f"  n={n}: rho_hat={rho:.4f}  (S17 claim {rho_claim[n]})")

# --- (4) integer-witness spot checks (S17 sec.3) ---
def clean_int(x):
    while x:
        if x % 3 > 1: return False
        x //= 3
    return True
log("\nINTEGER WITNESS spot-checks (x clean AND n*x clean as integers):")
for (n, x) in ((4,1),(7,4),(19,13),(25,13),(55,40),(79,40),(58,118),(28,4)):
    log(f"  n={n}, x={x}: clean(x)={clean_int(x)}, clean(n*x)={clean_int(n*x)}, n*x={n*x}")

# --- (5) mini-socket 16 brute (S17 theorem candidate: no nonzero integer pair) ---
log("\nMINI-SOCKET 16 brute <= 3^13:")
m = 3**13
def clean_res(x, d):
    for _ in range(d):
        if x % 3 > 1: return False
        x //= 3
    return True
hits = [j for j in range(1, m) if clean_res(j, 13) and clean_res(16*j % m, 13)]
log("  nonzero j mod 3^13 with j, 16j both clean:", hits[:10], "count =", len(hits))

log("\nTIME: %.1f s" % (time.time() - t0))
