import importlib.util
SEAT = "/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d"
spec = importlib.util.spec_from_file_location("ai", SEAT + "/scripts/audit_intelligence.py")
ai = importlib.util.module_from_spec(spec); spec.loader.exec_module(ai)
for N in range(11, 16):
    lim = (4 ** (3 ** (N - 1)) - 1) // 3 ** N      # c_{N-1} = u* mod 3^N
    ref = ai.ustar_mod(N)
    diff = (lim - ref) % 3 ** N
    e = 0
    while diff % 3 == 0 and diff: diff //= 3; e += 1
    print(f"N={N}: limit mod 3^N = {lim % 3**N}, ustar_mod = {ref}, agree: {lim % 3**N == ref}, v3(diff) = {e if diff else '>=' + str(N)}")
