# I-00 item E, refinement: threshold law "quiet(4^eps (c(3^j+1))^3) <=> j >= span(4^eps c^3)+1" over all 3-free c with
# quiet face, c < 3^10, split by whether c itself is quiet (the corpus's "non-quiet cores" are the falsifiers).
def digits_lsb(x):
    out = []
    while x:
        x, r = divmod(x, 3)
        out.append(r)
    return out
def quiet(x):
    while x:
        x, r = divmod(x, 3)
        if r == 2:
            return False
    return True
def supp2(x):
    return [i for i, d in enumerate(digits_lsb(x)) if d == 2]
def span(x):
    return len(digits_lsb(x))
tot = {True: 0, False: 0}; badq = {True: [], False: []}; badM = {True: [], False: []}
for eps in (0, 1):
    for c in range(1, 3**10):
        if c % 3 == 0:
            continue
        q = 4**eps * c**3
        if not quiet(q):
            continue
        cq = quiet(c)
        tot[cq] += 1
        M = span(q)
        for j in range(1, M + 3):
            face = 4**eps * (c * (3**j + 1))**3
            if quiet(face) != (j >= M + 1):
                badq[cq].append((eps, c, j, quiet(face)))
            if j == M and supp2(face) != [3 * M]:
                badM[cq].append((eps, c, j, supp2(face)))
for cq in (False, True):
    print("c %s: cores tested %d ; 'quiet <=> j>=M+1' violations %d ; 'single 2 at 3M when j=M' violations %d"
          % ("NON-quiet (falsifier-type)" if not cq else "quiet          ", tot[cq], len(badq[cq]), len(badM[cq])))
    if badq[cq]:
        print("      quiet-violations (eps, c, j, face_quiet):", badq[cq][:12])
    if badM[cq]:
        print("      j=M violations:", badM[cq][:6])
