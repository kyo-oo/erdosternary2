# Task 1: 4^e = R(m,n) search. R(m,n) = (3^(mn)-1)/(3^m-1)
def quiet(x):
    while x:
        if x % 3 == 2:
            return False
        x //= 3
    return True

def R(m, n):
    return (3**(m*n) - 1) // (3**m - 1)

sols = []
checked = 0
for m in range(1, 13):
    for n in range(2, 41):
        v = R(m, n)
        e = v.bit_length()  # 4^e ~ 2^(2e); need v < 4^(e+1)
        for ee in range(max(1, (v.bit_length() - 1) // 2 - 1), (v.bit_length() // 2) + 2):
            checked += 1
            if 4**ee == v:
                sols.append((ee, m, n))
print("checked", checked)
print("solutions", sols)
# print table of e vs R values for reference
with open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/C02/t1_repunits.txt", "w") as f:
    f.write("solutions (e,m,n) with 4^e=R(m,n), m<13, n in 2..40: %r\n" % (sols,))
    for m in range(1, 7):
        for n in range(2, 9):
            f.write("m=%d n=%d R=%d\n" % (m, n, R(m, n)))
print(open("/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-7/C02/t1_repunits.txt").read().count("\n"), "lines written")
