# I08 sanity check of the premise of attribution 4 (F02 T3 counts): #{Y mod 3^n : Y and 4Y quiet in columns 0..n-1} = F(n+2)
def quiet(x, n): return all((x // 3 ** p) % 3 != 2 for p in range(n))
F = [0, 1]
while len(F) < 16: F.append(F[-1] + F[-2])
out = []
for n in range(1, 13):
    M = 3 ** n
    cnt = sum(1 for y in range(M) if quiet(y, n) and quiet((4 * y) % M, n))
    out.append((n, cnt, F[n + 2]))
print(out)
print("all equal to F(n+2):", all(c == f for _, c, f in out))
