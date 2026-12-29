#!/usr/bin/env python3
"""One-off patcher for quiet_tree.lean: collapse duplicate omega lines, rewrite the backward block of
surv_mem, fix the orientation in quiet_classes_count."""
import sys

p = sys.argv[1]
L = open(p).read().split("\n")


def strip_eq(text, start=0):
    for i in range(start, len(L)):
        if L[i].strip() == text:
            return i
    raise SystemExit("not found (exact): " + text)


def contains(text, start=0):
    for i in range(start, len(L)):
        if text in L[i]:
            return i
    raise SystemExit("not found (substring): " + text)


# 1) collapse duplicate consecutive 'omega' lines with equal indentation
out = []
for ln in L:
    if (
        ln.strip() == "omega"
        and out
        and out[-1].strip() == "omega"
        and (len(out[-1]) - len(out[-1].lstrip())) == (len(ln) - len(ln.lstrip()))
    ):
        continue
    out.append(ln)
L = out

# 2) rewrite the backward block of surv_mem
a = strip_eq("· rintro ⟨hx, hq⟩")
b = contains("theorem surv_length")
new_block = """    · rintro ⟨hx, hq⟩
      rw [hpow] at hx
      have hsplit : 3 ^ n * (x / 3 ^ n) + x % 3 ^ n = x := Nat.div_add_mod x (3 ^ n)
      have hrlt : x % 3 ^ n < 3 ^ n := Nat.mod_lt x (three_pow_pos n)
      have htl : x / 3 ^ n < 3 := by
        rcases Nat.lt_or_ge (x / 3 ^ n) 3 with h | h
        · exact h
        · exfalso
          have hle : 3 ^ n * 3 ≤ 3 ^ n * (x / 3 ^ n) := Nat.mul_le_mul_left _ h
          omega
      have hlift : x = lift n (x % 3 ^ n) (x / 3 ^ n) := by
        dsimp [lift]
        have hsplit' : x / 3 ^ n * 3 ^ n + x % 3 ^ n = x := by
          rw [Nat.mul_comm]
          exact hsplit
        omega
      revert hsplit hrlt htl hlift
      generalize hxr : x % 3 ^ n = r
      generalize hxt : x / 3 ^ n = t
      intro hsplit hrlt htl hlift
      subst hlift
      have hrq : quietN (n + 1) r := by
        intro q hq'
        rw [digits_lift n r t (show q ≤ n by omega)]
        exact hq q (by omega)
      exact List.mem_flatMap.mpr ⟨r, (ih r).mpr ⟨hrlt, hrq⟩,
        (liftRes_mem n r (lift n r t)).mpr ⟨t, htl, rfl, hq (n + 1) (by omega)⟩⟩
"""
L[a:b - 1] = new_block.split("\n")

# 3) orientation
L[strip_eq("exact surv_mem n x")] = "    exact (surv_mem n x).symm"
open(p, "w").write("\n".join(L))
print("patched: block lines %d..%d" % (a, b))
