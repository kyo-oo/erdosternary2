#!/bin/bash
# OPERATION 114 — SESSION 3 CORE-ONLY LEAN CI (Lean 4.33.0-rc2, no Mathlib)
set -u
LEAN="${LEAN:-$HOME/.elan/bin/lean}"
cd "$(dirname "$0")"
fail=0
echo "== compile spine.lean to a module =="
"$LEAN" -o spine.olean spine.lean > spine.log 2>&1 && echo "OK: spine.lean" || { echo "FAIL: spine.lean"; tail -20 spine.log; fail=1; }
echo "== compile quiet_tree.lean against it =="
LEAN_PATH=. "$LEAN" quiet_tree.lean > quiet_tree.log 2>&1 && echo "OK: quiet_tree.lean" || { echo "FAIL: quiet_tree.lean"; tail -20 quiet_tree.log; fail=1; }
echo "== compile separation.lean (prelude only) =="
"$LEAN" separation.lean > separation.log 2>&1 && echo "OK: separation.lean" || { echo "FAIL: separation.lean"; tail -20 separation.log; fail=1; }
echo "== compile f03_digits.lean (prelude only) =="
"$LEAN" f03_digits.lean > f03_digits.log 2>&1 && echo "OK: f03_digits.lean" || { echo "FAIL: f03_digits.lean"; tail -20 f03_digits.log; fail=1; }
echo "== compile c03_square.lean, f04_classification.lean (prelude only) =="
for g in c03_square f04_classification; do "$LEAN" $g.lean > $g.log 2>&1 && echo "OK: $g.lean" || { echo "FAIL: $g.lean"; tail -20 $g.log; fail=1; }; done
echo "== compile residue_kills.lean =="
"$LEAN" residue_kills.lean > residue_kills.log 2>&1 && echo "OK: residue_kills.lean" || { echo "FAIL: residue_kills.lean"; tail -20 residue_kills.log; fail=1; }
echo "== hygiene (no sorry/admit/native_decide/new axiom; standard axioms only) =="
for f in spine.lean quiet_tree.lean separation.lean f03_digits.lean c03_square.lean f04_classification.lean residue_kills.lean; do
  if grep -nE "by (sorry|admit|native_decide)|^[[:space:]]*(sorry|admit)[[:space:]]*$|^axiom |native_decide" $f | grep -v -i "no native_decide\|no sorry"; then echo "HYGIENE FAIL: $f"; fail=1; fi
done
for l in spine.log quiet_tree.log separation.log f03_digits.log c03_square.log f04_classification.log residue_kills.log; do
  if grep -q sorryAx $l; then echo "SORRYAX in $l"; fail=1; fi
  if grep 'depends on axioms' $l | grep -vqE '\[(propext(, Classical.choice)?(, Quot.sound)?|propext, Quot\.sound)?\]$'; then echo "NON-STANDARD AXIOMS in $l"; fail=1; fi
done
echo "axiom report lines: $(cat *.log | grep -c 'depends on axioms')"
echo "== negative control (must FAIL) =="
printf 'def d (p : Nat) (x : Nat) : Nat := x / 3 ^ p %% 3\ntheorem vacuous : d 1 (4 ^ 1) = 2 := by decide\n' > /tmp/negctl.lean
if timeout 120 "$LEAN" /tmp/negctl.lean >/dev/null 2>&1; then echo "NEGATIVE CONTROL FAILED"; fail=1; else echo "NEGATIVE CONTROL OK"; fi
if [ "$fail" = 0 ]; then echo "== SESSION 3 CORE CI ALL GREEN =="; else echo "== SESSION 3 CORE CI RED =="; fi
exit $fail
