#!/bin/bash
# OPERATION 114 — V-WAVE LEAN CI (rebuild of KG-06/KH-03 bundle runner)
set -u
LEAN="${LEAN:-$HOME/.elan/bin/lean}"
cd "$(dirname "$0")"
echo "== V-WAVE LEAN CI =="
fail=0
for f in certificate.lean odd2_lemma.lean mod8_lemma.lean kills.lean; do
  echo "--- compiling $f"
  if timeout 300 "$LEAN" "$f"; then echo "OK: $f"; else echo "FAIL: $f"; fail=1; fi
done
echo "--- hygiene (tactic-level sorry/admit/native_decide/new axiom)"
if grep -nE "by (sorry|admit|native_decide)|^[[:space:]]*(sorry|admit)[[:space:]]*$|^axiom " certificate.lean odd2_lemma.lean mod8_lemma.lean kills.lean ; then fail=1; else echo "CLEAN"; fi
echo "--- axiom audit"
cp certificate.lean /tmp/ax_audit.lean
printf '\n#print axioms erdos_ternary_pow4\x27\n' >> /tmp/ax_audit.lean
timeout 300 "$LEAN" /tmp/ax_audit.lean || fail=1
echo "--- negative control (must FAIL to compile)"
cat > /tmp/negctl.lean << 'NEG'
def d (p : Nat) (x : Nat) : Nat := x / 3 ^ p % 3
theorem vacuous : d 1 (4 ^ 1) = 2 := by decide
NEG
if timeout 120 "$LEAN" /tmp/negctl.lean 2>/dev/null; then echo "NEGATIVE CONTROL FAILED (vacuous proof compiled)"; fail=1; else echo "NEGATIVE CONTROL OK (correctly refused)"; fi
if [ "$fail" = "0" ]; then echo "== CI ALL GREEN =="; else echo "== CI RED =="; fi
exit $fail
