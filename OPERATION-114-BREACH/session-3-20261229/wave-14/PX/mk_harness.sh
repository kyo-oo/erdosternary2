#!/bin/sh
# PX harness: copy of the deliverable whose import block (and ONLY its import block) is replaced by
# `import HarnessPX`; kernel-check on core Lean 4.33 (no Mathlib in this sandbox).
# usage: mk_harness.sh <deliverable.lean> <harness-name.lean>
export PATH="$HOME/.elan/bin:$PATH"
SEAT=/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-14/PX
SRC="$1"; OUT="$SEAT/$2"
python3 -I "$SEAT/gen_prelude.py" > /dev/null
awk 'BEGIN{done=0} /^import /{ if(!done){print "import HarnessPX"; done=1}; next } {print }' "$SRC" > "$OUT"
diff "$SRC" "$OUT" | grep '^[<>]' | grep -v 'import ' && { echo "UNEXPECTED DIFF"; exit 1; } || true
# hygiene: forbidden tokens outside comments
grep -v -E '^\s*--' "$SRC" | grep -n -E "\b(sorry|admit|native_decide|set_option)\b|^axiom " && { echo "HYGIENE FAIL"; exit 1; } || true
cd "$SEAT" && lean -o HarnessPX.olean HarnessPX.lean || exit 1
TC=$(dirname "$(dirname "$(readlink -f "$(command -v lean)")")")/lib/lean
LEAN_PATH="$SEAT:$TC" lean "$2" > "$SEAT/harness.log" 2>&1 && echo "HARNESS PASS" || echo "HARNESS FAIL"
echo "errors: $(grep -c 'error' "$SEAT/harness.log")  axiom lines: $(grep -c 'depends on axioms\|does not depend on any axioms' "$SEAT/harness.log")"
grep -n "error" "$SEAT/harness.log" | head -${3:-12}
