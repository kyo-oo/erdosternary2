#!/bin/sh
# PG harness (regenerated for the wave-14/RG repair): copies of the two deliverables whose import block (and ONLY their import block) is replaced
# by the prelude HarnessPG.lean (verbatim definitions + axiom stand-ins extracted from the real sources by
# mk_harness.py).  Then elaborate + kernel-check on core Lean 4.33 (no Mathlib in this sandbox).
set -e
export PATH="$HOME/.elan/bin:$PATH"
SEAT=/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/operation-114/wave-14/RG
G=/home/z/projects/draft-ff5af7b7-097c-4500-88ab-aae586c8709d/erdos-clone/OPERATION-114-BREACH/session-3-20261229/gst-new
TC=/home/z/.elan/toolchains/leanprover--lean4---v4.33.0-rc2/lib/lean
cd "$SEAT"
python3 -I mk_harness.py
for F in PGDivisionGNavigationLaw PROBESPG; do
  awk 'BEGIN{done=0} /^import /{ if(!done){print "import HarnessPG"; done=1}; next } {print}' "$G/$F.lean" > "$F.harness.lean"
  # the diff of the two files must consist of the import block only
  diff "$G/$F.lean" "$F.harness.lean" | grep '^[<>]' | grep -v 'import ' && { echo "UNEXPECTED DIFF in $F"; exit 1; } || true
done
lean -o HarnessPG.olean HarnessPG.lean
for F in PGDivisionGNavigationLaw PROBESPG; do
  echo "== $F"
  LEAN_PATH="$SEAT:$TC" lean "$F.harness.lean" > "$F.harness.log" 2>&1 && echo "0 errors" || { echo "ERRORS"; cat "$F.harness.log" | head -40; exit 1; }
  grep -c "depends on axioms" "$F.harness.log" || true
  grep -c "sorryAx" "$F.harness.log" || true
done
