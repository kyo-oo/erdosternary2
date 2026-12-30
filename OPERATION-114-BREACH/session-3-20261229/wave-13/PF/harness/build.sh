#!/bin/bash
# Assemble and compile the PF harness (core Lean): header_harness.lean + body.lean
export PATH="$HOME/.elan/bin:$PATH"
D="$(cd "$(dirname "$0")" && pwd)"
cat "$D/header_harness.lean" "$D/body.lean" > "$D/PFDivisionFCarryGeometryLaw.harness.lean"
cat "$D/header_real.lean" "$D/body.lean" > "$D/../PFDivisionFCarryGeometryLaw.lean"
cd "$D" && lean "PFDivisionFCarryGeometryLaw.harness.lean" > "$D/harness.log" 2>&1
echo "lean exit $?"
echo "errors: $(grep -c 'error' "$D/harness.log")"
grep -n "error" "$D/harness.log" | head -${1:-12}
