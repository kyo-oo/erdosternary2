#!/bin/bash
# Assemble and compile the PE harness (core Lean) : header_harness.lean + body.lean
export PATH="$HOME/.elan/bin:$PATH"
D="$(cd "$(dirname "$0")" && pwd)"
cat "$D/header_harness.lean" "$D/body.lean" > "$D/PEDivisionEWorldtraceLaw.harness.lean"
cat "$D/header_real.lean" "$D/body.lean" > "$D/../PEDivisionEWorldtraceLaw.lean"
cd "$D" && lean "PEDivisionEWorldtraceLaw.harness.lean" > "$D/harness.log" 2>&1
echo "lean exit $?"
grep -c "error" "$D/harness.log"
grep -n "error" "$D/harness.log" | head -${1:-12}
