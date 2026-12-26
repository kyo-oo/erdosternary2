#!/usr/bin/env bash
# ═══════════════════════════════════════════════════════════════════════════
# KG-06 CI RUNNER — Operation 114 / K-WAVE, Lean lane (KF-01/02/04/05 + KG-06)
# Assembled by the adversarial auditor (KG-06). NOT pushed — Command pushes.
#
# Usage:   ./run_ci.sh            (from this directory)
#          LEAN=/path/to/lean ./run_ci.sh
# Requires: Lean 4.37.x (bare core; every module is import-free — no Mathlib,
#          no lake, no network).
#
# TIERS:
#   lean/       the certificate tier — MUST compile exit 0, no sorry/admit/
#               axiom/native_decide, axiom-audit clean (standard three only).
#   receipts/   receipt tier — MUST compile exit 0 (axioms may include the
#               native_decide per-use axioms of the nd* route records; these
#               are evaluation-route receipts, NOT certificate inputs).
#   negative/   negative-control tier — MUST FAIL to compile (the failures are
#               the receipts: kernel `decide` refuting wrong witnesses, omega
#               refusing false lemmas, the certificate refusing a weakened L1).
# Exit code 0 = ALL tiers green.
# ═══════════════════════════════════════════════════════════════════════════
set -u
cd "$(dirname "$0")"
mkdir -p logs

LEAN="${LEAN:-lean}"
if ! command -v "$LEAN" >/dev/null 2>&1; then
  for cand in "$HOME/.elan/bin/lean" /home/z/.elan/bin/lean; do
    [ -x "$cand" ] && LEAN="$cand" && break
  done
fi
echo "== toolchain: $("$LEAN" --version 2>&1 | head -1)"
"$LEAN" --version 2>&1 | grep -q "4\.3[0-9]" || echo "!! WARNING: untested Lean major/minor (developed on 4.37.1)"

FAIL=0

# ── TIER 1: the certificate modules ────────────────────────────────────────
echo; echo "== TIER 1: certificate modules (must exit 0)"
for f in lean/*.lean; do
  if "$LEAN" "$f" > "logs/$(basename "$f").out" 2>&1; then
    echo "  PASS  $f"
  else
    echo "  FAIL  $f  (see logs/$(basename "$f").out)"; FAIL=1
  fi
done

# hygiene: no sorry / admit / axiom / native_decide / Mathlib imports in CODE
# (comments stripped first: block /- -/ then line -- comments; perl, no deps)
echo "-- hygiene grep (sorry|admit|native_decide|^axiom|^import) in lean/ CODE"
HIT=$(for f in lean/*.lean; do
        perl -0777 -pe 's{/-.*?-/}{}gs; s{--[^\n]*}{}g' "$f" \
        | grep -n -E '(^|[^[:alnum:]_])(sorry|admit|native_decide)([^[:alnum:]_]|$)|^[[:space:]]*axiom |^[[:space:]]*import ' \
        | sed "s|^|$(basename "$f"):|"
      done)
if [ -n "$HIT" ]; then echo "  FAIL hygiene:"; echo "$HIT"; FAIL=1; else echo "  PASS  hygiene"; fi

# axiom audit: certificate tier must show ONLY the standard three / none
echo "-- axiom audit (certificate tier): allowed = propext, Classical.choice, Quot.sound, none"
AUD=$(cat logs/*.out 2>/dev/null | grep "depends on axioms" || true)
BAD=$(echo "$AUD" | grep -v -E "depends on axioms: \[(propext, Classical\.choice, Quot\.sound|propext)\]$" || true)
if [ -n "$BAD" ]; then echo "  FAIL axioms: $BAD"; FAIL=1; else echo "  PASS  axiom lines all standard-three-or-fewer"; fi
echo "$AUD" | grep -q "sorryAx" && { echo "  FAIL: sorryAx present"; FAIL=1; }
echo "$AUD" | grep -q "ofReduceBool" && { echo "  FAIL: ofReduceBool in certificate tier"; FAIL=1; }

# ── TIER 2: receipt tier ────────────────────────────────────────────────────
echo; echo "== TIER 2: receipt tier (must exit 0; native_decide axioms allowed here)"
for f in receipts/*.lean; do
  if "$LEAN" "$f" > "logs/$(basename "$f").out" 2>&1; then
    echo "  PASS  $f"
  else
    echo "  FAIL  $f  (see logs/$(basename "$f").out)"; FAIL=1
  fi
done

# ── TIER 3: negative controls (must FAIL) ───────────────────────────────────
echo; echo "== TIER 3: negative controls (must NOT compile — the failure IS the receipt)"
for f in negative/*.lean; do
  if "$LEAN" "$f" > "logs/$(basename "$f").out" 2>&1; then
    echo "  FAIL  $f compiled but was expected to be REFUTED"; FAIL=1
  else
    echo "  PASS  $f correctly refused"
  fi
done

# ── verdict ────────────────────────────────────────────────────────────────
echo
if [ "$FAIL" -eq 0 ]; then
  echo "== CI VERDICT: ALL GREEN — the Lean lane's compiled claims reproduce."
else
  echo "== CI VERDICT: FAILURES ABOVE — do NOT ingest until fixed."
fi
exit $FAIL
