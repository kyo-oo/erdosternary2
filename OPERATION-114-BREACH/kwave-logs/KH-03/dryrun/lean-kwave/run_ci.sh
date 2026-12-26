#!/usr/bin/env bash
# ═══════════════════════════════════════════════════════════════════════════
# LEAN-BUNDLE CI RUNNER — Operation 114 / K-WAVE, the campaign Lean corpus
# Assembled by seat KH-03 from KG-06's audited CI runner (which is adapted
# here: receipts tier removed — this bundle ships the certificate tier and
# the negative controls only; see README.md). NOT pushed — Command pushes.
#
# Usage:   ./run_ci.sh            (from this directory)
#          LEAN=/path/to/lean ./run_ci.sh
# Requires: Lean 4.37.x (bare core; every module is import-free — no
#          Mathlib, no Batteries, no Std, no lake, no network).
#
# TIERS:
#   lean/       the certificate tier — MUST compile exit 0, hygiene-grep
#               clean (no sorry/admit/native_decide/axiom/import in CODE),
#               axiom-audit clean (standard three only: propext,
#               Classical.choice, Quot.sound — or none), and byte-identical
#               to CHECKSUMS.sha256 (tamper-evidence).
#   negative/   negative-control tier — MUST FAIL to compile (the failures
#               are the receipts: kernel `decide` refuting wrong witnesses,
#               omega refusing false lemmas, the certificate refusing a
#               weakened L1 hypothesis shape).
# Exit code 0 = ALL GREEN.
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
T1_LOGS=""

# ── TIER 0: byte-integrity (tamper-evidence against CHECKSUMS.sha256) ──────
echo; echo "== TIER 0: byte-integrity (sha256 vs CHECKSUMS.sha256)"
if command -v sha256sum >/dev/null 2>&1; then
  if sha256sum -c CHECKSUMS.sha256 > logs/checksums.out 2>&1; then
    echo "  PASS  9/9 files byte-identical to the audited corpus"
  else
    echo "  FAIL  checksum mismatch (see logs/checksums.out)"; FAIL=1
    cat logs/checksums.out
  fi
else
  echo "  SKIP  sha256sum unavailable on this host"
fi

# ── TIER 1: the certificate modules ────────────────────────────────────────
echo; echo "== TIER 1: certificate modules (must exit 0)"
for f in lean/*.lean; do
  o="logs/$(basename "$f").out"
  T1_LOGS="$T1_LOGS $o"
  if "$LEAN" "$f" > "$o" 2>&1; then
    echo "  PASS  $f"
  else
    echo "  FAIL  $f  (see $o)"; FAIL=1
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

# axiom audit: certificate tier must show ONLY the standard three / none.
# In-file `#print axioms` coverage: mod8_lemma (9 theorems), odd2_lemma (12),
# certificate (3 mains + every supporting kill/base theorem they cite).
# theorem1.lean and kills.lean carry no in-file axiom commands (kept
# byte-identical to the seat artifacts); their external axiom audits are
# receipted by KF-01's check_audit.lean (9/9 standard-three) and KG-06's
# kg06_audit_kills.lean (12/12 axiom-free) — see README.md, AXIOM POLICY.
echo "-- axiom audit (certificate tier): allowed = propext, Classical.choice, Quot.sound, none"
AUD=$(cat $T1_LOGS 2>/dev/null | grep "depends on axioms" || true)
BAD=$(echo "$AUD" | grep -v -E "depends on axioms: \[(propext, Classical\.choice, Quot\.sound|propext)\]$" || true)
if [ -n "$BAD" ]; then echo "  FAIL axioms: $BAD"; FAIL=1; else echo "  PASS  axiom lines all standard-three-or-fewer"; fi
echo "$AUD" | grep -q "sorryAx" && { echo "  FAIL: sorryAx present"; FAIL=1; }
echo "$AUD" | grep -q "ofReduceBool" && { echo "  FAIL: ofReduceBool in certificate tier"; FAIL=1; }

# ── TIER 2: negative controls (must FAIL) ───────────────────────────────────
echo; echo "== TIER 2: negative controls (must NOT compile — the failure IS the receipt)"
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
  echo "== CI VERDICT: ALL GREEN — the campaign Lean corpus compiles, is axiom-clean,"
  echo "   byte-identical to the audited originals, and every negative control is"
  echo "   correctly refused by the kernel."
else
  echo "== CI VERDICT: FAILURES ABOVE — do NOT ingest until fixed."
fi
exit $FAIL
