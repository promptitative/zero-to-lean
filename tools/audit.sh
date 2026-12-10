#!/usr/bin/env bash
# Fails if any proof uses sorry, admit, native_decide, a custom axiom, or any axiom beyond
# Lean's three standard ones.
set -euo pipefail
cd "$(dirname "$0")/.."
hits=$(grep -rnwE 'sorry|admit|native_decide|axiom' ZeroToLean ZeroToLean.lean || true)
if [ -n "$hits" ]; then
  echo "$hits"; echo "audit: forbidden construct found" >&2; exit 1
fi
out=$(lake env lean Audit.lean 2>&1)
echo "$out"
line=$(echo "$out" | grep 'depends on axioms' || true)
if [ -z "$line" ]; then echo "audit: could not read axioms" >&2; exit 1; fi
extra=$(echo "$line" | sed 's/.*\[\(.*\)\].*/\1/' | tr ',' '\n' | tr -d ' ' | sed '/^$/d' \
  | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
if [ -n "$extra" ]; then echo "audit: unexpected axioms: $extra" >&2; exit 1; fi
echo "audit: ok (only propext, Classical.choice, Quot.sound)"
