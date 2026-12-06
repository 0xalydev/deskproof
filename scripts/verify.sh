#!/usr/bin/env bash
# DeskProof: rebuild and check everything.
#   1. lake build        the Lean model, the proofs and the replay executable
#   2. audit             no sorry / admit / axiom in the sources; #print axioms lists only Lean's core axioms
#   3. model scenarios   fixed scenarios (docs examples) replayed by the compiled model, compared to expected output
#   4. differential      random sequences through the Lean model and Mintdesk's real JS engine (read-only)
#
# Step 4 needs the Mintdesk folder: ../mintdesk-solana next to this repo, or MINTDESK_DIR=/path.
# Options (env): SEEDS=600 STEPS=60 SEED=1 STRICT=1 (count the $0.000001 payout rounding as a failure)
#                REQUIRE_DIFF=1 (fail instead of skipping when the Mintdesk folder is not there)
set -euo pipefail
cd "$(dirname "$0")/.."
ROOT=$(pwd)

echo "== 1. lake build"
(cd lean && lake build)

echo "== 2. audit"
if grep -rnE '\bsorry\b|\badmit\b|^[[:space:]]*axiom\b' lean/DeskProof lean/DeskProof.lean lean/Main.lean | grep -v 'No `sorry`'; then
  echo "found sorry / admit / axiom"; exit 1
fi
(cd lean && lake env lean Check.lean) | tee /tmp/deskproof-axioms.txt
n=$(grep -c 'depends on axioms' /tmp/deskproof-axioms.txt || true)
total=$(grep -c '^#print axioms' lean/Check.lean)
if [ "$n" -ne "$total" ]; then echo "expected $total axiom reports, got $n"; exit 1; fi
if grep -q sorryAx /tmp/deskproof-axioms.txt; then echo "found sorryAx"; exit 1; fi
extra=$(grep -o '\[.*\]' /tmp/deskproof-axioms.txt | tr -d '[] ' | tr ',' '\n' | sort -u | grep -vxE 'propext|Classical.choice|Quot.sound' || true)
if [ -n "$extra" ]; then echo "unexpected axioms: $extra"; exit 1; fi
echo "$n theorems, 0 sorry, only propext / Classical.choice / Quot.sound"

echo "== 3. model scenarios"
EXE=lean/.lake/build/bin/deskproof-model
[ -x "$EXE" ] || EXE="$EXE.exe"
"$EXE" < diff/scenarios.txt | tr -d '\r' | diff -u diff/scenarios.expected - && echo "scenarios: $(wc -l < diff/scenarios.expected | tr -d ' ') states as expected"

echo "== 4. differential test against the Mintdesk engine"
MD=${MINTDESK_DIR:-$ROOT/../mintdesk-solana}
if [ ! -f "$MD/src/engine/engine.js" ]; then
  echo "SKIPPED: Mintdesk engine not found at $MD (set MINTDESK_DIR)"
  [ "${REQUIRE_DIFF:-0}" = "1" ] && exit 1
  exit 0
fi
if [ ! -d "$MD/node_modules" ]; then echo "SKIPPED: $MD/node_modules missing (run npm ci there)"; [ "${REQUIRE_DIFF:-0}" = "1" ] && exit 1; exit 0; fi
node --no-warnings diff/run.mjs --mintdesk "$MD" 2> >(grep -v 'bigint: Failed to load bindings' >&2)
