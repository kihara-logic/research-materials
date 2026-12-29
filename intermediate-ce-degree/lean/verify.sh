#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p logs
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
(lean --version && lake --version) > logs/versions.log
lake build > logs/build.log 2>&1
tail -1 logs/build.log
for check in Check Check15 Dependencies ProofSteps AllAxioms; do
  lake env lean -DwarningAsError=true "$check.lean" > "logs/$check.log" 2>&1
  tail -1 "logs/$check.log"
done

lake env lean -DwarningAsError=true Trace.lean > logs/trace.tsv

# Independently recheck the four groups of comparison theorems.
for check in Boundaries Formulas Scope Applications; do
  lake env lean -DwarningAsError=true "Regression/$check.lean" > "logs/$check.log" 2>&1
  echo "PASS: Regression/$check.lean"
done
