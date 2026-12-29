#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p logs
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env leanchecker -v HFSplit Paper V14 NonKTrivial V15 > logs/replay.log 2>&1
echo "PASS: leanchecker exited with status 0" >> logs/replay.log
tail -1 logs/replay.log
