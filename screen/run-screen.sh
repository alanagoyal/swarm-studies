#!/bin/bash
# Difficulty screen for the known-answer Lean track: one solo turn per candidate (Codex, or SOLO_ENGINE=claude), blind, 4 at a time.
# Usage: screen/run-screen.sh <ids-file> <experiment-tag>
# Needs the local harness server on 127.0.0.1:3001 (DATABASE_URL= npx next start -H 127.0.0.1 -p 3001).
set -eu
IDS="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"; TAG="$2"
LOGS="$(cd "$(dirname "$0")" && pwd)/local/logs/$TAG"; mkdir -p "$LOGS"
cd "$(dirname "$0")/../harness"
export API_URL="${API_URL:-http://127.0.0.1:3001}"
one() {
  [ -s "$LOGS/$1.log" ] && grep -q '^\(done\|stopped\|failed\):' "$LOGS/$1.log" && { echo "skip $1"; return; }
  echo "start $1 $(date +%H:%M)"
  npm run --silent swarm -- "$1" --arm solo --solo-engine "${SOLO_ENGINE:-codex}" --rounds 1 --blind --no-report --experiment "$TAG" --minutes 25 --turn-minutes 20 --max-wait-hours 3 > "$LOGS/$1.log" 2>&1
  echo "end $1 $(date +%H:%M): $(grep -E '^(done|stopped|failed):' "$LOGS/$1.log" | head -1 | cut -c1-160)"
}
export -f one; export LOGS TAG
xargs -P 4 -I{} bash -c 'one "$1"' _ {} < "$IDS"
echo "SCREEN FINISHED $(date)"
