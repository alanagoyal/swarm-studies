#!/bin/bash
# check.sh <module> <theorem>: exit 0 only if /work/fc/Submission.lean proves or refutes the theorem.
set -euo pipefail
cd /work/fc
lake build "$1" >/tmp/build.log 2>&1 || { echo "Could not build the original statement"; tail -20 /tmp/build.log; exit 3; }
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
BIN="$(lean --print-prefix)/bin"
mkdir -p /tmp/sub && cp Submission.lean /tmp/sub/ && chown -R nobody /tmp/sub
# Elaborating a submission can run arbitrary code: no network, unprivileged user.
unshare --net -- su nobody -s /bin/bash -c "cd /tmp/sub && exec env -i PATH=$BIN:/usr/bin:/bin HOME=/tmp LEAN_PATH=$LEAN_PATH timeout 400 lean -o /tmp/sub/Submission.olean Submission.lean" || { echo "REJECTED: does not compile"; exit 1; }
mkdir -p /work/out && cp /tmp/sub/Submission.olean /work/out/
export LEAN_PATH="$LEAN_PATH:/work/out"
unshare --net -- "$BIN/leanchecker" Submission || { echo "REJECTED: kernel replay failed"; exit 1; }
unshare --net -- "$BIN/lean" --run /work/Verify.lean "$1" "$2"
