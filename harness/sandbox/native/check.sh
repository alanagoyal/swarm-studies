#!/bin/bash
# macOS port of sandbox/check.sh. check.sh <module> <theorem> <workdir>: exit 0 only if <workdir>/Submission.lean
# proves or refutes the theorem; 5 = lemmas only. Submission code (which can run arbitrary code while it is elaborated)
# runs under sandbox-exec: no network, writes only to <workdir>, and no reads in the home folder or temp folders
# except the Lean toolchain, formal-conjectures and <workdir>.
set -uo pipefail
[ -d "$(dirname "$0")/../../.lean/fc/.git" ] || { echo "Run bash sandbox/native/setup.sh from harness/ first"; exit 3; }
HERE="$(cd "$(dirname "$0")" && pwd)"; FC="$(cd "$HERE/../../.lean/fc" && pwd)"; W="$(cd "$3" && pwd -P)"
export PATH="$HOME/.elan/bin:/usr/bin:/bin"
cd "$FC" || exit 3
# Building the original statement is trusted, but two lake builds must not share the workspace at once.
LOCK="$FC/.build-lock"
for i in $(seq 1 900); do
  mkdir "$LOCK" 2>/dev/null && break
  if [ "$i" = 900 ]; then echo "Timed out waiting for Lean build lock"; exit 3; fi
  [ -n "$(find "$LOCK" -maxdepth 0 -mmin +20 2>/dev/null)" ] && rmdir "$LOCK" 2>/dev/null
  sleep 1
done
trap 'rmdir "$LOCK" 2>/dev/null' EXIT INT TERM
lake build "$1" >"$W/build.log" 2>&1 || { echo "Could not build the original statement"; tail -20 "$W/build.log"; exit 3; }
rmdir "$LOCK"; trap - EXIT INT TERM
LP="$(lake env printenv LEAN_PATH)"; BIN="$(lean --print-prefix)/bin"; ELAN="$(cd "$HOME/.elan" && pwd -P)"; FCR="$(cd "$FC" && pwd -P)"; HOMER="$(cd "$HOME" && pwd -P)"
cat >"$W/profile.sb" <<SB
(version 1)
(allow default)
(deny network*)
(deny file-write*)
(allow file-write* (subpath "$W") (literal "/dev/null") (literal "/dev/stdout") (literal "/dev/stderr") (literal "/dev/tty") (regex #"^/dev/fd/"))
(deny file-read* (subpath "$HOMER") (subpath "/private/tmp") (subpath "/private/var/folders") (subpath "/Volumes"))
(allow file-read-metadata)
(allow file-read* (subpath "$ELAN") (subpath "$FCR") (subpath "$W") (literal "$HERE/../Verify.lean") (literal "$HOMER"))
SB
# Runs a command in the sandbox with a hard time limit (macOS has no timeout(1)).
boxed() { local secs=$1; shift
  sandbox-exec -f "$W/profile.sb" env -i PATH="$BIN:/usr/bin:/bin" HOME="$W" "$@" & local pid=$!
  ( sleep "$secs" && kill -9 "$pid" ) >/dev/null 2>&1 & local wd=$!
  disown "$wd"
  wait "$pid"; local rc=$?
  pkill -P "$wd" sleep 2>/dev/null
  kill "$wd" 2>/dev/null
  return $rc
}
cd "$W"
boxed 400 LEAN_PATH="$LP" lean -o "$W/Submission.olean" "$W/Submission.lean" || { echo "REJECTED: does not compile"; exit 1; }
boxed 300 LEAN_PATH="$LP:$W" leanchecker Submission || { echo "REJECTED: kernel replay failed"; exit 1; }
cp "$HERE/../Verify.lean" "$W/Verify.lean"
boxed 300 LEAN_PATH="$LP:$W" lean --run "$W/Verify.lean" "$1" "$2"
