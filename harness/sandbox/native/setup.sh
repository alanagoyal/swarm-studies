#!/bin/bash
# Installs the Lean checker natively on macOS: elan in ~/.elan, formal-conjectures at the same revision as the
# Baseten image, in harness/.lean/fc. Run from harness/: bash sandbox/native/setup.sh
set -euo pipefail
cd "$(dirname "$0")/../.."
command -v sandbox-exec >/dev/null || { echo "The native Lean checker requires macOS sandbox-exec." >&2; exit 1; }
FC_REV=fd5737c67684dc91279cdb2d54f7627e5e924b3c
command -v elan >/dev/null || [ -x "$HOME/.elan/bin/elan" ] || curl -sSfL https://raw.githubusercontent.com/leanprover/elan/v4.1.2/elan-init.sh | sh -s -- -y --no-modify-path --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p .lean
[ -d .lean/fc/.git ] || git init -q .lean/fc
cd .lean/fc
git fetch -q --depth 1 https://github.com/google-deepmind/formal-conjectures "$FC_REV"
git checkout -q FETCH_HEAD
lake exe cache get
lake build FormalConjecturesUtil
echo "SETUP OK"
