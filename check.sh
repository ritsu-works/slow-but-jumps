#!/usr/bin/env bash
# Run with lake env bash check.sh from the project root.
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lean --version | grep -Fq 'version 4.33.1,'
if grep -nE '\b(axiom|sorry|admit|native_decide|unsafe|partial)\b' Kimberling23.lean; then
  echo 'Unexpected proof shortcut in the source.' >&2
  exit 1
fi
build_dir=$(mktemp -d)
trap 'rm -f -- "$build_dir/Kimberling23.olean" "$build_dir/Kimberling23.olean.private" "$build_dir/Kimberling23.olean.server" "$build_dir/Kimberling23.ir"; rmdir "$build_dir"' EXIT
export LEAN_PATH="$build_dir${LEAN_PATH:+:$LEAN_PATH}"
lean -s 131072 -DwarningAsError=true -o "$build_dir/Kimberling23.olean" Kimberling23.lean
lean -s 131072 --run Replay.lean Kimberling23
echo 'PASS compile and replay'
