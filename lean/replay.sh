#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .proof
lake env bash -euc '
  export LEAN_PATH="$PWD/.proof:${LEAN_PATH:-}"
  while IFS= read -r mod; do
    f="${mod//./\/}"
    mkdir -p ".proof/$(dirname "$f")"
    printf "\n=== %s ===\n" "$mod"
    lean -R . -o ".proof/$f.olean" "$f.lean"
  done < MODULES.txt
'
