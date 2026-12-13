#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS.txt
cd lean
lake exe cache get
bash replay.sh 2>&1 | tee ../lean-replay.log
lake env bash ../reviewer/run-review.sh "$PWD/.proof"
