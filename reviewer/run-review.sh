#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
base_proof="${1:-../.proof}"
if [[ ! -s "$base_proof/CanonicalGraphCriterion.olean" ]]; then
  echo "Pass the .proof directory produced by replay.sh from the main archive." >&2; exit 2
fi
mkdir -p .review-olean .review-run
export LEAN_PATH="$PWD/.review-olean:$base_proof:${LEAN_PATH:-}"
for mod in CanonicalSharpBoundary CanonicalPublishedStatement CanonicalReviewerCheck; do
  lean -R . -o ".review-olean/$mod.olean" "$mod.lean" > ".review-run/$mod.log" 2>&1 || {
    cat ".review-run/$mod.log" >&2; exit 1;
  }
done
grep '^AUDIT-AXIOM ' .review-run/CanonicalReviewerCheck.log | LC_ALL=C sort > .review-run/axioms.txt
diff -u AXIOMS-LOCK.txt .review-run/axioms.txt
for mod in CanonicalRejectWrong CanonicalRejectForeignAxiom; do
  if lean -R . "$mod.lean" > ".review-run/$mod.log" 2>&1; then
    echo "Expected rejection failed: $mod" >&2; exit 1
  fi
done
grep -Fq 'BipartiteChoice.U2 6 = 21039' .review-run/CanonicalRejectWrong.log
grep -Fq 'is false' .review-run/CanonicalRejectWrong.log
grep -Fq 'unexpected axiom in contamination_probe: xilon_intentionally_unauthorised' .review-run/CanonicalRejectForeignAxiom.log
grep '^AUDIT-OK ' .review-run/CanonicalReviewerCheck.log
echo 'PASS: wrong value rejected; foreign axiom rejected; axiom lock matched.'
