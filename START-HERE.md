# Conjecture 8.1: XILONAI review package

**Proposed finite result.** For every integer s ≥ 6, the threshold t₂(s)
is U₂(s) = s^s − 2(s−1)^s + (s−2)^s + s(s−2)^(s−2), in the notation
of Allagan, Bobga Jr., Pereyra, Ngwane and Gao, arXiv:2612.00371v1,
§8. It concerns exactly when K_(s+2,n) ceases to be s-choosable.
This is not a claim about all extremizers or about all deficits.

## Suggested reading order

1. **Proof-outline.pdf:** theorem statement, proof structure and audit map.
2. **manuscript/Manuscript.pdf:** mathematical argument, with the formal
   release and remaining trust assumptions described in §6.
3. **lean/CanonicalGraphCriterion.lean:** main graph theorem.
   **reviewer/CanonicalPublishedStatement.lean:** bridge to the published
   t₂ and U₂ definitions. **reviewer/CanonicalReviewerCheck.lean:**
   explicit sharp boundary, small checks, and exact axiom audit.
4. **evidence/:** results of prior internal Lean replay; **arithmetic/:**
   separate exact-arithmetic cross-checks, optional for the main proof.

## Reproduce from source

This frozen source tree contains 294 Lean modules. It uses Lean **4.33.1**
and Mathlib commit **0df444a360eaa60ab8c11dca51a86af692955474**.
Use the supplied `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`.
No precompiled XILONAI objects are included.

From the extracted package root, with Elan and Lake installed:

```sh
sha256sum -c SHA256SUMS.txt
cd lean
lake exe cache get
bash replay.sh 2>&1 | tee ../lean-replay.log
lake env bash ../reviewer/run-review.sh "$PWD/.proof"
```

If Lake reports missing packages, initialize them with the supplied pin
(`lake update` if needed) and confirm that the Mathlib revision and toolchain
have not changed. Do not treat a partial run as success. The serial replay
is deliberately simple; the larger finite checks can take substantial time.
To preserve the failing exit status when scripting the pipeline, enable
`set -o pipefail` in Bash. You can also run `bash ../reproduce.sh` from the
`lean` directory or `bash reproduce.sh` from the package root.

The reviewer should see three `AUDIT-OK` lines with `axioms=75` and
`PASS: wrong value rejected; foreign axiom rejected; axiom lock matched.`
The 75 entries comprise three standard Lean axioms and 72 native
computation axioms. No `sorryAx` occurs in the audited closures.
This is not a kernel-only verification of the native computations.

## Verification history and attribution

Our completed clean replay was of the 294-module baseline at 108 native
dependencies. For this frozen 72-dependency release, we verified the
unchanged source files against that baseline and rebuilt the affected
dependency closure, then ran the same three-entry audit and both negative
controls. The supplied source supports an independent clean rerun; this
package does not claim that anyone outside the project has completed it.

The problem statement, cover formulation, and canonical construction
are credited to the authors of arXiv:2612.00371v1. Structural tools and
Type T/S results from Yoon-Jong Lee's companion development are attributed
in the manuscript and proof outline. Applicable MIT and Apache notices
are in **lean/**. We invite comments on the finite reduction, exceptional
Type C cases, and the precise T/S transfer. No priority or authorship
arrangement is asserted.
