# `deficit2-choice-threshold` — Formal Verification and Certificates for the Deficit-Two Threshold (`v1.0.0`)

> **Release Status (`v1.0.0` Archival Release):** Public joint verification archive accompanying Julian Allagan, Yoon-Jong Lee, Zagor Calin, and Shanzhen Gao, *Covering Duality and the Deficit-Two Choice-Number Threshold of Complete Bipartite Graphs* (2026), Reference `[4]`.

This `v1.0.0` release packages the independently rebuilt and audited `294 + 11`-module formalization matching Table 4 of the companion manuscript in **Lean 4.33.1** with **Mathlib4** (`0df444a360eaa60ab8c11dca51a86af692955474`), comprising:

- **294 baseline Lean modules (`lean/`):** the complete finite deficit-two choice-number threshold proof (`t_2(s) = U_2(s) = s^s - 2(s-1)^s + (s-2)^s + s(s-2)^{s-2}` for every integer `s >= 6`, resolving Conjecture 8.1 of Allagan et al., `arXiv:2612.00371`), integrating the strengthened `Omega_S` residual formalization and all 9 restored pure-kernel `BipartiteChoice` Type S proofs, verified by the reviewer harness (`reviewer/`) and locked at **63 `native_decide` axioms** (reduced from 72), **3 standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), **0 `sorryAx`**, and **0 foreign axioms**.
- **11 audited Type C classification and structural-invariant Lean modules (`classification/lean/`):** cleanly merged from `classification-audit` without modifying any file in `lean/`, `reviewer/`, or `SHA256SUMS.txt` (`327/327` intact), adding zero new `native_decide` axioms (`58` inherited from the `main` base, matching `type_C_from_graph`) and proving exact Type C threshold classification, strictness outside the three attaining profiles, and palette-isomorphism equivalence for all `s >= 6`, together with the isolated out-of-scope finite `s = 6` non-conjugacy control (`CompletionControl.lean`, `0` `native_decide`).

The extended 9,505-module `Audit31` dependency-reduction package is intentionally excluded from `v1.0.0` and preserved as a separate unscheduled `v1.1.0` follow-up so that `v1.0.0` matches Appendix A and Table 4 of the joint manuscript verbatim.

---

## Release Scope & Mapping to Manuscript Table 4

All principal formal statements listed in Table 4 of the accompanying joint manuscript are included and mechanically audited via `Lean.collectAxioms` (`0` `sorryAx`, `0` foreign axioms, standard Lean axioms `[propext, Classical.choice, Quot.sound]` plus the compiled finite certificate evaluations tabulated below):

| Manuscript Result | Formal Lean Statement(s) | Source Location | Compiled (`native_decide`) |
| :--- | :--- | :--- | :---: |
| **Theorem 1.1** (Exact threshold, `s >= 6`) | `XILONAI.DeficitFocus.published_conjecture_8_1`, `XILONAI.DeficitFocus.graph_optimality_8_1`, `XILONAI.Reviewer.exact_edge_boundary` | `reviewer/CanonicalPublishedStatement.lean`, `lean/CanonicalGraphCriterion.lean`, `reviewer/CanonicalReviewerCheck.lean` | `63` |
| **Theorem 5.1** (Threshold form, `s >= 6`) | `XILONAI.FiniteTypeC.type_C_at_threshold_all` | `classification/lean/TypeCEqualityAll.lean` | `58` |
| **Theorem 5.1** (Strict form, `s >= 6`) | `XILONAI.FiniteTypeC.type_C_strict_outside_attaining` | `classification/lean/TypeCStrictOutside.lean` | `58` |
| **Profile determines family** (`s >= 6`) | `XILONAI.FiniteTypeC.signature_eq_iff_basePaletteIso_at_threshold` | `classification/lean/TypeCPaletteIso.lean` | `58` |
| **Completions of size `U_2(s)`** (`s >= 6`) | `XILONAI.Transversals.canonical_optimal`, `XILONAI.Transversals.e1RightFamily_optimal`, `XILONAI.Transversals.e2RightFamily_optimal` | `lean/CanonicalOptimal.lean`, `lean/E1Construction.lean`, `lean/E2Dual.lean` | `0` |
| **Theorem 4.1** (Type T adjunction and lower bound) | `BipartiteChoice.typeT_conj83`, `BipartiteChoice.typeT_obj_ge` | `lean/BipartiteChoice/TypeT.lean` | `0` |
| **Theorem 4.3** (Type S lower bound) | `BipartiteChoice.OmegaS_ge_residual`, `BipartiteChoice.typeS_weight_ge_residual` | `lean/BipartiteChoice/TypeSBridge.lean` | `0` |

- **Breakdown of the 63 `native_decide` finite certificate checkers:** `50` finite Type C searches (`6 <= s <= 17`), `8` uniform Type C interval certificates (`s >= 18`), `3` finite Type T checks (`s = 6, 7, 8`), and `2` finite Type S checks (`s = 6, 7`). The `58` dependencies of the Type C classification theorems are the exact `50 + 8` Type C checkers inherited from `main`'s `type_C_from_graph` (reconciled line-by-line against Zagor Calin's earlier 42-dependency local base in [`CLASSIFICATION_AUDIT.md`](CLASSIFICATION_AUDIT.md) §4).
- **Explicit scope boundaries (proved in the companion manuscript text, not formalized in `v1.0.0`):** the covering duality of Section 2, the dual certificates of Theorem 5.4 (cross-checked in exact arithmetic for `3 <= s <= 6`), the classification of optimal completions (Theorem 6.1; `classification/lean/CompletionControl.lean` is an isolated `s = 6` control with `0` `native_decide`), the top-level composition of formal branches into Theorem 1.2 (together with concrete model-instantiation lemmas and the centre-vs-block degree argument), the uniqueness statement of Theorem 4.1, and the strict inequalities of Section 4.2 (whose non-strict counterparts `W_s(A) >= p^2`, `Gamma_2 = p^2`, `t_2(s) >= p^2 s^s`, and `Omega_T = (11/16)p` are formalized without `native_decide` in `10.5281/zenodo.24837339`).

---

## Summary of Merged Baseline Upgrades (`lean/`) & Classification Extension (`classification/`)

- **All 9 `BipartiteChoice` Type S Proofs Restored to Pure Kernel (`0` `native_decide` in `BipartiteChoice.*`):**
  - `lean/BipartiteChoice/TypeSCert1.lean`..`TypeSCert8.lean`: restored all 8 certificate equalities (`certS_B_all_s0_eq`, `certS_s0_q1..4_canon`, `certS_nos0_a..c_canon`) to pure definitional equality (`:= rfl`).
  - `lean/BipartiteChoice/TypeSCertMain.lean`: restored `certS_l1_slack_exact` (`constCoeff certS_diffOrb - negL1Rest certS_diffOrb = 948450876882200`) to pure kernel `:= by decide`.
  - Audited axiom count for all three headline threshold theorems (`graph_optimality_8_1`, `published_conjecture_8_1`, `exact_edge_boundary`): **66 total axioms = 3 standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) + 63 `native_decide` axioms** (reduced from 72; **0 `sorryAx`**).
- **Strengthened `Omega_S` Residual Theorems Merged (with XILONAI Lean 4.33.1 Adaptations Preserved):**
  - Merged `certS_l1_slack_nonneg`, `avgOrbitBPoly_certS_fCompactB_nonneg`, `F_univ_ge_two_fifths` (`TypeSCertMain.lean`), `Psi_suppS5_ge_two_fifths` (`TypeS.lean`), and `Psi_suppSr_ge_two_fifths`, `witnessTypeS_inPr5`, `witnessTypeS_psi`, `mainTheoremCTypeS_proved`, `typeS_weight_ge_p_sq`, `OmegaS_ge_residual`, `eleven_sixteenths_pConst_lt_residual`, `typeS_weight_ge_residual` (`TypeSBridge.lean`), preserving `pad5_valid` and `pad5_preserves_weight`.
- **11 Additive Type C Classification Modules & Provenance Packages (`classification/`):**
  - Deduplicated and stored cleanly in `classification/lean/` (`TypeCShape`, `TypeCEqualityAbove18`, `TypeCEqualityAll`, `TypeCStrictOutside`, `TypeCThresholdShape`, `TypeCBaseIso`, `TypeCBaseIsoThreshold`, `TypeCGlue`, `TypeCPaletteIso`, `CompletionControl`, `AttainmentAudit`), with all three original package manifests and reports preserved under `classification/packages/` (`14/14`, `6/6`, and `20/20` SHA-256 checks passing).
- **Updated Lock, Checksum Manifests & Historical Provenance Files:**
  - `reviewer/AXIOMS-LOCK.txt` matches the exact 198-line (`3 x 66`) post-restoration axiom lock.
  - `lean/SHA256SUMS.txt` (`294/294`) and root `SHA256SUMS.txt` (`327/327`) verify the unmodified baseline tree.
  - `START-HERE.md`, `Proof-outline.pdf`, `manuscript/Manuscript.pdf`, and `evidence/` are preserved verbatim from the frozen 72-`native_decide` XILONAI review package as historical provenance artifacts (covered by `SHA256SUMS.txt`; `evidence/PROVENANCE.md` records the historical 72/108 baseline counts); see [`BUILD_AUDIT_v100.md`](BUILD_AUDIT_v100.md) and [`CLASSIFICATION_AUDIT.md`](CLASSIFICATION_AUDIT.md) for the current `v1.0.0` `63`- / `58`- / `0`-`native_decide` audit logs.

---

## Provenance, Attribution & Licenses

This archival release integrates four explicitly attributed upstream artifacts and is distributed as a combined archival package under **CC BY 4.0** ([`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/), see root [`LICENSE`](LICENSE), matching upstream `10.5281/zenodo.25126731`), while preserving the component-level **MIT** and **Apache 2.0** licenses on their respective files:

1. **Problem Statement, Cover Framework & Canonical Construction (`arXiv:2612.00371`):**
   Julian Allagan, Benkam Bobga Jr., Kevin Pereyra, Fidele F. Ngwane, and Shanzhen Gao, *Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs*, `arXiv:2612.00371v1` (2026), §8 (Conjecture 8.1); companion data archived at [`https://doi.org/10.5281/zenodo.24640259`](https://doi.org/10.5281/zenodo.24640259).
2. **Type T (`Omega_T = (11/16)(1 - e^{-1})`), Type S Certified Lower Bound & `Omega_S` Residual Companion (`10.5281/zenodo.24837339`):**
   Yoon-Jong Lee (ORCID [`https://orcid.org/0009-0003-8085-8815`](https://orcid.org/0009-0003-8085-8815)), `kpcpark/bipartite-choice-threshold` (`v1.0.0`, pinned commit `b9f1a6c6117eb2aa4eee74e20d4cdba672a55579`, Version DOI [`https://doi.org/10.5281/zenodo.24837339`](https://doi.org/10.5281/zenodo.24837339), Concept DOI [`https://doi.org/10.5281/zenodo.24837338`](https://doi.org/10.5281/zenodo.24837338)). Licensed under the MIT License (preserved in [`lean/LICENSE-Lee-MIT`](lean/LICENSE-Lee-MIT)).
3. **Finite Threshold Proof (`s >= 6`), Uniform Type C (`s >= 18`), Finite Dossiers (`6 <= s <= 17`), Type C Classification Modules & Review Harness (`10.5281/zenodo.25126731`):**
   Zagor Calin (XILONAI Research Project), frozen review package `XILONAI-Conjecture-8-1-Review-Package-3.zip` (archive SHA-256 `f205b769336722abdb4f1a13c703f81882222d29b586ec305663c519ae4dceec`, Zenodo Version DOI [`https://doi.org/10.5281/zenodo.25126731`](https://doi.org/10.5281/zenodo.25126731), Concept DOI [`https://doi.org/10.5281/zenodo.25126730`](https://doi.org/10.5281/zenodo.25126730), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)) and the three audited Type C classification and structural-invariant archives preserved in `classification/packages/`.
4. **Mathlib4 Dependency:**
   Pinned commit `0df444a360eaa60ab8c11dca51a86af692955474` on Lean `v4.33.1`, licensed under Apache License 2.0 (preserved in [`lean/LICENSE-Mathlib-Apache`](lean/LICENSE-Mathlib-Apache)).

---

## AI-Assistance and Methodology Disclosure

In the interest of full methodological transparency, AI-assisted tools were used during the formalization, certificate-search, and verification phases of this joint archive, with all formal theorems mechanically checked in Lean 4.33.1 and all mathematical claims, attributions, and scope boundaries reviewed and approved by the coauthors (Julian Allagan, Yoon-Jong Lee, Zagor Calin, and Shanzhen Gao):

- **Zagor Calin (XILONAI Research Project):** used AI-assisted mathematical exploration and Lean 4 formalization workflows in developing the uniform Type C dispersed and concentrated bounds (`s >= 18`), the certified finite-range search modules (`6 <= s <= 17`), the 11 Type C extremal-classification and structural-isomorphism modules (`classification/lean/`), the independent exact-arithmetic cross-checks (`arithmetic/`), and the review harness (`reviewer/`), while directing proof architecture, finite-certificate soundness lemmas, scope boundaries, and audit checks.
- **Yoon-Jong Lee:** used AI assistance for proof exploration, polynomial certificate search (Handelman and `S_5`-symmetric rational sum-of-squares certificates), Lean 4 formalization of the Type T (`Omega_T`) and Type S (`Omega_S`) bounds (`lean/BipartiteChoice/`), restoration of the nine pure-kernel Type S proofs, independent from-source rebuild and programmatic axiom auditing (`BUILD_AUDIT_v100.md`, `CLASSIFICATION_AUDIT.md`), and repository/release packaging, while directing problem formulation, soundness constraints, attribution, and scope boundaries.

Every formalized statement in `v1.0.0` compiles cleanly from source under Lean 4.33.1 with `0` `sorryAx` and `0` foreign axioms, and every remaining `native_decide` checker is explicitly locked in `reviewer/AXIOMS-LOCK.txt`, [`BUILD_AUDIT_v100.md`](BUILD_AUDIT_v100.md), and [`CLASSIFICATION_AUDIT.md`](CLASSIFICATION_AUDIT.md).

---

## Reproduction & Audit Logs

- **Toolchain:** `leanprover/lean4:v4.33.1` + Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` (pinned in `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json`).
- **294-Module Baseline (POSIX — Linux / macOS):**
  ```sh
  bash reproduce.sh
  ```
  *(Verifies `SHA256SUMS.txt` `327/327`, fetches the prebuilt Mathlib cache via `lake exe cache get`, replays all 294 baseline modules serially, and runs `reviewer/run-review.sh` against `reviewer/AXIOMS-LOCK.txt` plus both negative controls.)*
- **11 Type C Classification Modules (`classification/lean/`):**
  After building the 294 baseline `.olean` files into `lean/.proof/`, compile the 11 additive modules in dependency order (`TypeCShape`, `TypeCEqualityAbove18`, `TypeCEqualityAll`, `TypeCStrictOutside`, `TypeCThresholdShape`, `TypeCBaseIso`, `TypeCBaseIsoThreshold`, `TypeCGlue`, `TypeCPaletteIso`, `CompletionControl`, `AttainmentAudit`) against `lean/.proof/` as documented in [`CLASSIFICATION_AUDIT.md`](CLASSIFICATION_AUDIT.md) §2 (the upstream helper `classification/packages/completeness-and-completions/replay-extension.sh` builds 9 of these 11 modules, excluding `TypeCStrictOutside` and `AttainmentAudit`).
- **Windows / 16 GB RAM Note:** Build `BipartiteChoice.TypeSCert1`..`TypeSCert8` (and `TypeSCertMain`) strictly serially (one `lean` process at a time) to avoid 16 GB RAM exhaustion, and use `;` (`os.pathsep`) in `LEAN_PATH`.
- **Full Audit Records:**
  - [`BUILD_AUDIT_v100.md`](BUILD_AUDIT_v100.md): clean from-source rebuild of all 294 baseline modules, per-module timings, negative controls, complete 63-`native_decide` inventory, pure-kernel audit of all 23 `BipartiteChoice` Type S theorems, and optional exact-arithmetic cross-checks (`arithmetic/`).
  - [`CLASSIFICATION_AUDIT.md`](CLASSIFICATION_AUDIT.md): clean serial build and programmatic `Lean.collectAxioms` audit of all 11 additive Type C classification modules, exact `42` vs. `58` `native_decide` reconciliation, strictness inventory, explicit formalization boundaries, and isolated `s = 6` optimal-completion controls.
  - [`START-HERE.md`](START-HERE.md): original verbatim guide from the frozen XILONAI review package (preserved intact for `SHA256SUMS.txt` provenance).
