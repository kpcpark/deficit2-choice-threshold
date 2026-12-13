# `deficit2-choice-threshold` — Joint Verification Repository for Conjecture 8.1

> **Status: Private Pre-Release Working Repository**
> Do **not** make this repository public or tag `v1.0.0` until coauthors complete independent reproduction and joint release sign-off.

This repository merges the audited 294-module Lean 4.33.1 review package for the finite deficit-2 choice-number threshold Conjecture 8.1 of Allagan et al. (`t_2(s) = U_2(s) = s^s - 2(s-1)^s + (s-2)^s + s(s-2)^{s-2}` for every integer `s >= 6`) with the strengthened `Omega_S` residual formalization and all 9 restored pure-kernel Type S proofs.

## Provenance, Attribution & Licenses

No priority or final authorship arrangement is asserted beyond explicit factual attribution of the merged source artifacts:

1. **Problem Statement, Cover Framework & Canonical Construction (`arXiv:2612.00371v1`):**
   Julian Allagan, Benkam Bobga Jr., Kevin Pereyra, Fidele F. Ngwane, and Shanzhen Gao, *Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs*, `arXiv:2612.00371v1` (2026), §8 (Conjecture 8.1).
2. **Type T (`Omega_T = (11/16)(1 - e^{-1})`), Type S Certified Lower Bound & `Omega_S` Residual Companion (`10.5281/zenodo.24837339`):**
   Yoon-Jong Lee, `kpcpark/bipartite-choice-threshold` (`v1.0.0`, pinned commit `b9f1a6c6117eb2aa4eee74e20d4cdba672a55579`, Version DOI [`https://doi.org/10.5281/zenodo.24837339`](https://doi.org/10.5281/zenodo.24837339), Concept DOI [`https://doi.org/10.5281/zenodo.24837338`](https://doi.org/10.5281/zenodo.24837338)). Licensed under the MIT License (preserved in [`lean/LICENSE-Lee-MIT`](lean/LICENSE-Lee-MIT)).
3. **Finite Threshold Proof (`s >= 6`), Uniform Type C (`s >= 18`), Finite Dossiers (`6 <= s <= 17`), and Review Harness (`10.5281/zenodo.25126731`):**
   XILONAI Research Project, frozen review package `XILONAI-Conjecture-8-1-Review-Package-3.zip` (archive SHA-256 `f205b769336722abdb4f1a13c703f81882222d29b586ec305663c519ae4dceec`, Zenodo DOI [`https://doi.org/10.5281/zenodo.25126731`](https://doi.org/10.5281/zenodo.25126731)). Preserved verbatim in `START-HERE.md`, `Proof-outline.pdf`, `manuscript/Manuscript.pdf`, `evidence/`, `arithmetic/`, `reviewer/`, and `lean/` (except the targeted Type S pure-kernel restoration and `Omega_S` residual merge documented below).
4. **Mathlib4 Dependency:**
   Pinned commit `0df444a360eaa60ab8c11dca51a86af692955474` on Lean `v4.33.1`, licensed under Apache License 2.0 (preserved in [`lean/LICENSE-Mathlib-Apache`](lean/LICENSE-Mathlib-Apache)).

## Summary of Merged Upgrades over the Frozen Review Package

- **All 9 Type S Proofs Restored to Pure Kernel (0 `native_decide` in `BipartiteChoice.*`):**
  - `lean/BipartiteChoice/TypeSCert1.lean`..`TypeSCert8.lean`: restored all 8 certificate equalities (`certS_B_all_s0_eq`, `certS_s0_q1..4_canon`, `certS_nos0_a..c_canon`) to pure definitional equality (`:= rfl`).
  - `lean/BipartiteChoice/TypeSCertMain.lean`: restored `certS_l1_slack_exact` (`constCoeff certS_diffOrb - negL1Rest certS_diffOrb = 948450876882200`) to pure kernel `:= by decide`.
  - Audited axiom count for all three headline theorems (`XILONAI.DeficitFocus.graph_optimality_8_1`, `XILONAI.DeficitFocus.published_conjecture_8_1`, `XILONAI.Reviewer.exact_edge_boundary`): **66 total axioms = 3 standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) + 63 `native_decide` axioms** (reduced from 72; **0 `sorryAx`**).
- **Strengthened `Omega_S` Residual Theorems Merged (with Full Compatibility & XILONAI Adaptations Preserved):**
  - Merged `certS_l1_slack_nonneg`, `avgOrbitBPoly_certS_fCompactB_nonneg`, `F_univ_ge_two_fifths` (`TypeSCertMain.lean`), `Psi_suppS5_ge_two_fifths` (`TypeS.lean`), and `Psi_suppSr_ge_two_fifths`, `witnessTypeS_inPr5`, `witnessTypeS_psi`, `mainTheoremCTypeS_proved`, `typeS_weight_ge_p_sq`, `OmegaS_ge_residual`, `eleven_sixteenths_pConst_lt_residual`, `typeS_weight_ge_residual` (`TypeSBridge.lean`).
  - Preserved XILONAI's `pad5_valid`, `pad5_preserves_weight`, and all Lean 4.33.1 adaptations (`exact zero_le_one`, `maxHeartbeats 2500000`, `add_nonneg`/`mul_nonneg`, `nlinarith only [...]`, `norm_num at h ⊢; linarith only [h]`).
- **Updated Lock & Manifests:**
  - `reviewer/AXIOMS-LOCK.txt` updated to the exact 198-line (`3 x 66`) post-restoration axiom lock.
  - `lean/SHA256SUMS.txt` and `SHA256SUMS.txt` updated to match the verified 294-module tree (327/327 checksums pass).

## Reproduction & Audit Logs

- **Toolchain:** `leanprover/lean4:v4.33.1` + Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` (pinned in `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json`).
- **POSIX (Linux / macOS):**
  ```sh
  bash reproduce.sh
  ```
- **Windows / 16 GB RAM Note:** Build `BipartiteChoice.TypeSCert1`..`TypeSCert8` (and `TypeSCertMain`) strictly serially (one `lean` process at a time) to avoid 16 GB RAM exhaustion, and use `;` (`os.pathsep`) in `LEAN_PATH`.
- **Full Clean Rebuild & Axiom Audit Record:** See [`BUILD_AUDIT_v100.md`](BUILD_AUDIT_v100.md) for the exact source commit SHA, reproduction commands, per-module timings, negative controls, and complete axiom inventories, and [`START-HERE.md`](START-HERE.md) for the original review package guide.
