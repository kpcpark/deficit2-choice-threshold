# Clean From-Source Build & Axiom Audit Log (`BUILD_AUDIT_v100.md`)

> **Release Status Note (`v1.0.0`, 2026-12-24):** Following coauthor sign-off (`2026-12-23`), branch `classification-audit` (`14d7f48`) was merged into `main` for the public `v1.0.0` archival release (`294` baseline modules + `11` Type C classification modules matching Table 4 of the joint manuscript). All `294` baseline Lean modules, `reviewer/AXIOMS-LOCK.txt`, `lean/SHA256SUMS.txt` (`294/294`), and root `SHA256SUMS.txt` (`327/327`) remain byte-for-byte identical to the audited `2026-12-14` baseline record preserved below.

> **Historical Pre-Release Notice (2026-12-14):** Private joint working repository (`https://github.com/kpcpark/deficit2-choice-threshold.git`, branch `main`). Not public and not tagged `v1.0.0` pending coauthor reproduction and sign-off.

## 1. Audited Commit, Provenance & Toolchain Pin

- **Verified Source Tree Commit SHA (`main`):** `12ee66894d7c8d4a229172dc30dd4a95d0e04f27` (`330` tracked files; `0` build artifacts tracked; `SHA256SUMS.txt` `327/327 OK`; `lean/SHA256SUMS.txt` `294/294 OK`).
- **Audit Date:** `2026-12-14` (KST / `2026-12-13` UTC).
- **Host Environment:** Windows x86_64 (`i5-9400F` 6C/6T, 16 GB RAM, CPU-only).
- **Lean Toolchain:** `Lean (version 4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)` / `Lake version 5.0.0-src+819816b` (`lean/lean-toolchain`: `leanprover/lean4:v4.33.1`).
- **Mathlib Pin:** `0df444a360eaa60ab8c11dca51a86af692955474` (`lean/lakefile.toml`, `lean/lake-manifest.json`; prebuilt cache fetched via `lake exe cache get`: `8,689` cached files decompressed in `221.3s`, zero Mathlib source compilation).
- **Upstream References & Attribution Preserved:**
  - Original problem statement & canonical construction: Allagan, Bobga Jr., Pereyra, Ngwane, Gao, `arXiv:2612.00371v1` (§8, Conjecture 8.1).
  - Yoon-Jong Lee companion (`Type T`/`Type S` + strengthened `Omega_S` residual): `kpcpark/bipartite-choice-threshold@b9f1a6c6117eb2aa4eee74e20d4cdba672a55579`, Zenodo Version DOI `10.5281/zenodo.24837339` (Concept DOI `10.5281/zenodo.24837338`, MIT license in `lean/LICENSE-Lee-MIT`).
  - XILONAI frozen independent-review package: `XILONAI-Conjecture-8-1-Review-Package-3.zip` (archive SHA-256 `f205b769336722abdb4f1a13c703f81882222d29b586ec305663c519ae4dceec`, initial extraction `SHA256SUMS.txt` verified `327/327 OK` prior to merge), Zenodo DOI `10.5281/zenodo.25126731`.
  - Mathlib4 license preserved in `lean/LICENSE-Mathlib-Apache`.

## 2. Exact Merged Source Changes over Frozen Review Package

1. **Restored all 9 pure-kernel Type S proofs (0 `native_decide` in `BipartiteChoice.*`):**
   - `lean/BipartiteChoice/TypeSCert1.lean`: `certS_B_all_s0_eq := rfl`
   - `lean/BipartiteChoice/TypeSCert2.lean`: `certS_s0_q1_canon := rfl`
   - `lean/BipartiteChoice/TypeSCert3.lean`: `certS_s0_q2_canon := rfl`
   - `lean/BipartiteChoice/TypeSCert4.lean`: `certS_s0_q3_canon := rfl`
   - `lean/BipartiteChoice/TypeSCert5.lean`: `certS_s0_q4_canon := rfl`
   - `lean/BipartiteChoice/TypeSCert6.lean`: `certS_nos0_a_canon := rfl`
   - `lean/BipartiteChoice/TypeSCert7.lean`: `certS_nos0_b_canon := rfl`
   - `lean/BipartiteChoice/TypeSCert8.lean`: `certS_nos0_c_canon := rfl`
   - `lean/BipartiteChoice/TypeSCertMain.lean`: `certS_l1_slack_exact := by decide` (with finite `set_option maxRecDepth 10000 in`, without `maxHeartbeats 0`).
2. **Merged strengthened `Omega_S` residual theorems & `v1.0.0` compatibility while preserving XILONAI Lean 4.33.1 adaptations:**
   - `lean/BipartiteChoice/TypeSCertMain.lean`: added `certS_l1_slack_nonneg`, `avgOrbitBPoly_certS_fCompactB_nonneg`, `F_univ_ge_two_fifths` alongside `F_univ_ge_residual` (preserving `norm_num at h ⊢; linarith only [h]`).
   - `lean/BipartiteChoice/TypeS.lean`: added `Psi_suppS5_ge_two_fifths` alongside `Psi_suppS5_ge_residual` (preserving `exact zero_le_one`, `maxHeartbeats 2500000`, explicit `add_nonneg`/`mul_nonneg`, `nlinarith only [...]`).
   - `lean/BipartiteChoice/TypeSBridge.lean`: merged `Psi_suppSr_ge_two_fifths`, `witnessTypeS_inPr5`, `witnessTypeS_psi`, `mainTheoremCTypeS_proved`, `typeS_weight_ge_p_sq`, `OmegaS_ge_residual`, `eleven_sixteenths_pConst_lt_residual`, and `typeS_weight_ge_residual` alongside `Psi_suppSr_ge_residual`, preserving XILONAI's `pad5_valid` and `pad5_preserves_weight` verbatim.
3. **Synchronized reviewer lock and checksum manifests:**
   - `reviewer/AXIOMS-LOCK.txt`: updated from `225` lines (`3 x 75`) to `198` lines (`3 x 66`, exact removal of the 9 Type S `native_decide` axioms across all 3 audited headline theorems, 0 added lines).
   - `lean/SHA256SUMS.txt` (`294/294 OK`) and `SHA256SUMS.txt` (`327/327 OK`): updated for the modified files.

## 3. Exact Commands Executed

```powershell
# 1. Fetch prebuilt Mathlib4 cache for pinned commit 0df444a360eaa60ab8c11dca51a86af692955474
Set-Location <repo-root>\lean
lean --version
lake --version
lake exe cache get

# 2. Clean from-source rebuild of all 294 modules in lean/MODULES.txt into fresh lean/.proof/
#    (DAG max_workers=3 for light modules; strictly serial 1-worker exclusive execution for
#     TypeT, TypeSCert, TypeSCertEngine, TypeSCert1..8, TypeSCertMain, TypeS, TypeSBridge
#     to avoid 16 GB RAM OOM, with Windows os.pathsep ';' in LEAN_PATH.)
Remove-Item -Recurse -Force .proof -ErrorAction SilentlyContinue
# Executed per module: lean -R . -o .proof/<mod>.olean <mod>.lean

# 3. Reviewer harness & negative controls (Windows ';' LEAN_PATH equivalent of reviewer/run-review.sh)
#    Compiled reviewer/CanonicalSharpBoundary.lean, reviewer/CanonicalPublishedStatement.lean,
#    and reviewer/CanonicalReviewerCheck.lean into reviewer/.review-olean/;
#    verified exact match against reviewer/AXIOMS-LOCK.txt;
#    ran negative controls reviewer/CanonicalRejectWrong.lean and reviewer/CanonicalRejectForeignAxiom.lean.

# 4. Direct Lean.collectAxioms audit on all 23 Type S theorems in BipartiteChoice.TypeSBridge
#    (stdin script importing BipartiteChoice.TypeSBridge and Lean.Util.CollectAxioms).

# 5. Checksum manifests and optional exact-arithmetic cross-checks
#    Verified SHA256SUMS.txt (327/327 OK) and lean/SHA256SUMS.txt (294/294 OK).
#    Ran arithmetic/certificat_tip_C.py (rc=0, passed=true) and arithmetic/replay_bernstein.py (rc=0, passed=true).
```

*(On Linux/macOS, `bash reproduce.sh` performs the same checksum check, `lake exe cache get`, serial `lean/replay.sh`, and `reviewer/run-review.sh` end-to-end.)*

## 4. Clean From-Source Rebuild Summary (`294/294 OK`)

- **Overall Result:** `COMPLETE 294/294 modules in 5568.7s (92.81m)` (`rc=0`, `0` errors, `0` OOMs).
- **Strictly Serial Exclusive Modules (14/14 `rc=0`):**

| Build Order | Module | Mode | Wall Time |
| :--- | :--- | :--- | :--- |
| `269/294` | `BipartiteChoice.TypeT` | `SERIAL` | `53.07s` |
| `270/294` | `BipartiteChoice.TypeSCert` | `SERIAL` | `34.17s` |
| `271/294` | `BipartiteChoice.TypeSCertEngine` | `SERIAL` | `125.66s` |
| `272/294` | `BipartiteChoice.TypeSCert1` | `SERIAL` | `121.17s` |
| `273/294` | `BipartiteChoice.TypeSCert2` | `SERIAL` | `161.59s` |
| `274/294` | `BipartiteChoice.TypeSCert3` | `SERIAL` | `164.02s` |
| `275/294` | `BipartiteChoice.TypeSCert4` | `SERIAL` | `167.88s` |
| `276/294` | `BipartiteChoice.TypeSCert5` | `SERIAL` | `167.92s` |
| `277/294` | `BipartiteChoice.TypeSCert6` | `SERIAL` | `151.73s` |
| `278/294` | `BipartiteChoice.TypeSCert7` | `SERIAL` | `123.84s` |
| `279/294` | `BipartiteChoice.TypeSCert8` | `SERIAL` | `105.70s` |
| `280/294` | `BipartiteChoice.TypeSCertMain` | `SERIAL` | `31.11s` |
| `281/294` | `BipartiteChoice.TypeS` | `SERIAL` | `39.05s` |
| `282/294` | `BipartiteChoice.TypeSBridge` | `SERIAL` | `16.94s` |

- **Top 15 Slowest Modules Overall:**

| Module | Mode | Wall Time |
| :--- | :--- | :--- |
| `CheckSuffix13` | `DAG` | `793.28s` |
| `FiniteSFast6` | `DAG` | `433.80s` |
| `CheckCut12` | `DAG` | `420.92s` |
| `Pairs15` | `DAG` | `338.59s` |
| `PairChunk17_7` | `DAG` | `313.75s` |
| `PairChunk17_8` | `DAG` | `311.48s` |
| `PairChunk17_6` | `DAG` | `286.72s` |
| `FiniteSHorner7` | `DAG` | `272.69s` |
| `PairChunk17_9` | `DAG` | `261.07s` |
| `PairChunk17_5` | `DAG` | `238.90s` |
| `PairChunk17_4` | `DAG` | `185.58s` |
| `PairChunk17_10` | `DAG` | `184.57s` |
| `BipartiteChoice.TypeSCert5` | `SERIAL` | `167.92s` |
| `BipartiteChoice.TypeSCert4` | `SERIAL` | `167.88s` |
| `BipartiteChoice.TypeSCert3` | `SERIAL` | `164.02s` |

## 5. Headline Theorem Axiom Audit & Negative Controls (`0 sorryAx`, `63 native_decide`)

### 5.1 Verbatim `CanonicalReviewerCheck` Audit Summary

```text
AUDIT-OK XILONAI.DeficitFocus.graph_optimality_8_1 axioms=66
AUDIT-OK XILONAI.DeficitFocus.published_conjecture_8_1 axioms=66
AUDIT-OK XILONAI.Reviewer.exact_edge_boundary axioms=66
SUMMARY XILONAI.DeficitFocus.graph_optimality_8_1: total=66, std=3, native_decide=63, other=[]
SUMMARY XILONAI.DeficitFocus.published_conjecture_8_1: total=66, std=3, native_decide=63, other=[]
SUMMARY XILONAI.Reviewer.exact_edge_boundary: total=66, std=3, native_decide=63, other=[]
```

- **Standard Lean Axioms (`3`):** `Classical.choice`, `Quot.sound`, `propext`.
- **`sorryAx` Count:** `0`.
- **Unexpected / Foreign Axioms:** `0`.
- **Reviewer Lock Diff (`reviewer/AXIOMS-LOCK.txt` vs `.review-run/axioms.txt`):** `0` differing lines (`198/198` exact match).

### 5.2 Negative Controls (`PASS`)

- `reviewer/CanonicalRejectWrong.lean`: exited `rc=1` (rejected wrong threshold claim `BipartiteChoice.U2 6 = 21039` with `is false`).
- `reviewer/CanonicalRejectForeignAxiom.lean`: exited `rc=1` (rejected `unexpected axiom in contamination_probe: xilon_intentionally_unauthorised`).

### 5.3 Eliminated `native_decide` Axioms (`9` Removed, `72 -> 63`)

- `BipartiteChoice.certS_B_all_s0_eq._native.native_decide.ax_1_1`
- `BipartiteChoice.certS_s0_q1_canon._native.native_decide.ax_1_1`
- `BipartiteChoice.certS_s0_q2_canon._native.native_decide.ax_1_1`
- `BipartiteChoice.certS_s0_q3_canon._native.native_decide.ax_1_1`
- `BipartiteChoice.certS_s0_q4_canon._native.native_decide.ax_1_1`
- `BipartiteChoice.certS_nos0_a_canon._native.native_decide.ax_1_1`
- `BipartiteChoice.certS_nos0_b_canon._native.native_decide.ax_1_1`
- `BipartiteChoice.certS_nos0_c_canon._native.native_decide.ax_1_1`
- `BipartiteChoice.certS_l1_slack_exact._native.native_decide.ax_1_1`

### 5.4 Remaining `native_decide` Axioms (`63`, Strictly Inside XILONAI Modules)

 1. `XILONAI.FiniteS.finiteS6_numeric_fast._native.native_decide.ax_1_1`
 2. `XILONAI.FiniteS.finiteS7_horner._native.native_decide.ax_1_1`
 3. `XILONAI.FiniteT.checkT6._native.native_decide.ax_1_1`
 4. `XILONAI.FiniteT.checkT7._native.native_decide.ax_1_1`
 5. `XILONAI.FiniteT.checkT8._native.native_decide.ax_1_1`
 6. `XILONAI.FiniteTypeC.check6._native.native_decide.ax_1_1`
 7. `XILONAI.FiniteTypeC.check7._native.native_decide.ax_1_1`
 8. `XILONAI.FiniteTypeC.check8._native.native_decide.ax_1_1`
 9. `XILONAI.FiniteTypeC.checkCut10._native.native_decide.ax_1_1`
10. `XILONAI.FiniteTypeC.checkCut11._native.native_decide.ax_1_1`
11. `XILONAI.FiniteTypeC.checkCut12._native.native_decide.ax_1_1`
12. `XILONAI.FiniteTypeC.checkCut9._native.native_decide.ax_1_1`
13. `XILONAI.FiniteTypeC.checkSuffix13._native.native_decide.ax_1_1`
14. `XILONAI.FiniteTypeC.checked_table._native.native_decide.ax_1_1`
15. `XILONAI.FiniteTypeC.pairChunk16_0._native.native_decide.ax_1_1`
16. `XILONAI.FiniteTypeC.pairChunk16_1._native.native_decide.ax_1_1`
17. `XILONAI.FiniteTypeC.pairChunk16_10._native.native_decide.ax_1_1`
18. `XILONAI.FiniteTypeC.pairChunk16_11._native.native_decide.ax_1_1`
19. `XILONAI.FiniteTypeC.pairChunk16_12._native.native_decide.ax_1_1`
20. `XILONAI.FiniteTypeC.pairChunk16_13._native.native_decide.ax_1_1`
21. `XILONAI.FiniteTypeC.pairChunk16_14._native.native_decide.ax_1_1`
22. `XILONAI.FiniteTypeC.pairChunk16_15._native.native_decide.ax_1_1`
23. `XILONAI.FiniteTypeC.pairChunk16_16._native.native_decide.ax_1_1`
24. `XILONAI.FiniteTypeC.pairChunk16_2._native.native_decide.ax_1_1`
25. `XILONAI.FiniteTypeC.pairChunk16_3._native.native_decide.ax_1_1`
26. `XILONAI.FiniteTypeC.pairChunk16_4._native.native_decide.ax_1_1`
27. `XILONAI.FiniteTypeC.pairChunk16_5._native.native_decide.ax_1_1`
28. `XILONAI.FiniteTypeC.pairChunk16_6._native.native_decide.ax_1_1`
29. `XILONAI.FiniteTypeC.pairChunk16_7._native.native_decide.ax_1_1`
30. `XILONAI.FiniteTypeC.pairChunk16_8._native.native_decide.ax_1_1`
31. `XILONAI.FiniteTypeC.pairChunk16_9._native.native_decide.ax_1_1`
32. `XILONAI.FiniteTypeC.pairChunk17_0._native.native_decide.ax_1_1`
33. `XILONAI.FiniteTypeC.pairChunk17_1._native.native_decide.ax_1_1`
34. `XILONAI.FiniteTypeC.pairChunk17_10._native.native_decide.ax_1_1`
35. `XILONAI.FiniteTypeC.pairChunk17_11._native.native_decide.ax_1_1`
36. `XILONAI.FiniteTypeC.pairChunk17_12._native.native_decide.ax_1_1`
37. `XILONAI.FiniteTypeC.pairChunk17_13._native.native_decide.ax_1_1`
38. `XILONAI.FiniteTypeC.pairChunk17_14._native.native_decide.ax_1_1`
39. `XILONAI.FiniteTypeC.pairChunk17_15._native.native_decide.ax_1_1`
40. `XILONAI.FiniteTypeC.pairChunk17_16._native.native_decide.ax_1_1`
41. `XILONAI.FiniteTypeC.pairChunk17_17._native.native_decide.ax_1_1`
42. `XILONAI.FiniteTypeC.pairChunk17_2._native.native_decide.ax_1_1`
43. `XILONAI.FiniteTypeC.pairChunk17_3._native.native_decide.ax_1_1`
44. `XILONAI.FiniteTypeC.pairChunk17_4._native.native_decide.ax_1_1`
45. `XILONAI.FiniteTypeC.pairChunk17_5._native.native_decide.ax_1_1`
46. `XILONAI.FiniteTypeC.pairChunk17_6._native.native_decide.ax_1_1`
47. `XILONAI.FiniteTypeC.pairChunk17_7._native.native_decide.ax_1_1`
48. `XILONAI.FiniteTypeC.pairChunk17_8._native.native_decide.ax_1_1`
49. `XILONAI.FiniteTypeC.pairChunk17_9._native.native_decide.ax_1_1`
50. `XILONAI.FiniteTypeC.pairs14._native.native_decide.ax_1_1`
51. `XILONAI.FiniteTypeC.pairs15._native.native_decide.ax_1_1`
52. `XILONAI.FiniteTypeC.restore14._native.native_decide.ax_1_1`
53. `XILONAI.FiniteTypeC.restore15._native.native_decide.ax_1_1`
54. `XILONAI.FiniteTypeC.restore16._native.native_decide.ax_1_1`
55. `XILONAI.FiniteTypeC.restore17._native.native_decide.ax_1_1`
56. `XilonIntegrated.verify_children._native.native_decide.ax_1_1`
57. `XilonIntegrated.verify_s18._native.native_decide.ax_1_1`
58. `XilonIntegrated.verify_s19._native.native_decide.ax_1_1`
59. `XilonIntegrated.verify_s20._native.native_decide.ax_1_1`
60. `XilonIntegrated.verify_s21._native.native_decide.ax_1_1`
61. `XilonIntegrated.verify_s22._native.native_decide.ax_1_1`
62. `XilonIntegrated.verify_s23plus._native.native_decide.ax_1_1`
63. `XilonLocal.global_check._native.native_decide.ax_1_1`

## 6. Pure-Kernel Audit of All 23 `BipartiteChoice` Type S Theorems (`0 native_decide`, `0 sorryAx`)

```text
TYPES-AXIOMS BipartiteChoice.certS_B_all_s0_eq: []
TYPES-AXIOMS BipartiteChoice.certS_s0_q1_canon: [propext]
TYPES-AXIOMS BipartiteChoice.certS_s0_q2_canon: [propext]
TYPES-AXIOMS BipartiteChoice.certS_s0_q3_canon: [propext]
TYPES-AXIOMS BipartiteChoice.certS_s0_q4_canon: [propext]
TYPES-AXIOMS BipartiteChoice.certS_nos0_a_canon: [propext]
TYPES-AXIOMS BipartiteChoice.certS_nos0_b_canon: [propext]
TYPES-AXIOMS BipartiteChoice.certS_nos0_c_canon: [propext]
TYPES-AXIOMS BipartiteChoice.certS_l1_slack_exact: [propext]
TYPES-AXIOMS BipartiteChoice.certS_l1_slack_nonneg: [propext, Quot.sound]
TYPES-AXIOMS BipartiteChoice.F_univ_ge_residual: [propext, Classical.choice, Quot.sound]
TYPES-AXIOMS BipartiteChoice.F_univ_ge_two_fifths: [propext, Classical.choice, Quot.sound]
TYPES-AXIOMS BipartiteChoice.Psi_suppS5_ge_residual: [propext, Classical.choice, Quot.sound]
TYPES-AXIOMS BipartiteChoice.Psi_suppS5_ge_two_fifths: [propext, Classical.choice, Quot.sound]
TYPES-AXIOMS BipartiteChoice.Psi_suppSr_ge_residual: [propext, Classical.choice, Quot.sound]
TYPES-AXIOMS BipartiteChoice.Psi_suppSr_ge_two_fifths: [propext, Classical.choice, Quot.sound]
TYPES-AXIOMS BipartiteChoice.OmegaS_ge_residual: [propext, Classical.choice, Quot.sound]
TYPES-AXIOMS BipartiteChoice.eleven_sixteenths_pConst_lt_residual: [propext, Classical.choice, Quot.sound]
TYPES-AXIOMS BipartiteChoice.typeS_weight_ge_residual: [propext, Classical.choice, Quot.sound]
TYPES-AXIOMS BipartiteChoice.typeS_weight_ge_p_sq: [propext, Classical.choice, Quot.sound]
TYPES-AXIOMS BipartiteChoice.mainTheoremCTypeS_proved: [propext, Classical.choice, Quot.sound]
TYPES-AXIOMS BipartiteChoice.pad5_valid: [propext, Classical.choice, Quot.sound]
TYPES-AXIOMS BipartiteChoice.pad5_preserves_weight: [propext, Classical.choice, Quot.sound]
```

## 7. Optional Exact-Arithmetic Cross-Checks (`arithmetic/`)

- `arithmetic/certificat_tip_C.py`: `rc=0`, `"passed": true` (`scale = 100000000`, `s = 18..22` and `>= 23`).
- `arithmetic/replay_bernstein.py`: `rc=0`, `"passed": true` (`scale = 100000000`, `s = 18..22` and `>= 23`).
