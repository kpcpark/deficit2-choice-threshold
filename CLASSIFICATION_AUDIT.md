# Independent Classification & Strictness Audit (`CLASSIFICATION_AUDIT.md`)

> **Release Status Note (`v1.0.0`, 2026-12-24):** Following coauthor sign-off (`2026-12-23`), branch `classification-audit` (`14d7f48`) was merged cleanly into `main` for the public `v1.0.0` archival release (`294` baseline modules + `11` audited Type C classification modules matching Table 4 of the joint manuscript). All `11` modules under `classification/lean/` and all three provenance packages under `classification/packages/` (`14/14`, `6/6`, `20/20` SHA-256 verified) remain byte-for-byte identical to the audited `2026-12-14` record preserved below. The extended 9,505-module `Audit31` follow-up package is deferred to a separate unscheduled `v1.1.0` release.

> **Historical Branch Notice (2026-12-14):** Experimental audit branch `classification-audit` branched from verified `main` HEAD `e500e57ead838d5855d1f08f97194d4fde2cc062` (source tree `12ee66894d7c8d4a229172dc30dd4a95d0e04f27`). Branch `main` remains untouched as the clean 63-`native_decide` `v1.0.0` threshold candidate; zero files inside `lean/`, `reviewer/`, or `SHA256SUMS.txt` were modified on this branch.

---

## 1. Audited Provenance, Toolchain & Isolation

- **Audit Date:** `2026-12-14` (KST / `2026-12-13` UTC).
- **Base Repository Commit (`main`):** `e500e57ead838d5855d1f08f97194d4fde2cc062` (over verified source tree `12ee66894d7c8d4a229172dc30dd4a95d0e04f27`, Private, untagged).
- **Host Environment:** Windows x86_64 (`i5-9400F` 6C/6T, 16 GB RAM, CPU-only).
- **Lean Toolchain:** `Lean (version 4.33.1, x86_64-w64-windows-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)` (`lean/lean-toolchain`: `leanprover/lean4:v4.33.1`).
- **Mathlib Pin:** `0df444a360eaa60ab8c11dca51a86af692955474` (reused prebuilt `lean/.lake/` cache and `294` verified base `.olean`s in `lean/.proof/` read-only; all `11` additive classification modules compiled serially into isolated gitignored `lean/.proof/classification/` with Windows `;`-delimited `LEAN_PATH`).
- **Source Archives Audited (from XILONAI / Zagor Calin, 2026-12-12):**

| Archive Filename | Size | Archive SHA-256 | Internal `SHA256SUMS.txt` | Archive Safety Checks | Unpacked Provenance Dir |
| :--- | ---: | :--- | :--- | :--- | :--- |
| `XILONAI-audit-42-si-atingere-trei-profiluri.zip` | `31,299 B` | `93c8797ac4d6546485a7bbe8b952176fb97ae8d65c1261efb3fc13550fea3017` | `14/14 OK` | Defender `0` threats · ZIP `0` issues · RCE `0` hits | `classification/packages/audit-42-attainment/` |
| `XILONAI-semnaturi-extremale-Lean.zip` | `9,636 B` | `de8e2550f9f829f16f689789159ec6daf5a4e5ffb588523d79625eacae413f23` | `6/6 OK` | Defender `0` threats · ZIP `0` issues · RCE `0` hits | `classification/packages/extremal-signatures/` |
| `XILONAI-completitudine-invariant-si-completari.zip` | `26,528 B` | `79a393274ada06037ea7c5a263d7b4842081dbb65fd740486ad9960e596c6b74` | `20/20 OK` | Defender `0` threats · ZIP `0` issues · RCE `0` hits | `classification/packages/completeness-and-completions/` |

- **Deduplication & Clean Base Integrity:**
  - The 5 `.lean` files from Archive 1 that overlap `main`'s `lean/` (`CanonicalOptimal.lean`, `E1Construction.lean`, `E2Dual.lean`, `EqualityFilter.lean`, `SpecialDecodeCover.lean`) were verified **byte-for-byte identical** to `main`'s `lean/` and were not duplicated.
  - All cross-archive shared `.lean` files (`TypeCEqualityAbove18.lean`, `TypeCEqualityAll.lean`, `TypeCShape.lean`, `TypeCThresholdShape.lean`) were verified **byte-for-byte identical** across all archives where they appear.
  - The `11` unique additive `.lean` modules are stored once under `classification/lean/` (`0` occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `@[extern`, `implemented_by`, `IO.`, or `System.`).

---

## 2. Serial Build Results (`11/11 OK`, `167.74s` Total, `0` Errors, `0` OOMs)

All 11 modules were compiled strictly serially via `lean -R classification/lean -o lean/.proof/classification/<Mod>.olean classification/lean/<Mod>.lean` with `LEAN_PATH` = `lean/.proof/classification;lean/.proof;<lake env LEAN_PATH>`. Base `.olean` count in `lean/.proof/` remained `294` untouched; `11` new `.olean`s were emitted into `lean/.proof/classification/`.

| Order | Module | Lines | Source SHA-256 (prefix) | Wall Time | Result |
| :---: | :--- | ---: | :--- | ---: | :---: |
| `01/11` | `TypeCShape` | `96` | `7d33a0601d7a` | `15.25s` | `rc=0` |
| `02/11` | `TypeCEqualityAbove18` | `186` | `e0a1b94807e6` | `18.30s` | `rc=0` |
| `03/11` | `TypeCEqualityAll` | `167` | `5d9f341e286d` | `16.40s` | `rc=0` |
| `04/11` | `TypeCStrictOutside` | `19` | `ce009ab389aa` | `15.22s` | `rc=0` |
| `05/11` | `TypeCThresholdShape` | `26` | `23c1d0079dc1` | `15.42s` | `rc=0` |
| `06/11` | `TypeCBaseIso` | `141` | `91d192cfd13a` | `15.34s` | `rc=0` |
| `07/11` | `TypeCBaseIsoThreshold` | `28` | `30bc48bfb727` | `15.27s` | `rc=0` |
| `08/11` | `TypeCGlue` | `193` | `a91ea1cda9ae` | `16.10s` | `rc=0` |
| `09/11` | `TypeCPaletteIso` | `92` | `b673a2494c62` | `15.27s` | `rc=0` |
| `10/11` | `CompletionControl` *(out-of-scope `s=6`)* | `22` | `340d68fc12d1` | `14.94s` | `rc=0` |
| `11/11` | `AttainmentAudit` | `5` | `3c2780cbbc73` | `10.21s` | `rc=0` |

---

## 3. Programmatic `Lean.collectAxioms` Audit (`s >= 6` Base Classification Scope)

Audited directly via `Lean.collectAxioms` (using the same `liftCoreM (Lean.collectAxioms name)` mechanism as `reviewer/CanonicalReviewerCheck.lean`) over `lean/.proof/classification/` + `lean/.proof/`:

### 3.1 Headline Classification, Strictness, Attainment & Isomorphism Theorems (`s >= 6`)

| Theorem | Quantified Scope | Formal Conclusion | Std Axioms | `native_decide` (Live on `main` Base) | `sorryAx` / Foreign |
| :--- | :--- | :--- | :---: | :---: | :---: |
| `XILONAI.LowCollision.type_C_at_threshold_above18` | `s = m+2 >= 18` | `cover.card <= U m` ⇒ `Disjoint A D` ∧ profile in `attainingProfiles` (up to centre swap) | `3` | **`8`** | `0 / 0` |
| `XILONAI.FiniteTypeC.type_C_at_threshold_all` | **`s = m+2 >= 6`** | `cover.card <= U m` ⇒ `Disjoint A D` ∧ profile in `{(0,0,[]), (1,0,[(0,1)]), (1,1,[(0,0)])}` (up to centre swap) | `3` | **`58`** *(see §4)* | `0 / 0` |
| `XILONAI.FiniteTypeC.type_C_strict_outside_attaining` | **`s = m+2 >= 6`** | Not (`Disjoint A D` ∧ attaining profile up to swap) ⇒ **strict** `U m < cover.card` | `3` | **`58`** *(exact same set)* | `0 / 0` |
| `XILONAI.FiniteTypeC.type_C_signature_at_threshold` | **`s = m+2 >= 6`** | `cover.card <= U m` ⇒ `Disjoint A D` ∧ `incidenceSignature B A D ∈ [(0,0), (0,1), (1,0)]` | `3` | **`58`** *(exact same set)* | `0 / 0` |
| `XILONAI.FiniteTypeC.signature_eq_iff_baseAtomIso_at_threshold` | **`s = m+2 >= 6`** | Equal `incidenceSignature` ↔ `BaseAtomIso` (piecewise atom bijections, centre swap allowed) | `3` | **`58`** *(exact same set)* | `0 / 0` |
| `XILONAI.FiniteTypeC.signature_eq_iff_basePaletteIso_at_threshold` | **`s = m+2 >= 6`** | Equal `incidenceSignature` ↔ `BasePaletteIso` (active-colour & block bijections preserving all `B_i, A, D`, centre swap allowed) | `3` | **`58`** *(exact same set)* | `0 / 0` |
| `XILONAI.Transversals.canonical_optimal` *(in `main`)* | **`s = m+2 >= 6`** (`4 <= m`) | Explicit `canonicalRights` has `S.card = U m`, uniform size `s`, hits all `MinHit` | `3` | **`0`** | `0 / 0` |
| `XILONAI.Transversals.e1RightFamily_optimal` *(in `main`)* | **`s = m+2 >= 6`** (`4 <= m`) | Explicit `e1RightFamily` (pendent block) has `S.card = U m`, uniform size `s`, hits all `MinHit` | `3` | **`0`** | `0 / 0` |
| `XILONAI.Transversals.e2RightFamily_optimal` *(in `main`)* | **`s = m+2 >= 6`** (`4 <= m`) | Explicit `e2RightFamily` (isolated block) has `S.card = U m`, uniform size `s`, hits all `MinHit` | `3` | **`0`** | `0 / 0` |

### 3.2 Pure-Kernel Structural & Isomorphism Lemmas (`0 native_decide`, `0 sorryAx`)

Every newly added structural lemma introduces **zero** `native_decide` axioms (standard axioms `[Classical.choice, Quot.sound, propext]` only):

- `XILONAI.FiniteTypeC.signature_from_profile`: `total=3`, `std=3`, `native_decide=0`, `sorryAx=0`
- `XILONAI.FiniteTypeC.incidenceSignature_reindex`: `total=3`, `std=3`, `native_decide=0`, `sorryAx=0`
- `XILONAI.FiniteTypeC.signature_eq_iff_baseAtomIso`: `total=3`, `std=3`, `native_decide=0`, `sorryAx=0`
- `XILONAI.FiniteTypeC.readColor_bijective`: `total=3`, `std=3`, `native_decide=0`, `sorryAx=0`
- `XILONAI.FiniteTypeC.AtomIso.onPalette_preserves`: `total=3`, `std=3`, `native_decide=0`, `sorryAx=0`
- `XILONAI.FiniteTypeC.PaletteIso.signature_eq`: `total=3`, `std=3`, `native_decide=0`, `sorryAx=0`

---

## 4. Exact Reconciliation of `42` (Zagor's Local Log) vs `58` (Live Build on `main` Base)

A critical finding of this independent build is the exact explanation of why Zagor's included `audit.log` reported **`42`** `native_decide` dependencies whereas compiling the **exact same unmodified classification source files** over `main` (`e500e57ead838d5855d1f08f97194d4fde2cc062`, built from `XILONAI-Conjecture-8-1-Review-Package-3.zip`) yields **`58`** `native_decide` dependencies:

1. **Zero new `native_decide` axioms are added by the classification modules.** All four threshold-level classification theorems (`type_C_at_threshold_all`, `type_C_strict_outside_attaining`, `type_C_signature_at_threshold`, `signature_eq_iff_basePaletteIso_at_threshold`) inherit the **exact same 58-axiom set** as `main`'s existing `XILONAI.DeficitFocus.type_C_from_graph` (`|symmetric difference| = 0`).
2. **Exact 1-to-1 diff between Zagor's `42` and `main`'s `58`:**
   - **Intersection (`41` axioms):** Identical across both builds (`check6..8`, `checkCut9..12`, `checkSuffix13`, `checked_table`, `pairs14..15`, `restore14..17`, `pairChunk17_0..17`, `XilonIntegrated.verify_children`, `verify_s18..22`, `verify_s23plus`, `XilonLocal.global_check`).
   - **Only in Zagor's local precompiled `.olean` base (`1` axiom):** `XILONAI.FiniteTypeC.pairs16._native.native_decide.ax_1_1` (the older monolithic `s = 16` pair certificate).
   - **Only in `main` / frozen `Review-Package-3` (`17` axioms):** `XILONAI.FiniteTypeC.pairChunk16_0..16._native.native_decide.ax_1_1`, because `lean/Pairs16.lean` on `main` defines `theorem pairs16 : checkPairs 16 relaxed16 = true := pairs16_from_chunks` using 17 memory-safe chunks.
   - **Exact arithmetic:** `42 - 1 + 17 = 58` (net `+16` axioms solely from `Pairs16` chunking in the frozen review package).
3. **Exact closure to `main`'s `63` `native_decide` count:**
   - `58` Type C (`type_C_at_threshold_all` / `type_C_from_graph`)
   - `+ 3` Type T (`XILONAI.FiniteT.checkT6..8` in `type_T_certified_with_isolated`)
   - `+ 2` Type S (`XILONAI.FiniteS.finiteS6_numeric_fast`, `finiteS7_horner` in `type_S_certified_with_isolated`)
   - `= 63` `native_decide` axioms in `main`'s `published_conjecture_8_1` / `canonical_global_lower` (`0` in `BipartiteChoice.*`).

---

## 5. Exact Scope, Global Strictness Status & Remaining Boundaries

### 5.1 Strictness Across All Branches for `s >= 6`

Direct inspection of `main` alongside `classification/lean/` confirms that **every non-attaining branch already has a formal strict inequality (`<`) for all `s >= 6`**:

- **Low deficit (`deficit <= 1`):** Strict (`<`) in `lean/DeficitFocus.lean` L75 (`low_deficit_strict`, weakened via `.le`).
- **Disconnected split `deficit = 1 + 1`:** Strict (`<`) in `lean/DeficitFocus.lean` L137 (`split_deficit_one_weight`, weakened via `.le`).
- **Connected `deficit = 2`, Type S (`1 <= r <= 5`):** Strict (`<`) in `lean/FiniteSAllMono.lean` (`type_S_certified_with_isolated`, `2` `native_decide`, weakened via `.le` at `CanonicalGlobalLower.lean` L23).
- **Connected `deficit = 2`, Type T (`r >= 5`):** Strict (`<`) in `lean/FiniteTAll.lean` (`type_T_certified_with_isolated`, `3` `native_decide`, weakened via `.le` at `CanonicalGlobalLower.lean` L30).
- **Connected `deficit = 2`, Type C (with isolated blocks absorbed into `B`):** Strict (`<`) outside the 3 attaining profiles `(0,0,[])`, `(1,0,[(0,1)])`, `(1,1,[(0,0)])` (up to centre swap) in `classification/lean/TypeCStrictOutside.lean` (`type_C_strict_outside_attaining`, `58` `native_decide` on `main` base).

### 5.2 Formalization Boundaries Explicitly Preserved (Not Yet Formalized in Lean)

1. **Global `Fin (s+2) → Finset α` classification wrapper:** `type_C_strict_outside_attaining` and `signature_eq_iff_basePaletteIso_at_threshold` are proved on Type C inputs `(B, A, D)`; wiring them together with `focus_on_connected` + strict Type S/T into a single top-level theorem over arbitrary uniform `F : Fin (s+2) → Finset α` with `tau F >= s` has not yet been authored (all building blocks already prove strict `<`).
2. **Concrete model instantiation lemmas:** `canonical_optimal`, `e1RightFamily_optimal`, and `e2RightFamily_optimal` prove `S.card = U m` for any abstract structure satisfying their profile hypotheses (`0` `native_decide`); constructing the explicit `(j, k)` + `{α, δ}` concrete instances and discharging those hypotheses is presented mathematically in `RAPORT.md` §3 rather than as extra Lean defs.
3. **Intrinsic centre-vs-block identification:** `BasePaletteIso` maps blocks to blocks and `{A, D}` to `{A', D'}` (allowing swap). The degree argument (`deg(centre) >= s-1 >= 5 > 2 >= deg(block)` in the intersection graph, ruling out any isomorphism mixing centres with blocks) is proved in prose in `RAPORT-COMPLETITUDINE.md`, not in Lean.
4. **Equivalence to Allagan et al.'s three families:** Pending the explicit definitions from Professor Allagan's manuscript draft *(v1.0.0 update, 2026-12-24: now proved in prose as Theorem 1.2 of the companion joint manuscript for the explicit families `X_0`, `X_1`, `X_2` of Definition 5.2; remains mathematical prose rather than formalized in Lean in `v1.0.0`)*.

---

## 6. Out-of-Scope Optimal-Completion Results (Strictly Separated from `s >= 6` Base Classification)

The following items from `XILONAI-completitudine-invariant-si-completari.zip` concern **right-hand optimal completions** (showing that `incidenceSignature` is complete for base families but NOT for optimal completions) and are strictly separated from the `s >= 6` base-classification audit above:

1. **Lean `s = 6` non-conjugacy control (`classification/lean/CompletionControl.lean`):**
   - Theorem: `XILONAI.Completions.canonical_directions_not_conjugate` (verifies `sixCycle` and `twoPlusFour` on `Fin 6` are not conjugate under any `Equiv (Fin 6) (Fin 6)`).
   - Scope: `s = 6` finite control only.
   - `Lean.collectAxioms` result: `total = 2`, standard axioms `[Quot.sound, propext]`, **`0` `native_decide`**, **`0` `sorryAx`**, `0` foreign axioms.
2. **Exact Python `s = 6` completion verifier (`classification/packages/completeness-and-completions/check-completions.py`):**
   - Executed independently via `uv run --offline --no-project python` (`rc = 0`, stdlib only):
     - `canonical 0`: covers `25,646` minimal targets with `21,038` right lists, direction invariant `[(1,1),(2,1),(3,1),(4,1),(5,1),(0,1)]`
     - `canonical 1`: covers `25,646` minimal targets with `21,038` right lists, direction invariant `[(1,1),(0,1),(3,1),(4,1),(5,1),(2,1)]`
     - `pendent 0`: covers `37,431` minimal targets with `21,038` right lists, special-direction histogram `[8, 248]`
     - `pendent 1`: covers `37,431` minimal targets with `21,038` right lists, special-direction histogram `[8, 248]`
     - `isolated 0`: covers `54,336` minimal targets with `21,038` right lists, special-direction histogram `[8, 248]`
     - `isolated 1`: covers `54,336` minimal targets with `21,038` right lists, special-direction histogram `[8, 248]`
3. **Prose combinatorial completion classification (`RAPORT-COMPLETITUDINE.md`):**
   - General `s >= 6` coordinate-line partition orbit invariants and dual-saturation exhaustiveness arguments for non-canonical completions are mathematical prose only (explicitly marked by Zagor as NOT formalized in Lean).
