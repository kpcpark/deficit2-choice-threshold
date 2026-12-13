import Mathlib.Analysis.Complex.Exponential
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Powerset

/-!
# BipartiteChoice — Module 0: Proof-Free Formal Specification (`BipartiteChoice/Statement.lean`)

**What a human reviewer must check** is isolated in this single proof-free specification file
(Mathlib-only imports, zero local proof imports, zero `theorem`/`lemma`/tactic proofs), defining
the exact mathematical model and headline propositions for:

- Julian Allagan, Benkam Bobga Jr., Kevin Pereyra, Fidele F. Ngwane, Shanzhen Gao,
  *"Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs"*,
  `arXiv:2612.00371v1` (`[math.CO]`, 30 Nov 2026),
  Section 1 (`eq:steps`), Section 2 (`thm:weighted`), Section 3 (`thm:two`, `eq:U2`),
  Section 6 (`lem:matching`, `thm:limit`), Section 7 (`lem:deficitone`, `lem:nu2`, `thm:classa`,
  `eq:supportpoly`, `eq:omegab`, `thm:finitevar`), and Section 8 (`Conjecture 8.2`, `Conjecture 8.3`).

Every downstream proof module imports this file, and `BipartiteChoice/Master.lean` proves the exact
propositions defined here (`Conjecture82Deficit2WeightStatement`, `ChoiceThresholdLimitK2Statement`,
`MainTheoremBTypeTStatement`, `MainTheoremCTypeSStatement`, `NonVacuityAndBenchmarksStatement`,
bundled as `BipartiteChoiceMasterStatement`) using zero `sorry`, zero custom axioms, and zero
`native_decide`.
-/

namespace BipartiteChoice

open Finset

/-! ### 1. Fundamental Constant & Complete Bipartite Choice-Number Threshold (`arXiv:2612.00371v1` §1) -/

/-- The limiting constant `p = 1 - e⁻¹` (`arXiv:2612.00371v1` §1). -/
noncomputable def pConst : ℝ :=
  1 - Real.exp (-1)

/-- Complete bipartite graph `K_{m, n}` is `ℓ`-choosable (`ch(K_{m,n}) ≤ ℓ`):
    every assignment of `ℓ`-element color lists (over `ℕ`, which is countably infinite and
    hence accommodates any finite color alphabet) to the two parts `Fin m` and `Fin n` admits
    a proper list coloring. -/
def IsChoosableBipartite (m n ℓ : ℕ) : Prop :=
  ∀ (L_M : Fin m → Finset ℕ) (L_N : Fin n → Finset ℕ),
    (∀ i : Fin m, (L_M i).card = ℓ) →
    (∀ j : Fin n, (L_N j).card = ℓ) →
    ∃ (c_M : Fin m → ℕ) (c_N : Fin n → ℕ),
      (∀ i : Fin m, c_M i ∈ L_M i) ∧
      (∀ j : Fin n, c_N j ∈ L_N j) ∧
      (∀ (i : Fin m) (j : Fin n), c_M i ≠ c_N j)

/-- Choice-number threshold `t_k(ℓ) := min { n ≥ 1 : ch(K_{ℓ+k, n}) ≥ ℓ + 1 }`
    (`arXiv:2612.00371v1` §1, `eq:steps`). Non-vacuity (`1 ≤ t_k(ℓ) ≤ ℓ^ℓ`) is established
    via Erdős–Rubin–Taylor's non-choosability of `K_{ℓ+k, ℓ^ℓ}`. -/
noncomputable def choiceThreshold (k ℓ : ℕ) : ℕ :=
  sInf { n : ℕ | 1 ≤ n ∧ ¬ IsChoosableBipartite (ℓ + k) n ℓ }

/-! ### 2. Indexed Families, Minimal Hitting Sets, Deficit, Weight & Intersection Graph (§1–§2) -/

section IndexedFamily

variable {α : Type*} [DecidableEq α] {r : ℕ}

/-- Color set `U = ⋃_{i} A_i` of a finite indexed family `A : Fin r → Finset α`. -/
def colorSet (A : Fin r → Finset α) : Finset α :=
  Finset.univ.biUnion A

/-- An indexed family is `s`-uniform iff every list has cardinality `s`. -/
def IsUniform (s : ℕ) (A : Fin r → Finset α) : Prop :=
  ∀ i : Fin r, (A i).card = s

/-- Every list in the indexed family is nonempty. -/
def AllNonempty (A : Fin r → Finset α) : Prop :=
  ∀ i : Fin r, (A i).Nonempty

/-- A hitting set of `A` is a subset `T ⊆ colorSet A` meeting every list `A i` (§1, L117). -/
def IsHittingSet (A : Fin r → Finset α) (T : Finset α) : Prop :=
  T ⊆ colorSet A ∧ ∀ i : Fin r, (T ∩ A i).Nonempty

instance instDecidableIsHittingSet (A : Fin r → Finset α) (T : Finset α) :
    Decidable (IsHittingSet A T) :=
  inferInstanceAs (Decidable (T ⊆ colorSet A ∧ ∀ i : Fin r, (T ∩ A i).Nonempty))

/-- `T` is an inclusion-minimal hitting set of `A` (`T ∈ ℋ(A)`, §1, L118). -/
def IsMinimalHittingSet (A : Fin r → Finset α) (T : Finset α) : Prop :=
  IsHittingSet A T ∧ ∀ T' ∈ T.ssubsets, ¬ IsHittingSet A T'

instance instDecidableIsMinimalHittingSet (A : Fin r → Finset α) (T : Finset α) :
    Decidable (IsMinimalHittingSet A T) :=
  inferInstanceAs (Decidable (IsHittingSet A T ∧ ∀ T' ∈ T.ssubsets, ¬ IsHittingSet A T'))

/-- The finite family `ℋ(A)` of all inclusion-minimal hitting sets of `A`. -/
def minimalHittingSets (A : Fin r → Finset α) : Finset (Finset α) :=
  (colorSet A).powerset.filter (IsMinimalHittingSet A)

/-- Transversal number `τ(A) = min_{T ∈ ℋ(A)} |T|` (§1, L120). -/
noncomputable def tau (A : Fin r → Finset α) : ℕ :=
  sInf { k : ℕ | ∃ T ∈ minimalHittingSets A, T.card = k }

/-- Deficit `δ(A) = |A| - τ(A)` where `|A| = r` counts indexed lists with multiplicity (§1, L122). -/
noncomputable def deficit (A : Fin r → Finset α) : ℕ :=
  r - tau A

/-- Hitting-set weight `W_s(A) = ∑_{T ∈ ℋ(A)} s^{-|T|}` (§1, L127).
    Empty family (`r = 0`) has `ℋ(A) = {∅}` and weight `1`; any family containing an empty
    list has `ℋ(A) = ∅` and weight `0`. -/
noncomputable def hittingWeight (s : ℕ) (A : Fin r → Finset α) : ℝ :=
  ∑ T ∈ minimalHittingSets A, ((s : ℝ) ^ T.card)⁻¹

/-- Intersection graph `I(A)` on list indices `Fin r`: `i ~ j` iff `i ≠ j` and `A i ∩ A j ≠ ∅`
    (§1, L132–133). -/
def intersectionGraph (A : Fin r → Finset α) : SimpleGraph (Fin r) where
  Adj i j := i ≠ j ∧ (A i ∩ A j).Nonempty
  symm := ⟨fun i j h => ⟨h.1.symm, Finset.inter_comm (A i) (A j) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end IndexedFamily

/-- The set of weights `W_s(A)` over all nonempty finite `s`-uniform indexed families (`s ≥ 1`,
    `r ≥ 1`, color alphabet `ℕ`) of deficit at most `k` (§1, L186–188). -/
def uniformWeightsSet (k : ℕ) : Set ℝ :=
  { w : ℝ | ∃ (s r : ℕ) (A : Fin r → Finset ℕ),
      1 ≤ s ∧ 1 ≤ r ∧ IsUniform s A ∧ deficit A ≤ k ∧ w = hittingWeight s A }

/-- Extremal weight constant `Γ_k := inf { W_s(A) : s ≥ 1, r ≥ 1, s-uniform, δ(A) ≤ k }` (§1, L186). -/
noncomputable def Gamma (k : ℕ) : ℝ :=
  sInf (uniformWeightsSet k)

/-! ### 3. Abstract Support Polynomial `Ψ_J`, Full 13-Coord `𝒫_T` (`Ω_T`) & Full `1 ≤ r ≤ 5` `𝒫_r` (`Ω_S`) (§7.1) -/

/-- A subcollection `P` of supports covers `J ⊆ Fin r` iff `J ⊆ ⋃_{S ∈ P} S`. -/
def Covers {r : ℕ} (P : Finset (Finset (Fin r))) (J : Finset (Fin r)) : Prop :=
  J ⊆ P.biUnion id

instance instDecidableCovers {r : ℕ} (P : Finset (Finset (Fin r))) (J : Finset (Fin r)) :
    Decidable (Covers P J) :=
  inferInstanceAs (Decidable (J ⊆ P.biUnion id))

/-- Inclusion-minimal subcollections `P ⊆ S` whose union contains `J` (`𝔐_J`, §7.1, L2348). -/
def minimalCovers {r : ℕ} (S : Finset (Finset (Fin r))) (J : Finset (Fin r)) :
    Finset (Finset (Finset (Fin r))) :=
  S.powerset.filter (fun P => Covers P J ∧ ∀ P' ∈ P.ssubsets, ¬ Covers P' J)

/-- Support polynomial `Ψ_J(x) = ∑_{P ∈ 𝔐_J} ∏_{A ∈ P} x_A` (`arXiv:2612.00371v1` `eq:supportpoly`, L2350). -/
def Psi {r : ℕ} (S : Finset (Finset (Fin r))) (J : Finset (Fin r))
    (x : Finset (Fin r) → ℝ) : ℝ :=
  ∑ P ∈ minimalCovers S J, ∏ A ∈ P, x A

/-- Triangle index set `{0, 1, 2} ⊆ Fin 4` (1-indexed `[3]` in §7.1, L2425). -/
def triSet : Finset (Fin 4) :=
  {0, 1, 2}

/-- Full 13-element Type `T` support collection `𝒮_T = {∅ ≠ S ⊆ Fin 4 : |S ∩ {0,1,2}| ≤ 2}`
    (including singleton `{3}` corresponding to `x_{4}` in §7.1, L2428). -/
def suppT : Finset (Finset (Fin 4)) :=
  (Finset.univ : Finset (Fin 4)).powerset.filter (fun S => S.Nonempty ∧ (S ∩ triSet).card ≤ 2)

/-- Full 13-coordinate Type `T` domain `𝒫_T` (§7.1, L2429–2430): nonnegative weights on `𝒮_T`
    with unit row sums on the triangle `{0, 1, 2}` and row sum `≤ 1` on the partial center `3`. -/
def InPT (x : Finset (Fin 4) → ℝ) : Prop :=
  (∀ S ∈ suppT, 0 ≤ x S) ∧
  (∀ i ∈ triSet, ∑ S ∈ suppT.filter (fun S => i ∈ S), x S = 1) ∧
  (∑ S ∈ suppT.filter (fun S => (3 : Fin 4) ∈ S), x S ≤ 1)

/-- Normalized size `t = ∑_{S ∋ 3} x_S ∈ [0, 1]` of the partial center in `𝒫_T`. -/
def typeT_t (x : Finset (Fin 4) → ℝ) : ℝ :=
  ∑ S ∈ suppT.filter (fun S => (3 : Fin 4) ∈ S), x S

/-- Leaf-overlap fraction `z = 1 - ∑_{S ∋ 3} x_S` in `𝒫_T` (§7.1, L2431). -/
def typeT_z (x : Finset (Fin 4) → ℝ) : ℝ :=
  1 - typeT_t x

/-- Triangle weight `w = Ψ_{{0,1,2}}(x)` on `𝒫_T` (§7.1, L2431). -/
def typeT_w (x : Finset (Fin 4) → ℝ) : ℝ :=
  Psi suppT triSet x

/-- Adjoined weight `v = Ψ_{Fin 4}(x)` on `𝒫_T` (§7.1, L2431). -/
def typeT_v (x : Finset (Fin 4) → ℝ) : ℝ :=
  Psi suppT Finset.univ x

/-- Type `T` variational objective `w + (v - w) e^{-z}` (`eq:omegab`, L2435). -/
noncomputable def typeT_obj (x : Finset (Fin 4) → ℝ) : ℝ :=
  typeT_w x + (typeT_v x - typeT_w x) * Real.exp (-typeT_z x)

/-- Variational constant `Ω_T = inf_{x ∈ 𝒫_T} (w + (v - w) e^{-z})` (`eq:omegab`, L2435). -/
noncomputable def OmegaT : ℝ :=
  sInf { val : ℝ | ∃ x : Finset (Fin 4) → ℝ, InPT x ∧ val = typeT_obj x }

/-- Type `S` support collection `𝒮_r = { S ⊆ Fin r : 1 ≤ |S| ≤ 3 }` (§7.1, L2438). -/
def suppS (r : ℕ) : Finset (Finset (Fin r)) :=
  (Finset.univ : Finset (Fin r)).powerset.filter (fun S => 1 ≤ S.card ∧ S.card ≤ 3)

/-- Type `S` admissible domain `𝒫_r` (`1 ≤ r ≤ 5`, §7.1, L2438–2441): nonnegative weights on `𝒮_r`
    with unit row sums such that every cover of `Fin r` by positive supports has size `≥ r - 2`. -/
def InPr (r : ℕ) (x : Finset (Fin r) → ℝ) : Prop :=
  (∀ S ∈ suppS r, 0 ≤ x S) ∧
  (∀ i : Fin r, ∑ S ∈ (suppS r).filter (fun S => i ∈ S), x S = 1) ∧
  (∀ P : Finset (Finset (Fin r)),
    (∀ S ∈ P, S ∈ suppS r ∧ 0 < x S) →
    Covers P Finset.univ →
    r - 2 ≤ P.card)

/-- Variational constant `Ω_S = inf_{1 ≤ r ≤ 5} inf_{x ∈ 𝒫_r} Ψ_{Fin r}(x)` (§7.1, L2443–2445). -/
noncomputable def OmegaS : ℝ :=
  sInf { val : ℝ | ∃ r : ℕ, 1 ≤ r ∧ r ≤ 5 ∧
    ∃ x : Finset (Fin r) → ℝ, InPr r x ∧ val = Psi (suppS r) Finset.univ x }

/-! ### 4. Canonical Family `ℬ_2(ℓ)`, Exact Benchmarks & Concrete Witnesses (Non-Vacuity) -/

/-- Forced transversal count `N(ℓ, 2) = ℓ^ℓ - 2(ℓ-1)^ℓ + (ℓ-2)^ℓ` (`eq:N`, L151),
    written as `ℓ^ℓ + (ℓ-2)^ℓ - 2(ℓ-1)^ℓ` to prevent `ℕ` subtraction underflow. -/
def N2 (ℓ : ℕ) : ℕ :=
  ℓ ^ ℓ + (ℓ - 2) ^ ℓ - 2 * (ℓ - 1) ^ ℓ

/-- Canonical two-center covering number `U_2(ℓ) = N(ℓ, 2) + ℓ(ℓ-2)^{ℓ-2}` (`eq:U2`, L608). -/
def U2 (ℓ : ℕ) : ℕ :=
  N2 ℓ + ℓ * (ℓ - 2) ^ (ℓ - 2)

/-- Canonical disjoint-center block family `ℬ_2(ℓ)` (`ℓ` disjoint `ℓ`-blocks + `2` disjoint
    transversals, §3, L475–486). -/
def canonicalB2 (ℓ : ℕ) : Fin (ℓ + 2) → Finset ℕ :=
  fun idx =>
    if idx.val < ℓ then
      (Finset.range ℓ).image (fun j => idx.val * ℓ + j)
    else if idx.val = ℓ then
      (Finset.range ℓ).image (fun i => i * ℓ)
    else
      (Finset.range ℓ).image (fun i => i * ℓ + 1)

/-- Benchmark 1 (`Lemma 7.1` triangle minimizer, `s = 4`, `r = 3`, `W_4 = 11/16`, `δ = 1`). -/
def benchTriangle : Fin 3 → Finset ℕ
  | ⟨0, _⟩ => {0, 1, 6, 7}
  | ⟨1, _⟩ => {2, 3, 6, 8}
  | ⟨2, _⟩ => {4, 5, 7, 8}

/-- Benchmark 2 (`Theorem 4.5(i)` `𝒦_{K_4}`, `s = 3`, `r = 4`, `W_3 = 13/27`, `δ = 2`). -/
def benchK4 : Fin 4 → Finset ℕ
  | ⟨0, _⟩ => {0, 1, 2}
  | ⟨1, _⟩ => {0, 3, 4}
  | ⟨2, _⟩ => {1, 3, 5}
  | ⟨3, _⟩ => {2, 4, 5}

/-- Benchmark 3 (`Theorem 4.5(ii)` `𝒦_{G_5'}`, `s = 4`, `r = 5`, `W_4 = 61/128`, `δ = 2`). -/
def benchG5Prime : Fin 5 → Finset ℕ
  | ⟨0, _⟩ => {0, 1, 2, 9}
  | ⟨1, _⟩ => {3, 4, 5, 10}
  | ⟨2, _⟩ => {0, 3, 6, 7}
  | ⟨3, _⟩ => {1, 4, 6, 8}
  | ⟨4, _⟩ => {2, 5, 7, 8}

/-- Benchmark 4 (`Theorem 4.5(iii)` `𝒦_{K_5^∘}`, `s = 5`, `r = 5`, `W_5 = 1451/3125`, `δ = 2`). -/
def benchK5Loop : Fin 5 → Finset ℕ
  | ⟨0, _⟩ => {0, 1, 2, 3, 10}
  | ⟨1, _⟩ => {0, 4, 5, 6, 11}
  | ⟨2, _⟩ => {1, 4, 7, 8, 12}
  | ⟨3, _⟩ => {2, 5, 7, 9, 13}
  | ⟨4, _⟩ => {3, 6, 8, 9, 14}

/-- Exact attaining witness for `Ω_T = (11/16) p` in `𝒫_T`: triangle singletons `1/2`,
    triangle pairs `1/4`, and empty partial center (`z = 1`). -/
noncomputable def witnessTypeT : Finset (Fin 4) → ℝ :=
  fun S =>
    if (3 : Fin 4) ∈ S then 0
    else if S.card = 1 then (1 / 2 : ℝ)
    else if S.card = 2 then (1 / 4 : ℝ)
    else 0

/-- Exact rational witness in `𝒫_5` strictly improving `Ω_S ≤ 1451/3125` to
    `290695477/626166288`: singletons `7/33`, pairs `13/66`, triples `0`. -/
noncomputable def witnessTypeS : Finset (Fin 5) → ℝ :=
  fun S =>
    if S.card = 1 then (7 / 33 : ℝ)
    else if S.card = 2 then (13 / 66 : ℝ)
    else 0

/-! ### 5. Five Headline Proposition Specifications (Definitions Only — Proved in `BipartiteChoice/Master.lean`) -/

/-- **Headline Proposition 1 (Novel — Resolution of `Conjecture 8.2` at `k = 2`):**
    Every nonempty finite `s`-uniform indexed family `A` (`s ≥ 1, r ≥ 1`, over any color type `α`)
    with deficit `δ(A) ≤ 2` satisfies `W_s(A) ≥ (1 - e⁻¹)²`, and `Γ_2 = (1 - e⁻¹)²`. -/
def Conjecture82Deficit2WeightStatement.{u} : Prop :=
  (∀ {α : Type u} [DecidableEq α] {s r : ℕ} (A : Fin r → Finset α),
    1 ≤ s → 1 ≤ r → IsUniform s A → deficit A ≤ 2 →
    pConst ^ 2 ≤ hittingWeight s A) ∧
  Gamma 2 = pConst ^ 2

/-- **Headline Proposition 2 (Novel — Exact Choice-Number Threshold Limit & Infimum at `k = 2`):**
    For `t_2(ℓ) = choiceThreshold 2 ℓ`,
    `lim_{ℓ → ∞} t_2(ℓ) / ℓ^ℓ = inf_{ℓ ≥ 1} t_2(ℓ) / ℓ^ℓ = (1 - e⁻¹)²`,
    and `t_2(ℓ) ≥ (1 - e⁻¹)² ℓ^ℓ` for every `ℓ ≥ 1`. -/
def ChoiceThresholdLimitK2Statement : Prop :=
  Filter.Tendsto (fun ℓ : ℕ => (choiceThreshold 2 ℓ : ℝ) / (ℓ : ℝ) ^ ℓ)
    Filter.atTop (nhds (pConst ^ 2)) ∧
  (⨅ ℓ : { ℓ : ℕ // 1 ≤ ℓ }, (choiceThreshold 2 ℓ.1 : ℝ) / (ℓ.1 : ℝ) ^ ℓ.1) = pConst ^ 2 ∧
  (∀ ℓ : ℕ, 1 ≤ ℓ → pConst ^ 2 * (ℓ : ℝ) ^ ℓ ≤ (choiceThreshold 2 ℓ : ℝ))

/-- **Headline Proposition 3 (Novel — Exact `Ω_T = (11/16)(1 - e⁻¹)` & Global `Conjecture 8.3` on all 13-coord `𝒫_T`):**
    (i) At `x_{3} = 0`, the sharper Padé polynomial bound `(2 + t) v ≥ 2 t w` holds;
    (ii) On all 13-coordinate `𝒫_T`, `v ≥ (1 - e^{-t}) w` (`Conjecture 8.3`);
    (iii) `Ω_T = (11/16)(1 - e⁻¹) > (1 - e⁻¹)²`. -/
def MainTheoremBTypeTStatement : Prop :=
  (∀ x : Finset (Fin 4) → ℝ, InPT x → x {3} = 0 →
    2 * typeT_t x * typeT_w x ≤ (2 + typeT_t x) * typeT_v x) ∧
  (∀ x : Finset (Fin 4) → ℝ, InPT x →
    (1 - Real.exp (-(typeT_t x))) * typeT_w x ≤ typeT_v x) ∧
  (∀ x : Finset (Fin 4) → ℝ, InPT x → (11 / 16 : ℝ) * pConst ≤ typeT_obj x) ∧
  OmegaT = (11 / 16 : ℝ) * pConst ∧
  pConst ^ 2 < OmegaT

/-- **Headline Proposition 4 (Novel — Sharp Bounds on `Ω_S` & Strict Upper-Bound Improvement):**
    `(1 - e⁻¹)² < 2/5 ≤ Ω_S ≤ 290695477/626166288 < 1451/3125`, with `Ψ_{Fin r}(x) ≥ 2/5`
    universally over all `1 ≤ r ≤ 5` and `x ∈ 𝒫_r`. -/
def MainTheoremCTypeSStatement : Prop :=
  pConst ^ 2 < (2 / 5 : ℝ) ∧
  (∀ r : ℕ, 1 ≤ r → r ≤ 5 → ∀ x : Finset (Fin r) → ℝ, InPr r x →
    (2 / 5 : ℝ) ≤ Psi (suppS r) Finset.univ x) ∧
  (2 / 5 : ℝ) ≤ OmegaS ∧
  OmegaS ≤ (290695477 / 626166288 : ℝ) ∧
  (290695477 / 626166288 : ℝ) < (1451 / 3125 : ℝ)

/-- **Headline Proposition 5 (Non-Vacuity & Primary-Source Benchmarks, explicitly attributed):**
    Confirms non-vacuity of `choiceThreshold` (Erdős–Rubin–Taylor `t_k(ℓ) ≤ ℓ^ℓ`), exact
    evaluation of all 4 primary-source benchmarks (`11/16`, `13/27`, `61/128`, `1451/3125`),
    canonical two-center upper bound `t_2(ℓ) ≤ U_2(ℓ)` (`ℓ ≥ 3`), and exact feasibility/values
    of `witnessTypeT` and `witnessTypeS`. -/
def NonVacuityAndBenchmarksStatement : Prop :=
  (∀ k ℓ : ℕ, 1 ≤ ℓ →
    ¬ IsChoosableBipartite (ℓ + k) (ℓ ^ ℓ) ℓ ∧
    1 ≤ choiceThreshold k ℓ ∧
    choiceThreshold k ℓ ≤ ℓ ^ ℓ) ∧
  (IsUniform 4 benchTriangle ∧ deficit benchTriangle = 1 ∧ hittingWeight 4 benchTriangle = 11 / 16) ∧
  (IsUniform 3 benchK4 ∧ deficit benchK4 = 2 ∧ hittingWeight 3 benchK4 = 13 / 27) ∧
  (IsUniform 4 benchG5Prime ∧ deficit benchG5Prime = 2 ∧ hittingWeight 4 benchG5Prime = 61 / 128) ∧
  (IsUniform 5 benchK5Loop ∧ deficit benchK5Loop = 2 ∧ hittingWeight 5 benchK5Loop = 1451 / 3125) ∧
  (∀ ℓ : ℕ, 3 ≤ ℓ →
    IsUniform ℓ (canonicalB2 ℓ) ∧ deficit (canonicalB2 ℓ) = 2 ∧ choiceThreshold 2 ℓ ≤ U2 ℓ) ∧
  (InPT witnessTypeT ∧ typeT_obj witnessTypeT = (11 / 16 : ℝ) * pConst) ∧
  (InPr 5 witnessTypeS ∧ Psi (suppS 5) Finset.univ witnessTypeS = (290695477 / 626166288 : ℝ))

/-- Bundled master specification proved verbatim in `BipartiteChoice/Master.lean`. -/
def BipartiteChoiceMasterStatement.{u} : Prop :=
  Conjecture82Deficit2WeightStatement.{u} ∧
  ChoiceThresholdLimitK2Statement ∧
  MainTheoremBTypeTStatement ∧
  MainTheoremCTypeSStatement ∧
  NonVacuityAndBenchmarksStatement

end BipartiteChoice
