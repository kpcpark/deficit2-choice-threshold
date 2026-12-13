import BipartiteChoice.TypeC

/-!
# BipartiteChoice — Module 3a: Sparse Polynomials, Cyclic-61 Bucketed Engine & Support Bridge (`BipartiteChoice/Poly.lean`)

Reusable zero-`native_decide` kernel infrastructure shared by Module 3b (`BipartiteChoice.TypeT`)
and Module 4 (`BipartiteChoice.TypeS`):
1. Structurally recursive base-8 bitpacked sorted `List (ℕ × ℤ)` sparse polynomials (`SPoly`,
   `mergeAdd`, `scalePoly`, `subPoly`, `mulTerm`, `mulPoly`, `evalPoly`, `BoundedPoly`).
2. Cyclic-61 additive-homomorphism bucketed sparse polynomial (`BPoly`) keeping every bucket
   `≤ ~215` terms (`<< 512` `maxRecDepth`) with zero bucket-invariant proofs required for soundness.
3. Universal exact combinatorial bridge `hittingWeight_eq_Psi` (`W_s(A) = Ψ_univ(𝒮, x_A)`) and
   flat private-element characterization `isMinimalCover_iff_private`.
-/

namespace BipartiteChoice

open Finset

/-! ### 1. Reusable Base-8 Bitpacked Sorted `List (ℕ × ℤ)` Sparse Polynomial Engine -/

section SparsePoly

/-- Sparse multivariate integer polynomial stored as a sorted list of `(monom_code, coeff)` pairs,
    where `monom_code = ∑ k, e_k * 8^k` encodes exponents `< 8` so monomial multiplication is `Nat.add`. -/
abbrev SPoly := List (ℕ × ℤ)

/-- Structurally recursive base-8 digit sum over `fuel` digits (zero `WellFounded.fix`). -/
def sumDigitsAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => if n == 0 then 0 else n % 8 + sumDigitsAux k (n / 8)

/-- Total degree of a base-8 bitpacked monomial (supports up to 16 variables, `m < 8^16`). -/
def sumDigits (n : ℕ) : ℕ :=
  sumDigitsAux 16 n

private lemma sumDigitsAux_zero (k : ℕ) : sumDigitsAux k 0 = 0 := by
  cases k <;> rfl

lemma sumDigitsAux_add :
    ∀ (k a b : ℕ), a < 8 ^ k → b < 8 ^ k → sumDigitsAux k a + sumDigitsAux k b < 8 →
      (a + b) < 8 ^ k ∧ sumDigitsAux k (a + b) = sumDigitsAux k a + sumDigitsAux k b := by
  intro k
  induction k with
  | zero =>
    intro a b ha hb _
    have ha0 : a = 0 := by simp at ha; exact ha
    have hb0 : b = 0 := by simp at hb; exact hb
    subst ha0; subst hb0; simp [sumDigitsAux]
  | succ k ih =>
    intro a b ha hb hsd
    by_cases ha0 : a = 0
    · subst ha0; simp [sumDigitsAux_zero, hb]
    by_cases hb0 : b = 0
    · subst hb0; simp [sumDigitsAux_zero, ha]
    have hab : a + b ≠ 0 := by omega
    have hba : (a == 0) = false := Bool.eq_false_iff.mpr (by simpa using ha0)
    have hbb : (b == 0) = false := Bool.eq_false_iff.mpr (by simpa using hb0)
    have hbab : (a + b == 0) = false := Bool.eq_false_iff.mpr (by simpa using hab)
    simp only [sumDigitsAux, hba, hbb, hbab, Bool.false_eq_true, ↓reduceIte] at hsd ⊢
    have hmod_lt : a % 8 + b % 8 < 8 := by omega
    have hmod : (a + b) % 8 = a % 8 + b % 8 := by omega
    have hdiv : (a + b) / 8 = a / 8 + b / 8 := by omega
    have ha' : a / 8 < 8 ^ k := by rw [pow_succ'] at ha; omega
    have hb' : b / 8 < 8 ^ k := by rw [pow_succ'] at hb; omega
    obtain ⟨hlt', hsd'⟩ := ih (a / 8) (b / 8) ha' hb' (by omega)
    constructor
    · rw [pow_succ']; omega
    · rw [hmod, hdiv, hsd']; omega

/-- Structurally recursive monomial evaluation over `fuel` base-8 digits starting at variable `idx`. -/
def evalMonomAux (v : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 1
  | fuel + 1, idx, n =>
    if n == 0 then 1 else (v idx) ^ (n % 8) * evalMonomAux v fuel (idx + 1) (n / 8)

/-- Evaluate a base-8 bitpacked monomial (up to 16 variables) at `v : ℕ → ℝ`. -/
def evalMonom (v : ℕ → ℝ) (m : ℕ) : ℝ :=
  evalMonomAux v 16 0 m

private lemma evalMonomAux_zero (v : ℕ → ℝ) (fuel idx : ℕ) : evalMonomAux v fuel idx 0 = 1 := by
  cases fuel <;> rfl

lemma evalMonom_zero (v : ℕ → ℝ) : evalMonom v 0 = 1 := rfl

private lemma evalMonomAux_add (v : ℕ → ℝ) :
    ∀ (fuel idx a b : ℕ), a < 8 ^ fuel → b < 8 ^ fuel →
      sumDigitsAux fuel a + sumDigitsAux fuel b < 8 →
      evalMonomAux v fuel idx (a + b) = evalMonomAux v fuel idx a * evalMonomAux v fuel idx b := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _; simp [evalMonomAux]
  | succ fuel ih =>
    intro idx a b ha hb hsd
    by_cases ha0 : a = 0
    · subst ha0; simp [evalMonomAux_zero]
    by_cases hb0 : b = 0
    · subst hb0; simp [evalMonomAux_zero]
    have hab : a + b ≠ 0 := by omega
    have hba : (a == 0) = false := Bool.eq_false_iff.mpr (by simpa using ha0)
    have hbb : (b == 0) = false := Bool.eq_false_iff.mpr (by simpa using hb0)
    have hbab : (a + b == 0) = false := Bool.eq_false_iff.mpr (by simpa using hab)
    simp only [sumDigitsAux, hba, hbb, Bool.false_eq_true, ↓reduceIte] at hsd
    simp only [evalMonomAux, hba, hbb, hbab, Bool.false_eq_true, ↓reduceIte]
    have hmod_lt : a % 8 + b % 8 < 8 := by omega
    have hmod : (a + b) % 8 = a % 8 + b % 8 := by omega
    have hdiv : (a + b) / 8 = a / 8 + b / 8 := by omega
    have ha' : a / 8 < 8 ^ fuel := by rw [pow_succ'] at ha; omega
    have hb' : b / 8 < 8 ^ fuel := by rw [pow_succ'] at hb; omega
    rw [hmod, hdiv, ih (idx + 1) (a / 8) (b / 8) ha' hb' (by omega), pow_add]; ring

lemma evalMonom_add (v : ℕ → ℝ) {a b : ℕ} (ha : a < 8 ^ 16) (hb : b < 8 ^ 16)
    (h : sumDigits a + sumDigits b < 8) :
    evalMonom v (a + b) = evalMonom v a * evalMonom v b :=
  evalMonomAux_add v 16 0 a b ha hb h

private lemma evalMonomAux_nonneg {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) :
    ∀ (fuel idx n : ℕ), 0 ≤ evalMonomAux v fuel idx n := by
  intro fuel
  induction fuel with
  | zero => intro _ _; simp [evalMonomAux]
  | succ fuel ih =>
    intro idx n; unfold evalMonomAux; split_ifs
    · norm_num
    · exact mul_nonneg (pow_nonneg (hv idx) _) (ih (idx + 1) (n / 8))

lemma evalMonom_nonneg {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k) (m : ℕ) :
    0 ≤ evalMonom v m :=
  evalMonomAux_nonneg hv 16 0 m

private lemma evalMonomAux_le_one {v : ℕ → ℝ} (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1) :
    ∀ (fuel idx n : ℕ), evalMonomAux v fuel idx n ≤ 1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _; simp [evalMonomAux]
  | succ fuel ih =>
    intro idx n; unfold evalMonomAux; split_ifs
    · norm_num
    · have h1 : (v idx) ^ (n % 8) ≤ 1 := pow_le_one₀ (hv0 idx) (hv1 idx)
      have h2 : evalMonomAux v fuel (idx + 1) (n / 8) ≤ 1 := ih (idx + 1) (n / 8)
      have h2nn : 0 ≤ evalMonomAux v fuel (idx + 1) (n / 8) := evalMonomAux_nonneg hv0 fuel (idx + 1) (n / 8)
      nlinarith [pow_nonneg (hv0 idx) (n % 8)]

lemma evalMonom_le_one {v : ℕ → ℝ} (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1) (m : ℕ) :
    evalMonom v m ≤ 1 :=
  evalMonomAux_le_one hv0 hv1 16 0 m

private lemma evalMonomAux_pow_eight (v : ℕ → ℝ) :
    ∀ (fuel idx j : ℕ), j < fuel → evalMonomAux v fuel idx (8 ^ j) = v (idx + j) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hj; omega
  | succ fuel ih =>
    intro idx j hj
    cases j with
    | zero => simp [evalMonomAux, evalMonomAux_zero]
    | succ j' =>
      have hbeq : (8 ^ (j' + 1) == 0) = false := Bool.eq_false_iff.mpr (by simp)
      simp only [evalMonomAux, hbeq, Bool.false_eq_true, ↓reduceIte]
      have hmod : 8 ^ (j' + 1) % 8 = 0 := by rw [pow_succ]; omega
      have hdiv : 8 ^ (j' + 1) / 8 = 8 ^ j' := by rw [pow_succ, Nat.mul_div_cancel _ (by omega)]
      rw [hmod, hdiv, pow_zero, one_mul, ih (idx + 1) j' (by omega)]
      congr 1; omega

lemma evalMonom_var (v : ℕ → ℝ) {j : ℕ} (hj : j < 16) : evalMonom v (8 ^ j) = v j := by
  have h := evalMonomAux_pow_eight v 16 0 j hj
  simp [evalMonom, h]

/-- Evaluate a sparse polynomial at `v : ℕ → ℝ`. -/
def evalPoly (v : ℕ → ℝ) : SPoly → ℝ
  | [] => 0
  | (m, c) :: rest => (c : ℝ) * evalMonom v m + evalPoly v rest

/-- Total-degree & 16-variable range bound for all terms in a sparse polynomial. -/
def BoundedPoly (d : ℕ) (p : SPoly) : Prop :=
  ∀ t ∈ p, t.1 < 8 ^ 16 ∧ sumDigits t.1 ≤ d

/-- Inner structurally-recursive merge step on `q` (zero `WellFounded.fix`). -/
def mergeAddGo (m₁ : ℕ) (c₁ : ℤ) (p' : SPoly) (recP : SPoly → SPoly) : SPoly → SPoly
  | [] => (m₁, c₁) :: p'
  | (m₂, c₂) :: q' =>
    if m₁ < m₂ then (m₁, c₁) :: recP ((m₂, c₂) :: q')
    else if m₂ < m₁ then (m₂, c₂) :: mergeAddGo m₁ c₁ p' recP q'
    else if c₁ + c₂ == 0 then recP q' else (m₁, c₁ + c₂) :: recP q'

/-- Structurally recursive linear-time merge addition of sorted `SPoly` lists. -/
def mergeAdd : SPoly → SPoly → SPoly
  | [], q => q
  | (m₁, c₁) :: p', q => mergeAddGo m₁ c₁ p' (mergeAdd p') q

private lemma evalPoly_mergeAddGo (v : ℕ → ℝ) (m₁ : ℕ) (c₁ : ℤ) (p' : SPoly)
    (recP : SPoly → SPoly) (hrec : ∀ q, evalPoly v (recP q) = evalPoly v p' + evalPoly v q) :
    ∀ q : SPoly, evalPoly v (mergeAddGo m₁ c₁ p' recP q) =
      (c₁ : ℝ) * evalMonom v m₁ + evalPoly v p' + evalPoly v q := by
  intro q
  induction q with
  | nil => simp [mergeAddGo, evalPoly]
  | cons t q' ih =>
    rcases t with ⟨m₂, c₂⟩
    unfold mergeAddGo
    split_ifs with h1 h2 h3
    · simp only [evalPoly, hrec]; ring
    · simp only [evalPoly, ih]; ring
    · have hm : m₁ = m₂ := by omega
      have hs : c₁ + c₂ = 0 := by simpa using h3
      have hsR : (c₁ : ℝ) + (c₂ : ℝ) = 0 := by exact_mod_cast hs
      rw [hrec]; simp only [evalPoly, hm]
      calc evalPoly v p' + evalPoly v q'
          = ((c₁ : ℝ) + (c₂ : ℝ)) * evalMonom v m₂ + (evalPoly v p' + evalPoly v q') := by rw [hsR]; ring
        _ = _ := by ring
    · have hm : m₁ = m₂ := by omega
      simp only [evalPoly, hrec, hm]; push_cast; ring

lemma evalPoly_mergeAdd (v : ℕ → ℝ) (p q : SPoly) :
    evalPoly v (mergeAdd p q) = evalPoly v p + evalPoly v q := by
  induction p generalizing q with
  | nil => simp [mergeAdd, evalPoly]
  | cons t p' ih =>
    rcases t with ⟨m₁, c₁⟩
    simp only [mergeAdd, evalPoly]
    rw [evalPoly_mergeAddGo v m₁ c₁ p' (mergeAdd p') ih q]

private lemma boundedPoly_mergeAddGo {d : ℕ} {m₁ : ℕ} {c₁ : ℤ} {p' : SPoly}
    {recP : SPoly → SPoly}
    (hm₁ : m₁ < 8 ^ 16 ∧ sumDigits m₁ ≤ d) (hp' : BoundedPoly d p')
    (hrec : ∀ q, BoundedPoly d q → BoundedPoly d (recP q)) :
    ∀ q : SPoly, BoundedPoly d q → BoundedPoly d (mergeAddGo m₁ c₁ p' recP q) := by
  intro q hq
  induction q with
  | nil =>
    intro t ht; simp only [mergeAddGo, List.mem_cons] at ht
    rcases ht with rfl | ht; exact hm₁; exact hp' t ht
  | cons u q' ih =>
    rcases u with ⟨m₂, c₂⟩
    have hm₂ : m₂ < 8 ^ 16 ∧ sumDigits m₂ ≤ d := hq (m₂, c₂) (List.mem_cons_self ..)
    have hq' : BoundedPoly d q' := fun x hx => hq x (List.mem_cons_of_mem _ hx)
    intro t ht; unfold mergeAddGo at ht
    split_ifs at ht with h1 h2 h3
    · rcases List.mem_cons.mp ht with rfl | ht; exact hm₁; exact hrec _ hq t ht
    · rcases List.mem_cons.mp ht with rfl | ht; exact hm₂; exact ih hq' t ht
    · exact hrec q' hq' t ht
    · rcases List.mem_cons.mp ht with rfl | ht; exact hm₁; exact hrec q' hq' t ht

lemma boundedPoly_mergeAdd {d : ℕ} {p q : SPoly} (hp : BoundedPoly d p) (hq : BoundedPoly d q) :
    BoundedPoly d (mergeAdd p q) := by
  induction p generalizing q with
  | nil => simpa [mergeAdd] using hq
  | cons t p' ih =>
    rcases t with ⟨m₁, c₁⟩
    exact boundedPoly_mergeAddGo (hp (m₁, c₁) (List.mem_cons_self ..))
      (fun x hx => hp x (List.mem_cons_of_mem _ hx))
      (fun r hr => ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hr) q hq

/-- Scale a sparse polynomial by an integer `k`. -/
def scalePoly (k : ℤ) (p : SPoly) : SPoly :=
  if k == 0 then [] else p.map (fun t => (t.1, k * t.2))

lemma evalPoly_scalePoly (v : ℕ → ℝ) (k : ℤ) (p : SPoly) :
    evalPoly v (scalePoly k p) = (k : ℝ) * evalPoly v p := by
  by_cases hk : k = 0
  · subst hk; simp [scalePoly, evalPoly]
  · have hbeq : (k == 0) = false := by simp [hk]
    simp only [scalePoly, hbeq, Bool.false_eq_true, ↓reduceIte]
    induction p with
    | nil => simp [evalPoly]
    | cons t rest ih => simp only [List.map_cons, evalPoly, ih]; push_cast; ring

lemma boundedPoly_scalePoly {d : ℕ} (k : ℤ) {p : SPoly} (hp : BoundedPoly d p) :
    BoundedPoly d (scalePoly k p) := by
  unfold scalePoly; split_ifs
  · intro _ h; exact (List.not_mem_nil h).elim
  · intro t ht; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht; exact hp s hs

/-- Subtract sparse polynomials `p - q`. -/
def subPoly (p q : SPoly) : SPoly :=
  mergeAdd p (scalePoly (-1) q)

lemma evalPoly_subPoly (v : ℕ → ℝ) (p q : SPoly) :
    evalPoly v (subPoly p q) = evalPoly v p - evalPoly v q := by
  simp only [subPoly, evalPoly_mergeAdd, evalPoly_scalePoly]; push_cast; ring

/-- Multiply a sparse polynomial by a single term `(m₀, c₀)` (preserving sorted order). -/
def mulTerm (m₀ : ℕ) (c₀ : ℤ) (p : SPoly) : SPoly :=
  if c₀ == 0 then [] else p.map (fun t => (m₀ + t.1, c₀ * t.2))

lemma evalPoly_mulTerm (v : ℕ → ℝ) {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 8)
    {m₀ : ℕ} (hm₀ : m₀ < 8 ^ 16 ∧ sumDigits m₀ ≤ d₁) (c₀ : ℤ) {p : SPoly} (hp : BoundedPoly d₂ p) :
    evalPoly v (mulTerm m₀ c₀ p) = (c₀ : ℝ) * evalMonom v m₀ * evalPoly v p := by
  by_cases hc : c₀ = 0
  · subst hc; simp [mulTerm, evalPoly]
  · have hbeq : (c₀ == 0) = false := by simp [hc]
    simp only [mulTerm, hbeq, Bool.false_eq_true, ↓reduceIte]
    induction p with
    | nil => simp [evalPoly]
    | cons t rest ih =>
      have ht := hp t (List.mem_cons_self ..)
      have hrest : BoundedPoly d₂ rest := fun x hx => hp x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, evalPoly, ih hrest]
      rw [evalMonom_add v hm₀.1 ht.1 (by omega)]
      push_cast; ring

lemma boundedPoly_mulTerm {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 8)
    {m₀ : ℕ} (hm₀ : m₀ < 8 ^ 16 ∧ sumDigits m₀ ≤ d₁) (c₀ : ℤ) {p : SPoly} (hp : BoundedPoly d₂ p) :
    BoundedPoly (d₁ + d₂) (mulTerm m₀ c₀ p) := by
  unfold mulTerm; split_ifs
  · intro _ h; exact (List.not_mem_nil h).elim
  · intro t ht; obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    have hs' := hp s hs
    obtain ⟨hlt, hsum⟩ := sumDigitsAux_add 16 m₀ s.1 hm₀.1 hs'.1
      (by have := hm₀.2; have := hs'.2; unfold sumDigits at *; omega)
    exact ⟨hlt, by change sumDigitsAux 16 (m₀ + s.1) ≤ d₁ + d₂; have := hm₀.2; have := hs'.2; unfold sumDigits at *; omega⟩

/-- Sparse polynomial multiplication by folding `mulTerm` with `mergeAdd`. -/
def mulPoly (p q : SPoly) : SPoly :=
  p.foldl (fun acc t => mergeAdd acc (mulTerm t.1 t.2 q)) []

private lemma evalPoly_mulPoly_foldl (v : ℕ → ℝ) {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 8)
    {p q : SPoly} (hp : BoundedPoly d₁ p) (hq : BoundedPoly d₂ q) (acc : SPoly) :
    evalPoly v (p.foldl (fun a t => mergeAdd a (mulTerm t.1 t.2 q)) acc) =
      evalPoly v acc + evalPoly v p * evalPoly v q := by
  induction p generalizing acc with
  | nil => simp [evalPoly]
  | cons t rest ih =>
    simp only [List.foldl_cons, evalPoly]
    rw [ih (fun x hx => hp x (List.mem_cons_of_mem _ hx))]
    rw [evalPoly_mergeAdd, evalPoly_mulTerm v hd (hp t (List.mem_cons_self ..)) t.2 hq]
    ring

lemma evalPoly_mulPoly (v : ℕ → ℝ) {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 8)
    {p q : SPoly} (hp : BoundedPoly d₁ p) (hq : BoundedPoly d₂ q) :
    evalPoly v (mulPoly p q) = evalPoly v p * evalPoly v q := by
  simpa [mulPoly, evalPoly] using evalPoly_mulPoly_foldl v hd hp hq []

private lemma boundedPoly_mulPoly_foldl {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 8)
    {p q : SPoly} (hp : BoundedPoly d₁ p) (hq : BoundedPoly d₂ q)
    {acc : SPoly} (hacc : BoundedPoly (d₁ + d₂) acc) :
    BoundedPoly (d₁ + d₂) (p.foldl (fun a t => mergeAdd a (mulTerm t.1 t.2 q)) acc) := by
  induction p generalizing acc with
  | nil => exact hacc
  | cons t rest ih =>
    simp only [List.foldl_cons]
    refine ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) ?_
    exact boundedPoly_mergeAdd hacc (boundedPoly_mulTerm hd (hp t (List.mem_cons_self ..)) t.2 hq)

lemma boundedPoly_mulPoly {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 8)
    {p q : SPoly} (hp : BoundedPoly d₁ p) (hq : BoundedPoly d₂ q) :
    BoundedPoly (d₁ + d₂) (mulPoly p q) :=
  boundedPoly_mulPoly_foldl hd hp hq (fun _ h => (List.not_mem_nil h).elim)

/-- Boolean checker that all coefficients in a sparse polynomial are nonnegative. -/
def allCoeffNonneg (p : SPoly) : Bool :=
  p.all (fun t => decide (0 ≤ t.2))

lemma evalPoly_nonneg_of_allCoeffNonneg {v : ℕ → ℝ} (hv : ∀ k, 0 ≤ v k)
    {p : SPoly} (hpos : allCoeffNonneg p = true) :
    0 ≤ evalPoly v p := by
  induction p with
  | nil => simp [evalPoly]
  | cons t rest ih =>
    simp only [allCoeffNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpos
    simp only [evalPoly]
    have hc : (0 : ℝ) ≤ (t.2 : ℝ) := by exact_mod_cast hpos.1
    exact add_nonneg (mul_nonneg hc (evalMonom_nonneg hv t.1)) (ih hpos.2)

/-- Boolean checker for `BoundedPoly d p`. -/
def checkBoundedPoly (d : ℕ) (p : SPoly) : Bool :=
  p.all (fun t => decide (t.1 < 8 ^ 16 ∧ sumDigits t.1 ≤ d))

lemma boundedPoly_of_check {d : ℕ} {p : SPoly} (h : checkBoundedPoly d p = true) :
    BoundedPoly d p := by
  intro t ht
  simp only [checkBoundedPoly, List.all_eq_true, decide_eq_true_eq] at h
  exact h t ht

end SparsePoly

/-! ### 2. Cyclic-61 Bucketed Sparse Polynomials (`BPoly`, Zero `maxRecDepth` for 12k+ Terms) -/

section BucketedPoly

/-- 61-bucket sparse polynomial: `bs` is a list of 61 sorted `SPoly`s (bucket `b` holds `m % 61 = b`).
    Because `(m₀ + m) % 61` is an additive homomorphism, `mulTerm` simply rotates the 61 buckets. -/
abbrev BPoly := List SPoly

def emptyBPoly : BPoly := List.replicate 61 []

def evalBPoly (v : ℕ → ℝ) (bs : BPoly) : ℝ :=
  (bs.map (evalPoly v)).sum

def BoundedBPoly (d : ℕ) (bs : BPoly) : Prop :=
  bs.length = 61 ∧ ∀ p ∈ bs, BoundedPoly d p

def addBPoly (a b : BPoly) : BPoly :=
  List.zipWith mergeAdd a b

def scaleBPoly (k : ℤ) (bs : BPoly) : BPoly :=
  bs.map (scalePoly k)

def subBPoly (a b : BPoly) : BPoly :=
  addBPoly a (scaleBPoly (-1) b)

def rotRight61 (r : ℕ) (bs : BPoly) : BPoly :=
  let k := (61 - r % 61) % 61
  bs.drop k ++ bs.take k

def mulTermBPoly (m₀ : ℕ) (c₀ : ℤ) (bs : BPoly) : BPoly :=
  if c₀ == 0 then emptyBPoly else (rotRight61 m₀ bs).map (mulTerm m₀ c₀)

def mulSPolyBPoly (p : SPoly) (bs : BPoly) : BPoly :=
  p.foldl (fun acc t => addBPoly acc (mulTermBPoly t.1 t.2 bs)) emptyBPoly

def insertIntoBucket (b : ℕ) (m : ℕ) (c : ℤ) : BPoly → BPoly
  | [] => []
  | p :: rest => match b with
    | 0 => mergeAdd p [(m, c)] :: rest
    | b' + 1 => p :: insertIntoBucket b' m c rest

def ofSPoly (p : SPoly) : BPoly :=
  p.foldl (fun acc t => insertIntoBucket (t.1 % 61) t.1 t.2 acc) emptyBPoly

lemma evalBPoly_empty (v : ℕ → ℝ) : evalBPoly v emptyBPoly = 0 := by
  simp [evalBPoly, emptyBPoly, evalPoly]

lemma boundedBPoly_empty (d : ℕ) : BoundedBPoly d emptyBPoly :=
  ⟨by simp [emptyBPoly], fun p hp => by
    have : p = [] := (List.mem_replicate.mp hp).2
    subst this; intro _ h; exact (List.not_mem_nil h).elim⟩

lemma evalBPoly_addBPoly (v : ℕ → ℝ) :
    ∀ {a b : BPoly}, a.length = b.length → evalBPoly v (addBPoly a b) = evalBPoly v a + evalBPoly v b := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp_all [addBPoly, evalBPoly]
  | cons p a' ih =>
    intro b h; cases b with
    | nil => simp at h
    | cons q b' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have hrec := ih h
      simp only [addBPoly, evalBPoly] at hrec ⊢
      simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, evalPoly_mergeAdd, hrec]; ring

lemma boundedBPoly_addBPoly {d : ℕ} {a b : BPoly} (ha : BoundedBPoly d a) (hb : BoundedBPoly d b) :
    BoundedBPoly d (addBPoly a b) := by
  refine ⟨by simp [addBPoly, ha.1, hb.1], ?_⟩
  have go : ∀ (xs ys : BPoly), (∀ p ∈ xs, BoundedPoly d p) → (∀ q ∈ ys, BoundedPoly d q) →
      ∀ r ∈ List.zipWith mergeAdd xs ys, BoundedPoly d r := by
    intro xs; induction xs with
    | nil => intro ys _ _ r hr; simp at hr
    | cons x xs' ih =>
      intro ys hxs hys r hr; cases ys with
      | nil => simp at hr
      | cons y ys' =>
        simp only [List.zipWith_cons_cons, List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact boundedPoly_mergeAdd (hxs x (List.mem_cons_self ..)) (hys y (List.mem_cons_self ..))
        · exact ih ys' (fun u hu => hxs u (List.mem_cons_of_mem _ hu))
            (fun u hu => hys u (List.mem_cons_of_mem _ hu)) r hr
  exact go a b ha.2 hb.2

lemma evalBPoly_scaleBPoly (v : ℕ → ℝ) (k : ℤ) (bs : BPoly) :
    evalBPoly v (scaleBPoly k bs) = (k : ℝ) * evalBPoly v bs := by
  induction bs with
  | nil => simp [scaleBPoly, evalBPoly]
  | cons p rest ih =>
    simp only [scaleBPoly, List.map_cons, evalBPoly, List.sum_cons, evalPoly_scalePoly] at ih ⊢
    rw [ih]; ring

lemma boundedBPoly_scaleBPoly {d : ℕ} (k : ℤ) {bs : BPoly} (hbs : BoundedBPoly d bs) :
    BoundedBPoly d (scaleBPoly k bs) :=
  ⟨by simp [scaleBPoly, hbs.1], fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact boundedPoly_scalePoly k (hbs.2 q hq)⟩

lemma evalBPoly_subBPoly (v : ℕ → ℝ) {a b : BPoly} (h : a.length = b.length) :
    evalBPoly v (subBPoly a b) = evalBPoly v a - evalBPoly v b := by
  unfold subBPoly
  rw [evalBPoly_addBPoly v (by simp [scaleBPoly, h]), evalBPoly_scaleBPoly]
  push_cast; ring

lemma evalBPoly_rotRight61 (v : ℕ → ℝ) (r : ℕ) (bs : BPoly) :
    evalBPoly v (rotRight61 r bs) = evalBPoly v bs := by
  unfold rotRight61 evalBPoly
  rw [List.map_append, List.sum_append, add_comm, ← List.sum_append, ← List.map_append,
      List.take_append_drop]

lemma boundedBPoly_rotRight61 {d : ℕ} (r : ℕ) {bs : BPoly} (hbs : BoundedBPoly d bs) :
    BoundedBPoly d (rotRight61 r bs) := by
  unfold rotRight61
  refine ⟨by rw [List.length_append, List.length_drop, List.length_take, hbs.1]; omega, fun p hp => ?_⟩
  rcases List.mem_append.mp hp with h1 | h2
  · exact hbs.2 p (List.mem_of_mem_drop h1)
  · exact hbs.2 p (List.mem_of_mem_take h2)

lemma evalBPoly_mulTermBPoly (v : ℕ → ℝ) {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 8)
    {m₀ : ℕ} (hm₀ : m₀ < 8 ^ 16 ∧ sumDigits m₀ ≤ d₁) (c₀ : ℤ)
    {bs : BPoly} (hbs : BoundedBPoly d₂ bs) :
    evalBPoly v (mulTermBPoly m₀ c₀ bs) = (c₀ : ℝ) * evalMonom v m₀ * evalBPoly v bs := by
  by_cases hc : c₀ = 0
  · subst hc; simp [mulTermBPoly, evalBPoly_empty]
  · have hbeq : (c₀ == 0) = false := by simp [hc]
    simp only [mulTermBPoly, hbeq, Bool.false_eq_true, ↓reduceIte]
    have hrot := boundedBPoly_rotRight61 m₀ hbs
    have hgo : ∀ (xs : BPoly), (∀ p ∈ xs, BoundedPoly d₂ p) →
        evalBPoly v (xs.map (mulTerm m₀ c₀)) = (c₀ : ℝ) * evalMonom v m₀ * evalBPoly v xs := by
      intro xs; induction xs with
      | nil => intro _; simp [evalBPoly]
      | cons p rest ih =>
        intro hxs
        simp only [List.map_cons, evalBPoly, List.sum_cons] at ih ⊢
        rw [evalPoly_mulTerm v hd hm₀ c₀ (hxs p (List.mem_cons_self ..)),
            ih (fun q hq => hxs q (List.mem_cons_of_mem _ hq))]; ring
    rw [hgo _ hrot.2, evalBPoly_rotRight61]

lemma boundedBPoly_mulTermBPoly {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 8)
    {m₀ : ℕ} (hm₀ : m₀ < 8 ^ 16 ∧ sumDigits m₀ ≤ d₁) (c₀ : ℤ)
    {bs : BPoly} (hbs : BoundedBPoly d₂ bs) :
    BoundedBPoly (d₁ + d₂) (mulTermBPoly m₀ c₀ bs) := by
  unfold mulTermBPoly; split_ifs
  · exact boundedBPoly_empty _
  · have hrot := boundedBPoly_rotRight61 m₀ hbs
    exact ⟨by simp [hrot.1], fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact boundedPoly_mulTerm hd hm₀ c₀ (hrot.2 q hq)⟩

lemma boundedBPoly_mulSPolyBPoly {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 8)
    {p : SPoly} (hp : BoundedPoly d₁ p) {bs : BPoly} (hbs : BoundedBPoly d₂ bs) :
    BoundedBPoly (d₁ + d₂) (mulSPolyBPoly p bs) := by
  have go : ∀ (xs : SPoly) (acc : BPoly), BoundedPoly d₁ xs → BoundedBPoly (d₁ + d₂) acc →
      BoundedBPoly (d₁ + d₂) (xs.foldl (fun a t => addBPoly a (mulTermBPoly t.1 t.2 bs)) acc) := by
    intro xs; induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons t rest ih =>
      intro acc hxs hacc
      exact ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
        (boundedBPoly_addBPoly hacc (boundedBPoly_mulTermBPoly hd (hxs t (List.mem_cons_self ..)) t.2 hbs))
  exact go p emptyBPoly hp (boundedBPoly_empty _)

lemma evalBPoly_mulSPolyBPoly (v : ℕ → ℝ) {d₁ d₂ : ℕ} (hd : d₁ + d₂ < 8)
    {p : SPoly} (hp : BoundedPoly d₁ p) {bs : BPoly} (hbs : BoundedBPoly d₂ bs) :
    evalBPoly v (mulSPolyBPoly p bs) = evalPoly v p * evalBPoly v bs := by
  have go : ∀ (xs : SPoly) (acc : BPoly), BoundedPoly d₁ xs → acc.length = 61 →
      evalBPoly v (xs.foldl (fun a t => addBPoly a (mulTermBPoly t.1 t.2 bs)) acc) =
        evalBPoly v acc + evalPoly v xs * evalBPoly v bs := by
    intro xs; induction xs with
    | nil => intro acc _ _; simp [evalPoly]
    | cons t rest ih =>
      intro acc hxs hlen
      have hmt := boundedBPoly_mulTermBPoly hd (hxs t (List.mem_cons_self ..)) t.2 hbs
      simp only [List.foldl_cons, evalPoly]
      rw [ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx)) (by simp [addBPoly, hlen, hmt.1]),
          evalBPoly_addBPoly v (by rw [hlen, hmt.1]),
          evalBPoly_mulTermBPoly v hd (hxs t (List.mem_cons_self ..)) t.2 hbs]; ring
  simpa [mulSPolyBPoly, evalBPoly_empty] using go p emptyBPoly hp (by simp [emptyBPoly])

private lemma insertIntoBucket_len (b m : ℕ) (c : ℤ) (bs : BPoly) :
    (insertIntoBucket b m c bs).length = bs.length := by
  induction bs generalizing b with
  | nil => simp [insertIntoBucket]
  | cons p rest ih => cases b <;> simp [insertIntoBucket, ih]

private lemma evalBPoly_insertIntoBucket (v : ℕ → ℝ) (b m : ℕ) (c : ℤ) (bs : BPoly) (hb : b < bs.length) :
    evalBPoly v (insertIntoBucket b m c bs) = evalBPoly v bs + (c : ℝ) * evalMonom v m := by
  induction bs generalizing b with
  | nil => simp at hb
  | cons p rest ih =>
    cases b with
    | zero =>
      simp only [insertIntoBucket, evalBPoly, List.map_cons, List.sum_cons, evalPoly_mergeAdd, evalPoly]
      ring
    | succ b' =>
      simp only [List.length_cons] at hb
      simp only [insertIntoBucket, evalBPoly, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih b' (by omega)]; ring

private lemma boundedBPoly_insertIntoBucket {d : ℕ} (b : ℕ) {m : ℕ} (hm : m < 8 ^ 16 ∧ sumDigits m ≤ d)
    (c : ℤ) {bs : BPoly} (hbs : BoundedBPoly d bs) :
    BoundedBPoly d (insertIntoBucket b m c bs) := by
  refine ⟨by rw [insertIntoBucket_len, hbs.1], ?_⟩
  have go : ∀ (xs : BPoly) (k : ℕ), (∀ p ∈ xs, BoundedPoly d p) →
      ∀ q ∈ insertIntoBucket k m c xs, BoundedPoly d q := by
    intro xs; induction xs with
    | nil => intro _ _ q hq; simp [insertIntoBucket] at hq
    | cons p rest ih =>
      intro k hxs q hq; cases k with
      | zero =>
        simp only [insertIntoBucket, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact boundedPoly_mergeAdd (hxs p (List.mem_cons_self ..)) (fun t ht => by
            have := List.mem_singleton.mp ht; subst this; exact hm)
        · exact hxs q (List.mem_cons_of_mem _ hq)
      | succ k' =>
        simp only [insertIntoBucket, List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact hxs _ (List.mem_cons_self ..)
        · exact ih k' (fun r hr => hxs r (List.mem_cons_of_mem _ hr)) q hq
  exact go bs b hbs.2

lemma boundedBPoly_ofSPoly {d : ℕ} {p : SPoly} (hp : BoundedPoly d p) :
    BoundedBPoly d (ofSPoly p) := by
  have go : ∀ (xs : SPoly) (acc : BPoly), BoundedPoly d xs → BoundedBPoly d acc →
      BoundedBPoly d (xs.foldl (fun a t => insertIntoBucket (t.1 % 61) t.1 t.2 a) acc) := by
    intro xs; induction xs with
    | nil => intro acc _ hacc; exact hacc
    | cons t rest ih =>
      intro acc hxs hacc
      exact ih _ (fun x hx => hxs x (List.mem_cons_of_mem _ hx))
        (boundedBPoly_insertIntoBucket _ (hxs t (List.mem_cons_self ..)) t.2 hacc)
  exact go p emptyBPoly hp (boundedBPoly_empty _)

lemma evalBPoly_ofSPoly (v : ℕ → ℝ) (p : SPoly) :
    evalBPoly v (ofSPoly p) = evalPoly v p := by
  have go : ∀ (xs : SPoly) (acc : BPoly), acc.length = 61 →
      evalBPoly v (xs.foldl (fun a t => insertIntoBucket (t.1 % 61) t.1 t.2 a) acc) =
        evalBPoly v acc + evalPoly v xs := by
    intro xs; induction xs with
    | nil => intro acc _; simp [evalPoly]
    | cons t rest ih =>
      intro acc hlen
      simp only [List.foldl_cons, evalPoly]
      rw [ih _ (by rw [insertIntoBucket_len, hlen]),
          evalBPoly_insertIntoBucket v (t.1 % 61) t.1 t.2 acc (by rw [hlen]; exact Nat.mod_lt _ (by omega))]
      ring
  simpa [ofSPoly, evalBPoly_empty] using go p emptyBPoly (by simp [emptyBPoly])

end BucketedPoly

/-! ### 3. Reusable Combinatorial Support-Polynomial Bridge & Flat Minimal-Cover API -/

section SupportBridge

variable {α : Type*} [DecidableEq α]

/-- Support of color `c` in indexed family `A : Fin r → Finset α`. -/
def colorSupp {r : ℕ} (A : Fin r → Finset α) (c : α) : Finset (Fin r) :=
  Finset.univ.filter (fun i => c ∈ A i)

/-- Color class of colors in `colorSet A` having exact support `S`. -/
def suppClass {r : ℕ} (A : Fin r → Finset α) (S : Finset (Fin r)) : Finset α :=
  (colorSet A).filter (fun c => colorSupp A c = S)

/-- Normalized support weight `x_A(S) = |{c ∈ U(A) : supp(c) = S}| / s`. -/
noncomputable def supportWeights {r : ℕ} (s : ℕ) (A : Fin r → Finset α)
    (S : Finset (Fin r)) : ℝ :=
  ((suppClass A S).card : ℝ) / (s : ℝ)

lemma colorSupp_nonempty_of_mem_colorSet {r : ℕ} {A : Fin r → Finset α} {c : α}
    (hc : c ∈ colorSet A) : (colorSupp A c).Nonempty := by
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hc
  exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩

lemma supportWeights_nonneg {r : ℕ} (s : ℕ) (A : Fin r → Finset α) (S : Finset (Fin r)) :
    0 ≤ supportWeights s A S := by
  unfold supportWeights; positivity

lemma supportWeights_row_sum {r s : ℕ} (A : Fin r → Finset α)
    (𝒮 : Finset (Finset (Fin r))) (hS : ∀ c ∈ colorSet A, colorSupp A c ∈ 𝒮) (i : Fin r) :
    ∑ S ∈ 𝒮.filter (fun S => i ∈ S), supportWeights s A S = ((A i).card : ℝ) / (s : ℝ) := by
  unfold supportWeights
  simp only [div_eq_mul_inv, ← Finset.sum_mul]; congr 1
  have hpart : A i = (𝒮.filter (fun S => i ∈ S)).biUnion (suppClass A) := by
    ext c; simp only [mem_biUnion, suppClass, mem_filter]
    constructor
    · intro hc
      have hcU : c ∈ colorSet A := mem_biUnion.mpr ⟨i, mem_univ i, hc⟩
      exact ⟨colorSupp A c, ⟨hS c hcU, mem_filter.mpr ⟨mem_univ i, hc⟩⟩, hcU, rfl⟩
    · rintro ⟨S, ⟨_, hiS⟩, _, hEq⟩
      rw [← hEq] at hiS; exact (mem_filter.mp hiS).2
  have hdisj : Set.PairwiseDisjoint (↑(𝒮.filter (fun S => i ∈ S)) : Set (Finset (Fin r)))
      (suppClass A) := by
    intro S₁ _ S₂ _ hne
    change Disjoint (suppClass A S₁) (suppClass A S₂)
    rw [Finset.disjoint_left]; intro c hc1 hc2
    exact hne ((mem_filter.mp hc1).2.symm.trans (mem_filter.mp hc2).2)
  rw [hpart, card_biUnion hdisj]; push_cast; rfl

lemma supportWeights_row_sum_eq_one {r s : ℕ} (hs : 1 ≤ s) (A : Fin r → Finset α)
    (hU : IsUniform s A) (𝒮 : Finset (Finset (Fin r)))
    (hS : ∀ c ∈ colorSet A, colorSupp A c ∈ 𝒮) (i : Fin r) :
    ∑ S ∈ 𝒮.filter (fun S => i ∈ S), supportWeights s A S = 1 := by
  rw [supportWeights_row_sum A 𝒮 hS i, hU i, div_self (by positivity)]

/-- Flat private-element characterization of minimal covers (eliminates `Finset.ssubsets`). -/
lemma isMinimalCover_iff_private {r : ℕ} {S : Finset (Finset (Fin r))}
    {J : Finset (Fin r)} {Q : Finset (Finset (Fin r))} :
    Q ∈ minimalCovers S J ↔
      Q ⊆ S ∧ (∀ j ∈ J, ∃ A ∈ Q, j ∈ A) ∧
      (∀ A ∈ Q, ∃ j ∈ J, j ∈ A ∧ ∀ B ∈ Q, B ≠ A → j ∉ B) := by
  unfold minimalCovers Covers
  simp only [mem_filter, mem_powerset, Finset.subset_iff, mem_biUnion, id_eq]
  constructor
  · rintro ⟨hsub, hcov, hmin⟩
    refine ⟨hsub, hcov, fun A hAQ => ?_⟩
    have hnot := hmin (Q.erase A) (mem_ssubsets.mpr (erase_ssubset hAQ))
    push Not at hnot
    obtain ⟨j, hjJ, hjnot⟩ := hnot
    obtain ⟨B, hBQ, hjB⟩ := hcov hjJ
    have hBA : B = A := by
      by_contra hne; exact hjnot B (mem_erase.mpr ⟨hne, hBQ⟩) hjB
    subst hBA
    exact ⟨j, hjJ, hjB, fun B' hB'Q hne hjB' => hjnot B' (mem_erase.mpr ⟨hne, hB'Q⟩) hjB'⟩
  · rintro ⟨hsub, hcov, hpriv⟩
    refine ⟨hsub, hcov, fun P' hP' hcP' => ?_⟩
    have hss : P' ⊂ Q := mem_ssubsets.mp hP'
    obtain ⟨A, hAQ, hAnot⟩ := Finset.exists_of_ssubset hss
    obtain ⟨j, hjJ, _, hjuniq⟩ := hpriv A hAQ
    obtain ⟨B, hBP', hjB⟩ := hcP' hjJ
    have hBA : B ≠ A := fun heq => hAnot (heq ▸ hBP')
    exact hjuniq B (hss.subset hBP') hBA hjB

/-- **Universal Exact Support-Polynomial Bridge (`arXiv:2612.00371v1` §7.1):**
    For any indexed family `A : Fin r → Finset α`, `1 ≤ s`, and support superset `𝒮` containing
    every realized color support `colorSupp A c`, `W_s(A) = Ψ_univ(𝒮, x_A)`. -/
theorem hittingWeight_eq_Psi {r s : ℕ} (hs : 1 ≤ s) (A : Fin r → Finset α)
    (𝒮 : Finset (Finset (Fin r))) (hS : ∀ c ∈ colorSet A, colorSupp A c ∈ 𝒮) :
    hittingWeight s A = Psi 𝒮 Finset.univ (supportWeights s A) := by
  unfold hittingWeight Psi
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have himg_mem : ∀ T ∈ minimalHittingSets A, T.image (colorSupp A) ∈ minimalCovers 𝒮 Finset.univ := by
    intro T hT
    have hmin := (mem_minimalHittingSets.mp hT)
    have hpriv := isMinimalHittingSet_iff_private.mp hmin
    have hsub : T.image (colorSupp A) ⊆ 𝒮 := by
      intro S hSm; obtain ⟨c, hcT, rfl⟩ := mem_image.mp hSm
      exact hS c (hmin.1.1 hcT)
    have hcov : Covers (T.image (colorSupp A)) Finset.univ := by
      intro i _; obtain ⟨c, hc⟩ := hmin.1.2 i
      exact mem_biUnion.mpr ⟨colorSupp A c, mem_image.mpr ⟨c, (mem_inter.mp hc).1, rfl⟩,
        mem_filter.mpr ⟨mem_univ i, (mem_inter.mp hc).2⟩⟩
    have hminP : ∀ P' ∈ (T.image (colorSupp A)).ssubsets, ¬ Covers P' Finset.univ := by
      intro P' hP' hcP'
      obtain ⟨hsubP', hneP'⟩ := mem_ssubsets.mp hP'
      have hdiff : ((T.image (colorSupp A)) \ P').Nonempty := sdiff_nonempty.mpr hneP'
      obtain ⟨S₀, hS₀⟩ := hdiff
      obtain ⟨hS₀in, hS₀not⟩ := mem_sdiff.mp hS₀
      obtain ⟨c₀, hc₀T, rfl⟩ := mem_image.mp hS₀in
      obtain ⟨i₀, hi₀⟩ := hpriv.2 c₀ hc₀T
      obtain ⟨S₁, hS₁in, hi₀S₁⟩ := mem_biUnion.mp (hcP' (mem_univ i₀))
      obtain ⟨c₁, hc₁T, rfl⟩ := mem_image.mp (hsubP' hS₁in)
      have hc₁A : c₁ ∈ A i₀ := (mem_filter.mp hi₀S₁).2
      have hceq : c₁ = c₀ := mem_singleton.mp (hi₀ ▸ mem_inter.mpr ⟨hc₁T, hc₁A⟩)
      exact hS₀not (hceq ▸ hS₁in)
    exact mem_filter.mpr ⟨mem_powerset.mpr hsub, hcov, hminP⟩
  have hcard_eq : ∀ T ∈ minimalHittingSets A, (T.image (colorSupp A)).card = T.card := by
    intro T hT
    have hpriv := isMinimalHittingSet_iff_private.mp (mem_minimalHittingSets.mp hT)
    refine card_image_of_injOn (fun c₁ hc₁ c₂ hc₂ heq => ?_)
    obtain ⟨i₁, hi₁⟩ := hpriv.2 c₁ hc₁
    have hc₁A : c₁ ∈ A i₁ := (mem_inter.mp (hi₁.symm ▸ mem_singleton_self c₁)).2
    have hi₁_in : i₁ ∈ colorSupp A c₁ := mem_filter.mpr ⟨mem_univ i₁, hc₁A⟩
    rw [heq] at hi₁_in
    have hc₂A : c₂ ∈ A i₁ := (mem_filter.mp hi₁_in).2
    exact (mem_singleton.mp (hi₁ ▸ mem_inter.mpr ⟨hc₂, hc₂A⟩)).symm
  rw [← Finset.sum_fiberwise_of_maps_to himg_mem]
  refine Finset.sum_congr rfl (fun P hP => ?_)
  have hP_card : ∀ T ∈ (minimalHittingSets A).filter (fun T => T.image (colorSupp A) = P),
      ((s : ℝ) ^ T.card)⁻¹ = ((s : ℝ) ^ P.card)⁻¹ := by
    intro T hT; obtain ⟨hTm, hTeq⟩ := mem_filter.mp hT
    rw [← hTeq, hcard_eq T hTm]
  rw [Finset.sum_congr rfl hP_card, Finset.sum_const, nsmul_eq_mul]
  let fib := (minimalHittingSets A).filter (fun T => T.image (colorSupp A) = P)
  have hfib_card : fib.card = ∏ S ∈ P, (suppClass A S).card := by
    have hpi_card : (Fintype.piFinset (fun S : P => suppClass A S.1)).card =
        ∏ S ∈ P, (suppClass A S).card := by
      rw [Fintype.card_piFinset]
      exact Finset.prod_coe_sort P (fun S => (suppClass A S).card)
    rw [← hpi_card]; symm
    refine Finset.card_bij (fun (f : (S : P) → α) _ => Finset.univ.image f) ?_ ?_ ?_
    · intro f hf
      have hfS : ∀ S : P, f S ∈ suppClass A S.1 := fun S => (Fintype.mem_piFinset.mp hf) S
      have hsupp : ∀ S : P, colorSupp A (f S) = S.1 := fun S => (mem_filter.mp (hfS S)).2
      have hinj : Function.Injective f := fun S₁ S₂ h => Subtype.ext (by rw [← hsupp S₁, ← hsupp S₂, h])
      have himg : (Finset.univ.image f).image (colorSupp A) = P := by
        ext S; simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨_, ⟨S', rfl⟩, rfl⟩; rw [hsupp S']; exact S'.2
        · intro hSP; exact ⟨f ⟨S, hSP⟩, ⟨⟨S, hSP⟩, rfl⟩, hsupp ⟨S, hSP⟩⟩
      have hP_filt := mem_filter.mp hP
      have hhit : IsHittingSet A (Finset.univ.image f) := by
        refine ⟨?_, fun i => ?_⟩
        · intro c hc; obtain ⟨S, _, rfl⟩ := mem_image.mp hc; exact (mem_filter.mp (hfS S)).1
        · obtain ⟨S, hSP, hiS⟩ := mem_biUnion.mp (hP_filt.2.1 (mem_univ i))
          refine ⟨f ⟨S, hSP⟩, mem_inter.mpr ⟨mem_image.mpr ⟨⟨S, hSP⟩, mem_univ _, rfl⟩, ?_⟩⟩
          have hS_eq : colorSupp A (f ⟨S, hSP⟩) = S := hsupp ⟨S, hSP⟩
          change i ∈ S at hiS; rw [← hS_eq] at hiS; exact (mem_filter.mp hiS).2
      have hminT : IsMinimalHittingSet A (Finset.univ.image f) := by
        refine ⟨hhit, fun T' hT' hhit' => ?_⟩
        have hT'ss : T' ⊂ Finset.univ.image f := mem_ssubsets.mp hT'
        have hP'sub : T'.image (colorSupp A) ⊆ P := by
          rw [← himg]; exact image_subset_image hT'ss.subset
        have hP'ne : T'.image (colorSupp A) ≠ P := by
          intro heq
          have hcard' : T'.card < (Finset.univ.image f).card := card_lt_card hT'ss
          have hPcard : P.card = (Finset.univ.image f).card := by
            rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
          have : P.card ≤ T'.card := heq ▸ card_image_le
          omega
        have hcov' : Covers (T'.image (colorSupp A)) Finset.univ := by
          intro i _; obtain ⟨c, hc⟩ := hhit'.2 i
          exact mem_biUnion.mpr ⟨colorSupp A c, mem_image.mpr ⟨c, (mem_inter.mp hc).1, rfl⟩,
            mem_filter.mpr ⟨mem_univ i, (mem_inter.mp hc).2⟩⟩
        exact hP_filt.2.2 (T'.image (colorSupp A))
          (mem_ssubsets.mpr (Finset.ssubset_iff_subset_ne.mpr ⟨hP'sub, hP'ne⟩)) hcov'
      exact mem_filter.mpr ⟨mem_minimalHittingSets.mpr hminT, himg⟩
    · intro f₁ hf₁ f₂ hf₂ heq
      funext S
      have h1 : f₁ S ∈ Finset.univ.image f₂ := heq ▸ mem_image.mpr ⟨S, mem_univ S, rfl⟩
      obtain ⟨S₂, _, hEq2⟩ := mem_image.mp h1
      have hs1 : colorSupp A (f₁ S) = S.1 := (mem_filter.mp ((Fintype.mem_piFinset.mp hf₁) S)).2
      have hs2 : colorSupp A (f₂ S₂) = S₂.1 := (mem_filter.mp ((Fintype.mem_piFinset.mp hf₂) S₂)).2
      have hS : S₂ = S := Subtype.ext (by rw [← hs2, hEq2, hs1])
      subst hS; exact hEq2.symm
    · intro T hT
      obtain ⟨hTm, hTeq⟩ := mem_filter.mp hT
      have hpriv := isMinimalHittingSet_iff_private.mp (mem_minimalHittingSets.mp hTm)
      have hex : ∀ S : P, ∃ c ∈ T, colorSupp A c = S.1 := by
        intro S; have hS' : S.1 ∈ T.image (colorSupp A) := hTeq.symm ▸ S.2
        exact mem_image.mp hS'
      choose f hfT hfsupp using hex
      refine ⟨f, Fintype.mem_piFinset.mpr (fun S =>
        mem_filter.mpr ⟨(mem_minimalHittingSets.mp hTm).1.1 (hfT S), hfsupp S⟩), ?_⟩
      ext c; simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨S, rfl⟩; exact hfT S
      · intro hcT
        have hSc : colorSupp A c ∈ P := hTeq ▸ mem_image.mpr ⟨c, hcT, rfl⟩
        refine ⟨⟨colorSupp A c, hSc⟩, ?_⟩
        have h1 := hfT ⟨colorSupp A c, hSc⟩
        have h2 : colorSupp A (f ⟨colorSupp A c, hSc⟩) = colorSupp A c := hfsupp ⟨colorSupp A c, hSc⟩
        obtain ⟨i, hi⟩ := hpriv.2 c hcT
        have hcA : c ∈ A i := (mem_inter.mp (hi.symm ▸ mem_singleton_self c)).2
        have hi_in : i ∈ colorSupp A c := mem_filter.mpr ⟨mem_univ i, hcA⟩
        rw [← h2] at hi_in
        exact mem_singleton.mp (hi ▸ mem_inter.mpr ⟨h1, (mem_filter.mp hi_in).2⟩)
  rw [hfib_card]
  unfold supportWeights
  rw [Finset.prod_div_distrib, Finset.prod_const, div_eq_mul_inv]
  push_cast; rfl

end SupportBridge

end BipartiteChoice
