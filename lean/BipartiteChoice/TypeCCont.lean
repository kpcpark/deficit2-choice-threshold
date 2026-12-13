import BipartiteChoice.Core

/-!
# BipartiteChoice — Module 2a: Continuous Type `C` Optimization & Delayed-Freeze Loop (`BipartiteChoice/TypeCCont.lean`)

Continuous analytic core of `Theorem 7.7` (`thm:classa`) from `arXiv:2612.00371v1`
(Allagan et al., 30 Nov 2026), using a finite-step delayed-freeze optimization loop:
- Exact overlap reduction (`reduceOverlap`, `overlap_reduction_list`, `eq:classa2`, zero derivatives).
- Exact quadratic light-block splitting (`split_light_block_le`) and at-most-one non-light block
  (`at_most_one_nonlight`, `light_of_heavy_other`).
- Pure Taylor/algebra evaluation `Φ(e^{-a}, e^{-b}) ≥ p²` (`phi_exp_ge_p_sq`, zero calculus).
- Explicit `Option BlockData` delayed-freeze finite-step loop (`N = ⌈8 / ε²⌉`) finished via
  `le_of_forall_pos_le_add` (`wTilde_ge_p_sq`), plus the `c ≤ 0` algebraic branch
  (`classa_bound_of_c_nonpos`).
-/

namespace BipartiteChoice

open Finset

/-! ### 1. Continuous Block Data, Overlap Reduction & Light-Block Splitting -/

section ContinuousTypeC

/-- Normalized block intersection data `(α, β, γ, ρ)` with nonnegative entries summing to `1`. -/
structure BlockData where
  α : ℝ
  β : ℝ
  γ : ℝ
  ρ : ℝ
  hα : 0 ≤ α
  hβ : 0 ≤ β
  hγ : 0 ≤ γ
  hρ : 0 ≤ ρ
  hsum : α + β + γ + ρ = 1

namespace BlockData

def x (d : BlockData) : ℝ := d.α + d.γ
def y (d : BlockData) : ℝ := d.β + d.γ
def mass (d : BlockData) : ℝ := d.x + d.y

lemma x_nonneg (d : BlockData) : 0 ≤ d.x := add_nonneg d.hα d.hγ
lemma y_nonneg (d : BlockData) : 0 ≤ d.y := add_nonneg d.hβ d.hγ
lemma mass_nonneg (d : BlockData) : 0 ≤ d.mass := add_nonneg d.x_nonneg d.y_nonneg
lemma x_le_one (d : BlockData) : d.x ≤ 1 := by unfold x; linarith [d.hβ, d.hρ, d.hsum]
lemma y_le_one (d : BlockData) : d.y ≤ 1 := by unfold y; linarith [d.hα, d.hρ, d.hsum]

lemma one_sub_x_mul_one_sub_y (d : BlockData) :
    (1 - d.x) * (1 - d.y) = d.ρ + d.α * d.β - d.γ * d.ρ := by
  unfold x y
  have h1 : 1 - (d.α + d.γ) = d.β + d.ρ := by linarith [d.hsum]
  have h2 : 1 - (d.β + d.γ) = d.α + d.ρ := by linarith [d.hsum]
  have h3 : d.α + d.β + d.ρ = 1 - d.γ := by linarith [d.hsum]
  calc (1 - (d.α + d.γ)) * (1 - (d.β + d.γ))
      = (d.β + d.ρ) * (d.α + d.ρ) := by rw [h1, h2]
    _ = d.ρ * (d.α + d.β + d.ρ) + d.α * d.β := by ring
    _ = d.ρ * (1 - d.γ) + d.α * d.β := by rw [h3]
    _ = d.ρ + d.α * d.β - d.γ * d.ρ := by ring

/-- Overlap reduction: lower `γ` to `max 0 (x + y - 1)` preserving `(x, y)` and achieving `γ' ρ' = 0`. -/
def reduceOverlap (d : BlockData) : BlockData where
  α := d.x - max 0 (d.x + d.y - 1)
  β := d.y - max 0 (d.x + d.y - 1)
  γ := max 0 (d.x + d.y - 1)
  ρ := 1 - d.x - d.y + max 0 (d.x + d.y - 1)
  hα := by
    unfold x y; rcases le_total 0 (d.α + d.γ + (d.β + d.γ) - 1) with h | h
    · rw [max_eq_right h]; linarith [d.hα, d.hρ, d.hsum]
    · rw [max_eq_left h]; linarith [d.hα, d.hγ]
  hβ := by
    unfold x y; rcases le_total 0 (d.α + d.γ + (d.β + d.γ) - 1) with h | h
    · rw [max_eq_right h]; linarith [d.hβ, d.hρ, d.hsum]
    · rw [max_eq_left h]; linarith [d.hβ, d.hγ]
  hγ := le_max_left _ _
  hρ := by
    rcases le_total 0 (d.x + d.y - 1) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  hsum := by ring

lemma reduceOverlap_x (d : BlockData) : (d.reduceOverlap).x = d.x := by
  simp only [x, reduceOverlap]; ring

lemma reduceOverlap_y (d : BlockData) : (d.reduceOverlap).y = d.y := by
  simp only [y, reduceOverlap]; ring

lemma reduceOverlap_γ_le (d : BlockData) : (d.reduceOverlap).γ ≤ d.γ := by
  unfold reduceOverlap x y; dsimp
  apply max_le d.hγ; linarith [d.hρ, d.hsum]

lemma reduceOverlap_γ_mul_ρ (d : BlockData) : (d.reduceOverlap).γ * (d.reduceOverlap).ρ = 0 := by
  unfold reduceOverlap; dsimp
  rcases le_total 0 (d.x + d.y - 1) with h | h
  · rw [max_eq_right h]; ring
  · rw [max_eq_left h]; ring

/-- Split a `γ = 0` block into two identical halves `(α/2, β/2, 0, 1 - (α+β)/2)`. -/
noncomputable def halfBlock (d : BlockData) (hγ0 : d.γ = 0) : BlockData where
  α := d.α / 2
  β := d.β / 2
  γ := 0
  ρ := 1 - (d.α + d.β) / 2
  hα := by linarith [d.hα]
  hβ := by linarith [d.hβ]
  hγ := le_rfl
  hρ := by linarith [d.hρ, d.hsum, hγ0]
  hsum := by ring

end BlockData

def listA (L : List BlockData) : ℝ := (L.map BlockData.x).sum
def listB (L : List BlockData) : ℝ := (L.map BlockData.y).sum
def listPA (L : List BlockData) : ℝ := (L.map (fun d => 1 - d.x)).prod
def listPD (L : List BlockData) : ℝ := (L.map (fun d => 1 - d.y)).prod
def listP0 (L : List BlockData) : ℝ := (L.map BlockData.ρ).prod

def listE : List BlockData → ℝ
  | [] => 0
  | d :: rest => d.α * d.β * listP0 rest + d.ρ * listE rest

def wTilde (a b c : ℝ) (L : List BlockData) : ℝ :=
  1 - a * listPA L - b * listPD L + c * (listP0 L + listE L)

lemma listA_nonneg (L : List BlockData) : 0 ≤ listA L := by
  induction L with
  | nil => simp [listA]
  | cons d rest ih => simp only [listA, List.map_cons, List.sum_cons] at *; linarith [d.x_nonneg]

lemma listB_nonneg (L : List BlockData) : 0 ≤ listB L := by
  induction L with
  | nil => simp [listB]
  | cons d rest ih => simp only [listB, List.map_cons, List.sum_cons] at *; linarith [d.y_nonneg]

lemma listPA_nonneg (L : List BlockData) : 0 ≤ listPA L := by
  induction L with
  | nil => simp [listPA]
  | cons d rest ih =>
    simp only [listPA, List.map_cons, List.prod_cons] at *
    exact mul_nonneg (by linarith [d.x_le_one]) ih

lemma listPD_nonneg (L : List BlockData) : 0 ≤ listPD L := by
  induction L with
  | nil => simp [listPD]
  | cons d rest ih =>
    simp only [listPD, List.map_cons, List.prod_cons] at *
    exact mul_nonneg (by linarith [d.y_le_one]) ih

lemma listPA_le_one (L : List BlockData) : listPA L ≤ 1 := by
  induction L with
  | nil => simp [listPA]
  | cons d rest ih =>
    simp only [listPA, List.map_cons, List.prod_cons] at *
    have h1 : 0 ≤ 1 - d.x := by linarith [d.x_le_one]
    have h2 : 1 - d.x ≤ 1 := by linarith [d.x_nonneg]
    nlinarith [listPA_nonneg rest]

lemma listPD_le_one (L : List BlockData) : listPD L ≤ 1 := by
  induction L with
  | nil => simp [listPD]
  | cons d rest ih =>
    simp only [listPD, List.map_cons, List.prod_cons] at *
    have h1 : 0 ≤ 1 - d.y := by linarith [d.y_le_one]
    have h2 : 1 - d.y ≤ 1 := by linarith [d.y_nonneg]
    nlinarith [listPD_nonneg rest]

lemma listP0_nonneg (L : List BlockData) : 0 ≤ listP0 L := by
  induction L with
  | nil => simp [listP0]
  | cons d rest ih => simp only [listP0, List.map_cons, List.prod_cons] at *; exact mul_nonneg d.hρ ih

lemma listE_nonneg (L : List BlockData) : 0 ≤ listE L := by
  induction L with
  | nil => simp [listE]
  | cons d rest ih =>
    simp only [listE]
    exact add_nonneg (mul_nonneg (mul_nonneg d.hα d.hβ) (listP0_nonneg rest)) (mul_nonneg d.hρ ih)

lemma listPA_le_exp_neg (L : List BlockData) : listPA L ≤ Real.exp (-listA L) := by
  induction L with
  | nil => simp [listPA, listA]
  | cons d rest ih =>
    simp only [listPA, listA, List.map_cons, List.prod_cons, List.sum_cons] at *
    have h1 : 1 - d.x ≤ Real.exp (-d.x) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-d.x)
    calc (1 - d.x) * listPA rest ≤ Real.exp (-d.x) * Real.exp (-listA rest) :=
          mul_le_mul h1 ih (listPA_nonneg rest) (Real.exp_pos _).le
      _ = Real.exp (-(d.x + listA rest)) := by rw [← Real.exp_add]; congr 1; ring

lemma listPD_le_exp_neg (L : List BlockData) : listPD L ≤ Real.exp (-listB L) := by
  induction L with
  | nil => simp [listPD, listB]
  | cons d rest ih =>
    simp only [listPD, listB, List.map_cons, List.prod_cons, List.sum_cons] at *
    have h1 : 1 - d.y ≤ Real.exp (-d.y) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-d.y)
    calc (1 - d.y) * listPD rest ≤ Real.exp (-d.y) * Real.exp (-listB rest) :=
          mul_le_mul h1 ih (listPD_nonneg rest) (Real.exp_pos _).le
      _ = Real.exp (-(d.y + listB rest)) := by rw [← Real.exp_add]; congr 1; ring

lemma listA_append (L₁ L₂ : List BlockData) : listA (L₁ ++ L₂) = listA L₁ + listA L₂ := by
  simp [listA]

lemma listB_append (L₁ L₂ : List BlockData) : listB (L₁ ++ L₂) = listB L₁ + listB L₂ := by
  simp [listB]

lemma listPA_append (L₁ L₂ : List BlockData) : listPA (L₁ ++ L₂) = listPA L₁ * listPA L₂ := by
  simp [listPA]

lemma listPD_append (L₁ L₂ : List BlockData) : listPD (L₁ ++ L₂) = listPD L₁ * listPD L₂ := by
  simp [listPD]

lemma listP0_append (L₁ L₂ : List BlockData) : listP0 (L₁ ++ L₂) = listP0 L₁ * listP0 L₂ := by
  simp [listP0]

lemma listE_append (L₁ L₂ : List BlockData) :
    listE (L₁ ++ L₂) = listE L₁ * listP0 L₂ + listP0 L₁ * listE L₂ := by
  induction L₁ with
  | nil => simp [listE, listP0]
  | cons d rest ih =>
    have h1 : listP0 (d :: rest) = d.ρ * listP0 rest := by simp [listP0]
    have h2 : listP0 (rest ++ L₂) = listP0 rest * listP0 L₂ := listP0_append rest L₂
    simp only [List.cons_append, listE, ih, h1, h2]
    ring

lemma listE_insert_mid (L₁ L₂ : List BlockData) (d : BlockData) :
    listE (L₁ ++ d :: L₂) = d.α * d.β * listP0 (L₁ ++ L₂) + d.ρ * listE (L₁ ++ L₂) := by
  have hP : listP0 (d :: L₂) = d.ρ * listP0 L₂ := by simp [listP0]
  rw [listE_append, listE, hP, listP0_append, listE_append]; ring

lemma listP0_insert_mid (L₁ L₂ : List BlockData) (d : BlockData) :
    listP0 (L₁ ++ d :: L₂) = d.ρ * listP0 (L₁ ++ L₂) := by
  rw [listP0_append, listP0_append]; simp [listP0]; ring

lemma listPA_insert_mid (L₁ L₂ : List BlockData) (d : BlockData) :
    listPA (L₁ ++ d :: L₂) = (1 - d.x) * listPA (L₁ ++ L₂) := by
  rw [listPA_append, listPA_append]; simp [listPA]; ring

lemma listPD_insert_mid (L₁ L₂ : List BlockData) (d : BlockData) :
    listPD (L₁ ++ d :: L₂) = (1 - d.y) * listPD (L₁ ++ L₂) := by
  rw [listPD_append, listPD_append]; simp [listPD]; ring

/-- **`eq:classa2`:** Whenever `γ_i ρ_i = 0` for every block in `L`, `P_0 + E ≤ P_A P_D`. -/
lemma listP0_add_listE_le_mul (L : List BlockData) (hgr : ∀ d ∈ L, d.γ * d.ρ = 0) :
    listP0 L + listE L ≤ listPA L * listPD L := by
  induction L with
  | nil => simp [listP0, listE, listPA, listPD]
  | cons d rest ih =>
    have hd : d.γ * d.ρ = 0 := hgr d (List.mem_cons_self ..)
    have hrest := ih (fun b hb => hgr b (List.mem_cons_of_mem _ hb))
    have hprod : (1 - d.x) * (1 - d.y) = d.ρ + d.α * d.β := by
      linarith [d.one_sub_x_mul_one_sub_y]
    have hP0 : listP0 (d :: rest) = d.ρ * listP0 rest := by simp [listP0]
    have hPA : listPA (d :: rest) = (1 - d.x) * listPA rest := by simp [listPA]
    have hPD : listPD (d :: rest) = (1 - d.y) * listPD rest := by simp [listPD]
    rw [hP0, listE, hPA, hPD]
    have h1 : (1 - d.x) * listPA rest * ((1 - d.y) * listPD rest) =
        (d.ρ + d.α * d.β) * (listPA rest * listPD rest) := by rw [← hprod]; ring
    rw [h1]
    have hnn : 0 ≤ d.ρ + d.α * d.β := add_nonneg d.hρ (mul_nonneg d.hα d.hβ)
    have h2 : (d.ρ + d.α * d.β) * (listP0 rest + listE rest) ≤
        (d.ρ + d.α * d.β) * (listPA rest * listPD rest) :=
      mul_le_mul_of_nonneg_left hrest hnn
    have h3 : 0 ≤ d.α * d.β * listE rest := mul_nonneg (mul_nonneg d.hα d.hβ) (listE_nonneg rest)
    linarith

/-- Elementwise overlap reduction preserves `a, b`, enforces `γ ρ = 0`, and never increases `wTilde`. -/
lemma overlap_reduction_list (a b c : ℝ) (hc : 0 ≤ c) (L : List BlockData) :
    listA (L.map BlockData.reduceOverlap) = listA L ∧
    listB (L.map BlockData.reduceOverlap) = listB L ∧
    (∀ d ∈ L.map BlockData.reduceOverlap, d.γ * d.ρ = 0) ∧
    wTilde a b c (L.map BlockData.reduceOverlap) ≤ wTilde a b c L := by
  have hstep : ∀ (L₁ L₂ : List BlockData) (d : BlockData),
      wTilde a b c (L₁ ++ d.reduceOverlap :: L₂) ≤ wTilde a b c (L₁ ++ d :: L₂) := by
    intro L₁ L₂ d
    unfold wTilde
    rw [listPA_insert_mid, listPA_insert_mid, listPD_insert_mid, listPD_insert_mid,
        listP0_insert_mid, listP0_insert_mid, listE_insert_mid, listE_insert_mid,
        d.reduceOverlap_x, d.reduceOverlap_y]
    set P0' := listP0 (L₁ ++ L₂)
    set E' := listE (L₁ ++ L₂)
    set d' := d.reduceOverlap
    have hδ : 0 ≤ d.γ - d'.γ := by linarith [d.reduceOverlap_γ_le]
    have hd'_x : d'.α + d'.γ = d.α + d.γ := d.reduceOverlap_x
    have hd'_y : d'.β + d'.γ = d.β + d.γ := d.reduceOverlap_y
    have hd'_ρ : d.ρ - d'.ρ = d.γ - d'.γ := by linarith [d.hsum, d'.hsum, hd'_x, hd'_y]
    have hα : d'.α = d.α + (d.γ - d'.γ) := by linarith
    have hβ : d'.β = d.β + (d.γ - d'.γ) := by linarith
    have hρ : d'.ρ = d.ρ - (d.γ - d'.γ) := by linarith
    have hcoef : d.ρ + d.α * d.β - (d'.ρ + d'.α * d'.β) = (d.γ - d'.γ) * (d.ρ + d'.γ) := by
      rw [hα, hβ, hρ]
      have hsum' : 1 - d.α - d.β = d.γ + d.ρ := by linarith [d.hsum]
      calc d.ρ + d.α * d.β - (d.ρ - (d.γ - d'.γ) + (d.α + (d.γ - d'.γ)) * (d.β + (d.γ - d'.γ)))
          = (d.γ - d'.γ) * (1 - d.α - d.β - (d.γ - d'.γ)) := by ring
        _ = (d.γ - d'.γ) * (d.γ + d.ρ - (d.γ - d'.γ)) := by rw [hsum']
        _ = (d.γ - d'.γ) * (d.ρ + d'.γ) := by ring
    have halg : (d.ρ * P0' + (d.α * d.β * P0' + d.ρ * E')) -
        (d'.ρ * P0' + (d'.α * d'.β * P0' + d'.ρ * E')) =
        (d.γ - d'.γ) * E' + (d.γ - d'.γ) * (d.ρ + d'.γ) * P0' := by
      calc (d.ρ * P0' + (d.α * d.β * P0' + d.ρ * E')) -
            (d'.ρ * P0' + (d'.α * d'.β * P0' + d'.ρ * E'))
          = (d.ρ - d'.ρ) * E' + (d.ρ + d.α * d.β - (d'.ρ + d'.α * d'.β)) * P0' := by ring
        _ = (d.γ - d'.γ) * E' + (d.γ - d'.γ) * (d.ρ + d'.γ) * P0' := by rw [hd'_ρ, hcoef]
    have hnn : 0 ≤ (d.γ - d'.γ) * E' + (d.γ - d'.γ) * (d.ρ + d'.γ) * P0' := by
      have hP0' : 0 ≤ P0' := listP0_nonneg _
      have hE' : 0 ≤ E' := listE_nonneg _
      have h1 : 0 ≤ (d.γ - d'.γ) * E' := mul_nonneg hδ hE'
      have h2 : 0 ≤ (d.γ - d'.γ) * (d.ρ + d'.γ) * P0' :=
        mul_nonneg (mul_nonneg hδ (add_nonneg d.hρ d'.hγ)) hP0'
      linarith
    have hmul : 0 ≤ c * ((d.γ - d'.γ) * E' + (d.γ - d'.γ) * (d.ρ + d'.γ) * P0') :=
      mul_nonneg hc hnn
    have hcmul : c * (d'.ρ * P0' + (d'.α * d'.β * P0' + d'.ρ * E')) ≤
        c * (d.ρ * P0' + (d.α * d.β * P0' + d.ρ * E')) := by
      rw [← sub_nonneg, ← mul_sub, halg]; exact hmul
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [listA, List.map_map, Function.comp_def, BlockData.reduceOverlap_x]
  · simp [listB, List.map_map, Function.comp_def, BlockData.reduceOverlap_y]
  · intro d hd; obtain ⟨b₀, _, rfl⟩ := List.mem_map.mp hd; exact b₀.reduceOverlap_γ_mul_ρ
  · have haux : ∀ (L₁ L₂ : List BlockData),
        wTilde a b c (L₁ ++ L₂.map BlockData.reduceOverlap) ≤ wTilde a b c (L₁ ++ L₂) := by
      intro L₁ L₂
      induction L₂ generalizing L₁ with
      | nil => simp
      | cons d rest ih =>
        simp only [List.map_cons]
        calc wTilde a b c (L₁ ++ d.reduceOverlap :: rest.map BlockData.reduceOverlap)
            = wTilde a b c ((L₁ ++ [d.reduceOverlap]) ++ rest.map BlockData.reduceOverlap) := by simp
          _ ≤ wTilde a b c ((L₁ ++ [d.reduceOverlap]) ++ rest) := ih (L₁ ++ [d.reduceOverlap])
          _ = wTilde a b c (L₁ ++ d.reduceOverlap :: rest) := by simp
          _ ≤ wTilde a b c (L₁ ++ d :: rest) := hstep L₁ rest d
    simpa using haux [] L

/-- A block removed from `L` (leaving `L'`) is *light* iff `a · P_A(L') + b · P_D(L') ≤ 1`. -/
def IsLight (a b : ℝ) (L' : List BlockData) : Prop :=
  a * listPA L' + b * listPD L' ≤ 1

/-- **Light-block splitting lemma (`Theorem 7.7`):** Splitting a light block `d` (`γ = 0`) in
    `L₁ ++ d :: L₂` into two half-blocks preserves `a, b`, preserves `γ ρ = 0`, and never
    increases `wTilde`. -/
lemma split_light_block_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hcab : c ≤ a * b)
    (L₁ L₂ : List BlockData) (d : BlockData) (hγ0 : d.γ = 0)
    (hgr : ∀ b' ∈ L₁ ++ L₂, b'.γ * b'.ρ = 0)
    (hlight : IsLight a b (L₁ ++ L₂)) :
    wTilde a b c (L₁ ++ d.halfBlock hγ0 :: d.halfBlock hγ0 :: L₂) ≤
      wTilde a b c (L₁ ++ d :: L₂) := by
  set L' := L₁ ++ L₂
  set h := d.halfBlock hγ0
  have hPA_split : listPA (L₁ ++ h :: h :: L₂) = (1 - d.α / 2) ^ 2 * listPA L' := by
    rw [listPA_insert_mid, listPA_insert_mid]
    have hx : h.x = d.α / 2 := by simp [h, BlockData.halfBlock, BlockData.x]
    rw [hx]; ring
  have hPD_split : listPD (L₁ ++ h :: h :: L₂) = (1 - d.β / 2) ^ 2 * listPD L' := by
    rw [listPD_insert_mid, listPD_insert_mid]
    have hy : h.y = d.β / 2 := by simp [h, BlockData.halfBlock, BlockData.y]
    rw [hy]; ring
  have hP0_split : listP0 (L₁ ++ h :: h :: L₂) = (1 - (d.α + d.β) / 2) ^ 2 * listP0 L' := by
    rw [listP0_insert_mid, listP0_insert_mid]
    have hρ : h.ρ = 1 - (d.α + d.β) / 2 := rfl
    rw [hρ]; ring
  have hE_split : listE (L₁ ++ h :: h :: L₂) =
      (d.α * d.β / 2) * (1 - (d.α + d.β) / 2) * listP0 L' +
      (1 - (d.α + d.β) / 2) ^ 2 * listE L' := by
    rw [listE_insert_mid, listP0_insert_mid, listE_insert_mid]
    have hα : h.α = d.α / 2 := rfl
    have hβ : h.β = d.β / 2 := rfl
    have hρ : h.ρ = 1 - (d.α + d.β) / 2 := rfl
    rw [hα, hβ, hρ]; ring
  have hPA_orig : listPA (L₁ ++ d :: L₂) = (1 - d.α) * listPA L' := by
    rw [listPA_insert_mid]; simp [L', BlockData.x, hγ0]
  have hPD_orig : listPD (L₁ ++ d :: L₂) = (1 - d.β) * listPD L' := by
    rw [listPD_insert_mid]; simp [L', BlockData.y, hγ0]
  have hP0_orig : listP0 (L₁ ++ d :: L₂) = (1 - d.α - d.β) * listP0 L' := by
    rw [listP0_insert_mid]; have hρd : d.ρ = 1 - d.α - d.β := by linarith [d.hsum, hγ0]
    simp [L', hρd]
  have hE_orig : listE (L₁ ++ d :: L₂) = d.α * d.β * listP0 L' + (1 - d.α - d.β) * listE L' := by
    rw [listE_insert_mid]; have hρd : d.ρ = 1 - d.α - d.β := by linarith [d.hsum, hγ0]
    simp [L', hρd]
  set X := a * listPA L'
  set Y := b * listPD L'
  set P0' := listP0 L'
  set E' := listE L'
  have hX0 : 0 ≤ X := mul_nonneg ha (listPA_nonneg L')
  have hY0 : 0 ≤ Y := mul_nonneg hb (listPD_nonneg L')
  have hXY : X + Y ≤ 1 := hlight
  have hPE_le : c * (P0' + E') ≤ X * Y := by
    calc c * (P0' + E') ≤ c * (listPA L' * listPD L') :=
          mul_le_mul_of_nonneg_left (listP0_add_listE_le_mul L' hgr) hc0
      _ ≤ (a * b) * (listPA L' * listPD L') :=
          mul_le_mul_of_nonneg_right hcab (mul_nonneg (listPA_nonneg L') (listPD_nonneg L'))
      _ = X * Y := by ring
  have hE_le : c * E' ≤ X * Y := by
    have : 0 ≤ c * P0' := mul_nonneg hc0 (listP0_nonneg L')
    linarith
  have hdiff_id : 4 * (wTilde a b c (L₁ ++ h :: h :: L₂) - wTilde a b c (L₁ ++ d :: L₂)) =
      -(X - c * (P0' + E')) * d.α ^ 2 - (Y - c * (P0' + E')) * d.β ^ 2 +
      2 * (c * E') * d.α * d.β - c * (d.α + d.β) * P0' * d.α * d.β := by
    unfold wTilde
    rw [hPA_split, hPD_split, hP0_split, hE_split, hPA_orig, hPD_orig, hP0_orig, hE_orig]
    simp only [X, Y, P0', E']; ring
  have hQ_nonneg : 0 ≤ X * (1 - Y) * d.α ^ 2 - 2 * X * Y * d.α * d.β + Y * (1 - X) * d.β ^ 2 := by
    by_cases hX : X = 0
    · rw [hX]; simp; exact mul_nonneg hY0 (sq_nonneg d.β)
    · have hXpos : 0 < X := lt_of_le_of_ne hX0 (Ne.symm hX)
      have h1Ypos : 0 < 1 - Y := by linarith
      have hmul_pos : 0 < X * (1 - Y) := mul_pos hXpos h1Ypos
      have hid : X * (1 - Y) * (X * (1 - Y) * d.α ^ 2 - 2 * X * Y * d.α * d.β + Y * (1 - X) * d.β ^ 2) =
          (X * (1 - Y) * d.α - X * Y * d.β) ^ 2 + X * Y * (1 - X - Y) * d.β ^ 2 := by ring
      have hprod_nn : 0 ≤ X * (1 - Y) * (X * (1 - Y) * d.α ^ 2 - 2 * X * Y * d.α * d.β + Y * (1 - X) * d.β ^ 2) := by
        rw [hid]
        exact add_nonneg (sq_nonneg _)
          (mul_nonneg (mul_nonneg (mul_nonneg hX0 hY0) (by linarith)) (sq_nonneg d.β))
      nlinarith
  have hrem_nn : 0 ≤ c * (d.α + d.β) * P0' * d.α * d.β :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc0 (add_nonneg d.hα d.hβ)) (listP0_nonneg L')) d.hα) d.hβ
  have h4le : 4 * (wTilde a b c (L₁ ++ h :: h :: L₂) - wTilde a b c (L₁ ++ d :: L₂)) ≤ 0 := by
    rw [hdiff_id]
    have h1 : (X - X * Y) * d.α ^ 2 ≤ (X - c * (P0' + E')) * d.α ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg d.α)
    have h2 : (Y - X * Y) * d.β ^ 2 ≤ (Y - c * (P0' + E')) * d.β ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg d.β)
    have h3 : 2 * (c * E') * d.α * d.β ≤ 2 * (X * Y) * d.α * d.β := by
      have hab_nn : 0 ≤ 2 * (d.α * d.β) := mul_nonneg (by norm_num) (mul_nonneg d.hα d.hβ)
      nlinarith
    linarith
  linarith

/-! ### 2. At Most One Non-Light Block (Zero Derivatives) -/

lemma mul_two_sub_exp_le_one {a t : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (_ht0 : 0 ≤ t) (hta : t ≤ a) :
    a * (2 - t) * Real.exp (-(a - t)) ≤ 1 := by
  set s := a - t
  have hs0 : 0 ≤ s := by linarith
  have hstep : 2 - t ≤ (2 - a) * Real.exp s := by
    have hexp : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
    have h1 : (2 - a) * (1 + s) ≤ (2 - a) * Real.exp s :=
      mul_le_mul_of_nonneg_left hexp (by linarith)
    nlinarith
  have hmul : a * (2 - t) * Real.exp (-s) ≤ a * (2 - a) := by
    calc a * (2 - t) * Real.exp (-s)
        ≤ a * ((2 - a) * Real.exp s) * Real.exp (-s) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep ha0) (Real.exp_pos _).le
      _ = a * (2 - a) * (Real.exp s * Real.exp (-s)) := by ring
      _ = a * (2 - a) := by rw [← Real.exp_add]; simp
  nlinarith [sq_nonneg (1 - a)]

/-- At most one block in `L` can fail to be light (`a · P_A(L \ {i}) + b · P_D(L \ {i}) > 1`). -/
lemma at_most_one_nonlight {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (L₁ L₂ L₃ : List BlockData) (d₁ d₂ : BlockData)
    (hA : listA (L₁ ++ d₁ :: L₂ ++ d₂ :: L₃) = a)
    (hB : listB (L₁ ++ d₁ :: L₂ ++ d₂ :: L₃) = b) :
    IsLight a b (L₁ ++ L₂ ++ d₂ :: L₃) ∨ IsLight a b (L₁ ++ d₁ :: L₂ ++ L₃) := by
  by_contra hboth; push Not at hboth
  unfold IsLight at hboth
  set R := L₁ ++ L₂ ++ L₃
  have hA_eq : listA R + (d₁.x + d₂.x) = a := by
    simp only [R, listA, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hA ⊢; linarith
  have hB_eq : listB R + (d₁.y + d₂.y) = b := by
    simp only [R, listB, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hB ⊢; linarith
  have hPA1 : listPA (L₁ ++ L₂ ++ d₂ :: L₃) = (1 - d₂.x) * listPA R := by
    simp only [R, listPA, List.map_append, List.map_cons, List.prod_append, List.prod_cons]; ring
  have hPA2 : listPA (L₁ ++ d₁ :: L₂ ++ L₃) = (1 - d₁.x) * listPA R := by
    simp only [R, listPA, List.map_append, List.map_cons, List.prod_append, List.prod_cons]; ring
  have hPD1 : listPD (L₁ ++ L₂ ++ d₂ :: L₃) = (1 - d₂.y) * listPD R := by
    simp only [R, listPD, List.map_append, List.map_cons, List.prod_append, List.prod_cons]; ring
  have hPD2 : listPD (L₁ ++ d₁ :: L₂ ++ L₃) = (1 - d₁.y) * listPD R := by
    simp only [R, listPD, List.map_append, List.map_cons, List.prod_append, List.prod_cons]; ring
  have hsumA : a * listPA (L₁ ++ L₂ ++ d₂ :: L₃) + a * listPA (L₁ ++ d₁ :: L₂ ++ L₃) ≤ 1 := by
    rw [hPA1, hPA2]
    have ht_le : d₁.x + d₂.x ≤ a := by linarith [listA_nonneg R]
    have h2sub : 0 ≤ 2 - (d₁.x + d₂.x) := by linarith [d₁.x_le_one, d₂.x_le_one]
    calc a * ((1 - d₂.x) * listPA R) + a * ((1 - d₁.x) * listPA R)
        = a * (2 - (d₁.x + d₂.x)) * listPA R := by ring
      _ ≤ a * (2 - (d₁.x + d₂.x)) * Real.exp (-listA R) :=
          mul_le_mul_of_nonneg_left (listPA_le_exp_neg R) (mul_nonneg ha0 h2sub)
      _ = a * (2 - (d₁.x + d₂.x)) * Real.exp (-(a - (d₁.x + d₂.x))) := by congr 2; linarith
      _ ≤ 1 := mul_two_sub_exp_le_one ha0 ha1 (add_nonneg d₁.x_nonneg d₂.x_nonneg) ht_le
  have hsumB : b * listPD (L₁ ++ L₂ ++ d₂ :: L₃) + b * listPD (L₁ ++ d₁ :: L₂ ++ L₃) ≤ 1 := by
    rw [hPD1, hPD2]
    have ht_le : d₁.y + d₂.y ≤ b := by linarith [listB_nonneg R]
    have h2sub : 0 ≤ 2 - (d₁.y + d₂.y) := by linarith [d₁.y_le_one, d₂.y_le_one]
    calc b * ((1 - d₂.y) * listPD R) + b * ((1 - d₁.y) * listPD R)
        = b * (2 - (d₁.y + d₂.y)) * listPD R := by ring
      _ ≤ b * (2 - (d₁.y + d₂.y)) * Real.exp (-listB R) :=
          mul_le_mul_of_nonneg_left (listPD_le_exp_neg R) (mul_nonneg hb0 h2sub)
      _ = b * (2 - (d₁.y + d₂.y)) * Real.exp (-(b - (d₁.y + d₂.y))) := by congr 2; linarith
      _ ≤ 1 := mul_two_sub_exp_le_one hb0 hb1 (add_nonneg d₁.y_nonneg d₂.y_nonneg) ht_le
  linarith

/-- Any block other than a block `f` with `f.x + f.y > 1` is automatically light. -/
lemma light_of_heavy_other {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (f : BlockData) (hf : 1 < f.x + f.y) (R : List BlockData) :
    IsLight a b (f :: R) := by
  unfold IsLight
  have hPA : listPA (f :: R) = (1 - f.x) * listPA R := by simp [listPA]
  have hPD : listPD (f :: R) = (1 - f.y) * listPD R := by simp [listPD]
  rw [hPA, hPD]
  have h1 : listPA R ≤ 1 := listPA_le_one R
  have h2 : listPD R ≤ 1 := listPD_le_one R
  have hfx : 0 ≤ 1 - f.x := by linarith [f.x_le_one]
  have hfy : 0 ≤ 1 - f.y := by linarith [f.y_le_one]
  have hA : a * ((1 - f.x) * listPA R) ≤ 1 - f.x := by
    have hprod : (1 - f.x) * listPA R ≤ 1 - f.x := by nlinarith [listPA_nonneg R]
    have hnn : 0 ≤ (1 - f.x) * listPA R := mul_nonneg hfx (listPA_nonneg R)
    nlinarith
  have hB : b * ((1 - f.y) * listPD R) ≤ 1 - f.y := by
    have hprod : (1 - f.y) * listPD R ≤ 1 - f.y := by nlinarith [listPD_nonneg R]
    have hnn : 0 ≤ (1 - f.y) * listPD R := mul_nonneg hfy (listPD_nonneg R)
    nlinarith
  linarith

/-! ### 3. Evaluation of `Φ(e^{-a}, e^{-b}) ≥ p²` (Zero Integrals / Zero Derivatives) -/

lemma exp_mul_one_sub_le (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * Real.exp s ≤ 1 - s ^ 2 / 2 := by
  have hbd := Real.exp_bound (x := s) (n := 4) (by rw [abs_of_nonneg hs0]; exact hs1) (by omega)
  have hsum : ∑ m ∈ Finset.range 4, s ^ m / (m.factorial : ℝ) =
      1 + s + s ^ 2 / 2 + s ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum, abs_of_nonneg hs0] at hbd
  have hexp_le : Real.exp s ≤ 1 + s + s ^ 2 / 2 + s ^ 3 / 6 + 5 / 96 * s ^ 4 := by
    have hle := (abs_le.mp hbd).2
    norm_num [Nat.factorial] at hle
    linarith
  have hmul : (1 - s) * Real.exp s ≤ (1 - s) * (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + 5 / 96 * s ^ 4) :=
    mul_le_mul_of_nonneg_left hexp_le (by linarith)
  have hpoly : (1 - s) * (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + 5 / 96 * s ^ 4) ≤ 1 - s ^ 2 / 2 := by
    have hid : (1 - s ^ 2 / 2) - (1 - s) * (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + 5 / 96 * s ^ 4) =
        1 / 3 * s ^ 3 + 11 / 96 * s ^ 4 + 5 / 96 * s ^ 5 := by ring
    have hs3 : 0 ≤ s ^ 3 := by positivity
    have hs4 : 0 ≤ s ^ 4 := by positivity
    have hs5 : 0 ≤ s ^ 5 := by positivity
    linarith
  linarith

lemma phi_exp_ge_p_sq {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 < c) (hc_eq : c = a * b - (max (1 - (a + b)) 0) ^ 2 / 4) :
    pConst ^ 2 ≤ 1 - a * Real.exp (-a) - b * Real.exp (-b) + c * (Real.exp (-a) * Real.exp (-b)) := by
  have hte : ∀ t : ℝ, 0 ≤ t → t * Real.exp (-t) ≤ Real.exp (-1) := fun t _ => by
    have h1 : t ≤ Real.exp (t - 1) := by linarith [Real.add_one_le_exp (t - 1)]
    calc t * Real.exp (-t) ≤ Real.exp (t - 1) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
  have hid : 1 - a * Real.exp (-a) - b * Real.exp (-b) + c * (Real.exp (-a) * Real.exp (-b)) =
      (1 - a * Real.exp (-a)) * (1 - b * Real.exp (-b)) - (a * b - c) * Real.exp (-(a + b)) := by
    rw [show Real.exp (-(a + b)) = Real.exp (-a) * Real.exp (-b) by rw [← Real.exp_add]; congr 1; ring]
    ring
  rw [hid]
  by_cases hu : 1 ≤ a + b
  · have hmax : max (1 - (a + b)) 0 = 0 := max_eq_right (by linarith)
    have hcab : a * b - c = 0 := by rw [hc_eq, hmax]; ring
    rw [hcab, zero_mul, sub_zero]
    have h1 : pConst ≤ 1 - a * Real.exp (-a) := by unfold pConst; linarith [hte a ha0]
    have h2 : pConst ≤ 1 - b * Real.exp (-b) := by unfold pConst; linarith [hte b hb0]
    nlinarith [pConst_pos]
  · push Not at hu
    set u := a + b
    have hmax : max (1 - u) 0 = 1 - u := max_eq_left (by linarith)
    have hdiff : a * b - c = (1 - u) ^ 2 / 4 := by rw [hc_eq, hmax]; ring
    have hu_gt : 1 / 2 < u := by
      have hab_le : a * b ≤ u ^ 2 / 4 := by nlinarith [sq_nonneg (a - b)]
      have hsq : (1 - u) ^ 2 < u ^ 2 := by linarith
      nlinarith
    have hg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        Real.exp (-1) * (1 - t) ^ 2 / 2 ≤ Real.exp (-1) - t * Real.exp (-t) := by
      intro t ht0 ht1
      set s := 1 - t
      have hle := exp_mul_one_sub_le s (by linarith) (by linarith)
      have hmul : (1 - s) * Real.exp s * Real.exp (-1) ≤ (1 - s ^ 2 / 2) * Real.exp (-1) :=
        mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
      have hrew : (1 - s) * Real.exp s * Real.exp (-1) = t * Real.exp (-t) := by
        have : Real.exp s * Real.exp (-1) = Real.exp (-t) := by
          rw [← Real.exp_add]; congr 1; simp [s]; ring
        rw [mul_assoc, this]; simp [s]
      rw [hrew] at hmul; linarith
    have hga := hg a ha0 ha1
    have hgb := hg b hb0 hb1
    have hprod_ge : pConst ^ 2 + pConst * Real.exp (-1) * (2 - u) ^ 2 / 4 ≤
        (1 - a * Real.exp (-a)) * (1 - b * Real.exp (-b)) := by
      have ha_p : pConst ≤ 1 - a * Real.exp (-a) := by unfold pConst; linarith [hte a ha0]
      have hb_p : pConst ≤ 1 - b * Real.exp (-b) := by unfold pConst; linarith [hte b hb0]
      have h1 : pConst ^ 2 + pConst * ((Real.exp (-1) - a * Real.exp (-a)) + (Real.exp (-1) - b * Real.exp (-b))) ≤
          (1 - a * Real.exp (-a)) * (1 - b * Real.exp (-b)) := by
        have hda : 0 ≤ Real.exp (-1) - a * Real.exp (-a) := by linarith [hte a ha0]
        have hdb : 0 ≤ Real.exp (-1) - b * Real.exp (-b) := by linarith [hte b hb0]
        have hrew : (1 - a * Real.exp (-a)) * (1 - b * Real.exp (-b)) =
            pConst ^ 2 + pConst * ((Real.exp (-1) - a * Real.exp (-a)) + (Real.exp (-1) - b * Real.exp (-b))) +
            (Real.exp (-1) - a * Real.exp (-a)) * (Real.exp (-1) - b * Real.exp (-b)) := by
          unfold pConst; ring
        rw [hrew]
        linarith [mul_nonneg hda hdb]
      have hsq_sum : (2 - u) ^ 2 / 2 ≤ (1 - a) ^ 2 + (1 - b) ^ 2 := by
        have : (1 - a) ^ 2 + (1 - b) ^ 2 - (2 - (a + b)) ^ 2 / 2 = (a - b) ^ 2 / 2 := by ring
        linarith [sq_nonneg (a - b)]
      have hsum_e : Real.exp (-1) * ((2 - u) ^ 2 / 4) ≤
          (Real.exp (-1) - a * Real.exp (-a)) + (Real.exp (-1) - b * Real.exp (-b)) := by
        have hmul_e : Real.exp (-1) * ((2 - u) ^ 2 / 2) ≤ Real.exp (-1) * ((1 - a) ^ 2 + (1 - b) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_sum (Real.exp_pos (-1)).le
        linarith
      have hmul_p : pConst * (Real.exp (-1) * ((2 - u) ^ 2 / 4)) ≤
          pConst * ((Real.exp (-1) - a * Real.exp (-a)) + (Real.exp (-1) - b * Real.exp (-b))) :=
        mul_le_mul_of_nonneg_left hsum_e pConst_pos.le
      linarith
    have hpe_gt : (1 / 9 : ℝ) < pConst * Real.exp (-1) := by
      have he1 : (1 / 3 : ℝ) < Real.exp (-1) := by
        rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
        linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      unfold pConst; nlinarith only [he1, he2]
    have hsq_cmp : 9 * (1 - u) ^ 2 ≤ (2 - u) ^ 2 := by
      have h1 : 0 ≤ 1 - u := by linarith
      have h2 : 3 * (1 - u) ≤ 2 - u := by linarith
      nlinarith only [h1, h2]
    have hexp_u : Real.exp (-u) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    rw [hdiff]
    have h1 : (1 - u) ^ 2 / 4 * Real.exp (-u) ≤ (1 - u) ^ 2 / 4 := by
      have hsq0 : 0 ≤ (1 - u) ^ 2 / 4 := by positivity
      nlinarith only [hsq0, hexp_u]
    have h2 : (1 - u) ^ 2 / 4 ≤ pConst * Real.exp (-1) * (2 - u) ^ 2 / 4 := by
      have hsq0 : 0 ≤ (1 - u) ^ 2 := sq_nonneg (1 - u)
      nlinarith only [hpe_gt, hsq_cmp, hsq0]
    linarith

/-! ### 4. Delayed-Freeze Finite-Step Loop (`Option BlockData`) & `c ≤ 0` Case -/

/-- Delayed-freeze splitting state: at most one frozen block plus unfrozen `γ = 0` blocks. -/
structure SplitState where
  frozen : Option BlockData
  unfrozen : List BlockData

def SplitState.allBlocks (st : SplitState) : List BlockData :=
  st.frozen.toList ++ st.unfrozen

def SplitState.phiSq (st : SplitState) : ℝ :=
  (st.unfrozen.map (fun d => d.mass ^ 2)).sum

def ValidState (a b : ℝ) (st : SplitState) : Prop :=
  listA st.allBlocks = a ∧
  listB st.allBlocks = b ∧
  (∀ d ∈ st.allBlocks, d.γ * d.ρ = 0) ∧
  (∀ d ∈ st.unfrozen, d.γ = 0) ∧
  (∀ f, st.frozen = some f → 1 < f.x + f.y ∨ ¬ IsLight a b st.unfrozen)

private lemma list_sum_mass_eq (L : List BlockData) :
    (L.map BlockData.mass).sum = listA L + listB L := by
  induction L with
  | nil => simp [listA, listB]
  | cons d rest ih =>
    simp only [listA, listB, BlockData.mass, List.map_cons, List.sum_cons] at ih ⊢
    linarith

private lemma list_sum_mass_sq_nonneg (L : List BlockData) :
    0 ≤ (L.map (fun d => d.mass ^ 2)).sum := by
  induction L with
  | nil => simp
  | cons d rest ih => simp only [List.map_cons, List.sum_cons]; linarith [sq_nonneg d.mass]

private lemma list_sum_mass_sq_le_mul (L : List BlockData) (M : ℝ)
    (hM : ∀ d ∈ L, d.mass ≤ M) :
    (L.map (fun d => d.mass ^ 2)).sum ≤ M * (L.map BlockData.mass).sum := by
  induction L with
  | nil => simp
  | cons d rest ih =>
    have hd : d.mass ≤ M := hM d (List.mem_cons_self ..)
    have hrest := ih (fun b hb => hM b (List.mem_cons_of_mem _ hb))
    simp only [List.map_cons, List.sum_cons]
    have h1 : d.mass ^ 2 ≤ M * d.mass := by nlinarith [d.mass_nonneg]
    linarith

private lemma mem_mass_le_sum {L : List BlockData} {d : BlockData} (hd : d ∈ L) :
    d.mass ≤ listA L + listB L := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hd
  simp only [listA, listB, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have hA1 := listA_nonneg L₁; have hA2 := listA_nonneg L₂
  have hB1 := listB_nonneg L₁; have hB2 := listB_nonneg L₂
  simp only [listA, listB] at hA1 hA2 hB1 hB2
  unfold BlockData.mass; linarith

private lemma mem_mass_sq_le_phiSq {L : List BlockData} {d : BlockData} (hd : d ∈ L) :
    d.mass ^ 2 ≤ (L.map (fun b => b.mass ^ 2)).sum := by
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hd
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  linarith [list_sum_mass_sq_nonneg L₁, list_sum_mass_sq_nonneg L₂]

private lemma gamma_eq_zero_of_mass_le_one {d : BlockData}
    (hgr : d.γ * d.ρ = 0) (hle : d.x + d.y ≤ 1) : d.γ = 0 := by
  rcases mul_eq_zero.mp hgr with h | h
  · exact h
  · unfold BlockData.x BlockData.y at hle
    linarith [d.hsum, d.hγ]

private lemma wTilde_move_front (a b c : ℝ) (L₁ L₂ : List BlockData) (d : BlockData) :
    listA (d :: (L₁ ++ L₂)) = listA (L₁ ++ d :: L₂) ∧
    listB (d :: (L₁ ++ L₂)) = listB (L₁ ++ d :: L₂) ∧
    wTilde a b c (d :: (L₁ ++ L₂)) = wTilde a b c (L₁ ++ d :: L₂) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [listA]; ring
  · simp [listB]; ring
  · unfold wTilde
    have hPA := listPA_insert_mid L₁ L₂ d
    have hPD := listPD_insert_mid L₁ L₂ d
    have hP0 := listP0_insert_mid L₁ L₂ d
    have hE := listE_insert_mid L₁ L₂ d
    have hPA0 : listPA (d :: (L₁ ++ L₂)) = (1 - d.x) * listPA (L₁ ++ L₂) := by simp [listPA]
    have hPD0 : listPD (d :: (L₁ ++ L₂)) = (1 - d.y) * listPD (L₁ ++ L₂) := by simp [listPD]
    have hP00 : listP0 (d :: (L₁ ++ L₂)) = d.ρ * listP0 (L₁ ++ L₂) := by simp [listP0]
    have hE0 : listE (d :: (L₁ ++ L₂)) = d.α * d.β * listP0 (L₁ ++ L₂) + d.ρ * listE (L₁ ++ L₂) := rfl
    rw [hPA, hPD, hP0, hE, hPA0, hPD0, hP00, hE0]

private lemma init_valid_state {a b c : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (L : List BlockData) (hA : listA L = a) (hB : listB L = b)
    (hgr : ∀ d ∈ L, d.γ * d.ρ = 0) :
    ∃ st : SplitState, ValidState a b st ∧ wTilde a b c st.allBlocks = wTilde a b c L := by
  by_cases hex : ∃ d ∈ L, 1 < d.x + d.y
  · obtain ⟨f, hfmem, hf⟩ := hex
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hfmem
    refine ⟨⟨some f, L₁ ++ L₂⟩, ?_, ?_⟩
    · have hmv := wTilde_move_front a b c L₁ L₂ f
      have hall : (⟨some f, L₁ ++ L₂⟩ : SplitState).allBlocks = f :: (L₁ ++ L₂) := rfl
      refine ⟨by rw [hall, hmv.1, hA], by rw [hall, hmv.2.1, hB], ?_, ?_, ?_⟩
      · intro d hd
        rw [hall] at hd
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hgr d (by simp)
        · exact hgr d (by
            rcases List.mem_append.mp hd' with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
      · intro d hd
        have hd_gr : d.γ * d.ρ = 0 := hgr d (by
          rcases List.mem_append.mp hd with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
        have hdmass : d.mass ≤ listA (L₁ ++ L₂) + listB (L₁ ++ L₂) := mem_mass_le_sum hd
        have hfA : listA (f :: (L₁ ++ L₂)) = f.x + listA (L₁ ++ L₂) := by simp [listA]
        have hfB : listB (f :: (L₁ ++ L₂)) = f.y + listB (L₁ ++ L₂) := by simp [listB]
        have hle1 : d.x + d.y ≤ 1 := by
          unfold BlockData.mass at hdmass
          linarith [hmv.1, hmv.2.1, hA, hB, hfA, hfB, hf, ha1, hb1]
        exact gamma_eq_zero_of_mass_le_one hd_gr hle1
      · intro f' hf'; cases hf'; exact Or.inl hf
    · exact (wTilde_move_front a b c L₁ L₂ f).2.2
  · push Not at hex
    refine ⟨⟨none, L⟩, ⟨hA, hB, hgr, ?_, by intro f hf; cases hf⟩, rfl⟩
    intro d hd
    exact gamma_eq_zero_of_mass_le_one (hgr d hd) (hex d hd)

private lemma listPA_split_ge (U₁ U₂ : List BlockData) (d : BlockData) (hγ0 : d.γ = 0) :
    listPA (U₁ ++ d :: U₂) ≤ listPA (U₁ ++ d.halfBlock hγ0 :: d.halfBlock hγ0 :: U₂) := by
  rw [listPA_insert_mid, listPA_insert_mid, listPA_insert_mid]
  have hx1 : d.x = d.α := by simp [BlockData.x, hγ0]
  have hx2 : (d.halfBlock hγ0).x = d.α / 2 := by simp [BlockData.halfBlock, BlockData.x]
  rw [hx1, hx2]
  have hsq : 1 - d.α ≤ (1 - d.α / 2) * (1 - d.α / 2) := by nlinarith [sq_nonneg d.α]
  have hnn : 0 ≤ listPA (U₁ ++ U₂) := listPA_nonneg _
  nlinarith

private lemma listPD_split_ge (U₁ U₂ : List BlockData) (d : BlockData) (hγ0 : d.γ = 0) :
    listPD (U₁ ++ d :: U₂) ≤ listPD (U₁ ++ d.halfBlock hγ0 :: d.halfBlock hγ0 :: U₂) := by
  rw [listPD_insert_mid, listPD_insert_mid, listPD_insert_mid]
  have hy1 : d.y = d.β := by simp [BlockData.y, hγ0]
  have hy2 : (d.halfBlock hγ0).y = d.β / 2 := by simp [BlockData.halfBlock, BlockData.y]
  rw [hy1, hy2]
  have hsq : 1 - d.β ≤ (1 - d.β / 2) * (1 - d.β / 2) := by nlinarith [sq_nonneg d.β]
  have hnn : 0 ≤ listPD (U₁ ++ U₂) := listPD_nonneg _
  nlinarith

private lemma step_valid_state {a b c ε : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hcab : c ≤ a * b) (hε : 0 < ε)
    (st : SplitState) (hv : ValidState a b st)
    (hex : ∃ d ∈ st.unfrozen, ε < d.mass) :
    ∃ st' : SplitState, ValidState a b st' ∧
      wTilde a b c st'.allBlocks ≤ wTilde a b c st.allBlocks ∧
      st'.phiSq ≤ st.phiSq - ε ^ 2 / 2 := by
  obtain ⟨hA, hB, hgr, hγU, hfr⟩ := hv
  obtain ⟨d, hdmem, hdε⟩ := hex
  obtain ⟨U₁, U₂, hU⟩ := List.append_of_mem hdmem
  have hd_γ0 : d.γ = 0 := hγU d hdmem
  by_cases hlight : IsLight a b (st.frozen.toList ++ U₁ ++ U₂)
  · -- Split light block `d` into two half-blocks
    set h := d.halfBlock hd_γ0
    let st' : SplitState := ⟨st.frozen, U₁ ++ h :: h :: U₂⟩
    have hall_st : st.allBlocks = (st.frozen.toList ++ U₁) ++ d :: U₂ := by
      simp [SplitState.allBlocks, hU, List.append_assoc]
    have hall_st' : st'.allBlocks = (st.frozen.toList ++ U₁) ++ h :: h :: U₂ := by
      simp [st', SplitState.allBlocks, List.append_assoc]
    have hhx : h.x = d.x / 2 := by simp [h, BlockData.halfBlock, BlockData.x, hd_γ0]
    have hhy : h.y = d.y / 2 := by simp [h, BlockData.halfBlock, BlockData.y, hd_γ0]
    have hhmass : h.mass = d.mass / 2 := by unfold BlockData.mass; linarith [hhx, hhy]
    have hA' : listA st'.allBlocks = a := by
      rw [hall_st', ← hA, hall_st]
      simp only [listA, List.map_append, List.map_cons, List.sum_append, List.sum_cons, hhx]
      linarith
    have hB' : listB st'.allBlocks = b := by
      rw [hall_st', ← hB, hall_st]
      simp only [listB, List.map_append, List.map_cons, List.sum_append, List.sum_cons, hhy]
      linarith
    have hγU' : ∀ b' ∈ st'.unfrozen, b'.γ = 0 := by
      intro b' hb'
      simp only [st', List.mem_append, List.mem_cons] at hb'
      rcases hb' with h1 | rfl | rfl | h2
      · exact hγU b' (by rw [hU]; exact List.mem_append_left _ h1)
      · rfl
      · rfl
      · exact hγU b' (by rw [hU]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
    have hgr' : ∀ b' ∈ st'.allBlocks, b'.γ * b'.ρ = 0 := by
      intro b' hb'
      simp only [SplitState.allBlocks, List.mem_append] at hb'
      rcases hb' with h1 | h2
      · exact hgr b' (List.mem_append_left _ h1)
      · rw [hγU' b' h2, zero_mul]
    have hfr' : ∀ f, st'.frozen = some f → 1 < f.x + f.y ∨ ¬ IsLight a b st'.unfrozen := by
      intro f hf
      rcases hfr f hf with hheavy | hnl
      · exact Or.inl hheavy
      · right
        unfold IsLight at hnl ⊢
        push Not at hnl ⊢
        have hPA_le : listPA st.unfrozen ≤ listPA st'.unfrozen := by
          rw [hU]; exact listPA_split_ge U₁ U₂ d hd_γ0
        have hPD_le : listPD st.unfrozen ≤ listPD st'.unfrozen := by
          rw [hU]; exact listPD_split_ge U₁ U₂ d hd_γ0
        have h1 : a * listPA st.unfrozen ≤ a * listPA st'.unfrozen :=
          mul_le_mul_of_nonneg_left hPA_le ha0
        have h2 : b * listPD st.unfrozen ≤ b * listPD st'.unfrozen :=
          mul_le_mul_of_nonneg_left hPD_le hb0
        linarith
    have hw_le : wTilde a b c st'.allBlocks ≤ wTilde a b c st.allBlocks := by
      rw [hall_st', hall_st]
      have hgr_rem : ∀ b' ∈ (st.frozen.toList ++ U₁) ++ U₂, b'.γ * b'.ρ = 0 := by
        intro b' hb'
        apply hgr b'
        rw [hall_st]
        rcases List.mem_append.mp hb' with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
      exact split_light_block_le ha0 hb0 hc0 hcab (st.frozen.toList ++ U₁) U₂ d hd_γ0 hgr_rem
        (by simpa [List.append_assoc] using hlight)
    have hphi : st'.phiSq ≤ st.phiSq - ε ^ 2 / 2 := by
      have h1 : st'.phiSq = (U₁.map (fun b => b.mass ^ 2)).sum +
          h.mass ^ 2 + h.mass ^ 2 + (U₂.map (fun b => b.mass ^ 2)).sum := by
        simp only [st', SplitState.phiSq, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        ring
      have h2 : st.phiSq = (U₁.map (fun b => b.mass ^ 2)).sum +
          d.mass ^ 2 + (U₂.map (fun b => b.mass ^ 2)).sum := by
        simp only [SplitState.phiSq, hU, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        ring
      have hsq : ε ^ 2 ≤ d.mass ^ 2 := by nlinarith
      rw [h1, h2, hhmass]; linarith
    exact ⟨st', ⟨hA', hB', hgr', hγU', hfr'⟩, hw_le, hphi⟩
  · -- Non-light block: must have `st.frozen = none`, so freeze `d`
    have hnone : st.frozen = none := by
      cases hf : st.frozen with
      | none => rfl
      | some f =>
        exfalso
        rcases hfr f hf with hheavy | hnl
        · have hl : IsLight a b (f :: (U₁ ++ U₂)) :=
            light_of_heavy_other ha0 ha1 hb0 hb1 f hheavy (U₁ ++ U₂)
          apply hlight
          simpa [hf, List.append_assoc] using hl
        · have hA_eq : listA ([] ++ f :: U₁ ++ d :: U₂) = a := by
            simpa [SplitState.allBlocks, hf, hU, List.append_assoc] using hA
          have hB_eq : listB ([] ++ f :: U₁ ++ d :: U₂) = b := by
            simpa [SplitState.allBlocks, hf, hU, List.append_assoc] using hB
          rcases at_most_one_nonlight ha0 ha1 hb0 hb1 [] U₁ U₂ f d hA_eq hB_eq with h1 | h2
          · apply hnl
            simpa [hU] using h1
          · apply hlight
            simpa [hf, List.append_assoc] using h2
    let st' : SplitState := ⟨some d, U₁ ++ U₂⟩
    have hmv := wTilde_move_front a b c U₁ U₂ d
    have hall_st : st.allBlocks = U₁ ++ d :: U₂ := by simp [SplitState.allBlocks, hnone, hU]
    have hall_st' : st'.allBlocks = d :: (U₁ ++ U₂) := rfl
    have hA' : listA st'.allBlocks = a := by rw [hall_st', hmv.1, ← hall_st, hA]
    have hB' : listB st'.allBlocks = b := by rw [hall_st', hmv.2.1, ← hall_st, hB]
    have hγU' : ∀ b' ∈ st'.unfrozen, b'.γ = 0 := by
      intro b' hb'
      apply hγU b'; rw [hU]
      rcases List.mem_append.mp hb' with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
    have hgr' : ∀ b' ∈ st'.allBlocks, b'.γ * b'.ρ = 0 := by
      intro b' hb'
      rcases List.mem_cons.mp hb' with rfl | hb''
      · rw [hd_γ0, zero_mul]
      · rw [hγU' b' hb'', zero_mul]
    have hfr' : ∀ f, st'.frozen = some f → 1 < f.x + f.y ∨ ¬ IsLight a b st'.unfrozen := by
      intro f hf; cases hf; right
      simpa [st', hnone] using hlight
    have hw_le : wTilde a b c st'.allBlocks ≤ wTilde a b c st.allBlocks := by
      rw [hall_st', hall_st, hmv.2.2]
    have hphi : st'.phiSq ≤ st.phiSq - ε ^ 2 / 2 := by
      have h1 : st'.phiSq = (U₁.map (fun b => b.mass ^ 2)).sum + (U₂.map (fun b => b.mass ^ 2)).sum := by
        simp [st', SplitState.phiSq]
      have h2 : st.phiSq = (U₁.map (fun b => b.mass ^ 2)).sum +
          d.mass ^ 2 + (U₂.map (fun b => b.mass ^ 2)).sum := by
        simp only [SplitState.phiSq, hU, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
        ring
      have hsq : ε ^ 2 ≤ d.mass ^ 2 := by nlinarith
      linarith [sq_nonneg ε]
    exact ⟨st', ⟨hA', hB', hgr', hγU', hfr'⟩, hw_le, hphi⟩

private lemma exists_small_unfrozen_state {a b c ε : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hcab : c ≤ a * b) (hε : 0 < ε) :
    ∀ (n : ℕ) (st : SplitState), ValidState a b st → st.phiSq ≤ (n : ℝ) * (ε ^ 2 / 2) →
      ∃ st' : SplitState, ValidState a b st' ∧
        wTilde a b c st'.allBlocks ≤ wTilde a b c st.allBlocks ∧
        (∀ d ∈ st'.unfrozen, d.mass ≤ ε) := by
  intro n
  induction n with
  | zero =>
    intro st hv hphi
    refine ⟨st, hv, le_rfl, ?_⟩
    intro d hd
    by_contra hgt; push Not at hgt
    have h1 : d.mass ^ 2 ≤ st.phiSq := mem_mass_sq_le_phiSq hd
    have h2 : ε ^ 2 < d.mass ^ 2 := by nlinarith
    simp only [Nat.cast_zero, zero_mul] at hphi
    nlinarith
  | succ n ih =>
    intro st hv hphi
    by_cases hsmall : ∀ d ∈ st.unfrozen, d.mass ≤ ε
    · exact ⟨st, hv, le_rfl, hsmall⟩
    · push Not at hsmall
      obtain ⟨st₁, hv₁, hw₁, hphi₁⟩ :=
        step_valid_state ha0 ha1 hb0 hb1 hc0 hcab hε st hv hsmall
      have hphi₁_le : st₁.phiSq ≤ (n : ℝ) * (ε ^ 2 / 2) := by
        push_cast at hphi; linarith
      obtain ⟨st', hv', hw', hsmall'⟩ := ih st₁ hv₁ hphi₁_le
      exact ⟨st', hv', le_trans hw' hw₁, hsmall'⟩

private lemma listP0_ge_exp_sub_phiSq (U : List BlockData)
    (hγ : ∀ d ∈ U, d.γ = 0) (hm : ∀ d ∈ U, d.mass ≤ 1 / 2) :
    Real.exp (-(listA U + listB U) - (U.map (fun d => d.mass ^ 2)).sum) ≤ listP0 U := by
  induction U with
  | nil => simp [listA, listB, listP0]
  | cons d rest ih =>
    have hdγ : d.γ = 0 := hγ d (List.mem_cons_self ..)
    have hdm : d.mass ≤ 1 / 2 := hm d (List.mem_cons_self ..)
    have hrest := ih (fun b hb => hγ b (List.mem_cons_of_mem _ hb))
      (fun b hb => hm b (List.mem_cons_of_mem _ hb))
    have hρ_eq : d.ρ = 1 - d.mass := by
      unfold BlockData.mass BlockData.x BlockData.y; linarith [d.hsum, hdγ]
    have hd_exp : Real.exp (-d.mass - d.mass ^ 2) ≤ d.ρ := by
      rw [hρ_eq]; exact exp_neg_sub_sq_le_one_sub d.mass_nonneg hdm
    have hP0 : listP0 (d :: rest) = d.ρ * listP0 rest := by simp [listP0]
    rw [hP0]
    have hsumA : listA (d :: rest) = d.x + listA rest := by simp [listA]
    have hsumB : listB (d :: rest) = d.y + listB rest := by simp [listB]
    have hsumSq : ((d :: rest).map (fun b => b.mass ^ 2)).sum =
        d.mass ^ 2 + (rest.map (fun b => b.mass ^ 2)).sum := by simp
    rw [hsumA, hsumB, hsumSq]
    have hexp_eq : Real.exp (-(d.x + listA rest + (d.y + listB rest)) -
        (d.mass ^ 2 + (rest.map (fun b => b.mass ^ 2)).sum)) =
        Real.exp (-d.mass - d.mass ^ 2) *
        Real.exp (-(listA rest + listB rest) - (rest.map (fun b => b.mass ^ 2)).sum) := by
      rw [← Real.exp_add]; congr 1; unfold BlockData.mass; ring
    rw [hexp_eq]
    exact mul_le_mul hd_exp hrest (Real.exp_pos _).le d.hρ

private lemma phi_antitone {a b c p₁ q₁ p₂ q₂ : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (_hc0 : 0 ≤ c) (hcab : c ≤ a * b)
    (hp₁ : 0 ≤ p₁) (hpq₁ : p₁ ≤ q₁) (hq₁ : q₁ ≤ 1)
    (hp₂ : 0 ≤ p₂) (hpq₂ : p₂ ≤ q₂) (hq₂ : q₂ ≤ 1) :
    1 - a * q₁ - b * q₂ + c * (q₁ * q₂) ≤ 1 - a * p₁ - b * p₂ + c * (p₁ * p₂) := by
  have hid : (1 - a * p₁ - b * p₂ + c * (p₁ * p₂)) - (1 - a * q₁ - b * q₂ + c * (q₁ * q₂)) =
      (a - c * p₂) * (q₁ - p₁) + (b - c * q₁) * (q₂ - p₂) := by ring
  have h1 : 0 ≤ a - c * p₂ := by
    have hcp : c * p₂ ≤ a * b * 1 := by
      calc c * p₂ ≤ (a * b) * p₂ := mul_le_mul_of_nonneg_right hcab hp₂
        _ ≤ (a * b) * 1 := mul_le_mul_of_nonneg_left (le_trans hpq₂ hq₂) (mul_nonneg ha0 hb0)
    nlinarith
  have h2 : 0 ≤ b - c * q₁ := by
    have hcq : c * q₁ ≤ a * b * 1 := by
      calc c * q₁ ≤ (a * b) * q₁ := mul_le_mul_of_nonneg_right hcab (le_trans hp₁ hpq₁)
        _ ≤ (a * b) * 1 := mul_le_mul_of_nonneg_left hq₁ (mul_nonneg ha0 hb0)
    nlinarith
  have hnn : 0 ≤ (a - c * p₂) * (q₁ - p₁) + (b - c * q₁) * (q₂ - p₂) :=
    add_nonneg (mul_nonneg h1 (by linarith)) (mul_nonneg h2 (by linarith))
  linarith

/-- **Core continuous bound (`c > 0`):** Every `BlockData` list with sums `a, b ∈ [0, 1]` and
    `c = ab - (max (1 - a - b) 0)² / 4 > 0` satisfies `wTilde a b c L ≥ p²`. -/
theorem wTilde_ge_p_sq {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 < c) (hc_eq : c = a * b - (max (1 - (a + b)) 0) ^ 2 / 4)
    (L : List BlockData) (hA : listA L = a) (hB : listB L = b) :
    pConst ^ 2 ≤ wTilde a b c L := by
  have hcab : c ≤ a * b := by
    have : 0 ≤ (max (1 - (a + b)) 0) ^ 2 / 4 := by positivity
    linarith
  have hc1 : c ≤ 1 := by nlinarith
  obtain ⟨hA_red, hB_red, hgr_red, hw_red⟩ := overlap_reduction_list a b c hc0.le L
  obtain ⟨st₀, hv₀, hw₀⟩ :=
    init_valid_state ha1 hb1 (L.map BlockData.reduceOverlap) (hA_red.trans hA) (hB_red.trans hB) hgr_red
  apply le_of_forall_pos_le_add
  intro δ hδ
  set ε := min (1 / 2 : ℝ) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_δ : 2 * ε ≤ δ := by linarith [min_le_right (1 / 2 : ℝ) (δ / 2)]
  have hphi₀_le4 : st₀.phiSq ≤ 4 := by
    have hsumU : (st₀.unfrozen.map BlockData.mass).sum ≤ 2 := by
      rw [list_sum_mass_eq]
      have hA_le : listA st₀.unfrozen ≤ listA st₀.allBlocks := by
        simp only [SplitState.allBlocks, listA_append]
        linarith [listA_nonneg st₀.frozen.toList]
      have hB_le : listB st₀.unfrozen ≤ listB st₀.allBlocks := by
        simp only [SplitState.allBlocks, listB_append]
        linarith [listB_nonneg st₀.frozen.toList]
      linarith [hv₀.1, hv₀.2.1]
    have hmax2 : ∀ d ∈ st₀.unfrozen, d.mass ≤ 2 := fun d hd => by
      have := mem_mass_le_sum hd
      rw [← list_sum_mass_eq] at this
      linarith
    have hbd := list_sum_mass_sq_le_mul st₀.unfrozen 2 hmax2
    unfold SplitState.phiSq; linarith
  set N : ℕ := Nat.ceil (8 / ε ^ 2)
  have hphi₀_N : st₀.phiSq ≤ (N : ℝ) * (ε ^ 2 / 2) := by
    have hceil : 8 / ε ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε_pos
    have h1 : (8 / ε ^ 2) * (ε ^ 2 / 2) = 4 := by field_simp; ring
    have h2 : (8 / ε ^ 2) * (ε ^ 2 / 2) ≤ (N : ℝ) * (ε ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right hceil (by positivity)
    linarith
  obtain ⟨st, hv, hw_st, hsmall⟩ :=
    exists_small_unfrozen_state ha0 ha1 hb0 hb1 hc0.le hcab hε_pos N st₀ hv₀ hphi₀_N
  set U := st.unfrozen
  set a' := listA U
  set b' := listB U
  have hU_sum_le : a' + b' ≤ 2 := by
    have hA_le : a' ≤ listA st.allBlocks := by
      simp only [a', U, SplitState.allBlocks, listA_append]; linarith [listA_nonneg st.frozen.toList]
    have hB_le : b' ≤ listB st.allBlocks := by
      simp only [b', U, SplitState.allBlocks, listB_append]; linarith [listB_nonneg st.frozen.toList]
    linarith [hv.1, hv.2.1]
  have hphi_le : (U.map (fun d => d.mass ^ 2)).sum ≤ 2 * ε := by
    have hbd := list_sum_mass_sq_le_mul U ε hsmall
    rw [list_sum_mass_eq] at hbd
    have hnn : 0 ≤ a' + b' := add_nonneg (listA_nonneg U) (listB_nonneg U)
    nlinarith only [hbd, hU_sum_le, hnn, hε_pos]
  have hP0_U : Real.exp (-(a' + b')) - 2 * ε ≤ listP0 U := by
    have h1 := listP0_ge_exp_sub_phiSq U hv.2.2.2.1 (fun d hd => le_trans (hsmall d hd) hε_half)
    have h2 : Real.exp (-(a' + b') - 2 * ε) ≤ Real.exp (-(a' + b') - (U.map (fun d => d.mass ^ 2)).sum) :=
      Real.exp_le_exp.mpr (by linarith only [hphi_le])
    have h3 : Real.exp (-(a' + b') - 2 * ε) = Real.exp (-(a' + b')) * Real.exp (-2 * ε) := by
      rw [← Real.exp_add]; congr 1; ring
    have h4 : 1 - 2 * ε ≤ Real.exp (-2 * ε) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-2 * ε)
    have h5 : Real.exp (-(a' + b')) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith [listA_nonneg U, listB_nonneg U])
    have h6 : Real.exp (-(a' + b')) * (1 - 2 * ε) ≤ Real.exp (-(a' + b')) * Real.exp (-2 * ε) :=
      mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    have h7 : Real.exp (-(a' + b')) - 2 * ε ≤ Real.exp (-(a' + b')) * (1 - 2 * ε) := by
      nlinarith only [h5, hε_pos]
    linarith only [h1, h2, h3, h6, h7]
  have hfrozen_data : ∃ xf yf : ℝ, 0 ≤ xf ∧ xf ≤ 1 ∧ 0 ≤ yf ∧ yf ≤ 1 ∧
      xf + a' = a ∧ yf + b' = b ∧
      listPA st.allBlocks = (1 - xf) * listPA U ∧
      listPD st.allBlocks = (1 - yf) * listPD U ∧
      (1 - xf) * (1 - yf) * listP0 U ≤ listP0 st.allBlocks + listE st.allBlocks := by
    cases hf : st.frozen with
    | none =>
      refine ⟨0, 0, le_rfl, by norm_num, le_rfl, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
      · simpa [a', U, SplitState.allBlocks, hf] using hv.1
      · simpa [b', U, SplitState.allBlocks, hf] using hv.2.1
      · simp [U, SplitState.allBlocks, hf]
      · simp [U, SplitState.allBlocks, hf]
      · simp only [U, SplitState.allBlocks, hf, Option.toList_none, List.nil_append, sub_zero, one_mul]
        linarith [listE_nonneg st.unfrozen]
    | some f =>
      have hfgr : f.γ * f.ρ = 0 := hv.2.2.1 f (by simp [SplitState.allBlocks, hf])
      refine ⟨f.x, f.y, f.x_nonneg, f.x_le_one, f.y_nonneg, f.y_le_one, ?_, ?_, ?_, ?_, ?_⟩
      · have := hv.1; simp only [SplitState.allBlocks, hf, Option.toList_some, List.singleton_append,
            listA, List.map_cons, List.sum_cons] at this; exact this
      · have := hv.2.1; simp only [SplitState.allBlocks, hf, Option.toList_some, List.singleton_append,
            listB, List.map_cons, List.sum_cons] at this; exact this
      · simp [U, SplitState.allBlocks, hf, listPA]
      · simp [U, SplitState.allBlocks, hf, listPD]
      · have hall : st.allBlocks = f :: U := by simp [U, SplitState.allBlocks, hf]
        rw [hall]
        have hP0f : listP0 (f :: U) = f.ρ * listP0 U := by simp [listP0]
        have hEf : listE (f :: U) = f.α * f.β * listP0 U + f.ρ * listE U := rfl
        have hprod : (1 - f.x) * (1 - f.y) = f.ρ + f.α * f.β := by
          linarith [f.one_sub_x_mul_one_sub_y, hfgr]
        rw [hP0f, hEf, hprod]
        have hnn : 0 ≤ f.ρ * listE U := mul_nonneg f.hρ (listE_nonneg U)
        linarith only [hnn]
  obtain ⟨xf, yf, hxf0, hxf1, hyf0, hyf1, hax, hby, hPA_eq, hPD_eq, hPE_ge⟩ := hfrozen_data
  set PA_star := (1 - xf) * Real.exp (-a')
  set PD_star := (1 - yf) * Real.exp (-b')
  have hPA_le_star : listPA st.allBlocks ≤ PA_star := by
    rw [hPA_eq]; exact mul_le_mul_of_nonneg_left (listPA_le_exp_neg U) (by linarith only [hxf1])
  have hPD_le_star : listPD st.allBlocks ≤ PD_star := by
    rw [hPD_eq]; exact mul_le_mul_of_nonneg_left (listPD_le_exp_neg U) (by linarith only [hyf1])
  have hstar_prod : PA_star * PD_star = (1 - xf) * (1 - yf) * Real.exp (-(a' + b')) := by
    simp only [PA_star, PD_star]
    rw [show Real.exp (-(a' + b')) = Real.exp (-a') * Real.exp (-b') by rw [← Real.exp_add]; congr 1; ring]
    ring
  have hPE_star : PA_star * PD_star - 2 * ε ≤ listP0 st.allBlocks + listE st.allBlocks := by
    have hxy0 : 0 ≤ (1 - xf) * (1 - yf) := mul_nonneg (by linarith only [hxf1]) (by linarith only [hyf1])
    have hxy1 : (1 - xf) * (1 - yf) ≤ 1 := by nlinarith only [hxf0, hxf1, hyf0, hyf1]
    have hmul := mul_le_mul_of_nonneg_left hP0_U hxy0
    rw [hstar_prod]
    nlinarith only [hmul, hPE_ge, hxy1, hε_pos]
  have hw_star : 1 - a * PA_star - b * PD_star + c * (PA_star * PD_star) - 2 * ε ≤
      wTilde a b c st.allBlocks := by
    unfold wTilde
    have h1 : a * listPA st.allBlocks ≤ a * PA_star := mul_le_mul_of_nonneg_left hPA_le_star ha0
    have h2 : b * listPD st.allBlocks ≤ b * PD_star := mul_le_mul_of_nonneg_left hPD_le_star hb0
    have h3 : c * (PA_star * PD_star - 2 * ε) ≤ c * (listP0 st.allBlocks + listE st.allBlocks) :=
      mul_le_mul_of_nonneg_left hPE_star hc0.le
    have h4 : c * (2 * ε) ≤ 2 * ε := by nlinarith only [hc1, hε_pos]
    linarith only [h1, h2, h3, h4]
  have hPA_le_exp : PA_star ≤ Real.exp (-a) := by
    have h1 : 1 - xf ≤ Real.exp (-xf) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-xf)
    calc PA_star ≤ Real.exp (-xf) * Real.exp (-a') :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-a) := by rw [← Real.exp_add]; congr 1; linarith only [hax]
  have hPD_le_exp : PD_star ≤ Real.exp (-b) := by
    have h1 : 1 - yf ≤ Real.exp (-yf) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-yf)
    calc PD_star ≤ Real.exp (-yf) * Real.exp (-b') :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-b) := by rw [← Real.exp_add]; congr 1; linarith only [hby]
  have hphi_mon := phi_antitone ha0 ha1 hb0 hb1 hc0.le hcab
    (mul_nonneg (by linarith only [hxf1]) (Real.exp_pos _).le) hPA_le_exp
    (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith only [ha0]))
    (mul_nonneg (by linarith only [hyf1]) (Real.exp_pos _).le) hPD_le_exp
    (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith only [hb0]))
  have hphi_p := phi_exp_ge_p_sq ha0 ha1 hb0 hb1 hc0 hc_eq
  linarith only [hphi_p, hphi_mon, hw_star, hw_st, hw₀, hw_red, hε_δ]

/-- **`c ≤ 0` algebraic branch of `Theorem 7.7`:** Gives `W ≥ 1/2 > 2/5 > p²`. -/
lemma classa_bound_of_c_nonpos {a b c PA PD P0 E : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc_eq : c = a * b - (max (1 - (a + b)) 0) ^ 2 / 4) (hc_le : c ≤ 0)
    (hPA : PA ≤ Real.exp (-a)) (hPD : PD ≤ Real.exp (-b))
    (hP0_le : P0 ≤ 1) (hE : 0 ≤ E) :
    pConst ^ 2 ≤ 1 - a * PA - b * PD + c * P0 + E := by
  set u := a + b
  set v := a * b
  have hu0 : 0 ≤ u := by linarith
  have hv0 : 0 ≤ v := mul_nonneg ha0 hb0
  have hu1 : u ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hmax : max (1 - u) 0 = 0 := max_eq_right (by linarith)
    have hpos : 0 < a ∧ 0 < b := ⟨by linarith, by linarith⟩
    have hc_pos : 0 < c := by rw [hc_eq, hmax]; nlinarith
    linarith
  have hmax : max (1 - u) 0 = 1 - u := max_eq_left (by linarith)
  have hc_val : c = v - (1 - u) ^ 2 / 4 := by rw [hc_eq, hmax]
  have hv_le : v ≤ (1 - u) ^ 2 / 4 := by linarith
  have h1a : 0 < 1 + a := by linarith
  have h1b : 0 < 1 + b := by linarith
  have h1u : 0 < 1 + u := by linarith
  have h1uv : 0 < 1 + u + v := by linarith
  have hPA_inv : PA ≤ (1 + a)⁻¹ := by
    have hexp : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    have hmul : (1 + a) * Real.exp (-a) ≤ 1 := by
      calc (1 + a) * Real.exp (-a) ≤ Real.exp a * Real.exp (-a) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-a) ≤ (1 + a)⁻¹ := by
      rw [← one_div, le_div_iff₀' h1a]; exact hmul
    linarith
  have hPD_inv : PD ≤ (1 + b)⁻¹ := by
    have hexp : 1 + b ≤ Real.exp b := by linarith [Real.add_one_le_exp b]
    have hmul : (1 + b) * Real.exp (-b) ≤ 1 := by
      calc (1 + b) * Real.exp (-b) ≤ Real.exp b * Real.exp (-b) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-b) ≤ (1 + b)⁻¹ := by
      rw [← one_div, le_div_iff₀' h1b]; exact hmul
    linarith
  have hsum_ab : a * PA + b * PD ≤ (u + 2 * v) / (1 + u) := by
    have h1 : a * PA + b * PD ≤ a / (1 + a) + b / (1 + b) := by
      have haP := mul_le_mul_of_nonneg_left hPA_inv ha0
      have hbP := mul_le_mul_of_nonneg_left hPD_inv hb0
      simp only [div_eq_mul_inv]; linarith
    have h2 : a / (1 + a) + b / (1 + b) = (u + 2 * v) / (1 + u + v) := by
      have hne1 : (1 + a) ≠ 0 := h1a.ne'
      have hne2 : (1 + b) ≠ 0 := h1b.ne'
      have hne3 : (1 + u + v) ≠ 0 := h1uv.ne'
      field_simp; simp only [u, v]; ring
    have h3 : (u + 2 * v) / (1 + u + v) ≤ (u + 2 * v) / (1 + u) :=
      div_le_div_of_nonneg_left (by linarith) h1u (by linarith)
    linarith
  have hchain : (u + 2 * v) / (1 + u) + (1 - u) ^ 2 / 4 - v ≤ 1 / 2 := by
    have hstep1 : (u + 2 * v) / (1 + u) + (1 - u) ^ 2 / 4 - v =
        u / (1 + u) + (1 - u) ^ 2 / 4 + ((1 - u) / (1 + u)) * v := by
      field_simp; ring
    have hstep2 : u / (1 + u) + (1 - u) ^ 2 / 4 + ((1 - u) / (1 + u)) * v ≤
        u / (1 + u) + (1 - u) ^ 2 / 4 + ((1 - u) / (1 + u)) * ((1 - u) ^ 2 / 4) := by
      have hcoef : 0 ≤ (1 - u) / (1 + u) := div_nonneg (by linarith) h1u.le
      nlinarith
    have hstep3 : u / (1 + u) + (1 - u) ^ 2 / 4 + ((1 - u) / (1 + u)) * ((1 - u) ^ 2 / 4) =
        (1 + u ^ 2) / (2 * (1 + u)) := by
      field_simp; ring
    have hstep4 : (1 + u ^ 2) / (2 * (1 + u)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  have hW_ge_half : (1 / 2 : ℝ) ≤ 1 - a * PA - b * PD + c * P0 + E := by
    have hcP0 : c ≤ c * P0 := by nlinarith
    linarith
  linarith [pConst_sq_lt_two_fifths]

end ContinuousTypeC

end BipartiteChoice
