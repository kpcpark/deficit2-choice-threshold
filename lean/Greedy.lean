import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace XilonGreedy
open Finset Filter
open scoped BigOperators Topology

/-- A labelled greedy run. Labels allow two equal masses to be tracked separately. -/
structure Run (ι : Type*) [DecidableEq ι] where
  active : ℕ → Finset ι
  mass : ι → ℝ
  pick : ℕ → ι
  left : ℕ → ι
  right : ℕ → ι
  nonneg : ∀ i, 0 ≤ mass i
  selected : ∀ t, pick t ∈ active t
  maximal : ∀ t i, i ∈ active t → mass i ≤ mass (pick t)
  freshLeft : ∀ t, left t ∉ active t
  freshRight : ∀ t, right t ∉ active t
  distinct : ∀ t, left t ≠ right t
  step : ∀ t, active (t+1) = insert (left t) (insert (right t) ((active t).erase (pick t)))
  halfLeft : ∀ t, mass (left t) = mass (pick t) / 2
  halfRight : ∀ t, mass (right t) = mass (pick t) / 2

namespace Run
variable {ι : Type*} [DecidableEq ι] (R : Run ι)

noncomputable def peak (t : ℕ) : ℝ := R.mass (R.pick t)
noncomputable def energy (t : ℕ) : ℝ := ∑ i ∈ R.active t, (R.mass i)^2

theorem peak_nonneg (t : ℕ) : 0 ≤ R.peak t := R.nonneg _

theorem energy_nonneg (t : ℕ) : 0 ≤ R.energy t := sum_nonneg fun _ _ => sq_nonneg _

theorem energy_step (t : ℕ) : R.energy (t+1) + (R.peak t)^2/2 = R.energy t := by
  let s := (R.active t).erase (R.pick t)
  have hr : R.right t ∉ s := fun h => R.freshRight t (mem_of_mem_erase h)
  have hl : R.left t ∉ insert (R.right t) s := by
    simp only [mem_insert, not_or]
    exact ⟨R.distinct t, fun h => R.freshLeft t (mem_of_mem_erase h)⟩
  have he : (∑ i ∈ s, (R.mass i)^2) + (R.mass (R.pick t))^2 = R.energy t :=
    sum_erase_add _ _ (R.selected t)
  unfold energy peak
  rw [R.step t]
  change (∑ i ∈ insert (R.left t) (insert (R.right t) s), (R.mass i)^2) + _ = _
  rw [sum_insert hl, sum_insert hr, R.halfLeft, R.halfRight]
  dsimp [energy] at he
  nlinarith only [he]

theorem peak_step (t : ℕ) : R.peak (t+1) ≤ R.peak t := by
  have hs := R.selected (t+1)
  rw [R.step, mem_insert, mem_insert] at hs
  rcases hs with h | h | h
  · unfold peak
    rw [h,R.halfLeft]
    linarith only [R.nonneg (R.pick t)]
  · unfold peak
    rw [h,R.halfRight]
    linarith only [R.nonneg (R.pick t)]
  · exact R.maximal t _ (mem_of_mem_erase h)

theorem peak_antitone : Antitone R.peak := antitone_nat_of_succ_le R.peak_step

theorem energy_telescope (t : ℕ) :
    R.energy t + (∑ j ∈ range t, (R.peak j)^2/2) = R.energy 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ]
    linarith only [R.energy_step t, ih]

/-- Every step before t has peak at least the current peak. -/
theorem quantitative_peak (t : ℕ) :
    (t : ℝ) * (R.peak t)^2/2 ≤ R.energy 0 := by
  calc
    _ = ∑ _ ∈ range t, (R.peak t)^2/2 := by simp [mul_div_assoc]
    _ ≤ ∑ j ∈ range t, (R.peak j)^2/2 := by
      apply sum_le_sum
      intro j hj
      have hh := R.peak_antitone (Nat.le_of_lt (mem_range.mp hj))
      have hs := pow_le_pow_left₀ (R.peak_nonneg t) hh 2
      linarith only [hs]
    _ ≤ _ := by linarith only [R.energy_telescope t, R.energy_nonneg t]

theorem eventually_peak_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, R.peak t < ε := by
  obtain ⟨T, hT⟩ := exists_nat_gt (R.energy 0 / (ε^2/2))
  refine ⟨T, fun t ht => ?_⟩
  by_contra! h
  have hs := pow_le_pow_left₀ hε.le h 2
  have hc := (div_lt_iff₀ (by positivity : 0 < ε^2/2)).mp hT
  have htR : (T : ℝ) ≤ t := by exact_mod_cast ht
  have h₁ := mul_le_mul_of_nonneg_right htR (by positivity : 0 ≤ ε^2/2)
  have h₂ := mul_le_mul_of_nonneg_left (show ε^2/2 ≤ (R.peak t)^2/2 by linarith)
    (Nat.cast_nonneg (α := ℝ) t)
  linarith only [R.quantitative_peak t,hc,h₁,h₂]

theorem peak_limit : Tendsto R.peak atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro l hl
    exact Eventually.of_forall fun t => hl.trans_le (R.peak_nonneg t)
  · intro u hu
    exact eventually_atTop.2 (R.eventually_peak_lt hu)

theorem persists {i : ι} {t : ℕ} (hi : i ∈ R.active t) (hn : i ≠ R.pick t) :
    i ∈ R.active (t+1) := by
  rw [R.step]
  exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hn,hi⟩))

/-- Every positive labelled block that is present must really be selected later. -/
theorem eventually_selected {i : ι} {t₀ : ℕ} (ha : i ∈ R.active t₀) (hp : 0 < R.mass i) :
    ∃ t ≥ t₀, R.pick t = i := by
  by_contra! hn
  obtain ⟨T,hT⟩ := R.eventually_peak_lt hp
  have hactive (n : ℕ) : i ∈ R.active (t₀+n) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      exact R.persists ih (Ne.symm (hn (t₀+n) (by omega)))
  exact (not_lt_of_ge (R.maximal (t₀+T) i (hactive T))) (hT _ (by omega))

theorem children_at_next (t : ℕ) : R.left t ∈ R.active (t+1) ∧ R.right t ∈ R.active (t+1) := by
  rw [R.step]
  simp

/-- Any finite path of left/right choices reaches a descendant that really splits.
    The returned time is at least the start time plus the length of the path. -/
theorem finite_path {i : ι} {t₀ : ℕ} (ha : i ∈ R.active t₀) (hp : 0 < R.mass i)
    (path : List Bool) :
    ∃ t ≥ t₀+path.length, R.peak t = R.mass i/(2:ℝ)^path.length := by
  induction path generalizing i t₀ with
  | nil =>
    obtain ⟨t,ht,he⟩ := R.eventually_selected ha hp
    exact ⟨t, by simpa using ht, by simp [peak,he]⟩
  | cons b path ih =>
    obtain ⟨t,ht,he⟩ := R.eventually_selected ha hp
    let j := if b then R.left t else R.right t
    have hj : j ∈ R.active (t+1) := by
      cases b
      · exact (R.children_at_next t).2
      · exact (R.children_at_next t).1
    have hjm : R.mass j = R.mass i/2 := by
      cases b
      · simpa [j, he] using R.halfRight t
      · simpa [j, he] using R.halfLeft t
    obtain ⟨t',ht',he'⟩ := ih hj (by rw [hjm]; positivity)
    refine ⟨t', by simp only [List.length_cons]; omega, ?_⟩
    rw [he',hjm,List.length_cons,pow_succ]
    simp only [div_div]
    ring

#print axioms energy_step
#print axioms quantitative_peak
#print axioms peak_limit
#print axioms eventually_selected
#print axioms finite_path
end Run
end XilonGreedy
