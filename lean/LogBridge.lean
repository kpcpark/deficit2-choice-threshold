import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import SplitAlgebra

namespace XilonLog
open Finset
open scoped BigOperators

noncomputable def majorant (n : ℕ) (u : ℝ) : ℝ :=
  (∑ j ∈ range n, u^j/((j : ℝ)+1)) + u^n/(((n : ℝ)+1)*(1-u))

theorem majorant_nonneg (n : ℕ) {u : ℝ} (hu₀ : 0 ≤ u) (hu : u < 1) :
    0 ≤ majorant n u := by
  unfold majorant
  have : 0 ≤ 1-u := by linarith
  exact add_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity)

/-- Taylor majorant with the first omitted denominator retained. -/
theorem neg_log_le (n : ℕ) {z u : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u) (hu : u < 1) :
    -Real.log (1-z) ≤ z * majorant n u := by
  let f (k : ℕ) := z^(k+1)/((k : ℝ)+1)
  have hu₀ : 0 ≤ u := hz.trans hzu
  have hs : HasSum f (-Real.log (1-z)) :=
    Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg hz]; exact hzu.trans_lt hu)
  have hs' : Summable (fun k : ℕ => f (k+n)) := (summable_nat_add_iff n).mpr hs.summable
  have sumEq := hs.summable.sum_add_tsum_nat_add n
  rw [hs.tsum_eq] at sumEq
  have hpre : (∑ k ∈ range n, f k) ≤ z * ∑ k ∈ range n, u^k/((k : ℝ)+1) := by
    rw [mul_sum]
    apply sum_le_sum
    intro k _
    dsimp [f]
    rw [pow_succ', mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hz hzu k) (by positivity)) hz
  let coef := z*u^n/((n : ℝ)+1)
  have scoef := (summable_geometric_of_lt_one hu₀ hu).mul_left coef
  have hf (k : ℕ) : f (k+n) ≤ coef*u^k := by
    have hnum : z^((k+n)+1) ≤ z*u^n*u^k := by
      rw [pow_succ', pow_add]
      have h := mul_le_mul (pow_le_pow_left₀ hz hzu k) (pow_le_pow_left₀ hz hzu n)
        (pow_nonneg hz _) (pow_nonneg hu₀ _)
      calc
        _ ≤ z*(u^k*u^n) := mul_le_mul_of_nonneg_left h hz
        _ = _ := by ring
    dsimp [f,coef]
    rw [div_mul_eq_mul_div]
    refine (div_le_div_of_nonneg_right hnum (by positivity)).trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  have htail := hs'.tsum_le_tsum hf scoef
  rw [(summable_geometric_of_lt_one hu₀ hu).tsum_mul_left, tsum_geometric_of_lt_one hu₀ hu] at htail
  have heq : coef * (1-u)⁻¹ = z*(u^n/(((n : ℝ)+1)*(1-u))) := by
    dsimp [coef]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [heq] at htail
  rw [← sumEq, majorant, mul_add]
  exact add_le_add hpre htail

theorem single_bounds (n : ℕ) {z u : ℝ} (hz : 0 ≤ z) (hzu : z ≤ u) (hu : u < 1) :
    Real.exp (-(majorant n u)*z) ≤ 1-z ∧ 1-z ≤ Real.exp (-z) := by
  have hpos : 0 < 1-z := by linarith
  have hlog := neg_log_le n hz hzu hu
  constructor
  · rw [← Real.exp_log hpos, Real.exp_le_exp]
    linarith only [hlog]
  · linarith only [Real.add_one_le_exp (-z)]

/-- Products over all the remaining blocks. -/
theorem product_bounds {ι : Type*} (s : Finset ι) (w : ι → ℝ) (n : ℕ) (u : ℝ)
    (hu : u < 1) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ u) :
    Real.exp (-(majorant n u)*(∑ i ∈ s, w i)) ≤ ∏ i ∈ s, (1-w i) ∧
    (∏ i ∈ s, (1-w i)) ≤ Real.exp (-(∑ i ∈ s, w i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hl,hr⟩ := ih (fun j hj => hw j (mem_insert_of_mem hj))
    obtain ⟨hi₀,hi₁⟩ := hw i (mem_insert_self i s)
    obtain ⟨hb₀,hb₁⟩ := single_bounds n hi₀ hi₁ hu
    rw [sum_insert hi, prod_insert hi, mul_add, Real.exp_add, neg_add, Real.exp_add]
    constructor
    · exact mul_le_mul hb₀ hl (Real.exp_pos _).le (by linarith)
    · exact mul_le_mul hb₁ hr ((Real.exp_pos _).le.trans hl) (Real.exp_pos _).le

noncomputable def base (g a₀ : ℝ) : ℝ :=
  min (Real.exp (-g)) (a₀ * Real.exp (-a₀*g))

/-- The factor a exp(-a g) is bounded below by the lesser endpoint. -/
theorem endpoint_lower {a₀ a g : ℝ} (ha₀ : 0 < a₀) (h₁ : a₀ ≤ a) (h₂ : a ≤ 1) :
    base g a₀ ≤ a * Real.exp (-a*g) := by
  obtain ⟨p,hp₀,hp₁,hp⟩ := XILONAI.SplitAlgebra.interval_parameter h₁ h₂
  have ha : 0 < a := ha₀.trans_le h₁
  have h1p : 0 ≤ 1-p := sub_nonneg.mpr hp₁
  have hh := strictConcaveOn_log_Ioi.concaveOn.2
    (show a₀ ∈ Set.Ioi (0 : ℝ) from ha₀) (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by simp)
    h1p hp₀ (show 1-p+p=1 by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at hh
  rw [← (show a = (1-p)*a₀+p from by simpa only [mul_one] using hp)] at hh
  have hm : 0 < base g a₀ := lt_min (Real.exp_pos _) (mul_pos ha₀ (Real.exp_pos _))
  apply (Real.log_le_log_iff hm (mul_pos ha (Real.exp_pos _))).mp
  rw [Real.log_mul ha.ne' (Real.exp_ne_zero _), Real.log_exp]
  have h0 := Real.log_le_log hm (min_le_right (Real.exp (-g)) (a₀*Real.exp (-a₀*g)))
  rw [Real.log_mul ha₀.ne' (Real.exp_ne_zero _), Real.log_exp] at h0
  have h1 := Real.log_le_log hm (min_le_left (Real.exp (-g)) (a₀*Real.exp (-a₀*g)))
  rw [Real.log_exp] at h1
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h0 h1p) (mul_le_mul_of_nonneg_left h1 hp₀)
  nlinarith only [hcomb, hh, hp, congrArg (fun t : ℝ => t*g) hp]

theorem endpoint_upper (a : ℝ) : a * Real.exp (-a) ≤ Real.exp (-1) := by
  calc
    _ ≤ Real.exp (a-1) * Real.exp (-a) :=
      mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (a-1)]) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Abstract one-side box lemma: the selected contribution is removed from the total a. -/
theorem side_box {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {u a₀ a l h : ℝ} (hu : u < 1)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ u)
    (hu₀ : 0 ≤ u) (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a) (ha₂ : a ≤ 1)
    (hs₀ : l ≤ a-∑ i ∈ s, w i) (hs₁ : a-∑ i ∈ s, w i ≤ h) :
    base (majorant 16 u) a₀ * Real.exp (majorant 16 u*l) ≤ a*∏ i ∈ s, (1-w i) ∧
    a*∏ i ∈ s, (1-w i) ≤ Real.exp (h-1) := by
  let g := majorant 16 u
  let sum := ∑ i ∈ s, w i
  have ha : 0 < a := ha₀.trans_le ha₁
  have hg := majorant_nonneg 16 hu₀ hu
  have hh := product_bounds s w 16 u hu hw
  change _ ≤ ∏ i ∈ s, (1-w i) ∧ _ at hh
  constructor
  · calc
      _ ≤ (a * Real.exp (-a*g)) * Real.exp (g*l) :=
        mul_le_mul_of_nonneg_right (endpoint_lower ha₀ ha₁ ha₂) (Real.exp_pos _).le
      _ ≤ (a * Real.exp (-a*g)) * Real.exp (g*(a-sum)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp_of_le (mul_le_mul_of_nonneg_left hs₀ hg))
          (mul_nonneg ha.le (Real.exp_pos _).le)
      _ = a * Real.exp (-g*sum) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh.1 ha.le
  · calc
      _ ≤ a * Real.exp (-sum) := mul_le_mul_of_nonneg_left hh.2 ha.le
      _ = (a * Real.exp (-a)) * Real.exp (a-sum) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ Real.exp (-1) * Real.exp h := by
        exact mul_le_mul (endpoint_upper a) (Real.exp_le_exp_of_le hs₁)
          (Real.exp_pos _).le (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

#print axioms neg_log_le
#print axioms product_bounds
#print axioms side_box
end XilonLog
