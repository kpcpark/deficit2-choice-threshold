import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Soundness of the outward rounding in certificat_tip_C.py.
    The positive recurrence sums terms 0 to 24 and adds a bound on the tail;
    the negative branch inverts the positive enclosure. -/
namespace XilonExp

open Finset
def D : ℕ := 10000000
def S : ℕ := 10000000000000000000

def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

private theorem le_cdiv_mul (a b : ℕ) (hb : 0 < b) : a ≤ cdiv a b * b := by
  have hn := (Nat.div_lt_iff_lt_mul hb).mp
    (Nat.lt_succ_self ((a + b - 1) / b))
  rw [Nat.succ_mul] at hn
  unfold cdiv
  omega

private theorem floor_real (a b : ℕ) (hb : 0 < b) :
    (↑(a / b) : ℝ) ≤ (a : ℝ) / b := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceil_real (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ (↑(cdiv a b) : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast le_cdiv_mul a b hb

def term (up : Bool) (z : ℕ) : ℕ → ℕ
  | 0 => S
  | k + 1 =>
    let a := term up z k * z
    let b := D * (k + 1)
    if up then cdiv a b else a / b

noncomputable def x (z : ℕ) : ℝ := (z : ℝ) / D
noncomputable def taylorTerm (z : ℕ) (k : ℕ) : ℝ := (S : ℝ) * (x z ^ k / k.factorial)

private theorem next (z k : ℕ) :
    taylorTerm z (k + 1) = taylorTerm z k * z / (↑(D * (k + 1)) : ℝ) := by
  unfold taylorTerm x
  rw [pow_succ, Nat.factorial_succ]
  push_cast
  have hd : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  field_simp [hd.ne', hk.ne', hf.ne']

theorem term_bounds (z k : ℕ) :
    (term false z k : ℝ) ≤ taylorTerm z k ∧ taylorTerm z k ≤ (term true z k : ℝ) := by
  induction k with
  | zero => simp [term, taylorTerm]
  | succ k h =>
    have hb : 0 < D * (k + 1) := Nat.mul_pos (by decide) (Nat.succ_pos k)
    have hbR : (0 : ℝ) < ↑(D * (k+1)) := by exact_mod_cast hb
    have hz : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg z
    rw [next]
    constructor
    · simp only [term, Bool.false_eq_true, if_false]
      refine (floor_real _ _ hb).trans ?_
      rw [Nat.cast_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.1 hz) hbR.le
    · simp only [term, if_true]
      refine le_trans ?_ (ceil_real _ _ hb)
      simpa only [Nat.cast_mul] using
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h.2 hz) hbR.le)

def lower (z : ℕ) : ℕ := ∑ k ∈ range 25, term false z k
def upper (z : ℕ) : ℕ := (∑ k ∈ range 25, term true z k) + 2 * term true z 25

theorem exp_tail {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 4) :
    Real.exp y ≤ (∑ k ∈ range 25, y ^ k / (k.factorial : ℝ)) +
      (y ^ 25 / ((25 : ℕ).factorial : ℝ)) * 2 := by
  have h : ‖(y : ℂ)‖ / ↑(Nat.succ 25) ≤ (1 : ℝ) / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
    norm_num
    linarith
  have h' := Complex.exp_bound' (x := (y : ℂ)) (n := 25) h
  simp only [← Complex.ofReal_exp, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_sum, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hy] at h'
  linarith [(le_abs_self _).trans h']

theorem positive_bounds (z : ℕ) (hz : z ≤ 4 * D) :
    (lower z : ℝ) ≤ (S : ℝ) * Real.exp (x z) ∧
    (S : ℝ) * Real.exp (x z) ≤ (upper z : ℝ) := by
  have hx : 0 ≤ x z := by unfold x; positivity
  have hx' : x z ≤ 4 := by
    unfold x
    apply (div_le_iff₀ (by norm_num [D])).2
    exact_mod_cast hz
  have hs : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  have lo : (lower z : ℝ) ≤ ∑ k ∈ range 25, taylorTerm z k := by
    unfold lower
    rw [Nat.cast_sum]
    exact sum_le_sum (fun k _ => (term_bounds z k).1)
  have hi : (∑ k ∈ range 25, taylorTerm z k) ≤ (∑ k ∈ range 25, (term true z k : ℝ)) :=
    sum_le_sum (fun k _ => (term_bounds z k).2)
  have ht := (term_bounds z 25).2
  simp only [taylorTerm, ← mul_sum] at lo hi ht
  constructor
  · exact lo.trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx 25) hs)
  · have hb := mul_le_mul_of_nonneg_left (exp_tail hx hx') hs
    unfold upper
    push_cast
    linarith only [hi, ht, hb]

theorem lower_pos (z : ℕ) : 0 < lower z := by
  have h : term false z 0 ≤ lower z :=
    single_le_sum (f := term false z) (fun _ _ => Nat.zero_le _) (by simp)
  have hs : 0 < term false z 0 := by change 0 < S; decide
  exact hs.trans_le h

def negLower (z : ℕ) : ℕ := S * S / upper z
def negUpper (z : ℕ) : ℕ := cdiv (S * S) (lower z)

theorem negative_bounds (z : ℕ) (hz : z ≤ 4 * D) :
    (negLower z : ℝ) ≤ (S : ℝ) * Real.exp (-x z) ∧
    (S : ℝ) * Real.exp (-x z) ≤ (negUpper z : ℝ) := by
  have hs : (0 : ℝ) < (S : ℝ) := by norm_num [S]
  have he := Real.exp_pos (x z)
  have hse := mul_pos hs he
  have hlo : (0 : ℝ) < (lower z : ℝ) := by exact_mod_cast lower_pos z
  have h := positive_bounds z hz
  have hu : (0 : ℝ) < (upper z : ℝ) := hse.trans_le h.2
  have huN : 0 < upper z := by exact_mod_cast hu
  rw [Real.exp_neg, ← div_eq_mul_inv]
  constructor
  · unfold negLower
    refine (floor_real _ _ huN).trans ?_
    rw [Nat.cast_mul]
    apply (div_le_div_iff₀ hu he).2
    calc
      (S : ℝ) * S * Real.exp (x z) = S * (S * Real.exp (x z)) := mul_assoc .. 
      _ ≤ S * upper z := mul_le_mul_of_nonneg_left h.2 hs.le
  · unfold negUpper
    refine le_trans ?_ (ceil_real _ _ (lower_pos z))
    rw [Nat.cast_mul]
    apply (div_le_div_iff₀ he hlo).2
    calc
      (S : ℝ) * lower z ≤ S * (S * Real.exp (x z)) := mul_le_mul_of_nonneg_left h.1 hs.le
      _ = S * S * Real.exp (x z) := (mul_assoc ..).symm

def gridLower : ℤ → ℕ
  | .ofNat n => lower n
  | .negSucc n => negLower (n + 1)

def gridUpper : ℤ → ℕ
  | .ofNat n => upper n
  | .negSucc n => negUpper (n + 1)

theorem grid_bounds (z : ℤ) (hl : -(4 * (D : ℤ)) ≤ z) (hu : z ≤ 4 * (D : ℤ)) :
    (gridLower z : ℝ) ≤ (S : ℝ) * Real.exp ((z : ℝ) / D) ∧
    (S : ℝ) * Real.exp ((z : ℝ) / D) ≤ (gridUpper z : ℝ) := by
  cases z with
  | ofNat n =>
    change (n : ℤ) ≤ 4 * (D : ℤ) at hu
    have hn : n ≤ 4 * D := by exact_mod_cast hu
    have hc : ((Int.ofNat n : ℤ) : ℝ) = (n : ℝ) := Int.cast_natCast n
    rw [hc]
    exact positive_bounds n hn
  | negSucc n =>
    have hcast : ((Int.negSucc n : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) := Int.cast_negSucc n
    have hn : n + 1 ≤ 4 * D := by omega
    rw [hcast, neg_div]
    exact negative_bounds (n+1) hn

def zfloor (a b : ℤ) : ℤ := a * (D : ℤ) / b
def zceil (a b : ℤ) : ℤ := -zfloor (-a) b

/-- Grid floor, using Euclidean division even for negative numerators. -/
theorem zfloor_le (a b : ℤ) (hb : 0 < b) :
    (zfloor a b : ℝ) / D ≤ (a : ℝ) / b := by
  have hd : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  apply (div_le_div_iff₀ hd hb').2
  exact_mod_cast (Int.ediv_mul_le (a * (D : ℤ)) hb.ne' : zfloor a b * b ≤ a * D)

theorem le_zceil (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) / b ≤ (zceil a b : ℝ) / D := by
  have h := zfloor_le (-a) b hb
  rw [Int.cast_neg, neg_div] at h
  unfold zceil
  rw [Int.cast_neg, neg_div]
  have hn := neg_le_neg h
  rwa [neg_neg] at hn

private theorem floor_in_range (a b : ℤ) (hb : 0 < b)
    (hl : -(4 * b) ≤ a) (hu : a ≤ 4 * b) :
    -(4 * (D : ℤ)) ≤ zfloor a b ∧ zfloor a b ≤ 4 * (D : ℤ) := by
  have hd : (0 : ℤ) ≤ (D : ℤ) := by norm_num [D]
  constructor
  · apply Int.le_ediv_of_mul_le hb
    convert Int.mul_le_mul_of_nonneg_right hl hd using 1; ring
  · apply Int.ediv_le_of_le_mul hb
    convert Int.mul_le_mul_of_nonneg_right hu hd using 1; ring

def expL (a b : ℤ) : ℕ := gridLower (zfloor a b) * D / S
def expU (a b : ℤ) : ℕ := cdiv (gridUpper (zceil a b) * D) S

/-- Both returned integers have scale D, as in the Python certificate. -/
theorem wrapper_bounds (a b : ℤ) (hb : 0 < b)
    (hl : -(4 * b) ≤ a) (hu : a ≤ 4 * b) :
    (expL a b : ℝ) ≤ (D : ℝ) * Real.exp ((a : ℝ) / b) ∧
    (D : ℝ) * Real.exp ((a : ℝ) / b) ≤ (expU a b : ℝ) := by
  have hS : 0 < S := by decide
  have hs : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hd : (0 : ℝ) ≤ (D : ℝ) := by norm_num [D]
  have hr := floor_in_range a b hb hl hu
  have hr' := floor_in_range (-a) b hb (by omega) (by omega)
  have hc : -(4 * (D : ℤ)) ≤ zceil a b ∧ zceil a b ≤ 4 * (D : ℤ) := by
    unfold zceil
    omega
  have hlo := (grid_bounds _ hr.1 hr.2).1.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp_of_le (zfloor_le a b hb)) hs.le)
  have hhi := (mul_le_mul_of_nonneg_left (Real.exp_le_exp_of_le (le_zceil a b hb)) hs.le).trans
    (grid_bounds _ hc.1 hc.2).2
  constructor
  · unfold expL
    refine (floor_real _ _ hS).trans ?_
    rw [Nat.cast_mul]
    apply (div_le_iff₀ hs).2
    simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_right hlo hd
  · unfold expU
    refine le_trans ?_ (ceil_real _ _ hS)
    rw [Nat.cast_mul]
    apply (le_div_iff₀ hs).2
    simpa only [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_right hhi hd

/-- The more precise constants used separately by the type-C proof. -/
theorem inverse_e_bounds :
    (36787944117 : ℝ) / 10^11 < Real.exp (-1) ∧
    Real.exp (-1) < (36787944118 : ℝ) / 10^11 := by
  have h := negative_bounds D (by norm_num [D] : D ≤ 4 * D)
  have hc : x D = 1 := by norm_num [x, D]
  have hl : negLower D = 3678794411714423214 := by decide +kernel
  have hu : negUpper D = 3678794411714423218 := by decide +kernel
  rw [hc, hl, hu] at h
  have hs : (S : ℝ) = 10000000000000000000 := by norm_num [S]
  rw [hs] at h
  have hlo := h.1
  have hhi := h.2
  norm_num at hlo hhi ⊢
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

theorem inverse_e_product : (93 : ℝ) / 400 < Real.exp (-1) * (1 - Real.exp (-1)) := by
  have h := inverse_e_bounds
  have h3 := mul_le_mul h.1.le (show 1 - (36787944118 : ℝ) / 10^11 ≤ 1 - Real.exp (-1) by linarith [h.2]) (by norm_num) (Real.exp_pos _).le
  norm_num at h3 ⊢
  linarith only [h3]

theorem inverse_e_ratio : (859 : ℝ) / 500 < 1 / Real.exp (-1) - 1 := by
  have hu := inverse_e_bounds.2
  have hr : 1 + (859 : ℝ) / 500 < 1 / Real.exp (-1) := by
    apply (lt_div_iff₀ (Real.exp_pos _)).2
    have := mul_le_mul_of_nonneg_left hu.le
      (show 0 ≤ 1 + (859 : ℝ) / 500 by norm_num)
    linarith only [this]
  linarith only [hr]

#print axioms positive_bounds
#print axioms negative_bounds
#print axioms wrapper_bounds
#print axioms inverse_e_bounds
#print axioms inverse_e_product
#print axioms inverse_e_ratio
end XilonExp
