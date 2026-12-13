import DispersedResidual

namespace XilonDispersed
open Finset
open scoped BigOperators

noncomputable def pairs (n : ℕ) : ℝ := (n:ℝ)*((n:ℝ)-1)/2

theorem pairs_nonneg (n : ℕ) : 0 ≤ pairs n := by
  cases n with
  | zero => norm_num [pairs]
  | succ n =>
    unfold pairs
    rw [Nat.cast_succ,add_sub_cancel_right]
    positivity

theorem pairs_succ (n : ℕ) : pairs (n+1) = pairs n+n := by
  unfold pairs
  push_cast
  ring

/-- A direct induction avoids the logarithm in the incidence-product bound. -/
theorem incidence_factor (n : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    1-(n:ℝ)*x ≤ (1-x)^n*Real.exp (-(pairs n)*x^2) := by
  have hx := sub_nonneg.mpr hx₁
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    rw [Nat.cast_succ,pairs_succ,pow_succ (1-x) n]
    by_cases h : 0 ≤ 1-((n:ℝ)+1)*x
    · have hnx : 0 ≤ 1-(n:ℝ)*x := by nlinarith only [h,hx₀]
      let p := (1-(n:ℝ)*x)*(1-x)
      have hp₀ : 0 ≤ p := mul_nonneg hnx hx
      have hp₁ : p ≤ 1 := by
        dsimp [p]
        have hn : (0:ℝ) ≤ (n:ℝ)*x := by positivity
        exact mul_le_one₀ (by linarith) hx (by linarith)
      have hc : 0 ≤ (n:ℝ)*x^2 := by positivity
      have hB := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(n:ℝ)*x^2)) hp₀
      have hD := mul_le_mul_of_nonneg_left hp₁ hc
      have hsmall : 1-((n:ℝ)+1)*x ≤ p*Real.exp (-(n:ℝ)*x^2) := by
        dsimp [p] at *
        nlinarith only [hB,hD]
      calc
        _ ≤ _ := hsmall
        _ = (1-(n:ℝ)*x)*((1-x)*Real.exp (-(n:ℝ)*x^2)) := by dsimp [p]; ring
        _ ≤ ((1-x)^n*Real.exp (-(pairs n)*x^2))*((1-x)*Real.exp (-(n:ℝ)*x^2)) :=
          mul_le_mul_of_nonneg_right ih (mul_nonneg hx (Real.exp_pos _).le)
        _ = _ := by
          have he : -(pairs n+(n:ℝ))*x^2 = -(pairs n)*x^2+(-(n:ℝ)*x^2) := by ring
          rw [he, Real.exp_add]
          ring
    · exact (not_le.mp h).le.trans (mul_nonneg (mul_nonneg (pow_nonneg hx _) hx) (Real.exp_pos _).le)

variable {ι : Type*} [DecidableEq ι]

theorem incidence_product (I : Finset ι) (w : ι → ℕ) {x : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hw : ∀ i ∈ I, (w i:ℝ)*x ≤ 1) :
    (∏ i ∈ I, (1-(w i:ℝ)*x)) ≤
      (1-x)^(∑ i ∈ I, w i)*Real.exp (-(∑ i ∈ I, pairs (w i))*x^2) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [prod_insert hi,sum_insert hi,sum_insert hi,pow_add]
    have h := ih (fun j hj => hw j (mem_insert_of_mem hj))
    have hh := incidence_factor (w i) hx₀ hx₁
    have H := mul_le_mul hh h
      (prod_nonneg fun j hj => sub_nonneg.mpr (hw j (mem_insert_of_mem hj)))
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx₁) _) (Real.exp_pos _).le)
    have he : -(pairs (w i)+(∑ j ∈ I, pairs (w j)))*x^2 =
        -(pairs (w i))*x^2+(-(∑ j ∈ I,pairs (w j))*x^2) := by ring
    rw [he,Real.exp_add]
    calc
      _ ≤ ((1-x)^(w i)*Real.exp (-(pairs (w i))*x^2))*
          ((1-x)^(∑ j ∈ I,w j)*Real.exp (-(∑ j ∈ I,pairs (w j))*x^2)) := H
      _ = _ := by ring

theorem center_product (I : Finset ι) (w : ι → ℕ) (d s : ℕ) {x : ℝ}
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hd : (d:ℝ)*x ≤ 1)
    (hw : ∀ i ∈ I, (w i:ℝ)*x ≤ 1) (hs : d+(∑ i ∈ I,w i) = s) :
    (1-(d:ℝ)*x)*XilonLocal.P I (fun i => (w i:ℝ)*x) ≤
      (1-x)^s*Real.exp (-(pairs d+∑ i ∈ I,pairs (w i))*x^2) := by
  unfold XilonLocal.P
  rw [← hs,pow_add]
  have h := incidence_product I w hx₀ hx₁ hw
  have hh := incidence_factor d hx₀ hx₁
  have H := mul_le_mul hh h (prod_nonneg fun j hj => sub_nonneg.mpr (hw j hj))
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx₁) _) (Real.exp_pos _).le)
  have he : -(pairs d+(∑ j ∈ I, pairs (w j)))*x^2 =
      -(pairs d)*x^2+(-(∑ j ∈ I,pairs (w j))*x^2) := by ring
  rw [he,Real.exp_add]
  calc
    _ ≤ ((1-x)^d*Real.exp (-(pairs d)*x^2))*
        ((1-x)^(∑ j ∈ I,w j)*Real.exp (-(∑ j ∈ I,pairs (w j))*x^2)) := H
    _ = _ := by ring

#print axioms incidence_factor
#print axioms center_product
end XilonDispersed
