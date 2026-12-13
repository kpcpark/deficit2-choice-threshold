import LogBridge

namespace XilonLog
open Finset
open scoped BigOperators

noncomputable def collision (x y : ℝ) := x*y/((1-x)*(1-y))
noncomputable def ratioCap (u : ℝ) := (u/(2-u))^2
noncomputable def collisionSlope (u : ℝ) := u/(2-u)^2

/-- Per-block collision fraction and its two upper bounds. -/
theorem collision_bounds {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : x+y ≤ u) (hu : u < 1) :
    0 ≤ collision x y ∧ collision x y ≤ ratioCap u ∧
    collision x y ≤ (x+y)*collisionSlope u := by
  let m := x+y
  have hm₀ : 0 ≤ m := add_nonneg hx hy
  have hu₀ : 0 ≤ u := hm₀.trans hm
  have hp : 0 < (1-x)*(1-y) := mul_pos (by linarith) (by linarith)
  have hm2 : 0 < 2-m := by linarith
  have hu2 : 0 < 2-u := by linarith
  have hs : collision x y ≤ m^2/(2-m)^2 := by
    unfold collision
    apply (div_le_div_iff₀ hp (pow_pos hm2 _)).2
    have H1 : 0 ≤ m^2 - 4*x*y := by
      dsimp [m]
      nlinarith only [sq_nonneg (x-y)]
    have H2 : 0 ≤ 1-m := by linarith
    have H := mul_nonneg H1 H2
    dsimp [m] at H ⊢
    nlinarith only [H]
  refine ⟨div_nonneg (mul_nonneg hx hy) hp.le, ?_, ?_⟩
  · have H : m/(2-m) ≤ u/(2-u) := by
      apply (div_le_div_iff₀ hm2 hu2).2
      nlinarith only [hm]
    unfold ratioCap
    exact hs.trans ((div_pow ..).symm.le.trans
      (pow_le_pow_left₀ (div_nonneg hm₀ hm2.le) H 2))
  · unfold collisionSlope
    have hd : (2-u)^2 ≤ (2-m)^2 :=
      pow_le_pow_left₀ hu2.le (by linarith) 2
    calc
      _ ≤ m^2/(2-m)^2 := hs
      _ ≤ m^2/(2-u)^2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hu2 _) hd
      _ ≤ m*(u/(2-u)^2) := by
        rw [← mul_div_assoc, sq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hm₀) (sq_nonneg _)

theorem majorant_one (t : ℝ) :
    majorant 1 t = 1+t/(2*(1-t)) := by
  norm_num [majorant]

theorem ratioCap_lt_one {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u < 1) : ratioCap u < 1 := by
  have hu2 : 0 < 2-u := by linarith
  have hh : u/(2-u) < 1 := (div_lt_one₀ hu2).2 (by linarith)
  unfold ratioCap
  simpa using pow_lt_pow_left₀ hh (div_nonneg h₀ hu2.le) (by decide : 2 ≠ 0)

/-- The collision-free product certificate for any finite collection of remaining blocks.
    In the type-C proof M is 2-L. -/
theorem collision_product {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {u M : ℝ}
    (hu₀ : 0 ≤ u) (hu : u < 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hm : ∀ i ∈ s, x i + y i ≤ u) (hM : (∑ i ∈ s, (x i + y i)) ≤ M) :
    Real.exp (-(M*collisionSlope u*(1 + ratioCap u/(2*(1-ratioCap u))))) ≤
      (∏ i ∈ s, (1-x i-y i)) / (∏ i ∈ s, ((1-x i)*(1-y i))) := by
  let t := ratioCap u
  let w (i : ι) := collision (x i) (y i)
  have ht : t < 1 := ratioCap_lt_one hu₀ hu
  have ht₀ : 0 ≤ t := sq_nonneg _
  have hb (i : ι) (hi : i ∈ s) := collision_bounds (hx i hi) (hy i hi) (hm i hi) hu
  have hden (i : ι) (hi : i ∈ s) : (1-x i)*(1-y i) ≠ 0 := by
    have hi₀ := hx i hi
    have hi₁ := hy i hi
    have hi₂ := hm i hi
    exact (mul_pos (by linarith) (by linarith)).ne'
  have hsum : (∑ i ∈ s, w i) ≤ M*collisionSlope u := by
    calc
      _ ≤ ∑ i ∈ s, (x i+y i)*collisionSlope u := sum_le_sum (fun i hi => (hb i hi).2.2)
      _ = (∑ i ∈ s, (x i+y i))*collisionSlope u := (sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hM (div_nonneg hu₀ (sq_nonneg _))
  have hl := (product_bounds s w 1 t ht (fun i hi => ⟨(hb i hi).1,(hb i hi).2.1⟩)).1
  rw [← prod_div_distrib]
  calc
    _ ≤ Real.exp (-(majorant 1 t) * (∑ i ∈ s, w i)) := by
      apply Real.exp_le_exp_of_le
      have hh := mul_le_mul_of_nonneg_left hsum (majorant_nonneg 1 ht₀ ht)
      rw [majorant_one] at hh ⊢
      change -(M * collisionSlope u * (1 + t / (2 * (1 - t)))) ≤
        -(1 + t / (2 * (1 - t))) * (∑ i ∈ s, w i)
      linarith only [hh]
    _ ≤ ∏ i ∈ s, (1-w i) := hl
    _ = _ := by
      apply prod_congr rfl
      intro i hi
      dsimp [w,collision]
      apply (eq_div_iff (hden i hi)).2
      rw [sub_mul, div_mul_cancel₀ _ (hden i hi)]
      ring

/-- Analytical enclosure passed to the type-C integer checker. No assumptions
    about a numerical grid: all masses and ratios are real. -/
theorem typeC_rectangle {ι : Type*} (s : Finset ι) (x y : ι → ℝ)
    {L U m r r₀ r₁ a b : ℝ}
    (hL : 0 ≤ L) (hLm : L ≤ m) (hmU : m ≤ U) (hU : U < 1)
    (hr₀ : 0 ≤ r₀) (hrr₀ : r₀ ≤ r) (hrr₁ : r ≤ r₁) (hr₁ : r₁ ≤ 1)
    (ha₀ : (16 : ℝ)/25 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : (16 : ℝ)/25 ≤ b) (hb₁ : b ≤ 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hblock : ∀ i ∈ s, x i + y i ≤ U)
    (ha : a - ∑ i ∈ s, x i = m*r) (hb : b - ∑ i ∈ s, y i = m*(1-r)) :
    let G := majorant 16 U
    let B := base G (16/25)
    let X := a * ∏ i ∈ s, (1-x i)
    let Y := b * ∏ i ∈ s, (1-y i)
    (B * Real.exp (G*(L*r₀)) ≤ X ∧ X ≤ Real.exp (U*r₁-1)) ∧
    (B * Real.exp (G*(L*(1-r₁))) ≤ Y ∧ Y ≤ Real.exp (U*(1-r₀)-1)) ∧
    Real.exp (-((2-L)*collisionSlope U*(1 + ratioCap U/(2*(1-ratioCap U))))) ≤
      (∏ i ∈ s, (1-x i-y i)) / (∏ i ∈ s, ((1-x i)*(1-y i))) := by
  have hm₀ : 0 ≤ m := hL.trans hLm
  have hU₀ : 0 ≤ U := hm₀.trans hmU
  have hxn : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ U := by
    intro i hi
    exact ⟨hx i hi, by linarith [hy i hi, hblock i hi]⟩
  have hyn : ∀ i ∈ s, 0 ≤ y i ∧ y i ≤ U := by
    intro i hi
    exact ⟨hy i hi, by linarith [hx i hi, hblock i hi]⟩
  have hsum : (∑ i ∈ s, (x i + y i)) ≤ 2-L := by
    rw [sum_add_distrib]
    nlinarith only [ha,hb,hLm,ha₁,hb₁]
  dsimp only
  refine ⟨side_box s x hU hxn hU₀ (by norm_num) ha₀ ha₁ ?_ ?_,
    side_box s y hU hyn hU₀ (by norm_num) hb₀ hb₁ ?_ ?_,
    collision_product s x y hU₀ hU hx hy hblock hsum⟩
  · rw [ha]
    exact mul_le_mul hLm hrr₀ hr₀ hm₀
  · rw [ha]
    exact mul_le_mul hmU hrr₁ (hr₀.trans hrr₀) hU₀
  · rw [hb]
    apply mul_le_mul hLm (sub_le_sub_left hrr₁ _)
    · linarith only [hr₁]
    · exact hm₀
  · rw [hb]
    apply mul_le_mul hmU (sub_le_sub_left hrr₀ _)
    · linarith only [hrr₁, hr₁]
    · exact hU₀

#print axioms collision_bounds
#print axioms collision_product
#print axioms typeC_rectangle
end XilonLog
