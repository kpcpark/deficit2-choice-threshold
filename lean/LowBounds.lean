import LowCounts
import LogBridge
import ExpScaled

namespace XilonLow
open Finset XilonDispersed XilonEnvelope XilonGrid

theorem canonical_near (s : ℕ) (hs : 18≤s) :
    let x := 1/(s:ℝ)
    let f := (1-x)^s
    (normalizedCanonical s:ℝ) ≤ (1-f)^2+f^2*x^2*J x := by
  let x := 1/(s:ℝ)
  let f := (1-x)^s
  let q := 1-2*x
  have hsR : (18:ℝ) ≤ (s:ℝ) := by exact_mod_cast hs
  have hs₀ : (0:ℝ) < (s:ℝ) := by linarith
  have hx : 0 ≤ x := by unfold x; positivity
  have hxhalf : x<1/2 := by unfold x; apply (div_lt_iff₀ hs₀).2; linarith
  have hxs : (s:ℝ)*x = 1 := by unfold x; field_simp [hs₀.ne']
  change (normalizedCanonical s:ℝ) ≤ (1-f)^2+f^2*x^2*J x
  by_cases hsub : 2*(s-1)^s ≤ s^s+(s-2)^s+s*(s-2)^(s-2)
  · have H := normalized_identity s (by omega) hsub
    change _ = 1-2*f+q^s*(1+x/q^2) at H
    rw [H]
    have HH := second_gap s hx hxhalf hxs
    change q^s*(1+x/q^2)-f^2 ≤ _ at HH
    nlinarith only [HH]
  · have H : XILONAI.Energy.canonical s = 0 := by
      unfold XILONAI.Energy.canonical
      exact Nat.sub_eq_zero_of_le (le_of_not_ge hsub)
    simp [normalizedCanonical,H]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (by unfold J; positivity))

noncomputable def K (x : ℝ) := J x+B (4*x)*(1+3*x)^2

theorem K_lt_four {x : ℝ} (hx : 0≤x) (h : x≤1/18) : K x<4 := by
  let X : ℝ := 1/18
  change x≤X at h
  have hqx : 0 ≤ 1-2*x := by dsimp [X] at h; linarith
  have hqX : 0 < 1-2*X := by norm_num [X]
  have hcx : 0 ≤ 1-4*x := by dsimp [X] at h; linarith
  have hcX : 0 < 1-4*X := by norm_num [X]
  have hj : J x≤J X := by
    unfold J
    have H := pow_le_pow_left₀ hqX.le (show 1-2*X≤1-2*x by linarith) 2
    exact (div_le_div_of_nonneg_right (show 3+x≤3+X by linarith)
      (by positivity)).trans (div_le_div_of_nonneg_left (by positivity)
      (mul_pos (by norm_num) (pow_pos hqX _)) (mul_le_mul_of_nonneg_left H (by norm_num)))
  have hb : B (4*x)≤B (4*X) := by
    unfold B
    have H := pow_le_pow_left₀ hcX.le (show 1-4*X≤1-4*x by linarith) 2
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) (pow_pos hcX _))
      (mul_le_mul_of_nonneg_left H (by norm_num))
  have hs := pow_le_pow_left₀ (show 0≤1+3*x by linarith)
    (show 1+3*x≤1+3*X by linarith) 2
  have hh := mul_le_mul hb hs (sq_nonneg _) (show 0≤B (4*X) by unfold B; positivity)
  have he : K X<4 := by norm_num [K,J,B,X]
  exact (add_le_add hj hh).trans_lt he

theorem exp_four_sevenths : (11:ℝ)/20 ≤ Real.exp (-(4:ℝ)/7) := by
  have hp := (XilonExp.wrapper_bounds (-4) 7 (by decide) (by decide) (by decide)).1
  have hq : (5500000:ℕ) ≤ XilonExp.expL (-4) 7 := by decide +kernel
  have hqR : (5500000:ℝ) ≤ (XilonExp.expL (-4) 7:ℝ) := by exact_mod_cast hq
  have hh := hqR.trans hp
  norm_num [XilonExp.D] at hh
  linarith only [hh]

theorem lower_P0 {ι : Type*} [DecidableEq ι] (I : Finset ι) (m g : ι → ℝ)
    {x f : ℝ} (hx : 0≤x) (h18 : x≤1/18) (hf₀ : 0≤f) (hf₁ : f≤Real.exp (-1))
    (hm : ∀ i ∈ I, 0≤m i-g i ∧ m i-g i≤4*x)
    (hs : ∑ i ∈ I,(m i-g i) ≤ 2) :
    (11:ℝ)/20*f^2 ≤ ∏ i ∈ I,(1-(m i-g i)) := by
  have hcap : 4*x<1 := by linarith
  have hG := (XilonLog.product_bounds I (fun i => m i-g i) 0 (4*x) hcap hm).1
  have hG' : XilonLog.majorant 0 (4*x) = 1/(1-4*x) := by simp [XilonLog.majorant]
  rw [hG'] at hG
  have ht : (∑ i ∈ I,(m i-g i))/(1-4*x) ≤ (18:ℝ)/7 := by
    apply (div_le_iff₀ (by linarith)).2
    linarith only [hs,h18]
  have h1 : Real.exp (-(18:ℝ)/7) ≤ Real.exp (-(1/(1-4*x))*(∑ i ∈ I,(m i-g i))) := by
    apply Real.exp_le_exp_of_le
    linarith only [ht,show -(1/(1-4*x))*(∑ i ∈ I,(m i-g i)) =
      -((∑ i ∈ I,(m i-g i))/(1-4*x)) by ring]
  have h2 : (Real.exp (-1))^2 = Real.exp (-2) := by
    rw [sq,← Real.exp_add]
    norm_num
  have hf := pow_le_pow_left₀ hf₀ hf₁ 2
  rw [h2] at hf
  calc
    _ ≤ (11:ℝ)/20*Real.exp (-2) := mul_le_mul_of_nonneg_left hf (by norm_num)
    _ ≤ Real.exp (-(4:ℝ)/7)*Real.exp (-2) :=
      mul_le_mul_of_nonneg_right exp_four_sevenths (Real.exp_pos _).le
    _ = Real.exp (-(18:ℝ)/7) := by rw [← Real.exp_add]; norm_num
    _ ≤ _ := h1.trans hG

#print axioms canonical_near
#print axioms K_lt_four
#print axioms lower_P0
end XilonLow
