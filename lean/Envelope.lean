import Threshold
import LogBridge

namespace XilonEnvelope
open Finset
open XilonGrid

noncomputable def J (x : ℝ) := (3+x)/(2*(1-2*x)^2)
noncomputable def bound (y x : ℝ) :=
  y*(1-y)* (x/(1-x)) + y^2*x^2*(J x+1/(4*(1-x)^2))

/-- The nonnegative terms of degree ≥ 3 can be discarded. -/
theorem binomial_second (s : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    1+(s:ℝ)*z+(s:ℝ)*((s:ℝ)-1)*z^2/2 ≤ (1+z)^s := by
  induction s with
  | zero => norm_num
  | succ s ih =>
    have hp : 0 ≤ (s:ℝ)*((s:ℝ)-1) := by
      cases s with
      | zero => simp
      | succ s =>
        push_cast
        calc
          _ = ((s:ℝ)+1)*(s:ℝ) := by ring
          _ ≥ 0 := by positivity
    have hh := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+z by linarith)
    have hc := mul_nonneg hp (pow_nonneg hz 3)
    rw [pow_succ (1+z) s, Nat.cast_succ]
    nlinarith only [hh,hc]

/-- The gap to (1-f)^2, with no numerical enclosure assumptions. -/
theorem second_gap (s : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx : x < 1/2)
    (hs : (s:ℝ)*x = 1) :
    let f := (1-x)^s
    let q := 1-2*x
    q^s*(1+x/q^2)-f^2 ≤ f^2*x^2*J x := by
  let f := (1-x)^s
  let q := 1-2*x
  have hq : 0 < q := by dsimp [q]; linarith
  have he : f^2 = q^s*(1+x^2/q)^s := by
    dsimp [f]
    rw [← pow_mul, Nat.mul_comm s 2, pow_mul, ← mul_pow]
    congr 1
    rw [mul_add,mul_one,← mul_div_assoc,mul_div_cancel_left₀ _ hq.ne']
    dsimp [q]
    ring
  have hpow : 1+x/q+(1-x)*x^2/(2*q^2) ≤ (1+x^2/q)^s := by
    have h := binomial_second s (div_nonneg (sq_nonneg x) hq.le)
    have heq : 1+(s:ℝ)*(x^2/q)+(s:ℝ)*((s:ℝ)-1)*(x^2/q)^2/2 =
      1+x/q+(1-x)*x^2/(2*q^2) := by
      field_simp [hq.ne']
      linear_combination ((s:ℝ)*x^3-x^3+x^2+2*q*x)*hs
    exact heq ▸ h
  have hdiff : q^s*(1+x/q^2)-f^2 ≤ q^s*x^2*J x := by
    have hh := mul_le_mul_of_nonneg_left hpow (pow_nonneg hq.le s)
    rw [← he] at hh
    have HH : q^s*(1+x/q^2)-q^s*(1+x/q+(1-x)*x^2/(2*q^2)) =
        q^s*x^2*J x := by
      change _ = q^s*x^2*((3+x)/(2*q^2))
      field_simp [hq.ne']
      dsimp [q]
      ring
    linarith only [hh,HH]
  have hqf : q^s ≤ f^2 := by
    rw [he]
    simpa using mul_le_mul_of_nonneg_left
      (one_le_pow₀ (show (1:ℝ) ≤ 1+x^2/q by
        linarith only [div_nonneg (sq_nonneg x) hq.le]) (n := s)) (pow_nonneg hq.le s)
  change q^s*(1+x/q^2)-f^2 ≤ f^2*x^2*J x
  have hj : 0 ≤ J x := by unfold J; positivity
  calc
    _ ≤ q^s*x^2*J x := hdiff
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hqf (sq_nonneg x)) hj

/-- Uniform two-sided estimate for f=(1-x)^s with sx=1. -/
theorem f_bounds (s : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx : x < 1/2)
    (hs : (s:ℝ)*x = 1) :
    Real.exp (-1)*(1-x/(2*(1-x))) ≤ (1-x)^s ∧ (1-x)^s ≤ Real.exp (-1) := by
  let t := x/(2*(1-x))
  have hl := XilonLog.single_bounds 1 hx₀ (le_refl x) (by linarith : x < 1)
  have he : XilonLog.majorant 1 x = 1+t := by norm_num [XilonLog.majorant,t]
  have hf₀ : 0 ≤ 1-x := by linarith
  have htop := pow_le_pow_left₀ hf₀ hl.2 s
  rw [← Real.exp_nat_mul, show (s:ℝ)*(-x) = -1 by linarith] at htop
  have hlow := pow_le_pow_left₀ (Real.exp_pos _).le hl.1 s
  rw [← Real.exp_nat_mul, he] at hlow
  have harg : (s:ℝ)*(-(1+t)*x) = -1 + -t := by linear_combination (-(1+t))*hs
  rw [harg,Real.exp_add] at hlow
  exact ⟨(mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (-t)])
    (Real.exp_pos _).le).trans hlow, htop⟩

theorem uniform_real_gap (s : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx : x < 1/2)
    (hs : (s:ℝ)*x = 1) :
    let f := (1-x)^s
    let q := 1-2*x
    1-2*f+q^s*(1+x/q^2)-(1-Real.exp (-1))^2 ≤ bound (Real.exp (-1)) x := by
  let f := (1-x)^s
  let y := Real.exp (-1)
  let t := x/(2*(1-x))
  let q := 1-2*x
  have hf := f_bounds s hx₀ hx hs
  have hfy : f ≤ y := hf.2
  have hδ₀ : 0 ≤ y-f := sub_nonneg.mpr hfy
  have hδ : y-f ≤ y*t := by
    have hh : y*(1-t) ≤ f := hf.1
    linarith only [hh, show y*(1-t)=y-y*t by ring]
  have hy : 0 ≤ y := (Real.exp_pos _).le
  have hp : 0 ≤ 1-y := by
    simpa [y] using sub_nonneg.mpr (Real.exp_le_exp_of_le (show (-1:ℝ) ≤ 0 by norm_num))
  have hf₀ : 0 ≤ f := pow_nonneg (by linarith) _
  have hδ₂ := pow_le_pow_left₀ hδ₀ hδ 2
  have hδ₁ := mul_le_mul_of_nonneg_left hδ hp
  have hj : 0 ≤ J x := by unfold J; positivity
  have hsq := pow_le_pow_left₀ hf₀ hfy 2
  have hJ := mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg x) hj)
  have hg := second_gap s hx₀ hx hs
  change q^s*(1+x/q^2)-f^2 ≤ f^2*x^2*J x at hg
  have H : 1-2*f+q^s*(1+x/q^2)-(1-y)^2 ≤
      y^2*x^2*J x+2*(1-y)*(y*t)+(y*t)^2 := by nlinarith only [hg,hJ,hδ₁,hδ₂]
  have He : y^2*x^2*J x+2*(1-y)*(y*t)+(y*t)^2 = bound y x := by
    unfold bound
    dsimp [t]
    have hn : 1-x ≠ 0 := by linarith
    field_simp [hn]
    <;> ring
  exact H.trans_eq He

#print axioms second_gap
#print axioms f_bounds
#print axioms uniform_real_gap
end XilonEnvelope
