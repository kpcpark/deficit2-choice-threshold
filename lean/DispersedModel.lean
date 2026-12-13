import Incidence
import DispersedAnalytic

namespace XilonDispersed
open Finset XilonLocal
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

theorem dot_bound (I : Finset ι) (u v : ι → ℕ) (d e s : ℕ)
    (hu : d+∑ i ∈ I,u i = s) (hv : e+∑ i ∈ I,v i = s) :
    (∑ i ∈ I, (u i:ℝ)*(v i:ℝ)) ≤
      (s:ℝ)+(pairs d+∑ i ∈ I,pairs (u i))+(pairs e+∑ i ∈ I,pairs (v i)) := by
  have H := sum_le_sum (s := I) (f := fun i => (u i:ℝ)*(v i:ℝ))
      (g := fun i => pairs (u i)+pairs (v i)+((u i:ℝ)+(v i:ℝ))/2)
      (fun i _ => by unfold pairs; nlinarith only [sq_nonneg ((u i:ℝ)-(v i:ℝ))])
  rw [sum_add_distrib,sum_add_distrib] at H
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib] at H
  have hu' : (d:ℝ)+∑ i ∈ I,(u i:ℝ) = (s:ℝ) := by exact_mod_cast hu
  have hv' : (e:ℝ)+∑ i ∈ I,(v i:ℝ) = (s:ℝ) := by exact_mod_cast hv
  linarith only [H,hu',hv',pairs_nonneg d,pairs_nonneg e,Nat.cast_nonneg (α:=ℝ) d,
    Nat.cast_nonneg (α:=ℝ) e]

/-- At prescribed mass cap h, total pairs at one centre have scaled energy ≤ h/2. -/
theorem center_energy (I : Finset ι) (u : ι → ℕ) (d s : ℕ) (x h : ℝ)
    (hx : 0 ≤ x) (hxs : (s:ℝ)*x = 1)
    (hd : (d:ℝ)*x ≤ h) (hm : ∀ i ∈ I, (u i:ℝ)*x ≤ h)
    (hu : d+∑ i ∈ I,u i = s) :
    (pairs d+∑ i ∈ I,pairs (u i))*x^2 ≤ h/2 := by
  have single (n : ℕ) (hn : (n:ℝ)*x ≤ h) :
      pairs n*x^2 ≤ h/2*((n:ℝ)*x) := by
    have hh := mul_le_mul_of_nonneg_right hn (show 0 ≤ (n:ℝ)*x by positivity)
    have hnx : 0 ≤ (n:ℝ)*x^2 := by positivity
    unfold pairs
    nlinarith only [hh,hnx]
  have h₁ := single d hd
  have h₂ := sum_le_sum (s := I) (fun i hi => single (u i) (hm i hi))
  simp only [← sum_mul,← mul_sum] at h₂
  have hu' : (d:ℝ)+∑ i ∈ I,(u i:ℝ) = (s:ℝ) := by exact_mod_cast hu
  have htot := congrArg (fun z : ℝ => z*x) hu'
  nlinarith only [h₁,h₂,htot,hxs,congrArg (fun z : ℝ => (h/2)*z) htot,
    congrArg (fun z : ℝ => (h/2)*z) hxs]

/-- Bound the actual disjoint-centre reduced weight. No probabilistic
    independence statement is assumed: the error estimate is algebraic. -/
theorem model_loss (I : Finset ι) (x y : ι → ℝ) {a b f h m : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f)
    (hm₀ : 0 ≤ m) (hh : h < 1)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hy : ∀ i ∈ I, 0 ≤ y i)
    (hc : ∀ i ∈ I, x i+y i ≤ h)
    (hX : a*P I x ≤ f) (hY : b*P I y ≤ f)
    (hxy : (∑ i ∈ I, x i*y i) ≤ m) :
    (1-a*P I x)*(1-b*P I y)-f^2*B h*m^2 ≤ W I x y a b := by
  let S := thetaSum I x y
  let T := total I x y
  have hT : 0 ≤ a*b*T := by
    unfold T total P
    exact mul_nonneg (mul_nonneg ha hb)
      (mul_nonneg (prod_nonneg fun i hi => by linarith [hy i hi,hc i hi])
       (prod_nonneg fun i hi => by linarith [hx i hi,hc i hi]))
  have hR := (residual_bound I x y hx hy (fun i hi => (hc i hi).trans_lt hh)).2
  have hS : S ≤ m/(1-h) :=
    (theta_bound I x y hh hx hy hc).trans (div_le_div_of_nonneg_right hxy (by linarith))
  have hS₀ : 0 ≤ S := by
    unfold S thetaSum XilonLog.collision
    exact sum_nonneg fun i hi =>
      div_nonneg (mul_nonneg (hx i hi) (hy i hi))
        (mul_nonneg (by linarith [hy i hi,hc i hi]) (by linarith [hx i hi,hc i hi]))
  have hS₂ := pow_le_pow_left₀ hS₀ hS 2
  have hY₀ : 0 ≤ b*P I y := by
    unfold P
    exact mul_nonneg hb (prod_nonneg fun i hi => by linarith [hx i hi,hc i hi])
  have hM : a*b*T ≤ f^2 := by
    have h := mul_le_mul hX hY hY₀ hf
    dsimp [T,total]
    nlinarith only [h]
  have hbound : a*b*residual I x y ≤ f^2*B h*m^2 := by
    calc
      _ ≤ a*b*(T*S^2/2) := mul_le_mul_of_nonneg_left hR (mul_nonneg ha hb)
      _ = (a*b*T)*(S^2/2) := by ring
      _ ≤ f^2*((m/(1-h))^2/2) := by
        exact mul_le_mul hM (by linarith only [hS₂]) (by positivity) (sq_nonneg _)
      _ = _ := by
        unfold B
        field_simp [show 1-h ≠ 0 by linarith]
        <;> ring
  unfold residual total at hbound
  unfold W
  nlinarith only [hbound]

#print axioms dot_bound
#print axioms center_energy
#print axioms model_loss
end XilonDispersed
