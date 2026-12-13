import TSStrictBridge
import DeficitStar
namespace XILONAI.DeficitOne
open Finset BipartiteChoice XilonGrid XilonEnvelope
set_option autoImplicit false

theorem sigma_finite_correction (m : ℕ) (hm : 1≤m) :
    pConst + Real.exp (-1)/(2*(m:ℝ)+3) ≤ sigma m := by
  let n := m+1
  let x : ℝ := 1/(n:ℝ)
  have hn : (0:ℝ)<n := by dsimp [n]; positivity
  have hx : 0≤x := by positivity
  have hmR : (1:ℝ)≤m := by exact_mod_cast hm
  have hx1 : x<1 := (div_lt_one hn).2 (by dsimp [n]; push_cast; linarith)
  have hs : (n:ℝ)*x=1 := by dsimp [x]; field_simp
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (show |x|<1 by rwa [abs_of_nonneg hx])
  have H := hlog.summable.sum_le_tsum (range 2) (fun i _ => by positivity)
  rw [hlog.tsum_eq] at H
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_ofNat,Nat.cast_one,pow_one,div_one,zero_add] at H
  have hl : Real.log (1-x) ≤ -x-x^2/2 := by linarith
  have K : (1-x)^n ≤ Real.exp (-1-x/2) := by
    rw [← Real.exp_log (by linarith : 0<1-x),←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_left hl hn.le
    have P : (n:ℝ)*(-x-x^2/2)= -1-x/2 := by
      linear_combination (-(1+x/2))*hs
    rwa [P] at H
  have E : Real.exp (-x/2) ≤ 1/(1+x/2) := by
    apply (le_div_iff₀ (by linarith : 0<1+x/2)).2
    have H := Real.add_one_le_exp (x/2)
    calc
      _ ≤ Real.exp (-x/2)*Real.exp (x/2) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [←Real.exp_add,show -x/2+x/2=0 by ring,Real.exp_zero]
  have K' : (1-x)^n ≤ Real.exp (-1)*(1/(1+x/2)) := by
    rw [show -1-x/2=(-1)+(-x/2) by ring,Real.exp_add] at K
    exact K.trans (mul_le_mul_of_nonneg_left E (Real.exp_pos _).le)
  have R : (m:ℝ)/(m+1:ℝ)=1-x := by
    dsimp [x,n]; push_cast; field_simp <;> ring
  have E' : (1/(1+x/2) : ℝ) = 1-1/(2*(m:ℝ)+3) := by
    dsimp [x,n]; push_cast
    field_simp <;> ring
  unfold sigma pConst
  rw [R]
  rw [E'] at K'
  change _ ≤ 1-(1-x)^n
  linarith only [K',show Real.exp (-1)*(1-1/(2*(m:ℝ)+3))=
    Real.exp (-1)-Real.exp (-1)/(2*(m:ℝ)+3) by ring]

theorem canonical_gap_over_s (s : ℕ) (hs : 23≤s) :
    (normalizedCanonical s:ℝ) - pConst^2 ≤ (13/40:ℝ)/s := by
  let x : ℝ := 1/(s:ℝ)
  let y := Real.exp (-1)
  have hsR : (23:ℝ)≤s := by exact_mod_cast hs
  have hsp : 0<(s:ℝ) := by positivity
  have hx : 0≤x := by positivity
  have hX : x≤(1:ℝ)/23 := by
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsR
  have hX' : x<1/2 := by linarith
  have hsx : (s:ℝ)*x=1 := by dsimp [x]; field_simp
  have hy : 0≤y := (Real.exp_pos _).le
  have hY : y≤1/2 := by
    have H := XilonExp.inverse_e_bounds.2; dsimp [y]; linarith
  have hp : 0≤y*(1-y) := mul_nonneg hy (by linarith)
  have hp' : y*(1-y)≤1/4 := by nlinarith [sq_nonneg (y-1/2)]
  have F : x/(1-x) ≤ (23/22)*x := by
    apply (div_le_iff₀ (by linarith : 0<1-x)).2
    nlinarith only [mul_nonneg hx (show 0≤1/23-x by linarith)]
  have HJ : J x ≤ 2 := by
    unfold J
    apply (div_le_iff₀ (mul_pos (by norm_num) (pow_pos (by linarith : 0<1-2*x) 2))).2
    nlinarith
  have HJ0 : 0≤J x := by unfold J; positivity
  have Q : 1/(4*(1-x)^2) ≤ 1 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) (pow_pos (by linarith : 0<1-x) 2))).2
    nlinarith
  have P₁ := mul_le_mul hp' F (div_nonneg hx (by linarith)) (by norm_num : (0:ℝ)≤1/4)
  have Ysq : y^2≤1/4 := by nlinarith [mul_nonneg hy (show 0≤1/2-y by linarith)]
  have xSq : x^2≤x/23 := by
    nlinarith only [mul_nonneg hx (show 0≤1/23-x by linarith)]
  have P₂ := mul_le_mul Ysq xSq (sq_nonneg x) (by norm_num : (0:ℝ)≤1/4)
  have P₃ := mul_le_mul P₂ (add_le_add HJ Q)
    (add_nonneg HJ0 (by positivity : 0≤1/(4*(1-x)^2))) (by positivity : 0≤(1/4:ℝ)*(x/23))
  have Bound : bound y x ≤ (13/40)*x := by unfold bound; linarith only [P₁,P₃,hx]
  have E : (13/40:ℝ)*x=(13/40)/s := by dsimp [x]; ring
  rw [←E]
  by_cases h : 2*(s-1)^s ≤ s^s+(s-2)^s+s*(s-2)^(s-2)
  · have H := normalized_identity s (by omega : 3≤s) h
    change (normalizedCanonical s:ℝ) = 1-2*(1-x)^s+(1-2*x)^s*(1+x/(1-2*x)^2) at H
    rw [H]
    exact (uniform_real_gap s hx hX' hsx).trans Bound
  · have hz : XILONAI.Energy.canonical s=0 := by
      unfold XILONAI.Energy.canonical; exact Nat.sub_eq_zero_of_le (le_of_not_ge h)
    simp only [normalizedCanonical,hz,Nat.cast_zero,zero_div,Rat.cast_zero,zero_sub]
    exact (neg_nonpos.mpr (sq_nonneg _)).trans (by positivity)

#print axioms sigma_finite_correction
#print axioms canonical_gap_over_s
end XILONAI.DeficitOne
