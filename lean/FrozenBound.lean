import LargePhase

namespace XilonEnvelope

theorem frozen_exp_scalar {z : ℝ} (hz : 0 ≤ z) :
    (1-z)*Real.exp z ≤ 1-z^2/2 := by
  let f (z : ℝ) := 1-z^2/2-(1-z)*Real.exp z
  have hd (z : ℝ) : HasDerivAt f (z*(Real.exp z-1)) z := by
    have H := (((hasDerivAt_id z).pow 2).div_const 2).const_sub 1
    have K := ((hasDerivAt_id z).const_sub 1).mul (Real.hasDerivAt_exp z)
    convert H.sub K using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have hdiff : Differentiable ℝ f := fun t => (hd t).differentiableAt
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact hdiff.continuous.continuousOn
    · exact hdiff.differentiableOn
    · intro t ht
      rw [(hd t).deriv]
      have ht₀ : 0 ≤ t := interior_subset ht
      have he : 1 ≤ Real.exp t := Real.one_le_exp ht₀
      exact mul_nonneg ht₀ (sub_nonneg.mpr he)
  have he := hm (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  dsimp [f] at he
  norm_num at he
  linarith only [he]

private theorem frozen_factor (a z : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    a*((1-z)*Real.exp (-a+z)) ≤ Real.exp (-1)*(1-z^2/2) := by
  have hh := mul_le_mul_of_nonneg_right (XilonLog.endpoint_upper a)
    (mul_nonneg (sub_nonneg.mpr hz₁) (Real.exp_pos z).le)
  calc
    _ = (a*Real.exp (-a))*((1-z)*Real.exp z) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (-1)*((1-z)*Real.exp z) := hh
    _ ≤ _ := mul_le_mul_of_nonneg_left (frozen_exp_scalar hz₀) (Real.exp_pos _).le

/-- Sharp enough lower bound when one frozen block remains; the premise
    identifying the limiting product with the list-family weight is separate. -/
theorem frozen_product (a b z w : ℝ) (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1)
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    (1-Real.exp (-1))^2+Real.exp (-1)*(1-Real.exp (-1))*(z+w)^2/4 ≤
      (1-a*((1-z)*Real.exp (-a+z)))*(1-b*((1-w)*Real.exp (-b+w))) := by
  let y := Real.exp (-1)
  let p := 1-y
  have hy : 0 ≤ y := (Real.exp_pos _).le
  have hp : 0 ≤ p := by
    dsimp [p,y]
    exact sub_nonneg.mpr (by simpa using Real.exp_le_exp_of_le (show (-1:ℝ) ≤ 0 by norm_num))
  have hz : p+y*z^2/2 ≤ 1-a*((1-z)*Real.exp (-a+z)) := by
    have h := frozen_factor a z hz₀ hz₁
    dsimp [p,y]
    linarith only [h]
  have hw : p+y*w^2/2 ≤ 1-b*((1-w)*Real.exp (-b+w)) := by
    have h := frozen_factor b w hw₀ hw₁
    dsimp [p,y]
    linarith only [h]
  have hzp : 0 ≤ p+y*z^2/2 := add_nonneg hp (div_nonneg (mul_nonneg hy (sq_nonneg _)) (by norm_num))
  have hwp : 0 ≤ p+y*w^2/2 := add_nonneg hp (div_nonneg (mul_nonneg hy (sq_nonneg _)) (by norm_num))
  have hprod := mul_le_mul hz hw hwp (hzp.trans hz)
  have hfirst := mul_nonneg (mul_nonneg hy hp) (sq_nonneg (z-w))
  have hsecond := mul_nonneg (mul_nonneg (sq_nonneg y) (sq_nonneg z)) (sq_nonneg w)
  change p^2+y*p*(z+w)^2/4 ≤ _
  nlinarith only [hprod,hfirst,hsecond]

theorem excludes_frozen_large (s : ℕ) (hs : 23 ≤ s) (a b z w : ℝ)
    (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    (hm : (27:ℝ)/50 ≤ z+w) :
    (XilonGrid.normalizedCanonical s : ℝ) <
      (1-a*((1-z)*Real.exp (-a+z)))*(1-b*((1-w)*Real.exp (-b+w))) := by
  have hh := freeze_margin s hs
  have h := frozen_product a b z w hz₀ hz₁ hw₀ hw₁
  have hp : 0 ≤ Real.exp (-1)*(1-Real.exp (-1)) := XilonExp.inverse_e_product.le.trans' (by norm_num)
  have hsquare := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 27/50) hm 2
  have hM := mul_le_mul_of_nonneg_left hsquare hp
  linarith only [hh,h,hM]

#print axioms frozen_exp_scalar
#print axioms frozen_product
#print axioms excludes_frozen_large
end XilonEnvelope
