import DispersedEndpoints
import ExpScaled

namespace XilonDispersed

theorem exp_loss {z : ℝ} (hz : 0 ≤ z) :
    z-z^2/2 ≤ 1-Real.exp (-z) := by
  let f (z : ℝ) := 1-Real.exp (-z)-z+z^2/2
  have hd (t : ℝ) : HasDerivAt f (Real.exp (-t)-1+t) t := by
    have H := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).const_sub 1
    have K := ((hasDerivAt_id t).pow 2).div_const 2
    convert (H.sub (hasDerivAt_id t)).add K using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have hdiff : Differentiable ℝ f := fun t => (hd t).differentiableAt
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact hdiff.continuous.continuousOn
    · exact hdiff.differentiableOn
    · intro t _
      rw [(hd t).deriv]
      linarith only [Real.add_one_le_exp (-t)]
  have he := hm (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hz) hz
  dsimp [f] at he
  norm_num at he
  linarith only [he]

/-- Comparison of the two-centre avoidance product against the balanced scale f. -/
theorem avoidance_lower {f X Y a b : ℝ} (hf : 0 ≤ f) (hf₁ : f ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : X ≤ f*Real.exp (-a)) (hy : Y ≤ f*Real.exp (-b)) :
    (1-f)^2+(1-f)*f*(1-Real.exp (-(a+b))) ≤ (1-X)*(1-Y) := by
  have hA : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hB : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hX : 0 ≤ 1-f*Real.exp (-a) := by
    have H := mul_le_mul_of_nonneg_left hA hf
    linarith only [H,hf₁]
  have hY : 0 ≤ 1-f*Real.exp (-b) := by
    have H := mul_le_mul_of_nonneg_left hB hf
    linarith only [H,hf₁]
  calc
    _ ≤ (1-f*Real.exp (-a))*(1-f*Real.exp (-b)) := by
      rw [neg_add,Real.exp_add]
      nlinarith only [mul_nonneg hf (mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB))]
    _ ≤ _ := mul_le_mul (sub_le_sub_left hx _) (sub_le_sub_left hy _) hY
      (hX.trans (sub_le_sub_left hx _))

/-- The precise sufficient inequality used in the dispersed branch, before
    establishing the input bounds from finite incidence data. -/
theorem excludes_of_analytic_bounds {x h H f F W X Y a b : ℝ}
    (hx : 0 < x) (hH : 0 < H) (hh : h < 1) (hHx : H*x^2 ≤ h)
    (hf : 0 < f) (hfY : f ≤ Real.exp (-1))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hparts : a+b = H*x^2)
    (hX : X ≤ f*Real.exp (-a)) (hY : Y ≤ f*Real.exp (-b))
    (hF : F ≤ (1-f)^2+f^2*x^2*XilonEnvelope.J x)
    (hW : (1-X)*(1-Y) - f^2*x^2*B h*(1+H*x)^2 ≤ W)
    (hend : endpoint x h H < A) : F < W := by
  let z := H*x^2
  have hz : 0 ≤ z := mul_nonneg hH.le (sq_nonneg _)
  have hz₁ : z ≤ 1 := (show z ≤ h from hHx).trans hh.le
  have hY₁ : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hp : (1+A)*Real.exp (-1) ≤ 1 := by
    apply (le_div_iff₀ (Real.exp_pos _)).1
    have H := XilonExp.inverse_e_ratio
    unfold A
    linarith only [H]
  have hA₀ : 0 ≤ A := by norm_num [A]
  have Hf := mul_le_mul_of_nonneg_left hfY (show 0 ≤ 1+A by linarith)
  have hfA : A*f ≤ 1-f := by nlinarith only [hp,Hf]
  have hb₀ : 0 ≤ 1-Real.exp (-z) := sub_nonneg.mpr (Real.exp_le_one_iff.2 (by linarith))
  have hAB : A*f^2 ≤ (1-f)*f := by
    have hh := mul_le_mul_of_nonneg_right hfA hf.le
    nlinarith only [hh]
  have h1 := mul_le_mul_of_nonneg_right hAB hb₀
  have h2 := mul_le_mul_of_nonneg_left (exp_loss hz) (mul_nonneg hA₀ (sq_nonneg f))
  have hP := avoidance_lower hf.le (hfY.trans hY₁) ha hb hX hY
  rw [hparts] at hP
  change _+(1-f)*f*(1-Real.exp (-z)) ≤ _ at hP
  have hWL : (1-f)^2+A*f^2*(z-z^2/2)-f^2*x^2*B h*(1+H*x)^2 ≤ W := by
    linarith only [hW,hP,h1,h2]
  have hm := mul_lt_mul_of_pos_right hend hH
  have E : endpoint x h H*H =
      XilonEnvelope.J x+B h*(1+H*x)^2+(A/2)*H^2*x^2 := by
    unfold endpoint
    field_simp [hH.ne']
    <;> ring
  rw [E] at hm
  have hf2x2 : 0 < f^2*x^2 := mul_pos (pow_pos hf _) (pow_pos hx _)
  have hmul := mul_lt_mul_of_pos_left hm hf2x2
  dsimp [z] at hWL
  nlinarith only [hF,hWL,hmul]

#print axioms exp_loss
#print axioms avoidance_lower
#print axioms excludes_of_analytic_bounds
end XilonDispersed
