import Collision

namespace XilonLog

/-- An algebraic interface to the exact one-step loss formula.
    z and e denote a*b*P₀' and a*b*E' respectively. -/
noncomputable def fourLoss (X Y z e m r : ℝ) : ℝ :=
  let α := m*r
  let β := m*(1-r)
  X*α^2 + Y*β^2 - (z+e)*(α^2+β^2) - 2*e*α*β + m*z*α*β

/-- Replaces the collision-free factor by any lower bound n.
    This does not assume X + Y ≤ 1. -/
theorem split_loss (X Y z e m r n : ℝ)
    (hm : 0 ≤ m) (hr : 0 ≤ r) (hr' : r ≤ 1) (hz : 0 ≤ z)
    (hcover : z+e ≤ X*Y) (hcollision : n*X*Y ≤ z) :
    m^2 * XILONAI.SplitAlgebra.q X Y n r ≤ fourLoss X Y z e m r := by
  let α := m*r
  let β := m*(1-r)
  have hα : 0 ≤ α := mul_nonneg hm hr
  have hβ : 0 ≤ β := mul_nonneg hm (sub_nonneg.mpr hr')
  have hp := mul_le_mul_of_nonneg_right hcover (sq_nonneg (α+β))
  have hs := mul_le_mul_of_nonneg_right hcollision
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα) hβ)
  have ht := mul_nonneg (mul_nonneg (mul_nonneg hm hz) hα) hβ
  unfold fourLoss XILONAI.SplitAlgebra.q
  dsimp [α,β] at hp hs ht
  nlinarith only [hp,hs,ht]

#print axioms split_loss
end XilonLog
