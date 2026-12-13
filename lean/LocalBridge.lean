import Reduced
import Coeff

namespace XilonLocal
open Finset
open XilonExp (D)

variable {ι : Type*} [DecidableEq ι]

/-- End-to-end use of an integer corner certificate for a real split.
    The input box endpoints are provided by the analytic/rounding interface. -/
theorem corner_to_actual_loss (R : XilonGreedy.Run ι) (x y : ι → ℝ)
    (a b : ℝ) (t : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx₀ : ∀ i, 0 ≤ x i) (hy₀ : ∀ i, 0 ≤ y i)
    (hxy : ∀ i, x i+y i = R.mass i)
    (hpeak : R.peak t < 1)
    (hxl : x (R.left t) = x (R.pick t)/2)
    (hxr : x (R.right t) = x (R.pick t)/2)
    (hyl : y (R.left t) = y (R.pick t)/2)
    (hyr : y (R.right t) = y (R.pick t)/2)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : x (R.pick t) = R.peak t*r)
    (hy : y (R.pick t) = R.peak t*(1-r))
    (xl xu yl yu n i j d v : ℤ)
    (hd : 0 < d) (hxl' : 0 < xl) (hxu : xu < (D : ℤ)) (hxx : xl ≤ xu)
    (hyl' : 0 < yl) (hyu : yu < (D : ℤ)) (hyy : yl ≤ yu) (hn : n ≤ (D : ℤ))
    (hX₁ : (xl : ℝ)/D ≤ a*P (core R t) x) (hX₂ : a*P (core R t) x ≤ (xu : ℝ)/D)
    (hY₁ : (yl : ℝ)/D ≤ b*P (core R t) y) (hY₂ : b*P (core R t) y ≤ (yu : ℝ)/D)
    (hN : (n : ℝ)/D ≤ P0 (core R t) x y / (P (core R t) x*P (core R t) y))
    (hri : (i : ℝ)/d ≤ r) (hrj : r ≤ (j : ℝ)/d)
    (hll : v ≤ XilonCoeff.corner xl yl n i j d)
    (hlu : v ≤ XilonCoeff.corner xl yu n i j d)
    (hul : v ≤ XilonCoeff.corner xu yl n i j d)
    (huu : v ≤ XilonCoeff.corner xu yu n i j d) :
    (R.peak t)^2*((v : ℝ)/(4*(D : ℝ))) ≤ weightAt R x y a b t-weightAt R x y a b (t+1) := by
  have H := XilonCoeff.box_sound xl xu yl yu n i j d v hd hxl' hxu hxx
    hyl' hyu hyy hn _ _ _ r hX₁ hX₂ hY₁ hY₂ hN hri hrj hr hr' hll hlu hul huu
  have HH := actual_split_bound R x y a b t ha hb hx₀ hy₀ hxy hpeak hxl hxr hyl hyr
    hr hr' hx hy H
  rwa [div_div, mul_comm (D : ℝ) 4] at HH

/-- The selected maximum puts all the other blocks under U, allowing the
    analytic estimates to be applied to this very same sequence of weights. -/
theorem analytic_core_box (R : XilonGreedy.Run ι) (x y : ι → ℝ)
    (a b : ℝ) (t : ℕ) {L U r r₀ r₁ : ℝ}
    (hL : 0 ≤ L) (hLm : L ≤ R.peak t) (hmU : R.peak t ≤ U) (hU : U < 1)
    (hr₀ : 0 ≤ r₀) (hrr₀ : r₀ ≤ r) (hrr₁ : r ≤ r₁) (hr₁ : r₁ ≤ 1)
    (ha₀ : (16 : ℝ)/25 ≤ a) (ha₁ : a ≤ 1)
    (hb₀ : (16 : ℝ)/25 ≤ b) (hb₁ : b ≤ 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxy : ∀ i, x i+y i = R.mass i)
    (hxs : (∑ i ∈ R.active t, x i) = a) (hys : (∑ i ∈ R.active t, y i) = b)
    (hα : x (R.pick t) = R.peak t*r) (hβ : y (R.pick t) = R.peak t*(1-r)) :
    let G := XilonLog.majorant 16 U
    let B := XilonLog.base G (16/25)
    let X := a*P (core R t) x
    let Y := b*P (core R t) y
    (B*Real.exp (G*(L*r₀)) ≤ X ∧ X ≤ Real.exp (U*r₁-1)) ∧
    (B*Real.exp (G*(L*(1-r₁))) ≤ Y ∧ Y ≤ Real.exp (U*(1-r₀)-1)) ∧
    Real.exp (-((2-L)*XilonLog.collisionSlope U*
      (1+XilonLog.ratioCap U/(2*(1-XilonLog.ratioCap U))))) ≤
      P0 (core R t) x y / (P (core R t) x*P (core R t) y) := by
  let s := core R t
  have hm i (hi : i ∈ s) : x i+y i ≤ U := by
    rw [hxy]
    exact (show R.mass i ≤ R.peak t from R.maximal t i (mem_of_mem_erase hi)).trans hmU
  have ha : a-∑ i ∈ s,x i = R.peak t*r := by
    have hh : (∑ i ∈ s,x i)+x (R.pick t) = ∑ i ∈ R.active t,x i :=
      sum_erase_add _ _ (R.selected t)
    linarith only [hxs,hh,hα]
  have hb : b-∑ i ∈ s,y i = R.peak t*(1-r) := by
    have hh : (∑ i ∈ s,y i)+y (R.pick t) = ∑ i ∈ R.active t,y i :=
      sum_erase_add _ _ (R.selected t)
    linarith only [hys,hh,hβ]
  have H := XilonLog.typeC_rectangle s x y hL hLm hmU hU hr₀ hrr₀ hrr₁ hr₁
    ha₀ ha₁ hb₀ hb₁ (fun i _ => hx i) (fun i _ => hy i) hm ha hb
  simpa only [P,P0,rho,prod_mul_distrib] using H

#print axioms corner_to_actual_loss
#print axioms analytic_core_box
end XilonLocal
