import Reduced

namespace XilonDispersed
open Finset XilonLocal
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

noncomputable def total (s : Finset ι) (x y : ι → ℝ) := P s x*P s y
noncomputable def residual (s : Finset ι) (x y : ι → ℝ) := total s x y-(P0 s x y+E s x y)
noncomputable def thetaSum (s : Finset ι) (x y : ι → ℝ) := ∑ i ∈ s, XilonLog.collision (x i) (y i)

/-- Algebraic form of the two-success union bound: the error discarded in
    the ordered product is at most total times half the square of the sum
    of collision probabilities. -/
theorem residual_bound (s : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hm : ∀ i ∈ s, x i+y i < 1) :
    E s x y ≤ total s x y*thetaSum s x y ∧
    residual s x y ≤ total s x y*(thetaSum s x y)^2/2 := by
  induction s using Finset.induction_on with
  | empty => simp [E,P,P0,total,residual,thetaSum]
  | @insert i s hi ih =>
    have hxs j hj := hx j (mem_insert_of_mem hj)
    have hys j hj := hy j (mem_insert_of_mem hj)
    have hms j hj := hm j (mem_insert_of_mem hj)
    obtain ⟨hE,hR⟩ := ih hxs hys hms
    let r := rho x y i
    let d := x i*y i
    let T := total s x y
    let S := thetaSum s x y
    let p := XilonLog.collision (x i) (y i)
    have hx₀ := hx i (mem_insert_self i s)
    have hy₀ := hy i (mem_insert_self i s)
    have hm₀ := hm i (mem_insert_self i s)
    have hr : 0 ≤ r := by dsimp [r,rho]; linarith
    have hd : 0 ≤ d := mul_nonneg hx₀ hy₀
    have hp : 0 ≤ p := div_nonneg hd (mul_nonneg (by linarith) (by linarith))
    have hS : 0 ≤ S := by
      unfold S thetaSum XilonLog.collision
      exact sum_nonneg fun j hj => div_nonneg (mul_nonneg (hxs j hj) (hys j hj))
        (mul_nonneg (by linarith [hys j hj,hms j hj]) (by linarith [hxs j hj,hms j hj]))
    have hP₀ : 0 ≤ P0 s x y := by
      unfold P0
      exact prod_nonneg fun j hj => by unfold rho; linarith [hms j hj]
    have hρ j (hj : j ∈ s) : 0 ≤ rho x y j := by unfold rho; linarith [hms j hj]
    have hP : P0 s x y ≤ T := by
      have hh := first_two_le_product s x y hxs hys hρ
      have ee := E_nonneg s x y hxs hys hρ
      change P0 s x y+E s x y ≤ T at hh
      linarith only [hh,ee]
    have hT : 0 ≤ T := hP₀.trans hP
    have hden : r+d = (1-x i)*(1-y i) := by dsimp [r,d,rho]; ring
    have hθ : (r+d)*p = d := by
      rw [hden]
      dsimp [p,d,XilonLog.collision]
      rw [mul_comm,div_mul_cancel₀ _ (mul_pos (by linarith) (by linarith)).ne']
    have hTi : total (insert i s) x y = (r+d)*T := by
      unfold total P
      rw [prod_insert hi,prod_insert hi,hden]
      unfold T total P
      ring
    have hSi : thetaSum (insert i s) x y = p+S := sum_insert hi
    have hEi : E (insert i s) x y = d*P0 s x y+r*E s x y := E_insert hi x y
    have hRi : residual (insert i s) x y = (r+d)*residual s x y+d*E s x y := by
      unfold residual
      rw [hTi,hEi]
      unfold P0 at ⊢
      rw [prod_insert hi]
      change (r+d)*T-(r*P0 s x y+(d*P0 s x y+r*E s x y)) =
        (r+d)*(T-(P0 s x y+E s x y))+d*E s x y
      ring
    constructor
    · rw [hEi,hTi,hSi]
      change E s x y ≤ T*S at hE
      have hh₁ := mul_le_mul_of_nonneg_left hP hd
      have hh₂ := mul_le_mul_of_nonneg_left hE hr
      have hh₃ := mul_nonneg (mul_nonneg hd hT) hS
      have eq := congrArg (fun z : ℝ => z*T) hθ
      nlinarith only [hh₁,hh₂,hh₃,eq]
    · rw [hRi,hTi,hSi]
      change residual s x y ≤ T*S^2/2 at hR
      change E s x y ≤ T*S at hE
      have hh₁ := mul_le_mul_of_nonneg_left hR (add_nonneg hr hd)
      have hh₂ := mul_le_mul_of_nonneg_left hE hd
      have eq := congrArg (fun z : ℝ => z*T*S) hθ
      have hh₃ := mul_nonneg (mul_nonneg (add_nonneg hr hd) hT) (sq_nonneg p)
      nlinarith only [hh₁,hh₂,hh₃,eq]

theorem theta_bound (s : Finset ι) (x y : ι → ℝ) {h : ℝ}
    (hh : h < 1) (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hm : ∀ i ∈ s, x i+y i ≤ h) :
    thetaSum s x y ≤ (∑ i ∈ s, x i*y i)/(1-h) := by
  unfold thetaSum
  rw [div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro i hi
  unfold XilonLog.collision
  have H := mul_nonneg (hx i hi) (hy i hi)
  have Hd : 1-h ≤ (1-x i)*(1-y i) := by nlinarith only [hm i hi,H]
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left H (by linarith) Hd

#print axioms residual_bound
#print axioms theta_bound
end XilonDispersed
