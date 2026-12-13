import BuildGreedy
import Reduced
import RationalBounds

namespace XILONAI.PositiveSource
open Finset XilonLocal
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι]

theorem exp_cap_lt : 1+Real.exp (53/100) < Real.exp 1 := by
  have H := XilonLocal.rational_exp_bounds (53/100) (by norm_num) (by norm_num)
  have J := XilonLocal.rational_exp_bounds 1 (by norm_num) (by norm_num)
  have hh : XilonCoeff.eu (53/100) < 17000000 := by decide +kernel
  have hj : 27000000 < XilonCoeff.el 1 := by decide +kernel
  norm_num [XilonLocal.scaled,XilonExp.D] at H J
  have h₁ : (XilonCoeff.eu (53/100):ℝ) < 17000000 := by exact_mod_cast hh
  have h₂ : (27000000:ℝ) < (XilonCoeff.el 1:ℝ) := by exact_mod_cast hj
  linarith only [H.2,J.1,h₁,h₂]

private theorem paired_exp (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    Real.exp x + Real.exp y ≤ 1+Real.exp (x+y) := by
  have heX : 1 ≤ Real.exp x := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hx
  have heY : 1 ≤ Real.exp y := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hy
  have H := mul_nonneg (sub_nonneg.mpr heX) (sub_nonneg.mpr heY)
  rw [Real.exp_add]
  nlinarith only [H]

theorem block_light (I : Finset ι) (x y : ι → ℝ) (a b : ℝ) (i : ι) (hi : i ∈ I)
    (hx : ∀ j ∈ I, 0≤x j) (hy : ∀ j ∈ I, 0≤y j)
    (hs : ∀ j ∈ I, x j+y j≤53/100)
    (ha : (∑ j ∈ I,x j)=a) (hb : (∑ j ∈ I,y j)=b)
    (ha₀ : 0≤a) (hb₀ : 0≤b) :
    a*P (I.erase i) x + b*P (I.erase i) y ≤ 1 := by
  have hsum (w : ι → ℝ) : ∑ j ∈ I.erase i,w j = (∑ j ∈ I,w j)-w i := by
    have H := add_sum_erase I w hi
    linarith only [H]
  have px := (XilonLog.product_bounds (I.erase i) x 1 (53/100) (by norm_num)
    (fun j hj => ⟨hx j (mem_of_mem_erase hj),by
      linarith only [hs j (mem_of_mem_erase hj),hy j (mem_of_mem_erase hj)]⟩)).2
  have py := (XilonLog.product_bounds (I.erase i) y 1 (53/100) (by norm_num)
    (fun j hj => ⟨hy j (mem_of_mem_erase hj),by
      linarith only [hs j (mem_of_mem_erase hj),hx j (mem_of_mem_erase hj)]⟩)).2
  rw [hsum,ha,show -(a-x i)=-a+x i by ring,Real.exp_add] at px
  rw [hsum,hb,show -(b-y i)=-b+y i by ring,Real.exp_add] at py
  have X := mul_le_mul_of_nonneg_left px ha₀
  have Y := mul_le_mul_of_nonneg_left py hb₀
  have X' := mul_le_mul_of_nonneg_right (XilonLog.endpoint_upper a) (Real.exp_pos (x i)).le
  have Y' := mul_le_mul_of_nonneg_right (XilonLog.endpoint_upper b) (Real.exp_pos (y i)).le
  have H : Real.exp (x i)+Real.exp (y i)≤1+Real.exp (53/100) := (paired_exp (x i) (y i) (hx i hi) (hy i hi)).trans
    (by linarith only [Real.exp_le_exp.mpr (hs i hi)])
  have H' := mul_le_mul_of_nonneg_left (H.trans exp_cap_lt.le) (Real.exp_pos (-1)).le
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at H'
  calc
    _ ≤ Real.exp (-1)*Real.exp (x i)+Real.exp (-1)*Real.exp (y i) :=
      add_le_add (by simpa only [P,mul_assoc] using X.trans (by simpa only [mul_assoc] using X'))
        (by simpa only [P,mul_assoc] using Y.trans (by simpa only [mul_assoc] using Y'))
    _ = Real.exp (-1)*(Real.exp (x i)+Real.exp (y i)) := by ring
    _ ≤ 1 := H'

noncomputable def lowW (I : Finset ι) (x y : ι → ℝ) (a b c : ℝ) : ℝ :=
  1-a*P I x-b*P I y+c*(P0 I x y+E I x y)

private theorem loss_nonneg (X Y z e p q : ℝ)
    (hx : 0≤X) (hy : 0≤Y) (hp : 0≤p) (hq : 0≤q)
    (hc : z+e≤X*Y) (hz : 0≤z) (hl : X+Y≤1) :
    0≤X*p^2 + Y*q^2 - (z+e)*(p^2+q^2) - 2*e*p*q + (p+q)*z*p*q := by
  have H := mul_le_mul_of_nonneg_right hc (sq_nonneg (p+q))
  have u := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hl)) (sq_nonneg p)
  have v := mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hl)) (sq_nonneg q)
  have wz : 0≤(p+q)*z*p*q := mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hp hq) hz) hp) hq
  have t := mul_nonneg (mul_nonneg hz hp) hq
  nlinarith only [H,u,v,wz,t,sq_nonneg (X*p-Y*q)]

theorem light_step (R : XilonGreedy.Run ι) (x y : ι → ℝ) (a b c : ℝ) (t : ℕ)
    (hx : ∀ i, 0≤x i) (hy : ∀ i, 0≤y i) (hxy : ∀ i, x i+y i=R.mass i)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c ∧ c≤a*b)
    (hxs : (∑ i ∈ R.active t,x i)=a) (hys : (∑ i ∈ R.active t,y i)=b)
    (hcap : R.peak t≤53/100)
    (hxl : x (R.left t)=x (R.pick t)/2) (hxr : x (R.right t)=x (R.pick t)/2)
    (hyl : y (R.left t)=y (R.pick t)/2) (hyr : y (R.right t)=y (R.pick t)/2) :
    lowW (R.active (t+1)) x y a b c ≤ lowW (R.active t) x y a b c := by
  let S := (R.active t).erase (R.pick t)
  let p := x (R.pick t)
  let q := y (R.pick t)
  let X := a*P S x
  let Y := b*P S y
  let z := c*P0 S x y
  let e := c*E S x y
  have hm i (hi : i ∈ R.active t) : x i+y i≤53/100 :=
    (hxy i).le.trans ((R.maximal t i hi).trans hcap)
  have hp₀ i (hi : i ∈ S) : 0≤rho x y i := by
    unfold rho
    linarith only [hm i (mem_of_mem_erase hi)]
  have hP₀ : 0≤P0 S x y := prod_nonneg hp₀
  have hE : 0≤E S x y := E_nonneg S x y (fun i _ => hx i) (fun i _ => hy i) hp₀
  have hxyS : P0 S x y+E S x y ≤ P S x*P S y :=
    first_two_le_product S x y (fun i _ => hx i) (fun i _ => hy i) hp₀
  have hh : z+e≤X*Y := by
    calc
      _ = c*(P0 S x y+E S x y) := by dsimp [z,e]; ring
      _ ≤ a*b*(P0 S x y+E S x y) := mul_le_mul_of_nonneg_right hc.2 (add_nonneg hP₀ hE)
      _ ≤ a*b*(P S x*P S y) := mul_le_mul_of_nonneg_left hxyS (mul_nonneg ha hb)
      _ = _ := by dsimp [X,Y]; ring
  have hX : 0≤X := mul_nonneg ha (prod_nonneg (fun i hi => by
    linarith only [hm i (mem_of_mem_erase hi),hy i]))
  have hY : 0≤Y := mul_nonneg hb (prod_nonneg (fun i hi => by
    linarith only [hm i (mem_of_mem_erase hi),hx i]))
  have hL : X+Y≤1 := block_light (R.active t) x y a b (R.pick t) (R.selected t)
    (fun i _ => hx i) (fun i _ => hy i) hm hxs hys ha hb
  have H := loss_nonneg X Y z e p q hX hY (hx _) (hy _) hh (mul_nonneg hc.1 hP₀) hL
  have iden : 4*(lowW (R.active t) x y a b c-lowW (R.active (t+1)) x y a b c) =
      X*p^2 + Y*q^2 - (z+e)*(p^2+q^2) - 2*e*p*q + (p+q)*z*p*q := by
    have hs : R.active t = insert (R.pick t) S := (insert_erase (R.selected t)).symm
    have ho : R.pick t ∉ S := notMem_erase _ _
    have hn : R.right t ∉ S := fun h => R.freshRight t (mem_of_mem_erase h)
    have hn' : R.left t ∉ insert (R.right t) S := by
      simp only [mem_insert,not_or]
      exact ⟨R.distinct t,fun h => R.freshLeft t (mem_of_mem_erase h)⟩
    have hs' : R.active (t+1) = insert (R.left t) (insert (R.right t) S) := R.step t
    unfold lowW
    rw [hs,hs',E_insert ho,E_insert hn',E_insert hn]
    simp only [P,P0,prod_insert ho,prod_insert hn,prod_insert hn',rho,hxl,hxr,hyl,hyr]
    dsimp [X,Y,z,e,p,q,P,P0,rho]
    ring
  linarith only [H,iden]

#print axioms exp_cap_lt
#print axioms light_step
end XILONAI.PositiveSource
