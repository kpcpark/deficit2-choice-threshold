import SaturatedOverlap
import FrozenUniform

namespace XILONAI.PositiveSource
open Finset XilonLocal
variable {ι : Type*} [DecidableEq ι]

/-- Frozen block absorbed into the coefficients A,B,K,D; K is its
neutral-plus-pair term and D is its neutral term. -/
noncomputable def frozenW (I : Finset ι) (x y : ι → ℝ) (A B K D : ℝ) : ℝ :=
  1-A*P I x-B*P I y+K*P0 I x y+D*E I x y

theorem frozen_step (R : XilonGreedy.Run ι) (x y : ι → ℝ) (A B K D : ℝ) (t : ℕ)
    (hx : ∀ i, 0≤x i) (hy : ∀ i, 0≤y i)
    (ha : 0≤A) (hb : 0≤B) (hk : 0≤K ∧ K≤A*B) (hd : 0≤D ∧ D≤K)
    (hm : ∀ i∈R.active t, x i+y i≤1)
    (hLight : A*P ((R.active t).erase (R.pick t)) x+
      B*P ((R.active t).erase (R.pick t)) y≤1)
    (hxl : x (R.left t)=x (R.pick t)/2) (hxr : x (R.right t)=x (R.pick t)/2)
    (hyl : y (R.left t)=y (R.pick t)/2) (hyr : y (R.right t)=y (R.pick t)/2) :
    frozenW (R.active (t+1)) x y A B K D ≤ frozenW (R.active t) x y A B K D := by
  let S := (R.active t).erase (R.pick t)
  let p := x (R.pick t)
  let q := y (R.pick t)
  let X := A*P S x
  let Y := B*P S y
  let Z := K*P0 S x y+D*E S x y
  have hP₀ : 0≤P0 S x y := prod_nonneg (fun i hi => by
    unfold rho
    linarith only [hm i (mem_of_mem_erase hi)])
  have hE : 0≤E S x y := E_nonneg S x y (fun i _ => hx i) (fun i _ => hy i)
    (fun i hi => by unfold rho; linarith only [hm i (mem_of_mem_erase hi)])
  have hxyS : P0 S x y+E S x y ≤ P S x*P S y :=
    first_two_le_product S x y (fun i _ => hx i) (fun i _ => hy i)
      (fun i hi => by unfold rho; linarith only [hm i (mem_of_mem_erase hi)])
  have hh : Z≤X*Y := by
    calc
      _ ≤ K*(P0 S x y+E S x y) := by
        have h := mul_le_mul_of_nonneg_right hd.2 hE
        dsimp [Z]
        linarith only [h]
      _ ≤ A*B*(P0 S x y+E S x y) := mul_le_mul_of_nonneg_right hk.2 (add_nonneg hP₀ hE)
      _ ≤ A*B*(P S x*P S y) := mul_le_mul_of_nonneg_left hxyS (mul_nonneg ha hb)
      _ = _ := by dsimp [X,Y]; ring
  have hX : 0≤X := mul_nonneg ha (prod_nonneg (fun i hi => by
    linarith only [hm i (mem_of_mem_erase hi),hy i]))
  have hY : 0≤Y := mul_nonneg hb (prod_nonneg (fun i hi => by
    linarith only [hm i (mem_of_mem_erase hi),hx i]))
  have hL : X+Y≤1 := hLight
  have hp : 0≤p := hx _
  have hq : 0≤q := hy _
  have H := mul_le_mul_of_nonneg_right hh (sq_nonneg (p+q))
  have u := mul_nonneg (mul_nonneg hX (sub_nonneg.mpr hL)) (sq_nonneg p)
  have v := mul_nonneg (mul_nonneg hY (sub_nonneg.mpr hL)) (sq_nonneg q)
  have w : 0≤D*P0 S x y*p*q*(2+p+q) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hd.1 hP₀) hp) hq) (by linarith only [hp,hq])
  have iden : 4*(frozenW (R.active t) x y A B K D-frozenW (R.active (t+1)) x y A B K D) =
      X*p^2 + Y*q^2 - Z*(p+q)^2 + D*P0 S x y*p*q*(2+p+q) := by
    have hs : R.active t = insert (R.pick t) S := (insert_erase (R.selected t)).symm
    have ho : R.pick t ∉ S := notMem_erase _ _
    have hn : R.right t ∉ S := fun h => R.freshRight t (mem_of_mem_erase h)
    have hn' : R.left t ∉ insert (R.right t) S := by
      simp only [mem_insert,not_or]
      exact ⟨R.distinct t,fun h => R.freshLeft t (mem_of_mem_erase h)⟩
    have hs' : R.active (t+1) = insert (R.left t) (insert (R.right t) S) := R.step t
    unfold frozenW
    rw [hs,hs',E_insert ho,E_insert hn',E_insert hn]
    simp only [P,P0,prod_insert ho,prod_insert hn,prod_insert hn',rho,hxl,hxr,hyl,hyr]
    dsimp [X,Y,Z,p,q,P,P0,rho]
    ring
  nlinarith only [H,u,v,w,sq_nonneg (X*p-Y*q),iden]

theorem P_step_nondecreasing (R : XilonGreedy.Run ι) (x : ι → ℝ) (t : ℕ)
    (hx : ∀ i∈R.active t,x i≤1)
    (hxl : x (R.left t)=x (R.pick t)/2) (hxr : x (R.right t)=x (R.pick t)/2) :
    P (R.active t) x ≤ P (R.active (t+1)) x := by
  let S := (R.active t).erase (R.pick t)
  have hs : R.active t = insert (R.pick t) S := (insert_erase (R.selected t)).symm
  have ho : R.pick t ∉ S := notMem_erase _ _
  have hn : R.right t ∉ S := fun h => R.freshRight t (mem_of_mem_erase h)
  have hn' : R.left t ∉ insert (R.right t) S := by
    simp only [mem_insert,not_or]
    exact ⟨R.distinct t,fun h => R.freshLeft t (mem_of_mem_erase h)⟩
  have hs' : R.active (t+1) = insert (R.left t) (insert (R.right t) S) := R.step t
  have hS : 0≤P S x := prod_nonneg (fun i hi => sub_nonneg.mpr (hx i (mem_of_mem_erase hi)))
  unfold P at *
  rw [hs,hs',prod_insert ho,prod_insert hn',prod_insert hn,hxl,hxr]
  have H := mul_le_mul_of_nonneg_right
    (show 1-x (R.pick t)≤(1-x (R.pick t)/2)*(1-x (R.pick t)/2) by
      nlinarith only [sq_nonneg (x (R.pick t))]) hS
  simpa only [mul_assoc] using H

#print axioms frozen_step
end XILONAI.PositiveSource
