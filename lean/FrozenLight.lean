import FrozenSplit

namespace XILONAI.PositiveSource
open Finset XilonLocal
variable {ι : Type*} [DecidableEq ι]

theorem P_unit (I : Finset ι) (x : ι → ℝ) (hx : ∀ i∈I,0≤x i ∧ x i≤1) :
    0≤P I x ∧ P I x≤1 := by
  unfold P
  exact ⟨prod_nonneg (fun i hi => sub_nonneg.mpr (hx i hi).2),
    prod_le_one (fun i hi => sub_nonneg.mpr (hx i hi).2) (fun i hi => by linarith [(hx i hi).1])⟩

private theorem side_frozen (I : Finset ι) (x : ι → ℝ) (a z : ℝ) (i : ι) (hi : i∈I)
    (hx : ∀ k∈I,0≤x k ∧ x k≤1) (ha : 0≤a ∧ a≤1) (hz : 0≤z ∧ z≤1)
    (hxs : (∑ k ∈ I,x k)=a-z) :
    a*P I x+a*(1-z)*P (I.erase i) x≤1 := by
  let S := I.erase i
  let t := z+x i
  have hsum : (∑ k ∈ S,x k)=a-t := by
    have H := add_sum_erase I x hi
    dsimp [t,S]
    linarith only [H,hxs]
  have hta : t≤a := by
    have H := sum_nonneg (s:=S) (fun k hk => (hx k (mem_of_mem_erase hk)).1)
    linarith only [H,hsum]
  have hP : P S x≤Real.exp (-(a-t)) := by
    unfold P
    have H := (Real.exp_sum (s:=S) (f:=fun k => -x k)).symm
    rw [sum_neg_distrib,hsum] at H
    rw [←H]
    exact prod_le_prod (fun k hk => sub_nonneg.mpr (hx k (mem_of_mem_erase hk)).2)
      (fun k _ => by have H := Real.add_one_le_exp (-x k); linarith only [H])
  have he : a*(2-t)*Real.exp (-(a-t)) ≤ a*(2-a) := by
    have hn : 0≤2-a := by linarith only [ha.2]
    have H := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a-t)) hn
    have h₀ := mul_nonneg (show 0≤1-a by linarith only [ha.2]) (sub_nonneg.mpr hta)
    have h₁ : 2-t ≤ (2-a)*Real.exp (a-t) := by nlinarith only [H,h₀]
    have H' := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-(a-t))).le
    rw [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at H'
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left H' ha.1
  have hQ : P I x=(1-x i)*P S x := by
    conv_lhs => rw [←insert_erase hi]
    unfold P
    rw [prod_insert (notMem_erase _ _)]
  calc
    _ = a*(2-t)*P S x := by rw [hQ]; dsimp [S,t]; ring
    _ ≤ a*(2-t)*Real.exp (-(a-t)) := mul_le_mul_of_nonneg_left hP
      (mul_nonneg ha.1 (by dsimp [t]; linarith only [hz.2,(hx i hi).2]))
    _ ≤ a*(2-a) := he
    _ ≤ 1 := by nlinarith only [sq_nonneg (1-a)]

theorem rest_light (I : Finset ι) (x y : ι → ℝ) (a b z w : ℝ) (i : ι) (hi : i∈I)
    (hx : ∀ k∈I,0≤x k ∧ x k≤1) (hy : ∀ k∈I,0≤y k ∧ y k≤1)
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1)
    (hz : 0≤z ∧ z≤1) (hw : 0≤w ∧ w≤1)
    (hxs : (∑ k ∈ I,x k)=a-z) (hys : (∑ k ∈ I,y k)=b-w)
    (hfrozen : 1≤z+w ∨ 1<a*P I x+b*P I y) :
    (a*(1-z))*P (I.erase i) x+(b*(1-w))*P (I.erase i) y≤1 := by
  rcases hfrozen with h | h
  · have H := (P_unit (I.erase i) x (fun j hj => hx j (mem_of_mem_erase hj))).2
    have HH := (P_unit (I.erase i) y (fun j hj => hy j (mem_of_mem_erase hj))).2
    have H' := mul_le_mul_of_nonneg_left H (mul_nonneg ha.1 (sub_nonneg.mpr hz.2))
    have HH' := mul_le_mul_of_nonneg_left HH (mul_nonneg hb.1 (sub_nonneg.mpr hw.2))
    have ha' := mul_le_mul_of_nonneg_right ha.2 (sub_nonneg.mpr hz.2)
    have hb' := mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.mpr hw.2)
    nlinarith only [H',HH',ha',hb',h]
  · have H := side_frozen I x a z i hi hx ha hz hxs
    have HH := side_frozen I y b w i hi hy hb hw hys
    linarith only [H,HH,h]

#print axioms rest_light
end XILONAI.PositiveSource
