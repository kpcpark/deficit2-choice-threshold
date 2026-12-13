import ModerateCover

namespace XILONAI.PositiveSource
open Finset XilonLocal
variable {ι : Type*} [DecidableEq ι]

noncomputable def lightSum (I : Finset ι) (x y : ι → ℝ) (a b : ℝ) (i : ι) : ℝ :=
  a*P (I.erase i) x+b*P (I.erase i) y

private theorem two_omit_scalar (a t : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (ht : t ≤ a) :
    a*(2-t)*Real.exp (-(a-t)) ≤ a*(2-a) := by
  have H := Real.add_one_le_exp (a-t)
  have h₀ : 0 ≤ 2-a := by linarith only [ha.2]
  have h₁ := mul_le_mul_of_nonneg_left H h₀
  have h₂ : (2-a)*(1+(a-t)) ≥ 2-t := by
    nlinarith only [mul_nonneg (show 0≤1-a by linarith only [ha.2]) (sub_nonneg.mpr ht)]
  have hmid : 2-t ≤ (2-a)*Real.exp (a-t) := by linarith only [h₁,h₂]
  have he := mul_le_mul_of_nonneg_right hmid
    (Real.exp_pos (-(a-t))).le
  have hh : (2-a)*Real.exp (a-t)*Real.exp (-(a-t)) = 2-a := by
    rw [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  rw [hh] at he
  have he' := mul_le_mul_of_nonneg_left he ha.1
  simpa only [mul_assoc] using he'

theorem side_two_omit (I : Finset ι) (x : ι → ℝ) (a : ℝ) (i j : ι)
    (hi : i ∈ I) (hj : j ∈ I) (hij : i≠j)
    (hx : ∀ k ∈ I, 0≤x k ∧ x k≤1) (ha : 0≤a ∧ a≤1)
    (hs : (∑ k ∈ I,x k)=a) :
    a*P (I.erase i) x+a*P (I.erase j) x≤1 := by
  let S := (I.erase i).erase j
  have hii : i ∉ S := fun h => (notMem_erase i I) (mem_of_mem_erase h)
  have hjj : j ∉ S := notMem_erase _ _
  have hej : insert j S = I.erase i := insert_erase (mem_erase.mpr ⟨hij.symm,hj⟩)
  have hei : insert i S = I.erase j := by
    unfold S
    rw [Finset.erase_right_comm]
    exact insert_erase (mem_erase.mpr ⟨hij,hi⟩)
  have hS : S ⊆ I := (erase_subset j _).trans (erase_subset i _)
  have hv : (∑ k ∈ S,x k)=a-(x i+x j) := by
    have H := add_sum_erase I x hi
    have J := add_sum_erase (I.erase i) x (mem_erase.mpr ⟨hij.symm,hj⟩)
    change x j+(∑ k ∈ S,x k)=_ at J
    linarith only [H,J,hs]
  have hb : x i+x j≤a := by
    have H := sum_nonneg (s:=S) (fun k hk => (hx k (hS hk)).1)
    linarith only [H,hv]
  have hExp : P S x ≤ Real.exp (-(a-(x i+x j))) := by
    unfold P
    have H := (Real.exp_sum (s:=S) (f:=fun k => -x k)).symm
    rw [sum_neg_distrib,hv] at H
    rw [←H]
    exact prod_le_prod (fun k hk => sub_nonneg.mpr (hx k (hS hk)).2) (fun k _ => by
      have K := Real.add_one_le_exp (-x k)
      linarith only [K])
  have hm : 0≤a*(2-(x i+x j)) := mul_nonneg ha.1 (by
    linarith only [(hx i hi).2,(hx j hj).2])
  calc
    _ = a*(2-(x i+x j))*P S x := by
      conv_lhs => rw [←hej,←hei]
      unfold P
      rw [prod_insert hii,prod_insert hjj]
      ring
    _ ≤ a*(2-(x i+x j))*Real.exp (-(a-(x i+x j))) := mul_le_mul_of_nonneg_left hExp hm
    _ ≤ a*(2-a) := two_omit_scalar a (x i+x j) ha hb
    _ ≤ 1 := by nlinarith only [sq_nonneg (1-a)]

theorem unlight_unique (I : Finset ι) (x y : ι → ℝ) (a b : ℝ)
    (hx : ∀ k ∈ I, 0≤x k ∧ x k≤1) (hy : ∀ k ∈ I, 0≤y k ∧ y k≤1)
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1)
    (hxs : (∑ k ∈ I,x k)=a) (hys : (∑ k ∈ I,y k)=b)
    (i j : ι) (hi : i∈I) (hj : j∈I) (hij : i≠j)
    (h : 1 < lightSum I x y a b i) : lightSum I x y a b j < 1 := by
  have H := side_two_omit I x a i j hi hj hij hx ha hxs
  have HH := side_two_omit I y b i j hi hj hij hy hb hys
  unfold lightSum at *
  linarith only [H,HH,h]

theorem unlight_mass_gt (I : Finset ι) (x y : ι → ℝ) (a b : ℝ) (i : ι) (hi : i ∈ I)
    (hx : ∀ j ∈ I, 0≤x j ∧ x j≤1) (hy : ∀ j ∈ I, 0≤y j ∧ y j≤1)
    (ha : (∑ j ∈ I,x j)=a) (hb : (∑ j ∈ I,y j)=b)
    (ha₀ : 0≤a) (hb₀ : 0≤b)
    (hu : 1<lightSum I x y a b i) :
    (53:ℝ)/100 < x i+y i := by
  by_contra! h
  have hsum (w : ι → ℝ) : ∑ j ∈ I.erase i,w j = (∑ j ∈ I,w j)-w i := by
    have H := add_sum_erase I w hi
    linarith only [H]
  have hP (w : ι → ℝ) (hs : ∀ j∈I,w j≤1) : P (I.erase i) w ≤ Real.exp (-∑ j ∈ I.erase i,w j) := by
    unfold P
    rw [←sum_neg_distrib,Real.exp_sum]
    exact prod_le_prod (fun k hk => sub_nonneg.mpr (hs k (mem_of_mem_erase hk))) (fun k _ => by
      have K := Real.add_one_le_exp (-w k)
      linarith only [K])
  have px := hP x (fun j hj => (hx j hj).2)
  have py := hP y (fun j hj => (hy j hj).2)
  rw [hsum,ha,show -(a-x i)=-a+x i by ring,Real.exp_add] at px
  rw [hsum,hb,show -(b-y i)=-b+y i by ring,Real.exp_add] at py
  have X := mul_le_mul_of_nonneg_left px ha₀
  have Y := mul_le_mul_of_nonneg_left py hb₀
  have X' := mul_le_mul_of_nonneg_right (XilonLog.endpoint_upper a) (Real.exp_pos (x i)).le
  have Y' := mul_le_mul_of_nonneg_right (XilonLog.endpoint_upper b) (Real.exp_pos (y i)).le
  have heX : 1 ≤ Real.exp (x i) := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (hx i hi).1
  have heY : 1 ≤ Real.exp (y i) := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (hy i hi).1
  have H := mul_nonneg (sub_nonneg.mpr heX) (sub_nonneg.mpr heY)
  have HH := Real.exp_le_exp.mpr h
  rw [Real.exp_add] at HH
  have ck : Real.exp (x i)+Real.exp (y i) ≤ Real.exp 1 := by
    nlinarith only [H,HH,exp_cap_lt]
  have K := mul_le_mul_of_nonneg_left ck (Real.exp_pos (-1)).le
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at K
  unfold lightSum at hu
  nlinarith only [hu,X,Y,X',Y',K]

#print axioms unlight_unique
#print axioms unlight_mass_gt
end XILONAI.PositiveSource
