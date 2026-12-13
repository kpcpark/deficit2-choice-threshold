import FreezePersists

namespace XilonOverlap
open Finset
variable {ι : Type*} [DecidableEq ι]

noncomputable def sat (x y : ι → ℝ) (i : ι) := max (x i+y i-1) 0

theorem sat_zero_product (x y : ι → ℝ) (i : ι) :
    sat x y i * rho x y (sat x y) i = 0 := by
  by_cases h : x i+y i≤1
  · have H : x i+y i-1≤0 := by linarith
    simp [sat,max_eq_right H]
  · have H : 0≤x i+y i-1 := by linarith
    unfold rho sat
    rw [max_eq_left H]
    ring

theorem sat_identity (x y : ι → ℝ) (i : ι) :
    rho x y (sat x y) i + pair x y (sat x y) i = (1-x i)*(1-y i) := by
  have H := sat_zero_product x y i
  unfold rho at H
  unfold rho pair
  nlinarith only [H]

theorem saturated_tail_le (I : Finset ι) (x y g : ι → ℝ)
    (hg : ∀ i∈I, sat x y i≤g i ∧ g i≤x i ∧ g i≤y i) :
    tail I x y (sat x y) 1 ≤ tail I x y g 1 := by
  let z := sat x y
  have sz (i : ι) : 0≤z i := le_max_right _ _
  have rz (i : ι) : 0≤rho x y z i := by
    have H : x i+y i-1≤z i := le_max_left _ _
    unfold rho
    linarith only [H]
  have rg (i : ι) (hi : i∈I) : 0≤rho x y g i := by
    have H := (hg i hi).1
    have H' := rz i
    unfold rho at *
    linarith only [H,H']
  change tail I x y z 1 ≤ tail I x y g 1
  induction I using Finset.induction_on with
  | empty => simp [tail,E,P0]
  | @insert i I hi ih =>
    have H j hj := hg j (mem_insert_of_mem hj)
    have R j hj := rg j (mem_insert_of_mem hj)
    have hi0 := mem_insert_self i I
    have hz := hg i hi0
    have hP : P0 I x y z ≤ P0 I x y g := by
      unfold P0
      apply prod_le_prod (fun j _ => rz j)
      intro j hj
      unfold rho
      linarith only [(H j hj).1]
    have hP' : 0≤P0 I x y g := P0_nonneg I x y g R
    have hE : 0≤E I x y g := E_nonneg I x y g R (fun j hj =>
      mul_nonneg (sub_nonneg.mpr (H j hj).2.1) (sub_nonneg.mpr (H j hj).2.2))
    have hpair : 0≤pair x y z i := mul_nonneg (sub_nonneg.mpr (hz.1.trans hz.2.1))
      (sub_nonneg.mpr (hz.1.trans hz.2.2))
    rw [tail_insert hi,tail_insert hi]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih H R) (rz i))
      (mul_le_mul_of_nonneg_left hP hpair)).trans ?_
    have hd : 0≤g i-z i := sub_nonneg.mpr hz.1
    have gg : 0≤g i := (sz i).trans hz.1
    have zz : 0≤1-x i-y i+2*z i+(g i-z i) := by
      have hh := rz i
      unfold rho at hh
      linarith only [hh,gg]
    have hh := mul_nonneg hd (add_nonneg (mul_nonneg zz hP') hE)
    unfold rho pair tail
    nlinarith only [hh]

#print axioms sat_identity
#print axioms saturated_tail_le
end XilonOverlap
