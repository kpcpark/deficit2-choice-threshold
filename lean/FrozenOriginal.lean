import FrozenData

namespace XILONAI.PositiveSource
open Finset XilonLocal XilonGrid
variable {ι : Type*} [DecidableEq ι]

theorem saturated_rest (I : Finset ι) (x y : ι → ℝ)
    (hc : ∀ i∈I,x i+y i≤1) :
    XilonOverlap.P0 I x y (XilonOverlap.sat x y)=P0 I x y ∧
    XilonOverlap.E I x y (XilonOverlap.sat x y)=E I x y := by
  have H (J : Finset ι) (hJ : J⊆I) : XilonOverlap.P0 J x y (XilonOverlap.sat x y)=P0 J x y := by
    unfold XilonOverlap.P0 P0
    refine prod_congr rfl fun i hi => ?_
    have h : x i+y i-1≤0 := by linarith only [hc i (hJ hi)]
    simp [XilonOverlap.rho,rho,XilonOverlap.sat,max_eq_right h]
  refine ⟨H I Subset.rfl,?_⟩
  unfold XilonOverlap.E E
  refine sum_congr rfl fun i hi => ?_
  rw [H _ (erase_subset _ _)]
  have h : x i+y i-1≤0 := by linarith only [hc i hi]
  simp [XilonOverlap.pair,XilonOverlap.sat,max_eq_right h]

/-- The actual weight for a valid finite state dominates its frozen limit.
This also covers the saturated case x_f+y_f>1. -/
theorem frozen_original_bound (I : Finset ι) (x y g : ι → ℝ) (a b μ : ℝ)
    (j : ι) (hj : j∈I)
    (hx : ∀ i∈I,0≤x i ∧ x i≤1) (hy : ∀ i∈I,0≤y i ∧ y i≤1)
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1)
    (hxs : (∑ i ∈ I,x i)=a) (hys : (∑ i ∈ I,y i)=b)
    (hg : ∀ i∈I,XilonOverlap.sat x y i≤g i ∧ g i≤x i ∧ g i≤y i)
    (hμ : 0≤μ) (hother : ∀ i∈I.erase j,x i+y i≤1)
    (hfrozen : 1≤x j+y j ∨ 1<lightSum I x y a b j) :
    (1-a*((1-x j)*Real.exp (-a+x j)))*(1-b*((1-y j)*Real.exp (-b+y j))) ≤
      XilonOverlap.weight I x y g a b μ := by
  let S := I.erase j
  let z := x j
  let w := y j
  let f := XilonOverlap.sat x y
  let r := XilonOverlap.rho x y f j
  let c := a*b
  let K := c*((1-z)*(1-w))
  let D := c*r
  have Hab : 1≤a+b := by
    rcases hfrozen with h | h
    · have h₁ := add_sum_erase I x hj
      have h₂ := add_sum_erase I y hj
      have nn := sum_nonneg (s:=S) (fun i hi => (hx i (mem_of_mem_erase hi)).1)
      have mm := sum_nonneg (s:=S) (fun i hi => (hy i (mem_of_mem_erase hi)).1)
      change 0 ≤ ∑ i ∈ I.erase j,x i at nn
      change 0 ≤ ∑ i ∈ I.erase j,y i at mm
      linarith only [h,h₁,h₂,nn,mm,hxs,hys]
    · have H := (P_unit S x (fun i hi => hx i (mem_of_mem_erase hi))).2
      have HH := (P_unit S y (fun i hi => hy i (mem_of_mem_erase hi))).2
      have H' := mul_le_mul_of_nonneg_left H ha.1
      have HH' := mul_le_mul_of_nonneg_left HH hb.1
      change 1<a*P S x+b*P S y at h
      linarith only [H',HH',h]
  have hc : 0≤c := mul_nonneg ha.1 hb.1
  have hc₁ : c≤1 := by dsimp [c]; simpa using mul_le_mul ha.2 hb.2 hb.1 (by norm_num : (0:ℝ)≤1)
  have hcC : c≤XilonOverlap.C a b μ := by
    dsimp [c,XilonOverlap.C]
    nlinarith only [sq_nonneg μ,mul_nonneg hμ (show 0≤a+b-1 by linarith only [Hab])]
  have hρ (i : ι) : 0≤XilonOverlap.rho x y f i := by
    have H : x i+y i-1≤f i := le_max_left _ _
    unfold XilonOverlap.rho
    linarith only [H]
  have hr : 0≤r := hρ j
  have hK : 0≤K := mul_nonneg hc
    (mul_nonneg (sub_nonneg.mpr (hx j hj).2) (sub_nonneg.mpr (hy j hj).2))
  have hpair : 0≤XilonOverlap.pair x y f j := mul_nonneg
    (sub_nonneg.mpr ((hg j hj).1.trans (hg j hj).2.1))
    (sub_nonneg.mpr ((hg j hj).1.trans (hg j hj).2.2))
  have hSat : r+XilonOverlap.pair x y f j=(1-z)*(1-w) := XilonOverlap.sat_identity x y j
  have hD : 0≤D ∧ D≤K := ⟨mul_nonneg hc hr,mul_le_mul_of_nonneg_left
    (by linarith only [hSat,hpair]) hc⟩
  have form : frozenW S x y (a*(1-z)) (b*(1-w)) K D =
      1-a*P I x-b*P I y+c*XilonOverlap.tail I x y f 1 := by
    have hI : I=insert j S := (insert_erase hj).symm
    have hn : j∉S := notMem_erase _ _
    have H := saturated_rest S x y hother
    conv_rhs => rw [hI]
    have HP : XilonOverlap.P0 S x y f=P0 S x y := H.1
    have HE : XilonOverlap.E S x y f=E S x y := H.2
    rw [XilonOverlap.tail_insert hn]
    simp only [XilonOverlap.tail,one_mul,HP,HE,P,prod_insert hn]
    unfold frozenW P
    dsimp only [K,D]
    rw [←hSat]
    dsimp [z,w,r]
    ring
  have hgρ (i : ι) (hi : i∈I) : 0≤XilonOverlap.rho x y g i := by
    have H := hρ i
    have HH := (hg i hi).1
    unfold XilonOverlap.rho at *
    linarith only [H,HH]
  have pnon := XilonOverlap.P0_nonneg I x y g hgρ
  have enon := XilonOverlap.E_nonneg I x y g hgρ (fun i hi =>
    mul_nonneg (sub_nonneg.mpr (hg i hi).2.1) (sub_nonneg.mpr (hg i hi).2.2))
  have c1 := mul_le_mul_of_nonneg_right hcC pnon
  have c2 := mul_le_mul_of_nonneg_right hc₁ enon
  have c3 := mul_le_mul_of_nonneg_left (XilonOverlap.saturated_tail_le I x y g hg) hc
  have hW : frozenW S x y (a*(1-z)) (b*(1-w)) K D ≤ XilonOverlap.weight I x y g a b μ := by
    rw [form]
    simp only [XilonOverlap.tail,one_mul] at c3 ⊢
    unfold XilonOverlap.weight XilonOverlap.tail
    linarith only [c1,c2,c3]
  have H := frozen_data_lower S x y a b z w K D (fun i hi => (hx i (mem_of_mem_erase hi)).1)
    (fun i hi => (hy i (mem_of_mem_erase hi)).1) hother ha hb (hx j hj) (hy j hj)
    ⟨hK,by dsimp [K,c]; ring_nf; exact le_rfl⟩ hD
    (by have HH := add_sum_erase I x hj; dsimp [S,z]; linarith only [HH,hxs])
    (by have HH := add_sum_erase I y hj; dsimp [S,w]; linarith only [HH,hys]) hfrozen
  calc
    _ = 1-(a*(1-z))*Real.exp (-a+z)-(b*(1-w))*Real.exp (-b+w)+K*Real.exp (-(a+b)+z+w) := by
      have HH : Real.exp (-(a+b)+z+w)=Real.exp (-a+z)*Real.exp (-b+w) := by
        rw [←Real.exp_add,show -(a+b)+z+w=(-a+z)+(-b+w) by ring]
      rw [HH]
      dsimp [K,c,z,w]
      ring
    _ ≤ _ := H.trans hW

theorem frozen_saturated_bound (I : Finset ι) (x y g : ι → ℝ) (a b : ℝ)
    (j : ι) (hj : j∈I)
    (hx : ∀ i∈I,0≤x i ∧ x i≤1) (hy : ∀ i∈I,0≤y i ∧ y i≤1)
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1)
    (hxs : (∑ i ∈ I,x i)=a) (hys : (∑ i ∈ I,y i)=b)
    (hg : ∀ i∈I,XilonOverlap.sat x y i≤g i ∧ g i≤x i ∧ g i≤y i)
    (hother : ∀ i∈I.erase j,x i+y i≤1)
    (hfrozen : 1≤x j+y j ∨ 1<lightSum I x y a b j) :
    (1-a*((1-x j)*Real.exp (-a+x j)))*(1-b*((1-y j)*Real.exp (-b+y j))) ≤
      1-a*P I x-b*P I y+a*b*XilonOverlap.tail I x y (XilonOverlap.sat x y) 1 := by
  let S := I.erase j
  let z := x j
  let w := y j
  let f := XilonOverlap.sat x y
  let r := XilonOverlap.rho x y f j
  let c := a*b
  let K := c*((1-z)*(1-w))
  let D := c*r
  have hc : 0≤c := mul_nonneg ha.1 hb.1
  have hρ (i : ι) : 0≤XilonOverlap.rho x y f i := by
    have H : x i+y i-1≤f i := le_max_left _ _
    unfold XilonOverlap.rho
    linarith only [H]
  have hr : 0≤r := hρ j
  have hK : 0≤K := mul_nonneg hc
    (mul_nonneg (sub_nonneg.mpr (hx j hj).2) (sub_nonneg.mpr (hy j hj).2))
  have hpair : 0≤XilonOverlap.pair x y f j := mul_nonneg
    (sub_nonneg.mpr ((hg j hj).1.trans (hg j hj).2.1))
    (sub_nonneg.mpr ((hg j hj).1.trans (hg j hj).2.2))
  have hSat : r+XilonOverlap.pair x y f j=(1-z)*(1-w) := XilonOverlap.sat_identity x y j
  have hD : 0≤D ∧ D≤K := ⟨mul_nonneg hc hr,mul_le_mul_of_nonneg_left
    (by linarith only [hSat,hpair]) hc⟩
  have form : frozenW S x y (a*(1-z)) (b*(1-w)) K D =
      1-a*P I x-b*P I y+c*XilonOverlap.tail I x y f 1 := by
    have hI : I=insert j S := (insert_erase hj).symm
    have hn : j∉S := notMem_erase _ _
    have H := saturated_rest S x y hother
    conv_rhs => rw [hI]
    have HP : XilonOverlap.P0 S x y f=P0 S x y := H.1
    have HE : XilonOverlap.E S x y f=E S x y := H.2
    rw [XilonOverlap.tail_insert hn]
    simp only [XilonOverlap.tail,one_mul,HP,HE,P,prod_insert hn]
    unfold frozenW P
    dsimp only [K,D]
    rw [←hSat]
    dsimp [z,w,r]
    ring
  have H := frozen_data_lower S x y a b z w K D (fun i hi => (hx i (mem_of_mem_erase hi)).1)
    (fun i hi => (hy i (mem_of_mem_erase hi)).1) hother ha hb (hx j hj) (hy j hj)
    ⟨hK,by dsimp [K,c]; ring_nf; exact le_rfl⟩ hD
    (by have HH := add_sum_erase I x hj; dsimp [S,z]; linarith only [HH,hxs])
    (by have HH := add_sum_erase I y hj; dsimp [S,w]; linarith only [HH,hys]) hfrozen
  calc
    _ = 1-(a*(1-z))*Real.exp (-a+z)-(b*(1-w))*Real.exp (-b+w)+K*Real.exp (-(a+b)+z+w) := by
      have HH : Real.exp (-(a+b)+z+w)=Real.exp (-a+z)*Real.exp (-b+w) := by
        rw [←Real.exp_add,show -(a+b)+z+w=(-a+z)+(-b+w) by ring]
      rw [HH]
      dsimp [K,c,z,w]
      ring
    _ ≤ _ := H.trans_eq form

theorem frozen_original_excludes (I : Finset ι) (x y g : ι → ℝ) (a b μ : ℝ)
    (s : ℕ) (hs : 18≤s) (j : ι) (hj : j∈I)
    (hx : ∀ i∈I,0≤x i ∧ x i≤1) (hy : ∀ i∈I,0≤y i ∧ y i≤1)
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1)
    (hxs : (∑ i ∈ I,x i)=a) (hys : (∑ i ∈ I,y i)=b)
    (hg : ∀ i∈I,XilonOverlap.sat x y i≤g i ∧ g i≤x i ∧ g i≤y i)
    (hμ : 0≤μ) (hother : ∀ i∈I.erase j,x i+y i≤1)
    (hfrozen : 1≤x j+y j ∨ 1<lightSum I x y a b j) :
    (normalizedCanonical s:ℝ) < XilonOverlap.weight I x y g a b μ := by
  have hm : (53:ℝ)/100 ≤ x j+y j := by
    rcases hfrozen with h | h
    · linarith only [h]
    · exact (unlight_mass_gt I x y a b j hj hx hy hxs hys ha.1 hb.1 h).le
  exact (frozen_product_excludes_all s hs a b (x j) (y j) (hx j hj).1 (hx j hj).2
    (hy j hj).1 (hy j hj).2 hm).trans_le
    (frozen_original_bound I x y g a b μ j hj hx hy ha hb hxs hys hg hμ hother hfrozen)

#print axioms frozen_original_bound
#print axioms frozen_original_excludes
end XILONAI.PositiveSource
