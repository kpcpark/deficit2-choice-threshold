import GlobalData

namespace XILONAI.PositiveSource
open Finset
variable {ι : Type*} [DecidableEq ι]

theorem positive_source_below_one (I : Finset ι) (x y g : ι → ℝ) (a b μ : ℝ)
    (hx : ∀ i ∈ I, 0≤x i) (hy : ∀ i ∈ I, 0≤y i)
    (hcap : ∀ i ∈ I, x i+y i≤1)
    (ha : (∑ i ∈ I,x i)=a) (hb : (∑ i ∈ I,y i)=b)
    (ha₁ : a≤1) (hb₁ : b≤1) (hm : 0≤μ)
    (hg : ∀ i ∈ I, 0≤g i) (hgx : ∀ i ∈ I,g i≤x i) (hgy : ∀ i ∈ I,g i≤y i)
    (hc : 0<XilonOverlap.sourceC a b) :
    (1-a*Real.exp (-a))*(1-b*Real.exp (-b))-
        (a*b-XilonOverlap.sourceC a b)*Real.exp (-(a+b)) ≤
      XilonOverlap.weight I x y g a b μ := by
  let c := XilonOverlap.sourceC a b
  have hc' : c≤a*b := by
    unfold c XilonOverlap.sourceC
    nlinarith only [sq_nonneg (max (1-(a+b)) 0)]
  have ha₀ : 0≤a := ha ▸ sum_nonneg hx
  have hb₀ : 0≤b := hb ▸ sum_nonneg hy
  have hc₁ : c≤1 := hc'.trans (by simpa using mul_le_mul ha₁ hb₁ hb₀ (by norm_num : (0:ℝ)≤1))
  have hz : ∀ i ∈ I, 0≤XilonOverlap.rho x y g i := by
    intro i hi
    unfold XilonOverlap.rho
    linarith only [hcap i hi,hg i hi]
  have hP := XilonOverlap.P0_nonneg I x y g hz
  have hE := XilonOverlap.E_nonneg I x y g hz
    (fun i hi => mul_nonneg (sub_nonneg.mpr (hgx i hi)) (sub_nonneg.mpr (hgy i hi)))
  have hoverlap := XilonOverlap.internal_mono_zero I x y g 1 hx hy
    (fun i hi => (hcap i hi).trans (by norm_num)) hg hgx hgy
    (fun i hi => .inr (by linarith only [hcap i hi,hg i hi]))
  have hstep := mul_le_mul_of_nonneg_left hoverlap hc.le
  have hC := mul_le_mul_of_nonneg_right (complete_square a b μ hm) hP
  have hE' := mul_le_mul_of_nonneg_right hc₁ hE
  have eqP : XilonOverlap.P0 I x y (fun _ => 0) = XilonLocal.P0 I x y := by
    simp [XilonOverlap.P0,XilonLocal.P0,XilonOverlap.rho,XilonLocal.rho]
  have eqE : XilonOverlap.E I x y (fun _ => 0) = XilonLocal.E I x y := by
    simp [XilonOverlap.E,XilonLocal.E,XilonOverlap.P0,XilonLocal.P0,
      XilonOverlap.rho,XilonLocal.rho,XilonOverlap.pair]
  simp only [XilonOverlap.tail,one_mul,eqP,eqE] at hstep
  have low := global_zero_data I x y a b hx hy hcap ha hb ⟨ha₀,ha₁⟩ ⟨hb₀,hb₁⟩ hc.le
  have hfinal : lowW I x y a b c ≤ XilonOverlap.weight I x y g a b μ := by
    unfold lowW XilonOverlap.weight XilonOverlap.tail
    change c*XilonOverlap.P0 I x y g ≤ _ at hC
    linarith only [hC,hE',hstep]
  calc
    _ = 1-a*Real.exp (-a)-b*Real.exp (-b)+c*Real.exp (-(a+b)) := by
      rw [neg_add,Real.exp_add]
      unfold c
      ring
    _ ≤ _ := low.trans hfinal

theorem positive_source_general (I : Finset ι) (x y g : ι → ℝ) (a b μ : ℝ)
    (hx : ∀ i∈I,0≤x i ∧ x i≤1) (hy : ∀ i∈I,0≤y i ∧ y i≤1)
    (ha : (∑ i ∈ I,x i)=a) (hb : (∑ i ∈ I,y i)=b)
    (ha₁ : a≤1) (hb₁ : b≤1) (hm : 0≤μ)
    (hg : ∀ i∈I,XilonOverlap.sat x y i≤g i ∧ g i≤x i ∧ g i≤y i)
    (hc : 0<XilonOverlap.sourceC a b) :
    (1-a*Real.exp (-a))*(1-b*Real.exp (-b))-
        (a*b-XilonOverlap.sourceC a b)*Real.exp (-(a+b)) ≤
      XilonOverlap.weight I x y g a b μ := by
  by_cases h : ∀ i∈I,x i+y i≤1
  · exact positive_source_below_one I x y g a b μ (fun i hi => (hx i hi).1)
      (fun i hi => (hy i hi).1) h ha hb ha₁ hb₁ hm
      (fun i hi => (le_max_right _ _).trans (hg i hi).1)
      (fun i hi => (hg i hi).2.1) (fun i hi => (hg i hi).2.2) hc
  · push Not at h
    obtain ⟨i,hi,hh⟩ := h
    have H₀ := add_sum_erase I x hi
    have H₁ := add_sum_erase I y hi
    have hxE := sum_nonneg (s:=I.erase i) (fun j hj => (hx j (mem_of_mem_erase hj)).1)
    have hyE := sum_nonneg (s:=I.erase i) (fun j hj => (hy j (mem_of_mem_erase hj)).1)
    have hab : 1≤a+b := by linarith only [H₀,H₁,hxE,hyE,ha,hb,hh]
    have hC : XilonOverlap.sourceC a b=a*b := by
      unfold XilonOverlap.sourceC
      rw [max_eq_right (by linarith only [hab] : 1-(a+b)≤0)]
      norm_num
    have hother (j : ι) (hj : j∈I.erase i) : x j+y j≤1 := by
      have Hx := single_le_sum (f:=x) (fun k hk => (hx k (mem_of_mem_erase hk)).1) hj
      have Hy := single_le_sum (f:=y) (fun k hk => (hy k (mem_of_mem_erase hk)).1) hj
      linarith only [Hx,Hy,H₀,H₁,ha,hb,ha₁,hb₁,hh]
    have ha₀ : 0≤a := ha ▸ sum_nonneg (fun i hi => (hx i hi).1)
    have hb₀ : 0≤b := hb ▸ sum_nonneg (fun i hi => (hy i hi).1)
    rw [hC,sub_self,zero_mul,sub_zero]
    exact (frozen_benchmark a b (x i) (y i) ha₀ hb₀ (hx i hi).1 (hy i hi).1).trans
      (frozen_original_bound I x y g a b μ i hi hx hy ⟨ha₀,ha₁⟩ ⟨hb₀,hb₁⟩ ha hb hg hm hother (.inl hh.le))

#print axioms positive_source_general
end XILONAI.PositiveSource
