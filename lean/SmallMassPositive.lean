import LightLimit
import Eq18Integration

namespace XILONAI.PositiveSource
open Finset
variable {ι : Type*} [DecidableEq ι]

theorem complete_square (a b μ : ℝ) (hm : 0≤μ) :
    XilonOverlap.sourceC a b ≤ XilonOverlap.C a b μ := by
  by_cases hab : a+b≤1
  · rw [XilonOverlap.sourceC,max_eq_left (sub_nonneg.mpr hab)]
    unfold XilonOverlap.C
    nlinarith only [sq_nonneg (μ-(1-(a+b))/2)]
  · rw [XilonOverlap.sourceC,max_eq_right (by linarith : 1-(a+b)≤0)]
    unfold XilonOverlap.C
    nlinarith only [sq_nonneg μ,mul_nonneg hm (show 0≤a+b-1 by linarith)]

theorem positive_small_mass (I : Finset ι) (x y g : ι → ℝ) (a b μ : ℝ)
    (hx : ∀ i ∈ I, 0≤x i) (hy : ∀ i ∈ I, 0≤y i)
    (hcap : ∀ i ∈ I, x i+y i≤53/100)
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
  have low := lowW_ge_lim I x y a b c hx hy hcap ha hb ⟨hc.le,hc'⟩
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

#print axioms positive_small_mass
end XILONAI.PositiveSource

namespace XILONAI.LowCollision
open Finset XILONAI.Transversals XilonOverlap XilonDispersed XILONAI.PositiveSource
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

theorem cap_finite_small (s : ℕ) (h18 : 18≤s) (h22 : s≤22) :
    (cap s:ℝ)/(s:ℝ)≤53/100 := by
  have H : ∀ i : Fin 5, 100*cap (18+i.val) ≤ 53*(18+i.val) := by
    decide +kernel
  let i : Fin 5 := ⟨s-18,by omega⟩
  have h : 18+i.val=s := by dsimp [i]; omega
  have HH := H i
  rw [h] at HH
  have HR : (100:ℝ)*(cap s:ℝ)≤53*(s:ℝ) := by exact_mod_cast HH
  apply (div_le_iff₀ (show (0:ℝ)<s by exact_mod_cast (show 0<s by omega))).2
  linarith only [HR]

theorem geometric_positive (B : ι → Finset α) (A D : Finset α) (s : ℕ)
    (hs : 18≤s) (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (ha : A.card=s) (hd : D.card=s)
    (hsmall : s≤22 → ∀ i, inc B A i+inc B D i≤cap s)
    (hlarge : 23≤s → ∀ i, ((inc B A i:ℝ)+(inc B D i:ℝ))/(s:ℝ)≤517/1000) :
    let S : ℝ := s
    let a := 1-(extMass B A:ℝ)/S
    let b := 1-(extMass B D:ℝ)/S
    0<sourceC a b →
    (1-a*Real.exp (-a))*(1-b*Real.exp (-b))-
        (a*b-sourceC a b)*Real.exp (-(a+b)) ≤
      weight (Finset.univ : Finset ι)
        (fun i => (inc B A i:ℝ)/S) (fun i => (inc B D i:ℝ)/S)
        (fun i => (inc B (A∩D) i:ℝ)/S) a b ((extMass B (A∩D):ℝ)/S) := by
  intro S a b hc
  have hS : 0<S := by dsimp [S]; exact_mod_cast (show 0<s by omega)
  have ss (T : Finset α) (hT : T.card=s) :
      (∑ i,(inc B T i:ℝ)/S) = 1-(extMass B T:ℝ)/S := by
    have H := center_balance B T bd
    rw [hT] at H
    have H' : (extMass B T:ℝ)+∑ i,(inc B T i:ℝ)=S := by dsimp [S]; exact_mod_cast H
    simp only [div_eq_mul_inv,←Finset.sum_mul]
    field_simp [hS.ne']
    linarith only [H']
  refine positive_small_mass (Finset.univ : Finset ι) _ _ _ a b _ 
    (fun _ _ => div_nonneg (by positivity) hS.le)
    (fun _ _ => div_nonneg (by positivity) hS.le) ?_ (ss A ha) (ss D hd)
    (sub_le_self _ (div_nonneg (by positivity) hS.le))
    (sub_le_self _ (div_nonneg (by positivity) hS.le)) (div_nonneg (by positivity) hS.le)
    (fun _ _ => div_nonneg (by positivity) hS.le) ?_ ?_ hc
  · intro i _
    rw [←add_div]
    by_cases h : s≤22
    · have h' : (inc B A i:ℝ)+(inc B D i:ℝ)≤cap s := by exact_mod_cast (hsmall h i)
      exact (div_le_div_of_nonneg_right h' hS.le).trans (cap_finite_small s hs h)
    · exact (hlarge (by omega) i).trans (by norm_num)
  · intro i _
    apply div_le_div_of_nonneg_right _ hS.le
    exact_mod_cast (show inc B (A∩D) i ≤ inc B A i from card_le_card (fun z hz =>
      mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_inter.mp hz).2).1⟩))
  · intro i _
    apply div_le_div_of_nonneg_right _ hS.le
    exact_mod_cast (show inc B (A∩D) i ≤ inc B D i from card_le_card (fun z hz =>
      mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_inter.mp hz).2).2⟩))

#print axioms geometric_positive
end XILONAI.LowCollision
