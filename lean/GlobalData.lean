import GlobalLightGate

namespace XILONAI.PositiveSource
open Finset XilonLocal XilonOverlap
variable {ι : Type*} [DecidableEq ι]

theorem global_zero_data (I : Finset ι) (x y : ι → ℝ) (a b : ℝ)
    (hx : ∀ i ∈ I, 0≤x i) (hy : ∀ i ∈ I, 0≤y i)
    (hs : ∀ i ∈ I, x i+y i≤1)
    (ha : (∑ i ∈ I,x i)=a) (hb : (∑ i ∈ I,y i)=b) (ha' : 0≤a ∧ a≤1) (hb' : 0≤b ∧ b≤1) (hc : 0≤sourceC a b) :
    1-a*Real.exp (-a)-b*Real.exp (-b)+sourceC a b*Real.exp (-(a+b)) ≤ lowW I x y a b (sourceC a b) := by
  classical
  by_cases hI : I.Nonempty
  · let f : ι ↪ Atom ι := ⟨fun i => ⟨.inl i,max (x i) 0,max (y i) 0,le_max_right _ _,le_max_right _ _⟩,
      fun i j h => Sum.inl.inj (congrArg Atom.tag h)⟩
    let J := I.map f
    have hJ : J.Nonempty := hI.map
    have tag : ∀ q ∈ J, ∀ j, q.tag≠.inr j := by
      intro q hq j
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hq
      exact Sum.inl_ne_inr
    let R := buildRun J hJ tag
    have haR : (∑ i ∈ R.active 0,Atom.x i)=a := by
      change (∑ i ∈ I.map f,Atom.x i)=a
      rw [sum_map,←ha]
      exact sum_congr rfl fun i hi => max_eq_left (hx i hi)
    have hbR : (∑ i ∈ R.active 0,Atom.y i)=b := by
      change (∑ i ∈ I.map f,Atom.y i)=b
      rw [sum_map,←hb]
      exact sum_congr rfl fun i hi => max_eq_left (hy i hi)
    have hi0 := R.selected 0
    change R.pick 0 ∈ I.map f at hi0
    have hcap : R.peak 0≤1 := by
      obtain ⟨i,hi,he⟩ := mem_map.mp hi0
      change (R.pick 0).mass ≤ _
      rw [←he]
      change max (x i) 0+max (y i) 0≤_
      rw [max_eq_left (hx i hi),max_eq_left (hy i hi)]
      exact hs i hi
    have H := global_zero_run R Atom.x Atom.y a b Atom.hx Atom.hy (fun q => rfl)
      ha' hb' hc haR hbR hcap (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    change _ ≤ lowW (I.map f) Atom.x Atom.y a b (sourceC a b) at H
    exact H.trans_eq (lowW_map I f x y Atom.x Atom.y a b (sourceC a b)
      (fun i hi => max_eq_left (hx i hi)) (fun i hi => max_eq_left (hy i hi)))
  · have hh := Finset.not_nonempty_iff_eq_empty.mp hI
    subst I
    simp at ha hb
    subst a; subst b
    norm_num [lowW,sourceC,P,XilonLocal.P0,XilonLocal.E]

#print axioms global_zero_data
end XILONAI.PositiveSource
