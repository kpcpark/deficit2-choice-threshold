import FrozenLimit

namespace XILONAI.PositiveSource
open Finset XilonLocal XilonGrid
variable {ι : Type*} [DecidableEq ι]

theorem frozenW_map {κ : Type*} [DecidableEq κ] (I : Finset ι) (f : ι ↪ κ)
    (x y : ι → ℝ) (u v : κ → ℝ) (A B K D : ℝ)
    (hu : ∀ i ∈ I,u (f i)=x i) (hv : ∀ i ∈ I,v (f i)=y i) :
    frozenW (I.map f) u v A B K D = frozenW I x y A B K D := by
  have hP (w : κ → ℝ) (r : ι → ℝ) (h : ∀ i ∈ I, w (f i)=r i) : P (I.map f) w=P I r := by
    unfold P
    rw [prod_map]
    exact prod_congr rfl fun i hi => by rw [h i hi]
  have Z (J : Finset ι) (h : J⊆I) : P0 (J.map f) u v=P0 J x y := by
    unfold P0
    rw [prod_map]
    exact prod_congr rfl fun i hi => by unfold rho; rw [hu i (h hi),hv i (h hi)]
  have EE : E (I.map f) u v=E I x y := by
    unfold E
    rw [sum_map]
    apply sum_congr rfl
    intro i hi
    rw [hu i hi,hv i hi,←map_erase,Z _ (erase_subset _ _)]
  rw [frozenW,frozenW,hP u x hu,hP v y hv,Z _ Subset.rfl,EE]

theorem frozen_data_lower (I : Finset ι) (x y : ι → ℝ) (a b z w K D : ℝ)
    (hx : ∀ i∈I,0≤x i) (hy : ∀ i∈I,0≤y i) (hs : ∀ i∈I,x i+y i≤1)
    (ha' : 0≤a ∧ a≤1) (hb' : 0≤b ∧ b≤1) (hz : 0≤z ∧ z≤1) (hw : 0≤w ∧ w≤1)
    (hK : 0≤K ∧ K≤(a*(1-z))*(b*(1-w))) (hD : 0≤D ∧ D≤K)
    (ha : (∑ i∈I,x i)=a-z) (hb : (∑ i∈I,y i)=b-w)
    (hfr : 1≤z+w ∨ 1<a*P I x+b*P I y) :
    1-(a*(1-z))*Real.exp (-a+z)-(b*(1-w))*Real.exp (-b+w)+K*Real.exp (-(a+b)+z+w) ≤
      frozenW I x y (a*(1-z)) (b*(1-w)) K D := by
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
    have haR : (∑ i ∈ R.active 0,Atom.x i)=a-z := by
      change (∑ i ∈ I.map f,Atom.x i)=a-z
      rw [sum_map,←ha]
      exact sum_congr rfl fun i hi => max_eq_left (hx i hi)
    have hbR : (∑ i ∈ R.active 0,Atom.y i)=b-w := by
      change (∑ i ∈ I.map f,Atom.y i)=b-w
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
    have Pmap (u : Atom ι → ℝ) (v : ι → ℝ) (h : ∀ i ∈ I, u (f i)=v i) :
        P (I.map f) u=P I v := by
      unfold P
      rw [prod_map]
      exact prod_congr rfl fun i hi => by rw [h i hi]
    have hfrR : 1≤z+w ∨ 1<a*P (R.active 0) Atom.x+b*P (R.active 0) Atom.y := by
      change 1≤z+w ∨ 1<a*P (I.map f) Atom.x+b*P (I.map f) Atom.y
      rwa [Pmap Atom.x x (fun i hi => max_eq_left (hx i hi)),
        Pmap Atom.y y (fun i hi => max_eq_left (hy i hi))]
    have H := frozen_run_lower R Atom.x Atom.y a b z w K D Atom.hx Atom.hy (fun q => rfl)
      ha' hb' hz hw hK hD haR hbR hcap hfrR (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    change _ ≤ frozenW (I.map f) Atom.x Atom.y (a*(1-z)) (b*(1-w)) K D at H
    exact H.trans_eq (frozenW_map I f x y Atom.x Atom.y (a*(1-z)) (b*(1-w)) K D
      (fun i hi => max_eq_left (hx i hi)) (fun i hi => max_eq_left (hy i hi)))
  · have hh := Finset.not_nonempty_iff_eq_empty.mp hI
    subst I
    have e₁ : a=z := by simp at ha; linarith
    have e₂ : b=w := by simp at hb; linarith
    rw [←e₁,←e₂,show -(a+b)+a+b=0 by ring]
    simp [frozenW,P,P0,E]

#print axioms frozen_data_lower
end XILONAI.PositiveSource
