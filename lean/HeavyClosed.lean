import GeometricGlobal

namespace XILONAI.PositiveSource
open Finset XilonLocal XilonGrid XilonOverlap
variable {ι : Type*} [DecidableEq ι]

theorem heavy_data_excludes (I : Finset ι) (x y : ι → ℝ) (a b : ℝ)
    (hx : ∀ i∈I,0≤x i) (hy : ∀ i∈I,0≤y i) (hc : ∀ i∈I,x i+y i≤1)
    (ha : (∑ i∈I,x i)=a) (hb : (∑ i∈I,y i)=b)
    (ha₀ : (16:ℝ)/25≤a) (ha₁ : a≤1) (hb₀ : (16:ℝ)/25≤b) (hb₁ : b≤1)
    (i : ι) (hi : i∈I) (hbig : 3/4<x i+y i) (s : ℕ) (hs : 18≤s) :
    (normalizedCanonical s:ℝ) < XilonLocal.W I x y a b := by
  classical
  let f : ι ↪ Atom ι := ⟨fun i => ⟨.inl i,max (x i) 0,max (y i) 0,le_max_right _ _,le_max_right _ _⟩,
      fun i j h => Sum.inl.inj (congrArg Atom.tag h)⟩
  let J := I.map f
  have hJ : J.Nonempty := (show I.Nonempty from ⟨i,hi⟩).map
  have tag : ∀ q ∈ J, ∀ j, q.tag≠.inr j := by
    intro q hq j
    obtain ⟨i,_,rfl⟩ := mem_map.mp hq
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
  have hq0 := R.selected 0
  change R.pick 0 ∈ I.map f at hq0
  have hcap : R.peak 0≤1 := by
    obtain ⟨k,hk,he⟩ := mem_map.mp hq0
    change (R.pick 0).mass ≤ _
    rw [←he]
    change max (x k) 0+max (y k) 0≤_
    rw [max_eq_left (hx k hk),max_eq_left (hy k hk)]
    exact hc k hk
  have hbigR : 3/4 < R.peak 0 := by
    have H := R.maximal 0 (f i) (show f i ∈ R.active 0 from mem_map.mpr ⟨i,hi,rfl⟩)
    change max (x i) 0 + max (y i) 0 ≤ R.peak 0 at H
    rw [max_eq_left (hx i hi),max_eq_left (hy i hi)] at H
    exact hbig.trans_le H
  have H := heavy_prefix_route R (buildRun_fresh J hJ tag) Atom.x Atom.y a b
    Atom.hx Atom.hy (fun _ => rfl) ha₀ ha₁ hb₀ hb₁ haR hbR
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) s hs hbigR hcap
  have Hfinal : (normalizedCanonical s:ℝ) < XilonLocal.W (R.active 0) Atom.x Atom.y a b := by
    rcases H with h | ⟨t,_,j,hj,hz,hl,_,hW⟩
    · exact h
    · have hmass k (hk : k∈R.active t) : k.x+k.y≤1 :=
        (R.maximal t k hk).trans ((R.peak_antitone (Nat.zero_le t)).trans hcap)
      have HX k (hk : k∈R.active t) : 0≤k.x ∧ k.x≤1 :=
        ⟨k.hx,by linarith only [hmass k hk,k.hy]⟩
      have HY k (hk : k∈R.active t) : 0≤k.y ∧ k.y≤1 :=
        ⟨k.hy,by linarith only [hmass k hk,k.hx]⟩
      have H1 := frozen_saturated_bound (R.active t) Atom.x Atom.y (fun _=>0) a b j hj HX HY
        ⟨by linarith only [ha₀],ha₁⟩ ⟨by linarith only [hb₀],hb₁⟩
        ((R.component_conserved Atom.x (fun _ => rfl) (fun _ => rfl) t).trans haR)
        ((R.component_conserved Atom.y (fun _ => rfl) (fun _ => rfl) t).trans hbR)
        (fun k hk => by
          have h : k.x+k.y-1≤0 := by linarith only [hmass k hk]
          simp [sat,max_eq_right h,k.hx,k.hy])
        (fun k hk => hmass k (mem_of_mem_erase hk)) (.inr hl)
      have H2 := saturated_rest (R.active t) Atom.x Atom.y hmass
      simp only [tail,one_mul,H2.1,H2.2] at H1
      have H3 := frozen_product_excludes_all s hs a b j.x j.y
        (HX j hj).1 (HX j hj).2 (HY j hj).1 (HY j hj).2 hz.le
      exact (H3.trans_le H1).trans_le hW
  change _ < XilonLocal.W (I.map f) Atom.x Atom.y a b at Hfinal
  have HE := lowW_map I f x y Atom.x Atom.y a b (a*b)
    (fun j hj => max_eq_left (hx j hj)) (fun j hj => max_eq_left (hy j hj))
  exact Hfinal.trans_eq (by simpa only [lowW,XilonLocal.W,mul_add,add_assoc] using HE)

#print axioms heavy_data_excludes
end XILONAI.PositiveSource
