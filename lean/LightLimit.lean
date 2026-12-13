import LightSplit
import SourceNonpositive

namespace XILONAI.PositiveSource
open Finset Filter XilonLocal
open scoped BigOperators Topology
variable {ι : Type*} [DecidableEq ι]

theorem reduced_limit (R : XilonGreedy.Run ι) (x y : ι → ℝ) (a b c : ℝ)
    (hx : ∀ i, 0≤x i) (hy : ∀ i, 0≤y i) (hxy : ∀ i, x i+y i=R.mass i)
    (hxs : ∀ t, (∑ i ∈ R.active t,x i)=a) (hys : ∀ t, (∑ i ∈ R.active t,y i)=b)
    (hcap : ∀ t, R.peak t≤53/100) :
    Tendsto (fun t => lowW (R.active t) x y a b c) atTop
      (𝓝 (1-a*Real.exp (-a)-b*Real.exp (-b)+c*Real.exp (-(a+b)))) := by
  have X := R.component_limit x a (fun i => ⟨hx i,by linarith only [hy i,hxy i]⟩) hxs
  have Y := R.component_limit y b (fun i => ⟨hy i,by linarith only [hx i,hxy i]⟩) hys
  have Z := R.component_limit (fun i => x i+y i) (a+b)
    (fun i => ⟨add_nonneg (hx i) (hy i),(hxy i).le⟩)
    (fun t => by rw [sum_add_distrib,hxs,hys])
  have hr t i (hi : i ∈ R.active t) : 0≤rho x y i := by
    have H := (R.maximal t i hi).trans (hcap t)
    unfold rho
    linarith only [H,hxy i]
  have hEr t : E (R.active t) x y ≤ R.peak t*b := by
    rw [←hys t]
    exact E_bound _ _ _ _ (fun i hi => ⟨hx i, by
      linarith only [hy i,hxy i,(show R.mass i≤R.peak t from R.maximal t i hi)]⟩)
        (fun i _ => hy i) (hr t)
  have hEl t : 0≤E (R.active t) x y :=
    E_nonneg _ _ _ (fun i _ => hx i) (fun i _ => hy i) (hr t)
  have hE : Tendsto (fun t => E (R.active t) x y) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using R.peak_limit.mul_const b) hEl hEr
  have H := (((tendsto_const_nhds (x := (1:ℝ))).sub (X.const_mul a)).sub
    (Y.const_mul b)).add ((Z.add hE).const_mul c)
  convert H using 1
  · funext t
    unfold lowW P P0 rho
    have HH : (∏ i ∈ R.active t, (1-x i-y i)) = ∏ i ∈ R.active t, (1-(x i+y i)) :=
      prod_congr rfl fun i _ => by ring
    rw [HH]
  · ring_nf

theorem limit_le_initial (R : XilonGreedy.Run ι) (x y : ι → ℝ) (a b c : ℝ)
    (hx : ∀ i, 0≤x i) (hy : ∀ i, 0≤y i) (hxy : ∀ i, x i+y i=R.mass i)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c ∧ c≤a*b)
    (hxs : (∑ i ∈ R.active 0,x i)=a) (hys : (∑ i ∈ R.active 0,y i)=b)
    (hcap : R.peak 0≤53/100)
    (hxl : ∀ t, x (R.left t)=x (R.pick t)/2) (hxr : ∀ t, x (R.right t)=x (R.pick t)/2)
    (hyl : ∀ t, y (R.left t)=y (R.pick t)/2) (hyr : ∀ t, y (R.right t)=y (R.pick t)/2) :
    1-a*Real.exp (-a)-b*Real.exp (-b)+c*Real.exp (-(a+b)) ≤ lowW (R.active 0) x y a b c := by
  have X t := (R.component_conserved x hxl hxr t).trans hxs
  have Y t := (R.component_conserved y hyl hyr t).trans hys
  have H t := (R.peak_antitone (Nat.zero_le t)).trans hcap
  have mono : Antitone (fun t => lowW (R.active t) x y a b c) :=
    antitone_nat_of_succ_le (fun t => light_step R x y a b c t hx hy hxy ha hb hc (X t) (Y t) (H t)
      (hxl t) (hxr t) (hyl t) (hyr t))
  exact le_of_tendsto' (reduced_limit R x y a b c hx hy hxy X Y H)
    (fun t => mono (Nat.zero_le t))

theorem lowW_map {κ : Type*} [DecidableEq κ] (I : Finset ι) (f : ι ↪ κ)
    (x y : ι → ℝ) (u v : κ → ℝ) (a b c : ℝ)
    (hu : ∀ i ∈ I,u (f i)=x i) (hv : ∀ i ∈ I,v (f i)=y i) :
    lowW (I.map f) u v a b c = lowW I x y a b c := by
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
  rw [lowW,lowW,hP u x hu,hP v y hv,Z _ Subset.rfl,EE]

theorem lowW_ge_lim (I : Finset ι) (x y : ι → ℝ) (a b c : ℝ)
    (hx : ∀ i ∈ I, 0≤x i) (hy : ∀ i ∈ I, 0≤y i)
    (hs : ∀ i ∈ I, x i+y i≤53/100)
    (ha : (∑ i ∈ I,x i)=a) (hb : (∑ i ∈ I,y i)=b) (hc : 0≤c ∧ c≤a*b) :
    1-a*Real.exp (-a)-b*Real.exp (-b)+c*Real.exp (-(a+b)) ≤ lowW I x y a b c := by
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
    have hcap : R.peak 0≤53/100 := by
      obtain ⟨i,hi,he⟩ := mem_map.mp hi0
      change (R.pick 0).mass ≤ _
      rw [←he]
      change max (x i) 0+max (y i) 0≤_
      rw [max_eq_left (hx i hi),max_eq_left (hy i hi)]
      exact hs i hi
    have ha₀ : 0≤a := ha ▸ sum_nonneg hx
    have hb₀ : 0≤b := hb ▸ sum_nonneg hy
    have H := limit_le_initial R Atom.x Atom.y a b c Atom.hx Atom.hy (fun q => rfl)
      ha₀ hb₀ hc haR hbR hcap (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    change _ ≤ lowW (I.map f) Atom.x Atom.y a b c at H
    exact H.trans_eq (lowW_map I f x y Atom.x Atom.y a b c
      (fun i hi => max_eq_left (hx i hi)) (fun i hi => max_eq_left (hy i hi)))
  · have hh := Finset.not_nonempty_iff_eq_empty.mp hI
    subst I
    simp at ha hb
    subst a; subst b
    have he : c=0 := by simp at hc; linarith only [hc.1,hc.2]
    simp [he,lowW]

#print axioms lowW_ge_lim
end XILONAI.PositiveSource
