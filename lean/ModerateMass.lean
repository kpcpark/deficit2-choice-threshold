import DispersedClosed
import LargePhase

namespace XILONAI.PositiveSource
open Finset XilonGrid XilonLocal XilonIntegrated
variable {ι : Type*} [DecidableEq ι]

theorem moderate_for_band (I : Finset ι) (x y : ι → ℝ) (a b F : ℝ)
    (hx : ∀ i ∈ I, 0≤x i) (hy : ∀ i ∈ I, 0≤y i)
    (hc : ∀ i ∈ I, x i+y i ≤ 3/4)
    (ha : (∑ i ∈ I,x i)=a) (hb : (∑ i ∈ I,y i)=b)
    (ha₀ : (16:ℝ)/25 ≤ a) (ha₁ : a≤1) (hb₀ : (16:ℝ)/25 ≤ b) (hb₁ : b≤1)
    (band : Band) (hgroups : groups band=1)
    (i : ι) (hi : i∈I) (hm : (lo band:ℝ)≤x i+y i)
    (hF : F-(1-Real.exp (-1))^2 ≤ (target band:ℝ)) :
    F < XilonLocal.W I x y a b := by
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
  have hcap : R.peak 0≤3/4 := by
    obtain ⟨k,hk,he⟩ := mem_map.mp hq0
    change (R.pick 0).mass ≤ _
    rw [←he]
    change max (x k) 0+max (y k) 0≤_
    rw [max_eq_left (hx k hk),max_eq_left (hy k hk)]
    exact hc k hk
  let S : Phase R := {
    x := Atom.x, y := Atom.y, a := a, b := b, hx := Atom.hx, hy := Atom.hy,
    hxy := fun _ => rfl, ha₀ := ha₀, hb₀ := hb₀, ha₁ := ha₁, hb₁ := hb₁, hxs := haR, hys := hbR,
    hxl := fun _ => rfl, hxr := fun _ => rfl, hyl := fun _ => rfl, hyr := fun _ => rfl, hpeak := hcap }
  let roots : Fin (groups band) ↪ Atom ι := ⟨fun _ => f i,fun k l _ => Fin.ext (by
    have hk := k.isLt
    have hl := l.isLt
    omega)⟩
  have hroot (j : Fin (groups band)) : roots j ∈ R.active 0 := by
    change f i ∈ I.map f
    exact mem_map.mpr ⟨i,hi,rfl⟩
  have hrMass (j : Fin (groups band)) : R.mass (roots j)=x i+y i := by
    change max (x i) 0+max (y i) 0=_
    rw [max_eq_left (hx i hi),max_eq_left (hy i hi)]
  have H := S.excludes_band (buildRun_fresh J hJ tag) band roots hroot (x i+y i) hm (hc i hi) hrMass F hF
  change F < XilonLocal.W (I.map f) Atom.x Atom.y a b at H
  have HE := lowW_map I f x y Atom.x Atom.y a b (a*b)
    (fun j hj => max_eq_left (hx j hj)) (fun j hj => max_eq_left (hy j hj))
  have HM : XilonLocal.W (I.map f) Atom.x Atom.y a b = XilonLocal.W I x y a b := by
    simpa only [lowW,XilonLocal.W,mul_add,add_assoc] using HE
  exact H.trans_eq HM

#print axioms moderate_for_band
end XILONAI.PositiveSource
