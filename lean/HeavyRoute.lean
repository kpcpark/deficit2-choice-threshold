import CrossThreshold

namespace XILONAI.PositiveSource
open Finset XilonLocal XilonGrid
variable {ι : Type*} [DecidableEq ι]

theorem heavy_prefix_route (R : XilonGreedy.Run ι) (hF : R.Fresh)
    (x y : ι → ℝ) (a b : ℝ)
    (hx : ∀ i, 0≤x i) (hy : ∀ i, 0≤y i) (hxy : ∀ i, x i+y i=R.mass i)
    (ha₀ : (16:ℝ)/25 ≤ a) (ha₁ : a≤1) (hb₀ : (16:ℝ)/25 ≤ b) (hb₁ : b≤1)
    (hxs : (∑ i ∈ R.active 0,x i)=a) (hys : (∑ i ∈ R.active 0,y i)=b)
    (hxl : ∀ t, x (R.left t)=x (R.pick t)/2) (hxr : ∀ t, x (R.right t)=x (R.pick t)/2)
    (hyl : ∀ t, y (R.left t)=y (R.pick t)/2) (hyr : ∀ t, y (R.right t)=y (R.pick t)/2)
    (s : ℕ) (hs : 18≤s) (hbig : 3/4 < R.peak 0) (hcap : R.peak 0≤1) :
    (normalizedCanonical s:ℝ) < XilonLocal.W (R.active 0) x y a b ∨
    ∃ t≤2, ∃ i∈R.active t,
      (53:ℝ)/100<x i+y i ∧ 1<lightSum (R.active t) x y a b i ∧
      (∀ j∈R.active t, j≠i → lightSum (R.active t) x y a b j<1) ∧
      XilonLocal.W (R.active t) x y a b ≤ XilonLocal.W (R.active 0) x y a b := by
  have ha : 0≤a := by linarith only [ha₀]
  have hb : 0≤b := by linarith only [hb₀]
  have hmass : (∑ i ∈ R.active 0,R.mass i)≤2 := by
    simp_rw [←hxy]
    rw [sum_add_distrib,hxs,hys]
    linarith only [ha₁,hb₁]
  have HX t := (R.component_conserved x hxl hxr t).trans hxs
  have HY t := (R.component_conserved y hyl hyr t).trans hys
  have HP t := (R.peak_antitone (Nat.zero_le t)).trans hcap
  have bound t i (hi : i∈R.active t) : x i+y i≤1 :=
    (hxy i).le.trans ((R.maximal t i hi).trans (HP t))
  have normW (I : Finset ι) : lowW I x y a b (a*b)=XilonLocal.W I x y a b := by
    unfold lowW XilonLocal.W
    ring
  obtain ⟨t,ht8,ht,hprev,hW⟩ := first_gate R x y a b (a*b) hx hy hxy ha hb
    ⟨mul_nonneg ha hb,le_rfl⟩ hcap hmass hxl hxr hyl hyr
  rw [normW,normW] at hW
  rcases ht with ht | ⟨i,hi,hu⟩
  · left
    cases t with
    | zero => exact (not_lt_of_ge ht hbig).elim
    | succ k =>
      exact (crossing_strict R hF x y a b hx hy hxy ha₀ ha₁ hb₀ hb₁ HX HY hxl hxr hyl hyr
        k s hs (hprev k (by omega)).1 ht (HP k)).trans_le hW
  · right
    have Hx (j : ι) (hj : j∈R.active t) : 0≤x j ∧ x j≤1 :=
      ⟨hx j,by linarith only [bound t j hj,hy j]⟩
    have Hy (j : ι) (hj : j∈R.active t) : 0≤y j ∧ y j≤1 :=
      ⟨hy j,by linarith only [bound t j hj,hx j]⟩
    exact ⟨t,ht8,i,hi,unlight_mass_gt _ x y a b i hi Hx Hy (HX t) (HY t) ha hb hu,
      hu,fun j hj hji => unlight_unique _ x y a b Hx Hy ⟨ha,ha₁⟩ ⟨hb,hb₁⟩ (HX t) (HY t)
        i j hi hj hji.symm hu,hW⟩

#print axioms heavy_prefix_route
end XILONAI.PositiveSource
