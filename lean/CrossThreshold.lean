import HeavyGate

namespace XilonGreedy.Run
variable {ι : Type*} [DecidableEq ι]

def shift (R : Run ι) (k : ℕ) : Run ι where
  active t := R.active (k+t)
  mass := R.mass
  pick t := R.pick (k+t)
  left t := R.left (k+t)
  right t := R.right (k+t)
  nonneg := R.nonneg
  selected t := R.selected _
  maximal t := R.maximal _
  freshLeft t := R.freshLeft _
  freshRight t := R.freshRight _
  distinct t := R.distinct _
  step t := by simpa only [Nat.add_assoc] using R.step (k+t)
  halfLeft t := R.halfLeft _
  halfRight t := R.halfRight _

theorem shift_fresh (R : Run ι) (k : ℕ) (h : R.Fresh) : (R.shift k).Fresh := by
  intro t u hu b
  have H := h (k+t) (k+u) (by omega) b
  exact H

end XilonGreedy.Run

namespace XILONAI.PositiveSource
open Finset XilonLocal XilonGrid XilonIntegrated
variable {ι : Type*} [DecidableEq ι]

theorem children_target_all (s : ℕ) (hs : 18≤s) :
    (normalizedCanonical s:ℝ)-(1-Real.exp (-1))^2 ≤ (target .children:ℝ) := by
  by_cases hh : s≤22
  · let i : Fin 5 := ⟨s-18,by omega⟩
    have H := finite_gap i
    rw [show 18+i.val=s by dsimp [i]; omega] at H
    exact H.le.trans (by exact_mod_cast children_uniform (finiteBand i))
  · exact (XilonEnvelope.canonical_gap_strict s (by omega)).le.trans
      (by exact_mod_cast children_uniform .s23plus)

theorem crossing_strict (R : XilonGreedy.Run ι) (hF : R.Fresh)
    (x y : ι → ℝ) (a b : ℝ)
    (hx : ∀ i, 0≤x i) (hy : ∀ i, 0≤y i) (hxy : ∀ i, x i+y i=R.mass i)
    (ha₀ : (16:ℝ)/25 ≤ a) (ha₁ : a≤1) (hb₀ : (16:ℝ)/25 ≤ b) (hb₁ : b≤1)
    (hxs : ∀ t, (∑ i ∈ R.active t,x i)=a) (hys : ∀ t, (∑ i ∈ R.active t,y i)=b)
    (hxl : ∀ t, x (R.left t)=x (R.pick t)/2) (hxr : ∀ t, x (R.right t)=x (R.pick t)/2)
    (hyl : ∀ t, y (R.left t)=y (R.pick t)/2) (hyr : ∀ t, y (R.right t)=y (R.pick t)/2)
    (t s : ℕ) (hs : 18≤s) (hprev : 3/4 < R.peak t)
    (hnow : R.peak (t+1)≤3/4) (hcap : R.peak t≤1) :
    (normalizedCanonical s:ℝ) < XilonLocal.W (R.active (t+1)) x y a b := by
  let R' := R.shift (t+1)
  let S : Phase R' := {
    x := x, y := y, a := a, b := b, hx := hx, hy := hy, hxy := hxy,
    ha₀ := ha₀, ha₁ := ha₁, hb₀ := hb₀, hb₁ := hb₁, hxs := hxs (t+1), hys := hys (t+1),
    hxl := fun k => hxl (t+1+k), hxr := fun k => hxr (t+1+k),
    hyl := fun k => hyl (t+1+k), hyr := fun k => hyr (t+1+k),
    hpeak := hnow }
  let roots : Fin (groups .children) ↪ ι :=
    ⟨fun i => if i.val=0 then R.left t else R.right t, fun i j he => by
      apply Fin.ext
      have hI : i.val<2 := i.isLt
      have hJ : j.val<2 := j.isLt
      by_cases hi : i.val=0 <;> by_cases hj : j.val=0
      · omega
      · exact (R.distinct t (by simpa only [hi,hj,if_true,if_false] using he)).elim
      · exact ((R.distinct t).symm (by simpa only [hi,hj,if_true,if_false] using he)).elim
      · omega⟩
  have hr (j : Fin (groups .children)) : roots j ∈ R'.active 0 := by
    change (if j.val=0 then R.left t else R.right t) ∈ R.active (t+1)
    by_cases h : j.val=0
    · simpa only [h,if_true] using (R.children_at_next t).1
    · simpa only [h,if_false] using (R.children_at_next t).2
  have hrM (j : Fin (groups .children)) : R'.mass (roots j)=R.peak t/2 := by
    change R.mass (if j.val=0 then R.left t else R.right t)=R.peak t/2
    by_cases h : j.val=0
    · simpa only [h,if_true,XilonGreedy.Run.peak] using R.halfLeft t
    · simpa only [h,if_false,XilonGreedy.Run.peak] using R.halfRight t
  exact S.excludes_band (R.shift_fresh (t+1) hF) .children roots hr (R.peak t/2)
    (by norm_num [lo]; linarith only [hprev]) (by linarith only [hcap]) hrM _
    (children_target_all s hs)

#print axioms crossing_strict
end XILONAI.PositiveSource
