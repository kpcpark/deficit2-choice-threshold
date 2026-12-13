import FrozenLight

namespace XILONAI.PositiveSource
open Finset Filter XilonLocal
open scoped BigOperators Topology
variable {ι : Type*} [DecidableEq ι]

theorem frozen_weight_limit (R : XilonGreedy.Run ι) (x y : ι → ℝ) (a b A B K D : ℝ)
    (hx : ∀ i, 0≤x i) (hy : ∀ i, 0≤y i) (hxy : ∀ i, x i+y i=R.mass i)
    (hxs : ∀ t, (∑ i ∈ R.active t,x i)=a) (hys : ∀ t, (∑ i ∈ R.active t,y i)=b)
    (hcap : ∀ t, R.peak t≤1) :
    Tendsto (fun t => frozenW (R.active t) x y A B K D) atTop
      (𝓝 (1-A*Real.exp (-a)-B*Real.exp (-b)+K*Real.exp (-(a+b)))) := by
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
  have H := ((((tendsto_const_nhds (x := (1:ℝ))).sub (X.const_mul A)).sub
    (Y.const_mul B)).add (Z.const_mul K)).add (hE.const_mul D)
  convert H using 1
  · funext t
    unfold frozenW P P0 rho
    have HH : (∏ i ∈ R.active t, (1-x i-y i)) = ∏ i ∈ R.active t, (1-(x i+y i)) :=
      prod_congr rfl fun i _ => by ring
    rw [HH]
  · ring_nf

theorem frozen_run_lower (R : XilonGreedy.Run ι) (x y : ι → ℝ) (a b z w K D : ℝ)
    (hx : ∀ i, 0≤x i) (hy : ∀ i, 0≤y i) (hxy : ∀ i, x i+y i=R.mass i)
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (hz : 0≤z ∧ z≤1) (hw : 0≤w ∧ w≤1)
    (hk : 0≤K ∧ K≤(a*(1-z))*(b*(1-w))) (hd : 0≤D ∧ D≤K)
    (hxs : (∑ i ∈ R.active 0,x i)=a-z) (hys : (∑ i ∈ R.active 0,y i)=b-w)
    (hcap : R.peak 0≤1)
    (hfr : 1≤z+w ∨ 1<a*P (R.active 0) x+b*P (R.active 0) y)
    (hxl : ∀ t, x (R.left t)=x (R.pick t)/2) (hxr : ∀ t, x (R.right t)=x (R.pick t)/2)
    (hyl : ∀ t, y (R.left t)=y (R.pick t)/2) (hyr : ∀ t, y (R.right t)=y (R.pick t)/2) :
    1-(a*(1-z))*Real.exp (-a+z)-(b*(1-w))*Real.exp (-b+w)+K*Real.exp (-(a+b)+z+w) ≤
      frozenW (R.active 0) x y (a*(1-z)) (b*(1-w)) K D := by
  let A := a*(1-z)
  let B := b*(1-w)
  have X t := (R.component_conserved x hxl hxr t).trans hxs
  have Y t := (R.component_conserved y hyl hyr t).trans hys
  have H t := (R.peak_antitone (Nat.zero_le t)).trans hcap
  have hmass t i (hi : i∈R.active t) : x i+y i≤1 :=
    (hxy i).le.trans ((R.maximal t i hi).trans (H t))
  have hiX t i (hi : i∈R.active t) : 0≤x i ∧ x i≤1 :=
    ⟨hx i,by linarith only [hmass t i hi,hy i]⟩
  have hiY t i (hi : i∈R.active t) : 0≤y i ∧ y i≤1 :=
    ⟨hy i,by linarith only [hmass t i hi,hx i]⟩
  have fmono : Monotone (fun t => a*P (R.active t) x+b*P (R.active t) y) := by
    apply monotone_nat_of_le_succ
    intro t
    exact add_le_add
      (mul_le_mul_of_nonneg_left (P_step_nondecreasing R x t (fun i hi => (hiX t i hi).2) (hxl t) (hxr t)) ha.1)
      (mul_le_mul_of_nonneg_left (P_step_nondecreasing R y t (fun i hi => (hiY t i hi).2) (hyl t) (hyr t)) hb.1)
  have fd t : 1≤z+w ∨ 1<a*P (R.active t) x+b*P (R.active t) y :=
    hfr.imp id (fun h => h.trans_le (fmono (Nat.zero_le t)))
  have mono : Antitone (fun t => frozenW (R.active t) x y A B K D) :=
    antitone_nat_of_succ_le (fun t =>
      frozen_step R x y A B K D t hx hy (mul_nonneg ha.1 (sub_nonneg.mpr hz.2))
        (mul_nonneg hb.1 (sub_nonneg.mpr hw.2)) hk hd (hmass t)
        (rest_light (R.active t) x y a b z w (R.pick t) (R.selected t) (hiX t) (hiY t)
          ha hb hz hw (X t) (Y t) (fd t)) (hxl t) (hxr t) (hyl t) (hyr t))
  have hLim := frozen_weight_limit R x y (a-z) (b-w) A B K D hx hy hxy X Y H
  have Z := le_of_tendsto' hLim (fun t => mono (Nat.zero_le t))
  simpa only [show -(a-z) = -a+z by ring, show -(b-w) = -b+w by ring,
    show -(a-z+(b-w)) = -(a+b)+z+w by ring, A,B] using Z

#print axioms frozen_weight_limit
#print axioms frozen_run_lower
end XILONAI.PositiveSource
