import FrozenOriginal

namespace XILONAI.PositiveSource
open Finset XilonLocal XilonOverlap
variable {ι : Type*} [DecidableEq ι]

theorem frozen_benchmark (a b z w : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hz : 0≤z) (hw : 0≤w) :
    (1-a*Real.exp (-a))*(1-b*Real.exp (-b)) ≤
      (1-a*((1-z)*Real.exp (-a+z)))*(1-b*((1-w)*Real.exp (-b+w))) := by
  have fact (t v : ℝ) (ht : 0≤t) (hv : 0≤v) :
      1-t*Real.exp (-t) ≤ 1-t*((1-v)*Real.exp (-t+v)) := by
    have H := XilonEnvelope.frozen_exp_scalar hv
    have H' : (1-v)*Real.exp v ≤ 1 := by nlinarith only [H,sq_nonneg v]
    have Q := mul_le_mul_of_nonneg_left H' (mul_nonneg ht (Real.exp_pos (-t)).le)
    rw [Real.exp_add]
    nlinarith only [Q]
  have B (t : ℝ) : 0≤1-t*Real.exp (-t) := by
    have H := XilonLog.endpoint_upper t
    have H' := Real.exp_le_exp.mpr (show (-1:ℝ)≤0 by norm_num)
    rw [Real.exp_zero] at H'
    linarith only [H,H']
  exact mul_le_mul (fact a z ha hz) (fact b w hb hw) (B b) ((B a).trans (fact a z ha hz))

theorem global_zero_run (R : XilonGreedy.Run ι) (x y : ι → ℝ) (a b : ℝ)
    (hx : ∀ i, 0≤x i) (hy : ∀ i, 0≤y i) (hxy : ∀ i, x i+y i=R.mass i)
    (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (hc : 0≤sourceC a b)
    (hxs : (∑ i ∈ R.active 0,x i)=a) (hys : (∑ i ∈ R.active 0,y i)=b)
    (hcap : R.peak 0≤1)
    (hxl : ∀ t, x (R.left t)=x (R.pick t)/2) (hxr : ∀ t, x (R.right t)=x (R.pick t)/2)
    (hyl : ∀ t, y (R.left t)=y (R.pick t)/2) (hyr : ∀ t, y (R.right t)=y (R.pick t)/2) :
    1-a*Real.exp (-a)-b*Real.exp (-b)+sourceC a b*Real.exp (-(a+b)) ≤
      lowW (R.active 0) x y a b (sourceC a b) := by
  classical
  let c := sourceC a b
  have hC : c≤a*b := by unfold c sourceC; nlinarith only [sq_nonneg (max (1-(a+b)) 0)]
  have HX t := (R.component_conserved x hxl hxr t).trans hxs
  have HY t := (R.component_conserved y hyl hyr t).trans hys
  have hp t := (R.peak_antitone (Nat.zero_le t)).trans hcap
  have hm t i (hi : i∈R.active t) : x i+y i≤1 :=
    (hxy i).le.trans ((R.maximal t i hi).trans (hp t))
  let Stop (t : ℕ) := R.peak t≤53/100 ∨ ∃ i∈R.active t,1<lightSum (R.active t) x y a b i
  obtain ⟨k,hk⟩ := R.eventually_peak_lt (show (0:ℝ)<53/100 by norm_num)
  have ex : ∃ t, Stop t := ⟨k,.inl (hk k le_rfl).le⟩
  let t := Nat.find ex
  have ht := Nat.find_spec ex
  have before (k : ℕ) (hk : k<t) : ∀ i∈R.active k, lightSum (R.active k) x y a b i≤1 := by
    have H := Nat.find_min ex hk
    simp only [Stop,not_or,not_le,not_exists,not_and,not_lt] at H
    exact H.2
  have hmono (k : ℕ) (hk : k<t) :
      lowW (R.active (k+1)) x y a b c ≤ lowW (R.active k) x y a b c :=
    step_of_light R x y a b c k hx hy ha.1 hb.1 ⟨hc,hC⟩ (hm k)
      (before k hk (R.pick k) (R.selected k)) (hxl k) (hxr k) (hyl k) (hyr k)
  have H (k : ℕ) (hk : k≤t) : lowW (R.active k) x y a b c ≤ lowW (R.active 0) x y a b c := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hmono k (by omega)).trans (ih (by omega))
  apply le_trans _ (H t le_rfl)
  rcases ht with h | ⟨i,hi,hu⟩
  · exact lowW_ge_lim (R.active t) x y a b c (fun i _ => hx i) (fun i _ => hy i)
      (fun i hi => (hxy i).le.trans ((R.maximal t i hi).trans h)) (HX t) (HY t) ⟨hc,hC⟩
  · have Hx j (hj : j∈R.active t) : 0≤x j ∧ x j≤1 := ⟨hx j,by linarith only [hm t j hj,hy j]⟩
    have Hy j (hj : j∈R.active t) : 0≤y j ∧ y j≤1 := ⟨hy j,by linarith only [hm t j hj,hx j]⟩
    have HA := mul_le_mul_of_nonneg_left (P_unit ((R.active t).erase i) x
      (fun j hj => Hx j (mem_of_mem_erase hj))).2 ha.1
    have HB := mul_le_mul_of_nonneg_left (P_unit ((R.active t).erase i) y
      (fun j hj => Hy j (mem_of_mem_erase hj))).2 hb.1
    have hab : 1≤a+b := by
      change 1<a*P ((R.active t).erase i) x+b*P ((R.active t).erase i) y at hu
      linarith only [HA,HB,hu]
    have hc' : c=a*b := by
      unfold c sourceC
      rw [max_eq_right (by linarith only [hab] : 1-(a+b)≤0)]
      norm_num
    have HH := frozen_saturated_bound (R.active t) x y (fun _ => 0) a b i hi Hx Hy ha hb
      (HX t) (HY t)
      (fun j hj => by
        have h : x j+y j-1≤0 := by linarith only [hm t j hj]
        simp [sat,max_eq_right h,(hx j),(hy j)])
      (fun j hj => hm t j (mem_of_mem_erase hj)) (.inr hu)
    have H' := (frozen_benchmark a b (x i) (y i) ha.1 hb.1 (hx i) (hy i)).trans HH
    have hh := saturated_rest (R.active t) x y (hm t)
    simp only [XilonOverlap.tail,one_mul,hh.1,hh.2] at H'
    change _ ≤ lowW (R.active t) x y a b (a*b) at H'
    change _ + c*Real.exp (-(a+b)) ≤ lowW _ x y a b c
    rw [hc',neg_add,Real.exp_add]
    nlinarith only [H']

#print axioms global_zero_run
end XILONAI.PositiveSource
