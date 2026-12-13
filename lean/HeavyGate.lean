import PeakTwo

namespace XILONAI.PositiveSource
open Finset XilonLocal
variable {ι : Type*} [DecidableEq ι]

private theorem any_light_loss_nonneg (X Y z e p q : ℝ)
    (hx : 0≤X) (hy : 0≤Y) (hp : 0≤p) (hq : 0≤q)
    (hc : z+e≤X*Y) (hz : 0≤z) (hl : X+Y≤1) :
    0≤X*p^2 + Y*q^2 - (z+e)*(p^2+q^2) - 2*e*p*q + (p+q)*z*p*q := by
  have H := mul_le_mul_of_nonneg_right hc (sq_nonneg (p+q))
  have u := mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hl)) (sq_nonneg p)
  have v := mul_nonneg (mul_nonneg hy (sub_nonneg.mpr hl)) (sq_nonneg q)
  have wz : 0≤(p+q)*z*p*q := mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hp hq) hz) hp) hq
  have t := mul_nonneg (mul_nonneg hz hp) hq
  nlinarith only [H,u,v,wz,t,sq_nonneg (X*p-Y*q)]

theorem step_of_light (R : XilonGreedy.Run ι) (x y : ι → ℝ) (a b c : ℝ) (t : ℕ)
    (hx : ∀ i, 0≤x i) (hy : ∀ i, 0≤y i)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c ∧ c≤a*b)
    (hm : ∀ i∈R.active t, x i+y i≤1)
    (hLight : lightSum (R.active t) x y a b (R.pick t)≤1)
    (hxl : x (R.left t)=x (R.pick t)/2) (hxr : x (R.right t)=x (R.pick t)/2)
    (hyl : y (R.left t)=y (R.pick t)/2) (hyr : y (R.right t)=y (R.pick t)/2) :
    lowW (R.active (t+1)) x y a b c ≤ lowW (R.active t) x y a b c := by
  let S := (R.active t).erase (R.pick t)
  let p := x (R.pick t)
  let q := y (R.pick t)
  let X := a*P S x
  let Y := b*P S y
  let z := c*P0 S x y
  let e := c*E S x y
  have hp₀ i (hi : i ∈ S) : 0≤rho x y i := by
    unfold rho
    linarith only [hm i (mem_of_mem_erase hi)]
  have hP₀ : 0≤P0 S x y := prod_nonneg hp₀
  have hE : 0≤E S x y := E_nonneg S x y (fun i _ => hx i) (fun i _ => hy i) hp₀
  have hxyS : P0 S x y+E S x y ≤ P S x*P S y :=
    first_two_le_product S x y (fun i _ => hx i) (fun i _ => hy i) hp₀
  have hh : z+e≤X*Y := by
    calc
      _ = c*(P0 S x y+E S x y) := by dsimp [z,e]; ring
      _ ≤ a*b*(P0 S x y+E S x y) := mul_le_mul_of_nonneg_right hc.2 (add_nonneg hP₀ hE)
      _ ≤ a*b*(P S x*P S y) := mul_le_mul_of_nonneg_left hxyS (mul_nonneg ha hb)
      _ = _ := by dsimp [X,Y]; ring
  have hX : 0≤X := mul_nonneg ha (prod_nonneg (fun i hi => by
    linarith only [hm i (mem_of_mem_erase hi),hy i]))
  have hY : 0≤Y := mul_nonneg hb (prod_nonneg (fun i hi => by
    linarith only [hm i (mem_of_mem_erase hi),hx i]))
  have hL : X+Y≤1 := hLight
  have H := any_light_loss_nonneg X Y z e p q hX hY (hx _) (hy _) hh (mul_nonneg hc.1 hP₀) hL
  have iden : 4*(lowW (R.active t) x y a b c-lowW (R.active (t+1)) x y a b c) =
      X*p^2 + Y*q^2 - (z+e)*(p^2+q^2) - 2*e*p*q + (p+q)*z*p*q := by
    have hs : R.active t = insert (R.pick t) S := (insert_erase (R.selected t)).symm
    have ho : R.pick t ∉ S := notMem_erase _ _
    have hn : R.right t ∉ S := fun h => R.freshRight t (mem_of_mem_erase h)
    have hn' : R.left t ∉ insert (R.right t) S := by
      simp only [mem_insert,not_or]
      exact ⟨R.distinct t,fun h => R.freshLeft t (mem_of_mem_erase h)⟩
    have hs' : R.active (t+1) = insert (R.left t) (insert (R.right t) S) := R.step t
    unfold lowW
    rw [hs,hs',E_insert ho,E_insert hn',E_insert hn]
    simp only [P,P0,prod_insert ho,prod_insert hn,prod_insert hn',rho,hxl,hxr,hyl,hyr]
    dsimp [X,Y,z,e,p,q,P,P0,rho]
    ring
  linarith only [H,iden]


theorem peak_eight (R : XilonGreedy.Run ι) (hcap : R.peak 0≤1)
    (htotal : (∑ i ∈ R.active 0,R.mass i)≤2) : R.peak 8≤3/4 := by
  have H : R.energy 0≤2 := by
    unfold XilonGreedy.Run.energy
    refine (sum_le_sum (fun i hi => ?_)).trans htotal
    have hh := (R.maximal 0 i hi).trans hcap
    nlinarith only [mul_nonneg (R.nonneg i) (sub_nonneg.mpr hh)]
  have Q := R.quantitative_peak 8
  by_contra! h
  have hQ := pow_lt_pow_left₀ h (by norm_num : (0:ℝ)≤3/4) (by decide : 2≠0)
  norm_num at Q hQ
  linarith only [Q,H,hQ]

theorem first_gate (R : XilonGreedy.Run ι) (x y : ι → ℝ) (a b c : ℝ)
    (hx : ∀ i, 0≤x i) (hy : ∀ i, 0≤y i) (hxy : ∀ i, x i+y i=R.mass i)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c ∧ c≤a*b)
    (hcap : R.peak 0≤1) (htotal : (∑ i ∈ R.active 0,R.mass i)≤2)
    (hxl : ∀ t, x (R.left t)=x (R.pick t)/2) (hxr : ∀ t, x (R.right t)=x (R.pick t)/2)
    (hyl : ∀ t, y (R.left t)=y (R.pick t)/2) (hyr : ∀ t, y (R.right t)=y (R.pick t)/2) :
    ∃ t≤2, (R.peak t≤3/4 ∨ ∃ i∈R.active t, 1 < lightSum (R.active t) x y a b i) ∧
      (∀ k<t, 3/4 < R.peak k ∧ ∀ i∈R.active k, lightSum (R.active k) x y a b i≤1) ∧
      lowW (R.active t) x y a b c ≤ lowW (R.active 0) x y a b c := by
  classical
  let Stop (t : ℕ) := R.peak t≤3/4 ∨ ∃ i∈R.active t, 1 < lightSum (R.active t) x y a b i
  have existsStop : ∃ t, Stop t := ⟨2,.inl (peak_two R hcap htotal)⟩
  let t := Nat.find existsStop
  have ht : Stop t := Nat.find_spec existsStop
  have ht8 : t≤2 := Nat.find_min' existsStop (show Stop 2 from .inl (peak_two R hcap htotal))
  have before (k : ℕ) (hk : k<t) :
      3/4<R.peak k ∧ ∀ i∈R.active k, lightSum (R.active k) x y a b i≤1 := by
    have H := Nat.find_min existsStop hk
    simpa only [Stop,not_or,not_le,not_exists,not_and,not_lt] using H
  have hmono (k : ℕ) (hk : k<t) :
      lowW (R.active (k+1)) x y a b c ≤ lowW (R.active k) x y a b c := by
    exact step_of_light R x y a b c k hx hy ha hb hc (fun i hi =>
      (hxy i).le.trans ((R.maximal k i hi).trans ((R.peak_antitone (Nat.zero_le k)).trans hcap)))
      ((before k hk).2 (R.pick k) (R.selected k)) (hxl k) (hxr k) (hyl k) (hyr k)
  have bound (k : ℕ) (hk : k≤t) : lowW (R.active k) x y a b c ≤ lowW (R.active 0) x y a b c := by
    induction k with
    | zero => rfl
    | succ k ih => exact (hmono k (by omega)).trans (ih (by omega))
  exact ⟨t,ht8,ht,before,bound t le_rfl⟩

#print axioms first_gate
end XILONAI.PositiveSource
