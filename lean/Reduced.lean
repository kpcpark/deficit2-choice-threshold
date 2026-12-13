import Limit
import SplitLoss

/-! Block weights and splitting identity from Allagan et al., Theorem 7.7,
    https://arxiv.org/html/2612.00371v1,
    in the regime where the common incidence in each block is zero.
    The double-occupancy term E must still be kept at finite stages. -/
namespace XilonLocal
open Finset Filter
open scoped BigOperators Topology

variable {ι : Type*} [DecidableEq ι]

noncomputable def rho (x y : ι → ℝ) (i : ι) := 1-x i-y i
noncomputable def P (s : Finset ι) (x : ι → ℝ) := ∏ i ∈ s, (1-x i)
noncomputable def P0 (s : Finset ι) (x y : ι → ℝ) := ∏ i ∈ s, rho x y i
noncomputable def E (s : Finset ι) (x y : ι → ℝ) :=
  ∑ i ∈ s, x i * y i * P0 (s.erase i) x y
noncomputable def W (s : Finset ι) (x y : ι → ℝ) (a b : ℝ) :=
  1-a*P s x-b*P s y+a*b*(P0 s x y+E s x y)

theorem E_insert {s : Finset ι} {i : ι} (hi : i ∉ s) (x y : ι → ℝ) :
    E (insert i s) x y = x i*y i*P0 s x y + rho x y i*E s x y := by
  unfold E
  rw [sum_insert hi, erase_insert hi, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
  have hie : i ∉ s.erase j := fun h => hi (mem_of_mem_erase h)
  rw [erase_insert_of_ne hji.symm, P0, prod_insert hie, ← P0]
  ring

theorem E_nonneg (s : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hr : ∀ i ∈ s, 0 ≤ rho x y i) : 0 ≤ E s x y := by
  unfold E P0
  exact sum_nonneg fun i hi => mul_nonneg (mul_nonneg (hx i hi) (hy i hi))
    (prod_nonneg fun _ hj => hr _ (mem_of_mem_erase hj))

/-- The zero-or-one term bound (20), without division by any factor. -/
theorem first_two_le_product (s : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hr : ∀ i ∈ s, 0 ≤ rho x y i) :
    P0 s x y+E s x y ≤ P s x*P s y := by
  induction s using Finset.induction_on with
  | empty => simp [P0,E,P]
  | @insert i s hi ih =>
    have hx' j hj := hx j (mem_insert_of_mem hj)
    have hy' j hj := hy j (mem_insert_of_mem hj)
    have hr' j hj := hr j (mem_insert_of_mem hj)
    have hi0 := hr i (mem_insert_self i s)
    have hi1 := mul_nonneg (hx i (mem_insert_self i s)) (hy i (mem_insert_self i s))
    have hh := ih hx' hy' hr'
    have hE := E_nonneg s x y hx' hy' hr'
    calc
      _ = rho x y i*(P0 s x y+E s x y)+x i*y i*P0 s x y := by
        rw [E_insert hi, P0, prod_insert hi, ← P0]
        ring
      _ ≤ (rho x y i+x i*y i)*(P0 s x y+E s x y) := by
        nlinarith only [mul_nonneg hi1 hE]
      _ ≤ (rho x y i+x i*y i)*(P s x*P s y) :=
        mul_le_mul_of_nonneg_left hh (add_nonneg hi0 hi1)
      _ = _ := by
        simp only [P,prod_insert hi,rho]
        ring

variable (R : XilonGreedy.Run ι)
noncomputable def weightAt (x y : ι → ℝ) (a b : ℝ) (t : ℕ) := W (R.active t) x y a b
def core (t : ℕ) := (R.active t).erase (R.pick t)

/-- Exact finite-stage identity; the correction E is retained on both sides. -/
theorem actual_split_identity (x y : ι → ℝ) (a b : ℝ) (t : ℕ)
    (hxl : x (R.left t) = x (R.pick t)/2)
    (hxr : x (R.right t) = x (R.pick t)/2)
    (hyl : y (R.left t) = y (R.pick t)/2)
    (hyr : y (R.right t) = y (R.pick t)/2)
    (r : ℝ)
    (hx : x (R.pick t) = R.peak t*r)
    (hy : y (R.pick t) = R.peak t*(1-r)) :
    4*(weightAt R x y a b t-weightAt R x y a b (t+1)) =
      XilonLog.fourLoss (a*P (core R t) x) (b*P (core R t) y)
        (a*b*P0 (core R t) x y) (a*b*E (core R t) x y) (R.peak t) r := by
  let s := core R t
  have hs : R.active t = insert (R.pick t) s := (insert_erase (R.selected t)).symm
  have ho : R.pick t ∉ s := notMem_erase _ _
  have hn : R.right t ∉ s := fun h => R.freshRight t (mem_of_mem_erase h)
  have hn' : R.left t ∉ insert (R.right t) s := by
    simp only [mem_insert,not_or]
    exact ⟨R.distinct t,fun h => R.freshLeft t (mem_of_mem_erase h)⟩
  have hs' : R.active (t+1) = insert (R.left t) (insert (R.right t) s) := R.step t
  unfold weightAt W
  rw [hs,hs',E_insert ho,E_insert hn',E_insert hn]
  simp only [P,P0,prod_insert ho,prod_insert hn,prod_insert hn',rho,
    hxl,hxr,hyl,hyr,hx,hy,XilonLog.fourLoss]
  change _ = _
  ring

theorem E_bound (s : Finset ι) (x y : ι → ℝ) (M : ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ M) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hr : ∀ i ∈ s, 0 ≤ rho x y i) :
    E s x y ≤ M*(∑ i ∈ s, y i) := by
  unfold E
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hh : P0 (s.erase i) x y ≤ 1 := by
    unfold P0
    exact prod_le_one (fun j hj => hr j (mem_of_mem_erase hj)) (fun j hj => by
      unfold rho
      have hhx := (hx j (mem_of_mem_erase hj)).1
      have hhy := hy j (mem_of_mem_erase hj)
      linarith)
  calc
    _ ≤ x i*y i*1 := mul_le_mul_of_nonneg_left hh (mul_nonneg (hx i hi).1 (hy i hi))
    _ ≤ M*y i := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (hx i hi).2 (hy i hi)

theorem actual_weight_limit (x y : ι → ℝ) (a b : ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxy : ∀ i, x i+y i = R.mass i)
    (hxs : ∀ t, (∑ i ∈ R.active t, x i) = a)
    (hys : ∀ t, (∑ i ∈ R.active t, y i) = b)
    (hpeak : ∀ t, R.peak t ≤ 3/4) :
    Tendsto (weightAt R x y a b) atTop
      (𝓝 ((1-a*Real.exp (-a))*(1-b*Real.exp (-b)))) := by
  have hr t i (hi : i ∈ R.active t) : 0 ≤ rho x y i := by
    have hh := (R.maximal t i hi).trans (hpeak t)
    unfold rho
    linarith only [hh,hxy i]
  have hEr : ∀ t, E (R.active t) x y ≤ R.peak t*b := by
    intro t
    rw [← hys t]
    exact E_bound _ _ _ _ (fun i hi => ⟨hx i,by
      linarith only [hy i,hxy i,(show R.mass i ≤ R.peak t from R.maximal t i hi)]⟩) (fun i _ => hy i) (hr t)
  have hEl t : 0 ≤ E (R.active t) x y := E_nonneg _ _ _ (fun i _ => hx i) (fun i _ => hy i) (hr t)
  have hE : Tendsto (fun t => E (R.active t) x y) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using R.peak_limit.mul_const b) hEl hEr
  have hErr : Tendsto (fun t => a*b*E (R.active t) x y) atTop (𝓝 0) := by
    simpa using hE.const_mul (a*b)
  have HH := R.weight_limit x y a b (fun t => a*b*E (R.active t) x y)
    hx hy hxy hxs hys hErr
  convert HH using 1
  funext t
  unfold weightAt W P P0 rho
  have he : (∏ i ∈ R.active t, (1-x i-y i)) = ∏ i ∈ R.active t, (1-(x i+y i)) := by
    apply prod_congr rfl
    intro i _
    ring
  rw [he]
  ring

/-- Any lower bound on the quadratic is now a lower bound on the
    actual finite-stage reduced-weight difference, with E included. -/
theorem actual_split_bound (x y : ι → ℝ) (a b : ℝ) (t : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx₀ : ∀ i, 0 ≤ x i) (hy₀ : ∀ i, 0 ≤ y i)
    (hxy : ∀ i, x i+y i = R.mass i)
    (hpeak : R.peak t < 1)
    (hxl : x (R.left t) = x (R.pick t)/2)
    (hxr : x (R.right t) = x (R.pick t)/2)
    (hyl : y (R.left t) = y (R.pick t)/2)
    (hyr : y (R.right t) = y (R.pick t)/2)
    {r v : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : x (R.pick t) = R.peak t*r)
    (hy : y (R.pick t) = R.peak t*(1-r))
    (hQ : v ≤ XILONAI.SplitAlgebra.q (a*P (core R t) x) (b*P (core R t) y)
      (P0 (core R t) x y / (P (core R t) x*P (core R t) y)) r) :
    (R.peak t)^2*(v/4) ≤ weightAt R x y a b t-weightAt R x y a b (t+1) := by
  let s := core R t
  let X := a*P s x
  let Y := b*P s y
  let z := a*b*P0 s x y
  let e := a*b*E s x y
  let n := P0 s x y / (P s x*P s y)
  have hc i (hi : i ∈ s) : R.mass i ≤ R.peak t := R.maximal t i (mem_of_mem_erase hi)
  have hρ i (hi : i ∈ s) : 0 ≤ rho x y i := by
    unfold rho
    linarith only [hpeak,hxy i,hc i hi]
  have hP0 : 0 ≤ P0 s x y := prod_nonneg hρ
  have hPx : 0 < P s x := by
    unfold P
    exact prod_pos fun i hi => by linarith only [hpeak,hxy i,hy₀ i,hc i hi]
  have hPy : 0 < P s y := by
    unfold P
    exact prod_pos fun i hi => by linarith only [hpeak,hxy i,hx₀ i,hc i hi]
  have hz : 0 ≤ z := mul_nonneg (mul_nonneg ha hb) hP0
  have hcover : z+e ≤ X*Y := by
    calc
      _ = (a*b)*(P0 s x y+E s x y) := by dsimp [z,e]; ring
      _ ≤ (a*b)*(P s x*P s y) := mul_le_mul_of_nonneg_left
        (first_two_le_product s x y (fun i _ => hx₀ i) (fun i _ => hy₀ i) hρ) (mul_nonneg ha hb)
      _ = _ := by dsimp [X,Y]; ring
  have hn : n*X*Y = z := by
    dsimp [n,X,Y,z]
    field_simp [hPx.ne',hPy.ne']
  have hh := XilonLog.split_loss X Y z e (R.peak t) r n (R.peak_nonneg t)
    hr hr' hz hcover hn.le
  have he := actual_split_identity R x y a b t hxl hxr hyl hyr r hx hy
  change _ = XilonLog.fourLoss X Y z e (R.peak t) r at he
  have hq := mul_le_mul_of_nonneg_left hQ (sq_nonneg (R.peak t))
  change (R.peak t)^2*v ≤ (R.peak t)^2*XILONAI.SplitAlgebra.q X Y n r at hq
  linarith only [hh,he,hq]

#print axioms first_two_le_product
#print axioms actual_split_identity
#print axioms actual_weight_limit
#print axioms actual_split_bound
end XilonLocal
