import Reduced

/-! The exact algebraic weight from equation (18) of Allagan et al.,
    https://arxiv.org/html/2612.00371v1 . The combinatorial identification
    of this weight is not imported as a theorem. -/
namespace XilonOverlap
open Finset
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

noncomputable def rho (x y g : ι → ℝ) (i : ι) := 1-x i-y i+g i
noncomputable def pair (x y g : ι → ℝ) (i : ι) := (x i-g i)*(y i-g i)
noncomputable def P0 (I : Finset ι) (x y g : ι → ℝ) := ∏ i ∈ I, rho x y g i
noncomputable def E (I : Finset ι) (x y g : ι → ℝ) :=
  ∑ i ∈ I, pair x y g i*P0 (I.erase i) x y g

noncomputable def tail (I : Finset ι) (x y g : ι → ℝ) (C : ℝ) :=
  C*P0 I x y g+E I x y g

noncomputable def C (a b μ : ℝ) := a*b+μ*(a+b-1)+μ^2
noncomputable def weight (I : Finset ι) (x y g : ι → ℝ) (a b μ : ℝ) :=
  1-a*XilonLocal.P I x-b*XilonLocal.P I y+tail I x y g (C a b μ)

theorem E_insert {I : Finset ι} {i : ι} (hi : i ∉ I) (x y g : ι → ℝ) :
    E (insert i I) x y g = pair x y g i*P0 I x y g+rho x y g i*E I x y g := by
  unfold E
  rw [sum_insert hi, erase_insert hi, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hji : j ≠ i := ne_of_mem_of_not_mem hj hi
  have hie : i ∉ I.erase j := fun h => hi (mem_of_mem_erase h)
  rw [erase_insert_of_ne hji.symm, P0, prod_insert hie, ← P0]
  ring

theorem tail_insert {I : Finset ι} {i : ι} (hi : i ∉ I)
    (x y g : ι → ℝ) (c : ℝ) :
    tail (insert i I) x y g c =
        rho x y g i*tail I x y g c+pair x y g i*P0 I x y g := by
  unfold tail
  rw [E_insert hi, P0, prod_insert hi, ← P0]
  ring

theorem P0_nonneg (I : Finset ι) (x y g : ι → ℝ)
    (hr : ∀ i ∈ I, 0 ≤ rho x y g i) : 0 ≤ P0 I x y g := prod_nonneg hr

theorem E_nonneg (I : Finset ι) (x y g : ι → ℝ)
    (hr : ∀ i ∈ I, 0 ≤ rho x y g i) (hp : ∀ i ∈ I, 0 ≤ pair x y g i) :
    0 ≤ E I x y g :=
  sum_nonneg fun i hi => mul_nonneg (hp i hi)
    (P0_nonneg _ _ _ _ fun j hj => hr j (mem_of_mem_erase hj))

/-- The exact flow difference for a single change of common incidence.
    R and V are the two omitted-block terms P₀' and E'. -/
theorem one_overlap_delta (u v g δ c R V : ℝ) :
    ((1-u-v+g+δ)*(c*R+V)+(u-g-δ)*(v-g-δ)*R) -
    ((1-u-v+g)*(c*R+V)+(u-g)*(v-g)*R) =
    δ*((c-u-v+2*g+δ)*R+V) := by ring

/-- All internal overlaps can be added simultaneously without decreasing
    the weight if every nonzero overlap pays for the excess over c. -/
theorem internal_mono_zero (I : Finset ι) (x y g : ι → ℝ) (c : ℝ)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hy : ∀ i ∈ I, 0 ≤ y i)
    (hm : ∀ i ∈ I, x i+y i ≤ 1) (hg : ∀ i ∈ I, 0 ≤ g i)
    (hgx : ∀ i ∈ I, g i ≤ x i) (hgy : ∀ i ∈ I, g i ≤ y i)
    (hc : ∀ i ∈ I, g i=0 ∨ x i+y i ≤ c+g i) :
    tail I x y (fun _ => 0) c ≤ tail I x y g c := by
  induction I using Finset.induction_on with
  | empty => simp [tail,E,P0]
  | @insert i I hi ih =>
    have hxs j hj := hx j (mem_insert_of_mem hj)
    have hys j hj := hy j (mem_insert_of_mem hj)
    have hms j hj := hm j (mem_insert_of_mem hj)
    have hgs j hj := hg j (mem_insert_of_mem hj)
    have hgxs j hj := hgx j (mem_insert_of_mem hj)
    have hgys j hj := hgy j (mem_insert_of_mem hj)
    have hcs j hj := hc j (mem_insert_of_mem hj)
    have hi0 := mem_insert_self i I
    have hh := ih hxs hys hms hgs hgxs hgys hcs
    let zg : ι → ℝ := fun _ => 0
    have hp : P0 I x y zg ≤ P0 I x y g := by
      unfold P0
      apply prod_le_prod
      · intro j hj
        dsimp [rho,zg]
        linarith only [hms j hj]
      · intro j hj
        dsimp [rho,zg]
        linarith only [hgs j hj]
    have hP : 0 ≤ P0 I x y g := by
      apply P0_nonneg
      intro j hj
      unfold rho
      linarith only [hms j hj,hgs j hj]
    have hE : 0 ≤ E I x y g := by
      apply E_nonneg
      · intro j hj
        unfold rho
        linarith only [hms j hj,hgs j hj]
      · intro j hj
        exact mul_nonneg (sub_nonneg.mpr (hgxs j hj)) (sub_nonneg.mpr (hgys j hj))
    rw [tail_insert hi,tail_insert hi]
    have hρ : 0 ≤ 1-x i-y i := by linarith only [hm i hi0]
    have hxy : 0 ≤ x i*y i := mul_nonneg (hx i hi0) (hy i hi0)
    calc
      _ ≤ (1-x i-y i)*tail I x y g c+x i*y i*P0 I x y g := by
        change rho x y zg i * tail I x y zg c + pair x y zg i * P0 I x y zg ≤ _
        have hr : rho x y zg i = 1-x i-y i := by simp [rho,zg]
        have hpair : pair x y zg i = x i*y i := by simp [pair,zg]
        rw [hr,hpair]
        exact add_le_add (mul_le_mul_of_nonneg_left hh hρ)
          (mul_le_mul_of_nonneg_left hp hxy)
      _ ≤ _ := by
        unfold rho pair tail
        rcases hc i hi0 with h | h
        · simp [h]
        · have hd : 0 ≤ c-x i-y i+g i := by linarith only [h]
          have he : 0 ≤ g i*((c-x i-y i+g i)*P0 I x y g+E I x y g) :=
            mul_nonneg (hg i hi0) (add_nonneg (mul_nonneg hd hP) hE)
          nlinarith only [he]

theorem weight_mono_zero (I : Finset ι) (x y g : ι → ℝ) {a b μ : ℝ}
    (hμ : 0 ≤ μ) (hab : 1 ≤ a+b)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hy : ∀ i ∈ I, 0 ≤ y i)
    (hm : ∀ i ∈ I, x i+y i ≤ 1) (hg : ∀ i ∈ I, 0 ≤ g i)
    (hgx : ∀ i ∈ I, g i ≤ x i) (hgy : ∀ i ∈ I, g i ≤ y i)
    (hc : ∀ i ∈ I, g i=0 ∨ x i+y i ≤ a*b+g i) :
    weight I x y (fun _ => 0) a b 0 ≤ weight I x y g a b μ := by
  have H := internal_mono_zero I x y g (a*b) hx hy hm hg hgx hgy hc
  have hP : 0 ≤ P0 I x y g := by
    apply P0_nonneg
    intro i hi
    unfold rho
    linarith only [hm i hi,hg i hi]
  have hc' : a*b ≤ C a b μ := by
    unfold C
    linarith only [mul_nonneg hμ (sub_nonneg.mpr hab),sq_nonneg μ]
  have HM := mul_le_mul_of_nonneg_right hc' hP
  unfold weight
  have H0 : C a b 0 = a*b := by simp [C]
  rw [H0]
  unfold tail at H ⊢
  linarith only [H,HM]

/-- The exact zero-overlap weight dominates the reduced model.
    The E term has coefficient 1 in (18), but a*b in the reduced weight. -/
theorem reduced_le_weight_zero (I : Finset ι) (x y : ι → ℝ) (a b : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hx : ∀ i ∈ I, 0 ≤ x i) (hy : ∀ i ∈ I, 0 ≤ y i)
    (hm : ∀ i ∈ I, x i+y i ≤ 1) :
    XilonLocal.W I x y a b ≤ weight I x y (fun _ => 0) a b 0 := by
  have hP (J : Finset ι) : P0 J x y (fun _ => 0) = XilonLocal.P0 J x y := by
    simp [P0,XilonLocal.P0,rho,XilonLocal.rho]
  have hE : E I x y (fun _ => 0) = XilonLocal.E I x y := by
    unfold E XilonLocal.E
    simp [pair,hP]
  have hEn : 0 ≤ XilonLocal.E I x y := XilonLocal.E_nonneg I x y hx hy
    (fun i hi => by unfold XilonLocal.rho; linarith only [hm i hi])
  have hab : a*b ≤ 1 := mul_le_one₀ ha' hb hb'
  have H := mul_le_mul_of_nonneg_right hab hEn
  simp only [weight,tail,C,zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,hP,hE,XilonLocal.W]
  nlinarith only [H]

#print axioms one_overlap_delta
#print axioms internal_mono_zero
#print axioms weight_mono_zero
#print axioms reduced_le_weight_zero
end XilonOverlap
