import GeometryInventory

namespace XILONAI.LowCollision
open Finset XilonOverlap

variable {ι : Type*} [DecidableEq ι]

theorem P0_union_disjoint (I J : Finset ι) (h : Disjoint I J) (x y g : ι → ℝ) :
    P0 (I ∪ J) x y g = P0 I x y g * P0 J x y g := by
  unfold P0
  exact Finset.prod_union h

theorem E_union_disjoint (I J : Finset ι) (h : Disjoint I J) (x y g : ι → ℝ) :
    E (I ∪ J) x y g = E I x y g * P0 J x y g + P0 I x y g * E J x y g := by
  induction I using Finset.induction_on with
  | empty => simp [E,P0]
  | @insert i I hi ih =>
    have hI : Disjoint I J := h.mono_left (subset_insert i I)
    have hJ : i ∉ J := fun hmem => (Finset.disjoint_left.mp h (mem_insert_self _ _)) hmem
    have hu : i ∉ I ∪ J := by simp [hi,hJ]
    rw [Finset.insert_union, E_insert hu, E_insert hi, P0_union_disjoint I J hI,
      ih hI]
    have hp : P0 (insert i I) x y g = rho x y g i*P0 I x y g := by simp [P0,prod_insert hi]
    rw [hp]
    ring

private theorem E_const (I : Finset ι) (x y g : ι → ℝ) (a b : ℝ)
    (ha : ∀ i ∈ I, rho x y g i = a) (hb : ∀ i ∈ I, pair x y g i = b) :
    E I x y g = (I.card:ℝ)*b*a^(I.card-1) := by
  unfold E
  have H (i : ι) (hi : i ∈ I) : pair x y g i * P0 (I.erase i) x y g = b*a^(I.card-1) := by
    rw [hb i hi, P0]
    have Hp : (∏ j ∈ I.erase i, rho x y g j) = ∏ _j ∈ I.erase i, a :=
      prod_congr rfl fun j hj => ha j (mem_of_mem_erase hj)
    rw [Hp, prod_const, card_erase_of_mem hi]
  rw [sum_congr rfl H, sum_const, nsmul_eq_mul, mul_assoc]

theorem regular_factor (I : Finset ι) (u v : ι → ℕ) (s : ℝ) :
    let Q := I.filter fun i => (u i,v i) = (1,1)
    let R := I.filter fun i => (u i,v i) ≠ (1,1)
    let x := fun i => (u i:ℝ)/s
    let y := fun i => (v i:ℝ)/s
    let g : ι → ℝ := fun _ => 0
    let q := 1-2/s
    P0 I x y g = P0 R x y g*q^Q.card ∧
    E I x y g = E R x y g*q^Q.card +
      P0 R x y g*(Q.card:ℝ)*(1/s)^2*q^(Q.card-1) := by
  intro Q R x y g q
  have huw : R ∪ Q = I := by
    ext i
    simp only [mem_union,R,Q,mem_filter]
    tauto
  have hdis : Disjoint R Q := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hQ (i : ι) (hi : i ∈ Q) : u i = 1 ∧ v i = 1 := Prod.mk.inj (mem_filter.mp hi).2
  have hr (i : ι) (hi : i ∈ Q) : rho x y g i = q := by
    obtain ⟨hu,hv⟩ := hQ i hi
    simp [rho,x,y,g,q,hu,hv]
    ring
  have hp (i : ι) (hi : i ∈ Q) : pair x y g i = (1/s)^2 := by
    obtain ⟨hu,hv⟩ := hQ i hi
    simp [pair,x,y,g,hu,hv,pow_two]
  have HP : P0 Q x y g = q^Q.card := by
    unfold P0
    rw [prod_congr rfl hr,prod_const]
  have HE := E_const Q x y g q ((1/s)^2) hr hp
  rw [←huw, P0_union_disjoint R Q hdis, E_union_disjoint R Q hdis, HP, HE]
  exact ⟨rfl, by ring⟩

#print axioms regular_factor
end XILONAI.LowCollision
