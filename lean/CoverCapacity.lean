import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Transversals

namespace XILONAI.Transversals
open Finset

variable {ι α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- Every third color is neutral and in a block distinct from the doubled block. -/
theorem double_neutral (B : ι → Finset α) (A D T : Finset α)
    {i : ι} {x y : α} (hx : x ∈ T) (hxi : x ∈ B i)
    (ha : Private T A x) (hd : Private T D y)
    (rest : ∀ z ∈ T, z ≠ x → z ≠ y → ∃ j, Private T (B j) z)
    {z : α} (hz : z ∈ T) (hzx : z ≠ x) (hzy : z ≠ y) :
    z ∉ A ∧ z ∉ D ∧ ∃ j ≠ i, Private T (B j) z := by
  obtain ⟨j,hj⟩ := rest z hz hzx hzy
  refine ⟨fun hzA => hzx (ha.2 z hz hzA), fun hzD => hzy (hd.2 z hz hzD), j, ?_, hj⟩
  intro hji
  subst j
  exact hzx (hj.2 x hx hxi).symm

/-- Deleting one of the two witnesses leaves a transversal with one color per block. -/
theorem double_erase_rep (B : ι → Finset α) (T : Finset α)
    (disj : Pairwise fun i j => Disjoint (B i) (B j))
    (hB : ∀ j, Meet T (B j))
    {i : ι} {x y : α} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y)
    (hxi : x ∈ B i) (hyi : y ∈ B i)
    (rest : ∀ z ∈ T, z ≠ x → z ≠ y → ∃ j, Private T (B j) z) :
    ∀ j, ∃ z ∈ T.erase x, Private (T.erase x) (B j) z := by
  intro j
  by_cases hji : j = i
  · subst j
    refine ⟨y, mem_erase.mpr ⟨hxy.symm,hy⟩, hyi, fun z hz hzi => ?_⟩
    obtain ⟨hzx,hzt⟩ := mem_erase.mp hz
    by_contra hzy
    obtain ⟨k, hpk⟩ := rest z hzt hzx hzy
    by_cases hki : k = i
    · subst k
      exact hzx (hpk.2 x hx hxi).symm
    · exact disjoint_left.mp (disj hki) hpk.1 hzi
  · obtain ⟨z,hz,hzj⟩ := hB j
    have hzx : z ≠ x := fun h => disjoint_left.mp (disj hji) hzj (h.symm ▸ hxi)
    have hzy : z ≠ y := fun h => disjoint_left.mp (disj hji) hzj (h.symm ▸ hyi)
    obtain ⟨k,hk⟩ := rest z hz hzx hzy
    have hkj : k = j := by
      by_contra hne
      exact disjoint_left.mp (disj hne) hk.1 hzj
    subst k
    exact ⟨z, mem_erase.mpr ⟨hzx,hz⟩, hzj, fun a ha hj => hk.2 a (mem_erase.mp ha).2 hj⟩

theorem rep_card [Fintype ι] (B : ι → Finset α) (R : Finset α)
    (disj : Pairwise fun i j => Disjoint (B i) (B j))
    (rep : ∀ i, ∃ x ∈ R, Private R (B i) x)
    (inside : ∀ x ∈ R, ∃ i, x ∈ B i) : R.card = Fintype.card ι := by
  classical
  choose f hf hpf using rep
  have inj : Function.Injective f := by
    intro i j h
    by_contra hne
    exact disjoint_left.mp (disj hne) (hpf i).1 (h.symm ▸ (hpf j).1)
  have he : Finset.univ.image f = R := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact hf i
    · intro hx
      obtain ⟨i,hi⟩ := inside x hx
      exact mem_image.mpr ⟨i,mem_univ i, ((hpf i).2 x hx hi).symm⟩
  rw [← he, card_image_of_injective _ inj, card_univ]

/-- In the doubled case minimal transversals have exactly one extra color. -/
theorem double_card [Fintype ι] (B : ι → Finset α) (A D T : Finset α)
    (disj : Pairwise fun i j => Disjoint (B i) (B j))
    (hB : ∀ j, Meet T (B j)) (double : Double B A D T) :
    T.card = Fintype.card ι + 1 := by
  obtain ⟨i,x,y,hx,hy,hxy,hxi,hyi,_,_,rest⟩ := double
  have hrep := double_erase_rep B T disj hB hx hy hxy hxi hyi rest
  have hin z (hz : z ∈ T.erase x) : ∃ j, z ∈ B j := by
    by_cases hyz : z = y
    · exact ⟨i, hyz.symm ▸ hyi⟩
    obtain ⟨j,hj⟩ := rest z (mem_erase.mp hz).2 (mem_erase.mp hz).1 hyz
    exact ⟨j,hj.1⟩
  have hc := rep_card B (T.erase x) disj hrep hin
  rw [card_erase_of_mem hx] at hc
  have hp := card_pos.mpr ⟨x,hx⟩
  omega

/-- In the regular case every exterior color is the unique witness of one center. -/
theorem exterior_card_le_two (B : ι → Finset α) (A D T : Finset α)
    (reg : Regular B A D T) (ha : Meet T A) (hd : Meet T D)
    [DecidablePred (fun z => ∀ i, z ∉ B i)] :
    (T.filter fun z => ∀ i, z ∉ B i).card ≤ 2 := by
  obtain ⟨a,hta,ha⟩ := ha
  obtain ⟨d,htd,hd⟩ := hd
  have hsub : (T.filter fun z => ∀ i, z ∉ B i) ⊆ {a,d} := by
    intro z hz
    obtain ⟨hzt,hout⟩ := mem_filter.mp hz
    rcases reg.2 z hzt hout with h | h
    · have hza := (h.2 a hta ha).symm
      simp [hza]
    · have hzd := (h.2 d htd hd).symm
      simp [hzd]
  exact (card_le_card hsub).trans (by
    classical
    by_cases h : a = d
    · simp [h]
    · simp [h])

theorem regular_card [Fintype ι] (B : ι → Finset α) (A D T : Finset α)
    (disj : Pairwise fun i j => Disjoint (B i) (B j))
    (reg : Regular B A D T) (ha : Meet T A) (hd : Meet T D) :
    Fintype.card ι ≤ T.card ∧ T.card ≤ Fintype.card ι + 2 := by
  classical
  let out (z : α) : Prop := ∀ i, z ∉ B i
  let inside := T.filter (fun z => ¬ out z)
  have hc : inside.card = Fintype.card ι := by
    apply rep_card B inside disj
    · intro i
      obtain ⟨x,hx,hp⟩ := reg.1 i
      exact ⟨x,mem_filter.mpr ⟨hx,fun h => h i hp.1⟩,hp.1,
        fun z hz hzi => hp.2 z (mem_filter.mp hz).1 hzi⟩
    · intro x hx
      simpa only [out, not_forall, not_not] using (mem_filter.mp hx).2
  have he : (T.filter out).card + inside.card = T.card :=
    card_filter_add_card_filter_not (s := T) out
  have h2 := exterior_card_le_two B A D T reg ha hd
  change (T.filter out).card ≤ 2 at h2
  omega

/-- A set of n colors contained in a doubled target cannot omit its doubled block. -/
theorem cannot_omit_doubled [Fintype ι] (B : ι → Finset α) (R T : Finset α)
    (i : ι) (hR : R.card = Fintype.card ι) (hT : T.card = Fintype.card ι + 1)
    (inc : R ⊆ T) {x y : α} (hx : x ∈ T) (hy : y ∈ T)
    (hxy : x ≠ y) (hxi : x ∈ B i) (hyi : y ∈ B i) : ¬ Disjoint R (B i) := by
  intro miss
  have hxR : x ∉ R := fun h => disjoint_left.mp miss h hxi
  have hyR : y ∉ R := fun h => disjoint_left.mp miss h hyi
  have hsub : R ⊆ T.erase x :=
    fun z hz => mem_erase.mpr ⟨fun he => hxR (he ▸ hz), inc hz⟩
  have hc : (T.erase x).card ≤ R.card := by
    rw [card_erase_of_mem hx, hT, hR]
    omega
  have he := eq_of_subset_of_card_le hsub hc
  exact hyR (he.symm ▸ (mem_erase.mpr ⟨hxy.symm,hy⟩ : y ∈ T.erase x))

/-- A doubled target covering R is reconstructed by one neutral color
    in the omitted block. This gives the combinatorial capacity bound. -/
theorem doubled_extension_card [Fintype ι]
    (B : ι → Finset α) (A D R : Finset α) (targets : Finset (Finset α))
    (disj : Pairwise fun i j => Disjoint (B i) (B j)) (i : ι)
    (miss : Disjoint R (B i)) (hR : R.card = Fintype.card ι)
    (hT : ∀ T ∈ targets, R ⊆ T ∧ (∀ j, Meet T (B j)) ∧
      ∃ (j : ι) (x y : α),
        j ≠ i ∧ x ∈ T ∧ y ∈ T ∧ x ≠ y ∧
        x ∈ B j ∧ y ∈ B j ∧ Private T A x ∧ Private T D y ∧
        ∀ z ∈ T, z ≠ x → z ≠ y → ∃ k, Private T (B k) z) :
    targets.card ≤ ((B i) \ (A ∪ D)).card := by
  classical
  let allowed := (B i) \ (A ∪ D)
  have sub : targets ⊆ allowed.image (fun z => insert z R) := by
    intro T ht
    obtain ⟨inc, hit, j, x,y,hji,hx,hy,hxy,hxj,hyj,ha,hd,rest⟩ := hT T ht
    have hc := double_card B A D T disj hit ⟨j,x,y,hx,hy,hxy,hxj,hyj,ha,hd,rest⟩
    obtain ⟨z,hz,hzi⟩ := hit i
    have hzx : z ≠ x := fun h => disjoint_left.mp (disj hji) (h.symm ▸ hxj) hzi
    have hzy : z ≠ y := fun h => disjoint_left.mp (disj hji) (h.symm ▸ hyj) hzi
    have hzR : z ∉ R := fun h => disjoint_left.mp miss h hzi
    obtain ⟨hnA,hnD,_⟩ := double_neutral B A D T hx hxj ha hd rest hz hzx hzy
    apply mem_image.mpr
    refine ⟨z, mem_sdiff.mpr ⟨hzi, by simp [hnA,hnD]⟩, ?_⟩
    apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hz,inc⟩)
    rw [card_insert_of_notMem hzR, hR, hc]
  exact (card_le_card sub).trans card_image_le

theorem uniform_mass_of_card_le {β : Type*} (S : Finset β) (M : ℕ)
    (hM : 0 < M) (hcard : S.card ≤ M) :
    (∑ _t ∈ S, (1:ℝ)/(M:ℝ)) ≤ 1 := by
  have hp : (0:ℝ)<M := by exact_mod_cast hM
  have h : (S.card:ℝ) ≤ M := by exact_mod_cast hcard
  simpa [nsmul_eq_mul, div_eq_mul_inv] using
    (div_le_iff₀ hp).mpr (show (S.card:ℝ) ≤ 1*(M:ℝ) by simpa using h)

/-- A right list missing block i receives at most unit mass from
    its doubled completions with any common denominator M large enough. -/
theorem doubled_mass_capacity [Fintype ι]
    (B : ι → Finset α) (A D R : Finset α) (targets : Finset (Finset α))
    (disj : Pairwise fun i j => Disjoint (B i) (B j)) (i : ι)
    (miss : Disjoint R (B i)) (hR : R.card = Fintype.card ι)
    (hT : ∀ T ∈ targets, R ⊆ T ∧ (∀ j, Meet T (B j)) ∧ Double B A D T)
    (M : ℕ) (hM : 0 < M) (hmax : ((B i) \ (A ∪ D)).card ≤ M) :
    (∑ _t ∈ targets, (1:ℝ)/(M:ℝ)) ≤ 1 := by
  apply uniform_mass_of_card_le targets M hM
  apply le_trans _ hmax
  apply doubled_extension_card B A D R targets disj i miss hR
  intro T ht
  obtain ⟨inc,hit,hd⟩ := hT T ht
  have hc := double_card B A D T disj hit hd
  obtain ⟨j,x,y,hx,hy,hxy,hxj,hyj,ha,hd,rest⟩ := hd
  refine ⟨inc,hit,j,x,y,?_,hx,hy,hxy,hxj,hyj,ha,hd,rest⟩
  rintro rfl
  exact cannot_omit_doubled B R T j hR hc inc hx hy hxy hxj hyj miss

#print axioms double_neutral
#print axioms double_card
#print axioms exterior_card_le_two
#print axioms regular_card
#print axioms cannot_omit_doubled
#print axioms doubled_extension_card
#print axioms uniform_mass_of_card_le
#print axioms doubled_mass_capacity
end XILONAI.Transversals
