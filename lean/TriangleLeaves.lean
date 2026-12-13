import IsolatedExtension
namespace XILONAI.WeightedExtension
open Finset XILONAI.Transversals
set_option autoImplicit false
variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq α]

def centeredFamily (B : ι → Finset α) (D : κ → Finset α) (A : Finset α) :
    ι ⊕ (κ ⊕ Unit) → Finset α :=
  Sum.elim B (Sum.elim D (fun _ => A))

/-- The center is the only list outside a given leaf that can
supply a private witness for one of its colors. -/
theorem private_leaf_collision (B : ι → Finset α) (D : κ → Finset α)
    (A T : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hBD : Disjoint (palette B) (palette D))
    (hT : MinHit (centeredFamily B D A) T)
    (i : ι) {x y : α} (hx : x∈T) (hy : y∈T) (hxi : x∈B i) (hyi : y∈B i) :
    x=y := by
  by_contra hne
  have P (u v : α) (hu : u∈T) (hv : v∈T) (hui : u∈B i) (hvi : v∈B i)
      (huv : u≠v) : Private T A u := by
    obtain ⟨j,hj⟩ := (private_iff _ _).mp hT |>.2 u hu
    rcases j with j | (j | j)
    · have hJ : j=i := by
        by_contra h
        exact disjoint_left.mp (hB h) hj.1 hui
      subst j
      exact False.elim (huv (hj.2 v hv hvi).symm)
    · exact False.elim (disjoint_left.mp hBD ((mem_palette B).2 ⟨i,hui⟩)
        ((mem_palette D).2 ⟨j,hj.1⟩))
    · exact hj
  have a := P x y hx hy hxi hyi hne
  have b := P y x hy hx hyi hxi (Ne.symm hne)
  exact hne (b.2 x hx a.1)

theorem one_color_each_leaf (B : ι → Finset α) (D : κ → Finset α)
    (A T : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hBD : Disjoint (palette B) (palette D))
    (hT : MinHit (centeredFamily B D A) T) (i : ι) :
    (T∩B i).card=1 := by
  obtain ⟨x,hx,hxi⟩ := hT.1 (.inl i)
  have he : T∩B i={x} := by
    ext y
    simp only [mem_inter,mem_singleton]
    exact ⟨fun ⟨hy,hyi⟩ => private_leaf_collision B D A T hB hBD hT i hy hx hyi hxi,
      fun h => h.symm ▸ ⟨hx,hxi⟩⟩
  rw [he,card_singleton]

theorem miss_leaf_product {δ : Type*} [DecidableEq δ] (I : Finset δ) (z : δ → ℝ)
    (hz : ∀ i∈I,0≤z i ∧ z i≤1) :
    (∏ i∈I,(1-z i)) ≤ Real.exp (-(∑ i∈I,z i)) := by
  rw [←sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_le_prod (fun i hi => sub_nonneg.mpr (hz i hi).2)
  intro i hi
  simpa only [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-z i)

theorem type_T_exponential_lower (w v q z : ℝ)
    (hvw : v≤w) (hq : q≤Real.exp (-z)) :
    w+(v-w)*Real.exp (-z)≤w+(v-w)*q := by
  exact add_le_add_right (mul_le_mul_of_nonpos_left hq (sub_nonpos.mpr hvw)) _

#print axioms one_color_each_leaf
#print axioms type_T_exponential_lower
end XILONAI.WeightedExtension
