import LeeTriangleDomain
import WeightMonotonic
namespace XILONAI.LeeBridge
open Finset XILONAI.Transversals XILONAI.WeightedExtension
set_option autoImplicit false
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

noncomputable def hitRows {κ : Type*} [Fintype κ] (F : κ → Finset α)
    (R : Finset α) : Finset κ := by
  classical
  exact univ.filter (fun i => Meet R (F i))

theorem mem_hitRows {κ : Type*} [Fintype κ] (F : κ → Finset α) (R : Finset α) (i : κ) :
    i∈hitRows F R ↔ Meet R (F i) := by
  classical
  simp [hitRows]

theorem extend_hitRows {κ : Type*} [Fintype κ] (F : κ → Finset α)
    (hF : ∀ i,(F i).Nonempty) (R : Finset α) :
    ∃ T : Finset α, Hits F T ∧ T.card+(hitRows F R).card ≤ Fintype.card κ+R.card := by
  classical
  choose f hf using hF
  let I := univ \ hitRows F R
  let T := R∪I.image f
  refine ⟨T,?_,?_⟩
  · intro i
    by_cases H : Meet R (F i)
    · obtain ⟨x,hx,hi⟩ := H
      exact ⟨x,mem_union_left _ hx,hi⟩
    · have hI : i∈I := mem_sdiff.mpr ⟨mem_univ _,fun hi => H ((mem_hitRows _ _ _).1 hi)⟩
      exact ⟨f i,mem_union_right _ (mem_image_of_mem _ hI),hf i⟩
  · have K : I.card+(hitRows F R).card=Fintype.card κ := by
      simpa only [I,card_univ] using card_sdiff_add_card_eq_card (subset_univ (hitRows F R))
    have L : T.card≤R.card+I.card := (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    omega

theorem deficit_controls_hitRows {κ : Type*} [Fintype κ] (F : κ → Finset α)
    (hF : ∀ i,(F i).Nonempty)
    (hdef : ∀ T : Finset α,Hits F T → Fintype.card κ≤T.card+2) (R : Finset α) :
    (hitRows F R).card≤R.card+2 := by
  obtain ⟨T,hT,H⟩ := extend_hitRows F hF R
  have K := hdef T hT
  omega

/-- A common triangle color, combined with a center/leaf color,
would cover five lists using at most two colors, contradicting deficit two. -/
theorem triangle_has_no_common_color (B : ι → Finset α) (D : Fin 3 → Finset α) (A : Finset α)
    (hF : ∀ i,(centeredFamily B D A i).Nonempty)
    (hdef : ∀ T : Finset α,Hits (centeredFamily B D A) T →
      Fintype.card (ι ⊕ (Fin 3 ⊕ Unit))≤T.card+2)
    (hLeaf : ∃ i,(B i∩A).Nonempty) :
    ∀ x : α,¬(x∈D 0 ∧ x∈D 1 ∧ x∈D 2) := by
  classical
  intro x hx
  obtain ⟨i,y,hy⟩ := hLeaf
  let R : Finset α := {x,y}
  let J : Finset (ι ⊕ (Fin 3 ⊕ Unit)) :=
    {.inl i,.inr (.inl 0),.inr (.inl 1),.inr (.inl 2),.inr (.inr ())}
  have jcard : J.card=5 := by
    have e₀ : (0:Fin 3)≠1 := by decide
    have e₁ : (0:Fin 3)≠2 := by decide
    have e₂ : (1:Fin 3)≠2 := by decide
    simp [J,e₀,e₁,e₂]
  have hJ : J⊆hitRows (centeredFamily B D A) R := by
    intro j hj
    apply (mem_hitRows _ _ _).2
    simp only [J,mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl
    · exact ⟨y,by simp [R],(mem_inter.mp hy).1⟩
    · exact ⟨x,by simp [R],hx.1⟩
    · exact ⟨x,by simp [R],hx.2.1⟩
    · exact ⟨x,by simp [R],hx.2.2⟩
    · exact ⟨y,by simp [R],(mem_inter.mp hy).2⟩
  have H := (card_le_card hJ).trans (deficit_controls_hitRows _ hF hdef R)
  have NR : R.card≤2 := card_insert_le _ _ |>.trans (by simp)
  omega

#print axioms deficit_controls_hitRows
#print axioms triangle_has_no_common_color
end XILONAI.LeeBridge
