import FiniteSScan
namespace XILONAI.FiniteS
open Finset BipartiteChoice XILONAI.FiniteT
set_option autoImplicit false

theorem minimal_cover_card_le {r : ℕ} (S : Finset (Finset (Fin r))) (J : Finset (Fin r))
    (P : Finset (Finset (Fin r))) (hp : P ∈ minimalCovers S J) :
    P.card≤J.card := by
  classical
  rw [←fastCovers_eq,fastCovers,mem_filter] at hp
  have hex (Q : P) : ∃ i : Fin r, i∈J ∧ i∈Q.val ∧ ∀ R∈P, R≠Q.val → i∉R := by
    have H := hp.2.2 Q Q.property
    unfold Covers at H
    rw [Finset.subset_iff] at H
    push_neg at H
    obtain ⟨i,hi,hn⟩ := H
    obtain ⟨R,hR,hm⟩ := mem_biUnion.mp (hp.2.1 hi)
    have E : R=Q.val := by
      by_contra NE
      exact hn (mem_biUnion.mpr ⟨R,mem_erase.mpr ⟨NE,hR⟩,hm⟩)
    refine ⟨i,hi,E ▸ hm,?_⟩
    exact fun R hR hne hRi => hn (mem_biUnion.mpr ⟨R,mem_erase.mpr ⟨hne,hR⟩,hRi⟩)
  choose f hf using hex
  let g : P → J := fun Q => ⟨f Q,(hf Q).1⟩
  have hg : Function.Injective g := by
    intro Q R h
    by_contra ne
    have e : f Q = f R := congrArg Subtype.val h
    exact (hf Q).2.2 R R.property (fun e => ne ((Subtype.ext e).symm)) (e.symm ▸ (hf R).2.1)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg

theorem length_pickUpTo (d : ℕ) (l t : List ℕ) (h : t∈pickUpTo d l) : t.length≤d := by
  induction l generalizing d t with
  | nil => cases d <;> simp_all [pickUpTo]
  | cons k ks ih =>
    cases d with
    | zero => simp_all [pickUpTo]
    | succ d =>
      simp only [pickUpTo,List.mem_append,List.mem_map] at h
      rcases h with h|⟨u,hu,rfl⟩
      · exact ih _ _ h
      · rw [List.length_cons]; exact Nat.succ_le_succ (ih _ _ hu)

theorem term_length_le_five (l : List ℕ) (h : l∈terms) : l.length≤5 :=
  length_pickUpTo 5 allowed l (List.mem_filter.mp h).1


theorem filter_mem_pickUpTo (d : ℕ) (l : List ℕ) (pred : ℕ → Bool)
    (h : (l.filter pred).length≤d) : l.filter pred ∈ pickUpTo d l := by
  induction l generalizing d with
  | nil => cases d <;> simp [pickUpTo]
  | cons k ks ih =>
    cases d with
    | zero =>
      have e : (List.filter pred (k::ks))=[] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
      simp [pickUpTo,e]
    | succ d =>
      simp only [List.filter_cons] at h ⊢
      by_cases hk : pred k
      · simp only [hk,if_true,List.length_cons] at h
        simp only [hk,if_true,pickUpTo,List.mem_append,List.mem_map]
        exact Or.inr ⟨_,ih _ (Nat.le_of_succ_le_succ h),rfl⟩
      · simp only [hk,if_false] at h
        simp only [hk,if_false,pickUpTo,List.mem_append,List.mem_map]
        exact Or.inl (ih _ h)

#print axioms filter_mem_pickUpTo
#print axioms minimal_cover_card_le
#print axioms term_length_le_five
end XILONAI.FiniteS
