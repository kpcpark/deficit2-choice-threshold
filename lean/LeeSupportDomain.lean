import LeeWeightAlignment
namespace XILONAI.LeeBridge
open Finset XILONAI.Transversals XILONAI.WeightedExtension
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

noncomputable def supportMass {r : ℕ} (s : ℕ) (F : Fin r → Finset α)
    (Q : Finset (Fin r)) : ℝ := ((supportClass F Q).card:ℝ)/s

theorem positive_mass_has_color {r s : ℕ} (F : Fin r → Finset α) (Q : Finset (Fin r))
    (h : 0<supportMass s F Q) : ∃ x∈palette F,colorSupport F x=Q := by
  by_contra! H
  have E : supportClass F Q=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact H x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  simp [supportMass,E] at h

theorem inPr_of_uniform_core {r s : ℕ} (F : Fin r → Finset α)
    (hs : 0<s) (hu : ∀ i,(F i).card=s)
    (hdef : ∀ T : Finset α, Hits F T → r≤T.card+2) :
    BipartiteChoice.InPr r (supportMass s F) := by
  classical
  have hdef' (T : Finset α) (h : Hits F T) : Fintype.card (Fin r)≤T.card+2 := by
    simpa using hdef T h
  have nonempty (i : Fin r) : (F i).Nonempty := by
    apply card_pos.mp
    rwa [hu]
  have allowed (x : α) (hx : x∈palette F) : colorSupport F x∈BipartiteChoice.suppS r := by
    unfold BipartiteChoice.suppS
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (subset_univ _),?_,support_arity_le_three F nonempty hdef' x⟩
    obtain ⟨i,hi⟩ := (mem_palette F).mp hx
    exact card_pos.mpr ⟨i,(mem_colorSupport F x i).mpr hi⟩
  refine ⟨fun Q hQ => by unfold supportMass; positivity, ?_, ?_⟩
  · intro i
    have H := normalized_row_support F i s hs (hu i)
    rw [←H]
    unfold supportMass
    symm
    apply sum_subset
    · intro Q hQ
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hQ
      exact mem_filter.mpr ⟨allowed x ((mem_palette F).2 ⟨i,hx⟩),(mem_colorSupport F x i).2 hx⟩
    · intro Q hQ hout
      have E : supportClass F Q=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hE := (mem_filter.mp hx).2
        have hi : i∈colorSupport F x := by rw [hE]; exact (mem_filter.mp hQ).2
        exact hout (mem_image.mpr ⟨x,(mem_colorSupport F x i).1 hi,hE⟩)
      simp [E]
  · intro P hP hcov
    have H (Q : P) : ∃ x∈palette F,colorSupport F x=Q.val :=
      positive_mass_has_color F Q.val (hP Q.val Q.property).2
    choose f hfp hf using H
    let T : Finset α := univ.image f
    have hT : Hits F T := by
      intro i
      obtain ⟨Q,hQ,hQi⟩ := mem_biUnion.mp (hcov (mem_univ i))
      let q : P := ⟨Q,hQ⟩
      refine ⟨f q,mem_image.mpr ⟨q,mem_univ _,rfl⟩,(mem_colorSupport F _ i).1 ?_⟩
      rwa [hf q]
    have K := hdef T hT
    have L : T.card≤P.card := by
      simpa only [T,card_univ,Fintype.card_coe] using
        (card_image_le (s:= (univ : Finset P)) (f:=f))
    omega

#print axioms inPr_of_uniform_core
end XILONAI.LeeBridge
