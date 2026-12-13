import LeeSupportDomain
namespace XILONAI.LeeBridge
open Finset XILONAI.Transversals XILONAI.WeightedExtension
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

def positiveSupports {r : ℕ} (F : Fin r → Finset α) : Finset (Finset (Fin r)) :=
  (palette F).image (colorSupport F)

theorem support_hits_iff_cover {r : ℕ} (F : Fin r → Finset α) (Q : Finset (Finset (Fin r)))
    (hQ : Q⊆positiveSupports F) :
    Hits (supportFamily F) Q ↔ BipartiteChoice.Covers Q univ := by
  constructor
  · intro H i _
    obtain ⟨S,hS,hi⟩ := H i
    exact mem_biUnion.mpr ⟨S,hS,(mem_supportFamily F i S).1 hi |>.1⟩
  · intro H i
    obtain ⟨S,hS,hi⟩ := mem_biUnion.mp (H (mem_univ i))
    exact ⟨S,hS,(mem_supportFamily F i S).2 ⟨hi,hQ hS⟩⟩

theorem minHit_support_subset {r : ℕ} (F : Fin r → Finset α) (Q : Finset (Finset (Fin r)))
    (hQ : MinHit (supportFamily F) Q) : Q⊆positiveSupports F := by
  intro S hS
  obtain ⟨i,hi⟩ := (private_iff _ _).mp hQ |>.2 S hS
  exact (mem_supportFamily F i S).1 hi.1 |>.2

theorem support_minimal_iff {r : ℕ} (F : Fin r → Finset α) (Q : Finset (Finset (Fin r))) :
    Q∈minimalUniverse (supportFamily F) ↔
      Q∈BipartiteChoice.minimalCovers (positiveSupports F) univ := by
  rw [mem_minimalUniverse,BipartiteChoice.minimalCovers,mem_filter,mem_powerset]
  constructor
  · intro h
    have H := minHit_support_subset F Q h
    have J := (minHit_iff_no_proper _ _).mp h
    refine ⟨H,(support_hits_iff_cover F Q H).1 J.1,?_⟩
    intro P hP hc
    have hn := mem_ssubsets.mp hP
    exact J.2 P hn ((support_hits_iff_cover F P (hn.subset.trans H)).2 hc)
  · rintro ⟨H,hcov,hmin⟩
    apply (minHit_iff_no_proper _ _).mpr
    refine ⟨(support_hits_iff_cover F Q H).2 hcov,?_⟩
    intro P hp hhit
    exact hmin P (mem_ssubsets.mpr hp) ((support_hits_iff_cover F P (hp.subset.trans H)).1 hhit)

theorem lee_psi_eq_weight {r s : ℕ} (F : Fin r → Finset α) (allowed : Finset (Finset (Fin r)))
    (hA : positiveSupports F⊆allowed) :
    BipartiteChoice.Psi allowed univ (supportMass s F)=combinatorialWeight s F := by
  classical
  rw [weight_support_polynomial]
  have E : minimalUniverse (supportFamily F)=BipartiteChoice.minimalCovers (positiveSupports F) univ :=
    Finset.ext (support_minimal_iff F)
  rw [E]
  have Eprod (Q : Finset (Finset (Fin r))) :
      (∏ q : Q, ((supportClass F q.val).card:ℝ)/s) = ∏ q∈Q,supportMass s F q := by
    exact prod_coe_sort Q (supportMass s F)
  simp_rw [Eprod]
  unfold BipartiteChoice.Psi
  symm
  apply sum_subset
  · intro P h
    rw [BipartiteChoice.minimalCovers,mem_filter,mem_powerset] at *
    exact ⟨h.1.trans hA,h.2⟩
  · intro P h notmem
    have hp : ¬P⊆positiveSupports F := by
      intro hh
      simp only [BipartiteChoice.minimalCovers,mem_filter,mem_powerset] at h notmem
      exact notmem ⟨hh,h.2⟩
    rw [Finset.subset_iff] at hp
    push_neg at hp
    obtain ⟨Q,hQ,hout⟩ := hp
    apply prod_eq_zero hQ
    have E0 : supportClass F Q=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hout (mem_image.mpr ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    simp [supportMass,E0]

theorem support_positive_sub_suppS {r s : ℕ} (F : Fin r → Finset α) (hs : 0<s)
    (hu : ∀ i,(F i).card=s) (hdef : ∀ T : Finset α, Hits F T → r≤T.card+2) :
    positiveSupports F⊆BipartiteChoice.suppS r := by
  have hdef' (T : Finset α) (h : Hits F T) : Fintype.card (Fin r)≤T.card+2 := by
    simpa using hdef T h
  have nonempty (i : Fin r) : (F i).Nonempty := by
    apply card_pos.mp
    rwa [hu]
  intro Q hQ
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hQ
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr (subset_univ _),?_,support_arity_le_three F nonempty hdef' x⟩
  obtain ⟨i,hi⟩ := (mem_palette F).1 hx
  exact card_pos.mpr ⟨i,(mem_colorSupport F x i).2 hi⟩

/-- S transfer after the numerical inequality on Lee's compact domain.
The external numerical theorem is explicitly supplied as a premise. -/
theorem core_weight_from_lee_domain {r s : ℕ} (F : Fin r → Finset α) (hs : 0<s)
    (hu : ∀ i,(F i).card=s) (hdef : ∀ T : Finset α, Hits F T → r≤T.card+2)
    (hbound : ∀ x : Finset (Fin r) → ℝ, BipartiteChoice.InPr r x →
      (XILONAI.TSBridge.leeS:ℝ)≤BipartiteChoice.Psi (BipartiteChoice.suppS r) univ x) :
    (XILONAI.TSBridge.leeS:ℝ)≤combinatorialWeight s F := by
  rw [←lee_psi_eq_weight F (BipartiteChoice.suppS r) (support_positive_sub_suppS F hs hu hdef)]
  exact hbound _ (inPr_of_uniform_core F hs hu hdef)

#print axioms lee_psi_eq_weight
#print axioms core_weight_from_lee_domain
end XILONAI.LeeBridge
