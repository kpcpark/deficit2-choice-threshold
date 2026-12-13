import RegularAugment
import WeightedExtension

namespace XILONAI.Transversals
open Finset XILONAI.WeightedExtension
variable {ι α : Type*} [DecidableEq α] [Fintype ι]

def center (A D : Finset α) : Bool → Finset α
  | false => A
  | true => D

noncomputable def residualLists (B : ι → Finset α) (R A D : Finset α) :
    {b : Bool // Disjoint R (center A D b)} → Finset α :=
  fun i => exteriorPalette B (center A D i.1)

theorem augment_residual_iff (B : ι → Finset α) (R A D Z : Finset α)
    (hinside : ∀ z ∈ R, ¬Outside B z) :
    ValidAugmentation B R A D Z ↔ MinHit (residualLists B R A D) Z := by
  classical
  constructor
  · rintro ⟨hout,hA,hD,hP⟩
    apply (private_iff _ _).mpr
    refine ⟨?_,?_⟩
    · intro i
      have hh : Meet (R∪Z) (center A D i.1) := by cases i.1 <;> assumption
      obtain ⟨z,hz,hc⟩ := hh
      have hz' : z∈Z := (mem_union.mp hz).resolve_left (fun h => (disjoint_left.mp i.2) h hc)
      exact ⟨z,hz',(mem_exteriorPalette B _ z).mpr ⟨hc,hout z hz'⟩⟩
    · intro z hz
      have P (b : Bool) (hp : Private (R∪Z) (center A D b) z) :
          ∃ i, Private Z (residualLists B R A D i) z := by
        have hmiss : Disjoint R (center A D b) := by
          apply disjoint_left.mpr
          intro w hw hc
          have he := hp.2 w (mem_union_left _ hw) hc
          subst w
          exact hinside z hw (hout z hz)
        exact ⟨⟨b,hmiss⟩,(mem_exteriorPalette B _ z).mpr ⟨hp.1,hout z hz⟩,
          fun w hw he => hp.2 w (mem_union_right _ hw) ((mem_exteriorPalette B _ w).mp he).1⟩
      rcases hP z hz with h | h
      · exact P false h
      · exact P true h
  · intro hm
    have H (b : Bool) : Meet (R∪Z) (center A D b) := by
      by_cases h : Disjoint R (center A D b)
      · obtain ⟨z,hz,hc⟩ := hm.1 ⟨b,h⟩
        exact ⟨z,mem_union_right _ hz,((mem_exteriorPalette B _ z).mp hc).1⟩
      · obtain ⟨z,hz,hc⟩ := (meet_iff_not_disjoint _ _).mpr h
        exact ⟨z,mem_union_left _ hz,hc⟩
    have privateR z (hz : z∈Z) := ((private_iff _ _).mp hm).2 z hz
    have hout z (hz : z∈Z) : Outside B z := by
      obtain ⟨i,hi⟩ := privateR z hz
      exact ((mem_exteriorPalette B _ z).mp hi.1).2
    refine ⟨hout,H false,H true,fun z hz => ?_⟩
    obtain ⟨i,hp⟩ := privateR z hz
    have h' : Private (R∪Z) (center A D i.1) z := by
      refine ⟨((mem_exteriorPalette B _ z).mp hp.1).1,fun v hv hvi => ?_⟩
      rcases mem_union.mp hv with hv | hv
      · exact (disjoint_left.mp i.2 hv hvi).elim
      · exact hp.2 v hv ((mem_exteriorPalette B _ v).mpr ⟨hvi,hout v hv⟩)
    cases hval : i.1
    · exact .inl (by simpa [hval,center] using h')
    · exact .inr (by simpa [hval,center] using h')

#print axioms augment_residual_iff
end XILONAI.Transversals
