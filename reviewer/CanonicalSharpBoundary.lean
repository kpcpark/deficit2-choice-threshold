import CanonicalGraphCriterion
namespace XILONAI.DeficitFocus
open Finset BipartiteChoice XILONAI.Transversals
set_option autoImplicit false

theorem graphCardinalities_mono (s m n : ℕ) (hmn : m≤n)
    (hm : m∈graphCardinalities s) : n∈graphCardinalities s := by
  obtain ⟨α,d,F,R,hF,hR,hN⟩ := hm
  letI := d
  let R' : Fin n → Finset α := fun j =>
    if h : j.val<m then R ⟨j.val,h⟩ else F ⟨0,by omega⟩
  have hU : IsUniform s R' := by
    intro j
    unfold R'
    split
    · exact hR _
    · exact hF _
  have E (j : Fin m) : R' (Fin.castLE hmn j)=R j := by
    simp [R',j.isLt]
  refine ⟨α,d,F,R',hF,hU,?_⟩
  rintro ⟨l,q,hl,hq,hdis⟩
  apply hN
  refine ⟨l,fun j => q (Fin.castLE hmn j),hl,?_,?_⟩
  · intro j
    rw [←E j]
    exact hq _
  · intro i j
    exact hdis i _

theorem canonical_sharp_boundary (s n : ℕ) (hs : 6≤s) :
    n∈graphCardinalities s ↔ XILONAI.Energy.canonical s≤n := by
  have H := graph_optimality_8_1 s hs
  exact ⟨fun h => H.2 h,fun h => graphCardinalities_mono s _ n h H.1⟩

theorem canonical_six (n : ℕ) : n∈graphCardinalities 6 ↔ 21038≤n :=
  canonical_sharp_boundary 6 n (by decide)

theorem canonical_seven (n : ℕ) : n∈graphCardinalities 7 ↔ 363671≤n :=
  canonical_sharp_boundary 7 n (by decide)

#print axioms canonical_sharp_boundary
end XILONAI.DeficitFocus
