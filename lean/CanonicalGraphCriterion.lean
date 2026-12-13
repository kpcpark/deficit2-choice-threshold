import CanonicalThreshold81
import WeightMonotonic
namespace XILONAI.DeficitFocus
open Finset BipartiteChoice XILONAI.WeightedExtension XILONAI.Transversals XILONAI.LeeBridge
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

/-- A proper list coloring of the complete bipartite graph. -/
def ListColourable {r n : ℕ} (F : Fin r → Finset α) (R : Fin n → Finset α) : Prop :=
  ∃ (l : Fin r → α) (q : Fin n → α), (∀ i,l i∈F i) ∧ (∀ j,q j∈R j) ∧ ∀ i j,l i≠q j

theorem graph_criterion {r n : ℕ} (F : Fin r → Finset α) (R : Fin n → Finset α) :
    ¬ ListColourable F R ↔ ∀ T,MinHit F T → ∃ j,R j⊆T := by
  classical
  constructor
  · intro hn T hT
    by_contra H
    push Not at H
    have H' : ∀ j,∃ x∈R j,x∉T := by
      intro j
      have K := H j
      rw [Finset.subset_iff] at K
      push Not at K
      exact K
    choose l hlt hlf using hT.1
    choose q hqr hqt using H'
    exact hn ⟨l,q,hlf,hqr,fun i j e => hqt j (e ▸ hlt i)⟩
  · rintro H ⟨l,q,hl,hq,hD⟩
    let T := univ.image l
    have ht : Hits F T := fun i => ⟨l i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,hl i⟩
    obtain ⟨M,sub,hM⟩ := exists_minHit_subset F T ht
    obtain ⟨j,hj⟩ := H M hM
    obtain ⟨i,_,e⟩ := mem_image.mp (sub (hj (hq j)))
    exact hD i j e

/-- All right–side sizes that admit a noncolorable assignment. -/
def graphCardinalities (s : ℕ) : Set ℕ :=
  {n | ∃ (α : Type) (d : DecidableEq α),
    letI := d
    ∃ (F : Fin (s+2) → Finset α) (R : Fin n → Finset α),
      IsUniform s F ∧ IsUniform s R ∧ ¬ ListColourable F R}

theorem graph_optimality_8_1 (s : ℕ) (hs : 6≤s) :
    IsLeast (graphCardinalities s) (XILONAI.Energy.canonical s) := by
  classical
  constructor
  · obtain ⟨F,C,hU,ht,hcard,hC,hcov⟩ := canonical_global_upper s hs
    let e : ↥C ≃ Fin (XILONAI.Energy.canonical s) :=
      Fintype.equivFinOfCardEq (by simpa using hcard)
    let R : Fin (XILONAI.Energy.canonical s) → Finset (Fin s × Fin s) := fun j => (e.symm j).val
    refine ⟨Fin s × Fin s,inferInstance,F,R,hU,fun j => hC _ (e.symm j).property,?_⟩
    apply (graph_criterion F R).2
    intro T hT
    obtain ⟨Q,hQ,hsub⟩ := hcov T hT
    refine ⟨e ⟨Q,hQ⟩,?_⟩
    change (e.symm (e ⟨Q,hQ⟩)).val⊆T
    rwa [Equiv.symm_apply_apply]
  · intro n hn
    obtain ⟨γ,d,F,R,hF,hR,hN⟩ := hn
    letI := d
    have H := (graph_criterion F R).1 hN
    let C : Finset (Finset γ) := univ.image R
    have hC (Q : Finset γ) (hQ : Q∈C) : Q.card=s := by
      obtain ⟨j,_,rfl⟩ := mem_image.mp hQ
      exact hR j
    have hcov (T : Finset γ) (hT : MinHit F T) : ∃ Q∈C,Q⊆T := by
      obtain ⟨j,hj⟩ := H T hT
      exact ⟨R j,mem_image.mpr ⟨j,mem_univ _,rfl⟩,hj⟩
    have ht : s≤tau F := by
      obtain ⟨T,ht,htc⟩ := exists_min_hittingSet (isUniform_allNonempty (by omega) hF)
      obtain ⟨j,hj⟩ := H T ((minHit_eq_lee F T).2 (mem_minimalHittingSets.mp ht))
      have := card_le_card hj
      rwa [hR j,htc] at this
    have LB := canonical_global_lower s hs F hF ht C hC hcov
    have LC : XILONAI.Energy.canonical s≤C.card := by exact_mod_cast LB
    exact LC.trans (by simpa [C] using (card_image_le (s:=(univ : Finset (Fin n))) (f:=R)))

#print axioms graph_optimality_8_1
end XILONAI.DeficitFocus
