import CanonicalGlobalLower
import CanonicalGlobalUpper
namespace XILONAI.DeficitFocus
open Finset BipartiteChoice XILONAI.Transversals
set_option autoImplicit false

/-- Attainable sizes in the finite covering formulation of t₂(s).
The colour type is arbitrary; each individual list is a Finset. -/
def coverCardinalities (s : ℕ) : Set ℕ :=
  {n | ∃ (α : Type) (d : DecidableEq α),
    letI := d
    ∃ (F : Fin (s+2) → Finset α) (C : Finset (Finset α)),
      IsUniform s F ∧ s≤tau F ∧ C.card=n ∧
      (∀ R∈C,R.card=s) ∧ (∀ T,MinHit F T → ∃ R∈C,R⊆T)}

theorem canonical_optimality_8_1 (s : ℕ) (hs : 6≤s) :
    IsLeast (coverCardinalities s) (XILONAI.Energy.canonical s) := by
  constructor
  · obtain ⟨F,C,hU,ht,hcard,hC,hcov⟩ := canonical_global_upper s hs
    exact ⟨Fin s × Fin s,inferInstance,F,C,hU,ht,hcard,hC,hcov⟩
  · intro n hn
    obtain ⟨α,d,F,C,hU,hT,hN,hc,hcov⟩ := hn
    letI := d
    subst n
    exact_mod_cast canonical_global_lower s hs F hU hT C hc hcov

#print axioms canonical_optimality_8_1
end XILONAI.DeficitFocus
