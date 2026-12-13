import CanonicalSharpBoundary
namespace XILONAI.DeficitFocus
open Finset BipartiteChoice
set_option autoImplicit false

theorem canonical_eq_published_U2 (s : ℕ) (hs : 2≤s) :
    XILONAI.Energy.canonical s = U2 s := by
  have H := two_mul_pred_pow_le s hs
  unfold XILONAI.Energy.canonical U2 N2
  omega

/-- Conjecture 8.1 using exactly the public companion's definitions
of the graph choice threshold and the canonical covering number. -/
theorem published_conjecture_8_1 (s : ℕ) (hs : 6≤s) :
    BipartiteChoice.choiceThreshold 2 s = BipartiteChoice.U2 s := by
  classical
  apply le_antisymm (choiceThreshold_two_le_U2 s (by omega))
  let S : Set ℕ := {n : ℕ | 1≤n ∧ ¬ IsChoosableBipartite (s+2) n s}
  have hS : S.Nonempty :=
    ⟨s^s,Nat.one_le_pow _ _ (by omega),ert_nonchoosable 2 s (by omega)⟩
  have hN := (Nat.sInf_mem hS).2
  have H : choiceThreshold 2 s∈graphCardinalities s := by
    by_contra no
    apply hN
    intro F R hf hr
    by_contra bad
    exact no ⟨ℕ,inferInstance,F,R,hf,hr,bad⟩
  rw [←canonical_eq_published_U2 s (by omega)]
  exact (canonical_sharp_boundary s (choiceThreshold 2 s) hs).1 H

#print axioms published_conjecture_8_1
end XILONAI.DeficitFocus
