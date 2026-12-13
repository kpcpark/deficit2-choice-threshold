import CanonicalGraphC
import FiniteTAll
import FiniteSAllMono
namespace XILONAI.DeficitFocus
open Finset BipartiteChoice XILONAI.WeightedExtension XILONAI.Transversals XILONAI.LeeBridge
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

theorem connected_base {r s : ℕ} {κ : Type} [Fintype κ] (A : Fin r → Finset α)
    (G : κ → Finset α) (hs : 6≤s)
    (hn : r+Fintype.card κ=s+2) (hr : 1≤r) (hu : IsUniform s A)
    (hconn : (intersectionGraph A).Connected) (hd : deficit A=2)
    (hg : ∀ i,(G i).card=s) (hG : Pairwise fun i j => Disjoint (G i) (G j))
    (hsep : Disjoint (palette A) (palette G))
    (C : Finset (Finset α)) (hc : ∀ R∈C,R.card=s)
    (hh : ∀ T,MinHit (Sum.elim A G) T → ∃ R∈C,R⊆T) :
    (XILONAI.Energy.canonical s:ℝ)≤(C.card:ℝ) := by
  by_cases h5 : r≤5
  · have hD (T : Finset α) (H : Hits A T) : r≤T.card+2 := by
      have K := tau_le_of_hits_all ((hits_eq_inter_nonempty A T).1 H)
      unfold deficit at hd
      omega
    exact (XILONAI.FiniteS.type_S_certified_with_isolated A G s hs hr h5 hsep hu hg hG hD C hc hh).le
  have H : ¬ HasMatching (intersectionGraph A) 3 := by
    intro hm
    have := matching_le_deficit (isUniform_allNonempty (by omega) hu) hm
    omega
  rcases connected_nu_le_two_trichotomy _ hconn H with hc'|ht|h5'
  · exact type_C_from_graph A G hs (by omega) hn hu hg hG hsep hc' C hc hh
  · exact (XILONAI.FiniteT.type_T_certified_with_isolated A G hs (by omega) hn.le
      hu hconn hd.le ht hsep hG hg C hc hh).le
  · contradiction

/-- All finite covering instances on s+2 uniform lists with
admissibility expressed as tau ≥ s. -/
theorem canonical_global_lower (s : ℕ) (hs : 6≤s) (F : Fin (s+2) → Finset α)
    (hU : IsUniform s F) (hTau : s≤tau F)
    (C : Finset (Finset α)) (hc : ∀ R∈C,R.card=s)
    (hh : ∀ T,MinHit F T → ∃ R∈C,R⊆T) :
    (XILONAI.Energy.canonical s:ℝ)≤(C.card:ℝ) := by
  let G : Fin 0 → Finset α := fun i => i.elim0
  have hd : deficit F≤2 := by unfold deficit; omega
  apply focus_on_connected s hs (fun A G hn hr hu hconn hd hg hG hsep =>
    connected_base A G hs hn hr hu hconn hd hg hG hsep) F G (by simp) (by omega) hU hd
    (by intro i; exact i.elim0) (by intro i; exact i.elim0)
    (by
      have E : palette G=∅ := by simp [palette]
      simp [E]) C hc
  intro T H
  exact hh T ((minHit_congr_at _ _ (by intro U; rw [hits_sum_at]; exact
    ⟨And.left,fun Q => ⟨Q,fun i => i.elim0⟩⟩) T).1 H)

#print axioms canonical_global_lower
end XILONAI.DeficitFocus
