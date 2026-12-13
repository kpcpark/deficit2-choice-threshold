import LeeCaseInterfaces
import BipartiteChoice.TypeSBridge
namespace XILONAI.FiniteS
open Finset BipartiteChoice XILONAI.LeeBridge XILONAI.WeightedExtension XILONAI.Transversals
set_option autoImplicit false
variable {κ α : Type*} [Fintype κ] [DecidableEq α]

theorem type_S_large_cover_with_isolated {r : ℕ} (F : Fin r → Finset α) (G : κ → Finset α)
    (s : ℕ) (hs : 8≤s) (hr1 : 1≤r) (hr5 : r≤5)
    (hD : Disjoint (palette F) (palette G))
    (hf : ∀ i,(F i).card=s) (hg : ∀ i,(G i).card=s)
    (hG : Pairwise fun i j => Disjoint (G i) (G j))
    (hdef : ∀ T : Finset α, Hits F T → r≤T.card+2)
    (C : Finset (Finset α)) (hc : ∀ R∈C,R.card=s)
    (hcover : ∀ T,MinHit (Sum.elim F G) T → ∃ R∈C,R⊆T) :
    (XILONAI.Energy.canonical s:ℝ)<(C.card:ℝ) := by
  apply type_S_from_lee_domain F G s hs hD hf hg hG hdef _ C hc hcover
  intro x hx
  have H := Psi_suppSr_ge_residual hr1 hr5 hx
  have eq : (XILONAI.TSBridge.leeS:ℝ)=(52742254384411/120000000000000:ℝ) := by
    norm_num [XILONAI.TSBridge.leeS]
  rw [eq]
  exact H

#print axioms type_S_large_cover_with_isolated
end XILONAI.FiniteS
