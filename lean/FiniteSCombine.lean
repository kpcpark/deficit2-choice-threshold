import FiniteSPadded
import TypeSLargeCertified
import FiniteSFast6
namespace XILONAI.FiniteS
open Finset BipartiteChoice XILONAI.WeightedExtension XILONAI.Transversals
set_option autoImplicit false
variable {κ α : Type*} [Fintype κ] [DecidableEq α]

theorem type_S_from_finite_check {r : ℕ} (F : Fin r → Finset α) (G : κ → Finset α)
    (s : ℕ) (hs : 5≤s) (check : thresholdCheck s=true) (hr1 : 1≤r) (hr5 : r≤5)
    (hD : Disjoint (palette F) (palette G))
    (hf : ∀ i,(F i).card=s) (hg : ∀ i,(G i).card=s)
    (hG : Pairwise fun i j => Disjoint (G i) (G j))
    (hdef : ∀ T : Finset α, Hits F T → r≤T.card+2)
    (C : Finset (Finset α)) (hc : ∀ R∈C,R.card=s)
    (hcover : ∀ T,MinHit (Sum.elim F G) T → ∃ R∈C,R⊆T) :
    (XILONAI.Energy.canonical s:ℝ)<(C.card:ℝ) := by
  have H := finite_S_small_core s hs hr1 hr5 check F hf hdef
  rw [←weight_isolated_extension F G hD s (by omega) hG hg] at H
  exact H.trans_le (weighted_completion (Sum.elim F G) s (by omega)
    (by rintro (i|i); exact (hf i).le; exact (hg i).le) C hc hcover)

theorem type_S_six_or_at_least_eight {r : ℕ} (F : Fin r → Finset α) (G : κ → Finset α)
    (s : ℕ) (hs : s=6 ∨ 8≤s) (hr1 : 1≤r) (hr5 : r≤5)
    (hD : Disjoint (palette F) (palette G))
    (hf : ∀ i,(F i).card=s) (hg : ∀ i,(G i).card=s)
    (hG : Pairwise fun i j => Disjoint (G i) (G j))
    (hdef : ∀ T : Finset α, Hits F T → r≤T.card+2)
    (C : Finset (Finset α)) (hc : ∀ R∈C,R.card=s)
    (hcover : ∀ T,MinHit (Sum.elim F G) T → ∃ R∈C,R⊆T) :
    (XILONAI.Energy.canonical s:ℝ)<(C.card:ℝ) := by
  rcases hs with rfl|hs
  · exact type_S_from_finite_check F G 6 (by omega) finiteS6_numeric hr1 hr5 hD hf hg hG hdef C hc hcover
  · exact type_S_large_cover_with_isolated F G s hs hr1 hr5 hD hf hg hG hdef C hc hcover

#print axioms type_S_six_or_at_least_eight
end XILONAI.FiniteS
