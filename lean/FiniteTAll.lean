import FiniteTGraph
namespace XILONAI.FiniteT
open Finset BipartiteChoice XILONAI.LeeBridge XILONAI.WeightedExtension XILONAI.Transversals
set_option autoImplicit false
variable {κ α : Type*} [Fintype κ] [DecidableEq α]

theorem type_T_certified_with_isolated {r s : ℕ} (F : Fin r → Finset α)
    (G : κ → Finset α) (hs : 6≤s) (hr : 5≤r) (hsize : r+Fintype.card κ≤s+2)
    (hU : IsUniform s F) (hconn : (intersectionGraph F).Connected)
    (hdef : deficit F≤2) (hT : IsTypeT (intersectionGraph F))
    (hD : Disjoint (palette F) (palette G))
    (hG : Pairwise fun i j => Disjoint (G i) (G j)) (gs : ∀ i,(G i).card=s)
    (C : Finset (Finset α)) (hc : ∀ R∈C,R.card=s)
    (hcover : ∀ T,MinHit (Sum.elim F G) T → ∃ R∈C,R⊆T) :
    (XILONAI.Energy.canonical s:ℝ)<(C.card:ℝ) := by
  let Z := Sum.elim F G
  have hr' : r≤s+2 := by omega
  have HC := weighted_completion Z s (by omega)
    (by rintro (i|i); exact (hU i).le; exact (gs i).le) C hc hcover
  have W := weight_isolated_extension F G hD s (by omega) hG gs
  change combinatorialWeight s Z = combinatorialWeight s F at W
  rw [W] at HC
  by_cases h9 : 9≤s
  · have H := typeT_weight_ge_lee_sharp (by omega) hr F hU hconn hdef hT
    rw [←weight_eq_lee] at H
    exact XILONAI.TSBridge.cover_strict_from_weight s _ _ _ (by omega) H
      (XILONAI.TSBridge.strict_T_comparison s h9) HC
  · exact (finite_type_T_graph_weight F (by omega) hr hr' hU hconn hdef hT).trans_le HC

#print axioms type_T_certified_with_isolated
end XILONAI.FiniteT
