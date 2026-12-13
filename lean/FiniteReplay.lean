import ScanUnordered
import Check6
import Check7
import Check8

namespace XILONAI.FiniteTypeC

theorem finite_six_to_eight (s j : ℕ) (l : List Row)
    (hs : s=6 ∨ s=7 ∨ s=8) (hn : l.length=s) (hr : ∀ x∈l,x.Valid s)
    (hU : U l≤s) (hV : V l≤s) (hJ : j≤s-max (U l) (V l)) :
    limit s < scaledScore s j l ∨ exceptions s j (sortRows (orient l))=true := by
  refine finite_certificate s j l (by omega) (by omega) hn hr hU hV hJ ?_
  rcases hs with rfl | rfl | rfl
  · exact check6
  · exact check7
  · exact check8

theorem finite_six_to_eight_mass (s j : ℕ) (l : List Row)
    (hs : s=6 ∨ s=7 ∨ s=8) (hn : l.length=s) (hr : ∀ x∈l,x.Valid s)
    (hU : U l≤s) (hV : V l≤s) (hJ : j≤s-max (U l) (V l)) :
    (XilonGrid.normalizedCanonical s:ℝ) < weightsOfMoments s j l ∨
      exceptions s j (sortRows (orient l))=true := by
  rcases finite_six_to_eight s j l hs hn hr hU hV hJ with h | h
  · left
    have H := score_above_implies_weight_above s j l (by omega) _ h
    have hs0 : (s:ℝ)≠0 := by exact_mod_cast (show s≠0 by omega)
    have hp : (s:ℝ)^s ≠ 0 := pow_ne_zero _ hs0
    have K : (limit s:ℝ)/(s:ℝ)^(l.length+2)= (XilonGrid.normalizedCanonical s:ℝ) := by
      rw [hn,pow_add]
      unfold limit XilonGrid.normalizedCanonical
      push_cast
      field_simp [hp,hs0]
    rwa [K] at H
  · exact Or.inr h

#print axioms finite_six_to_eight_mass
end XILONAI.FiniteTypeC
