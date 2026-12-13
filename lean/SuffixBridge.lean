import SuffixSearch
import FiniteCover

namespace XILONAI.FiniteTypeC
open Finset XILONAI.LowCollision XILONAI.Transversals
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

theorem suffix_cover_certificate (s j : ℕ) (l : List Row) (h₆ : 6≤s) (h₁₇ : s≤17)
    (cert : checkSuffix s=true)
    (hn : l.length=s) (hr : ∀ x∈l,x.Valid s)
    (hU : U l≤s) (hV : V l≤s) (hJ : j≤s-max (U l) (V l)) :
    (XilonGrid.normalizedCanonical s:ℝ) < weightsOfMoments s j l ∨
      exceptions s j (sortRows (orient l))=true := by
  rcases suffix_certificate s j l h₆ h₁₇ hn hr hU hV hJ cert with h | h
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

theorem type_C_suffix_cover (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 6≤m+2) (hm' : m+2≤17) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T)
    (cert : checkSuffix (m+2)=true) :
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  classical
  have H := type_C_cover_reduction B A D m (by omega) hn bd bs ha hd cover hcard hcover
    (fun j l => suffix_cover_certificate (m+2) j l hm hm' cert)
  rcases H with h | ⟨hAD,h | h⟩
  · exact h.le
  · exact special_from_profile B A D m (by omega) hn bs bd hAD h cover hcard hcover
  · exact special_from_profile B D A m (by omega) hn bs bd hAD.symm h cover hcard
      ((cover_swap_centers B A D cover).mp hcover)

#print axioms type_C_suffix_cover
end XILONAI.FiniteTypeC
