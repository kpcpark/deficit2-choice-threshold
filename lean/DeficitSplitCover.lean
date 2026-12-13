import DeficitSplitGeneral
import LeeWeightAlignment
namespace XILONAI.DeficitOne
open Finset BipartiteChoice XilonGrid XILONAI.WeightedExtension XILONAI.Transversals XILONAI.LeeBridge
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

theorem split_deficit_one_cover {r₁ r₂ s : ℕ} (F : Fin r₁ → Finset α) (G : Fin r₂ → Finset α)
    (hs : 6≤s) (hsize : r₁+r₂≤s+2) (hr₁ : 1≤r₁) (hr₂ : 1≤r₂)
    (hf : IsUniform s F) (hg : IsUniform s G) (df : deficit F=1) (dg : deficit G=1)
    (HD : Disjoint (colorSet F) (colorSet G))
    (C : Finset (Finset α)) (hc : ∀ R∈C,R.card=s)
    (hcover : ∀ T,MinHit (Fin.append F G) T → ∃ R∈C,R⊆T) :
    (XILONAI.Energy.canonical s:ℝ)<(C.card:ℝ) := by
  have H := split_deficit_one_weight F G hs hsize hr₁ hr₂ hf hg df dg
  rw [←hittingWeight_append s F G HD,←weight_eq_lee] at H
  have hU : ∀ i,(Fin.append F G i).card≤s := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simpa using (hf j).le
    · intro j
      simpa using (hg j).le
  have K := weighted_completion (Fin.append F G) s (by omega) hU C hc hcover
  have sp : 0<(s:ℝ)^s := by positivity
  have P := (mul_lt_mul_of_pos_right H sp).trans_le K
  have N := XILONAI.FiniteTypeC.normalized_limit s 0 (by omega)
  simp only [Nat.add_zero,pow_zero,one_mul] at N
  rwa [N] at P

#print axioms split_deficit_one_cover
end XILONAI.DeficitOne
