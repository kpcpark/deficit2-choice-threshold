import DeficitSplitCover
namespace XILONAI.DeficitOne
open Finset BipartiteChoice XilonGrid XILONAI.WeightedExtension XILONAI.Transversals XILONAI.LeeBridge
set_option autoImplicit false
variable {α : Type*} [DecidableEq α]

theorem low_deficit_strict (s : ℕ) (hs : 6≤s) :
    (normalizedCanonical s:ℝ) < pConst := by
  by_cases h : s<9
  · have H : ∀ (i : Fin 9), 6 ≤ i.val → normalizedCanonical i.val < (63/100:ℚ) := by decide +kernel
    have Q := (Rat.cast_lt (K:=ℝ)).2 (H ⟨s,h⟩ hs)
    have E : (63/100:ℝ)≤pConst := by
      unfold pConst
      linarith only [XilonExp.inverse_e_bounds.2]
    norm_num at Q
    exact Q.trans_le E
  · have H := XILONAI.TSBridge.strict_T_comparison s (by omega)
    change (normalizedCanonical s:ℝ) < (11/16:ℝ)*pConst at H
    exact H.trans_le (mul_le_of_le_one_left pConst_pos.le (by norm_num))

theorem low_deficit_cover {r s : ℕ} (F : Fin r → Finset α)
    (hs : 6≤s) (hr : 1≤r) (hf : IsUniform s F) (hd : deficit F≤1)
    (C : Finset (Finset α)) (hc : ∀ R∈C,R.card=s)
    (hcover : ∀ T,MinHit F T → ∃ R∈C,R⊆T) :
    (XILONAI.Energy.canonical s:ℝ)<(C.card:ℝ) := by
  have H := deficit_le_one_weight_ge_p (by omega) hr F hf hd
  rw [←weight_eq_lee] at H
  exact XILONAI.TSBridge.cover_strict_from_weight s _ _ _ (by omega) H
    (low_deficit_strict s hs) (weighted_completion F s (by omega) (fun i => (hf i).le) C hc hcover)

#print axioms low_deficit_cover
end XILONAI.DeficitOne
