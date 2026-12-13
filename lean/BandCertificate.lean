import Grid
import IntervalSound

namespace XilonIntegrated
open XilonGrid XilonLocal

def VerifiedBand (b : Band) : Prop :=
  ∀ (i : Fin 32) (j : Fin 9),
    intervalChecks (point b i.val/(2:ℚ)^j.val) (point b (i.val+1)/(2:ℚ)^j.val) (term b i j)

instance (b : Band) : Decidable (VerifiedBand b) := by
  unfold VerifiedBand
  infer_instance

theorem verify_children : VerifiedBand .children := by native_decide
theorem verify_s18 : VerifiedBand .s18 := by native_decide
theorem verify_s19 : VerifiedBand .s19 := by native_decide
theorem verify_s20 : VerifiedBand .s20 := by native_decide
theorem verify_s21 : VerifiedBand .s21 := by native_decide
theorem verify_s22 : VerifiedBand .s22 := by native_decide
theorem verify_s23plus : VerifiedBand .s23plus := by native_decide

theorem verified_band (b : Band) : VerifiedBand b := by
  cases b
  · exact verify_children
  · exact verify_s18
  · exact verify_s19
  · exact verify_s20
  · exact verify_s21
  · exact verify_s22
  · exact verify_s23plus

#print axioms verified_band
end XilonIntegrated
