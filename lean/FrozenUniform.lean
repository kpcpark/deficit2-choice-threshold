import ModerateCover

namespace XILONAI.PositiveSource
open XilonGrid XilonEnvelope

theorem frozen_margin_all (s : ℕ) (hs : 18≤s) :
    (normalizedCanonical s:ℝ)-(1-Real.exp (-1))^2 <
      Real.exp (-1)*(1-Real.exp (-1))*(53/100)^2/4 := by
  have H : (normalizedCanonical s:ℝ)-(1-Real.exp (-1))^2 < (target .children:ℝ) := by
    by_cases h : s≤22
    · let i : Fin 5 := ⟨s-18,by omega⟩
      have hh := finite_gap i
      rw [show 18+i.val=s by dsimp [i]; omega] at hh
      exact hh.trans_le (by exact_mod_cast children_uniform (finiteBand i))
    · exact (canonical_gap_strict s (by omega)).trans_le
        (by exact_mod_cast children_uniform .s23plus)
  have hc : (target .children:ℝ) < (93:ℝ)/400*(53/100)^2/4 := by
    have hh : target .children < (93:ℚ)/400*(53/100)^2/4 := by decide +kernel
    have HR := (Rat.cast_lt (K := ℝ)).2 hh
    push_cast at HR
    exact HR
  have h := mul_le_mul_of_nonneg_right XilonExp.inverse_e_product.le
    (by norm_num : (0:ℝ)≤(53/100)^2/4)
  have h' : (93:ℝ)/400*(53/100)^2/4 ≤ Real.exp (-1)*(1-Real.exp (-1))*(53/100)^2/4 := by
    linarith only [h]
  exact H.trans (hc.trans_le h')

/-- All sizes covered by the analytic routing, including 18–22. This result
bounds the limiting product; it does not yet construct the frozen phase. -/
theorem frozen_product_excludes_all (s : ℕ) (hs : 18≤s) (a b z w : ℝ)
    (hz₀ : 0≤z) (hz₁ : z≤1) (hw₀ : 0≤w) (hw₁ : w≤1) (hm : (53:ℝ)/100≤z+w) :
    (normalizedCanonical s:ℝ) <
      (1-a*((1-z)*Real.exp (-a+z)))*(1-b*((1-w)*Real.exp (-b+w))) := by
  have h₁ := frozen_margin_all s hs
  have h₂ := frozen_product a b z w hz₀ hz₁ hw₀ hw₁
  have he : 0≤Real.exp (-1)*(1-Real.exp (-1)) := by
    linarith only [XilonExp.inverse_e_product.le]
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤53/100) hm 2) he
  linarith only [h₁,h₂,h₃]

#print axioms frozen_product_excludes_all
end XILONAI.PositiveSource
