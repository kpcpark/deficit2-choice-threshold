import Grid
import ExpScaled

namespace XilonGrid
open XILONAI.Energy (finiteReq pLo restReq canonical)

def finiteBand (i : Fin 5) : Band :=
  if i.val = 0 then .s18 else if i.val = 1 then .s19
  else if i.val = 2 then .s20 else if i.val = 3 then .s21 else .s22

def normalizedCanonical (s : ℕ) : ℚ := (canonical s : ℚ) / (s^s : ℕ)

theorem finite_target : ∀ i : Fin 5, finiteReq (18+i.val) < target (finiteBand i) := by
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem finite_gap (i : Fin 5) :
    (normalizedCanonical (18+i.val) : ℝ) - (1-Real.exp (-1))^2 <
      (target (finiteBand i) : ℝ) := by
  have he := XilonExp.inverse_e_bounds.2
  have hlo : (0 : ℝ) ≤ (pLo : ℝ) := by exact_mod_cast (show (0:ℚ) ≤ pLo from by decide +kernel)
  have hp : (pLo : ℝ) ≤ 1-Real.exp (-1) := by
    have hh : (pLo : ℝ) = 1-(36787944118:ℝ)/10^11 := by norm_num [pLo,XILONAI.Energy.yUp]
    rw [hh]
    linarith only [he]
  have hs := pow_le_pow_left₀ hlo hp 2
  have h : (finiteReq (18+i.val) : ℝ) < (target (finiteBand i) : ℝ) := by
    exact_mod_cast finite_target i
  have hcast : (finiteReq (18+i.val) : ℝ) =
    (normalizedCanonical (18+i.val) : ℝ)-(pLo : ℝ)^2 := by
    change ((normalizedCanonical (18+i.val)-pLo^2 : ℚ) : ℝ) = _
    norm_cast
  rw [hcast] at h
  linarith only [h,hs]

theorem children_uniform (b : Band) : target b ≤ target .children := by
  cases b <;> decide +kernel

theorem larger_reduction :
    (restReq : ℝ) < (target .s23plus : ℝ) := by
  exact_mod_cast XILONAI.Energy.upper_s23plus

#print axioms finite_gap
#print axioms children_uniform
#print axioms larger_reduction
end XilonGrid
