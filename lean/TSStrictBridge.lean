import PairVerified
namespace XILONAI.TSBridge
open XilonGrid XILONAI.PositiveSource
set_option autoImplicit false

def leeS : ℚ := 52742254384411/120000000000000
def leeTRational : ℚ := (11/16)*(1-36787944118/10^11)

theorem ratio_large_lt (s : ℕ) (hs : 18≤s) :
    (normalizedCanonical s:ℝ) < 433/1000 := by
  have B := children_target_all s hs
  have y0 : (0:ℝ)≤1-Real.exp (-1) := by
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
  have C := pow_le_pow_left₀ y0 (sub_le_sub_left XilonExp.inverse_e_bounds.1.le (1:ℝ)) 2
  have c : (target .children:ℝ)+(1-(36787944117:ℝ)/10^11)^2<433/1000 := by
    norm_num [target,required]
  linarith only [B,C,c]

theorem rational_finite_T (s : ℕ) (hs : 9≤s) (hb : s≤17) :
    normalizedCanonical s<leeTRational := by
  let i : Fin 9 := ⟨s-9,by omega⟩
  have H : ∀ i : Fin 9, normalizedCanonical (9+i.val)<leeTRational := by decide +kernel
  have J := H i
  have E : 9+i.val=s := by dsimp [i]; omega
  rwa [E] at J

theorem rational_eight_S : normalizedCanonical 8<leeS := by decide +kernel

theorem strict_T_comparison (s : ℕ) (hs : 9≤s) :
    (normalizedCanonical s:ℝ)<(11/16)*(1-Real.exp (-1)) := by
  have lower : (leeTRational:ℝ)≤(11/16)*(1-Real.exp (-1)) := by
    unfold leeTRational
    push_cast
    have H := XilonExp.inverse_e_bounds.2.le
    linarith only [H]
  by_cases h : s≤17
  · exact ((Rat.cast_lt (K:=ℝ)).2 (rational_finite_T s hs h)).trans_le lower
  · have H := ratio_large_lt s (by omega)
    exact H.trans_le ((by norm_num [leeTRational] : (433:ℝ)/1000≤(leeTRational:ℝ)).trans lower)

theorem strict_S_comparison (s : ℕ) (hs : 8≤s) :
    (normalizedCanonical s:ℝ)<(leeS:ℝ) := by
  have H := (Rat.cast_lt (K:=ℝ)).2 rational_eight_S
  by_cases hc : s=8
  · rwa [hc]
  · have K := strict_T_comparison s (by omega)
    have U : (11/16)*(1-Real.exp (-1))<(leeS:ℝ) := by
      have ex := XilonExp.inverse_e_bounds.1
      have J : (11/16)*(1-(36787944117:ℝ)/10^11) < (leeS:ℝ) := by norm_num [leeS]
      linarith only [ex,J]
    exact K.trans U

/-- Arithmetic transfer of the exact published SOS residual.
The residual identity and its lower bound are inputs, not assumed as axioms. -/
theorem residual_margin (w residual sos : ℝ)
    (hIdentity : residual=(2*10^14)*(120*(w-2/5))-3*sos)
    (hResidual : 948450876882200≤residual)
    (hSOS : 0≤sos) : (leeS:ℝ)≤w := by
  have eq : (leeS:ℝ)=(52742254384411:ℝ)/120000000000000 := by norm_num [leeS]
  rw [eq]
  norm_num at hIdentity
  linarith only [hIdentity,hResidual,hSOS]

/-- The arithmetic comparison needed by the covering reduction once
the geometric lower bound is supplied for the chosen family type. -/
theorem cover_strict_from_weight (s : ℕ) (W lower : ℝ) (N : ℕ)
    (hs : 0<s) (hWeight : lower≤W)
    (hStrict : (normalizedCanonical s:ℝ)<lower)
    (hCover : W*(s:ℝ)^s≤(N:ℝ)) :
    (XILONAI.Energy.canonical s:ℝ)<(N:ℝ) := by
  have sp : 0<(s:ℝ)^s := pow_pos (by positivity) _
  have K := (mul_lt_mul_of_pos_right (hStrict.trans_le hWeight) sp).trans_le hCover
  have L := XILONAI.FiniteTypeC.normalized_limit s 0 hs
  simp only [Nat.add_zero,pow_zero,one_mul] at L
  rwa [L] at K

#print axioms strict_T_comparison
#print axioms strict_S_comparison
#print axioms residual_margin
#print axioms cover_strict_from_weight
end XILONAI.TSBridge
