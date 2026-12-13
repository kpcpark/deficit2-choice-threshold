import PrefixSound

namespace XILONAI.FiniteTypeC
open XilonOverlap

/-- Exact Eq. (18), in terms of normalized block moments on an incidence list. -/
noncomputable def weightsOfMoments (s j : ℕ) (l : List Row) : ℝ :=
  let S : ℝ := s
  let a := (U l:ℝ)/S
  let b := (V l:ℝ)/S
  let μ := (j:ℝ)/S
  1-a*(PA s l:ℝ)/S^l.length-b*(PD s l:ℝ)/S^l.length +
    C a b μ*(N s l:ℝ)/S^l.length + (E s l:ℝ)/S^(l.length+1)

theorem score_eq_scaled_weight (s j : ℕ) (l : List Row) (hs : 0<s) :
    (scaledScore s j l:ℝ) = (s:ℝ)^(l.length+2)*weightsOfMoments s j l := by
  have hn : (s:ℝ)≠0 := by positivity
  unfold scaledScore weightsOfMoments exterior C
  push_cast
  simp only [pow_add,pow_one]
  field_simp [pow_ne_zero _ hn]


theorem score_above_implies_weight_above (s j : ℕ) (l : List Row) (hs : 0<s)
    (Q : ℤ) (h : Q<scaledScore s j l) :
    (Q:ℝ)/(s:ℝ)^(l.length+2)<weightsOfMoments s j l := by
  have H : (Q:ℝ)<(scaledScore s j l:ℝ) := by exact_mod_cast h
  rw [score_eq_scaled_weight s j l hs,mul_comm] at H
  exact (div_lt_iff₀ (by positivity)).2 H

#print axioms score_eq_scaled_weight
end XILONAI.FiniteTypeC
