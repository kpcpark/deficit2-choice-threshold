import CanonicalEnvelope
import GreedyPhase

namespace XilonEnvelope
open Finset
open XilonGrid XilonIntegrated
open XILONAI.Energy (restReq)

theorem canonical_gap_strict (s : ℕ) (hs : 23 ≤ s) :
    (normalizedCanonical s : ℝ)-(1-Real.exp (-1))^2 < (target .s23plus : ℝ) :=
  (uniform_canonical s hs).trans_lt larger_reduction

theorem canonical_lt_half (s : ℕ) (hs : 23 ≤ s) :
    (normalizedCanonical s : ℝ) < 1/2 := by
  have H := uniform_canonical s hs
  have hp : (0 : ℝ) ≤ 1-Real.exp (-1) := by
    exact sub_nonneg.mpr (by simpa using Real.exp_le_exp_of_le (by norm_num : (-1:ℝ) ≤ 0))
  have HH := pow_le_pow_left₀ hp
    (sub_le_sub_left XilonExp.inverse_e_bounds.1.le (1:ℝ)) 2
  have hnum : (restReq : ℝ)+(1-(36787944117:ℝ)/10^11)^2 < 1/2 := by
    have hh : restReq+(1-(36787944117:ℚ)/10^11)^2 < 1/2 := by decide +kernel
    have hR := (Rat.cast_lt (K := ℝ)).2 hh
    push_cast at hR
    exact hR
  linarith only [H,HH,hnum]

/-- Consequences of the source's deficit bound for any large candidate.
    The combinatorial deduction of hdeficit is an explicit hypothesis. -/
theorem center_thresholds (s : ℕ) (hs : 23 ≤ s) (a b W : ℝ)
    (ha : a ≤ 1) (hb : b ≤ 1) (hcandidate : W ≤ (normalizedCanonical s : ℝ))
    (hdeficit : (Real.exp (-1)*(1-Real.exp (-1))/2)*((1-a)^2+(1-b)^2) ≤
      W-(1-Real.exp (-1))^2) :
    (16:ℝ)/25 ≤ a ∧ (16:ℝ)/25 ≤ b ∧ (517:ℝ)/1000 < a*b := by
  let T := (1-a)^2+(1-b)^2
  have hT : 0 ≤ T := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have he := XilonExp.inverse_e_product.le
  have hf : (93:ℝ)/800*T ≤ (restReq : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right (show (93:ℝ)/800 ≤
      Real.exp (-1)*(1-Real.exp (-1))/2 by linarith only [he]) hT
    exact hm.trans (hdeficit.trans ((sub_le_sub_right hcandidate _).trans (uniform_canonical s hs)))
  have ht1 : (restReq : ℝ) < (93:ℝ)/800*(9/25)^2 := by
    have hR := (Rat.cast_lt (K := ℝ)).2 (show restReq < (93:ℚ)/800*(9/25)^2 by decide +kernel)
    push_cast at hR
    exact hR
  have ht2 : (restReq : ℝ) < (93:ℝ)/1600*(483/1000)^2 := by
    have hR := (Rat.cast_lt (K := ℝ)).2 (show restReq < (93:ℚ)/1600*(483/1000)^2 by decide +kernel)
    push_cast at hR
    exact hR
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/25)
      (by linarith only [h] : (9:ℝ)/25 ≤ 1-a) 2
    dsimp [T] at hf
    nlinarith only [hf,ht1,hh,sq_nonneg (1-b)]
  · by_contra! h
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/25)
      (by linarith only [h] : (9:ℝ)/25 ≤ 1-b) 2
    dsimp [T] at hf
    nlinarith only [hf,ht1,hh,sq_nonneg (1-a)]
  · by_contra! h
    have hx : (483:ℝ)/1000 ≤ (1-a)+(1-b) := by
      nlinarith only [h,mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 483/1000) hx 2
    dsimp [T] at hf
    nlinarith only [hf,ht2,hh,sq_nonneg ((1-a)-(1-b))]

theorem freeze_margin (s : ℕ) (hs : 23 ≤ s) :
    (normalizedCanonical s : ℝ)-(1-Real.exp (-1))^2 <
      Real.exp (-1)*(1-Real.exp (-1))*(27/50)^2/4 := by
  have hx : (restReq : ℝ) < (93:ℝ)/400*(27/50)^2/4 := by
    have hR := (Rat.cast_lt (K := ℝ)).2 (show restReq < (93:ℚ)/400*(27/50)^2/4 by decide +kernel)
    push_cast at hR
    exact hR
  have H := mul_le_mul_of_nonneg_right XilonExp.inverse_e_product.le
    (by norm_num : (0:ℝ) ≤ (27/50)^2/4)
  have H' : (93:ℝ)/400*(27/50)^2/4 ≤ Real.exp (-1)*(1-Real.exp (-1))*(27/50)^2/4 := by
    linarith only [H]
  exact (uniform_canonical s hs).trans_lt (hx.trans_le H')

variable {ι : Type*} [DecidableEq ι] {R : XilonGreedy.Run ι}

/-- The large-run specialization no longer assumes the uniform envelope. -/
theorem excludes_canonical_large (S : Phase R) (hF : R.Fresh) {start : ℕ}
    (b : Band) (hb : b = .children ∨ b = .s23plus)
    (roots : Fin (groups b) ↪ ι) (hi : ∀ k, roots k ∈ R.active start)
    (m : ℝ) (hm₀ : (lo b : ℝ) ≤ m) (hm₁ : m ≤ 3/4)
    (hmass : ∀ k, R.mass (roots k) = m) (s : ℕ) (hs : 23 ≤ s) :
    (normalizedCanonical s : ℝ) < S.weight 0 :=
  S.excludes_large_of_envelope hF b hb roots hi m hm₀ hm₁ hmass _ (uniform_canonical s hs)

#print axioms canonical_gap_strict
#print axioms canonical_lt_half
#print axioms center_thresholds
#print axioms freeze_margin
#print axioms excludes_canonical_large
end XilonEnvelope
