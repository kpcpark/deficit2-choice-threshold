import IntervalSearch
namespace XilonOverlap
open Finset XilonGrid XilonDispersed

theorem mass_ge_one_of_gap {a b W τ : ℝ}
    (hhalf : τ<1/2) (hgap : τ < (1-Real.exp (-1))^2+((93:ℝ)/400-1/9)/4)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hW : W≤τ)
    (hzero : sourceC a b ≤ 0 → 1/2 ≤ W)
    (hpos : 0 < sourceC a b →
      (1-a*Real.exp (-a))*(1-b*Real.exp (-b))-
        (a*b-sourceC a b)*Real.exp (-(a+b)) ≤ W) :
    1 ≤ a+b := by
  have hc : 0 < sourceC a b := by
    by_contra! h
    linarith only [hzero h,hW,hhalf]
  by_contra! h
  let u := a+b
  let y := Real.exp (-1)
  let p := 1-y
  have hu : u < 1 := h
  have hcEq : sourceC a b = a*b-(1-u)^2/4 := by
    unfold sourceC u
    rw [max_eq_left (by linarith only [h])]
  rw [hcEq] at hc
  have hu₀ : (1:ℝ)/2 < u := by
    by_contra! h'
    have hU₀ : 0 ≤ u := add_nonneg ha₀ hb₀
    have hh := pow_le_pow_left₀ hU₀ h' 2
    have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2)
      (by linarith only [h'] : (1:ℝ)/2 ≤ 1-u) 2
    dsimp [u] at hh hh' ⊢
    nlinarith only [hc,hh,hh',sq_nonneg (a-b)]
  have hr : 0 ≤ (1-u) := by linarith only [hu]
  have hrat := pow_le_pow_left₀ hr (show 1-u ≤ (2-u)/3 by linarith only [hu₀]) 2
  have hE : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hx : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hu₀])
  have hsub := mul_le_mul_of_nonneg_left hx (show 0 ≤ (1-u)^2/4 by positivity)
  have hD := two_deficit ha₁ hb₁
  have hProd := XilonExp.inverse_e_product
  change (93:ℝ)/400 < y*p at hProd
  have hsum : (2-u)^2/2 ≤ (1-a)^2+(1-b)^2 := by unfold u; nlinarith only [sq_nonneg (a-b)]
  have hsum' := mul_le_mul_of_nonneg_left hsum (show 0 ≤ y*p/2 by linarith only [hProd])
  have hLower := hpos (by rw [hcEq]; exact hc)
  rw [hcEq] at hLower
  change (1-a*Real.exp (-a))*(1-b*Real.exp (-b))-
    (a*b-(a*b-(1-u)^2/4))*Real.exp (-u) ≤ W at hLower
  change p^2+y*p/2*((1-a)^2+(1-b)^2) ≤ _ at hD
  have h1 : 1 ≤ (2-u)^2 := by nlinarith only [hu,sq_nonneg (1-u)]
  have hhH := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (y*p-1/9)/4 by linarith only [hProd])
  have hWin : p^2+(y*p-1/9)/4 ≤ W := by
    nlinarith only [hrat,hsub,hD,hsum',hLower,hhH]
  change τ < p^2+((93:ℝ)/400-1/9)/4 at hgap
  linarith only [hW,hWin,hgap,hProd]

theorem small_band_canonical (s : ℕ) (hs : 12≤s) (ht : s≤17) :
    (normalizedCanonical s:ℝ) < 423/1000 := by
  let i : Fin 6 := ⟨s-12,by omega⟩
  have H : ∀ i : Fin 6, normalizedCanonical (12+i.val)<(423:ℚ)/1000 := by decide +kernel
  have K := H i
  have Eq : 12+i.val=s := by dsimp [i]; omega
  rw [Eq] at K
  have H := (Rat.cast_lt (K := ℝ)).2 K
  push_cast at H
  exact H

theorem small_band_gap (s : ℕ) (hs : 12≤s) (ht : s≤17) :
    (normalizedCanonical s:ℝ) < (1-Real.exp (-1))^2+((93:ℝ)/400-1/9)/4 := by
  have hp : (0:ℝ) ≤ 1-(36787944118:ℝ)/10^11 := by norm_num
  have H := pow_le_pow_left₀ hp (sub_le_sub_left XilonExp.inverse_e_bounds.2.le (1:ℝ)) 2
  have K := small_band_canonical s hs ht
  linarith only [H,K]

theorem relaxed_overlap_bound {ι : Type*} [DecidableEq ι] (I : Finset ι) (x y g : ι → ℝ)
    (a b μ : ℝ) (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1) (hab : 1≤a+b) (hm : 0≤μ)
    (hg : ∀ i∈I,sat x y i≤g i ∧ g i≤x i ∧ g i≤y i) :
    1-a*XilonLocal.P I x-b*XilonLocal.P I y+a*b*tail I x y (sat x y) 1 ≤ weight I x y g a b μ := by
  have hz : ∀ i∈I, 0≤rho x y g i := by
    intro i hi
    have H := (le_max_left (x i+y i-1) 0).trans (hg i hi).1
    unfold rho
    linarith
  have hP := P0_nonneg I x y g hz
  have hE := E_nonneg I x y g hz
    (fun i hi => mul_nonneg (sub_nonneg.mpr (hg i hi).2.1) (sub_nonneg.mpr (hg i hi).2.2))
  have hc : a*b ≤ C a b μ := by
    unfold C
    nlinarith only [sq_nonneg μ,mul_nonneg hm (show 0≤a+b-1 by linarith)]
  have hc1 : a*b≤1 := by simpa using mul_le_mul ha.2 hb.2 hb.1 (by norm_num : (0:ℝ)≤1)
  have H := mul_le_mul_of_nonneg_left (saturated_tail_le I x y g hg) (mul_nonneg ha.1 hb.1)
  have J := mul_le_mul_of_nonneg_right hc hP
  have K := mul_le_mul_of_nonneg_right hc1 hE
  unfold weight tail at *
  simp only [one_mul] at H
  linarith only [H,J,K]

#print axioms mass_ge_one_of_gap
#print axioms small_band_gap
#print axioms relaxed_overlap_bound
end XilonOverlap
