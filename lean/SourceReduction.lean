import SourceDeficit

namespace XilonOverlap
open Finset XilonGrid XilonDispersed

private theorem top_gap (s : ℕ) (hs : 18≤s) :
    (normalizedCanonical s : ℝ)-(1-Real.exp (-1))^2 < (target .children:ℝ) := by
  by_cases hh : s≤22
  · let i : Fin 5 := ⟨s-18,by omega⟩
    have H := finite_gap i
    have he : 18+i.val=s := by dsimp [i]; omega
    rw [he] at H
    exact H.trans_le (by exact_mod_cast children_uniform (finiteBand i))
  · exact (XilonEnvelope.canonical_gap_strict s (by omega)).trans_le
      (by exact_mod_cast children_uniform .s23plus)

private theorem canonical_half (s : ℕ) (hs : 18 ≤ s) :
    (normalizedCanonical s : ℝ) < 1/2 := by
  have H := top_gap s hs
  have hp : (0 : ℝ) ≤ 1-Real.exp (-1) :=
    sub_nonneg.mpr (by simp)
  have HH := pow_le_pow_left₀ hp (sub_le_sub_left XilonExp.inverse_e_bounds.1.le (1:ℝ)) 2
  have hnum : (target .children:ℝ)+(1-(36787944117:ℝ)/10^11)^2 < 1/2 := by
    have hq : target .children+(1-(36787944117:ℚ)/10^11)^2 < 1/2 := by decide +kernel
    have hR := (Rat.cast_lt (K:=ℝ)).2 hq
    push_cast at hR
    exact hR
  linarith only [H,HH,hnum]

noncomputable def sourceC (a b : ℝ) : ℝ := a*b-(max (1-(a+b)) 0)^2/4

/-- Under the two inequalities proved in the source's Theorem 7.7,
    (18)–(21), a sub-threshold candidate must have total centre mass ≥1.
    This theorem does not assume the source inequality as an axiom. -/
theorem source_mass_ge_one {a b W : ℝ} (s : ℕ) (hs : 18≤s)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (hb₀ : 0 ≤ b) (hb₁ : b ≤ 1)
    (hW : W ≤ (normalizedCanonical s : ℝ))
    (hzero : sourceC a b ≤ 0 → 1/2 ≤ W)
    (hpos : 0 < sourceC a b →
      (1-a*Real.exp (-a))*(1-b*Real.exp (-b))-
        (a*b-sourceC a b)*Real.exp (-(a+b)) ≤ W) :
    1 ≤ a+b := by
  have hc : 0 < sourceC a b := by
    by_contra! h
    linarith only [hzero h,hW,canonical_half s hs]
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
  have hcut : (target .children:ℝ) < ((93:ℝ)/400-1/9)/4 := by
    have hq : target .children < ((93:ℚ)/400-1/9)/4 := by decide +kernel
    have he := (Rat.cast_lt (K:=ℝ)).2 hq
    push_cast at he
    exact he
  have H := top_gap s hs
  change (normalizedCanonical s : ℝ)-p^2 < (target .children:ℝ) at H
  linarith only [hW,hWin,H,hcut,hProd]

variable {ι : Type*} [DecidableEq ι]

theorem excludes_dispersed_from_source (I : Finset ι) (u v g : ι → ℕ) (μ : ℝ)
    (d e s : ℕ) (hs : 18 ≤ s)
    (hdu : d+∑ j ∈ I,u j = s) (hev : e+∑ j ∈ I,v j = s)
    (hsmall : s ≤ 22 → ∀ j ∈ I,u j+v j≤cap s)
    (hlarge : 23 ≤ s → ∀ j ∈ I,((u j:ℝ)+(v j:ℝ))/(s:ℝ)≤517/1000)
    (hfour : 4 ≤ energy I u v d e) (hμ : 0 ≤ μ)
    (hgu : ∀ j ∈ I,g j≤u j) (hgv : ∀ j ∈ I,g j≤v j) :
    let a := 1-(d:ℝ)/(s:ℝ)
    let b := 1-(e:ℝ)/(s:ℝ)
    let W := weight I (fun j => (u j:ℝ)/(s:ℝ)) (fun j => (v j:ℝ)/(s:ℝ))
      (fun j => (g j:ℝ)/(s:ℝ)) a b μ
    (sourceC a b ≤ 0 → 1/2 ≤ W) →
    (0 < sourceC a b → (1-a*Real.exp (-a))*(1-b*Real.exp (-b))-
        (a*b-sourceC a b)*Real.exp (-(a+b)) ≤ W) →
    (normalizedCanonical s : ℝ) < W := by
  intro a b W hzero hpos
  by_contra! h
  have hs₀ : (0:ℝ) < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hd : (d:ℝ) ≤ (s:ℝ) := by exact_mod_cast (show d≤s by omega)
  have he : (e:ℝ) ≤ (s:ℝ) := by exact_mod_cast (show e≤s by omega)
  have ha₀ : 0≤a := sub_nonneg.mpr ((div_le_one₀ hs₀).2 hd)
  have hb₀ : 0≤b := sub_nonneg.mpr ((div_le_one₀ hs₀).2 he)
  have ha₁ : a≤1 := sub_le_self _ (by positivity)
  have hb₁ : b≤1 := sub_le_self _ (by positivity)
  have hm := source_mass_ge_one s hs ha₀ ha₁ hb₀ hb₁ h hzero hpos
  have hc : 0 < sourceC a b := by
    by_contra! H
    linarith only [hzero H,h,canonical_half s hs]
  have hEq : sourceC a b = a*b := by
    unfold sourceC
    rw [max_eq_right (by linarith only [hm])]
    ring
  have hsource := hpos hc
  rw [hEq,sub_self,zero_mul,sub_zero] at hsource
  exact (not_lt_of_ge h) (excludes_of_source_product I u v g μ d e s hs hdu hev
    hsmall hlarge hfour hμ hgu hgv hsource)

#print axioms source_mass_ge_one
#print axioms excludes_dispersed_from_source
end XilonOverlap
