import OverlapAll
import FrozenBound

namespace XilonOverlap

/-- Scalar lower bound for each of the two deficits, via the same
    exponential inequality as for the frozen case. -/
theorem one_deficit {a : ℝ} (ha : a ≤ 1) :
    Real.exp (-1)*(1-a)^2/2 ≤ Real.exp (-1)-a*Real.exp (-a) := by
  have H := mul_le_mul_of_nonneg_left (XilonEnvelope.frozen_exp_scalar (sub_nonneg.mpr ha))
    (Real.exp_pos (-1)).le
  have H' : Real.exp (-1)*((1-(1-a))*Real.exp (1-a)) = a*Real.exp (-a) := by
    have e : Real.exp (-1)*Real.exp (1-a) = Real.exp (-a) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = a*(Real.exp (-1)*Real.exp (1-a)) := by ring
      _ = _ := by rw [e]
  rw [H'] at H
  nlinarith only [H]

theorem two_deficit {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    (1-Real.exp (-1))^2+
      (Real.exp (-1)*(1-Real.exp (-1))/2)*((1-a)^2+(1-b)^2) ≤
      (1-a*Real.exp (-a))*(1-b*Real.exp (-b)) := by
  let y := Real.exp (-1)
  let p := 1-y
  have hy : 0 ≤ y := (Real.exp_pos _).le
  have hp : 0 ≤ p := sub_nonneg.mpr (by simpa [y] using Real.exp_le_exp_of_le (by norm_num : (-1:ℝ) ≤ 0))
  have hA := one_deficit ha
  have hB := one_deficit hb
  have ha₁ : p+y*(1-a)^2/2 ≤ 1-a*Real.exp (-a) := by
    dsimp [p,y]; linarith only [hA]
  have hb₁ : p+y*(1-b)^2/2 ≤ 1-b*Real.exp (-b) := by
    dsimp [p,y]; linarith only [hB]
  have ha₀ : 0 ≤ p+y*(1-a)^2/2 := add_nonneg hp (div_nonneg (mul_nonneg hy (sq_nonneg _)) (by norm_num))
  have hb₀ : 0 ≤ p+y*(1-b)^2/2 := add_nonneg hp (div_nonneg (mul_nonneg hy (sq_nonneg _)) (by norm_num))
  have hprod := mul_le_mul ha₁ hb₁ hb₀ (ha₀.trans ha₁)
  have hc := mul_nonneg (mul_nonneg (sq_nonneg y) (sq_nonneg (1-a))) (sq_nonneg (1-b))
  change p^2+y*p/2*((1-a)^2+(1-b)^2) ≤ _
  nlinarith only [hprod,hc]

variable {ι : Type*} [DecidableEq ι]
open Finset XilonGrid XilonDispersed

/-- Uses the limiting-product lower bound from the source theorem, rather than
    assuming the needed exterior deficit inequality separately. -/
theorem excludes_of_source_product (I : Finset ι) (u v g : ι → ℕ) (μ : ℝ)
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
    (1-a*Real.exp (-a))*(1-b*Real.exp (-b)) ≤ W →
    (normalizedCanonical s : ℝ) < W := by
  intro a b W hsource
  have hs₀ : (0:ℝ) < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have ha : a≤1 := sub_le_self _ (by positivity)
  have hb : b≤1 := sub_le_self _ (by positivity)
  have H := (two_deficit ha hb).trans hsource
  have hde : 1-a = (d:ℝ)/(s:ℝ) := by unfold a; ring
  have hee : 1-b = (e:ℝ)/(s:ℝ) := by unfold b; ring
  rw [hde,hee] at H
  exact excludes_dispersed_overlap I u v g μ d e s hs hdu hev hsmall hlarge hfour hμ hgu hgv
    (by linarith only [H])

#print axioms one_deficit
#print axioms two_deficit
#print axioms excludes_of_source_product
end XilonOverlap
