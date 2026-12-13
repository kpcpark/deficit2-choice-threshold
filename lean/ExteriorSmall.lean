import SmallOverlap
import Threshold

namespace XilonOverlap
open Finset XilonGrid XilonDispersed
variable {ι : Type*} [DecidableEq ι]

private def gate (s d e : ℕ) : ℚ := (93:ℚ)/800*(((d:ℚ)/s)^2+((e:ℚ)/s)^2)

private theorem exclude_seven : ∀ i : Fin 5, let s := 18+i.val
    target (finiteBand i) < (93:ℚ)/800*((7:ℚ)/s)^2 := by decide +kernel

private theorem exterior_pairs : ∀ (i : Fin 5) (d e : Fin 7), let s := 18+i.val
    gate s d.val e.val ≤ target (finiteBand i) →
    ((cap s:ℚ)-1)/(s:ℚ) < (1-(d.val:ℚ)/s)*(1-(e.val:ℚ)/s) := by
  decide +kernel

theorem small_exterior (i : Fin 5) (d e : ℕ) (W : ℝ)
    (hW : W ≤ (normalizedCanonical (18+i.val) : ℝ))
    (hdeficit : (Real.exp (-1)*(1-Real.exp (-1))/2)*
      (((d:ℝ)/((18+i.val:ℕ):ℝ))^2+((e:ℝ)/((18+i.val:ℕ):ℝ))^2) ≤
      W-(1-Real.exp (-1))^2) :
    let s := 18+i.val
    let a := 1-(d:ℝ)/(s:ℝ)
    let b := 1-(e:ℝ)/(s:ℝ)
    d ≤ cap s ∧ e ≤ cap s ∧ 1 ≤ a+b ∧ ((cap s:ℝ)-1)/(s:ℝ) < a*b := by
  let s := 18+i.val
  have hs : (18:ℝ) ≤ (s:ℝ) := by exact_mod_cast (show 18≤s by omega)
  have hs₀ : (0:ℝ) < (s:ℝ) := by linarith
  let x := (d:ℝ)/(s:ℝ)
  let y := (e:ℝ)/(s:ℝ)
  have H := mul_le_mul_of_nonneg_right
    (show (93:ℝ)/800 ≤ Real.exp (-1)*(1-Real.exp (-1))/2 from
      by linarith only [XilonExp.inverse_e_product])
    (show 0 ≤ x^2+y^2 from add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hg : (93:ℝ)/800*(x^2+y^2) ≤ (target (finiteBand i) : ℝ) :=
    H.trans (hdeficit.trans ((sub_le_sub_right hW _).trans (finite_gap i).le))
  have hhq := (Rat.cast_lt (K:=ℝ)).2 (exclude_seven i)
  push_cast at hhq
  have hh : (target (finiteBand i):ℝ) < (93:ℝ)/800*((7:ℝ)/s)^2 := by
    have he : (s:ℝ) = 18+(i.val:ℝ) := by dsimp [s]; push_cast; norm_num
    rw [he]; exact hhq
  have hd : d<7 := by
    by_contra! h
    have H := pow_le_pow_left₀ (by positivity : 0 ≤ (7:ℝ)/s)
      (div_le_div_of_nonneg_right (by exact_mod_cast h) hs₀.le : (7:ℝ)/s ≤ x) 2
    nlinarith only [H,sq_nonneg y,hg,hh]
  have he : e<7 := by
    by_contra! h
    have H := pow_le_pow_left₀ (by positivity : 0 ≤ (7:ℝ)/s)
      (div_le_div_of_nonneg_right (by exact_mod_cast h) hs₀.le : (7:ℝ)/s ≤ y) 2
    nlinarith only [H,sq_nonneg x,hg,hh]
  have hc : ∀ i : Fin 5, 6 ≤ cap (18+i.val) := by decide +kernel
  have hdR : (d:ℝ) ≤ 6 := by exact_mod_cast (show d≤6 by omega)
  have heR : (e:ℝ) ≤ 6 := by exact_mod_cast (show e≤6 by omega)
  have hxy : x+y ≤ 1 := by
    dsimp [x,y]
    rw [← add_div]
    exact (div_le_one₀ hs₀).2 (by linarith only [hdR,heR,hs])
  have hgQ : gate s d e ≤ target (finiteBand i) := by
    apply (Rat.cast_le (K:=ℝ)).1
    unfold gate
    push_cast
    exact hg
  have hprod := (Rat.cast_lt (K:=ℝ)).2 (exterior_pairs i ⟨d,hd⟩ ⟨e,he⟩ hgQ)
  push_cast at hprod
  have heq : (s:ℝ) = 18+(i.val:ℝ) := by dsimp [s]; push_cast; norm_num
  rw [← heq] at hprod
  exact ⟨(show d≤6 by omega).trans (hc i),(show e≤6 by omega).trans (hc i),
    by change 1 ≤ (1-x)+(1-y); linarith only [hxy],hprod⟩

/-- All five small sizes, with the original deficit bound stated explicitly. -/
theorem excludes_overlap_small (I : Finset ι) (u v g : ι → ℕ) (μ : ℝ)
    (d e : ℕ) (i : Fin 5)
    (hdu : d+∑ j ∈ I,u j = 18+i.val) (hev : e+∑ j ∈ I,v j = 18+i.val)
    (hcap : ∀ j ∈ I,u j+v j≤cap (18+i.val))
    (hfour : 4 ≤ energy I u v d e) (hμ : 0 ≤ μ)
    (hgu : ∀ j ∈ I,g j≤u j) (hgv : ∀ j ∈ I,g j≤v j) :
    let s := 18+i.val
    let W := weight I (fun j => (u j:ℝ)/(s:ℝ)) (fun j => (v j:ℝ)/(s:ℝ))
      (fun j => (g j:ℝ)/(s:ℝ)) (1-(d:ℝ)/(s:ℝ)) (1-(e:ℝ)/(s:ℝ)) μ
    (Real.exp (-1)*(1-Real.exp (-1))/2)*(((d:ℝ)/(s:ℝ))^2+((e:ℝ)/(s:ℝ))^2) ≤
      W-(1-Real.exp (-1))^2 →
    (normalizedCanonical s : ℝ) < W := by
  intro s W hdef
  by_contra! h
  have H := small_exterior i d e W h hdef
  dsimp only at H
  exact (not_lt_of_ge h) (overlap_small_of_exterior I u v g μ d e s (by dsimp [s]; omega)
    (by dsimp [s]; omega) hdu hev H.1 H.2.1 hcap hfour hμ hgu hgv H.2.2.1 H.2.2.2.le)

#print axioms exterior_pairs
#print axioms small_exterior
#print axioms excludes_overlap_small
end XilonOverlap
