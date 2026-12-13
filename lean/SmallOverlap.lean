import LargeOverlap
import SmallEnergy

namespace XilonOverlap
open Finset XilonDispersed XilonGrid
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

theorem excludes_disjoint_small (I : Finset ι) (u v : ι → ℕ) (d e s : ℕ)
    (hs : 18 ≤ s) (hs' : s ≤ 22)
    (hdu : d+∑ i ∈ I,u i = s) (hev : e+∑ i ∈ I,v i = s)
    (hd : d≤cap s) (he : e≤cap s) (hcap : ∀ i ∈ I,u i+v i≤cap s)
    (hfour : 4 ≤ energy I u v d e) :
    (normalizedCanonical s : ℝ) < disjointWeight I u v d e (1/(s:ℝ)) := by
  let i : Fin 5 := ⟨s-18,by omega⟩
  have hsi : 18+i.val=s := by dsimp [i]; omega
  have huc j (hj : j ∈ I) : u j ≤ cap s := by have H := hcap j hj; omega
  have hvc j (hj : j ∈ I) : v j ≤ cap s := by have H := hcap j hj; omega
  have hH : energy I u v d e ≤ (looseUpper s:ℝ) := by
    by_cases h : s=19
    · rw [h] at hdu hev hd he huc hvc ⊢
      have hM : cap 19=10 := by decide
      have ha := center_nineteen I u d hdu (hM ▸ hd) (fun j hj => hM ▸ huc j hj)
      have hb := center_nineteen I v e hev (hM ▸ he) (fun j hj => hM ▸ hvc j hj)
      unfold energy looseUpper
      norm_num
      nlinarith only [ha,hb]
    · have ha := center_loose I u d s (cap s) hdu hd huc
      have hb := center_loose I v e s (cap s) hev he hvc
      have hp : 1 ≤ cap s := by
        have hh : ∀ j : Fin 5, 1 ≤ cap (18+j.val) := by decide +kernel
        simpa [hsi] using hh i
      unfold energy looseUpper
      rw [if_neg h,Nat.cast_mul,Nat.cast_sub hp,Nat.cast_one]
      nlinarith only [ha,hb]
  have hc : cap s < s := by
    have hh : ∀ j : Fin 5, cap (18+j.val) < 18+j.val := by decide +kernel
    simpa [hsi] using hh i
  have hs₀ : (0:ℝ) < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hc' : (cap s:ℝ) < (s:ℝ) := by exact_mod_cast hc
  have htest := small_endpoint_real i hfour (by rw [hsi]; exact hH)
  rw [hsi] at htest
  exact disjoint_exclusion I u v d e s (cap s/(s:ℝ)) (by omega)
    ((div_lt_one₀ hs₀).2 hc') hdu hev
    (div_le_div_of_nonneg_right (by exact_mod_cast hd) hs₀.le)
    (div_le_div_of_nonneg_right (by exact_mod_cast he) hs₀.le)
    (fun j hj => div_le_div_of_nonneg_right (by exact_mod_cast hcap j hj) hs₀.le) hfour htest

theorem overlap_small_of_exterior (I : Finset ι) (u v g : ι → ℕ) (μ : ℝ)
    (d e s : ℕ) (hs : 18 ≤ s) (hs' : s ≤ 22)
    (hdu : d+∑ i ∈ I,u i = s) (hev : e+∑ i ∈ I,v i = s)
    (hd : d≤cap s) (he : e≤cap s) (hcap : ∀ i ∈ I,u i+v i≤cap s)
    (hfour : 4 ≤ energy I u v d e) (hμ : 0 ≤ μ)
    (hgu : ∀ i ∈ I,g i≤u i) (hgv : ∀ i ∈ I,g i≤v i)
    (hsum : 1 ≤ (1-(d:ℝ)/(s:ℝ))+(1-(e:ℝ)/(s:ℝ)))
    (hab : ((cap s:ℝ)-1)/(s:ℝ) ≤ (1-(d:ℝ)/(s:ℝ))*(1-(e:ℝ)/(s:ℝ))) :
    (normalizedCanonical s : ℝ) <
      weight I (fun i => (u i:ℝ)/(s:ℝ)) (fun i => (v i:ℝ)/(s:ℝ))
        (fun i => (g i:ℝ)/(s:ℝ)) (1-(d:ℝ)/(s:ℝ)) (1-(e:ℝ)/(s:ℝ)) μ := by
  let x (i : ι) := (u i:ℝ)/(s:ℝ)
  let y (i : ι) := (v i:ℝ)/(s:ℝ)
  let z (i : ι) := (g i:ℝ)/(s:ℝ)
  let a := 1-(d:ℝ)/(s:ℝ)
  let b := 1-(e:ℝ)/(s:ℝ)
  have hc : cap s < s := by
    let i : Fin 5 := ⟨s-18,by omega⟩
    have hsi : 18+i.val=s := by dsimp [i]; omega
    have hh : ∀ j : Fin 5, cap (18+j.val) < 18+j.val := by decide +kernel
    simpa [hsi] using hh i
  have hs₀ : (0:ℝ) < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hs₁ : (cap s:ℝ)/(s:ℝ) ≤ 1 :=
    (div_le_one₀ hs₀).2 (by exact_mod_cast hc.le)
  have hd' : (d:ℝ)/(s:ℝ) ≤ 1 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hd) hs₀.le).trans hs₁
  have he' : (e:ℝ)/(s:ℝ) ≤ 1 :=
    (div_le_div_of_nonneg_right (by exact_mod_cast he) hs₀.le).trans hs₁
  have ha₀ : 0 ≤ a := sub_nonneg.mpr hd'
  have hb₀ : 0 ≤ b := sub_nonneg.mpr he'
  have ha₁ : a ≤ 1 := sub_le_self _ (by positivity)
  have hb₁ : b ≤ 1 := sub_le_self _ (by positivity)
  have hx i (_ : i∈I) : 0 ≤ x i := by unfold x; positivity
  have hy i (_ : i∈I) : 0 ≤ y i := by unfold y; positivity
  have hz i (_ : i∈I) : 0 ≤ z i := by unfold z; positivity
  have hmass i (hi : i∈I) : x i+y i ≤ (cap s:ℝ)/(s:ℝ) := by
    unfold x y
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcap i hi) hs₀.le
  have hm i (hi : i∈I) := (hmass i hi).trans hs₁
  have hlocal i (hi : i∈I) : z i=0 ∨ x i+y i ≤ a*b+z i := by
    by_cases hg : g i=0
    · left; simp [z,hg]
    · right
      have hgz : (1:ℝ)/(s:ℝ) ≤ z i :=
        div_le_div_of_nonneg_right (by exact_mod_cast (show 1≤g i by omega)) hs₀.le
      have H := hmass i hi
      have hh : (cap s:ℝ)/(s:ℝ) = ((cap s:ℝ)-1)/(s:ℝ)+1/(s:ℝ) := by ring
      rw [hh] at H
      change ((cap s:ℝ)-1)/(s:ℝ) ≤ a*b at hab
      linarith only [H,hab,hgz]
  have hgu' i (hi : i∈I) : z i≤x i := div_le_div_of_nonneg_right (by exact_mod_cast hgu i hi) hs₀.le
  have hgv' i (hi : i∈I) : z i≤y i := div_le_div_of_nonneg_right (by exact_mod_cast hgv i hi) hs₀.le
  have hbase := excludes_disjoint_small I u v d e s hs hs' hdu hev hd he hcap hfour
  have hdis : disjointWeight I u v d e (1/(s:ℝ)) = XilonLocal.W I x y a b := by
    unfold disjointWeight x y a b
    simp only [mul_one_div]
  rw [hdis] at hbase
  exact hbase.trans_le ((reduced_le_weight_zero I x y a b ha₀ ha₁ hb₀ hb₁ hx hy hm).trans
    (weight_mono_zero I x y z hμ hsum hx hy hm hz hgu' hgv' hlocal))

#print axioms excludes_disjoint_small
#print axioms overlap_small_of_exterior
end XilonOverlap
