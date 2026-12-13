import LargeOverlap
import ExteriorSmall

namespace XilonOverlap
open Finset XilonGrid XilonDispersed

variable {ι : Type*} [DecidableEq ι]

/-- All sizes ≥18, H≥4, in the dispersed branch of the exact analytic
    weight. The exterior deficit inequality and the combinatorial
    interpretation of that weight are separate inputs. -/
theorem excludes_dispersed_overlap (I : Finset ι) (u v g : ι → ℕ) (μ : ℝ)
    (d e s : ℕ) (hs : 18 ≤ s)
    (hdu : d+∑ j ∈ I,u j = s) (hev : e+∑ j ∈ I,v j = s)
    (hsmall : s ≤ 22 → ∀ j ∈ I,u j+v j≤cap s)
    (hlarge : 23 ≤ s → ∀ j ∈ I,((u j:ℝ)+(v j:ℝ))/(s:ℝ)≤517/1000)
    (hfour : 4 ≤ energy I u v d e) (hμ : 0 ≤ μ)
    (hgu : ∀ j ∈ I,g j≤u j) (hgv : ∀ j ∈ I,g j≤v j) :
    let W := weight I (fun j => (u j:ℝ)/(s:ℝ)) (fun j => (v j:ℝ)/(s:ℝ))
      (fun j => (g j:ℝ)/(s:ℝ)) (1-(d:ℝ)/(s:ℝ)) (1-(e:ℝ)/(s:ℝ)) μ
    (Real.exp (-1)*(1-Real.exp (-1))/2)*(((d:ℝ)/(s:ℝ))^2+((e:ℝ)/(s:ℝ))^2) ≤
      W-(1-Real.exp (-1))^2 →
    (normalizedCanonical s : ℝ) < W := by
  intro W hd
  by_cases hh : s≤22
  · let i : Fin 5 := ⟨s-18,by omega⟩
    have he : 18+i.val = s := by dsimp [i]; omega
    have H := excludes_overlap_small I u v g μ d e i (by rw [he]; exact hdu)
      (by rw [he]; exact hev) (by rw [he]; exact hsmall hh) hfour hμ hgu hgv
      (by simpa only [he] using hd)
    simpa only [he,W] using H
  · have hs' : 23 ≤ s := by omega
    have hS : (0:ℝ) < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
    exact excludes_overlap_large I u v (fun j => (g j:ℝ)/(s:ℝ)) μ d e s hs'
      hdu hev (hlarge hs') hfour hμ (fun j _ => by positivity)
      (fun j hj => div_le_div_of_nonneg_right (by exact_mod_cast hgu j hj) hS.le)
      (fun j hj => div_le_div_of_nonneg_right (by exact_mod_cast hgv j hj) hS.le) hd

#print axioms excludes_dispersed_overlap
end XilonOverlap
