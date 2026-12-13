import LowBranch
import LowSupport

namespace XilonLow
open Finset XilonDispersed XilonOverlap XilonGrid

variable {ι : Type*} [DecidableEq ι]

/-- Every surviving low-pair candidate is disjoint and has at most eight
    nonregular blocks. The classification of those profiles is separate. -/
theorem surviving_low_profile (I : Finset ι) (u v g : ι → ℕ) (d e j s : ℕ)
    (hs : 18≤s) (hcard : I.card=s)
    (hdu : d+∑ k ∈ I,u k=s) (hev : e+∑ k ∈ I,v k=s)
    (hH : energy I u v d e≤3)
    (hgu : ∀ k ∈ I,g k≤u k) (hgv : ∀ k ∈ I,g k≤v k)
    (hW : weight I (fun i => (u i:ℝ)/(s:ℝ)) (fun i => (v i:ℝ)/(s:ℝ))
        (fun i => (g i:ℝ)/(s:ℝ)) (1-(d:ℝ)/(s:ℝ)) (1-(e:ℝ)/(s:ℝ)) ((j:ℝ)/(s:ℝ))
      ≤ (normalizedCanonical s:ℝ)) :
    j=0 ∧ (∀ i ∈ I,g i=0) ∧ (I.filter fun i => (u i,v i)≠(1,1)).card≤8 := by
  have hn : ¬ (0<j ∨ ∃ i∈I,0<g i) := fun h =>
    (not_lt_of_ge hW) (excludes_low_overlap I u v g d e j s hs hdu hev hH hgu hgv h)
  refine ⟨by omega,?_,at_most_eight I u v d e s hcard hdu hev hH⟩
  intro i hi
  by_contra! h
  exact hn (Or.inr ⟨i,hi,by omega⟩)

#print axioms surviving_low_profile
end XilonLow
