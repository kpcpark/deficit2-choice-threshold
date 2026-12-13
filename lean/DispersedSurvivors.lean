import LowEntry
import SourceReduction
import Mathlib.Data.Nat.Choose.Cast

namespace XilonLow
open Finset XilonDispersed XilonOverlap XilonGrid

variable {ι : Type*} [DecidableEq ι]

theorem energy_integral (I : Finset ι) (u v : ι → ℕ) (d e : ℕ) :
    energy I u v d e =
      ((d.choose 2+∑ i ∈ I,(u i).choose 2+e.choose 2+∑ i ∈ I,(v i).choose 2 : ℕ):ℝ) := by
  unfold energy pairs
  push_cast
  simp only [Nat.cast_choose_two]

/-- End of the dispersed reduction, before classifying the surviving profiles. -/
theorem surviving_dispersed_profile (I : Finset ι) (u v g : ι → ℕ)
    (d e j s : ℕ) (hs : 18≤s) (hcard : I.card=s)
    (hdu : d+∑ k ∈ I,u k=s) (hev : e+∑ k ∈ I,v k=s)
    (hsmall : s≤22 → ∀ k ∈ I,u k+v k≤cap s)
    (hlarge : 23≤s → ∀ k ∈ I,((u k:ℝ)+(v k:ℝ))/(s:ℝ)≤517/1000)
    (hgu : ∀ k ∈ I,g k≤u k) (hgv : ∀ k ∈ I,g k≤v k) :
    let a := 1-(d:ℝ)/(s:ℝ)
    let b := 1-(e:ℝ)/(s:ℝ)
    let W := weight I (fun i => (u i:ℝ)/(s:ℝ)) (fun i => (v i:ℝ)/(s:ℝ))
      (fun i => (g i:ℝ)/(s:ℝ)) a b ((j:ℝ)/(s:ℝ))
    (sourceC a b≤0 → 1/2≤W) →
    (0<sourceC a b → (1-a*Real.exp (-a))*(1-b*Real.exp (-b))-
        (a*b-sourceC a b)*Real.exp (-(a+b)) ≤ W) →
    W≤(normalizedCanonical s:ℝ) →
    energy I u v d e≤3 ∧ j=0 ∧ (∀ i ∈ I,g i=0) ∧ (I.filter fun i => (u i,v i)≠(1,1)).card≤8 := by
  intro a b W hzero hpos ht
  have hs₀ : (0:ℝ) < (s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hH : energy I u v d e≤3 := by
    by_contra! h
    have hh := energy_integral I u v d e
    rw [hh] at h
    have HN : 3 < d.choose 2+∑ i ∈ I,(u i).choose 2+e.choose 2+∑ i ∈ I,(v i).choose 2 :=
      by exact_mod_cast h
    have hfour : 4≤energy I u v d e := by
      rw [hh]
      exact_mod_cast Nat.succ_le_of_lt HN
    exact (not_lt_of_ge ht) (excludes_dispersed_from_source I u v g ((j:ℝ)/(s:ℝ))
      d e s hs hdu hev hsmall hlarge hfour (by positivity) hgu hgv hzero hpos)
  exact ⟨hH,surviving_low_profile I u v g d e j s hs hcard hdu hev hH hgu hgv ht⟩

#print axioms energy_integral
#print axioms surviving_dispersed_profile
end XilonLow
