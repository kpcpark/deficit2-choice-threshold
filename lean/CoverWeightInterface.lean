import SmallMassCover
import WeightedExtension

namespace XILONAI.LowCollision
open Finset XILONAI.Transversals XilonOverlap XilonDispersed XILONAI.WeightedExtension
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

/-- At the combinatorial interface no bound on a cover's weight is assumed:
one supplies only the equality of the algebraic formula and the actual
weighted sum, together with the two analytic source estimates. -/
theorem dispersed_lower_from_weight_identity (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 18≤m+2) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (hsmall : m+2≤22 → ∀ i, inc B A i + inc B D i ≤ cap (m+2))
    (hlarge : 23≤m+2 → ∀ i, ((inc B A i:ℝ)+(inc B D i:ℝ))/((m:ℝ)+2)≤517/1000)
    (cover : Finset (Finset α))
    (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T) :
    let S : ℝ := (m:ℝ)+2
    let a := 1-(extMass B A:ℝ)/S
    let b := 1-(extMass B D:ℝ)/S
    let W := weight (Finset.univ : Finset ι)
      (fun i => (inc B A i:ℝ)/S) (fun i => (inc B D i:ℝ)/S)
      (fun i => (inc B (A∩D) i:ℝ)/S) a b ((extMass B (A∩D):ℝ)/S)
    (sourceC a b≤0 → 1/2≤W) →
    (0<sourceC a b → (1-a*Real.exp (-a))*(1-b*Real.exp (-b))-
        (a*b-sourceC a b)*Real.exp (-(a+b)) ≤ W) →
    W = combinatorialWeight (m+2) (Lists B A D) →
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  intro S a b W hzero hpos hEq
  apply dispersed_cover_lower B A D m hm hn bd bs ha hd hsmall hlarge cover hcard hcover hzero hpos
  have hF (i : Sum ι Bool) : ((Lists B A D) i).card ≤ m+2 := by
    rcases i with i | i
    · exact (bs i).le
    · cases i
      · exact ha.le
      · exact hd.le
  have H := weighted_completion (Lists B A D) (m+2) (by omega) hF cover
    (by simpa only [hn] using hcard) hcover
  have hS : ((m+2:ℕ):ℝ) = S := by simp [S]
  rw [hS] at H
  change W*S^(m+2) ≤ (cover.card:ℝ)
  rwa [hEq]

#print axioms dispersed_lower_from_weight_identity
end XILONAI.LowCollision
