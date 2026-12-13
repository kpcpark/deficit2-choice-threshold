import SmallMassPositive
import EqualityFilter

namespace XILONAI.LowCollision
open Finset XILONAI.Transversals XilonOverlap XilonDispersed XILONAI.WeightedExtension
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

/-- Type C, dispersed branch: the hypotheses are only geometric and the
stated bounds on each block's mass. No analytic or counting interfaces
remain as premises. -/
theorem dispersed_type_C_cover (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 18≤m+2) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (hsmall : m+2≤22 → ∀ i, inc B A i + inc B D i ≤ cap (m+2))
    (hlarge : 23≤m+2 → ∀ i, ((inc B A i:ℝ)+(inc B D i:ℝ))/((m:ℝ)+2)≤517/1000)
    (cover : Finset (Finset α))
    (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T) :
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  classical
  apply dispersed_after_eq18 B A D m hm hn bd bs ha hd hsmall hlarge cover hcard hcover
  have H := geometric_positive B A D (m+2) hm bd ha hd hsmall
    (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hlarge)
  simpa only [Nat.cast_add,Nat.cast_ofNat] using H

theorem dispersed_type_C_at_threshold (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 18≤m+2) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (hsmall : m+2≤22 → ∀ i, inc B A i + inc B D i ≤ cap (m+2))
    (hlarge : 23≤m+2 → ∀ i, ((inc B A i:ℝ)+(inc B D i:ℝ))/((m:ℝ)+2)≤517/1000)
    (cover : Finset (Finset α))
    (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T) 
    (hupper : (cover.card:ℝ) ≤ XILONAI.SpecialProfiles.U m) :
    Disjoint A D ∧
      (blockProfile B A D ∈ attainingProfiles ∨ blockProfile B D A ∈ attainingProfiles) := by
  classical
  refine dispersed_at_threshold B A D m hm hn bd bs ha hd hsmall hlarge cover hcard hcover ?_ ?_ ?_ hupper
  · simpa only [Nat.cast_add,Nat.cast_ofNat] using geometric_nonpositive B A D (m+2) (by omega) bd bs ha hd
  · simpa only [Nat.cast_add,Nat.cast_ofNat] using
      geometric_positive B A D (m+2) hm bd ha hd hsmall (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hlarge)
  · have hF (i : Sum ι Bool) : ((Lists B A D) i).card ≤ m+2 := by
      rcases i with i | i
      · exact (bs i).le
      · cases i
        · exact ha.le
        · exact hd.le
    have H := weighted_completion (Lists B A D) (m+2) (by omega) hF cover
      (by simpa only [hn] using hcard) hcover
    rw [eq18_combinatorial B A D (m+2) (by omega) bd bs] at H
    simpa only [Nat.cast_add,Nat.cast_ofNat] using H

#print axioms dispersed_type_C_at_threshold

#print axioms dispersed_type_C_cover
end XILONAI.LowCollision
