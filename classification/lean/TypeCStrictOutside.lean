import TypeCEqualityAll

namespace XILONAI.FiniteTypeC
open Finset XILONAI.LowCollision XILONAI.Transversals
variable {ι α : Type*} [Fintype ι] [DecidableEq α]

theorem type_C_strict_outside_attaining (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 6≤m+2) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (cover : Finset (Finset α)) (hcard : ∀ R ∈ cover, R.card=Fintype.card ι)
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R⊆T)
    (hne : ¬ (Disjoint A D ∧ (blockProfile B A D ∈ attainingProfiles ∨ blockProfile B D A ∈ attainingProfiles))) :
    XILONAI.SpecialProfiles.U m < (cover.card : ℝ) := by
  by_contra h
  exact hne (type_C_at_threshold_all B A D m hm hn bd bs ha hd cover hcard hcover (le_of_not_gt h))

#print axioms type_C_strict_outside_attaining
end XILONAI.FiniteTypeC
