import ResidualAugment
import DoubleWeightIdentity

namespace XILONAI.Transversals
open Finset XILONAI.WeightedExtension XILONAI.LowCollision XilonOverlap
set_option linter.unusedSectionVars false
variable {ι α : Type*} [DecidableEq α] [Fintype ι]

theorem choice_inside (B : ι → Finset α) (R : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hR : R ∈ choiceSets B) (x : α) (hx : x∈R) : ¬Outside B x := by
  obtain ⟨i,hi⟩ := ((mem_choiceSets_iff B hB R).mp hR).2 x hx
  exact fun h => h i hi

noncomputable def augmentationUniverse (B : ι → Finset α) (R A D : Finset α) : Finset (Finset α) := by
  classical
  exact minimalUniverse (residualLists B R A D)

theorem mem_augmentationUniverse (B : ι → Finset α) (R A D Z : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hR : R ∈ choiceSets B) :
    Z ∈ augmentationUniverse B R A D ↔ ValidAugmentation B R A D Z := by
  classical
  unfold augmentationUniverse
  rw [mem_minimalUniverse,←augment_residual_iff B R A D Z (choice_inside B R hB hR)]

noncomputable def regularTargets (B : ι → Finset α) (A D : Finset α) : Finset (Finset α) :=
  (choiceSets B).biUnion fun R => (augmentationUniverse B R A D).image (fun Z => R∪Z)

theorem mem_regularTargets (B : ι → Finset α) (A D T : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    T ∈ regularTargets B A D ↔ MinHit (Lists B A D) T ∧ Regular B A D T := by
  unfold regularTargets
  constructor
  · intro hm
    obtain ⟨R,hR,hm⟩ := mem_biUnion.mp hm
    obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hm
    exact regular_aug_build B A D R Z hB hR ((mem_augmentationUniverse B R A D Z hB hR).mp hZ)
  · rintro ⟨hm,hreg⟩
    obtain ⟨R,hR,Z,hZ,he⟩ := regular_aug_split B A D T hB hm hreg
    exact mem_biUnion.mpr ⟨R,hR,mem_image.mpr
      ⟨Z,(mem_augmentationUniverse B R A D Z hB hR).mpr hZ,he⟩⟩

theorem universe_decomposition (B : ι → Finset α) (A D : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    minimalUniverse (Lists B A D) = regularTargets B A D ∪ overlapAllDoubled B A D := by
  ext T
  simp only [mem_minimalUniverse,mem_union,mem_regularTargets _ _ _ _ hB,mem_overlapAllDoubled_iff _ _ _ _ hB]
  exact ⟨fun h => (classify B A D T hB h).imp (fun hr => ⟨h,hr⟩) (fun hd => ⟨h,hd⟩),
    fun h => h.elim And.left And.left⟩

theorem regularTargets_mass (B : ι → Finset α) (A D : Finset α) (s : ℕ)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) :
    (∑ T ∈ regularTargets B A D, absoluteWeight s T) =
      (1/(s:ℝ))^Fintype.card ι *
      ∑ R ∈ choiceSets B, ∑ Z ∈ augmentationUniverse B R A D, absoluteWeight s Z := by
  classical
  let Fib := fun R : Finset α => (augmentationUniverse B R A D).image (fun Z => R∪Z)
  have hdis : ∀ R ∈ choiceSets B, ∀ R' ∈ choiceSets B, R≠R' → Disjoint (Fib R) (Fib R') := by
    intro R hR R' hR' hne
    apply disjoint_left.mpr
    intro T ht ht'
    obtain ⟨Z,hZ,hz⟩ := mem_image.mp ht
    obtain ⟨Z',hZ',hz'⟩ := mem_image.mp ht'
    exact hne (augment_unique B R R' A D Z Z' hB hR hR'
      ((mem_augmentationUniverse B R A D Z hB hR).mp hZ)
      ((mem_augmentationUniverse B R' A D Z' hB hR').mp hZ') (hz.trans hz'.symm)).1
  change (∑ T ∈ (choiceSets B).biUnion Fib, absoluteWeight s T) = _
  rw [Finset.sum_biUnion hdis,Finset.mul_sum]
  apply sum_congr rfl
  intro R hR
  unfold Fib
  rw [Finset.sum_image]
  · rw [Finset.mul_sum]
    apply sum_congr rfl
    intro Z hZ
    have H := (mem_augmentationUniverse B R A D Z hB hR).mp hZ
    have hdis' : Disjoint R Z := disjoint_left.mpr (fun z hz hzz => (choice_inside B R hB hR z hz) (H.1 z hzz))
    rw [absoluteWeight,card_union_of_disjoint hdis',card_choiceSet B hB R hR,pow_add]
    rfl
  · intro Z hZ Z' hZ' hz
    exact (augment_unique B R R A D Z Z' hB hR hR
      ((mem_augmentationUniverse B R A D Z hB hR).mp hZ)
      ((mem_augmentationUniverse B R A D Z' hB hR).mp hZ') hz).2

/-- Exact Eq. (18) decomposition before evaluating the residual two-centre
weights in the four cases. The double-occupation contribution is already E. -/
theorem eq18_split_exact (B : ι → Finset α) (A D : Finset α) (s : ℕ)
    (hs : 0<s) (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hsize : ∀ i, (B i).card=s) :
    combinatorialWeight s (Lists B A D) =
      (1/(s:ℝ))^Fintype.card ι *
        (∑ R ∈ choiceSets B, ∑ Z ∈ augmentationUniverse B R A D, absoluteWeight s Z) +
      (by
        classical
        exact E (Finset.univ : Finset ι) (fun i => (inc B A i:ℝ)/s) (fun i => (inc B D i:ℝ)/s)
          (fun i => (inc B (A∩D) i:ℝ)/s)) := by
  classical
  have H : Disjoint (regularTargets B A D) (overlapAllDoubled B A D) := by
    apply disjoint_left.mpr
    intro T hr hd
    exact regular_double_disjoint B A D T ((mem_regularTargets B A D T hB).mp hr).2
      ((mem_overlapAllDoubled_iff B A D T hB).mp hd).2
  rw [combinatorialWeight,universe_decomposition B A D hB,Finset.sum_union H,
    regularTargets_mass B A D s hB,overlap_double_mass_eq_E B A D s hs hB hsize]

#print axioms eq18_split_exact
end XILONAI.Transversals
