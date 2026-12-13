import Mathlib.Algebra.BigOperators.Ring.Finset
import PairCount
import DualTransfer

namespace XILONAI.Transversals
open Finset
variable {ι α : Type*} [DecidableEq α] [Fintype ι]

noncomputable def targetUniverse (B : ι → Finset α) (A D : Finset α) :
    Finset (Finset α) :=
  bothChoices B A D ∪ oneATargets B A D ∪ oneATargets B D A ∪
    twoExternal B A D ∪ allDoubled B A D

theorem mem_targetUniverse_iff (B : ι → Finset α) (A D T : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D) :
    T ∈ targetUniverse B A D ↔ MinHit (Lists B A D) T := by
  constructor
  · intro hm
    simp only [targetUniverse,mem_union] at hm
    rcases hm with (((h | h) | h) | h) | h
    · exact ((mem_bothChoices_iff B A D T hB).mp h).1
    · exact ((mem_oneATargets_iff B A D T hB hAD).mp h).1
    · exact minimal_swap_centers B D A T ((mem_oneATargets_iff B D A T hB hAD.symm).mp h).1
    · exact ((mem_twoExternal_iff B A D T hB hAD).mp h).1
    · exact ((mem_allDoubled_iff B A D T hB hAD).mp h).1
  · intro hm
    simp only [targetUniverse,mem_union]
    rcases minimal_count_classes B A D T hB hAD hm with h | h | h | h | h <;> tauto

def classWeight {β : Type*} [DecidableEq β] (C : Finset β) (c : ℝ) (T : β) : ℝ :=
  if T ∈ C then c else 0

theorem sum_classWeight {β : Type*} [DecidableEq β] (U C : Finset β)
    (h : C ⊆ U) (c : ℝ) :
    (∑ T ∈ U, classWeight C c T) = (C.card:ℝ)*c := by
  classical
  have he : U.filter (fun T => T ∈ C) = C := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun hx => ⟨h hx,hx⟩⟩
  calc
    _ = ∑ _T ∈ U.filter (fun T => T ∈ C), c := by rw [sum_filter]; rfl
    _ = _ := by rw [he]; simp [nsmul_eq_mul]

noncomputable def ordinaryWeight (B : ι → Finset α) (A D : Finset α)
    (w0 wA wD w2 : ℝ) (wB : ι → ℝ) (T : Finset α) : ℝ :=
  classWeight (bothChoices B A D) w0 T +
  classWeight (oneATargets B A D) wA T +
  classWeight (oneATargets B D A) wD T +
  classWeight (twoExternal B A D) w2 T +
  ∑ i, classWeight (doubledAt B A D i) (wB i) T

/-- Exact bookkeeping on actual targets, with potentially different
    doubled-block weights for different blocks. -/
theorem sum_ordinaryWeight (B : ι → Finset α) (A D : Finset α)
    (w0 wA wD w2 : ℝ) (wB : ι → ℝ) :
    (∑ T ∈ targetUniverse B A D, ordinaryWeight B A D w0 wA wD w2 wB T) =
      ((bothChoices B A D).card:ℝ)*w0 +
      ((oneATargets B A D).card:ℝ)*wA +
      ((oneATargets B D A).card:ℝ)*wD +
      ((twoExternal B A D).card:ℝ)*w2 +
      ∑ i, ((doubledAt B A D i).card:ℝ)*(wB i) := by
  classical
  have h0 : bothChoices B A D ⊆ targetUniverse B A D := by
    intro T ht
    simp [targetUniverse,ht]
  have hA : oneATargets B A D ⊆ targetUniverse B A D := by
    intro T ht
    simp [targetUniverse,ht]
  have hD : oneATargets B D A ⊆ targetUniverse B A D := by
    intro T ht
    simp [targetUniverse,ht]
  have h2 : twoExternal B A D ⊆ targetUniverse B A D := by
    intro T ht
    simp [targetUniverse,ht]
  have hB (i : ι) : doubledAt B A D i ⊆ targetUniverse B A D := by
    intro T ht
    have hu : T ∈ allDoubled B A D := mem_biUnion.mpr ⟨i,mem_univ i,ht⟩
    simp [targetUniverse,hu]
  unfold ordinaryWeight
  simp only [sum_add_distrib]
  rw [sum_classWeight _ _ h0,sum_classWeight _ _ hA,sum_classWeight _ _ hD,
    sum_classWeight _ _ h2]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_classWeight _ _ (hB i) _

/-- The arithmetic form used to replay the constant-weight profiles. -/
theorem sum_ordinary_formula (B : ι → Finset α) (A D : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D)
    (w0 wA wD w2 : ℝ) (wB : ι → ℝ) :
    let P : ℝ := ∏ i,(B i).card
    let PA : ℝ := ∏ i,(B i \ A).card
    let PD : ℝ := ∏ i,(B i \ D).card
    let P0 : ℝ := ∏ i,(neutralBlocks B A D i).card
    let eA : ℝ := (exteriorPalette B A).card
    let eD : ℝ := (exteriorPalette B D).card
    (∑ T ∈ targetUniverse B A D, ordinaryWeight B A D w0 wA wD w2 wB T) =
      (P-PA-PD+P0)*w0 + eA*(PA-P0)*wA + eD*(PD-P0)*wD + eA*eD*P0*w2 +
      (by classical exact ∑ i, (((B i) ∩ A).card:ℝ) * (((B i) ∩ D).card:ℝ) *
        (∏ j : {j // j ≠ i}, ((neutralBlocks B A D j.1).card:ℝ)) * wB i) := by
  classical
  dsimp only
  rw [sum_ordinaryWeight]
  have h0 := count_bothChoices B A D hB
  have hA := count_oneATargets B A D hB
  have hD := count_oneATargets B D A hB
  rw [union_comm D A] at hD
  have h0R : ((bothChoices B A D).card:ℝ) + (∏ i,((B i \ A).card:ℝ)) +
        (∏ i,((B i \ D).card:ℝ)) =
        (∏ i,((B i).card:ℝ)) + (∏ i,((neutralBlocks B A D i).card:ℝ)) := by
    unfold neutralBlocks
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_prod] using congrArg (fun n : ℕ => (n:ℝ)) h0
  have hAR : ((oneATargets B A D).card:ℝ) + ((exteriorPalette B A).card:ℝ) *
        (∏ i,((neutralBlocks B A D i).card:ℝ)) =
        ((exteriorPalette B A).card:ℝ) * (∏ i,((B i \ A).card:ℝ)) := by
    unfold neutralBlocks
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_prod] using congrArg (fun n : ℕ => (n:ℝ)) hA
  have hDR : ((oneATargets B D A).card:ℝ) + ((exteriorPalette B D).card:ℝ) *
        (∏ i,((neutralBlocks B A D i).card:ℝ)) =
        ((exteriorPalette B D).card:ℝ) * (∏ i,((B i \ D).card:ℝ)) := by
    unfold neutralBlocks
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_prod] using congrArg (fun n : ℕ => (n:ℝ)) hD
  rw [show ((bothChoices B A D).card:ℝ) =
      (∏ i,((B i).card:ℝ))-(∏ i,((B i \ A).card:ℝ))-(∏ i,((B i \ D).card:ℝ))+
      (∏ i,((neutralBlocks B A D i).card:ℝ)) by linarith,
    show ((oneATargets B A D).card:ℝ) = ((exteriorPalette B A).card:ℝ) *
      ((∏ i,((B i \ A).card:ℝ))-(∏ i,((neutralBlocks B A D i).card:ℝ))) by linarith [hAR],
    show ((oneATargets B D A).card:ℝ) = ((exteriorPalette B D).card:ℝ) *
      ((∏ i,((B i \ D).card:ℝ))-(∏ i,((neutralBlocks B A D i).card:ℝ))) by linarith [hDR]]
  have h2 := twoExternal_card B A D hB hAD
  rw [show ((twoExternal B A D).card:ℝ) =
    ((exteriorPalette B A).card:ℝ)*((exteriorPalette B D).card:ℝ)*
      (∏ i,((neutralBlocks B A D i).card:ℝ)) by simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_prod] using congrArg (fun n : ℕ => (n:ℝ)) h2]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  congr 1
  simpa only [Nat.cast_mul,Nat.cast_prod] using
    congrArg (fun n : ℕ => (n:ℝ)) (doubledAt_card B A D i hB hAD)

/-- The arithmetic mass feeds weak duality on actual covers. No
    profile-specific capacity calculation is hidden in this interface. -/
theorem ordinaryWeight_cover_lower (B : ι → Finset α) (A D : Finset α)
    (hB : Pairwise fun i j => Disjoint (B i) (B j)) (hAD : Disjoint A D)
    (w0 wA wD w2 : ℝ) (wB : ι → ℝ)
    (cover : Finset (Finset α))
    (hcover : ∀ T, MinHit (Lists B A D) T → ∃ R ∈ cover, R ⊆ T)
    (hw : ∀ T, MinHit (Lists B A D) T →
      0 ≤ ordinaryWeight B A D w0 wA wD w2 wB T)
    (capacity : ∀ R ∈ cover, (∑ T ∈ targetUniverse B A D,
      if R ⊆ T then ordinaryWeight B A D w0 wA wD w2 wB T else 0) ≤ 1) :
    (∑ T ∈ targetUniverse B A D, ordinaryWeight B A D w0 wA wD w2 wB T) ≤
      (cover.card:ℝ) := by
  refine XILONAI.SpecialProfiles.finite_cover_certificate cover (targetUniverse B A D)
    (fun R T => R ⊆ T) _ ?_ ?_ capacity
  · intro T ht
    exact hw T ((mem_targetUniverse_iff B A D T hB hAD).mp ht)
  · intro T ht
    exact hcover T ((mem_targetUniverse_iff B A D T hB hAD).mp ht)

#print axioms mem_targetUniverse_iff
#print axioms sum_ordinaryWeight
#print axioms sum_ordinary_formula
#print axioms ordinaryWeight_cover_lower
end XILONAI.Transversals
