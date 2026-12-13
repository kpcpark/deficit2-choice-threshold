import CoverWeightInterface
import SourceNonpositive

namespace XILONAI.LowCollision
open Finset XILONAI.Transversals XilonOverlap XilonDispersed XILONAI.WeightedExtension
set_option linter.unusedSectionVars false
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

theorem geometric_nonpositive (B : ι → Finset α) (A D : Finset α) (s : ℕ)
    (hs : 0<s) (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=s) (ha : A.card=s) (hd : D.card=s) :
    let S : ℝ := s
    let a := 1-(extMass B A:ℝ)/S
    let b := 1-(extMass B D:ℝ)/S
    sourceC a b≤0 →
    1/2 ≤ weight (Finset.univ : Finset ι)
      (fun i => (inc B A i:ℝ)/S) (fun i => (inc B D i:ℝ)/S)
      (fun i => (inc B (A∩D) i:ℝ)/S) a b ((extMass B (A∩D):ℝ)/S) := by
  intro S a b hc
  let x := fun i => (inc B A i:ℝ)/S
  let y := fun i => (inc B D i:ℝ)/S
  let g := fun i => (inc B (A∩D) i:ℝ)/S
  have hsR : 0 < S := by dsimp [S]; exact_mod_cast hs
  have sum_eq (T : Finset α) (hT : T.card=s) :
      1-(extMass B T:ℝ)/S = ∑ i,(inc B T i:ℝ)/S := by
    have H := center_balance B T bd
    rw [hT] at H
    have H' : (extMass B T:ℝ)+∑ i,(inc B T i:ℝ)=S := by dsimp [S]; exact_mod_cast H
    simp only [div_eq_mul_inv,←Finset.sum_mul]
    field_simp [hsR.ne']
    linarith only [H']
  have mass_range (T : Finset α) (hT : T.card=s) : 0≤1-(extMass B T:ℝ)/S ∧ 1-(extMass B T:ℝ)/S≤1 := by
    refine ⟨?_,sub_le_self _ (by have := hsR.le; positivity)⟩
    rw [sum_eq T hT]
    exact sum_nonneg (fun _ _ => div_nonneg (by positivity) hsR.le)
  have inc_range (T : Finset α) (i : ι) : 0≤(inc B T i:ℝ)/S ∧ (inc B T i:ℝ)/S≤1 := by
    refine ⟨div_nonneg (by positivity) hsR.le,(div_le_iff₀ hsR).2 ?_⟩
    have h : inc B T i≤s := (card_le_card inter_subset_left).trans_eq (bs i)
    dsimp [S]
    norm_num
    exact_mod_cast h
  have neutral_eq (i : ι) :
      rho x y g i = ((neutralBlocks B A D i).card:ℝ)/S := by
    have H := card_sdiff_add_card_inter (B i) (A ∪ D)
    have J := card_inter_add_card_union (B i ∩ A) (B i ∩ D)
    have hI : ((B i ∩ A) ∩ (B i ∩ D)) = B i ∩ (A ∩ D) := by
      ext z
      simp only [mem_inter]
      tauto
    have J := card_inter_add_card_union (B i ∩ A) (B i ∩ D)
    rw [hI,←inter_union_distrib_left] at J
    rw [bs i] at H
    have H' : ((neutralBlocks B A D i).card:ℝ)+((B i ∩ (A ∪ D)).card:ℝ)=S := by
      dsimp [S,neutralBlocks]
      exact_mod_cast H
    have J' : (inc B (A∩D) i:ℝ)+((B i ∩ (A ∪ D)).card:ℝ) =
        (inc B A i:ℝ)+(inc B D i:ℝ) := by
      unfold inc
      exact_mod_cast J
    unfold rho x y g
    field_simp [hsR.ne']
    linarith only [H',J']
  refine source_nonpositive_lower (Finset.univ : Finset ι) x y g a b _ (sum_eq A ha) (sum_eq D hd)
    (mass_range A ha) (mass_range D hd) (div_nonneg (by positivity) hsR.le)
    (fun i _ => inc_range A i) (fun i _ => inc_range D i) ?_ ?_ hc
  · intro i _
    rw [neutral_eq i]
    exact ⟨div_nonneg (by positivity) hsR.le, (div_le_iff₀ hsR).2 (by
      have hh : (neutralBlocks B A D i).card ≤ s := (card_le_card sdiff_subset).trans_eq (bs i)
      dsimp [S]
      norm_num
      exact_mod_cast hh)⟩
  · intro i _
    have H₁ : inc B (A∩D) i ≤ inc B A i := card_le_card (fun z hz =>
      mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_inter.mp hz).2).1⟩)
    have H₂ : inc B (A∩D) i ≤ inc B D i := card_le_card (fun z hz =>
      mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_inter.mp hz).2).2⟩)
    have h₁ : (inc B (A∩D) i:ℝ) ≤ inc B A i := by exact_mod_cast H₁
    have h₂ : (inc B (A∩D) i:ℝ) ≤ inc B D i := by exact_mod_cast H₂
    exact mul_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right h₁ hsR.le))
      (sub_nonneg.mpr (div_le_div_of_nonneg_right h₂ hsR.le))

/-- The nonpositive branch is now derived, leaving only the weight identity
and the positive-source estimate to be connected. -/
theorem dispersed_lower_from_positive_source (B : ι → Finset α) (A D : Finset α)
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
    (0<sourceC a b → (1-a*Real.exp (-a))*(1-b*Real.exp (-b))-
        (a*b-sourceC a b)*Real.exp (-(a+b)) ≤ W) →
    W = combinatorialWeight (m+2) (Lists B A D) →
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  intro S a b W hpos hid
  apply dispersed_lower_from_weight_identity B A D m hm hn bd bs ha hd hsmall hlarge cover hcard hcover _ hpos hid
  simpa only [Nat.cast_add,Nat.cast_ofNat] using
    geometric_nonpositive B A D (m+2) (by omega) bd bs ha hd

#print axioms dispersed_lower_from_positive_source

#print axioms geometric_nonpositive
end XILONAI.LowCollision
