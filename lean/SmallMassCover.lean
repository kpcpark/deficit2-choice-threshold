import SpecialDecodeCover
import DispersedSpecial

namespace XILONAI.LowCollision
open Finset XILONAI.Transversals XilonOverlap XilonDispersed XilonGrid
set_option linter.unusedSectionVars false
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

theorem center_balance (B : ι → Finset α) (A : Finset α)
    (bd : Pairwise fun i j => Disjoint (B i) (B j)) :
    extMass B A + ∑ i, inc B A i = A.card := by
  classical
  let V := (Finset.univ : Finset ι).biUnion fun i => B i ∩ A
  have E : exteriorPalette B A = A \ V := by
    ext z
    simp only [mem_exteriorPalette,mem_sdiff,V,mem_biUnion,mem_univ,true_and,mem_inter,Outside]
    constructor
    · rintro ⟨ha,hh⟩
      exact ⟨ha,fun ⟨i,hi,_⟩ => hh i hi⟩
    · rintro ⟨ha,hh⟩
      exact ⟨ha,fun i hi => hh ⟨i,hi,ha⟩⟩
  have hV : V ⊆ A := by
    intro z hz
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
    exact (mem_inter.mp hi).2
  rw [extMass,E,←card_sdiff_add_card_eq_card hV]
  congr 1
  unfold V
  exact (card_biUnion (fun i _ j _ h => (bd h).mono inter_subset_left inter_subset_left)).symm

theorem centers_disjoint_of_no_share (B : ι → Finset α) (A D : Finset α)
    (he : extMass B (A ∩ D)=0) (hh : ∀ i, inc B (A ∩ D) i=0) :
    Disjoint A D := by
  apply Finset.disjoint_left.mpr
  intro z ha hd
  have hAD : z ∈ A ∩ D := mem_inter.mpr ⟨ha,hd⟩
  have hoff : Outside B z := by
    intro i hi
    have H : B i ∩ (A ∩ D) = ∅ := card_eq_zero.mp (hh i)
    have hz : z ∈ B i ∩ (A ∩ D) := mem_inter.mpr ⟨hi,hAD⟩
    simp [H] at hz
  have E : exteriorPalette B (A ∩ D) = ∅ := card_eq_zero.mp he
  have hz : z ∈ exteriorPalette B (A ∩ D) :=
    (mem_exteriorPalette B (A ∩ D) z).mpr ⟨hAD,hoff⟩
  simp [E] at hz

theorem U_eq_normalized_mul (m : ℕ) (hm : 4≤m) :
    XILONAI.SpecialProfiles.U m =
      (normalizedCanonical (m+2) : ℝ) * ((m:ℝ)+2)^(m+2) := by
  have hsub := canonical_no_truncate (m+2) (by omega)
  have h0 : ((m:ℝ)+2)^(m+2) ≠ 0 := by positivity
  unfold normalizedCanonical XILONAI.SpecialProfiles.U XILONAI.Energy.canonical
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,Nat.cast_sub hsub]
  push_cast [show m+2-1=m+1 by omega, show m+2-2=m by omega]
  field_simp [h0]
  ring

/-- A cover at or below the canonical threshold must have one of the six special geometries. -/
theorem dispersed_cover_candidates (B : ι → Finset α) (A D : Finset α)
    (m : ℕ) (hm : 18≤m+2) (hn : Fintype.card ι=m+2)
    (bd : Pairwise fun i j => Disjoint (B i) (B j))
    (bs : ∀ i, (B i).card=m+2) (ha : A.card=m+2) (hd : D.card=m+2)
    (hsmall : m+2≤22 → ∀ i, inc B A i + inc B D i ≤ cap (m+2))
    (hlarge : 23≤m+2 → ∀ i, ((inc B A i:ℝ)+(inc B D i:ℝ))/((m:ℝ)+2)≤517/1000)
    (cover : Finset (Finset α)) :
    let S : ℝ := (m:ℝ)+2
    let a := 1-(extMass B A:ℝ)/S
    let b := 1-(extMass B D:ℝ)/S
    let W := weight (Finset.univ : Finset ι)
      (fun i => (inc B A i:ℝ)/S) (fun i => (inc B D i:ℝ)/S)
      (fun i => (inc B (A∩D) i:ℝ)/S) a b ((extMass B (A∩D):ℝ)/S)
    (sourceC a b≤0 → 1/2≤W) →
    (0<sourceC a b → (1-a*Real.exp (-a))*(1-b*Real.exp (-b))-
        (a*b-sourceC a b)*Real.exp (-(a+b)) ≤ W) →
    W*S^(m+2) ≤ (cover.card:ℝ) →
    (cover.card:ℝ) ≤ XILONAI.SpecialProfiles.U m →
    Disjoint A D ∧ (blockProfile B A D ∈ special ∨ blockProfile B D A ∈ special) := by
  classical
  intro S a b W hzero hpos hweight h
  have Q : XILONAI.SpecialProfiles.U m = (normalizedCanonical (m+2):ℝ)*S^(m+2) :=
    U_eq_normalized_mul m (by omega)
  have ht : W ≤ (normalizedCanonical (m+2):ℝ) := by
    have H : W*S^(m+2) ≤ (normalizedCanonical (m+2):ℝ)*S^(m+2) :=
      hweight.trans (h.trans_eq Q)
    exact (mul_le_mul_iff_left₀ (show 0<S^(m+2) by dsimp [S]; positivity)).mp H
  have ht' := dispersed_small_mass_special (Finset.univ : Finset ι)
    (inc B A) (inc B D) (inc B (A∩D)) (extMass B A) (extMass B D) (extMass B (A∩D)) (m+2) hm
    (by simpa using hn) (by rw [center_balance B A bd,ha])
    (by rw [center_balance B D bd,hd])
    (fun hs i _ => hsmall hs i)
    (fun hs i _ => by push_cast; exact hlarge hs i)
    (fun i _ => Finset.card_le_card (fun z hz =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,(Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩))
    (fun i _ => Finset.card_le_card (fun z hz =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,(Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).2⟩))
    (by simpa only [a,b,W,S,Nat.cast_add,Nat.cast_ofNat] using hzero)
    (by simpa only [a,b,W,S,Nat.cast_add,Nat.cast_ofNat] using hpos)
    (by simpa only [a,b,W,S,Nat.cast_add,Nat.cast_ofNat] using ht)
  obtain ⟨he,hg,hspecial⟩ := ht'
  have hAD := centers_disjoint_of_no_share B A D he (fun i => hg i (Finset.mem_univ i))
  have hs₀ : (extMass B D ≤ extMass B A ∧ blockProfile B A D ∈ special) ∨
      (¬extMass B D ≤ extMass B A ∧ blockProfile B D A ∈ special) := by
    by_cases H : extMass B D ≤ extMass B A
    · exact Or.inl ⟨H,by simpa only [H,if_true,blockProfile] using hspecial⟩
    · exact Or.inr ⟨H,by simpa only [H,if_false,blockProfile] using hspecial⟩
  exact ⟨hAD,hs₀.imp And.right And.right⟩

/-- Integrated lower bound for dispersed type C, with the three source inequalities explicit. -/
theorem dispersed_cover_lower (B : ι → Finset α) (A D : Finset α)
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
    W*S^(m+2) ≤ (cover.card:ℝ) →
    XILONAI.SpecialProfiles.U m ≤ (cover.card:ℝ) := by
  intro S a b W hzero hpos hweight
  by_contra! h
  obtain ⟨hAD,hs | hs⟩ := dispersed_cover_candidates B A D m hm hn bd bs ha hd
    hsmall hlarge cover hzero hpos hweight h.le
  · exact (not_lt_of_ge (special_from_profile B A D m (by omega) hn bs bd hAD hs cover hcard hcover)) h
  · exact (not_lt_of_ge (special_from_profile B D A m (by omega) hn bs bd hAD.symm hs cover hcard
      ((cover_swap_centers B A D cover).mp hcover))) h

#print axioms dispersed_cover_candidates
#print axioms dispersed_cover_lower
end XILONAI.LowCollision
